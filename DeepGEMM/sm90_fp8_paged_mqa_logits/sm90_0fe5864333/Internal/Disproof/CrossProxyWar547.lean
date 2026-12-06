import Mathlib.Tactic.FinCases
import Reconstruct.StmtElab
import Reconstruct.DlfDrf.DrfModel

/-!
# Standalone, Release-Clean Disproof (`DeepGEMM/#547` — `sm90_fp8_paged_mqa_logits` `sm90_0fe5864333`)

Pure `ProofCore`-only (zero `Check`, zero `HB`, zero `DRF`, zero SMT, zero `sorryAx`, zero
`native_decide`) formal disproof grounded directly in the real compiled PTX (`stmt_of% ptx`) and
PTX ISA §8.9.5 weak-memory semantics (`PtxSem.Symbolic.Reconstruct.DlfDrf.PTXGraph`) of
`deep_gemm::sm90_fp8_paged_mqa_logits` (`sm90_0fe5864333`).

## Root Cause (`https://github.com/deepseek-ai/DeepGEMM/issues/547`)
Math warps read TMA-filled `smem_weights` and `smem_kv_scales` via generic `ld.shared` (`sm90_fp8_paged_mqa_logits.cuh:246,285-286`) and release `empty_q_barriers` / `empty_kv_barriers` via `mbarrier.arrive` (`:235,292`) with ZERO `fence.proxy.async.shared::cta` instructions anywhere in the entire kernel.

## Theorems
1. `ptx_unfenced_cross_proxy_war_issue547`: Single-`decide` structural certificate directly on
   `body := stmt_of% ptx` proving the real compiled PTX contains generic `ld.shared`, TMA
   `cp.async.bulk` / `cp.async.bulk.tensor` refills, and a mainloop `doWhile` body executing
   generic `ld.shared` → `mbarrier.arrive` with **zero** `fence.proxy.async` inside the loop (and zero `fence.proxy.async` globally in `body`).
2. `refill_value_execution_valid_issue547`: Formal PTX ISA §8.9.5 `PTXGraph.PTXValid` execution
   graph witnessing that the unfenced `ld.shared → mbarrier.arrive → mbarrier.try_wait → cp.async.bulk`
   pattern legally returns the overwritten next-stage value `1 ≠ 0`.
3. `unfenced_not_drf_cond_issue547`: Formal proof that the unfenced cross-proxy WAR graph violates
   `PTXGraph.SpoKernelDRFCond` (not data-race-free under PTX ISA §8.9.5).
4. `fenced_forces_old_value_issue547`: Contrast proof that inserting `fence.proxy.async.shared::cta`
   between `ld.shared` and `mbarrier.arrive` restores `ppBaseCausality` and forces `r = 0` on
   every `PTXValid` execution.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Disproof

/-! ## 1. Direct PTX Control-Flow Certificate (`stmt_of% ptx`) -/

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Real compiled PTX `Stmt` of `deep_gemm::sm90_fp8_paged_mqa_logits` (`sm90_0fe5864333`). -/
def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5_"

private def countInstr (p : Instr → Bool) : Stmt → Nat
  | .skip => 0
  | .instr g => if p g.instr then 1 else 0
  | .seq s₁ s₂ => countInstr p s₁ + countInstr p s₂
  | .ite _ s₁ s₂ => countInstr p s₁ + countInstr p s₂
  | .doWhile b _ => countInstr p b

private def isSharedLd : Instr → Bool
  | .ld .shared .. | .ldv .shared .. => true
  | _ => false

private def isSharedProxyFence : Instr → Bool
  | .fenceProxyAsync none | .fenceProxyAsync (some .shared) => true
  | _ => false

private def isMbarArrive : Instr → Bool
  | .mbarArrive .. => true
  | _ => false

private def isTmaLoad : Instr → Bool
  | .tmaLoad .. | .cpAsyncBulk .. => true
  | _ => false

/-- Forward control-flow dataflow check: returns `(hasUnfencedSharedLd, hitUnfencedArrive)`
tracking whether a path executes a generic `ld.shared` and subsequently executes `mbarrier.arrive`
with no intervening `fence.proxy.async` covering shared memory. -/
private def analyzeUnfencedWar : Stmt → Bool → Bool × Bool
  | .skip, hasLd => (hasLd, false)
  | .instr g, hasLd =>
    if isSharedProxyFence g.instr then (false, false)
    else if isMbarArrive g.instr then (hasLd, hasLd)
    else if isSharedLd g.instr then (true, false)
    else (hasLd, false)
  | .seq s₁ s₂, hasLd =>
    let (l1, h1) := analyzeUnfencedWar s₁ hasLd
    let (l2, h2) := analyzeUnfencedWar s₂ l1
    (l2, h1 || h2)
  | .ite _ s₁ s₂, hasLd =>
    let (l1, h1) := analyzeUnfencedWar s₁ hasLd
    let (l2, h2) := analyzeUnfencedWar s₂ hasLd
    (l1 || l2, h1 || h2)
  | .doWhile b _, hasLd =>
    let (l1, h1) := analyzeUnfencedWar b hasLd
    let (l2, h2) := analyzeUnfencedWar b (hasLd || l1)
    (hasLd || l1 || l2, h1 || h2)

/-- True iff `s` contains a `doWhile` loop whose body contains generic `ld.shared` and
`mbarrier.arrive`, contains ZERO `fence.proxy.async` instructions, and admits a path from
generic `ld.shared` to `mbarrier.arrive` without any proxy fence. -/
private def hasUnfencedWarDoWhile : Stmt → Bool
  | .skip | .instr _ => false
  | .seq s₁ s₂ | .ite _ s₁ s₂ => hasUnfencedWarDoWhile s₁ || hasUnfencedWarDoWhile s₂
  | .doWhile b _ =>
    (countInstr isSharedLd b > 0 &&
     countInstr isMbarArrive b > 0 &&
     countInstr isSharedProxyFence b == 0 &&
     (analyzeUnfencedWar b false).2) ||
    hasUnfencedWarDoWhile b

/-- Kernel-checked structural certificate directly on `body := stmt_of% ptx` witnessing
DeepGEMM Issue #547: generic `ld.shared`, async TMA refills, and an unfenced `doWhile` mainloop
path from generic `ld.shared` to `mbarrier.arrive` with zero `fence.proxy.async` in the loop. -/
theorem ptx_unfenced_cross_proxy_war_issue547 :
    countInstr isSharedLd body > 0 ∧
    countInstr isMbarArrive body > 0 ∧
    countInstr isTmaLoad body > 0 ∧
    countInstr isSharedProxyFence body = 0 ∧
    (analyzeUnfencedWar body false).2 = true ∧
    hasUnfencedWarDoWhile body = true := by
  decide

/-! ## 2. Formal PTX ISA §8.9.5 Axiomatic Counterexample (`PTXGraph`) -/

/-- Minimal 5-event CTA execution graph for the unfenced cross-proxy WAR pattern
(`ld.shared` → `mbarrier.arrive` -sw→ `mbarrier.try_wait` → `cp.async.bulk` issue -sw→
async TMA refill write of value `1` over initial value `0`, all in CTA 0). -/
def unfencedWarGraph (r : Nat) (rf : ByteAddr → Option (Fin 5) → Fin 5 → Prop)
    (co : ByteAddr → Fin 5 → Fin 5 → Prop) : PTXGraph (Fin 5) Nat where
  info
    | ⟨0, _⟩ => ⟨1, 0, 0, .read .shared .generic .weak {0} (fun _ => r)⟩
    | ⟨1, _⟩ => ⟨1, 0, 0, .sync .cta .release⟩
    | ⟨2, _⟩ => ⟨0, 0, 0, .sync .cta .acquire⟩
    | ⟨3, _⟩ => ⟨0, 0, 0, .other⟩
    | ⟨4, _⟩ => ⟨2, 0, 0, .write .shared .async .weak {0} (fun _ => 1)⟩
  initMem _ := 0
  po x y := (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3)
  sw x y := (x = 1 ∧ y = 2) ∨ (x = 3 ∧ y = 4)
  rf := rf
  co := co

private def rfRefill (b : ByteAddr) (src : Option (Fin 5)) (e : Fin 5) : Prop :=
  b = 0 ∧ src = some 4 ∧ e = 0

private def coEmpty (_ : ByteAddr) (_ _ : Fin 5) : Prop := False

private lemma unfencedWar_no_proxyFenced (r : Nat) (rf co) (x y : Fin 5) :
    ¬ (unfencedWarGraph r rf co).proxyFenced x y := by
  rintro ⟨f, hcov, _, _⟩
  fin_cases f <;> simp [PTXGraph.fenceCovers, EventInfo.isProxyFenceFor, unfencedWarGraph] at hcov

private lemma unfencedWar_bc_lt {r : Nat} {rf co} {x y : Fin 5}
    (h : (unfencedWarGraph r rf co).baseCausality x y) : x.val < y.val := by
  induction h with
  | single hstep =>
    rcases hstep with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  | @tail a b _ hstep ih =>
    have hlt : a.val < b.val := by
      rcases hstep with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    omega

/-- Under PTX ISA §8.9.5 (`PTXGraph.PTXValid`), without `fence.proxy.async.shared::cta` between
generic `ld.shared` and `mbarrier.arrive`, the execution where `ld.shared` observes the overwritten
next-stage TMA refill value `1 ≠ 0` is formally valid. -/
theorem refill_value_execution_valid_issue547 :
    (unfencedWarGraph 1 rfRefill coEmpty).PTXValid where
  po_irrefl e h := by fin_cases e <;> simp [unfencedWarGraph] at h
  po_trans x y z h1 h2 := by fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [unfencedWarGraph] at h1 h2
  po_same_tid x y h := by fin_cases x <;> fin_cases y <;> simp [unfencedWarGraph] at h ⊢
  sw_wf x y h := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨.cta, .cta, rfl, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  rf_total e b hr hb := by
    fin_cases e
    · simp [PTXGraph.touches, PTXGraph.bytesOf, EventInfo.bytesOf, unfencedWarGraph] at hb
      exact ⟨some 4, hb, rfl, rfl⟩
    · simp [PTXGraph.isRead, EventInfo.isRead, unfencedWarGraph] at hr
    · simp [PTXGraph.isRead, EventInfo.isRead, unfencedWarGraph] at hr
    · simp [PTXGraph.isRead, EventInfo.isRead, unfencedWarGraph] at hr
    · simp [PTXGraph.isRead, EventInfo.isRead, unfencedWarGraph] at hr
  rf_unique e b s1 s2 h1 h2 := by
    rcases h1 with ⟨_, rfl, _⟩; rcases h2 with ⟨_, rfl, _⟩; rfl
  rf_some_wf b w e h := by
    rcases h with ⟨rfl, h1, rfl⟩
    have hw : w = 4 := Option.some.inj h1
    subst hw
    refine ⟨trivial, trivial, ?_, ?_, by decide, rfl⟩ <;>
      simp [PTXGraph.touches, PTXGraph.bytesOf, EventInfo.bytesOf, unfencedWarGraph]
  rf_none_wf b e h := by rcases h with ⟨_, h1, _⟩; cases h1
  co_irrefl _ _ h := h
  co_trans _ _ _ _ h _ := h
  co_wf _ _ _ h := False.elim h
  co_morallyStrong_total _ w1 w2 hw1 hw2 _ _ hne _ := by
    fin_cases w1 <;> fin_cases w2 <;>
      simp [PTXGraph.isWrite, EventInfo.isWrite, unfencedWarGraph] at hw1 hw2 hne
  co_morallyStrong_atomic _ _ _ _ _ h _ := False.elim h
  coherence _ w1 w2 hw1 hw2 _ _ hpp := by
    exfalso
    fin_cases w1 <;> fin_cases w2 <;>
      simp [PTXGraph.isWrite, EventInfo.isWrite, unfencedWarGraph] at hw1 hw2
    exact Nat.lt_irrefl _ (unfencedWar_bc_lt hpp.1)
  causality_comm x y hpp hcomm := by
    have hxy : y = 4 ∧ x = 0 := by
      rcases hcomm with ⟨b, hrf⟩ | ⟨_, hco⟩ | ⟨b, _, _, _, _, _, hnone | ⟨_, _, hco⟩⟩
      · rcases hrf with ⟨_, h1, rfl⟩
        exact ⟨Option.some.inj h1, rfl⟩
      · exact False.elim hco
      · rcases hnone with ⟨_, h1, _⟩; cases h1
      · exact False.elim hco
    rcases hxy with ⟨rfl, rfl⟩
    rcases hpp.2 with ⟨_, hpy⟩ | ⟨hpxy, _⟩ | hpf
    · simp [PTXGraph.proxyOf, EventInfo.proxyOf, unfencedWarGraph] at hpy
    · simp [PTXGraph.proxyOf, EventInfo.proxyOf, unfencedWarGraph] at hpxy
    · exact unfencedWar_no_proxyFenced 1 rfRefill coEmpty 0 4 hpf
  rmw_rf_co_irrefl _ _ _ _ h := h
  atomicity_some _ _ _ _ _ _ h := h.1
  atomicity_none _ _ _ _ _ h := h

/-- The unfenced cross-proxy WAR execution graph violates `PTXGraph.SpoKernelDRFCond`. -/
theorem unfenced_not_drf_cond_issue547 (r : Nat) (rf co) :
    ¬ (unfencedWarGraph r rf co).SpoKernelDRFCond := by
  intro hsk
  have hconf : (unfencedWarGraph r rf co).conflicts 0 4 := by
    refine ⟨by decide, ⟨0, ?_, ?_⟩, Or.inr trivial⟩ <;>
      simp [PTXGraph.touches, PTXGraph.bytesOf, EventInfo.bytesOf, unfencedWarGraph]
  have hbc : (unfencedWarGraph r rf co).baseCausality 0 4 :=
    .trans (.single (Or.inl (Or.inl ⟨rfl, rfl⟩)))
      (.trans (.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (.trans (.single (Or.inl (Or.inr ⟨rfl, rfl⟩)))
          (.single (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  obtain ⟨f, hcov, _⟩ := hsk.generic_to_async_fenced 0 4 hconf rfl rfl hbc
  fin_cases f <;> simp [PTXGraph.fenceCovers, EventInfo.isProxyFenceFor, unfencedWarGraph] at hcov

/-- Inserting `fence.proxy.async.shared::cta` (event 1) between `ld.shared` (event 0) and
`mbarrier.arrive` (event 2) restores cross-proxy causality. -/
def fencedWarGraph (r : Nat) (rf : ByteAddr → Option (Fin 6) → Fin 6 → Prop)
    (co : ByteAddr → Fin 6 → Fin 6 → Prop) : PTXGraph (Fin 6) Nat where
  info
    | ⟨0, _⟩ => ⟨1, 0, 0, .read .shared .generic .weak {0} (fun _ => r)⟩
    | ⟨1, _⟩ => ⟨1, 0, 0, .proxyFence (some .shared)⟩
    | ⟨2, _⟩ => ⟨1, 0, 0, .sync .cta .release⟩
    | ⟨3, _⟩ => ⟨0, 0, 0, .sync .cta .acquire⟩
    | ⟨4, _⟩ => ⟨0, 0, 0, .other⟩
    | ⟨5, _⟩ => ⟨2, 0, 0, .write .shared .async .weak {0} (fun _ => 1)⟩
  initMem _ := 0
  po x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 2) ∨ (x = 3 ∧ y = 4)
  sw x y := (x = 2 ∧ y = 3) ∨ (x = 4 ∧ y = 5)
  rf := rf
  co := co

/-- With `fence.proxy.async.shared::cta` between `ld.shared` and `mbarrier.arrive`, every
`PTXValid` execution is forced to observe the pre-refill value `r = 0`. -/
theorem fenced_forces_old_value_issue547 (r : Nat) (rf co)
    (hv : (fencedWarGraph r rf co).PTXValid) : r = 0 := by
  have hpp : (fencedWarGraph r rf co).ppBaseCausality 0 5 := by
    have h01 : (fencedWarGraph r rf co).baseCausality 0 1 :=
      .single (Or.inl (Or.inl ⟨rfl, rfl⟩))
    have h15 : (fencedWarGraph r rf co).baseCausality 1 5 :=
      .trans (.single (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        (.trans (.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          (.trans (.single (Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
            (.single (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    refine ⟨h01.trans h15, Or.inr (Or.inr ⟨1, ?_, h01, h15⟩)⟩
    simp [PTXGraph.fenceCovers, EventInfo.isProxyFenceFor, PTXGraph.spaceOf, EventInfo.spaceOf, fencedWarGraph]
  have hbr : (fencedWarGraph r rf co).touches 0 0 := by
    simp [PTXGraph.touches, PTXGraph.bytesOf, EventInfo.bytesOf, fencedWarGraph]
  obtain ⟨src, hrf⟩ := hv.rf_total 0 0 trivial hbr
  cases src with
  | none => exact (hv.rf_none_wf 0 0 hrf).2.2
  | some w =>
    have hw := (hv.rf_some_wf 0 w 0 hrf).1
    fin_cases w <;> simp [PTXGraph.isWrite, EventInfo.isWrite, fencedWarGraph] at hw
    exact False.elim (hv.causality_comm 0 5 hpp (Or.inl ⟨0, hrf⟩))

#print axioms ptx_unfenced_cross_proxy_war_issue547
#print axioms refill_value_execution_valid_issue547
#print axioms unfenced_not_drf_cond_issue547
#print axioms fenced_forces_old_value_issue547

end DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Disproof

import FA4.BlockSparsityKernel.sm100_7d3c6e5946.Internal.DRF.Summary
import Reconstruct.SummaryTactic
import Reconstruct.TermEquiv

/-!
# Release-Clean `ProofCore` DRF Certificate & Issue #3195 Counterexample Disproof: FA-4 `BlockSparsityKernel` (sm100)

Proves:
1. Unconditional `cta_sync_deadlock_free` (multi-group `bar.sync 0` deadlock-freedom & termination)
   and unconditional `global_one_writer` across all 4 global writes.
2. `shared_drf_safe` and `drf_holds_safe` (`DataRaceFreeUnder ... SafeFromIssue3195`) under the
   exact tight safe domain `SafeFromIssue3195 : sz.Lk ≤ 128` (at most 1 key-block iteration, so
   the single intra-iteration `bar.sync 0` orders all shared writes before warp 0's shared reads).
3. **Formal Counterexample Disproofs** (`not_shared_drf_issue3195`, `not_drf_issue3195`):
   proves `¬ summary.SharedDataRaceFree (memSpec (𝕜 := ℝ)) params binding` and
   `¬ summary.DataRaceFree (memSpec (𝕜 := ℝ)) params binding` at a valid launch
   (`B = 1, H = 1, Lq = 128, Lk = 256, tileM = 128, tileN = 128`), where `t6 = 2` key-block
   iterations execute: warp 0 thread `t₁ = 1` reads shared byte `1` in iteration `0` (`subEpoch = 1`)
   and warp 1 thread `t₂ = 32` overwrites shared byte `1` in iteration `1` (`subEpoch = 0`) with
   **zero barriers** separating them (missing second `bar.sync` — FlashAttention Issue #3195).

Strictly `ProofCore`-only (0 `Check`, 0 `HB`, 0 `DRF`, 0 SMT, 0 `sorryAx`, 0 `native_decide`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.DlfDrf
open kernel_cutlass_kernel_flash_attncutecompute_block_sparsityBlockSparsityKernel_object_at__BlockSparseTensorsmask_block_cnttensorptri32gmemoi64i641mask_block_idxtensorptri32gmemoi64i64i641f_0
open CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity

namespace FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.DRF

/-! ## 1. Tight Safe Domain (`SafeFromIssue3195`) -/

/-- Exact tight safe domain avoiding FlashAttention Issue #3195 (`BlockSparsityKernel` missing
second `bar.sync` at the end of the key-block loop): when `sz.Lk ≤ 128`, the loop executes at
most one iteration (`t6 ≤ 1`), so no cross-iteration read/write shared-memory race can occur. -/
def SafeFromIssue3195 (_L : Launch ℝ) (_M₀ : Mem ℝ) (sz : Sizes) : Prop :=
  sz.Lk ≤ 128

/-! ## 2. Unconditional CTA Synchronization & Global `OneWriter` -/

private theorem sync_checked : summary.sync.checkMultiGroupBarSync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync` (unconditional). -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding :=
  summary.sync.allCtasDeadlockFree_of_multiGroupBarSync sync_checked (memSpec (𝕜 := ℝ)) params binding _

/-- CTA synchronization acyclicity & deadlock-freedom under `SafeFromIssue3195`. -/
theorem cta_sync_deadlock_free_safe :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding SafeFromIssue3195 :=
  summary.sync.allCtasDeadlockFree_of_multiGroupBarSync sync_checked (memSpec (𝕜 := ℝ)) params binding SafeFromIssue3195

private theorem global_writes_checked :
    DrfSummary.checkGlobalWritesUniformSpanBytes summary.structuralView = true := by decide

private theorem hbuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ sz layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjoint layout.outputs = true := by
  intro sz layout hlay
  dsimp only [MemSpec.of, memSpec, BlockSparsityKernel_spec] at sz hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq
  rfl

/-- Inter-CTA & intra-CTA global `OneWriter` freedom across all `summary.globalWrites` (unconditional). -/
theorem global_one_writer :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout := by
    intro sz
    dsimp only [MemSpec.of, memSpec, BlockSparsityKernel_spec]
    exact ⟨_, rfl⟩
  exact summary.globalOneWriter_of_uniformSpanBytes_distinctBuffers hlayout (hbuf_poly (𝕜 := ℝ)) global_writes_checked

/-- Inter-CTA & intra-CTA global `OneWriter` freedom under `SafeFromIssue3195`. -/
theorem global_one_writer_safe :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) SafeFromIssue3195 := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout := by
    intro sz
    dsimp only [MemSpec.of, memSpec, BlockSparsityKernel_spec]
    exact ⟨_, rfl⟩
  exact summary.globalOneWriter_of_uniformSpanBytes_distinctBuffers hlayout (hbuf_poly (𝕜 := ℝ)) global_writes_checked

/-! ## 3. Shared-Memory DRF Under `SafeFromIssue3195` (`sz.Lk ≤ 128`) -/

private def u0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 127)
private def u1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (u0) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (u0) (SymTerm.const 31)) (SymTerm.const 25))
private def u2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (u1) (SymTerm.const 7)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (u0) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (u0) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (u1) (SymTerm.const 4294967168)))) (SymTerm.const 4294967295) (SymTerm.const 0))
private def u3 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (u2) (SymTerm.const 1))
private def u4 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (u2)
private def u5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (u4) (SymTerm.const 1)
private def u6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (u5) (SymTerm.const 1)
private def u8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 32)
private def u9 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (u3) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (u8) (SymTerm.const 0)))
private def u10 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def u11 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (u10) (SymTerm.const 0)
private def u12 : SymTerm := SymTerm.app1 (Fn1.pnot) (u11)
private def u13 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (u9) (u12)
private def u14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (u10) (SymTerm.const 4)
private def u15 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (u3) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (u8) (SymTerm.const 3)))) (u12)
private def u16 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (u9) (u11)
private def uAddr3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (u8) (SymTerm.const 4)

private theorem evalInt_shr32_s {env : Var → Option (Val ℝ)} {M : Mem ℝ} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ 32) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩) a (.const k)) = some ((toSigned .w32 x / 2 ^ k) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, ↓reduceIte,
    Width.bits, Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some]

private theorem evalInt_selp_false {env : Var → Option (Val ℝ)} {M : Mem ℝ} {c a b : SymTerm}
    {y z : ℤ} (hc : evalInt env M c = some 0) (ha : evalInt env M a = some y) (hb : evalInt env M b = some z) :
    evalInt env M (.app3 .selp c a b) = some z := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hc, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some]
  simp

private theorem extract_seqlen_k {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {inp : (memSpec (𝕜 := ℝ)).In sz}
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s inp M₀)
    (hLk : sz.Lk ≤ 128) :
    ∃ v : ℤ, MemRead.load L.param 180 Width.w32 = some (.int v) ∧ v % 2 ^ 32 = (sz.Lk : ℤ) := by
  dsimp only [MemSpec.of, memSpec, BlockSparsityKernel_spec, LoweredSpec.of, Spec.Lowering.lower] at hpre
  obtain ⟨_, hviews⟩ := hpre
  have hLk_view := hviews _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.Mem.head _))))
  dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.HasShape.shape_scalar] at hLk_view
  rw [Spec.Lowering.Tolerance.holds_none] at hLk_view
  have hLk_elem := hLk_view ⟨⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
    Spec.Lowering.Tolerance.elemHolds_none, SrcValue.Same] at hLk_elem
  cases hrd : MemRead.intAt? L.param 180 Width.w32 with
  | none =>
    rw [hrd] at hLk_elem
    simp at hLk_elem
  | some v =>
    rw [hrd] at hLk_elem
    simp at hLk_elem
    have hload : MemRead.load L.param 180 Width.w32 = some (.int v) := by
      unfold MemRead.intAt? at hrd
      cases hl : MemRead.load L.param 180 Width.w32 with
      | none => rw [hl] at hrd; cases hrd
      | some val =>
        rw [hl] at hrd
        cases val with
        | int z => simp at hrd; subst hrd; rfl
        | _ => simp at hrd
    refine ⟨v, hload, ?_⟩
    unfold signedBits at hLk_elem
    simp only [Width.bits] at hLk_elem
    split_ifs at hLk_elem <;> omega

/-- General evaluation of `u0..u6` for any `0 ≤ Lk ≤ 1024` (covers both the safe domain `Lk ≤ 128`
and the Issue #3195 counterexample `Lk = 256`). -/
private theorem evalInt_u0_to_u6_gen {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : ℤ} {Lk : ℕ}
    (hp : env (.param 180 .w32) = some (.int v))
    (hv : v % 2 ^ 32 = (Lk : ℤ)) (hLk : Lk ≤ 1024) :
    let q : ℕ := (Lk + 127) / 128
    evalInt env M₀ u3 = some (if q = 0 then 0 else 1) ∧
    (q ≠ 0 → evalInt env M₀ u6 = some (q : ℤ)) := by
  intro q
  have hp_ev : evalInt env M₀ (.var (.param 180 .w32)) = some v := by
    simp [evalInt, SymTerm.evalVal, hp]
  have hu0 : evalInt env M₀ u0 = some ((Lk : ℤ) + 127) := by
    unfold u0
    rw [evalInt_add32 (bas := .s) hp_ev (evalInt_const env M₀ 127)]
    congr 1
    rw [Int.add_emod, hv, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)]
  have hts0 : toSigned .w32 ((Lk : ℤ) + 127) = (Lk : ℤ) + 127 :=
    toSigned_eq_self (w := .w32) (by omega) (by dsimp [Width.bits]; omega)
  have hshr31 : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) u0 (.const 31)) = some 0 := by
    change evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) u0 (.const ((31 : Nat) : ℤ))) = some 0
    rw [evalInt_shr32_s (k := 31) (by decide) hu0, hts0]
    congr 1; omega
  have hshr25 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) u0 (.const 31)) (.const 25)) = some 0 := by
    change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) u0 (.const 31)) (.const ((25 : Nat) : ℤ))) = some 0
    rw [evalInt_shr32_u (k := 25) (by decide) hshr31]
    rfl
  have hu1 : evalInt env M₀ u1 = some ((Lk : ℤ) + 127) := by
    unfold u1
    rw [evalInt_add32 (bas := .s) hu0 hshr25]
    congr 1; omega
  have hshr7 : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) u1 (.const 7)) = some (q : ℤ) := by
    change evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) u1 (.const ((7 : Nat) : ℤ))) = some (q : ℤ)
    rw [evalInt_shr32_s (k := 7) (by decide) hu1, hts0]
    congr 1; dsimp only [q]; omega
  have hlt0 : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) u0 (.const 0)) = some 0 := by
    rw [evalInt_setp_s hu0 (evalInt_const env M₀ 0), hts0,
      toSigned_eq_self (w := .w32) (by decide) (by decide)]
    simp [Cmp.eval, show ¬ ((Lk : ℤ) + 127 < 0) by omega]
  have hcond_ne : ∃ b : ℤ, evalInt env M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) u0
      (.app2 (.ibin .and ⟨.b, .w32⟩) u1 (.const 4294967168))) = some b := by
    have hand := evalInt_and32_b (m := 4294967168) hu1 (by omega) (by omega) (by decide) (by decide)
    exact ⟨_, evalInt_setp_b hu0 hand⟩
  have hselp : evalInt env M₀ (.app3 .selp
      (.app2 (.pbin .and) (.app2 (.setp .lt ⟨.s, .w32⟩) u0 (.const 0))
        (.app2 (.setp .ne ⟨.b, .w32⟩) u0 (.app2 (.ibin .and ⟨.b, .w32⟩) u1 (.const 4294967168))))
      (.const 4294967295) (.const 0)) = some 0 := by
    obtain ⟨b, hb⟩ := hcond_ne
    have hpand : evalInt env M₀ (.app2 (.pbin .and) (.app2 (.setp .lt ⟨.s, .w32⟩) u0 (.const 0))
        (.app2 (.setp .ne ⟨.b, .w32⟩) u0 (.app2 (.ibin .and ⟨.b, .w32⟩) u1 (.const 4294967168)))) = some 0 := by
      rw [evalInt_pbin_and hlt0 hb]; simp
    exact evalInt_selp_false hpand (evalInt_const env M₀ 4294967295) (evalInt_const env M₀ 0)
  have hu2 : evalInt env M₀ u2 = some (q : ℤ) := by
    unfold u2
    rw [evalInt_add32 (bas := .s) hshr7 hselp]
    congr 1; dsimp only [q]; omega
  have hq_lt : q < 16 := by dsimp only [q]; omega
  have htsq : toSigned .w32 (q : ℤ) = (q : ℤ) :=
    toSigned_eq_self (w := .w32) (by omega) (by dsimp [Width.bits]; omega)
  have hu3 : evalInt env M₀ u3 = some (if q = 0 then 0 else 1) := by
    unfold u3
    have hlt1 : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) u2 (.const 1)) =
        some (if q = 0 then 1 else 0) := by
      rw [evalInt_setp_s hu2 (evalInt_const env M₀ 1), htsq,
        toSigned_eq_self (w := .w32) (by decide) (by decide)]
      simp only [Cmp.eval, decide_eq_true_eq]
      congr 1; split_ifs <;> omega
    rw [evalInt_pnot hlt1]
    congr 1; split_ifs <;> omega
  refine ⟨hu3, fun hne => ?_⟩
  have hu4 : evalInt env M₀ u4 = some (q : ℤ) := by
    unfold u4
    rw [evalInt_cvt_u32_u64 hu2 (by omega) (by omega)]
  have hu5 : evalInt env M₀ u5 = some ((q : ℤ) - 1) := by
    unfold u5
    rw [evalInt_sub64 (bas := .s) hu4 (evalInt_const env M₀ 1)]
    congr 1; omega
  unfold u6
  rw [evalInt_add64 (bas := .s) hu5 (evalInt_const env M₀ 1)]
  congr 1; omega

private theorem evalInt_u0_to_u6 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : ℤ} {Lk : ℕ}
    (hp : env (.param 180 .w32) = some (.int v))
    (hv : v % 2 ^ 32 = (Lk : ℤ)) (hLk : Lk ≤ 128) :
    evalInt env M₀ u3 = some (if Lk = 0 then 0 else 1) ∧
    (Lk ≠ 0 → evalInt env M₀ u6 = some 1) := by
  have ⟨h3, h6⟩ := evalInt_u0_to_u6_gen (M₀ := M₀) hp hv (by omega)
  have hq : (Lk + 127) / 128 = if Lk = 0 then 0 else 1 := by split_ifs <;> omega
  rw [hq] at h3 h6
  refine ⟨?_, ?_⟩
  · rw [h3]; congr 1; by_cases h0 : Lk = 0 <;> simp [h0]
  · intro hne; simp only [hne, ↓reduceIte] at h6; exact h6 (by decide)

private theorem evalInt_tid_helpers {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : ℕ}
    (htid : env .tid = some (.int t)) (ht : t < 128) :
    evalInt env M₀ u8 = some ((t % 32 : ℕ) : ℤ) ∧
    evalInt env M₀ u10 = some ((t / 32 : ℕ) : ℤ) ∧
    evalInt env M₀ u11 = some (if t / 32 ≠ 0 then 1 else 0) ∧
    evalInt env M₀ u12 = some (if t / 32 = 0 then 1 else 0) ∧
    evalInt env M₀ u14 = some ((t / 32 + 4 : ℕ) : ℤ) ∧
    evalInt env M₀ uAddr3 = some ((t % 32 + 4 : ℕ) : ℤ) := by
  have ht_ev : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [evalInt, SymTerm.evalVal, htid]
  have hu8 : evalInt env M₀ u8 = some ((t % 32 : ℕ) : ℤ) := by
    unfold u8
    rw [evalInt_rem_u32 ht_ev (by omega) (by omega) (by decide)]
    congr 1
  have hu10 : evalInt env M₀ u10 = some ((t / 32 : ℕ) : ℤ) := by
    unfold u10
    change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const ((5 : Nat) : ℤ))) = _
    rw [evalInt_shr32_u (k := 5) (by decide) ht_ev]
    congr 1; omega
  have hu11 : evalInt env M₀ u11 = some (if t / 32 ≠ 0 then 1 else 0) := by
    unfold u11
    rw [evalInt_setp_b hu10 (evalInt_const env M₀ 0)]
    simp only [Cmp.eval, ne_eq, decide_eq_true_eq]
    congr 1; split_ifs <;> omega
  have hu12 : evalInt env M₀ u12 = some (if t / 32 = 0 then 1 else 0) := by
    unfold u12
    rw [evalInt_pnot hu11]
    congr 1; split_ifs <;> omega
  have hu14 : evalInt env M₀ u14 = some ((t / 32 + 4 : ℕ) : ℤ) := by
    unfold u14
    rw [evalInt_add32 (bas := .b) hu10 (evalInt_const env M₀ 4)]
    congr 1; push_cast; omega
  have huA3 : evalInt env M₀ uAddr3 = some ((t % 32 + 4 : ℕ) : ℤ) := by
    unfold uAddr3
    rw [evalInt_add32 (bas := .b) hu8 (evalInt_const env M₀ 4)]
    congr 1; push_cast; omega
  exact ⟨hu8, hu10, hu11, hu12, hu14, huA3⟩

private theorem evalInt_guards_of_u3 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {P : Prop} [Decidable P]
    {t : ℕ} (hu3 : evalInt env M₀ u3 = some (if P then 1 else 0))
    (htid : env .tid = some (.int t)) (ht : t < 128) :
    evalInt env M₀ u13 = some (if P ∧ t = 0 then 1 else 0) ∧
    evalInt env M₀ u15 = some (if P ∧ t < 4 then 1 else 0) ∧
    evalInt env M₀ u16 = some (if P ∧ t % 32 = 0 ∧ t / 32 ≠ 0 then 1 else 0) := by
  obtain ⟨hu8, _, hu11, hu12, _, _⟩ := evalInt_tid_helpers (M₀ := M₀) htid ht
  have hne0 : evalInt env M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) u8 (.const 0)) =
      some (if t % 32 ≠ 0 then 1 else 0) := by
    rw [evalInt_setp_b hu8 (evalInt_const env M₀ 0)]
    simp only [Cmp.eval, ne_eq, decide_eq_true_eq]
    congr 1; split_ifs <;> omega
  have hlane0 : evalInt env M₀ (.app1 .pnot (.app2 (.setp .ne ⟨.b, .w32⟩) u8 (.const 0))) =
      some (if t % 32 = 0 then 1 else 0) := by
    rw [evalInt_pnot hne0]
    congr 1; split_ifs <;> omega
  have hu9 : evalInt env M₀ u9 = some (if P ∧ t % 32 = 0 then 1 else 0) := by
    unfold u9
    rw [evalInt_pbin_and hu3 hlane0]
    congr 1; by_cases hP : P <;> by_cases hm : t % 32 = 0 <;> simp [hP, hm]
  have hu13 : evalInt env M₀ u13 = some (if P ∧ t = 0 then 1 else 0) := by
    unfold u13
    rw [evalInt_pbin_and hu9 hu12]
    congr 1; by_cases hP : P <;> by_cases hm : t % 32 = 0 <;> by_cases hd : t / 32 = 0 <;>
      simp [hP, hm, hd] <;> omega
  have hgt3 : evalInt env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) u8 (.const 3)) =
      some (if 3 < t % 32 then 1 else 0) := by
    rw [evalInt_setp_u hu8 (evalInt_const env M₀ 3)]
    simp only [Cmp.eval, decide_eq_true_eq]
    congr 1; split_ifs <;> omega
  have hle3 : evalInt env M₀ (.app1 .pnot (.app2 (.setp .gt ⟨.u, .w32⟩) u8 (.const 3))) =
      some (if t % 32 ≤ 3 then 1 else 0) := by
    rw [evalInt_pnot hgt3]
    congr 1; split_ifs <;> omega
  have h3le3 : evalInt env M₀ (.app2 (.pbin .and) u3
      (.app1 .pnot (.app2 (.setp .gt ⟨.u, .w32⟩) u8 (.const 3)))) =
      some (if P ∧ t % 32 ≤ 3 then 1 else 0) := by
    rw [evalInt_pbin_and hu3 hle3]
    congr 1; by_cases hP : P <;> by_cases hle : t % 32 ≤ 3 <;> simp [hP, hle]
  have hu15 : evalInt env M₀ u15 = some (if P ∧ t < 4 then 1 else 0) := by
    unfold u15
    rw [evalInt_pbin_and h3le3 hu12]
    congr 1; by_cases hP : P <;> by_cases hle : t % 32 ≤ 3 <;> by_cases hd : t / 32 = 0 <;>
      simp [hP, hle, hd] <;> omega
  have hu16 : evalInt env M₀ u16 = some (if P ∧ t % 32 = 0 ∧ t / 32 ≠ 0 then 1 else 0) := by
    unfold u16
    rw [evalInt_pbin_and hu9 hu11]
    congr 1; by_cases hP : P <;> by_cases hm : t % 32 = 0 <;> by_cases hd : t / 32 = 0 <;>
      simp [hP, hm, hd]
  exact ⟨hu13, hu15, hu16⟩

private theorem evalInt_guards_safe {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : ℤ} {Lk t : ℕ}
    (hp : env (.param 180 .w32) = some (.int v))
    (hv : v % 2 ^ 32 = (Lk : ℤ)) (hLk : Lk ≤ 128)
    (htid : env .tid = some (.int t)) (ht : t < 128) :
    (HoldsIn env M₀ u13 → Lk ≠ 0 ∧ t = 0) ∧
    (HoldsIn env M₀ u15 → Lk ≠ 0 ∧ t < 4) ∧
    (HoldsIn env M₀ u16 → Lk ≠ 0 ∧ t % 32 = 0 ∧ 1 ≤ t / 32 ∧ t / 32 ≤ 3) := by
  obtain ⟨hu3, _⟩ := evalInt_u0_to_u6 (M₀ := M₀) hp hv hLk
  have hu3' : evalInt env M₀ u3 = some (if Lk ≠ 0 then 1 else 0) := by
    rw [hu3]; congr 1; split_ifs <;> omega
  obtain ⟨hu13, hu15, hu16⟩ := evalInt_guards_of_u3 hu3' htid ht
  refine ⟨?_, ?_, ?_⟩
  · intro hg; rw [holdsIn_iff_evalInt hu13] at hg; split_ifs at hg <;> omega
  · intro hg; rw [holdsIn_iff_evalInt hu15] at hg; split_ifs at hg <;> omega
  · intro hg; rw [holdsIn_iff_evalInt hu16] at hg; split_ifs at hg <;> omega

private theorem validIters_single_zero {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {t : ℕ} {iters : List (Nat × Nat)} {v : ℤ} {Lk : ℕ}
    (hload : MemRead.load L.param 180 Width.w32 = some (.int v))
    (hv : v % 2 ^ 32 = (Lk : ℤ)) (hLk : Lk ≤ 128) (hne : Lk ≠ 0)
    (hvi : DrfSummary.ValidIters (cutThreadEnv cuts L cid t) M₀ [(0, u6)] iters) :
    iters = [(0, 0)] := by
  obtain ⟨hmap, hbd⟩ := hvi
  cases iters with
  | nil => simp at hmap
  | cons p rest =>
    cases rest with
    | cons _ _ => simp at hmap
    | nil =>
      rcases p with ⟨d, k⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
      subst hmap
      obtain ⟨n, hn, hkn⟩ := hbd 0 u6 k (List.Mem.head _) (List.Mem.head _)
      have hp : iterListEnv (cutThreadEnv cuts L cid t) [(0, k)] (.param 180 .w32) = some (.int v) := by
        simp [iterListEnv, cutThreadEnv, withCutVal, threadEnv, hload]
      have hu6 := (evalInt_u0_to_u6 (M₀ := M₀) hp hv hLk).2 hne
      rw [hu6, Option.some.injEq] at hn
      subst hn
      have hk0 : k = 0 := by omega
      subst hk0; rfl

private theorem ordered_sub0_sub1 {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : ℕ}
    (h1 : a₁.epoch.loopChain = [{ loopId := 63, depth := 0, trips := u6, startSubEpoch := 0, doneSubEpoch := 0, doneIterDelta := 0, doneCond := SymTerm.const 1, totalLoopBars := 1, orderInBody := a₁.epoch.topOrder, beforeInnerLoops := [], afterInnerLoops := [], leadingBarGuard? := none }])
    (h2 : a₂.epoch.loopChain = [{ loopId := 63, depth := 0, trips := u6, startSubEpoch := 1, doneSubEpoch := 1, doneIterDelta := 0, doneCond := SymTerm.const 1, totalLoopBars := 1, orderInBody := a₂.epoch.topOrder, beforeInnerLoops := [], afterInnerLoops := [], leadingBarGuard? := none }])
    (ha1 : a₁.async = false := by rfl) (ha2 : a₂.async = false := by rfl) :
    DrfSummary.EpochOrderedInCta cuts L cid M₀ a₁ t₁ [(0, 0)] a₂ t₂ [(0, 0)] := by
  right; right; left
  refine ⟨ha1, ha2, ?_⟩
  rw [h1, h2]
  refine ⟨rfl, rfl, rfl, 0, 0, rfl, rfl, Or.inr (Or.inl ⟨?_, rfl, (by decide : (0 : ℕ) < 1)⟩)⟩
  simp [HoldsIn, SymTerm.evalVal]

private theorem disjoint_small_byte {a b : ℤ} (ha0 : 0 ≤ a) (ha8 : a < 8)
    (hb0 : 0 ≤ b) (hb8 : b < 8) (hne : a ≠ b) :
    DisjointMod 4294967296 a 1 b 1 :=
  disjointMod_of_nonoverlap ha0 (by decide) (by omega) hb0 (by decide) (by omega) (by omega)

private theorem occ_info_safe {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cuts : CutVal} {cid : Dim3}
    {v : ℤ} (hload : MemRead.load L.param 180 Width.w32 = some (.int v))
    (hv : v % 2 ^ 32 = (sz.Lk : ℤ)) (hSafe : sz.Lk ≤ 128)
    (k : Nat) (hk : k < 6) (t p : Nat) (it : List (Nat × Nat))
    (hocc : summary.ActiveSharedOcc L cid M₀ cuts (summary.sharedAccesses[k]'(by simpa [summary] using hk)) t p it) :
    t < 128 ∧ p = 0 ∧ it = [(0, 0)] ∧
    (k = 0 → t = 0 ∧ evalInt (accessValEnv cuts L cid t p it) M₀ (summary.sharedAccesses[k]'(by simpa [summary] using hk)).addr = some 0) ∧
    (k = 1 → t = 0 ∧ evalInt (accessValEnv cuts L cid t p it) M₀ (summary.sharedAccesses[k]'(by simpa [summary] using hk)).addr = some 4) ∧
    (k = 2 → t < 4 ∧ evalInt (accessValEnv cuts L cid t p it) M₀ (summary.sharedAccesses[k]'(by simpa [summary] using hk)).addr = some (t : ℤ)) ∧
    (k = 3 → t < 4 ∧ evalInt (accessValEnv cuts L cid t p it) M₀ (summary.sharedAccesses[k]'(by simpa [summary] using hk)).addr = some ((t + 4 : ℕ) : ℤ)) ∧
    (k = 4 → t % 32 = 0 ∧ 1 ≤ t / 32 ∧ t / 32 ≤ 3 ∧
      evalInt (accessValEnv cuts L cid t p it) M₀ (summary.sharedAccesses[k]'(by simpa [summary] using hk)).addr = some ((t / 32 : ℕ) : ℤ)) ∧
    (k = 5 → t % 32 = 0 ∧ 1 ≤ t / 32 ∧ t / 32 ≤ 3 ∧
      evalInt (accessValEnv cuts L cid t p it) M₀ (summary.sharedAccesses[k]'(by simpa [summary] using hk)).addr = some ((t / 32 + 4 : ℕ) : ℤ)) := by
  obtain ⟨ht, hp, hvi, hgd⟩ := hocc
  have hp_env : accessValEnv cuts L cid t p it (.param 180 .w32) = some (.int v) := by
    simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv, hload]
  have htid_env : accessValEnv cuts L cid t p it .tid = some (.int t) := by
    simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv]
  have hguards := evalInt_guards_safe (M₀ := M₀) hp_env hv hSafe htid_env ht
  have htids := evalInt_tid_helpers (M₀ := M₀) htid_env ht
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hp0 : p = 0 := by change p < 1 at hp; omega
    have ⟨hneLk, ht0⟩ := hguards.1 hgd
    have hit := validIters_single_zero hload hv hSafe hneLk hvi
    refine ⟨ht, hp0, hit, ?_, by omega, by omega, by omega, by omega, by omega⟩
    intro _; refine ⟨ht0, ?_⟩
    change evalInt (accessValEnv cuts L cid t p it) M₀ u10 = some 0
    rw [htids.2.1, ht0]; rfl
  · have hp0 : p = 0 := by change p < 1 at hp; omega
    have ⟨hneLk, ht0⟩ := hguards.1 hgd
    have hit := validIters_single_zero hload hv hSafe hneLk hvi
    refine ⟨ht, hp0, hit, by omega, ?_, by omega, by omega, by omega, by omega⟩
    intro _; refine ⟨ht0, ?_⟩
    change evalInt (accessValEnv cuts L cid t p it) M₀ u14 = some 4
    rw [htids.2.2.2.2.1, ht0]; rfl
  · have hp0 : p = 0 := by change p < 1 at hp; omega
    have ⟨hneLk, ht4⟩ := hguards.2.1 hgd
    have hit := validIters_single_zero hload hv hSafe hneLk hvi
    refine ⟨ht, hp0, hit, by omega, by omega, ?_, by omega, by omega, by omega⟩
    intro _; refine ⟨ht4, ?_⟩
    change evalInt (accessValEnv cuts L cid t p it) M₀ u8 = some (t : ℤ)
    rw [htids.1, Nat.mod_eq_of_lt (by omega)]
  · have hp0 : p = 0 := by change p < 1 at hp; omega
    have ⟨hneLk, ht4⟩ := hguards.2.1 hgd
    have hit := validIters_single_zero hload hv hSafe hneLk hvi
    refine ⟨ht, hp0, hit, by omega, by omega, by omega, ?_, by omega, by omega⟩
    intro _; refine ⟨ht4, ?_⟩
    change evalInt (accessValEnv cuts L cid t p it) M₀ uAddr3 = some ((t + 4 : ℕ) : ℤ)
    rw [htids.2.2.2.2.2, Nat.mod_eq_of_lt (by omega)]
  · have hp0 : p = 0 := by change p < 1 at hp; omega
    have ⟨hneLk, hmod, hlo, hhi⟩ := hguards.2.2 hgd
    have hit := validIters_single_zero hload hv hSafe hneLk hvi
    refine ⟨ht, hp0, hit, by omega, by omega, by omega, by omega, ?_, by omega⟩
    intro _; refine ⟨hmod, hlo, hhi, ?_⟩
    change evalInt (accessValEnv cuts L cid t p it) M₀ u10 = some ((t / 32 : ℕ) : ℤ)
    exact htids.2.1
  · have hp0 : p = 0 := by change p < 1 at hp; omega
    have ⟨hneLk, hmod, hlo, hhi⟩ := hguards.2.2 hgd
    have hit := validIters_single_zero hload hv hSafe hneLk hvi
    refine ⟨ht, hp0, hit, by omega, by omega, by omega, by omega, by omega, ?_⟩
    intro _; refine ⟨hmod, hlo, hhi, ?_⟩
    change evalInt (accessValEnv cuts L cid t p it) M₀ u14 = some ((t / 32 + 4 : ℕ) : ℤ)
    exact htids.2.2.2.2.1

/-- Intra-CTA shared-memory Data-Race-Freedom under `SafeFromIssue3195` (`sz.Lk ≤ 128`). -/
theorem shared_drf_safe :
    summary.SharedDataRaceFree (memSpec (𝕜 := ℝ)) params binding SafeFromIssue3195 := by
  have hpair_le : ∀ i < 6, ∀ j < 6, i ≤ j →
      summary.SharedPairSafe (memSpec (𝕜 := ℝ)) params binding SafeFromIssue3195 i j := by
    intro i hi j hj hij
    unfold DrfSummary.SharedPairSafe
    have hgi : summary.sharedAccesses[i]? = some (summary.sharedAccesses[i]'(by simpa [summary] using hi)) :=
      List.getElem?_eq_getElem (by simpa [summary] using hi)
    have hgj : summary.sharedAccesses[j]? = some (summary.sharedAccesses[j]'(by simpa [summary] using hj)) :=
      List.getElem?_eq_getElem (by simpa [summary] using hj)
    rw [hgi, hgj]
    intro hw L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne
    suffices h : DrfSummary.EpochOrderedInCta cuts L cid M₀ (summary.sharedAccesses[i]'(by simpa [summary] using hi)) t₁ it₁
        (summary.sharedAccesses[j]'(by simpa [summary] using hj)) t₂ it₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ (summary.sharedAccesses[i]'(by simpa [summary] using hi)).addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ (summary.sharedAccesses[j]'(by simpa [summary] using hj)).addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ (summary.sharedAccesses[i]'(by simpa [summary] using hi)).bytes
            addr₂ (summary.sharedAccesses[j]'(by simpa [summary] using hj)).bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁)
            (summary.sharedAccesses[i]'(by simpa [summary] using hi)) addr₁
            (accessValEnv cuts L cid t₂ p₂ it₂) (summary.sharedAccesses[j]'(by simpa [summary] using hj)) addr₂) from
      h.imp Or.inl id
    obtain ⟨v, hload, hv⟩ := extract_seqlen_k hpre hSafe
    have hi_c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    have hj_c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hi_c with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hj_c with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try omega
    all_goals try (exfalso; rcases hw with hw | hw <;> exact Bool.noConfusion hw)
    -- (0, 0)
    · have ⟨_, hp1, hit1, h01, _⟩ := occ_info_safe hload hv hSafe 0 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, hp2, hit2, h02, _⟩ := occ_info_safe hload hv hSafe 0 (by decide) t₂ p₂ it₂ hocc₂
      have ht1 := (h01 rfl).1; have ht2 := (h02 rfl).1
      subst hp1 hp2 hit1 hit2 ht1 ht2; exact absurd rfl hne
    -- (0, 1)
    · have ⟨_, _, _, h01, _⟩ := occ_info_safe hload hv hSafe 0 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, _, _, h12, _⟩ := occ_info_safe hload hv hSafe 1 (by decide) t₂ p₂ it₂ hocc₂
      right; intro a1 a2 ha1 ha2
      rw [(h01 rfl).2, Option.some.injEq] at ha1; rw [(h12 rfl).2, Option.some.injEq] at ha2
      subst ha1 ha2; exact Or.inl (disjoint_small_byte (by omega) (by omega) (by omega) (by omega) (by omega))
    -- (0, 2)
    · have ⟨_, _, hit1, _⟩ := occ_info_safe hload hv hSafe 0 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, hit2, _⟩ := occ_info_safe hload hv hSafe 2 (by decide) t₂ p₂ it₂ hocc₂
      subst hit1 hit2; exact Or.inl (ordered_sub0_sub1 rfl rfl)
    -- (0, 3)
    · have ⟨_, _, hit1, _⟩ := occ_info_safe hload hv hSafe 0 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, hit2, _⟩ := occ_info_safe hload hv hSafe 3 (by decide) t₂ p₂ it₂ hocc₂
      subst hit1 hit2; exact Or.inl (ordered_sub0_sub1 rfl rfl)
    -- (0, 4)
    · have ⟨_, _, _, h01, _⟩ := occ_info_safe hload hv hSafe 0 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, _, _, _, _, _, h42, _⟩ := occ_info_safe hload hv hSafe 4 (by decide) t₂ p₂ it₂ hocc₂
      obtain ⟨_, hlo, hhi, hev2⟩ := h42 rfl
      right; intro a1 a2 ha1 ha2
      rw [(h01 rfl).2, Option.some.injEq] at ha1; rw [hev2, Option.some.injEq] at ha2
      subst ha1 ha2; exact Or.inl (disjoint_small_byte (by omega) (by omega) (by omega) (by omega) (by omega))
    -- (0, 5)
    · have ⟨_, _, _, h01, _⟩ := occ_info_safe hload hv hSafe 0 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, _, _, _, _, _, _, h52⟩ := occ_info_safe hload hv hSafe 5 (by decide) t₂ p₂ it₂ hocc₂
      obtain ⟨_, hlo, hhi, hev2⟩ := h52 rfl
      right; intro a1 a2 ha1 ha2
      rw [(h01 rfl).2, Option.some.injEq] at ha1; rw [hev2, Option.some.injEq] at ha2
      subst ha1 ha2; exact Or.inl (disjoint_small_byte (by omega) (by omega) (by omega) (by omega) (by omega))
    -- (1, 1)
    · have ⟨_, hp1, hit1, _, h11, _⟩ := occ_info_safe hload hv hSafe 1 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, hp2, hit2, _, h12, _⟩ := occ_info_safe hload hv hSafe 1 (by decide) t₂ p₂ it₂ hocc₂
      have ht1 := (h11 rfl).1; have ht2 := (h12 rfl).1
      subst hp1 hp2 hit1 hit2 ht1 ht2; exact absurd rfl hne
    -- (1, 2)
    · have ⟨_, _, hit1, _⟩ := occ_info_safe hload hv hSafe 1 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, hit2, _⟩ := occ_info_safe hload hv hSafe 2 (by decide) t₂ p₂ it₂ hocc₂
      subst hit1 hit2; exact Or.inl (ordered_sub0_sub1 rfl rfl)
    -- (1, 3)
    · have ⟨_, _, hit1, _⟩ := occ_info_safe hload hv hSafe 1 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, hit2, _⟩ := occ_info_safe hload hv hSafe 3 (by decide) t₂ p₂ it₂ hocc₂
      subst hit1 hit2; exact Or.inl (ordered_sub0_sub1 rfl rfl)
    -- (1, 4)
    · have ⟨_, _, _, _, h11, _⟩ := occ_info_safe hload hv hSafe 1 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, _, _, _, _, _, h42, _⟩ := occ_info_safe hload hv hSafe 4 (by decide) t₂ p₂ it₂ hocc₂
      obtain ⟨_, hlo, hhi, hev2⟩ := h42 rfl
      right; intro a1 a2 ha1 ha2
      rw [(h11 rfl).2, Option.some.injEq] at ha1; rw [hev2, Option.some.injEq] at ha2
      subst ha1 ha2; exact Or.inl (disjoint_small_byte (by omega) (by omega) (by omega) (by omega) (by omega))
    -- (1, 5)
    · have ⟨_, _, _, _, h11, _⟩ := occ_info_safe hload hv hSafe 1 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, _, _, _, _, _, _, h52⟩ := occ_info_safe hload hv hSafe 5 (by decide) t₂ p₂ it₂ hocc₂
      obtain ⟨_, hlo, hhi, hev2⟩ := h52 rfl
      right; intro a1 a2 ha1 ha2
      rw [(h11 rfl).2, Option.some.injEq] at ha1; rw [hev2, Option.some.injEq] at ha2
      subst ha1 ha2; exact Or.inl (disjoint_small_byte (by omega) (by omega) (by omega) (by omega) (by omega))
    -- (2, 4)
    · have ⟨_, _, hit1, _⟩ := occ_info_safe hload hv hSafe 2 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, hit2, _⟩ := occ_info_safe hload hv hSafe 4 (by decide) t₂ p₂ it₂ hocc₂
      subst hit1 hit2; exact Or.inl (ordered_sub0_sub1 rfl rfl).symm
    -- (2, 5)
    · have ⟨_, _, hit1, _⟩ := occ_info_safe hload hv hSafe 2 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, hit2, _⟩ := occ_info_safe hload hv hSafe 5 (by decide) t₂ p₂ it₂ hocc₂
      subst hit1 hit2; exact Or.inl (ordered_sub0_sub1 rfl rfl).symm
    -- (3, 4)
    · have ⟨_, _, hit1, _⟩ := occ_info_safe hload hv hSafe 3 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, hit2, _⟩ := occ_info_safe hload hv hSafe 4 (by decide) t₂ p₂ it₂ hocc₂
      subst hit1 hit2; exact Or.inl (ordered_sub0_sub1 rfl rfl).symm
    -- (3, 5)
    · have ⟨_, _, hit1, _⟩ := occ_info_safe hload hv hSafe 3 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, hit2, _⟩ := occ_info_safe hload hv hSafe 5 (by decide) t₂ p₂ it₂ hocc₂
      subst hit1 hit2; exact Or.inl (ordered_sub0_sub1 rfl rfl).symm
    -- (4, 4)
    · have ⟨_, hp1, hit1, _, _, _, _, h41, _⟩ := occ_info_safe hload hv hSafe 4 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, hp2, hit2, _, _, _, _, h42, _⟩ := occ_info_safe hload hv hSafe 4 (by decide) t₂ p₂ it₂ hocc₂
      obtain ⟨hm1, hlo1, hhi1, hev1⟩ := h41 rfl
      obtain ⟨hm2, hlo2, hhi2, hev2⟩ := h42 rfl
      have ht_ne : t₁ ≠ t₂ := fun h => hne (by subst hp1 hp2 hit1 hit2 h; rfl)
      right; intro a1 a2 ha1 ha2
      rw [hev1, Option.some.injEq] at ha1; rw [hev2, Option.some.injEq] at ha2
      subst ha1 ha2; exact Or.inl (disjoint_small_byte (by omega) (by omega) (by omega) (by omega) (by omega))
    -- (4, 5)
    · have ⟨_, _, _, _, _, _, _, h41, _⟩ := occ_info_safe hload hv hSafe 4 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, _, _, _, _, _, _, _, h52⟩ := occ_info_safe hload hv hSafe 5 (by decide) t₂ p₂ it₂ hocc₂
      obtain ⟨_, hlo1, hhi1, hev1⟩ := h41 rfl
      obtain ⟨_, hlo2, hhi2, hev2⟩ := h52 rfl
      right; intro a1 a2 ha1 ha2
      rw [hev1, Option.some.injEq] at ha1; rw [hev2, Option.some.injEq] at ha2
      subst ha1 ha2; exact Or.inl (disjoint_small_byte (by omega) (by omega) (by omega) (by omega) (by omega))
    -- (5, 5)
    · have ⟨_, hp1, hit1, _, _, _, _, _, h51⟩ := occ_info_safe hload hv hSafe 5 (by decide) t₁ p₁ it₁ hocc₁
      have ⟨_, hp2, hit2, _, _, _, _, _, h52⟩ := occ_info_safe hload hv hSafe 5 (by decide) t₂ p₂ it₂ hocc₂
      obtain ⟨hm1, hlo1, hhi1, hev1⟩ := h51 rfl
      obtain ⟨hm2, hlo2, hhi2, hev2⟩ := h52 rfl
      have ht_ne : t₁ ≠ t₂ := fun h => hne (by subst hp1 hp2 hit1 hit2 h; rfl)
      right; intro a1 a2 ha1 ha2
      rw [hev1, Option.some.injEq] at ha1; rw [hev2, Option.some.injEq] at ha2
      subst ha1 ha2; exact Or.inl (disjoint_small_byte (by omega) (by omega) (by omega) (by omega) (by omega))
  intro i hi j hj
  have hi6 : i < 6 := by simpa [summary] using hi
  have hj6 : j < 6 := by simpa [summary] using hj
  rcases le_or_gt i j with hij | hji
  · exact hpair_le i hi6 j hj6 hij
  · exact DrfSummary.sharedPairSafe_symm (hpair_le j hj6 i hi6 (le_of_lt hji))

/-- Master kernel-instantiated Data-Race-Freedom & DRF-SC theorem under `SafeFromIssue3195` (`sz.Lk ≤ 128`). -/
theorem drf_holds_safe :
    summary.DataRaceFreeUnder (memSpec (𝕜 := ℝ)) params binding SafeFromIssue3195 :=
  summary.dataRaceFreeUnder_of_parts cta_sync_deadlock_free_safe shared_drf_safe global_one_writer_safe

/-! ## 4. Formal Counterexample Disproofs (FlashAttention Issue #3195 at `Lk = 256`) -/

section Issue3195Counterexample

private def sz3195 : Sizes :=
  { B := 1, H := 1, Lq := 128, Lk := 256, tileM := 128, tileN := 128 }

private def state3195 : (memSpec (𝕜 := ℝ)).State sz3195 :=
  { mask_block_idx := fun _ _ _ _ => 0
    full_block_idx := some (fun _ _ _ _ => 0) }

private def in3195 : (memSpec (𝕜 := ℝ)).In sz3195 :=
  { compute_full_blocks := true, use_fast_sampling := false }

private def paramMem3195 : Mem ℝ :=
  (Mem.empty : Mem ℝ)
    |>.wr 0   (some ⟨.w64, .int 16384⟩)
    |>.wr 8   (some ⟨.w32, .int 1⟩)
    |>.wr 12  (some ⟨.w32, .int 1⟩)
    |>.wr 16  (some ⟨.w32, .int 1⟩)
    |>.wr 24  (some ⟨.w64, .int 1⟩)
    |>.wr 32  (some ⟨.w64, .int 1⟩)
    |>.wr 40  (some ⟨.w64, .int 4096⟩)
    |>.wr 48  (some ⟨.w32, .int 1⟩)
    |>.wr 52  (some ⟨.w32, .int 1⟩)
    |>.wr 56  (some ⟨.w32, .int 1⟩)
    |>.wr 60  (some ⟨.w32, .int 2⟩)
    |>.wr 64  (some ⟨.w64, .int 2⟩)
    |>.wr 72  (some ⟨.w64, .int 2⟩)
    |>.wr 80  (some ⟨.w64, .int 2⟩)
    |>.wr 88  (some ⟨.w64, .int 32768⟩)
    |>.wr 96  (some ⟨.w32, .int 1⟩)
    |>.wr 100 (some ⟨.w32, .int 1⟩)
    |>.wr 104 (some ⟨.w32, .int 1⟩)
    |>.wr 112 (some ⟨.w64, .int 1⟩)
    |>.wr 120 (some ⟨.w64, .int 1⟩)
    |>.wr 128 (some ⟨.w64, .int 8192⟩)
    |>.wr 136 (some ⟨.w32, .int 1⟩)
    |>.wr 140 (some ⟨.w32, .int 1⟩)
    |>.wr 144 (some ⟨.w32, .int 1⟩)
    |>.wr 148 (some ⟨.w32, .int 2⟩)
    |>.wr 152 (some ⟨.w64, .int 2⟩)
    |>.wr 160 (some ⟨.w64, .int 2⟩)
    |>.wr 168 (some ⟨.w64, .int 2⟩)
    |>.wr 176 (some ⟨.w32, .int 128⟩)
    |>.wr 180 (some ⟨.w32, .int 256⟩)
    |>.wr 184 (some ⟨.w32, .int 1⟩)

private def launch3195 : Launch ℝ :=
  { nctaid := ⟨1, 1, 1⟩
    ntid := some ⟨128, 1, 1⟩
    gridid := 0
    param := paramMem3195 }

private def mem3195 : Mem ℝ :=
  (Mem.empty : Mem ℝ)
    |>.wr 4096 (some ⟨.w32, .int 0⟩)
    |>.wr 4100 (some ⟨.w32, .int 0⟩)
    |>.wr 8192 (some ⟨.w32, .int 0⟩)
    |>.wr 8196 (some ⟨.w32, .int 0⟩)

private theorem mem3195_rd_cases (a : Addr) (c : Cell ℝ) (h : mem3195.rd a = some c) :
    c = ⟨.w32, .int 0⟩ := by
  unfold mem3195 at h
  by_cases h1 : 8196 = a
  · subst h1; rw [Mem.rd_wr_eq] at h; exact Option.some.inj h.symm
  · rw [Mem.rd_wr_ne _ _ h1] at h
    by_cases h2 : 8192 = a
    · subst h2; rw [Mem.rd_wr_eq] at h; exact Option.some.inj h.symm
    · rw [Mem.rd_wr_ne _ _ h2] at h
      by_cases h3 : 4100 = a
      · subst h3; rw [Mem.rd_wr_eq] at h; exact Option.some.inj h.symm
      · rw [Mem.rd_wr_ne _ _ h3] at h
        by_cases h4 : 4096 = a
        · subst h4; rw [Mem.rd_wr_eq] at h; exact Option.some.inj h.symm
        · rw [Mem.rd_wr_ne _ _ h4, Mem.rd_empty] at h; nomatch h

private theorem rd_wr_int_preserves {m : Mem ℝ} {a₀ : Addr} {w₀ : Width} {z₀ : ℤ}
    (hz : 0 ≤ z₀ ∧ z₀ < 2 ^ w₀.bits)
    (hm : ∀ a c, m.rd a = some c → (∀ z, c.v = .int z → 0 ≤ z ∧ z < 2 ^ c.w.bits) ∧ (∀ lo hi, c.v ≠ .pair lo hi)) :
    ∀ a c, (m.wr a₀ (some ⟨w₀, .int z₀⟩)).rd a = some c →
      (∀ z, c.v = .int z → 0 ≤ z ∧ z < 2 ^ c.w.bits) ∧ (∀ lo hi, c.v ≠ .pair lo hi) := by
  intro a c h
  by_cases ha : a₀ = a
  · subst ha; rw [Mem.rd_wr_eq] at h; injection h with hc; subst hc
    exact ⟨fun z hze => by injection hze with e; subst e; exact hz, fun _ _ hp => by cases hp⟩
  · rw [Mem.rd_wr_ne _ _ ha] at h; exact hm a c h

private theorem memIntFits_of_noPair (m : Mem ℝ)
    (hm : ∀ a c, m.rd a = some c →
      (∀ z, c.v = .int z → 0 ≤ z ∧ z < 2 ^ c.w.bits) ∧ (∀ lo hi, c.v ≠ .pair lo hi)) :
    MemIntFits m := by
  intro a w z hload
  have hor_split : ∀ {o1 o2 : Option (Val ℝ)}, (o1 <|> o2) = some (.int z) →
      o1 = some (.int z) ∨ o2 = some (.int z) := by
    intro o1 o2 h; cases o1 with | none => exact Or.inr h | some v => exact Or.inl h
  unfold MemRead.load at hload
  rcases hor_split hload with h1 | h2345
  · unfold MemRead.cellAt? at h1; rw [Mem.memRead_rd] at h1
    cases hrd : m.rd a with
    | none => simp [hrd] at h1
    | some c =>
      simp only [hrd] at h1
      split_ifs at h1 with hweq
      subst hweq; simp only [Option.some.injEq] at h1
      exact (hm a c hrd).1 z h1
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2
      simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2; cases w <;> decide
    · rcases hor_split h345 with h3 | h45
      · cases hw : w.half? with
        | none => simp [hw] at h3
        | some hw' =>
          simp only [hw, Option.bind_eq_bind, Option.bind_some] at h3
          cases hlo : MemRead.cellAt? m a hw' <;> simp only [hlo, Option.bind_some, Option.bind_none, reduceCtorEq] at h3
          cases hhi : MemRead.cellAt? m (a + hw'.bytes) hw' <;> simp [hhi] at h3
      · rcases hor_split h45 with h4 | h5
        · obtain ⟨_, ⟨d, cw⟩, _, hw_eq, hfn, _⟩ := List.findSome?_eq_some_iff.mp h4
          have hmem_w : (d, cw) ∈ w.wider := by rw [hw_eq]; simp
          have hd_pos : ∃ d', d = d' + 1 := by
            cases w <;> simp only [Width.wider, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_w <;>
              rcases hmem_w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
          obtain ⟨d', rfl⟩ := hd_pos
          dsimp only at hfn; split_ifs at hfn
          unfold MemRead.cellAt? at hfn; rw [Mem.memRead_rd] at hfn
          cases hrd : m.rd (a - a % cw.bytes) with
          | none => simp [hrd] at hfn
          | some c =>
            simp only [hrd] at hfn
            split_ifs at hfn
            · cases hv : c.v with
              | int _v =>
                simp only [hv, Option.bind_some, Val.partAt, Val.intSliceAt, Option.none_or, Option.orElse_eq_orElse, Option.orElse_eq_or] at hfn
                split_ifs at hfn
                simp only [Option.some.injEq, Val.int.injEq] at hfn
                subst hfn
                exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
              | num _ _ => simp [hv, Val.partAt, Val.intSliceAt] at hfn
              | pair lo hi => exact absurd hv ((hm _ c hrd).2 lo hi)
            · simp at hfn
        · have h5_unfold : MemRead.loadParts m 4 a w =
              (do let hw' ← w.half?
                  let v1 ← MemRead.cellAt? m a hw' <|> MemRead.loadParts m 3 a hw'
                  let v2 ← MemRead.cellAt? m (a + hw'.bytes) hw' <|> MemRead.loadParts m 3 (a + hw'.bytes) hw'
                  pure (v1.pair v2)) := rfl
          rw [h5_unfold] at h5
          cases hw : w.half? with
          | none => simp [hw] at h5
          | some hw' =>
            simp only [hw, Option.bind_eq_bind, Option.bind_some] at h5
            cases hp1 : (MemRead.cellAt? m a hw' <|> MemRead.loadParts m 3 a hw') <;>
              simp only [hp1, Option.bind_some, Option.bind_none, reduceCtorEq] at h5
            cases hp2 : (MemRead.cellAt? m (a + hw'.bytes) hw' <|> MemRead.loadParts m 3 (a + hw'.bytes) hw') <;>
              simp [hp2] at h5

private theorem mem3195_intFits : MemIntFits mem3195 := by
  apply memIntFits_of_noPair
  unfold mem3195
  repeat (apply rd_wr_int_preserves (by decide))
  intro a c h; rw [Mem.rd_empty] at h; nomatch h

private theorem param3195_intFits : MemIntFits launch3195.param := by
  apply memIntFits_of_noPair
  unfold launch3195 paramMem3195
  dsimp only
  repeat (apply rd_wr_int_preserves (by decide))
  intro a c h; rw [Mem.rd_empty] at h; nomatch h

private theorem load_of_rd_int {M : Mem ℝ} {a : Addr} {w : Width} {z : ℤ}
    (h : M.rd a = some ⟨w, .int z⟩) :
    MemRead.load M a w = some (.int z) ∧ MemRead.intAt? M a w = some z := by
  have hcell : MemRead.cellAt? M a w = some (.int z) := by
    simp [MemRead.cellAt?, Mem.memRead_rd, h]
  have hload : MemRead.load M a w = some (.int z) := by
    unfold MemRead.load; rw [hcell]; rfl
  exact ⟨hload, by simp [MemRead.intAt?, hload]⟩

private theorem param3195_rd :
    paramMem3195.rd 40  = some ⟨.w64, .int 4096⟩ ∧
    paramMem3195.rd 48  = some ⟨.w32, .int 1⟩ ∧
    paramMem3195.rd 52  = some ⟨.w32, .int 1⟩ ∧
    paramMem3195.rd 56  = some ⟨.w32, .int 1⟩ ∧
    paramMem3195.rd 60  = some ⟨.w32, .int 2⟩ ∧
    paramMem3195.rd 64  = some ⟨.w64, .int 2⟩ ∧
    paramMem3195.rd 72  = some ⟨.w64, .int 2⟩ ∧
    paramMem3195.rd 80  = some ⟨.w64, .int 2⟩ ∧
    paramMem3195.rd 128 = some ⟨.w64, .int 8192⟩ ∧
    paramMem3195.rd 152 = some ⟨.w64, .int 2⟩ ∧
    paramMem3195.rd 160 = some ⟨.w64, .int 2⟩ ∧
    paramMem3195.rd 168 = some ⟨.w64, .int 2⟩ ∧
    paramMem3195.rd 176 = some ⟨.w32, .int 128⟩ ∧
    paramMem3195.rd 180 = some ⟨.w32, .int 256⟩ ∧
    paramMem3195.rd 184 = some ⟨.w32, .int 1⟩ := by
  simp only [paramMem3195, Mem.rd_wr_ne, Mem.rd_wr_eq, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self]

private theorem mem3195_rd :
    mem3195.rd 4096 = some ⟨.w32, .int 0⟩ ∧
    mem3195.rd 4100 = some ⟨.w32, .int 0⟩ ∧
    mem3195.rd 8192 = some ⟨.w32, .int 0⟩ ∧
    mem3195.rd 8196 = some ⟨.w32, .int 0⟩ := by
  simp only [mem3195, Mem.rd_wr_ne, Mem.rd_wr_eq, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self]

private theorem pre_3195 :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz3195) params binding launch3195).pre
      state3195 in3195 mem3195 := by
  obtain ⟨r40, r48, r52, r56, r60, r64, r72, r80, r128, r152, r160, r168, r176, r180, r184⟩ := param3195_rd
  obtain ⟨m4096, m4100, m8192, m8196⟩ := mem3195_rd
  have i40  : MemRead.intAt? launch3195.param 40  .w64 = some 4096 := (load_of_rd_int r40).2
  have i48  : MemRead.intAt? launch3195.param 48  .w32 = some 1    := (load_of_rd_int r48).2
  have i52  : MemRead.intAt? launch3195.param 52  .w32 = some 1    := (load_of_rd_int r52).2
  have i56  : MemRead.intAt? launch3195.param 56  .w32 = some 1    := (load_of_rd_int r56).2
  have i60  : MemRead.intAt? launch3195.param 60  .w32 = some 2    := (load_of_rd_int r60).2
  have i64  : MemRead.intAt? launch3195.param 64  .w64 = some 2    := (load_of_rd_int r64).2
  have i72  : MemRead.intAt? launch3195.param 72  .w64 = some 2    := (load_of_rd_int r72).2
  have i80  : MemRead.intAt? launch3195.param 80  .w64 = some 2    := (load_of_rd_int r80).2
  have i128 : MemRead.intAt? launch3195.param 128 .w64 = some 8192 := (load_of_rd_int r128).2
  have i152 : MemRead.intAt? launch3195.param 152 .w64 = some 2    := (load_of_rd_int r152).2
  have i160 : MemRead.intAt? launch3195.param 160 .w64 = some 2    := (load_of_rd_int r160).2
  have i168 : MemRead.intAt? launch3195.param 168 .w64 = some 2    := (load_of_rd_int r168).2
  have i176 : MemRead.intAt? launch3195.param 176 .w32 = some 128  := (load_of_rd_int r176).2
  have i180 : MemRead.intAt? launch3195.param 180 .w32 = some 256  := (load_of_rd_int r180).2
  have i184 : MemRead.intAt? launch3195.param 184 .w32 = some 1    := (load_of_rd_int r184).2
  have lm4096 := (load_of_rd_int m4096).1
  have lm4100 := (load_of_rd_int m4100).1
  have lm8192 := (load_of_rd_int m8192).1
  have lm8196 := (load_of_rd_int m8196).1
  have h_sh0 : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.shape").get (Layout.Expr.lit 0)).toString =
      "blocksparse_tensors.mask_block_idx.shape[0]" := rfl
  have h_sh1 : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.shape").get (Layout.Expr.lit 1)).toString =
      "blocksparse_tensors.mask_block_idx.shape[1]" := rfl
  have h_sh2 : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.shape").get (Layout.Expr.lit 2)).toString =
      "blocksparse_tensors.mask_block_idx.shape[2]" := rfl
  have h_sh3 : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.shape").get (Layout.Expr.lit 3)).toString =
      "blocksparse_tensors.mask_block_idx.shape[3]" := rfl
  have h_tm0 : ((Layout.Expr.var "tile_mn").get (Layout.Expr.lit 0)).toString = "tile_mn[0]" := rfl
  have h_tm1 : ((Layout.Expr.var "tile_mn").get (Layout.Expr.lit 1)).toString = "tile_mn[1]" := rfl
  have h_ms0 : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride").get (Layout.Expr.lit 0)).toString =
      "blocksparse_tensors.mask_block_idx.stride[0]" := rfl
  have h_ms1 : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride").get (Layout.Expr.lit 1)).toString =
      "blocksparse_tensors.mask_block_idx.stride[1]" := rfl
  have h_ms2 : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride").get (Layout.Expr.lit 2)).toString =
      "blocksparse_tensors.mask_block_idx.stride[2]" := rfl
  have h_ms3 : ((Layout.Expr.var "blocksparse_tensors.mask_block_idx.stride").get (Layout.Expr.lit 3)).toString =
      "blocksparse_tensors.mask_block_idx.stride[3]" := rfl
  have h_fs0 : ((Layout.Expr.var "blocksparse_tensors.full_block_idx.stride").get (Layout.Expr.lit 0)).toString =
      "blocksparse_tensors.full_block_idx.stride[0]" := rfl
  have h_fs1 : ((Layout.Expr.var "blocksparse_tensors.full_block_idx.stride").get (Layout.Expr.lit 1)).toString =
      "blocksparse_tensors.full_block_idx.stride[1]" := rfl
  have h_fs2 : ((Layout.Expr.var "blocksparse_tensors.full_block_idx.stride").get (Layout.Expr.lit 2)).toString =
      "blocksparse_tensors.full_block_idx.stride[2]" := rfl
  have h_fs3 : ((Layout.Expr.var "blocksparse_tensors.full_block_idx.stride").get (Layout.Expr.lit 3)).toString =
      "blocksparse_tensors.full_block_idx.stride[3]" := rfl
  have hgx : launch3195.nctaid.x = 1 := rfl
  have hgy : launch3195.nctaid.y = 1 := rfl
  have hgz : launch3195.nctaid.z = 1 := rfl
  dsimp (config := { instances := true }) only [MemSpec.of, memSpec, BlockSparsityKernel_spec,
    LoweredSpec.of, Spec.Lowering.lower, sz3195, state3195, in3195]
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  intro view hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
      h_sh0, h_sh1, h_sh2, h_sh3, h_tm0, h_tm1, i48, i52, i56, i60, i176, i180, i184,
      signedBits, Width.bits, Option.isSome_some, Spec.Lowering.Tolerance.elemHolds_none, SrcValue.Same]
    try decide
    done)
  -- Grid view (shape [3])
  · refine (Spec.Lowering.Tolerance.holds_none _ _ _ _).mpr ?_
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Shape.forall_index_dim]; intro k
    rw [Spec.Shape.forall_index_scalar]
    obtain ⟨kv, hkv⟩ := k
    have hk3 : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
    rcases hk3 with rfl | rfl | rfl <;> (
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        h_sh0, h_sh1, h_sh2, hgx, hgy, hgz, i48, i52, i56,
        signedBits, Width.bits, Option.isSome_some, Spec.Lowering.Tolerance.elemHolds_none, SrcValue.Same]
      try decide)
  -- `mask_block_idx` (shape [1, 1, 1, 2])
  · refine (Spec.Lowering.Tolerance.holds_none _ _ _ _).mpr ?_
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Shape.forall_index_dim]; intro b
    rw [Spec.Shape.forall_index_dim]; intro h
    rw [Spec.Shape.forall_index_dim]; intro m
    rw [Spec.Shape.forall_index_dim]; intro r
    rw [Spec.Shape.forall_index_scalar]
    obtain ⟨bv, hbv⟩ := b; obtain rfl : bv = 0 := by omega
    obtain ⟨hv, hhv⟩ := h; obtain rfl : hv = 0 := by omega
    obtain ⟨mv, hmv⟩ := m; obtain rfl : mv = 0 := by dsimp [Tensor.cdiv] at hmv; omega
    obtain ⟨rv, hrv⟩ := r; have hr2 : rv = 0 ∨ rv = 1 := by dsimp [Tensor.cdiv] at hrv; omega
    rcases hr2 with rfl | rfl <;> (
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        h_ms0, h_ms1, h_ms2, h_ms3, i40, i64, i72, i80, lm4096, lm4100,
        signedBits, Width.bits, Option.isSome_some, Spec.Lowering.deref, Spec.Lowering.read,
        SrcType.ptxWidth, SrcType.decode, Spec.Lowering.Tolerance.elemHolds_none, SrcValue.Same]
      try decide)
  -- `full_block_idx` (shape [1, 1, 1, 2])
  · refine (Spec.Lowering.Tolerance.holds_none _ _ _ _).mpr ?_
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Option.entries, HasEntries.entriesOf]
    rw [Spec.Shape.forall_index_dim]; intro b
    rw [Spec.Shape.forall_index_dim]; intro h
    rw [Spec.Shape.forall_index_dim]; intro m
    rw [Spec.Shape.forall_index_dim]; intro r
    rw [Spec.Shape.forall_index_scalar]
    obtain ⟨bv, hbv⟩ := b; obtain rfl : bv = 0 := by omega
    obtain ⟨hv, hhv⟩ := h; obtain rfl : hv = 0 := by omega
    obtain ⟨mv, hmv⟩ := m; obtain rfl : mv = 0 := by dsimp [Tensor.cdiv] at hmv; omega
    obtain ⟨rv, hrv⟩ := r; have hr2 : rv = 0 ∨ rv = 1 := by dsimp [Tensor.cdiv] at hrv; omega
    have hs0 : Spec.Lowering.srcValue (𝕜 := ℝ) (some (0 : ℤ)) = some (.int 0) :=
      (dite_eq_left_of_eq_true (eq_self _)).trans rfl
    rcases hr2 with rfl | rfl <;> (
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding,
        h_fs0, h_fs1, h_fs2, h_fs3, i128, i152, i160, i168, lm8192, lm8196,
        signedBits, Width.bits, Option.isSome_some, Spec.Lowering.deref, Spec.Lowering.read,
        SrcType.ptxWidth, SrcType.decode, Spec.Lowering.Tolerance.elemHolds_none, SrcValue.Same]
      simp [Spec.Lowering.absent, hs0])

/-- **Formal Counterexample Disproof (FlashAttention Issue #3195)**:
proves `¬ summary.SharedDataRaceFree (memSpec (𝕜 := ℝ)) params binding`.
At `B = 1, H = 1, Lq = 128, Lk = 256, tileM = 128, tileN = 128`, the key-block loop runs
`t6 = 2` iterations (`k ∈ {0, 1}`). In CTA `⟨0, 0, 0⟩`:
- `summary.sharedAccesses[2]` (READ, warp 0 thread `t₁ = 1`, iter `0`, `doneSubEpoch = 1`)
  reads shared byte `1`;
- `summary.sharedAccesses[4]` (WRITE, warp 1 thread `t₂ = 32`, iter `1`, `startSubEpoch = 0`)
  overwrites shared byte `1`;
with zero barriers between `(iter = 0, subEpoch = 1)` and `(iter = 1, subEpoch = 0)`
(`(1 - 1) + (1 - 0 - 1) * 1 + 0 = 0 < 1`). -/
theorem not_shared_drf_issue3195 :
    ¬ summary.SharedDataRaceFree (memSpec (𝕜 := ℝ)) params binding := by
  intro hDrf
  have hpair := hDrf 2 (by decide) 4 (by decide)
  unfold DrfSummary.SharedPairSafe at hpair
  have ha1 : summary.sharedAccesses[2]? = some summary.sharedAccesses[2] := List.getElem?_eq_getElem (by decide)
  have ha2 : summary.sharedAccesses[4]? = some summary.sharedAccesses[4] := List.getElem?_eq_getElem (by decide)
  rw [ha1, ha2] at hpair
  have hL : summary.sync.LaunchFits (memSpec (𝕜 := ℝ)).block launch3195 :=
    ⟨rfl, by decide, by decide, by decide, by decide, param3195_intFits⟩
  have hS : (memSpec (𝕜 := ℝ)).Specialized launch3195 := fun _ hd => nomatch hd
  have hcuts : summary.sync.CutValSatisfies launch3195 mem3195 zeroCutVal := by
    intro f hf; simp [summary] at hf
  have hload180 : MemRead.load launch3195.param 180 Width.w32 = some (.int 256) :=
    (load_of_rd_int param3195_rd.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hocc1 : summary.ActiveSharedOcc launch3195 ⟨0, 0, 0⟩ mem3195 zeroCutVal
      summary.sharedAccesses[2] 1 0 [(0, 0)] := by
    refine ⟨by decide, by decide, ⟨by decide, ?_⟩, ?_⟩
    · intro d trips k hm hk
      change (d, trips) ∈ [(0, u6)] at hm
      simp only [List.mem_singleton, Prod.mk.injEq] at hm hk
      rcases hm with ⟨rfl, rfl⟩; simp only [true_and] at hk; subst hk
      have hp : iterListEnv (cutThreadEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 1) [(0, 0)] (.param 180 .w32) = some (.int 256) := by
        simp [iterListEnv, cutThreadEnv, withCutVal, threadEnv, hload180]
      exact ⟨2, (evalInt_u0_to_u6_gen (Lk := 256) (M₀ := mem3195) hp (by decide) (by decide)).2 (by decide), by decide⟩
    · have hp : accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 1 0 [(0, 0)] (.param 180 .w32) = some (.int 256) := by
        simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv, hload180]
      have htid : accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 1 0 [(0, 0)] .tid = some (.int 1) := by
        simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv]
      have hu3 : evalInt (accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 1 0 [(0, 0)]) mem3195 u3 = some (if True then 1 else 0) :=
        (evalInt_u0_to_u6_gen (Lk := 256) (M₀ := mem3195) hp (by decide) (by decide)).1
      have hu15 := (evalInt_guards_of_u3 hu3 htid (by decide)).2.1
      change HoldsIn (accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 1 0 [(0, 0)]) mem3195 u15
      exact (holdsIn_iff_evalInt hu15).mpr (by decide)
  have hocc2 : summary.ActiveSharedOcc launch3195 ⟨0, 0, 0⟩ mem3195 zeroCutVal
      summary.sharedAccesses[4] 32 0 [(0, 1)] := by
    refine ⟨by decide, by decide, ⟨by decide, ?_⟩, ?_⟩
    · intro d trips k hm hk
      change (d, trips) ∈ [(0, u6)] at hm
      simp only [List.mem_singleton, Prod.mk.injEq] at hm hk
      rcases hm with ⟨rfl, rfl⟩; simp only [true_and] at hk; subst hk
      have hp : iterListEnv (cutThreadEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 32) [(0, 1)] (.param 180 .w32) = some (.int 256) := by
        simp [iterListEnv, cutThreadEnv, withCutVal, threadEnv, hload180]
      exact ⟨2, (evalInt_u0_to_u6_gen (Lk := 256) (M₀ := mem3195) hp (by decide) (by decide)).2 (by decide), by decide⟩
    · have hp : accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 32 0 [(0, 1)] (.param 180 .w32) = some (.int 256) := by
        simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv, hload180]
      have htid : accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 32 0 [(0, 1)] .tid = some (.int 32) := by
        simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv]
      have hu3 : evalInt (accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 32 0 [(0, 1)]) mem3195 u3 = some (if True then 1 else 0) :=
        (evalInt_u0_to_u6_gen (Lk := 256) (M₀ := mem3195) hp (by decide) (by decide)).1
      have hu16 := (evalInt_guards_of_u3 hu3 htid (by decide)).2.2
      change HoldsIn (accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 32 0 [(0, 1)]) mem3195 u16
      exact (holdsIn_iff_evalInt hu16).mpr (by decide)
  have haddr1 : evalInt (accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 1 0 [(0, 0)]) mem3195
      summary.sharedAccesses[2].addr = some 1 := by
    have htid : accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 1 0 [(0, 0)] .tid = some (.int 1) := by
      simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv]
    change evalInt (accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 1 0 [(0, 0)]) mem3195 u8 = some 1
    exact (evalInt_tid_helpers (M₀ := mem3195) htid (by decide)).1
  have haddr2 : evalInt (accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 32 0 [(0, 1)]) mem3195
      summary.sharedAccesses[4].addr = some 1 := by
    have htid : accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 32 0 [(0, 1)] .tid = some (.int 32) := by
      simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv]
    change evalInt (accessValEnv zeroCutVal launch3195 ⟨0, 0, 0⟩ 32 0 [(0, 1)]) mem3195 u10 = some 1
    exact (evalInt_tid_helpers (M₀ := mem3195) htid (by decide)).2.1
  rcases hpair (Or.inr rfl) launch3195 mem3195 sz3195 state3195 in3195 zeroCutVal ⟨0, 0, 0⟩
      trivial hL mem3195_intFits hS pre_3195 hcuts ⟨by decide, by decide, by decide⟩
      1 0 [(0, 0)] 32 0 [(0, 1)] hocc1 hocc2 (by decide) with hord | hdisj
  · rcases hord with hord | ⟨_, hm, _⟩ | ⟨_, hm, _⟩
    · rcases hord with ⟨_, _, h1⟩ | ⟨_, _, h2⟩ | ⟨_, _, hch⟩ | ⟨_, _, hgb1⟩ | ⟨_, _, hgb2⟩ | hte1 | hte2
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
      · dsimp only [summary, DrfSummary.EpochOrderedChain] at hch
        obtain ⟨_, _, _, k1, k2, hk1, hk2, hbody⟩ := hch
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hk1 hk2
        subst hk1 hk2
        rcases hbody with ⟨_, _, hbar | ⟨_, hlg, _⟩⟩ | ⟨_, heq, _⟩ | ⟨_, hlt, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, _, ht, _⟩ | ⟨heq, _⟩
        · exact absurd hbar (by decide)
        · cases hlg
        · exact absurd heq (by decide)
        · exact absurd hlt (by decide)
        · exact absurd heq (by decide)
        · exact absurd ht (by decide)
        · exact absurd heq (by decide)
      · obtain ⟨_, _, hm, _⟩ := hgb1; simp [summary] at hm
      · obtain ⟨_, _, hm, _⟩ := hgb2; simp [summary] at hm
      · obtain ⟨_, _, _, _, hne, _⟩ := hte1; simp [summary] at hne
      · obtain ⟨_, _, _, _, hne, _⟩ := hte2; simp [summary] at hne
    · simp [summary] at hm
    · simp [summary] at hm
  · rcases hdisj 1 1 haddr1 haddr2 with hd | hb
    · change 1 ≤ (1 - 1 : ℤ) % 4294967296 ∧ 1 ≤ (1 - 1 : ℤ) % 4294967296 at hd
      omega
    · obtain ⟨_, _, hcases⟩ := hb
      rcases hcases with ⟨ha, _⟩ | ⟨hm, _⟩ | ⟨hw, _⟩
      · exact absurd ha (by decide)
      · exact absurd hm (by decide)
      · exact absurd hw (by decide)

/-- **Master Counterexample Disproof**: unconditional `DataRaceFree` is FALSE for
`BlockSparsityKernel` (FlashAttention Issue #3195). -/
theorem not_drf_issue3195 :
    ¬ summary.DataRaceFree (memSpec (𝕜 := ℝ)) params binding :=
  fun h => not_shared_drf_issue3195 h.2.1

end Issue3195Counterexample

/-! ## 5. Axiom Audit -/

#print axioms cta_sync_deadlock_free
#print axioms cta_sync_deadlock_free_safe
#print axioms global_one_writer
#print axioms global_one_writer_safe
#print axioms shared_drf_safe
#print axioms drf_holds_safe
#print axioms not_shared_drf_issue3195
#print axioms not_drf_issue3195

end FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.DRF

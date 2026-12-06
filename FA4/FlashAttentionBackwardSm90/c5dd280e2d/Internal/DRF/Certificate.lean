import FA4.FlashAttentionBackwardSm90.c5dd280e2d.Internal.DRF.Summary
import FA4.FlashAttentionBackwardSm90.c5dd280e2d.Internal.DLF.Certificate
import Reconstruct.DlfDrf.ProofTrack

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `HB`, zero SMT,
zero `sorryAx`, zero `native_decide`) Data-Race-Freedom & DRF-SC certificate for Hopper
`FlashAttentionBackwardSm90` (sm90, `c5dd280e2d`), instantiating `summary`
(`DrfSummary`) across all valid CTA launches satisfying `DLF.SafeTmaLaunch`.

Proves:
1. `cta_sync_deadlock_free`: `summary.sync = DLF.summary`, transferring Hopper `DLF.dlf_all_ctas`.
2. `global_one_writer`: inter-CTA & intra-CTA global `OneWriter` freedom (`mdQaccum` atomic +
   `mdK` / `mdV` TMA stores, via `globalOneWriter_of_uniformSpanBytes_distinctBuffers`).
3. `shared_drf`: intra-CTA shared-memory data-race-freedom across all 458 × 458 access pairs
   (`sLSE`, `sdPsum`, `sQ`, `sV`/`sdV`, `sK`/`sdK`, `sdO`, `sdS`, `sdQ`).
4. `drf_holds`: master `DataRaceFreeUnder` theorem yielding end-to-end PTX weak-memory DRF-SC. -/

set_option maxHeartbeats 2400000
set_option maxRecDepth 200000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_sm.c5dd280e2d.DRF

/-! ## 1. `summary.sync = DLF.summary` & CTA Deadlock-Freedom Transfer -/

private theorem sync_eq : summary.sync = DLF.summary := by rfl

/-- Hopper CTA synchronization deadlock-freedom transferred directly from `DLF.dlf_all_ctas`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding DLF.SafeTmaLaunch := by
  rw [sync_eq]
  exact DLF.dlf_all_ctas

/-! ## 2. Global `OneWriter` Freedom -/

private theorem global_writes_checked :
    DrfSummary.checkGlobalWritesUniformSpanBytes summary.structuralView = true := by decide

private theorem hbuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Spec.Transcendental 𝕜] :
    ∀ sz layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjoint layout.outputs = true := by
  intro sz layout hlay
  dsimp only [memSpec, MemSpec.of,
    CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_sm90.FlashAttentionBackwardSm90_spec,
    Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer] at sz hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq
  rfl

/-- Inter-CTA & intra-CTA global `OneWriter` freedom across all 10 `summary.globalWrites`. -/
theorem global_one_writer :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) DLF.SafeTmaLaunch := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout := by
    intro sz
    dsimp only [memSpec, MemSpec.of,
      CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_sm90.FlashAttentionBackwardSm90_spec,
      Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer]
    exact ⟨_, rfl⟩
  exact summary.globalOneWriter_of_uniformSpanBytes_distinctBuffers hlayout (hbuf_poly (𝕜 := ℝ)) global_writes_checked

/-! ## 3. Term Evaluation, Thread Guards, Addresses, & Swizzle Injectivity -/

section SharedDrf

/-! ### 3.1 Elementary `evalInt` / `HoldsIn` / `ValidIters` Combinators -/

private theorem evalInt_const (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (z : ℤ) :
    evalInt env M₀ (.const z) = some z := rfl

private theorem evalInt_var_int {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : Var} {z : ℤ}
    (h : env v = some (.int z)) : evalInt env M₀ (.var v) = some z := by
  simp [evalInt, SymTerm.evalVal, h]

private theorem holdsIn_iff_evalInt_one {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : SymTerm} :
    HoldsIn env M₀ c ↔ evalInt env M₀ c = some 1 := by
  unfold HoldsIn evalInt
  constructor
  · intro h; simp [h]
  · intro h
    cases hv : SymTerm.evalVal env M₀ c with
    | none => simp [hv] at h
    | some v => cases v <;> simp [hv] at h ⊢; exact h

private theorem evalInt_app1 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {f : Fn1} {a : SymTerm} {za z : ℤ}
    (ha : evalInt env M₀ a = some za)
    (hf : Fn1.evalVal M₀ f (.int za) = some (.int z)) :
    evalInt env M₀ (.app1 f a) = some z := by
  unfold evalInt at ha ⊢
  cases hva : SymTerm.evalVal env M₀ a with
  | none => rw [hva] at ha; cases ha
  | some va =>
    cases va with
    | int x =>
      rw [hva] at ha; simp only [Option.some.injEq] at ha; subst ha
      simp [SymTerm.evalVal, hva, hf]
    | num _ _ => rw [hva] at ha; cases ha
    | pair _ _ => rw [hva] at ha; cases ha

private theorem evalInt_app2 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {f : Fn2} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za)
    (hb : evalInt env M₀ b = some zb)
    (hf : Fn2.evalVal env M₀ f (.int za) (.int zb) = some (.int z)) :
    evalInt env M₀ (.app2 f a b) = some z := by
  unfold evalInt at ha hb ⊢
  cases hva : SymTerm.evalVal env M₀ a with
  | none => rw [hva] at ha; cases ha
  | some va =>
    cases va with
    | int x =>
      rw [hva] at ha; simp only [Option.some.injEq] at ha; subst ha
      cases hvb : SymTerm.evalVal env M₀ b with
      | none => rw [hvb] at hb; cases hb
      | some vb =>
        cases vb with
        | int y =>
          rw [hvb] at hb; simp only [Option.some.injEq] at hb; subst hb
          simp [SymTerm.evalVal, hva, hvb, hf]
        | num _ _ => rw [hvb] at hb; cases hb
        | pair _ _ => rw [hvb] at hb; cases hb
    | num _ _ => rw [hva] at ha; cases ha
    | pair _ _ => rw [hva] at ha; cases ha

private theorem evalInt_selp {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {c a b : SymTerm} {zc za zb : ℤ}
    (hc : evalInt env M₀ c = some zc)
    (ha : evalInt env M₀ a = some za)
    (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app3 .selp c a b) = some (if zc = 1 then za else zb) := by
  unfold evalInt at hc ha hb ⊢
  cases hvc : SymTerm.evalVal env M₀ c with
  | none => rw [hvc] at hc; cases hc
  | some vc =>
    cases vc with
    | int x =>
      rw [hvc] at hc; simp only [Option.some.injEq] at hc; subst hc
      cases hva : SymTerm.evalVal env M₀ a with
      | none => rw [hva] at ha; cases ha
      | some va =>
        cases va with
        | int y =>
          rw [hva] at ha; simp only [Option.some.injEq] at ha; subst ha
          cases hvb : SymTerm.evalVal env M₀ b with
          | none => rw [hvb] at hb; cases hb
          | some vb =>
            cases vb with
            | int w =>
              rw [hvb] at hb; simp only [Option.some.injEq] at hb; subst hb
              by_cases hx : x = 1 <;> simp [SymTerm.evalVal, hvc, hva, hvb, hx]
            | num _ _ => rw [hvb] at hb; cases hb
            | pair _ _ => rw [hvb] at hb; cases hb
        | num _ _ => rw [hva] at ha; cases ha
        | pair _ _ => rw [hva] at ha; cases ha
    | num _ _ => rw [hvc] at hc; cases hc
    | pair _ _ => rw [hvc] at hc; cases hc

private theorem evalInt_selp_true {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {c a b : SymTerm} {za : ℤ}
    (hc : evalInt env M₀ c = some 1)
    (ha : evalInt env M₀ a = some za) :
    evalInt env M₀ (.app3 .selp c a b) = some za := by
  unfold evalInt at hc ha ⊢
  cases hvc : SymTerm.evalVal env M₀ c with
  | none => rw [hvc] at hc; cases hc
  | some vc =>
    cases vc with
    | int x =>
      rw [hvc] at hc; simp only [Option.some.injEq] at hc; subst hc
      cases hva : SymTerm.evalVal env M₀ a with
      | none => rw [hva] at ha; cases ha
      | some va =>
        cases va with
        | int y =>
          rw [hva] at ha; simp only [Option.some.injEq] at ha; subst ha
          simp [SymTerm.evalVal, hvc, hva]
        | num _ _ => rw [hva] at ha; cases ha
        | pair _ _ => rw [hva] at ha; cases ha
    | num _ _ => rw [hvc] at hc; cases hc
    | pair _ _ => rw [hvc] at hc; cases hc

private theorem evalInt_selp_false {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {c a b : SymTerm} {zb : ℤ}
    (hc : evalInt env M₀ c = some 0)
    (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app3 .selp c a b) = some zb := by
  unfold evalInt at hc hb ⊢
  cases hvc : SymTerm.evalVal env M₀ c with
  | none => rw [hvc] at hc; cases hc
  | some vc =>
    cases vc with
    | int x =>
      rw [hvc] at hc; simp only [Option.some.injEq] at hc; subst hc
      cases hvb : SymTerm.evalVal env M₀ b with
      | none => rw [hvb] at hb; cases hb
      | some vb =>
        cases vb with
        | int w =>
          rw [hvb] at hb; simp only [Option.some.injEq] at hb; subst hb
          simp [SymTerm.evalVal, hvc, hvb]
        | num _ _ => rw [hvb] at hb; cases hb
        | pair _ _ => rw [hvb] at hb; cases hb
    | num _ _ => rw [hvc] at hc; cases hc
    | pair _ _ => rw [hvc] at hc; cases hc

private theorem evalInt_pnot {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm} {za : ℤ}
    (ha : evalInt env M₀ a = some za) :
    evalInt env M₀ (.app1 .pnot a) = some (1 - za) :=
  evalInt_app1 ha (by simp [Fn1.evalVal, Fn1.isData, Fn1.eval])

private theorem evalInt_cvt {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {ss : Bool} {sw : Width} {ds : Bool} {dw ow : Width} {a : SymTerm} {za z : ℤ}
    (ha : evalInt env M₀ a = some za)
    (hf : (Fn1.cvt ss sw ds dw ow).eval za = some z) :
    evalInt env M₀ (.app1 (.cvt ss sw ds dw ow) a) = some z :=
  evalInt_app1 ha (by simp [Fn1.evalVal, Fn1.isData, hf])


private theorem evalInt_cvt_nat {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {ss : Bool} {sw : Width} {ds : Bool} {dw ow : Width} {a : SymTerm} {x : Nat}
    (ha : evalInt env M₀ a = some (x : ℤ))
    (hx_s : x < 2 ^ (sw.bits - 1)) (hx_d : x < 2 ^ (dw.bits - 1)) (hx_o : x < 2 ^ ow.bits) :
    evalInt env M₀ (.app1 (.cvt ss sw ds dw ow) a) = some (x : ℤ) :=
  evalInt_cvt ha (by
    simp only [Fn1.eval, Option.some.injEq]
    have hsw : (x : ℤ) < 2 ^ sw.bits := by
      have h1 : 2 ^ (sw.bits - 1) ≤ 2 ^ sw.bits := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast Nat.lt_of_lt_of_le hx_s h1
    have hdw : (x : ℤ) < 2 ^ dw.bits := by
      have h1 : 2 ^ (dw.bits - 1) ≤ 2 ^ dw.bits := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast Nat.lt_of_lt_of_le hx_d h1
    have hts : toSigned sw (x : ℤ) = (x : ℤ) := by
      simp only [toSigned]
      have : (x : ℤ) < 2 ^ (sw.bits - 1) := by exact_mod_cast hx_s
      split_ifs <;> omega
    have htd : toSigned dw (x : ℤ) = (x : ℤ) := by
      simp only [toSigned]
      have : (x : ℤ) < 2 ^ (dw.bits - 1) := by exact_mod_cast hx_d
      split_ifs <;> omega
    rw [Int.emod_eq_of_lt (by omega) hsw]
    split_ifs <;> simp only [hts, htd, Int.emod_eq_of_lt (by omega) hdw,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx_o : (x : ℤ) < 2 ^ ow.bits)])

private theorem evalInt_lo {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {pt : PackTy} {a : SymTerm} {za z : ℤ}
    (ha : evalInt env M₀ a = some za)
    (hf : (Fn1.lo pt).eval za = some z) :
    evalInt env M₀ (.app1 (.lo pt) a) = some z :=
  evalInt_app1 ha (by simp [Fn1.evalVal, Fn1.isData, hf])

private theorem evalInt_ibin {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {op : IBin} {ty : ITy} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hf : (Fn2.ibin op ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.ibin op ty) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, hf])

private theorem evalInt_shl {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {ty : ITy} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hf : (Fn2.shl ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.shl ty) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, hf])

private theorem evalInt_shr {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {ty : ITy} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hf : (Fn2.shr ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.shr ty) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, hf])

private theorem evalInt_mulWide {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {ty : ITy} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hf : (Fn2.mulWide ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.mulWide ty) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, hf])

private theorem evalInt_pack {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {pt : PackTy} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hf : (Fn2.pack pt).eval za zb = some z) :
    evalInt env M₀ (.app2 (.pack pt) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, hf])

private theorem evalInt_setp {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {cmp : Cmp} {ty : ITy} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hf : (Fn2.setp cmp ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.setp cmp ty) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, hf])

private theorem evalInt_pbin {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {op : PBin} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hf : (Fn2.pbin op).eval za zb = some z) :
    evalInt env M₀ (.app2 (.pbin op) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, hf])

private theorem evalInt_pbin_and {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.pbin .and) a b) = some (if za = 1 ∧ zb = 1 then 1 else 0) :=
  evalInt_pbin ha hb (by simp [Fn2.eval])

private theorem evalInt_pnot_ite {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm}
    {P : Prop} [Decidable P] (ha : evalInt env M₀ a = some (if P then 1 else 0)) :
    evalInt env M₀ (.app1 .pnot a) = some (if ¬P then 1 else 0) := by
  rw [evalInt_pnot ha]; congr 1; split_ifs <;> omega

private theorem evalInt_and_ite {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : evalInt env M₀ a = some (if P then 1 else 0))
    (hb : evalInt env M₀ b = some (if Q then 1 else 0)) :
    evalInt env M₀ (.app2 (.pbin .and) a b) = some (if P ∧ Q then 1 else 0) := by
  rw [evalInt_pbin_and ha hb]; congr 1
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem evalInt_madLo {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {ty : ITy} {a b c : SymTerm} {za zb zc z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) (hc : evalInt env M₀ c = some zc)
    (hf : (Fn3.madLo ty).eval za zb zc = some z) :
    evalInt env M₀ (.app3 (.madLo ty) a b c) = some z := by
  unfold evalInt at ha hb hc ⊢
  cases hva : SymTerm.evalVal env M₀ a with
  | none => rw [hva] at ha; cases ha
  | some va =>
    cases va with
    | int x =>
      rw [hva] at ha; simp only [Option.some.injEq] at ha; subst ha
      cases hvb : SymTerm.evalVal env M₀ b with
      | none => rw [hvb] at hb; cases hb
      | some vb =>
        cases vb with
        | int y =>
          rw [hvb] at hb; simp only [Option.some.injEq] at hb; subst hb
          cases hvc : SymTerm.evalVal env M₀ c with
          | none => rw [hvc] at hc; cases hc
          | some vc =>
            cases vc with
            | int w =>
              rw [hvc] at hc; simp only [Option.some.injEq] at hc; subst hc
              simp [SymTerm.evalVal, hva, hvb, hvc, Fn3.evalVal, Fn3.isData, hf]
            | num _ _ => rw [hvc] at hc; cases hc
            | pair _ _ => rw [hvc] at hc; cases hc
        | num _ _ => rw [hvb] at hb; cases hb
        | pair _ _ => rw [hvb] at hb; cases hb
    | num _ _ => rw [hva] at ha; cases ha
    | pair _ _ => rw [hva] at ha; cases ha

private theorem evalInt_zadd {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zbin .add .int) a b) = some (za + zb) :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds])

private theorem evalInt_zsub {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zbin .sub .int) a b) = some (za - zb) :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds])

private theorem evalInt_zediv {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {za zb : ℤ} (hzb : zb ≠ 0)
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zbin .ediv .int) a b) = some (za / zb) :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds])

private theorem evalInt_zemod {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {za zb : ℤ} (hzb : zb ≠ 0)
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zbin .emod .int) a b) = some (za % zb) :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds])

private theorem evalInt_zcmp_lt {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zcmp .lt) a b) = some (if za < zb then 1 else 0) :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Cmp.eval])

private theorem evalInt_zadd6 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.app2 (.zbin .add .int)
      (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) a b) b) b) b) b) b) =
      some (za + 6 * zb) := by
  have h1 := evalInt_zadd ha hb
  have h2 := evalInt_zadd h1 hb
  have h3 := evalInt_zadd h2 hb
  have h4 := evalInt_zadd h3 hb
  have h5 := evalInt_zadd h4 hb
  have h6 := evalInt_zadd h5 hb
  exact h6.trans (congrArg some (by omega))

private theorem validIters_nil {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)}
    (h : DrfSummary.ValidIters env M₀ [] iters) : iters = [] := by
  cases iters with
  | nil => rfl
  | cons _ _ => simp [DrfSummary.ValidIters] at h

private theorem validIters_single {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {trips : SymTerm} {iters : List (Nat × Nat)} {N : Nat}
    (h : DrfSummary.ValidIters env M₀ [(0, trips)] iters)
    (htrips : ∀ k : Nat, evalInt (iterListEnv env [(0, k)]) M₀ trips = some (N : ℤ)) :
    ∃ k : Nat, k < N ∧ iters = [(0, k)] := by
  obtain ⟨hmap, hbound⟩ := h
  cases iters with
  | nil => simp at hmap
  | cons hd tl =>
    cases tl with
    | cons _ _ => simp at hmap
    | nil =>
      rcases hd with ⟨d, k⟩
      simp at hmap; subst hmap
      obtain ⟨m, hm, hkm⟩ := hbound 0 trips k (by simp) (by simp)
      rw [htrips k, Option.some.injEq] at hm
      subst hm
      exact ⟨k, by omega, rfl⟩

private theorem toSigned_w16_nonneg {z : ℤ} (h0 : 0 ≤ z) (h : z < 32768) :
    toSigned .w16 z = z := by
  simp [toSigned, Width.bits]; split_ifs <;> omega

private theorem toSigned_w8_nonneg {z : ℤ} (h0 : 0 ≤ z) (h : z < 128) :
    toSigned .w8 z = z := by
  simp [toSigned, Width.bits]; split_ifs <;> omega

private theorem toSigned_w32_nonneg {z : ℤ} (h0 : 0 ≤ z) (h : z < 2147483648) :
    toSigned .w32 z = z := by
  simp [toSigned, Width.bits]; split_ifs <;> omega

private theorem toSigned_w64_nonneg {z : ℤ} (h0 : 0 ≤ z) (h : z < 2 ^ 63) :
    toSigned .w64 z = z := by
  simp [toSigned, Width.bits]; split_ifs <;> omega

private theorem bitsOf_nat {w : Width} {x : Nat} (hx : x < 2 ^ w.bits) :
    bitsOf w (x : ℤ) = x := by
  simp only [bitsOf]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx), Int.toNat_natCast]

private theorem evalInt_and_nat {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {ty : ITy} {a b : SymTerm} {x y : Nat}
    (hns : ty.basic ≠ .s)
    (ha : evalInt env M₀ a = some (x : ℤ)) (hb : evalInt env M₀ b = some (y : ℤ))
    (hx : x < 2 ^ ty.width.bits) (hy : y < 2 ^ ty.width.bits) :
    evalInt env M₀ (.app2 (.ibin .and ty) a b) = some ((x &&& y : Nat) : ℤ) :=
  evalInt_ibin ha hb (by
    simp only [Fn2.eval, IBin.eval, ITy.read, hns, ↓reduceIte, bitsOf_nat hx, bitsOf_nat hy,
      Option.map_some, Option.some.injEq]
    have hlt : (x &&& y) < 2 ^ ty.width.bits := Nat.lt_of_le_of_lt Nat.and_le_left hx
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt))

private theorem evalInt_xor_nat {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {ty : ITy} {a b : SymTerm} {x y : Nat}
    (hns : ty.basic ≠ .s)
    (ha : evalInt env M₀ a = some (x : ℤ)) (hb : evalInt env M₀ b = some (y : ℤ))
    (hx : x < 2 ^ ty.width.bits) (hy : y < 2 ^ ty.width.bits) :
    evalInt env M₀ (.app2 (.ibin .xor ty) a b) = some ((x ^^^ y : Nat) : ℤ) :=
  evalInt_ibin ha hb (by
    simp only [Fn2.eval, IBin.eval, ITy.read, hns, ↓reduceIte, bitsOf_nat hx, bitsOf_nat hy,
      Option.map_some, Option.some.injEq]
    have hlt : (x ^^^ y) < 2 ^ ty.width.bits := Nat.xor_lt_two_pow hx hy
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt))

private theorem toSigned_w32_sub128 {n : Nat} (hlo : 128 ≤ n) (hhi : n < 2147483648) :
    ((n : ℤ) + toSigned .w32 4294967168) % (2 ^ 32 : ℤ) = ((n - 128 : Nat) : ℤ) := by
  have hs : toSigned .w32 4294967168 = -128 := by decide
  rw [hs]
  have h1 : (n : ℤ) + -128 = ((n - 128 : Nat) : ℤ) := by omega
  rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]


private theorem nat_testBit_mul_two_pow_div (x k i : Nat) :
    (2 ^ k * (x / 2 ^ k)).testBit i = if i < k then false else x.testBit i := by
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hd : 2 ^ i * 2 ∣ 2 ^ k := by
      rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hd
    have hdiv : (2 ^ k * (x / 2 ^ k)) / 2 ^ i = 2 * (q * (x / 2 ^ k)) := by
      rw [show 2 ^ k * (x / 2 ^ k) = 2 ^ i * (2 * (q * (x / 2 ^ k))) by rw [hq]; ring]
      exact Nat.mul_div_right _ (Nat.two_pow_pos i)
    rw [hdiv]; simp
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_right _ (Nat.two_pow_pos k), Nat.div_div_eq_div_mul, ← hpow]

private theorem land_clear_low_bits {x m k b : Nat} (hx : x < 2 ^ b) (hk : k ≤ b)
    (hm : ∀ i < b, m.testBit i = decide (k ≤ i)) :
    (x &&& m) = 2 ^ k * (x / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, nat_testBit_mul_two_pow_div]
  by_cases hib : i < b
  · rw [hm i hib]
    by_cases hik : i < k
    · simp [hik, show ¬(k ≤ i) by omega]
    · simp [hik, show k ≤ i by omega]
  · have hxi : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hxi, show ¬(i < k) by omega]

private theorem land_zero_of_disj {x m b : Nat} (hx : x < 2 ^ b)
    (hm : ∀ i < b, m.testBit i = false) :
    (x &&& m) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hib : i < b
  · rw [hm i hib]; simp
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]; simp

private theorem disjointMod_of_bounds {a b : ℤ} {b₁ b₂ : Nat}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : 0 < b₁) (hb2 : 0 < b₂)
    (ha_hi : a + (b₁ : ℤ) ≤ 4294967296) (hb_hi : b + (b₂ : ℤ) ≤ 4294967296)
    (hsep : a + (b₁ : ℤ) ≤ b ∨ b + (b₂ : ℤ) ≤ a) :
    DisjointMod 4294967296 a (b₁ : ℤ) b (b₂ : ℤ) :=
  disjointMod_of_nonoverlap ha0 (by omega) (by omega) hb0 (by omega) (by omega) hsep

/-! ### 3.2 Positive `seqlen_q` Extraction (`1 ≤ n ≤ 26843547`) & Outer / Loop / Tid Evaluators -/

private theorem same_one_toInt_and {ic : IntCast ℝ} {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Spec.Layout.Expr}
    (h : @Spec.Lowering.SrcValue.Same ℝ ic (Spec.Lowering.eval binding params L M₀ (.and a b)) (some (.int 1))) :
    (Spec.Lowering.eval binding params L M₀ (.and a b)).bind Spec.Lowering.SrcValue.toInt = some 1 := by
  rw [Spec.Lowering.SrcValue.same_int] at h
  rcases h with heq | ⟨r, hreal, _⟩
  · rw [heq]; rfl
  · exfalso
    unfold Spec.Lowering.eval at hreal
    cases ha0 : Spec.Lowering.eval binding params L M₀ a with
    | none => simp [ha0, Bind.bind, Option.bind_eq_bind] at hreal
    | some va =>
      cases ha : va.toInt with
      | none => simp [ha0, ha, Bind.bind, Option.bind_eq_bind] at hreal
      | some x =>
        simp only [ha0, ha, Bind.bind, Option.bind_eq_bind, Option.bind_some] at hreal
        split_ifs at hreal
        · simp [pure, Option.pure_def] at hreal
        · cases hb0 : Spec.Lowering.eval binding params L M₀ b with
          | none => simp [hb0, Option.bind_eq_bind] at hreal
          | some vb =>
            cases hb : vb.toInt with
            | none => simp [hb0, hb, Option.bind_eq_bind] at hreal
            | some y => simp [hb0, hb, Option.bind_eq_bind, pure, Option.pure_def] at hreal

private theorem eval_and_toInt_nz {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Spec.Layout.Expr} {z : ℤ}
    (h : (Spec.Lowering.eval binding params L M₀ (.and a b)).bind Spec.Lowering.SrcValue.toInt = some z)
    (hz : z ≠ 0) :
    (∃ x : ℤ, (Spec.Lowering.eval binding params L M₀ a).bind Spec.Lowering.SrcValue.toInt = some x ∧ x ≠ 0) ∧
    (∃ y : ℤ, (Spec.Lowering.eval binding params L M₀ b).bind Spec.Lowering.SrcValue.toInt = some y ∧ y ≠ 0) := by
  unfold Spec.Lowering.eval at h
  cases ha0 : Spec.Lowering.eval binding params L M₀ a with
  | none => simp [ha0, Bind.bind, Option.bind_eq_bind] at h
  | some va =>
    cases ha : va.toInt with
    | none => simp [ha0, ha, Bind.bind, Option.bind_eq_bind] at h
    | some x =>
      simp only [ha0, ha, Bind.bind, Option.bind_eq_bind, Option.bind_some] at h
      by_cases hx : x = 0
      · simp [hx, pure, Option.pure_def, Spec.Lowering.SrcValue.toInt] at h
        exact absurd h.symm hz
      · simp only [hx, ↓reduceIte] at h
        cases hb0 : Spec.Lowering.eval binding params L M₀ b with
        | none => simp [hb0, Option.bind_eq_bind] at h
        | some vb =>
          cases hb : vb.toInt with
          | none => simp [hb0, hb, Option.bind_eq_bind] at h
          | some y =>
            rw [hb0, Option.bind_some, hb] at h
            simp only [Option.bind_some, pure, Option.pure_def, Spec.Lowering.SrcValue.toInt, Option.some.injEq] at h
            by_cases hy : y = 0
            · simp [hy] at h; exact absurd h.symm hz
            · exact ⟨⟨x, by rw [Option.bind_some, ha], hx⟩, ⟨y, by rw [Option.bind_some, hb], hy⟩⟩

private theorem extract_param0_pos {L : Launch ℝ} {M₀ : Mem ℝ} {sz : (memSpec (𝕜 := ℝ)).Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    (hL : DLF.summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀) :
    ∃ z0 : ℤ, MemRead.load L.param 0 .w32 = some (.int z0) ∧ 1 ≤ z0 ∧ z0 < 2 ^ 31 := by
  obtain ⟨z0, hload, hz0_lo, hz0_hi⟩ := DLF.extract_param0 hL hpre
  have hPos := by
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec,
      CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_sm90.FlashAttentionBackwardSm90_spec,
      Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer, Spec.Lowering.lower] at hpre
    rcases hpre with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPos', _⟩
    exact hPos'
  have hPos1 : (Spec.Lowering.eval binding params L M₀
      (.and (.lt (.lit 0) (.get (.var "mQ.shape") (.lit 0)))
            (.lt (.lit 0) (.get (.var "mK.shape") (.lit 0))))).bind Spec.Lowering.SrcValue.toInt = some 1 := by
    apply same_one_toInt_and
    simpa only [Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil,
      Spec.Layout.Expr.getElem_eq, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Lowering.absent_bool, Bool.false_eq_true, ↓reduceIte,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Nat.cast_zero,
      Spec.Lowering.srcValue_bool] using hPos ()
  obtain ⟨⟨zp, hzp, hzp_nz⟩, _⟩ := eval_and_toInt_nz hPos1 (by decide)
  have h_str : ((Spec.Layout.Expr.var "mQ.shape").get (.lit 0)).toString = "mQ.shape[0]" := rfl
  have h_val : binding "mQ.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_0" 0 (.int .w32 true)) := rfl
  have hQ_eval : Spec.Lowering.eval binding params L M₀ (.get (.var "mQ.shape") (.lit 0)) =
      some (.int (if z0 < 2 ^ (32 - 1) then z0 else z0 - 2 ^ 32)) := by
    simp only [Spec.Lowering.eval, h_str, h_val, Option.isSome_some, ↓reduceIte,
      Spec.Lowering.srcVar, Spec.Lowering.read_eq,
      kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0.params,
      List.find?, Frontend.Param.name, Frontend.Param.offset, String.reduceBEq,
      Nat.cast_zero, add_zero, Int.reduceLT, Int.toNat_zero, Option.bind_eq_bind, Option.bind_some,
      Spec.Lowering.SrcType.ptxWidth, hload, Spec.Lowering.SrcType.decode]
    rfl
  have hlit0 : Spec.Lowering.eval binding params L M₀ (.lit 0) = some (.int 0) := rfl
  unfold Spec.Lowering.eval Spec.Lowering.cmpOp Spec.Lowering.intOp at hzp
  simp only [hlit0, hQ_eval, Bind.bind, Option.bind_eq_bind, Option.bind_some,
    Spec.Lowering.SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at hzp
  have hgt : 0 < (if z0 < 2 ^ (32 - 1) then z0 else z0 - 2 ^ 32) := by
    by_cases h1 : z0 < 2 ^ (32 - 1)
    · simp only [h1, ↓reduceIte] at hzp ⊢
      split_ifs at hzp with h2
      · exact h2
      · exact absurd hzp.symm hzp_nz
    · simp only [h1, ↓reduceIte] at hzp ⊢
      split_ifs at hzp with h2
      · exact h2
      · exact absurd hzp.symm hzp_nz
  split_ifs at hgt <;> exact ⟨z0, hload, by omega, by omega⟩

private theorem ht0_eq : t0 = DLF.t0 := rfl
private theorem ht1_eq : t1 = DLF.t1 := rfl
private theorem ht2_eq : t2 = DLF.t2 := rfl
private theorem ht3_eq : t3 = DLF.t3 := rfl
private theorem ht4_eq : t4 = DLF.t4 := rfl
private theorem ht5_eq : t5 = DLF.t5 := rfl
private theorem ht6_eq : t6 = DLF.t6 := rfl
private theorem ht7_eq : t7 = DLF.t7 := rfl
private theorem ht40_eq : t40 = DLF.t39 := rfl
private theorem ht41_eq : t41 = DLF.t40 := rfl
private theorem ht42_eq : t42 = DLF.t41 := rfl
private theorem ht43_eq : t43 = DLF.t42 := rfl

private structure OuterVals (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (n : Nat) : Prop where
  ht40 : evalInt env M₀ t40 = some 1
  ht4  : evalInt env M₀ t4 = some (if 2 ≤ n then 1 else 0)
  ht43 : evalInt env M₀ t43 = some (n : ℤ)
  ht7  : 2 ≤ n → evalInt env M₀ t7 = some ((n - 1 : Nat) : ℤ)

private theorem eval_outerVals {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {z0 z3 : ℤ} {n : Nat}
    (hp0 : env (.param 0 .w32) = some (.int z0)) (hz0_lo : 1 ≤ z0) (hz0_hi : z0 < 2 ^ 31)
    (ht3 : evalInt env M₀ DLF.t3 = some z3)
    (hz3_lo : 0 ≤ z3) (hz3_hi : z3 < 2 ^ 32)
    (hz3_s_lo : -26843546 ≤ ({ basic := Basic.s, width := Width.w32 } : ITy).read z3)
    (hz3_s_hi : ({ basic := Basic.s, width := Width.w32 } : ITy).read z3 ≤ 26843547)
    (hn_eq : n = (if ({ basic := Basic.s, width := Width.w32 } : ITy).read z3 < 1 then 0
      else (({ basic := Basic.s, width := Width.w32 } : ITy).read z3).toNat))
    (hn1 : 1 ≤ n) :
    OuterVals env M₀ n := by
  have htr := DLF.eval_trip_terms ht3 hz3_lo hz3_hi hz3_s_lo hz3_s_hi
  dsimp only at htr
  rw [← hn_eq] at htr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht40_eq, htr.1]; simp [hn1]
  · rw [ht4_eq]; exact htr.2.1
  · rw [ht43_eq]; exact htr.2.2.1 hn1
  · intro hn2; rw [ht7_eq]; exact htr.2.2.2.1 hn2

private structure ProdIterVals (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (n k : Nat) : Prop where
  ht13  : evalInt env M₀ t13 = some (if k % 2 = 1 then 1 else 0)
  ht16  : evalInt env M₀ t16 = some (if k % 2 = 0 then 1 else 0)
  ht19  : evalInt env M₀ t19 = some (if k % 2 = 1 then 1 else 0)
  ht22  : evalInt env M₀ t22 = some (if k % 2 = 0 then 1 else 0)
  ht30  : evalInt env M₀ t30 = some (if k % 2 = 1 then 1 else 0)
  ht31  : evalInt env M₀ t31 = some (if k % 2 = 0 then 1 else 0)
  ht36  : evalInt env M₀ t36 = some (if k % 2 = 1 then 1 else 0)
  ht37  : evalInt env M₀ t37 = some (if k % 2 = 0 then 1 else 0)
  ht20  : evalInt env M₀ t20 = some ((k / 2 : Nat) : ℤ)
  ht21  : evalInt env M₀ t21 = some ((k / 2 + 1 : Nat) : ℤ)
  ht23  : evalInt env M₀ t23 = some (((k + 1) / 2 : Nat) : ℤ)
  ht135 : evalInt env M₀ t135 = some ((((k + 1) / 2 : Nat) : ℤ) - 1)
  ht136 : evalInt env M₀ t136 = some (((k / 2 : Nat) : ℤ) - 1)
  ht134 : evalInt env M₀ t134 = some (20480 * (((k + 1) % 2 : Nat) : ℤ))
  ht137 : evalInt env M₀ t137 = some (512 * (((k + 1) % 2 : Nat) : ℤ))
  ht26  : evalInt env M₀ t26 = some ((16 + 8 * k + 1 : Nat) : ℤ)
  ht27  : evalInt env M₀ t27 = some ((16 + 8 * k + 2 : Nat) : ℤ)
  ht28  : evalInt env M₀ t28 = some ((16 + 8 * k + 3 : Nat) : ℤ)
  ht34  : evalInt env M₀ t34 = some ((16 + 8 * k + 5 : Nat) : ℤ)
  ht38  : evalInt env M₀ t38 = some ((16 + 8 * k + 6 : Nat) : ℤ)
  ht39  : evalInt env M₀ t39 = some ((16 + 8 * k + 7 : Nat) : ℤ)

private theorem eval_prodIterVals {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n k : Nat}
    (ov : OuterVals env M₀ n) (hvk : env (.iter 0) = some (.int (k : ℤ)))
    (hkn : k < n - 1) (hn_hi : n ≤ 26843547) :
    ProdIterVals env M₀ n k := by
  have hk_ev : evalInt env M₀ (.var (.iter 0)) = some (k : ℤ) := evalInt_var_int hvk
  have hmod2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have ht9 : evalInt env M₀ t9 = some ((k % 2 : Nat) : ℤ) :=
    evalInt_ibin hk_ev (evalInt_const _ _ 2) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, false_and, or_false,
        show (2 : ℤ) ≠ 0 by decide, Option.map_some, Option.some.injEq]
      rw [Int.tmod_eq_emod_of_nonneg (by omega)]
      have : ((k : ℤ) % 2) = ((k % 2 : Nat) : ℤ) := by exact_mod_cast rfl
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht10 : evalInt env M₀ t10 = some (((k + 1) % 2 : Nat) : ℤ) := by
    unfold t10
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) (.const 1) t9) = some (((1 + k % 2 : Nat) : ℤ)) :=
      evalInt_ibin (evalInt_const _ _ 1) ht9 (by rcases hmod2 with h | h <;> simp [h] <;> decide)
    exact evalInt_ibin ha (evalInt_const _ _ 2) (by
      rcases hmod2 with h | h
      · rw [show (k + 1) % 2 = 1 by omega]; simp [h]; decide
      · rw [show (k + 1) % 2 = 0 by omega]; simp [h]; decide)
  have ht11 : evalInt env M₀ t11 = some (if k % 2 = 0 then 8 else 0) :=
    evalInt_shl ht10 (evalInt_const _ _ 3) (by
      rcases hmod2 with h | h
      · rw [show (k + 1) % 2 = 1 by omega]; simp [h]; decide
      · rw [show (k + 1) % 2 = 0 by omega]; simp [h]; decide)
  have ht12 : evalInt env M₀ t12 = some (if k % 2 = 0 then 24 else 16) :=
    evalInt_ibin ht11 (evalInt_const _ _ 16) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht13 : evalInt env M₀ t13 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht12 (evalInt_const _ _ 16) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht16 : evalInt env M₀ t16 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht12 (evalInt_const _ _ 24) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht19 : evalInt env M₀ t19 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht11 (evalInt_const _ _ 0) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht22 : evalInt env M₀ t22 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht11 (evalInt_const _ _ 8) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht29 : evalInt env M₀ t29 = some (if k % 2 = 0 then 56 else 48) :=
    evalInt_ibin ht11 (evalInt_const _ _ 48) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht30 : evalInt env M₀ t30 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht29 (evalInt_const _ _ 48) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht31 : evalInt env M₀ t31 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht29 (evalInt_const _ _ 56) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht35 : evalInt env M₀ t35 = some (if k % 2 = 0 then 40 else 32) :=
    evalInt_ibin ht11 (evalInt_const _ _ 32) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht36 : evalInt env M₀ t36 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht35 (evalInt_const _ _ 32) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht37 : evalInt env M₀ t37 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht35 (evalInt_const _ _ 40) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht20 : evalInt env M₀ t20 = some ((k / 2 : Nat) : ℤ) := by
    unfold t20; rw [evalInt_zediv (by decide) hk_ev (evalInt_const _ _ 2)]; rfl
  have ht21 : evalInt env M₀ t21 = some ((k / 2 + 1 : Nat) : ℤ) := by
    unfold t21; rw [evalInt_zadd ht20 (evalInt_const _ _ 1)]; congr 1
  have ht23 : evalInt env M₀ t23 = some (((k + 1) / 2 : Nat) : ℤ) := by
    unfold t23
    have hr : evalInt env M₀ (.app2 (.zbin .emod .int) (.var (.iter 0)) (.const 2)) = some ((k % 2 : Nat) : ℤ) := by
      rw [evalInt_zemod (by decide) hk_ev (evalInt_const _ _ 2)]; rfl
    have hlt : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w64⟩) (.const 0)
        (.app2 (.zbin .emod .int) (.var (.iter 0)) (.const 2))) = some (if k % 2 = 1 then 1 else 0) :=
      evalInt_setp (evalInt_const _ _ 0) hr (by rcases hmod2 with h | h <;> simp [h] <;> decide)
    rw [evalInt_zadd ht20 hlt, Option.some.injEq]
    rcases hmod2 with h | h <;> simp [h] <;> omega
  have ht135 : evalInt env M₀ t135 = some ((((k + 1) / 2 : Nat) : ℤ) - 1) := by
    unfold t135; exact evalInt_zsub ht23 (evalInt_const _ _ 1)
  have ht136 : evalInt env M₀ t136 = some (((k / 2 : Nat) : ℤ) - 1) := by
    unfold t136; exact evalInt_zsub ht20 (evalInt_const _ _ 1)
  have ht134 : evalInt env M₀ t134 = some (20480 * (((k + 1) % 2 : Nat) : ℤ)) :=
    evalInt_madLo ht10 (evalInt_const _ _ 20480) (evalInt_const _ _ 0) (by
      rcases hmod2 with h | h
      · rw [show (k + 1) % 2 = 1 by omega]; decide
      · rw [show (k + 1) % 2 = 0 by omega]; decide)
  have ht137 : evalInt env M₀ t137 = some (512 * (((k + 1) % 2 : Nat) : ℤ)) :=
    evalInt_shl ht10 (evalInt_const _ _ 9) (by
      rcases hmod2 with h | h
      · rw [show (k + 1) % 2 = 1 by omega]; decide
      · rw [show (k + 1) % 2 = 0 by omega]; decide)
  have ht25 : evalInt env M₀ t25 = some 1 := by
    unfold t25
    have hn2 : 2 ≤ n := by omega
    have h4 : evalInt env M₀ t4 = some 1 := by rw [ov.ht4]; simp [hn2]
    have h24 : evalInt env M₀ t24 = some 1 :=
      evalInt_setp (evalInt_const _ _ 0) hk_ev (by
        simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w64_nonneg (z := 0) (by omega) (by omega),
          toSigned_w64_nonneg (z := ((k : Nat) : ℤ)) (by omega) (by omega), Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega)
    have hlt : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w64⟩) (.var (.iter 0)) t7) = some 1 :=
      evalInt_setp hk_ev (ov.ht7 hn2) (by
        simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w64_nonneg (z := ((k : Nat) : ℤ)) (by omega) (by omega),
          toSigned_w64_nonneg (z := ((n - 1 : Nat) : ℤ)) (by omega) (by omega), Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega)
    have h424 := evalInt_pbin_and h4 h24
    have hfinal := evalInt_pbin_and h424 hlt
    simpa using hfinal
  have ht17 : evalInt env M₀ t17 = some (16 + 6 * (k : ℤ)) := by
    unfold t17
    have h1 := evalInt_zadd hk_ev (evalInt_const _ _ 16)
    have h2 := evalInt_zadd h1 hk_ev
    have h3 := evalInt_zadd h2 hk_ev
    have h4 := evalInt_zadd h3 hk_ev
    have h5 := evalInt_zadd h4 hk_ev
    have h6 := evalInt_zadd h5 hk_ev
    exact h6.trans (congrArg some (by omega))
  have ht18 : evalInt env M₀ t18 = some ((16 + 8 * k : Nat) : ℤ) := by
    unfold t18
    have h1 := evalInt_zadd ht17 hk_ev
    have h2 := evalInt_zadd h1 hk_ev
    exact h2.trans (congrArg some (by try push_cast; omega))
  have ht26 : evalInt env M₀ t26 = some ((16 + 8 * k + 1 : Nat) : ℤ) := by
    unfold t26; exact (evalInt_zadd ht18 ht25).trans (congrArg some (by try push_cast; omega))
  have ht27 : evalInt env M₀ t27 = some ((16 + 8 * k + 2 : Nat) : ℤ) := by
    unfold t27; exact (evalInt_zadd ht26 ht25).trans (congrArg some (by try push_cast; omega))
  have ht28 : evalInt env M₀ t28 = some ((16 + 8 * k + 3 : Nat) : ℤ) := by
    unfold t28; exact (evalInt_zadd ht27 ht25).trans (congrArg some (by try push_cast; omega))
  have ht32 : evalInt env M₀ t32 = some ((16 + 8 * k + 4 : Nat) : ℤ) := by
    unfold t32; exact (evalInt_zadd ht28 ht25).trans (congrArg some (by try push_cast; omega))
  have ht34 : evalInt env M₀ t34 = some ((16 + 8 * k + 5 : Nat) : ℤ) := by
    unfold t34; exact (evalInt_zadd ht32 ht25).trans (congrArg some (by try push_cast; omega))
  have ht38 : evalInt env M₀ t38 = some ((16 + 8 * k + 6 : Nat) : ℤ) := by
    unfold t38; exact (evalInt_zadd ht34 ht25).trans (congrArg some (by try push_cast; omega))
  have ht39 : evalInt env M₀ t39 = some ((16 + 8 * k + 7 : Nat) : ℤ) := by
    unfold t39; exact (evalInt_zadd ht38 ht25).trans (congrArg some (by try push_cast; omega))
  exact ⟨ht13, ht16, ht19, ht22, ht30, ht31, ht36, ht37, ht20, ht21, ht23, ht135, ht136,
    ht134, ht137, ht26, ht27, ht28, ht34, ht38, ht39⟩

private structure ConsIterVals (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (n q : Nat) : Prop where
  ht48  : evalInt env M₀ t48 = some ((q % 2 : Nat) : ℤ)
  ht50  : evalInt env M₀ t50 = some (if q % 2 = 0 then 1 else 0)
  ht52  : evalInt env M₀ t52 = some (if q % 2 = 1 then 1 else 0)
  ht69  : evalInt env M₀ t69 = some (if q % 2 = 0 then 1 else 0)
  ht70  : evalInt env M₀ t70 = some (if q % 2 = 1 then 1 else 0)
  ht20  : evalInt env M₀ t20 = some ((q / 2 : Nat) : ℤ)
  ht135 : evalInt env M₀ t135 = some ((((q + 1) / 2 : Nat) : ℤ) - 1)
  ht141 : evalInt env M₀ t141 = some ((q + 1 : Nat) : ℤ)
  ht142 : evalInt env M₀ t142 = some (if q + 1 < n then 1 else 0)
  ht59  : evalInt env M₀ t59 = some ((44 * q : Nat) : ℤ)
  ht60  : evalInt env M₀ t60 = some ((44 * q + 1 : Nat) : ℤ)
  ht61  : evalInt env M₀ t61 = some ((44 * q + 2 : Nat) : ℤ)
  ht62  : evalInt env M₀ t62 = some ((44 * q + 3 : Nat) : ℤ)
  ht63  : evalInt env M₀ t63 = some ((44 * q + 4 : Nat) : ℤ)
  ht64  : evalInt env M₀ t64 = some ((44 * q + 5 : Nat) : ℤ)
  ht65  : evalInt env M₀ t65 = some ((44 * q + 6 : Nat) : ℤ)
  ht66  : evalInt env M₀ t66 = some ((44 * q + 7 : Nat) : ℤ)
  ht71  : evalInt env M₀ t71 = some ((44 * q + 9 : Nat) : ℤ)
  ht72  : evalInt env M₀ t72 = some ((44 * q + 10 : Nat) : ℤ)
  ht73  : evalInt env M₀ t73 = some ((44 * q + 11 : Nat) : ℤ)
  ht74  : evalInt env M₀ t74 = some ((44 * q + 12 : Nat) : ℤ)
  ht75  : evalInt env M₀ t75 = some ((44 * q + 13 : Nat) : ℤ)
  ht76  : evalInt env M₀ t76 = some ((44 * q + 14 : Nat) : ℤ)
  ht77  : evalInt env M₀ t77 = some ((44 * q + 15 : Nat) : ℤ)
  ht78  : evalInt env M₀ t78 = some ((44 * q + 16 : Nat) : ℤ)
  ht81  : evalInt env M₀ t81 = some ((44 * q + 19 : Nat) : ℤ)
  ht82  : evalInt env M₀ t82 = some ((44 * q + 20 : Nat) : ℤ)
  ht83  : evalInt env M₀ t83 = some ((44 * q + 21 : Nat) : ℤ)
  ht84  : evalInt env M₀ t84 = some ((44 * q + 22 : Nat) : ℤ)
  ht85  : evalInt env M₀ t85 = some ((44 * q + 23 : Nat) : ℤ)
  ht86  : evalInt env M₀ t86 = some ((44 * q + 24 : Nat) : ℤ)
  ht88  : evalInt env M₀ t88 = some ((44 * q + 26 : Nat) : ℤ)
  ht89  : evalInt env M₀ t89 = some ((44 * q + 27 : Nat) : ℤ)
  ht90  : evalInt env M₀ t90 = some ((44 * q + 28 : Nat) : ℤ)
  ht91  : evalInt env M₀ t91 = some ((44 * q + 29 : Nat) : ℤ)
  ht92  : evalInt env M₀ t92 = some ((44 * q + 30 : Nat) : ℤ)
  ht93  : evalInt env M₀ t93 = some ((44 * q + 31 : Nat) : ℤ)
  ht94  : evalInt env M₀ t94 = some ((44 * q + 32 : Nat) : ℤ)
  ht95  : evalInt env M₀ t95 = some ((44 * q + 33 : Nat) : ℤ)
  ht101 : evalInt env M₀ t101 = some ((44 * q + 36 : Nat) : ℤ)
  ht102 : evalInt env M₀ t102 = some ((44 * q + 37 : Nat) : ℤ)
  ht103 : evalInt env M₀ t103 = some ((44 * q + 38 : Nat) : ℤ)
  ht104 : evalInt env M₀ t104 = some ((44 * q + 39 : Nat) : ℤ)
  ht105 : evalInt env M₀ t105 = some ((44 * q + 40 : Nat) : ℤ)
  ht159 : evalInt env M₀ t159 = some (if q % 2 = 0 then 65728 else 67008)
  ht162 : evalInt env M₀ t162 = some (if q % 2 = 0 then 4611686293305360576 else 4611686293305361856)
  ht195 : evalInt env M₀ t195 = some (if q % 2 = 0 then 72384 else 73664)
  ht198 : evalInt env M₀ t198 = some (if q % 2 = 0 then 4611686293305367232 else 4611686293305368512)
  ht374 : evalInt env M₀ t374 = some (if q % 2 = 0 then 41949888 else 41951168)
  ht376 : evalInt env M₀ t376 = some (if q % 2 = 0 then 4611686293347244736 else 4611686293347246016)
  ht383 : evalInt env M₀ t383 = some (if q % 2 = 0 then 74944 else 76224)
  ht386 : evalInt env M₀ t386 = some (if q % 2 = 0 then 4611686293305369792 else 4611686293305371072)
  ht400 : evalInt env M₀ t400 = some (if q % 2 = 0 then 41943232 else 41944512)
  ht407 : evalInt env M₀ t407 = some (if q % 2 = 0 then 4611686293347238080 else 4611686293347239360)

private theorem eval_consIterVals {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n q : Nat}
    (ov : OuterVals env M₀ n) (hvq : env (.iter 0) = some (.int (q : ℤ)))
    (hqn : q < n) (hn_hi : n ≤ 26843547) :
    ConsIterVals env M₀ n q := by
  have hq_ev : evalInt env M₀ (.var (.iter 0)) = some (q : ℤ) := evalInt_var_int hvq
  have hmod2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
  have ht9 : evalInt env M₀ t9 = some ((q % 2 : Nat) : ℤ) :=
    evalInt_ibin hq_ev (evalInt_const _ _ 2) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, false_and, or_false,
        show (2 : ℤ) ≠ 0 by decide, Option.map_some, Option.some.injEq]
      rw [Int.tmod_eq_emod_of_nonneg (by omega)]
      have : ((q : ℤ) % 2) = ((q % 2 : Nat) : ℤ) := by exact_mod_cast rfl
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht48 : evalInt env M₀ t48 = some ((q % 2 : Nat) : ℤ) :=
    evalInt_ibin ht9 (evalInt_const _ _ 2) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht49 : evalInt env M₀ t49 = some (if q % 2 = 0 then 0 else 8) :=
    evalInt_shl ht48 (evalInt_const _ _ 3) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht50 : evalInt env M₀ t50 = some (if q % 2 = 0 then 1 else 0) :=
    evalInt_setp ht49 (evalInt_const _ _ 0) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht52 : evalInt env M₀ t52 = some (if q % 2 = 1 then 1 else 0) :=
    evalInt_setp ht49 (evalInt_const _ _ 8) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht68 : evalInt env M₀ t68 = some (if q % 2 = 0 then 32 else 40) :=
    evalInt_ibin ht49 (evalInt_const _ _ 32) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht69 : evalInt env M₀ t69 = some (if q % 2 = 0 then 1 else 0) :=
    evalInt_setp ht68 (evalInt_const _ _ 32) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht70 : evalInt env M₀ t70 = some (if q % 2 = 1 then 1 else 0) :=
    evalInt_setp ht68 (evalInt_const _ _ 40) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht20 : evalInt env M₀ t20 = some ((q / 2 : Nat) : ℤ) := by
    unfold t20; rw [evalInt_zediv (by decide) hq_ev (evalInt_const _ _ 2)]; rfl
  have ht23 : evalInt env M₀ t23 = some (((q + 1) / 2 : Nat) : ℤ) := by
    unfold t23
    have hr : evalInt env M₀ (.app2 (.zbin .emod .int) (.var (.iter 0)) (.const 2)) = some ((q % 2 : Nat) : ℤ) := by
      rw [evalInt_zemod (by decide) hq_ev (evalInt_const _ _ 2)]; rfl
    have hlt : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w64⟩) (.const 0)
        (.app2 (.zbin .emod .int) (.var (.iter 0)) (.const 2))) = some (if q % 2 = 1 then 1 else 0) :=
      evalInt_setp (evalInt_const _ _ 0) hr (by rcases hmod2 with h | h <;> simp [h] <;> decide)
    rw [evalInt_zadd ht20 hlt, Option.some.injEq]
    rcases hmod2 with h | h <;> simp [h] <;> omega
  have ht135 : evalInt env M₀ t135 = some ((((q + 1) / 2 : Nat) : ℤ) - 1) := by
    unfold t135; exact evalInt_zsub ht23 (evalInt_const _ _ 1)
  have ht141 : evalInt env M₀ t141 = some ((q + 1 : Nat) : ℤ) := by
    unfold t141; rw [evalInt_zadd hq_ev (evalInt_const _ _ 1)]; congr 1
  have ht142 : evalInt env M₀ t142 = some (if q + 1 < n then 1 else 0) := by
    unfold t142
    rw [evalInt_zcmp_lt ht141 ov.ht43, Option.some.injEq]
    split_ifs <;> omega
  have ht46 : evalInt env M₀ t46 = some 1 := by
    unfold t46
    have h24 : evalInt env M₀ t24 = some 1 :=
      evalInt_setp (evalInt_const _ _ 0) hq_ev (by
        simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w64_nonneg (z := 0) (by omega) (by omega),
          toSigned_w64_nonneg (z := ((q : Nat) : ℤ)) (by omega) (by omega), Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega)
    have hlt : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w64⟩) (.var (.iter 0)) t43) = some 1 :=
      evalInt_setp hq_ev ov.ht43 (by
        simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w64_nonneg (z := ((q : Nat) : ℤ)) (by omega) (by omega),
          toSigned_w64_nonneg (z := ((n : Nat) : ℤ)) (by omega) (by omega), Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega)
    have h1 := evalInt_pbin_and ov.ht40 h24
    have h2 := evalInt_pbin_and h1 hlt
    simpa using h2
  have ht45 : evalInt env M₀ t45 = some (2 * (q : ℤ)) := by
    unfold t45; exact (evalInt_zadd hq_ev hq_ev).trans (congrArg some (by try push_cast; omega))
  have ht53 : evalInt env M₀ t53 = some (8 * (q : ℤ)) := by
    unfold t53; exact (evalInt_zadd6 ht45 hq_ev).trans (congrArg some (by try push_cast; omega))
  have ht54 : evalInt env M₀ t54 = some (14 * (q : ℤ)) := by
    unfold t54; exact (evalInt_zadd6 ht53 hq_ev).trans (congrArg some (by try push_cast; omega))
  have ht55 : evalInt env M₀ t55 = some (20 * (q : ℤ)) := by
    unfold t55; exact (evalInt_zadd6 ht54 hq_ev).trans (congrArg some (by try push_cast; omega))
  have ht56 : evalInt env M₀ t56 = some (26 * (q : ℤ)) := by
    unfold t56; exact (evalInt_zadd6 ht55 hq_ev).trans (congrArg some (by try push_cast; omega))
  have ht57 : evalInt env M₀ t57 = some (32 * (q : ℤ)) := by
    unfold t57; exact (evalInt_zadd6 ht56 hq_ev).trans (congrArg some (by try push_cast; omega))
  have ht58 : evalInt env M₀ t58 = some (38 * (q : ℤ)) := by
    unfold t58; exact (evalInt_zadd6 ht57 hq_ev).trans (congrArg some (by try push_cast; omega))
  have ht59 : evalInt env M₀ t59 = some ((44 * q : Nat) : ℤ) := by
    unfold t59; exact (evalInt_zadd6 ht58 hq_ev).trans (congrArg some (by try push_cast; omega))
  have ht60 : evalInt env M₀ t60 = some ((44 * q + 1 : Nat) : ℤ) := by
    unfold t60; exact (evalInt_zadd ht59 ht46).trans (congrArg some (by try push_cast; omega))
  have ht61 : evalInt env M₀ t61 = some ((44 * q + 2 : Nat) : ℤ) := by
    unfold t61; exact (evalInt_zadd ht60 ht46).trans (congrArg some (by try push_cast; omega))
  have ht62 : evalInt env M₀ t62 = some ((44 * q + 3 : Nat) : ℤ) := by
    unfold t62; exact (evalInt_zadd ht61 ht46).trans (congrArg some (by try push_cast; omega))
  have ht63 : evalInt env M₀ t63 = some ((44 * q + 4 : Nat) : ℤ) := by
    unfold t63; exact (evalInt_zadd ht62 ht46).trans (congrArg some (by try push_cast; omega))
  have ht64 : evalInt env M₀ t64 = some ((44 * q + 5 : Nat) : ℤ) := by
    unfold t64; exact (evalInt_zadd ht63 ht46).trans (congrArg some (by try push_cast; omega))
  have ht65 : evalInt env M₀ t65 = some ((44 * q + 6 : Nat) : ℤ) := by
    unfold t65; exact (evalInt_zadd ht64 ht46).trans (congrArg some (by try push_cast; omega))
  have ht66 : evalInt env M₀ t66 = some ((44 * q + 7 : Nat) : ℤ) := by
    unfold t66; exact (evalInt_zadd ht65 ht46).trans (congrArg some (by try push_cast; omega))
  have ht67 : evalInt env M₀ t67 = some ((44 * q + 8 : Nat) : ℤ) := by
    unfold t67; exact (evalInt_zadd ht66 ht46).trans (congrArg some (by try push_cast; omega))
  have ht71 : evalInt env M₀ t71 = some ((44 * q + 9 : Nat) : ℤ) := by
    unfold t71; exact (evalInt_zadd ht67 ht46).trans (congrArg some (by try push_cast; omega))
  have ht72 : evalInt env M₀ t72 = some ((44 * q + 10 : Nat) : ℤ) := by
    unfold t72; exact (evalInt_zadd ht71 ht46).trans (congrArg some (by try push_cast; omega))
  have ht73 : evalInt env M₀ t73 = some ((44 * q + 11 : Nat) : ℤ) := by
    unfold t73; exact (evalInt_zadd ht72 ht46).trans (congrArg some (by try push_cast; omega))
  have ht74 : evalInt env M₀ t74 = some ((44 * q + 12 : Nat) : ℤ) := by
    unfold t74; exact (evalInt_zadd ht73 ht46).trans (congrArg some (by try push_cast; omega))
  have ht75 : evalInt env M₀ t75 = some ((44 * q + 13 : Nat) : ℤ) := by
    unfold t75; exact (evalInt_zadd ht74 ht46).trans (congrArg some (by try push_cast; omega))
  have ht76 : evalInt env M₀ t76 = some ((44 * q + 14 : Nat) : ℤ) := by
    unfold t76; exact (evalInt_zadd ht75 ht46).trans (congrArg some (by try push_cast; omega))
  have ht77 : evalInt env M₀ t77 = some ((44 * q + 15 : Nat) : ℤ) := by
    unfold t77; exact (evalInt_zadd ht76 ht46).trans (congrArg some (by try push_cast; omega))
  have ht78 : evalInt env M₀ t78 = some ((44 * q + 16 : Nat) : ℤ) := by
    unfold t78; exact (evalInt_zadd ht77 ht46).trans (congrArg some (by try push_cast; omega))
  have ht79 : evalInt env M₀ t79 = some ((44 * q + 17 : Nat) : ℤ) := by
    unfold t79; exact (evalInt_zadd ht78 ht46).trans (congrArg some (by try push_cast; omega))
  have ht80 : evalInt env M₀ t80 = some ((44 * q + 18 : Nat) : ℤ) := by
    unfold t80; exact (evalInt_zadd ht79 ht46).trans (congrArg some (by try push_cast; omega))
  have ht81 : evalInt env M₀ t81 = some ((44 * q + 19 : Nat) : ℤ) := by
    unfold t81; exact (evalInt_zadd ht80 ht46).trans (congrArg some (by try push_cast; omega))
  have ht82 : evalInt env M₀ t82 = some ((44 * q + 20 : Nat) : ℤ) := by
    unfold t82; exact (evalInt_zadd ht81 ht46).trans (congrArg some (by try push_cast; omega))
  have ht83 : evalInt env M₀ t83 = some ((44 * q + 21 : Nat) : ℤ) := by
    unfold t83; exact (evalInt_zadd ht82 ht46).trans (congrArg some (by try push_cast; omega))
  have ht84 : evalInt env M₀ t84 = some ((44 * q + 22 : Nat) : ℤ) := by
    unfold t84; exact (evalInt_zadd ht83 ht46).trans (congrArg some (by try push_cast; omega))
  have ht85 : evalInt env M₀ t85 = some ((44 * q + 23 : Nat) : ℤ) := by
    unfold t85; exact (evalInt_zadd ht84 ht46).trans (congrArg some (by try push_cast; omega))
  have ht86 : evalInt env M₀ t86 = some ((44 * q + 24 : Nat) : ℤ) := by
    unfold t86; exact (evalInt_zadd ht85 ht46).trans (congrArg some (by try push_cast; omega))
  have ht87 : evalInt env M₀ t87 = some ((44 * q + 25 : Nat) : ℤ) := by
    unfold t87; exact (evalInt_zadd ht86 ht46).trans (congrArg some (by try push_cast; omega))
  have ht88 : evalInt env M₀ t88 = some ((44 * q + 26 : Nat) : ℤ) := by
    unfold t88; exact (evalInt_zadd ht87 ht46).trans (congrArg some (by try push_cast; omega))
  have ht89 : evalInt env M₀ t89 = some ((44 * q + 27 : Nat) : ℤ) := by
    unfold t89; exact (evalInt_zadd ht88 ht46).trans (congrArg some (by try push_cast; omega))
  have ht90 : evalInt env M₀ t90 = some ((44 * q + 28 : Nat) : ℤ) := by
    unfold t90; exact (evalInt_zadd ht89 ht46).trans (congrArg some (by try push_cast; omega))
  have ht91 : evalInt env M₀ t91 = some ((44 * q + 29 : Nat) : ℤ) := by
    unfold t91; exact (evalInt_zadd ht90 ht46).trans (congrArg some (by try push_cast; omega))
  have ht92 : evalInt env M₀ t92 = some ((44 * q + 30 : Nat) : ℤ) := by
    unfold t92; exact (evalInt_zadd ht91 ht46).trans (congrArg some (by try push_cast; omega))
  have ht93 : evalInt env M₀ t93 = some ((44 * q + 31 : Nat) : ℤ) := by
    unfold t93; exact (evalInt_zadd ht92 ht46).trans (congrArg some (by try push_cast; omega))
  have ht94 : evalInt env M₀ t94 = some ((44 * q + 32 : Nat) : ℤ) := by
    unfold t94; exact (evalInt_zadd ht93 ht46).trans (congrArg some (by try push_cast; omega))
  have ht95 : evalInt env M₀ t95 = some ((44 * q + 33 : Nat) : ℤ) := by
    unfold t95; exact (evalInt_zadd ht94 ht46).trans (congrArg some (by try push_cast; omega))
  have ht96 : evalInt env M₀ t96 = some ((44 * q + 34 : Nat) : ℤ) := by
    unfold t96; exact (evalInt_zadd ht95 ht46).trans (congrArg some (by try push_cast; omega))
  have ht97 : evalInt env M₀ t97 = some ((44 * q + 35 : Nat) : ℤ) := by
    unfold t97; exact (evalInt_zadd ht96 ht46).trans (congrArg some (by try push_cast; omega))
  have ht101 : evalInt env M₀ t101 = some ((44 * q + 36 : Nat) : ℤ) := by
    unfold t101; exact (evalInt_zadd ht97 ht46).trans (congrArg some (by try push_cast; omega))
  have ht102 : evalInt env M₀ t102 = some ((44 * q + 37 : Nat) : ℤ) := by
    unfold t102; exact (evalInt_zadd ht101 ht46).trans (congrArg some (by try push_cast; omega))
  have ht103 : evalInt env M₀ t103 = some ((44 * q + 38 : Nat) : ℤ) := by
    unfold t103; exact (evalInt_zadd ht102 ht46).trans (congrArg some (by try push_cast; omega))
  have ht104 : evalInt env M₀ t104 = some ((44 * q + 39 : Nat) : ℤ) := by
    unfold t104; exact (evalInt_zadd ht103 ht46).trans (congrArg some (by try push_cast; omega))
  have ht105 : evalInt env M₀ t105 = some ((44 * q + 40 : Nat) : ℤ) := by
    unfold t105; exact (evalInt_zadd ht104 ht46).trans (congrArg some (by try push_cast; omega))
  have ht159 : evalInt env M₀ t159 = some (if q % 2 = 0 then 65728 else 67008) :=
    evalInt_madLo ht48 (evalInt_const _ _ 1280) (evalInt_const _ _ 65728) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht162 : evalInt env M₀ t162 = some (if q % 2 = 0 then 4611686293305360576 else 4611686293305361856) :=
    evalInt_pack ht159 (evalInt_const _ _ 1073741888) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht194 : evalInt env M₀ t194 = some (if q % 2 = 0 then 0 else 1280) :=
    evalInt_ibin ht48 (evalInt_const _ _ 1280) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht195 : evalInt env M₀ t195 = some (if q % 2 = 0 then 72384 else 73664) :=
    evalInt_ibin ht194 (evalInt_const _ _ 72384) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht198 : evalInt env M₀ t198 = some (if q % 2 = 0 then 4611686293305367232 else 4611686293305368512) :=
    evalInt_pack ht195 (evalInt_const _ _ 1073741888) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht374 : evalInt env M₀ t374 = some (if q % 2 = 0 then 41949888 else 41951168) :=
    evalInt_ibin ht194 (evalInt_const _ _ 41949888) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht376 : evalInt env M₀ t376 = some (if q % 2 = 0 then 4611686293347244736 else 4611686293347246016) :=
    evalInt_pack ht374 (evalInt_const _ _ 1073741888) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht383 : evalInt env M₀ t383 = some (if q % 2 = 0 then 74944 else 76224) :=
    evalInt_ibin ht194 (evalInt_const _ _ 74944) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht386 : evalInt env M₀ t386 = some (if q % 2 = 0 then 4611686293305369792 else 4611686293305371072) :=
    evalInt_pack ht383 (evalInt_const _ _ 1073741888) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht400 : evalInt env M₀ t400 = some (if q % 2 = 0 then 41943232 else 41944512) :=
    evalInt_madLo ht48 (evalInt_const _ _ 1280) (evalInt_const _ _ 41943232) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht407 : evalInt env M₀ t407 = some (if q % 2 = 0 then 4611686293347238080 else 4611686293347239360) :=
    evalInt_pack ht400 (evalInt_const _ _ 1073741888) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  exact ⟨ht48, ht50, ht52, ht69, ht70, ht20, ht135, ht141, ht142,
    ht59, ht60, ht61, ht62, ht63, ht64, ht65, ht66,
    ht71, ht72, ht73, ht74, ht75, ht76, ht77, ht78, ht81,
    ht82, ht83, ht84, ht85, ht86, ht88, ht89, ht90, ht91, ht92, ht93, ht94, ht95,
    ht101, ht102, ht103, ht104, ht105,
    ht159, ht162, ht195, ht198, ht374, ht376, ht383, ht386, ht400, ht407⟩

/-! ### 3.3 Thread-ID Guard & Address Base Evaluators (`t < 384`) -/

private structure TidVals (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (t : Nat) : Prop where
  ht127 : evalInt env M₀ t127 = some ((t / 32 : Nat) : ℤ)
  ht132 : evalInt env M₀ t132 = some (if t = 0 then 1 else 0)
  ht139 : evalInt env M₀ t139 = some (if 32 ≤ t ∧ t < 64 then 1 else 0)
  ht131 : evalInt env M₀ t131 = some (if t % 32 = 0 then 1 else 0)
  ht150 : evalInt env M₀ t150 = some (if 128 ≤ t ∧ t < 256 ∧ t % 32 = 0 then 1 else 0)
  ht527 : evalInt env M₀ t527 = some (if t = 128 then 1 else 0)
  ht582 : evalInt env M₀ t582 = some (if 128 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 then 1 else 0)
  ht584 : evalInt env M₀ t584 = some (if 128 < t ∧ t < 160 then 1 else 0)
  ht586 : evalInt env M₀ t586 = some (if 256 ≤ t ∧ t < 384 ∧ t % 32 = 0 then 1 else 0)
  ht588 : evalInt env M₀ t588 = some (if 256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0 then 1 else 0)
  ht152 : evalInt env M₀ t152 = some ((32 * (t / 32) : Nat) : ℤ)
  ht223 : evalInt env M₀ t223 = some ((2 * (t % 4) : Nat) : ℤ)
  ht239 : evalInt env M₀ t239 = some (((t % 32) / 4 : Nat) : ℤ)
  ht240 : evalInt env M₀ t240 = some ((2 * ((t % 32) / 4) : Nat) : ℤ)
  ht242 : evalInt env M₀ t242 = some ((2 * (t % 4) + 1 : Nat) : ℤ)
  ht434 : evalInt env M₀ t434 = some ((4 * (t % 4) : Nat) : ℤ)
  ht435 : evalInt env M₀ t435 = some ((4 * (t % 4) + 2 : Nat) : ℤ)
  ht157 : 128 ≤ t → evalInt env M₀ t157 = some (if t < 256 then 4800 else 5312)
  ht192 : 128 ≤ t → evalInt env M₀ t192 = some (if t < 256 then 2752 else 3264)
  ht381 : 128 ≤ t → evalInt env M₀ t381 = some (if t < 256 then 4800 else 5824)
  ht177 : 128 ≤ t → evalInt env M₀ t177 = some ((t - 128 : Nat) : ℤ)
  ht178 : 128 ≤ t → evalInt env M₀ t178 = some (((t - 128) % 128 : Nat) : ℤ)
  ht413 : 128 ≤ t → evalInt env M₀ t413 = some ((20480 * (if t < 256 then 0 else 1) + 16 * ((t - 128) % 128) : Nat) : ℤ)

private theorem eval_tidVals {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : Nat}
    (htid : env .tid = some (.int (t : ℤ))) (ht384 : t < 384) :
    TidVals env M₀ t := by
  have ht_ev : evalInt env M₀ (.var .tid) = some (t : ℤ) := evalInt_var_int htid
  have ht127 : evalInt env M₀ t127 = some ((t / 32 : Nat) : ℤ) :=
    evalInt_shr ht_ev (evalInt_const _ _ 5) (by
      simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq,
        show min (5 : ℤ).toNat 32 = 5 by decide]
      have : (t : ℤ) / 2 ^ 5 = ((t / 32 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht128 : evalInt env M₀ t128 = some (if t / 32 ≠ 0 then 1 else 0) :=
    evalInt_setp ht127 (evalInt_const _ _ 0) (by
      simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq, Option.some.injEq]
      split_ifs <;> omega)
  have ht129 : evalInt env M₀ t129 = some ((t % 32 : Nat) : ℤ) := by
    have h := evalInt_and_nat (ty := ⟨.b, .w32⟩) (by decide) ht_ev (evalInt_const _ _ 31) (by simp [Width.bits]; omega) (by decide)
    have h2 : (t &&& 31) = t % 32 := Nat.and_two_pow_sub_one_eq_mod t 5
    simpa [t129, h2] using h
  have ht130 : evalInt env M₀ t130 = some (if t % 32 = 0 then 1 else 0) :=
    evalInt_setp ht129 (evalInt_const _ _ 0) (by
      simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq, Option.some.injEq]
      split_ifs <;> omega)
  have ht131 : evalInt env M₀ t131 = some (if t % 32 = 0 then 1 else 0) := by
    unfold t131
    have h1 := evalInt_pnot_ite ht130
    have h2 := evalInt_pnot_ite h1
    rw [h2]; congr 1; by_cases h : t % 32 = 0 <;> simp [h]
  have ht132 : evalInt env M₀ t132 = some (if t = 0 then 1 else 0) := by
    unfold t132
    have h1 := evalInt_pnot_ite ht128
    have h2 := evalInt_and_ite h1 ht131
    rw [h2]; congr 1; by_cases h : t = 0 <;> simp [h]; omega
  have ht138 : evalInt env M₀ t138 = some (if 3 < t / 32 then 1 else 0) :=
    evalInt_setp ht127 (evalInt_const _ _ 3) (by
      simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte,
        toSigned_w32_nonneg (z := ((t / 32 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w32_nonneg (z := 3) (by omega) (by omega),
        Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega)
  have ht139 : evalInt env M₀ t139 = some (if 32 ≤ t ∧ t < 64 then 1 else 0) := by
    unfold t139
    have hn138 := evalInt_pnot_ite ht138
    have h1 := evalInt_and_ite ht128 hn138
    have hne1 : evalInt env M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) t127 (.const 1)) = some (if t / 32 ≠ 1 then 1 else 0) :=
      evalInt_setp ht127 (evalInt_const _ _ 1) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq, Option.some.injEq]
        split_ifs <;> omega)
    have h2 := evalInt_pnot_ite hne1
    have h3 := evalInt_and_ite h1 h2
    rw [h3]; congr 1; by_cases h : 32 ≤ t ∧ t < 64 <;> simp [h] <;> omega
  have ht145 : evalInt env M₀ t145 = some (if 128 ≤ t then 1 else 0) := by
    unfold t145
    rw [evalInt_and_ite ht128 ht138]; congr 1; by_cases h : 128 ≤ t <;> simp [h] <;> omega
  have ht146 : evalInt env M₀ t146 = some ((t / 128 : Nat) : ℤ) :=
    evalInt_ibin ht_ev (evalInt_const _ _ 128) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, false_and, or_false,
        show (128 : ℤ) ≠ 0 by decide, Option.map_some, Option.some.injEq]
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
      have : (t : ℤ) / 128 = ((t / 128 : Nat) : ℤ) := by exact_mod_cast rfl
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht147 : evalInt env M₀ t147 = some (if 128 ≤ t ∧ t < 256 then 1 else 0) := by
    unfold t147
    have heq1 : evalInt env M₀ (.app2 (.setp .eq ⟨.b, .w64⟩) t146 (.const 1)) = some (if t / 128 = 1 then 1 else 0) :=
      evalInt_setp ht146 (evalInt_const _ _ 1) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq, Option.some.injEq]
        split_ifs <;> omega)
    rw [evalInt_and_ite ht145 heq1]; congr 1; by_cases h : 128 ≤ t ∧ t < 256 <;> simp [h] <;> omega
  have ht585 : evalInt env M₀ t585 = some (if 256 ≤ t ∧ t < 384 then 1 else 0) := by
    unfold t585
    have heq2 : evalInt env M₀ (.app2 (.setp .eq ⟨.b, .w64⟩) t146 (.const 2)) = some (if t / 128 = 2 then 1 else 0) :=
      evalInt_setp ht146 (evalInt_const _ _ 2) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq, Option.some.injEq]
        split_ifs <;> omega)
    rw [evalInt_and_ite ht145 heq2]; congr 1; by_cases h : 256 ≤ t ∧ t < 384 <;> simp [h] <;> omega
  have ht148 : evalInt env M₀ t148 = some (if t % 32 ≠ 0 then 1 else 0) :=
    evalInt_setp ht129 (evalInt_const _ _ 0) (by
      simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq, Option.some.injEq]
      split_ifs <;> omega)
  have ht149 : evalInt env M₀ t149 = some (if t % 32 = 0 then 1 else 0) := by
    unfold t149; rw [evalInt_pnot_ite ht148]; congr 1; by_cases h : t % 32 = 0 <;> simp [h]
  have ht150 : evalInt env M₀ t150 = some (if 128 ≤ t ∧ t < 256 ∧ t % 32 = 0 then 1 else 0) := by
    unfold t150; rw [evalInt_and_ite ht147 ht149]; congr 1; by_cases h : 128 ≤ t ∧ t < 256 ∧ t % 32 = 0 <;> simp [h] <;> omega
  have ht526 : evalInt env M₀ t526 = some (if 128 ≤ t ∧ t < 160 then 1 else 0) := by
    unfold t526
    have hne4 : evalInt env M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) t127 (.const 4)) = some (if t / 32 ≠ 4 then 1 else 0) :=
      evalInt_setp ht127 (evalInt_const _ _ 4) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq, Option.some.injEq]
        split_ifs <;> omega)
    rw [evalInt_pnot_ite hne4]; congr 1; by_cases h : 128 ≤ t ∧ t < 160 <;> simp [h] <;> omega
  have ht527 : evalInt env M₀ t527 = some (if t = 128 then 1 else 0) := by
    unfold t527; rw [evalInt_and_ite ht526 ht150]; congr 1; by_cases h : t = 128 <;> simp [h] <;> omega
  have ht582 : evalInt env M₀ t582 = some (if 128 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 then 1 else 0) := by
    unfold t582; rw [evalInt_and_ite ht147 ht148]; congr 1; by_cases h : 128 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 <;> simp [h] <;> omega
  have ht584 : evalInt env M₀ t584 = some (if 128 < t ∧ t < 160 then 1 else 0) := by
    unfold t584; rw [evalInt_and_ite ht526 ht582]; congr 1; by_cases h : 128 < t ∧ t < 160 <;> simp [h] <;> omega
  have ht586 : evalInt env M₀ t586 = some (if 256 ≤ t ∧ t < 384 ∧ t % 32 = 0 then 1 else 0) := by
    unfold t586; rw [evalInt_and_ite ht585 ht149]; congr 1; by_cases h : 256 ≤ t ∧ t < 384 ∧ t % 32 = 0 <;> simp [h] <;> omega
  have ht588 : evalInt env M₀ t588 = some (if 256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0 then 1 else 0) := by
    unfold t588; rw [evalInt_and_ite ht585 ht148]; congr 1; by_cases h : 256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0 <;> simp [h] <;> omega
  have ht152 : evalInt env M₀ t152 = some ((32 * (t / 32) : Nat) : ℤ) :=
    evalInt_shl ht127 (evalInt_const _ _ 5) (by
      simp only [Fn2.eval, Width.bits, Option.some.injEq, show min (5 : ℤ).toNat 32 = 5 by decide]
      have : ((t / 32 : Nat) : ℤ) * 2 ^ 5 = ((32 * (t / 32) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht223 : evalInt env M₀ t223 = some ((2 * (t % 4) : Nat) : ℤ) := by
    unfold t223
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩) (.var .tid) (.const 3)) = some ((t % 4 : Nat) : ℤ) := by
      have h := evalInt_and_nat (ty := ⟨.u, .w32⟩) (by decide) ht_ev (evalInt_const _ _ 3) (by simp [Width.bits]; omega) (by decide)
      have h2 : (t &&& 3) = t % 4 := Nat.and_two_pow_sub_one_eq_mod t 2
      simpa [h2] using h
    exact evalInt_shl hand (evalInt_const _ _ 1) (by
      simp only [Fn2.eval, Width.bits, Option.some.injEq, show min (1 : ℤ).toNat 32 = 1 by decide]
      have : ((t % 4 : Nat) : ℤ) * 2 ^ 1 = ((2 * (t % 4) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht239 : evalInt env M₀ t239 = some (((t % 32) / 4 : Nat) : ℤ) := by
    unfold t239
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩) (.var .tid) (.const 31)) = some ((t % 32 : Nat) : ℤ) := by
      have h := evalInt_and_nat (ty := ⟨.u, .w32⟩) (by decide) ht_ev (evalInt_const _ _ 31) (by simp [Width.bits]; omega) (by decide)
      have h2 : (t &&& 31) = t % 32 := Nat.and_two_pow_sub_one_eq_mod t 5
      simpa [h2] using h
    exact evalInt_shr hand (evalInt_const _ _ 2) (by
      simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
      rw [show min (2 : ℤ).toNat 32 = 2 by decide]
      have : ((t % 32 : Nat) : ℤ) / 2 ^ 2 = (((t % 32) / 4 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht240 : evalInt env M₀ t240 = some ((2 * ((t % 32) / 4) : Nat) : ℤ) :=
    evalInt_shl ht239 (evalInt_const _ _ 1) (by
      simp only [Fn2.eval, Width.bits, Option.some.injEq, show min (1 : ℤ).toNat 32 = 1 by decide]
      have : (((t % 32) / 4 : Nat) : ℤ) * 2 ^ 1 = ((2 * ((t % 32) / 4) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht242 : evalInt env M₀ t242 = some ((2 * (t % 4) + 1 : Nat) : ℤ) :=
    evalInt_ibin ht223 (evalInt_const _ _ 1) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : ((2 * (t % 4) : Nat) : ℤ) + 1 = ((2 * (t % 4) + 1 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht434 : evalInt env M₀ t434 = some ((4 * (t % 4) : Nat) : ℤ) :=
    evalInt_shl ht223 (evalInt_const _ _ 1) (by
      simp only [Fn2.eval, Width.bits, Option.some.injEq, show min (1 : ℤ).toNat 32 = 1 by decide]
      have : ((2 * (t % 4) : Nat) : ℤ) * 2 ^ 1 = ((4 * (t % 4) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht435 : evalInt env M₀ t435 = some ((4 * (t % 4) + 2 : Nat) : ℤ) :=
    evalInt_shl ht242 (evalInt_const _ _ 1) (by
      simp only [Fn2.eval, Width.bits, Option.some.injEq, show min (1 : ℤ).toNat 32 = 1 by decide]
      have : ((2 * (t % 4) + 1 : Nat) : ℤ) * 2 ^ 1 = ((4 * (t % 4) + 2 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht155 : 128 ≤ t → evalInt env M₀ t155 = some (if t < 256 then 0 else 1) := by
    intro ht1
    have ht153 : evalInt env M₀ t153 = some ((32 * (t / 32) - 128 : Nat) : ℤ) := by
      unfold t153
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t152 (.const 4294967168)) = some ((32 * (t / 32) - 128 : Nat) : ℤ) :=
        evalInt_ibin ht152 (evalInt_const _ _ 4294967168) (by
          simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq,
            toSigned_w32_nonneg (z := ((32 * (t / 32) : Nat) : ℤ)) (by omega) (by omega)]
          exact toSigned_w32_sub128 (by omega) (by omega))
      exact evalInt_cvt ha (by
        simp only [Fn1.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, false_and, Option.some.injEq]
        rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)])
    have ht154 : evalInt env M₀ t154 = some (if t < 256 then 0 else 1) := by
      unfold t154
      have hs15 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩) t153 (.const 15)) = some 0 :=
        evalInt_shr ht153 (evalInt_const _ _ 15) (by
          simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := ((32 * (t / 32) - 128 : Nat) : ℤ)) (by omega) (by omega),
            Option.some.injEq, show min (15 : ℤ).toNat 16 = 15 by decide]
          have : ((32 * (t / 32) - 128 : Nat) : ℤ) / 2 ^ 15 = 0 := by omega
          rw [this]; decide)
      have hs9 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) t153 (.const 15)) (.const 9)) = some 0 :=
        evalInt_shr hs15 (evalInt_const _ _ 9) (by decide)
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) t153 (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) t153 (.const 15)) (.const 9))) =
          some ((32 * (t / 32) - 128 : Nat) : ℤ) :=
        evalInt_ibin ht153 hs9 (by
          simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w16_nonneg (z := ((32 * (t / 32) - 128 : Nat) : ℤ)) (by omega) (by omega),
            toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]
          exact Int.emod_eq_of_lt (by omega) (by omega))
      have hs7 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩) (.app2 (.ibin .add ⟨.s, .w16⟩) t153 (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) t153 (.const 15)) (.const 9))) (.const 7)) =
          some (if t < 256 then 0 else 1) :=
        evalInt_shr ha (evalInt_const _ _ 7) (by
          simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := ((32 * (t / 32) - 128 : Nat) : ℤ)) (by omega) (by omega),
            Option.some.injEq, show min (7 : ℤ).toNat 16 = 7 by decide]
          by_cases hwg : t < 256
          · have : ((32 * (t / 32) - 128 : Nat) : ℤ) / 2 ^ 7 = 0 := by omega
            rw [this]; simp [hwg]
          · have : ((32 * (t / 32) - 128 : Nat) : ℤ) / 2 ^ 7 = 1 := by omega
            rw [this]; simp [hwg])
      exact evalInt_cvt hs7 (by by_cases hwg : t < 256 <;> simp [hwg] <;> decide)
    unfold t155
    by_cases hwg : t < 256
    · simp only [hwg, ↓reduceIte] at ht154 ⊢
      have hs31 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t154 (.const 31)) = some 0 := evalInt_shr ht154 (evalInt_const _ _ 31) (by decide)
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t154 (.app2 (.shr ⟨.u, .w32⟩) t154 (.const 31))) = some 0 := evalInt_ibin ht154 hs31 (by decide)
      have hm : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t154 (.app2 (.shr ⟨.u, .w32⟩) t154 (.const 31))) (.const 4294967294)) = some 0 := evalInt_ibin ha (evalInt_const _ _ 4294967294) (by decide)
      exact evalInt_ibin ht154 hm (by decide)
    · simp only [hwg, ↓reduceIte] at ht154 ⊢
      have hs31 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t154 (.const 31)) = some 0 := evalInt_shr ht154 (evalInt_const _ _ 31) (by decide)
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t154 (.app2 (.shr ⟨.u, .w32⟩) t154 (.const 31))) = some 1 := evalInt_ibin ht154 hs31 (by decide)
      have hm : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t154 (.app2 (.shr ⟨.u, .w32⟩) t154 (.const 31))) (.const 4294967294)) = some 0 := evalInt_ibin ha (evalInt_const _ _ 4294967294) (by decide)
      exact evalInt_ibin ht154 hm (by decide)
  have ht156 : 128 ≤ t → evalInt env M₀ t156 = some (if t < 256 then 0 else 8192) := fun ht1 =>
    evalInt_shl (ht155 ht1) (evalInt_const _ _ 13) (by by_cases hwg : t < 256 <;> simp [hwg] <;> decide)
  have ht157 : 128 ≤ t → evalInt env M₀ t157 = some (if t < 256 then 4800 else 5312) := fun ht1 => by
    unfold t157
    have e156 := ht156 ht1
    by_cases hwg : t < 256
    · simp only [hwg, ↓reduceIte] at e156 ⊢
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t156 (.const 76800)) = some 76800 := evalInt_ibin e156 (evalInt_const _ _ 76800) (by decide)
      have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t156 (.const 76800)) (.const 4)) = some 4800 := evalInt_shr ha (evalInt_const _ _ 4) (by decide)
      have hm : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t156 (.const 76800)) (.const 4)) (.const 16320)) = some 4800 := evalInt_ibin hs (evalInt_const _ _ 16320) (by decide)
      exact evalInt_cvt hm (by decide)
    · simp only [hwg, ↓reduceIte] at e156 ⊢
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t156 (.const 76800)) = some 84992 := evalInt_ibin e156 (evalInt_const _ _ 76800) (by decide)
      have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t156 (.const 76800)) (.const 4)) = some 5312 := evalInt_shr ha (evalInt_const _ _ 4) (by decide)
      have hm : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t156 (.const 76800)) (.const 4)) (.const 16320)) = some 5312 := evalInt_ibin hs (evalInt_const _ _ 16320) (by decide)
      exact evalInt_cvt hm (by decide)
  have ht192 : 128 ≤ t → evalInt env M₀ t192 = some (if t < 256 then 2752 else 3264) := fun ht1 => by
    unfold t192
    have e156 := ht156 ht1
    by_cases hwg : t < 256
    · simp only [hwg, ↓reduceIte] at e156 ⊢
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t156 (.const 44032)) = some 44032 := evalInt_ibin e156 (evalInt_const _ _ 44032) (by decide)
      have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t156 (.const 44032)) (.const 4)) = some 2752 := evalInt_shr ha (evalInt_const _ _ 4) (by decide)
      have hm : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t156 (.const 44032)) (.const 4)) (.const 16320)) = some 2752 := evalInt_ibin hs (evalInt_const _ _ 16320) (by decide)
      exact evalInt_cvt hm (by decide)
    · simp only [hwg, ↓reduceIte] at e156 ⊢
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t156 (.const 44032)) = some 52224 := evalInt_ibin e156 (evalInt_const _ _ 44032) (by decide)
      have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t156 (.const 44032)) (.const 4)) = some 3264 := evalInt_shr ha (evalInt_const _ _ 4) (by decide)
      have hm : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t156 (.const 44032)) (.const 4)) (.const 16320)) = some 3264 := evalInt_ibin hs (evalInt_const _ _ 16320) (by decide)
      exact evalInt_cvt hm (by decide)
  have ht381 : 128 ≤ t → evalInt env M₀ t381 = some (if t < 256 then 4800 else 5824) := fun ht1 => by
    unfold t381
    have e155 := ht155 ht1
    by_cases hwg : t < 256
    · simp only [hwg, ↓reduceIte] at e155 ⊢
      have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t155 (.const 14)) = some 0 := evalInt_shl e155 (evalInt_const _ _ 14) (by decide)
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) t155 (.const 14)) (.const 76800)) = some 76800 := evalInt_ibin hsh (evalInt_const _ _ 76800) (by decide)
      have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) t155 (.const 14)) (.const 76800)) (.const 4)) = some 4800 := evalInt_shr ha (evalInt_const _ _ 4) (by decide)
      have hm : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) t155 (.const 14)) (.const 76800)) (.const 4)) (.const 16320)) = some 4800 := evalInt_ibin hs (evalInt_const _ _ 16320) (by decide)
      exact evalInt_cvt hm (by decide)
    · simp only [hwg, ↓reduceIte] at e155 ⊢
      have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t155 (.const 14)) = some 16384 := evalInt_shl e155 (evalInt_const _ _ 14) (by decide)
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) t155 (.const 14)) (.const 76800)) = some 93184 := evalInt_ibin hsh (evalInt_const _ _ 76800) (by decide)
      have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) t155 (.const 14)) (.const 76800)) (.const 4)) = some 5824 := evalInt_shr ha (evalInt_const _ _ 4) (by decide)
      have hm : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) t155 (.const 14)) (.const 76800)) (.const 4)) (.const 16320)) = some 5824 := evalInt_ibin hs (evalInt_const _ _ 16320) (by decide)
      exact evalInt_cvt hm (by decide)
  have ht176 : 128 ≤ t → evalInt env M₀ t176 = some ((t - 128 : Nat) : ℤ) := fun ht1 => by
    unfold t176
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid) (.const 4294967168)) = some ((t - 128 : Nat) : ℤ) :=
      evalInt_ibin ht_ev (evalInt_const _ _ 4294967168) (by
        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq,
          toSigned_w32_nonneg (z := ((t : Nat) : ℤ)) (by omega) (by omega)]
        exact toSigned_w32_sub128 ht1 (by omega))
    exact evalInt_cvt ha (by
      simp only [Fn1.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, false_and, Option.some.injEq]
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)])
  have ht177 : 128 ≤ t → evalInt env M₀ t177 = some ((t - 128 : Nat) : ℤ) := fun ht1 => by
    unfold t177
    have e176 := ht176 ht1
    have hs15 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩) t176 (.const 15)) = some 0 :=
      evalInt_shr e176 (evalInt_const _ _ 15) (by
        simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := ((t - 128 : Nat) : ℤ)) (by omega) (by omega),
          Option.some.injEq, show min (15 : ℤ).toNat 16 = 15 by decide]
        have : ((t - 128 : Nat) : ℤ) / 2 ^ 15 = 0 := by omega
        rw [this]; decide)
    have hs9 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) t176 (.const 15)) (.const 9)) = some 0 :=
      evalInt_shr hs15 (evalInt_const _ _ 9) (by decide)
    exact evalInt_ibin e176 hs9 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w16_nonneg (z := ((t - 128 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have ht178 : 128 ≤ t → evalInt env M₀ t178 = some (((t - 128) % 128 : Nat) : ℤ) := fun ht1 => by
    unfold t178
    have e176 := ht176 ht1
    have e177 := ht177 ht1
    have hm : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) t177 (.const 65408)) = some (if t < 256 then 0 else 128) := by
      have h := evalInt_and_nat (ty := ⟨.b, .w16⟩) (by decide) e177 (evalInt_const _ _ 65408) (by simp [Width.bits]; omega) (by decide)
      have hband : ((t - 128) &&& 65408) = if t < 256 then 0 else 128 := by
        have h1 := land_clear_low_bits (x := t - 128) (m := 65408) (k := 7) (b := 8) (by omega) (by decide) (by decide)
        rw [h1]; split_ifs <;> omega
      rw [h, hband]; split_ifs <;> rfl
    exact evalInt_ibin e176 hm (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w16_nonneg (z := ((t - 128 : Nat) : ℤ)) (by omega) (by omega),
        Option.map_some, Option.some.injEq]
      by_cases hwg : t < 256
      · simp only [hwg, ↓reduceIte, toSigned_w16_nonneg (z := 0) (by omega) (by omega), sub_zero]
        have : ((t - 128) % 128) = t - 128 := by omega
        rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
      · simp only [hwg, ↓reduceIte, toSigned_w16_nonneg (z := 128) (by omega) (by omega)]
        have : ((t - 128 : Nat) : ℤ) - 128 = (((t - 128) % 128 : Nat) : ℤ) := by omega
        rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht413 : 128 ≤ t → evalInt env M₀ t413 = some ((20480 * (if t < 256 then 0 else 1) + 16 * ((t - 128) % 128) : Nat) : ℤ) := fun ht1 => by
    unfold t413 t412
    have e177 := ht177 ht1
    have e178 := ht178 ht1
    have hm4 : evalInt env M₀ (.app2 (.mulWide ⟨.s, .w16⟩) t178 (.const 4)) = some ((4 * ((t - 128) % 128) : Nat) : ℤ) :=
      evalInt_mulWide e178 (evalInt_const _ _ 4) (by
        simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := (((t - 128) % 128 : Nat) : ℤ)) (by omega) (by omega),
          toSigned_w16_nonneg (z := 4) (by omega) (by omega), Option.some.injEq]
        have : (((t - 128) % 128 : Nat) : ℤ) * 4 = ((4 * ((t - 128) % 128) : Nat) : ℤ) := by omega
        rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
    have hs7 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩) t177 (.const 7)) = some (if t < 256 then 0 else 1) :=
      evalInt_shr e177 (evalInt_const _ _ 7) (by
        simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := ((t - 128 : Nat) : ℤ)) (by omega) (by omega),
          Option.some.injEq, show min (7 : ℤ).toNat 16 = 7 by decide]
        by_cases hwg : t < 256
        · have : ((t - 128 : Nat) : ℤ) / 2 ^ 7 = 0 := by omega
          rw [this]; simp [hwg]
        · have : ((t - 128 : Nat) : ℤ) / 2 ^ 7 = 1 := by omega
          rw [this]; simp [hwg])
    have hcv : evalInt env M₀ (.app1 (.cvt true .w16 true .w32 .w32) (.app2 (.shr ⟨.s, .w16⟩) t177 (.const 7))) =
        some (if t < 256 then 0 else 1) :=
      evalInt_cvt hs7 (by by_cases hwg : t < 256 <;> simp [hwg] <;> decide)
    have hm5120 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩)
        (.app1 (.cvt true .w16 true .w32 .w32) (.app2 (.shr ⟨.s, .w16⟩) t177 (.const 7))) (.const 5120)) =
        some (if t < 256 then 0 else 5120) :=
      evalInt_ibin hcv (evalInt_const _ _ 5120) (by by_cases hwg : t < 256 <;> simp [hwg] <;> decide)
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.mulWide ⟨.s, .w16⟩) t178 (.const 4))
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app1 (.cvt true .w16 true .w32 .w32) (.app2 (.shr ⟨.s, .w16⟩) t177 (.const 7))) (.const 5120))) =
        some ((5120 * (if t < 256 then 0 else 1) + 4 * ((t - 128) % 128) : Nat) : ℤ) :=
      evalInt_ibin hm4 hm5120 (by
        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
          toSigned_w32_nonneg (z := ((4 * ((t - 128) % 128) : Nat) : ℤ)) (by omega) (by omega), Option.map_some, Option.some.injEq]
        by_cases hwg : t < 256
        · simp only [hwg, ↓reduceIte, toSigned_w32_nonneg (z := 0) (by omega) (by omega)]
          have : ((4 * ((t - 128) % 128) : Nat) : ℤ) + 0 = ((5120 * 0 + 4 * ((t - 128) % 128) : Nat) : ℤ) := by omega
          rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
        · simp only [hwg, ↓reduceIte, toSigned_w32_nonneg (z := 5120) (by omega) (by omega)]
          have : ((4 * ((t - 128) % 128) : Nat) : ℤ) + 5120 = ((5120 * 1 + 4 * ((t - 128) % 128) : Nat) : ℤ) := by omega
          rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
    exact evalInt_shl ha (evalInt_const _ _ 2) (by
      simp only [Fn2.eval, Width.bits, Option.some.injEq, show min (2 : ℤ).toNat 32 = 2 by decide]
      have h1 : ((5120 * (if t < 256 then 0 else 1) + 4 * ((t - 128) % 128) : Nat) : ℤ) * 2 ^ 2 =
          ((20480 * (if t < 256 then 0 else 1) + 16 * ((t - 128) % 128) : Nat) : ℤ) := by split_ifs <;> omega
      rw [h1, Int.emod_eq_of_lt (by split_ifs <;> omega) (by split_ifs <;> omega)])
  exact ⟨ht127, ht132, ht139, ht131, ht150, ht527, ht582, ht584, ht586, ht588,
    ht152, ht223, ht239, ht240, ht242, ht434, ht435, ht157, ht192, ht381, ht177, ht178, ht413⟩

/-! ### 3.4 WGMMA Descriptor & `sLSE` / `sdPsum` / `sdQ` Address Evaluators -/

private theorem eval_wgmma_desc_or {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {base : SymTerm} {zb c out : ℤ}
    (hb : evalInt env M₀ base = some zb)
    (hcalc : ((Fn2.ibin .and ⟨.u, .w32⟩).eval
      (((Fn2.shl ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.u, .w32⟩).eval
          (((Fn1.lo .b64).eval (((Fn2.ibin .or ⟨.b, .w64⟩).eval zb c).getD 0)).getD 0) 16383).getD 0) 4).getD 0)
      4294967168) = some out) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app2 (.shl ⟨.u, .w32⟩)
        (.app2 (.ibin .and ⟨.u, .w32⟩)
          (.app1 (.lo .b64) (.app2 (.ibin .or ⟨.b, .w64⟩) base (.const c)))
          (.const 16383))
        (.const 4))
      (.const 4294967168)) = some out := by
  have h1 : evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w64⟩) base (.const c)) =
      some (((Fn2.ibin .or ⟨.b, .w64⟩).eval zb c).getD 0) :=
    evalInt_ibin hb (evalInt_const _ _ c) (by simp [Fn2.eval, IBin.eval])
  have h2 : evalInt env M₀ (.app1 (.lo .b64) (.app2 (.ibin .or ⟨.b, .w64⟩) base (.const c))) =
      some (((Fn1.lo .b64).eval (((Fn2.ibin .or ⟨.b, .w64⟩).eval zb c).getD 0)).getD 0) :=
    evalInt_lo h1 (by simp [Fn1.eval])
  have h3 : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app1 (.lo .b64) (.app2 (.ibin .or ⟨.b, .w64⟩) base (.const c))) (.const 16383)) =
      some (((Fn2.ibin .and ⟨.u, .w32⟩).eval
        (((Fn1.lo .b64).eval (((Fn2.ibin .or ⟨.b, .w64⟩).eval zb c).getD 0)).getD 0) 16383).getD 0) :=
    evalInt_ibin h2 (evalInt_const _ _ 16383) (by simp [Fn2.eval, IBin.eval])
  have h4 : evalInt env M₀ (.app2 (.shl ⟨.u, .w32⟩)
      (.app2 (.ibin .and ⟨.u, .w32⟩)
        (.app1 (.lo .b64) (.app2 (.ibin .or ⟨.b, .w64⟩) base (.const c))) (.const 16383)) (.const 4)) =
      some (((Fn2.shl ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.u, .w32⟩).eval
          (((Fn1.lo .b64).eval (((Fn2.ibin .or ⟨.b, .w64⟩).eval zb c).getD 0)).getD 0) 16383).getD 0) 4).getD 0) :=
    evalInt_shl h3 (evalInt_const _ _ 4) (by simp [Fn2.eval])
  exact evalInt_ibin h4 (evalInt_const _ _ 4294967168) hcalc

private theorem eval_wgmma_desc_add {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {base : SymTerm} {zb c out : ℤ}
    (hb : evalInt env M₀ base = some zb)
    (hcalc : ((Fn2.ibin .and ⟨.u, .w32⟩).eval
      (((Fn2.shl ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.u, .w32⟩).eval
          (((Fn1.lo .b64).eval (((Fn2.ibin .add ⟨.s, .w64⟩).eval zb c).getD 0)).getD 0) 16383).getD 0) 4).getD 0)
      4294967168) = some out) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app2 (.shl ⟨.u, .w32⟩)
        (.app2 (.ibin .and ⟨.u, .w32⟩)
          (.app1 (.lo .b64) (.app2 (.ibin .add ⟨.s, .w64⟩) base (.const c)))
          (.const 16383))
        (.const 4))
      (.const 4294967168)) = some out := by
  have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) base (.const c)) =
      some (((Fn2.ibin .add ⟨.s, .w64⟩).eval zb c).getD 0) :=
    evalInt_ibin hb (evalInt_const _ _ c) (by simp [Fn2.eval, IBin.eval])
  have h2 : evalInt env M₀ (.app1 (.lo .b64) (.app2 (.ibin .add ⟨.s, .w64⟩) base (.const c))) =
      some (((Fn1.lo .b64).eval (((Fn2.ibin .add ⟨.s, .w64⟩).eval zb c).getD 0)).getD 0) :=
    evalInt_lo h1 (by simp [Fn1.eval])
  have h3 : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app1 (.lo .b64) (.app2 (.ibin .add ⟨.s, .w64⟩) base (.const c))) (.const 16383)) =
      some (((Fn2.ibin .and ⟨.u, .w32⟩).eval
        (((Fn1.lo .b64).eval (((Fn2.ibin .add ⟨.s, .w64⟩).eval zb c).getD 0)).getD 0) 16383).getD 0) :=
    evalInt_ibin h2 (evalInt_const _ _ 16383) (by simp [Fn2.eval, IBin.eval])
  have h4 : evalInt env M₀ (.app2 (.shl ⟨.u, .w32⟩)
      (.app2 (.ibin .and ⟨.u, .w32⟩)
        (.app1 (.lo .b64) (.app2 (.ibin .add ⟨.s, .w64⟩) base (.const c))) (.const 16383)) (.const 4)) =
      some (((Fn2.shl ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.u, .w32⟩).eval
          (((Fn1.lo .b64).eval (((Fn2.ibin .add ⟨.s, .w64⟩).eval zb c).getD 0)).getD 0) 16383).getD 0) 4).getD 0) :=
    evalInt_shl h3 (evalInt_const _ _ 4) (by simp [Fn2.eval])
  exact evalInt_ibin h4 (evalInt_const _ _ 4294967168) hcalc

private theorem eval_wgmma_desc_and {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {base : SymTerm} {zb out : ℤ}
    (hb : evalInt env M₀ base = some zb)
    (hcalc : ((Fn2.ibin .and ⟨.u, .w32⟩).eval
      (((Fn2.shl ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.u, .w32⟩).eval
          (((Fn2.ibin .and ⟨.b, .w32⟩).eval zb 4294967295).getD 0) 16383).getD 0) 4).getD 0)
      4294967168) = some out) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app2 (.shl ⟨.u, .w32⟩)
        (.app2 (.ibin .and ⟨.u, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩) base (.const 4294967295))
          (.const 16383))
        (.const 4))
      (.const 4294967168)) = some out := by
  have h1 : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) base (.const 4294967295)) =
      some (((Fn2.ibin .and ⟨.b, .w32⟩).eval zb 4294967295).getD 0) :=
    evalInt_ibin hb (evalInt_const _ _ 4294967295) (by simp [Fn2.eval, IBin.eval])
  have h2 : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app2 (.ibin .and ⟨.b, .w32⟩) base (.const 4294967295)) (.const 16383)) =
      some (((Fn2.ibin .and ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.b, .w32⟩).eval zb 4294967295).getD 0) 16383).getD 0) :=
    evalInt_ibin h1 (evalInt_const _ _ 16383) (by simp [Fn2.eval, IBin.eval])
  have h3 : evalInt env M₀ (.app2 (.shl ⟨.u, .w32⟩)
      (.app2 (.ibin .and ⟨.u, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) base (.const 4294967295)) (.const 16383)) (.const 4)) =
      some (((Fn2.shl ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.u, .w32⟩).eval
          (((Fn2.ibin .and ⟨.b, .w32⟩).eval zb 4294967295).getD 0) 16383).getD 0) 4).getD 0) :=
    evalInt_shl h2 (evalInt_const _ _ 4) (by simp [Fn2.eval])
  exact evalInt_ibin h3 (evalInt_const _ _ 4294967168) hcalc

private def sKWgmma1Addr (j : Nat) : SymTerm :=
  match j with
  | 0 => t158
  | 1 => t161
  | 2 => t164
  | 3 => t166
  | 4 => t168
  | 5 => t170
  | 6 => t172
  | _ => t174

private theorem eval_sK_wgmma1_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t j : Nat}
    (tv : TidVals env M₀ t) (ht1 : 128 ≤ t) (ht2 : t < 384) (hj : j < 8) :
    ∀ addr, evalInt env M₀ (sKWgmma1Addr j) = some addr →
      76800 ≤ addr ∧ addr + 8192 ≤ 109568 := by
  intro addr ha
  have eb := tv.ht157 ht1
  by_cases hwg : t < 256
  · simp only [hwg, ↓reduceIte] at eb
    interval_cases j <;> simp only [sKWgmma1Addr] at ha
    · unfold t158 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360384) (out := 76800) (by decide), Option.some.injEq] at ha; omega
    · unfold t161 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360386) (out := 76800) (by decide), Option.some.injEq] at ha; omega
    · unfold t164 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360388) (out := 76800) (by decide), Option.some.injEq] at ha; omega
    · unfold t166 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360390) (out := 76800) (by decide), Option.some.injEq] at ha; omega
    · unfold t168 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361408) (out := 93184) (by decide), Option.some.injEq] at ha; omega
    · unfold t170 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361410) (out := 93184) (by decide), Option.some.injEq] at ha; omega
    · unfold t172 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361412) (out := 93184) (by decide), Option.some.injEq] at ha; omega
    · unfold t174 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361414) (out := 93184) (by decide), Option.some.injEq] at ha; omega
  · simp only [hwg, ↓reduceIte] at eb
    interval_cases j <;> simp only [sKWgmma1Addr] at ha
    · unfold t158 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360384) (out := 84992) (by decide), Option.some.injEq] at ha; omega
    · unfold t161 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360386) (out := 84992) (by decide), Option.some.injEq] at ha; omega
    · unfold t164 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360388) (out := 84992) (by decide), Option.some.injEq] at ha; omega
    · unfold t166 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360390) (out := 84992) (by decide), Option.some.injEq] at ha; omega
    · unfold t168 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361408) (out := 101376) (by decide), Option.some.injEq] at ha; omega
    · unfold t170 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361410) (out := 101376) (by decide), Option.some.injEq] at ha; omega
    · unfold t172 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361412) (out := 101376) (by decide), Option.some.injEq] at ha; omega
    · unfold t174 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361414) (out := 101376) (by decide), Option.some.injEq] at ha; omega

private def sQWgmma1Addr (j : Nat) : SymTerm :=
  match j with
  | 0 => t160
  | 1 => t163
  | 2 => t165
  | 3 => t167
  | 4 => t169
  | 5 => t171
  | 6 => t173
  | _ => t175

private theorem eval_sQ_wgmma1_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n q j : Nat}
    (cv : ConsIterVals env M₀ n q) (hj : j < 8) :
    ∀ addr, evalInt env M₀ (sQWgmma1Addr j) = some addr →
      3072 + 20480 * ((q % 2 : Nat) : ℤ) ≤ addr ∧ addr + 10240 ≤ 23552 + 20480 * ((q % 2 : Nat) : ℤ) := by
  intro addr ha
  have eA := cv.ht159
  have eP := cv.ht162
  have hmod2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hmod2 with hpar | hpar
  · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at eA eP ⊢
    interval_cases j <;> simp only [sQWgmma1Addr] at ha
    · unfold t160 at ha; rw [eval_wgmma_desc_and eA (out := 3072) (by decide), Option.some.injEq] at ha; omega
    · unfold t163 at ha; rw [eval_wgmma_desc_add eP (c := 2) (out := 3072) (by decide), Option.some.injEq] at ha; omega
    · unfold t165 at ha; rw [eval_wgmma_desc_add eP (c := 4) (out := 3072) (by decide), Option.some.injEq] at ha; omega
    · unfold t167 at ha; rw [eval_wgmma_desc_add eP (c := 6) (out := 3072) (by decide), Option.some.injEq] at ha; omega
    · unfold t169 at ha; rw [eval_wgmma_desc_add eP (c := 640) (out := 13312) (by decide), Option.some.injEq] at ha; omega
    · unfold t171 at ha; rw [eval_wgmma_desc_add eP (c := 642) (out := 13312) (by decide), Option.some.injEq] at ha; omega
    · unfold t173 at ha; rw [eval_wgmma_desc_add eP (c := 644) (out := 13312) (by decide), Option.some.injEq] at ha; omega
    · unfold t175 at ha; rw [eval_wgmma_desc_add eP (c := 646) (out := 13312) (by decide), Option.some.injEq] at ha; omega
  · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at eA eP ⊢
    interval_cases j <;> simp only [sQWgmma1Addr] at ha
    · unfold t160 at ha; rw [eval_wgmma_desc_and eA (out := 23552) (by decide), Option.some.injEq] at ha; omega
    · unfold t163 at ha; rw [eval_wgmma_desc_add eP (c := 2) (out := 23552) (by decide), Option.some.injEq] at ha; omega
    · unfold t165 at ha; rw [eval_wgmma_desc_add eP (c := 4) (out := 23552) (by decide), Option.some.injEq] at ha; omega
    · unfold t167 at ha; rw [eval_wgmma_desc_add eP (c := 6) (out := 23552) (by decide), Option.some.injEq] at ha; omega
    · unfold t169 at ha; rw [eval_wgmma_desc_add eP (c := 640) (out := 33792) (by decide), Option.some.injEq] at ha; omega
    · unfold t171 at ha; rw [eval_wgmma_desc_add eP (c := 642) (out := 33792) (by decide), Option.some.injEq] at ha; omega
    · unfold t173 at ha; rw [eval_wgmma_desc_add eP (c := 644) (out := 33792) (by decide), Option.some.injEq] at ha; omega
    · unfold t175 at ha; rw [eval_wgmma_desc_add eP (c := 646) (out := 33792) (by decide), Option.some.injEq] at ha; omega

private def sVWgmmaAddr (j : Nat) : SymTerm :=
  match j with
  | 0 => t193
  | 1 => t197
  | 2 => t200
  | 3 => t202
  | 4 => t204
  | 5 => t206
  | 6 => t208
  | _ => t210

private theorem eval_sV_wgmma_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t j : Nat}
    (tv : TidVals env M₀ t) (ht1 : 128 ≤ t) (ht2 : t < 384) (hj : j < 8) :
    ∀ addr, evalInt env M₀ (sVWgmmaAddr j) = some addr →
      44032 ≤ addr ∧ addr + 8192 ≤ 76800 := by
  intro addr ha
  have eb := tv.ht192 ht1
  by_cases hwg : t < 256
  · simp only [hwg, ↓reduceIte] at eb
    interval_cases j <;> simp only [sVWgmmaAddr] at ha
    · unfold t193 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360384) (out := 44032) (by decide), Option.some.injEq] at ha; omega
    · unfold t197 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360386) (out := 44032) (by decide), Option.some.injEq] at ha; omega
    · unfold t200 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360388) (out := 44032) (by decide), Option.some.injEq] at ha; omega
    · unfold t202 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360390) (out := 44032) (by decide), Option.some.injEq] at ha; omega
    · unfold t204 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361408) (out := 60416) (by decide), Option.some.injEq] at ha; omega
    · unfold t206 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361410) (out := 60416) (by decide), Option.some.injEq] at ha; omega
    · unfold t208 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361412) (out := 60416) (by decide), Option.some.injEq] at ha; omega
    · unfold t210 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361414) (out := 60416) (by decide), Option.some.injEq] at ha; omega
  · simp only [hwg, ↓reduceIte] at eb
    interval_cases j <;> simp only [sVWgmmaAddr] at ha
    · unfold t193 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360384) (out := 52224) (by decide), Option.some.injEq] at ha; omega
    · unfold t197 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360386) (out := 52224) (by decide), Option.some.injEq] at ha; omega
    · unfold t200 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360388) (out := 52224) (by decide), Option.some.injEq] at ha; omega
    · unfold t202 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305360390) (out := 52224) (by decide), Option.some.injEq] at ha; omega
    · unfold t204 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361408) (out := 68608) (by decide), Option.some.injEq] at ha; omega
    · unfold t206 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361410) (out := 68608) (by decide), Option.some.injEq] at ha; omega
    · unfold t208 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361412) (out := 68608) (by decide), Option.some.injEq] at ha; omega
    · unfold t210 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305361414) (out := 68608) (by decide), Option.some.injEq] at ha; omega

private def sdOWgmma1Addr (j : Nat) : SymTerm :=
  match j with
  | 0 => t196
  | 1 => t199
  | 2 => t201
  | 3 => t203
  | 4 => t205
  | 5 => t207
  | 6 => t209
  | _ => t211

private theorem eval_sdO_wgmma1_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n q j : Nat}
    (cv : ConsIterVals env M₀ n q) (hj : j < 8) :
    ∀ addr, evalInt env M₀ (sdOWgmma1Addr j) = some addr →
      109568 + 20480 * ((q % 2 : Nat) : ℤ) ≤ addr ∧ addr + 10240 ≤ 130048 + 20480 * ((q % 2 : Nat) : ℤ) := by
  intro addr ha
  have eA := cv.ht195
  have eP := cv.ht198
  have hmod2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hmod2 with hpar | hpar
  · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at eA eP ⊢
    interval_cases j <;> simp only [sdOWgmma1Addr] at ha
    · unfold t196 at ha; rw [eval_wgmma_desc_and eA (out := 109568) (by decide), Option.some.injEq] at ha; omega
    · unfold t199 at ha; rw [eval_wgmma_desc_add eP (c := 2) (out := 109568) (by decide), Option.some.injEq] at ha; omega
    · unfold t201 at ha; rw [eval_wgmma_desc_add eP (c := 4) (out := 109568) (by decide), Option.some.injEq] at ha; omega
    · unfold t203 at ha; rw [eval_wgmma_desc_add eP (c := 6) (out := 109568) (by decide), Option.some.injEq] at ha; omega
    · unfold t205 at ha; rw [eval_wgmma_desc_add eP (c := 640) (out := 119808) (by decide), Option.some.injEq] at ha; omega
    · unfold t207 at ha; rw [eval_wgmma_desc_add eP (c := 642) (out := 119808) (by decide), Option.some.injEq] at ha; omega
    · unfold t209 at ha; rw [eval_wgmma_desc_add eP (c := 644) (out := 119808) (by decide), Option.some.injEq] at ha; omega
    · unfold t211 at ha; rw [eval_wgmma_desc_add eP (c := 646) (out := 119808) (by decide), Option.some.injEq] at ha; omega
  · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at eA eP ⊢
    interval_cases j <;> simp only [sdOWgmma1Addr] at ha
    · unfold t196 at ha; rw [eval_wgmma_desc_and eA (out := 130048) (by decide), Option.some.injEq] at ha; omega
    · unfold t199 at ha; rw [eval_wgmma_desc_add eP (c := 2) (out := 130048) (by decide), Option.some.injEq] at ha; omega
    · unfold t201 at ha; rw [eval_wgmma_desc_add eP (c := 4) (out := 130048) (by decide), Option.some.injEq] at ha; omega
    · unfold t203 at ha; rw [eval_wgmma_desc_add eP (c := 6) (out := 130048) (by decide), Option.some.injEq] at ha; omega
    · unfold t205 at ha; rw [eval_wgmma_desc_add eP (c := 640) (out := 140288) (by decide), Option.some.injEq] at ha; omega
    · unfold t207 at ha; rw [eval_wgmma_desc_add eP (c := 642) (out := 140288) (by decide), Option.some.injEq] at ha; omega
    · unfold t209 at ha; rw [eval_wgmma_desc_add eP (c := 644) (out := 140288) (by decide), Option.some.injEq] at ha; omega
    · unfold t211 at ha; rw [eval_wgmma_desc_add eP (c := 646) (out := 140288) (by decide), Option.some.injEq] at ha; omega

private def sdOWgmma2Addr (j : Nat) : SymTerm :=
  match j with
  | 0 => t375
  | 1 => t377
  | 2 => t378
  | 3 => t379
  | _ => t380

private theorem eval_sdO_wgmma2_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n q j : Nat}
    (cv : ConsIterVals env M₀ n q) (hj : j < 5) :
    ∀ addr, evalInt env M₀ (sdOWgmma2Addr j) = some addr →
      109568 + 20480 * ((q % 2 : Nat) : ℤ) ≤ addr ∧ addr + 12288 ≤ 130048 + 20480 * ((q % 2 : Nat) : ℤ) := by
  intro addr ha
  have eA := cv.ht374
  have eP := cv.ht376
  have hmod2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hmod2 with hpar | hpar
  · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at eA eP ⊢
    interval_cases j <;> simp only [sdOWgmma2Addr] at ha
    · unfold t375 at ha; rw [eval_wgmma_desc_and eA (out := 109568) (by decide), Option.some.injEq] at ha; omega
    · unfold t377 at ha; rw [eval_wgmma_desc_add eP (c := 128) (out := 111616) (by decide), Option.some.injEq] at ha; omega
    · unfold t378 at ha; rw [eval_wgmma_desc_add eP (c := 256) (out := 113664) (by decide), Option.some.injEq] at ha; omega
    · unfold t379 at ha; rw [eval_wgmma_desc_add eP (c := 384) (out := 115712) (by decide), Option.some.injEq] at ha; omega
    · unfold t380 at ha; rw [eval_wgmma_desc_add eP (c := 512) (out := 117760) (by decide), Option.some.injEq] at ha; omega
  · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at eA eP ⊢
    interval_cases j <;> simp only [sdOWgmma2Addr] at ha
    · unfold t375 at ha; rw [eval_wgmma_desc_and eA (out := 130048) (by decide), Option.some.injEq] at ha; omega
    · unfold t377 at ha; rw [eval_wgmma_desc_add eP (c := 128) (out := 132096) (by decide), Option.some.injEq] at ha; omega
    · unfold t378 at ha; rw [eval_wgmma_desc_add eP (c := 256) (out := 134144) (by decide), Option.some.injEq] at ha; omega
    · unfold t379 at ha; rw [eval_wgmma_desc_add eP (c := 384) (out := 136192) (by decide), Option.some.injEq] at ha; omega
    · unfold t380 at ha; rw [eval_wgmma_desc_add eP (c := 512) (out := 138240) (by decide), Option.some.injEq] at ha; omega

private def sKWgmma2Addr (j : Nat) : SymTerm :=
  match j with
  | 0 => t382
  | 1 => t385
  | 2 => t388
  | 3 => t390
  | 4 => t392
  | 5 => t394
  | 6 => t396
  | _ => t398

private theorem eval_sK_wgmma2_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t j : Nat}
    (tv : TidVals env M₀ t) (ht1 : 128 ≤ t) (ht2 : t < 384) (hj : j < 8) :
    ∀ addr, evalInt env M₀ (sKWgmma2Addr j) = some addr →
      76800 ≤ addr ∧ addr + 2048 ≤ 109568 := by
  intro addr ha
  have eb := tv.ht381 ht1
  by_cases hwg : t < 256
  · simp only [hwg, ↓reduceIte] at eb
    interval_cases j <;> simp only [sKWgmma2Addr] at ha
    · unfold t382 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305294848) (out := 76800) (by decide), Option.some.injEq] at ha; omega
    · unfold t385 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305294976) (out := 78848) (by decide), Option.some.injEq] at ha; omega
    · unfold t388 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305295104) (out := 80896) (by decide), Option.some.injEq] at ha; omega
    · unfold t390 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305295232) (out := 82944) (by decide), Option.some.injEq] at ha; omega
    · unfold t392 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305295360) (out := 84992) (by decide), Option.some.injEq] at ha; omega
    · unfold t394 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305295488) (out := 87040) (by decide), Option.some.injEq] at ha; omega
    · unfold t396 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305295616) (out := 89088) (by decide), Option.some.injEq] at ha; omega
    · unfold t398 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305295744) (out := 91136) (by decide), Option.some.injEq] at ha; omega
  · simp only [hwg, ↓reduceIte] at eb
    interval_cases j <;> simp only [sKWgmma2Addr] at ha
    · unfold t382 at ha; rw [eval_wgmma_desc_or eb (c := 4611686293305294848) (out := 93184) (by decide), Option.some.injEq] at ha; omega
    · unfold t385 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305294976) (out := 95232) (by decide), Option.some.injEq] at ha; omega
    · unfold t388 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305295104) (out := 97280) (by decide), Option.some.injEq] at ha; omega
    · unfold t390 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305295232) (out := 99328) (by decide), Option.some.injEq] at ha; omega
    · unfold t392 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305295360) (out := 101376) (by decide), Option.some.injEq] at ha; omega
    · unfold t394 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305295488) (out := 103424) (by decide), Option.some.injEq] at ha; omega
    · unfold t396 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305295616) (out := 105472) (by decide), Option.some.injEq] at ha; omega
    · unfold t398 at ha; rw [eval_wgmma_desc_add eb (c := 4611686293305295744) (out := 107520) (by decide), Option.some.injEq] at ha; omega

private def sdSWgmmaAddr (j : Nat) : SymTerm :=
  match j with
  | 0 => t384
  | 1 => t387
  | 2 => t389
  | 3 => t391
  | 4 => t393
  | 5 => t395
  | 6 => t397
  | _ => t399

private theorem eval_sdS_wgmma_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n q j : Nat}
    (cv : ConsIterVals env M₀ n q) (hj : j < 8) :
    ∀ addr, evalInt env M₀ (sdSWgmmaAddr j) = some addr →
      150528 + 20480 * ((q % 2 : Nat) : ℤ) ≤ addr ∧ addr + 10240 ≤ 171008 + 20480 * ((q % 2 : Nat) : ℤ) := by
  intro addr ha
  have eA := cv.ht383
  have eP := cv.ht386
  have hmod2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hmod2 with hpar | hpar
  · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at eA eP ⊢
    interval_cases j <;> simp only [sdSWgmmaAddr] at ha
    · unfold t384 at ha; rw [eval_wgmma_desc_and eA (out := 150528) (by decide), Option.some.injEq] at ha; omega
    · unfold t387 at ha; rw [eval_wgmma_desc_add eP (c := 2) (out := 150528) (by decide), Option.some.injEq] at ha; omega
    · unfold t389 at ha; rw [eval_wgmma_desc_add eP (c := 4) (out := 150528) (by decide), Option.some.injEq] at ha; omega
    · unfold t391 at ha; rw [eval_wgmma_desc_add eP (c := 6) (out := 150528) (by decide), Option.some.injEq] at ha; omega
    · unfold t393 at ha; rw [eval_wgmma_desc_add eP (c := 640) (out := 160768) (by decide), Option.some.injEq] at ha; omega
    · unfold t395 at ha; rw [eval_wgmma_desc_add eP (c := 642) (out := 160768) (by decide), Option.some.injEq] at ha; omega
    · unfold t397 at ha; rw [eval_wgmma_desc_add eP (c := 644) (out := 160768) (by decide), Option.some.injEq] at ha; omega
    · unfold t399 at ha; rw [eval_wgmma_desc_add eP (c := 646) (out := 160768) (by decide), Option.some.injEq] at ha; omega
  · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at eA eP ⊢
    interval_cases j <;> simp only [sdSWgmmaAddr] at ha
    · unfold t384 at ha; rw [eval_wgmma_desc_and eA (out := 171008) (by decide), Option.some.injEq] at ha; omega
    · unfold t387 at ha; rw [eval_wgmma_desc_add eP (c := 2) (out := 171008) (by decide), Option.some.injEq] at ha; omega
    · unfold t389 at ha; rw [eval_wgmma_desc_add eP (c := 4) (out := 171008) (by decide), Option.some.injEq] at ha; omega
    · unfold t391 at ha; rw [eval_wgmma_desc_add eP (c := 6) (out := 171008) (by decide), Option.some.injEq] at ha; omega
    · unfold t393 at ha; rw [eval_wgmma_desc_add eP (c := 640) (out := 181248) (by decide), Option.some.injEq] at ha; omega
    · unfold t395 at ha; rw [eval_wgmma_desc_add eP (c := 642) (out := 181248) (by decide), Option.some.injEq] at ha; omega
    · unfold t397 at ha; rw [eval_wgmma_desc_add eP (c := 644) (out := 181248) (by decide), Option.some.injEq] at ha; omega
    · unfold t399 at ha; rw [eval_wgmma_desc_add eP (c := 646) (out := 181248) (by decide), Option.some.injEq] at ha; omega

private def sQWgmma2Addr (j : Nat) : SymTerm :=
  match j with
  | 0 => t401
  | 1 => t408
  | 2 => t409
  | 3 => t410
  | _ => t411

private theorem eval_sQ_wgmma2_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n q j : Nat}
    (cv : ConsIterVals env M₀ n q) (hj : j < 5) :
    ∀ addr, evalInt env M₀ (sQWgmma2Addr j) = some addr →
      3072 + 20480 * ((q % 2 : Nat) : ℤ) ≤ addr ∧ addr + 12288 ≤ 23552 + 20480 * ((q % 2 : Nat) : ℤ) := by
  intro addr ha
  have eA := cv.ht400
  have eP := cv.ht407
  have hmod2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hmod2 with hpar | hpar
  · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at eA eP ⊢
    interval_cases j <;> simp only [sQWgmma2Addr] at ha
    · unfold t401 at ha; rw [eval_wgmma_desc_and eA (out := 3072) (by decide), Option.some.injEq] at ha; omega
    · unfold t408 at ha; rw [eval_wgmma_desc_add eP (c := 128) (out := 5120) (by decide), Option.some.injEq] at ha; omega
    · unfold t409 at ha; rw [eval_wgmma_desc_add eP (c := 256) (out := 7168) (by decide), Option.some.injEq] at ha; omega
    · unfold t410 at ha; rw [eval_wgmma_desc_add eP (c := 384) (out := 9216) (by decide), Option.some.injEq] at ha; omega
    · unfold t411 at ha; rw [eval_wgmma_desc_add eP (c := 512) (out := 11264) (by decide), Option.some.injEq] at ha; omega
  · simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at eA eP ⊢
    interval_cases j <;> simp only [sQWgmma2Addr] at ha
    · unfold t401 at ha; rw [eval_wgmma_desc_and eA (out := 23552) (by decide), Option.some.injEq] at ha; omega
    · unfold t408 at ha; rw [eval_wgmma_desc_add eP (c := 128) (out := 25600) (by decide), Option.some.injEq] at ha; omega
    · unfold t409 at ha; rw [eval_wgmma_desc_add eP (c := 256) (out := 27648) (by decide), Option.some.injEq] at ha; omega
    · unfold t410 at ha; rw [eval_wgmma_desc_add eP (c := 384) (out := 29696) (by decide), Option.some.injEq] at ha; omega
    · unfold t411 at ha; rw [eval_wgmma_desc_add eP (c := 512) (out := 31744) (by decide), Option.some.injEq] at ha; omega

private def sLSEAddrTerm (j : Nat) : SymTerm :=
  match j with
  | 0 => t182
  | 1 => t183
  | 2 => t184
  | 3 => t185
  | 4 => t186
  | 5 => t187
  | 6 => t188
  | 7 => t189
  | 8 => t190
  | _ => t191

private def sdPsumAddrTerm (j : Nat) : SymTerm :=
  match j with
  | 0 => t212
  | 1 => t213
  | 2 => t214
  | 3 => t215
  | 4 => t216
  | 5 => t217
  | 6 => t218
  | 7 => t219
  | 8 => t220
  | _ => t221

private def sdQAddrTerm (j : Nat) : SymTerm :=
  match j with
  | 0 => t414
  | 1 => t415
  | 2 => t416
  | 3 => t417
  | 4 => t418
  | 5 => t419
  | 6 => t420
  | 7 => t421
  | 8 => t422
  | _ => t423

private theorem eval_t181 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n q t : Nat}
    (tv : TidVals env M₀ t) (cv : ConsIterVals env M₀ n q) (ht1 : 128 ≤ t) (ht2 : t < 384) :
    evalInt env M₀ t181 = some ((512 * (q % 2) + 8 * (t % 4) : Nat) : ℤ) := by
  have e178 := tv.ht178 ht1
  have hm : (t - 128) % 128 < 128 := Nat.mod_lt _ (by omega)
  have ht179 : evalInt env M₀ t179 = some (((t - 128) % 128 : Nat) : ℤ) := by
    unfold t179
    have hcv : evalInt env M₀ (.app1 (.cvt true .w8 true .w16 .w16) t178) = some (((t - 128) % 128 : Nat) : ℤ) :=
      evalInt_cvt_nat e178 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hs7 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) (.app1 (.cvt true .w8 true .w16 .w16) t178) (.const 7)) = some 0 :=
      evalInt_shr hcv (evalInt_const _ _ 7) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
        rw [show min (7 : ℤ).toNat 16 = 7 by decide]
        have : (((t - 128) % 128 : Nat) : ℤ) / 2 ^ 7 = 0 := by omega
        rw [this]; decide)
    have ha255 : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) (.app2 (.shr ⟨.u, .w16⟩) (.app1 (.cvt true .w8 true .w16 .w16) t178) (.const 7)) (.const 255)) = some 0 :=
      evalInt_ibin hs7 (evalInt_const _ _ 255) (by decide)
    have hs6 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.ibin .and ⟨.b, .w16⟩) (.app2 (.shr ⟨.u, .w16⟩) (.app1 (.cvt true .w8 true .w16 .w16) t178) (.const 7)) (.const 255)) (.const 6)) = some 0 :=
      evalInt_shr ha255 (evalInt_const _ _ 6) (by decide)
    exact evalInt_ibin e178 hs6 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have ht180 : evalInt env M₀ t180 = some ((128 * (q % 2) + 2 * (t % 4) : Nat) : ℤ) := by
    unfold t180
    have hsh7 : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t48 (.const 7)) = some ((128 * (q % 2) : Nat) : ℤ) :=
      evalInt_shl cv.ht48 (evalInt_const _ _ 7) (by
        have hmod2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
        rcases hmod2 with h | h <;> simp [h] <;> decide)
    have hm252 : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) t179 (.const 252)) = some ((4 * (((t - 128) % 128) / 4) : Nat) : ℤ) := by
      have h := evalInt_and_nat (ty := ⟨.b, .w16⟩) (by decide) ht179 (evalInt_const _ _ 252) (by simp [Width.bits]; omega) (by decide)
      have hdec := land_clear_low_bits (x := (t - 128) % 128) (m := 252) (k := 2) (b := 7) (by omega) (by decide) (by decide)
      rw [h, hdec]; rfl
    have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) t178 (.app2 (.ibin .and ⟨.b, .w16⟩) t179 (.const 252))) = some ((t % 4 : Nat) : ℤ) :=
      evalInt_ibin e178 hm252 (by
        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
          Option.map_some, Option.some.injEq]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
        have : (((t - 128) % 128 : Nat) : ℤ) - ((4 * (((t - 128) % 128) / 4) : Nat) : ℤ) = ((t % 4 : Nat) : ℤ) := by omega
        rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
    have hcv : evalInt env M₀ (.app1 (.cvt true .w8 true .w16 .w16)
        (.app2 (.ibin .sub ⟨.s, .w16⟩) t178 (.app2 (.ibin .and ⟨.b, .w16⟩) t179 (.const 252)))) = some ((t % 4 : Nat) : ℤ) :=
      evalInt_cvt_nat hsub (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    have hmul : evalInt env M₀ (.app2 (.mulWide ⟨.s, .w16⟩)
        (.app1 (.cvt true .w8 true .w16 .w16)
          (.app2 (.ibin .sub ⟨.s, .w16⟩) t178 (.app2 (.ibin .and ⟨.b, .w16⟩) t179 (.const 252)))) (.const 2)) =
        some ((2 * (t % 4) : Nat) : ℤ) :=
      evalInt_mulWide hcv (evalInt_const _ _ 2) (by
        simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := ((t % 4 : Nat) : ℤ)) (by omega) (by omega),
          toSigned_w16_nonneg (z := 2) (by omega) (by omega), Option.some.injEq]
        have : ((t % 4 : Nat) : ℤ) * 2 = ((2 * (t % 4) : Nat) : ℤ) := by omega
        rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
    exact evalInt_ibin hsh7 hmul (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        toSigned_w32_nonneg (z := ((128 * (q % 2) : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w32_nonneg (z := ((2 * (t % 4) : Nat) : ℤ)) (by omega) (by omega), Option.map_some, Option.some.injEq]
      have : ((128 * (q % 2) : Nat) : ℤ) + ((2 * (t % 4) : Nat) : ℤ) = ((128 * (q % 2) + 2 * (t % 4) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  unfold t181
  exact evalInt_shl ht180 (evalInt_const _ _ 2) (by
    simp only [Fn2.eval, Width.bits, Option.some.injEq, show min (2 : ℤ).toNat 32 = 2 by decide]
    have : ((128 * (q % 2) + 2 * (t % 4) : Nat) : ℤ) * 2 ^ 2 = ((512 * (q % 2) + 8 * (t % 4) : Nat) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)])

private theorem eval_sLSE_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n q t j : Nat}
    (tv : TidVals env M₀ t) (cv : ConsIterVals env M₀ n q) (ht1 : 128 ≤ t) (ht2 : t < 384) (hj : j < 10) :
    ∀ addr, evalInt env M₀ (sLSEAddrTerm j) = some addr →
      128 + 512 * ((q % 2 : Nat) : ℤ) ≤ addr ∧ addr + 8 ≤ 448 + 512 * ((q % 2 : Nat) : ℤ) := by
  intro addr ha
  have e181 := eval_t181 tv cv ht1 ht2
  have hadd : ∀ c : ℤ, 0 ≤ c → c ≤ 416 →
      evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const c)) =
      some (((512 * (q % 2) + 8 * (t % 4) : Nat) : ℤ) + c) := fun c hc0 hc =>
    evalInt_ibin e181 (evalInt_const _ _ c) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  interval_cases j <;> simp only [sLSEAddrTerm] at ha
  · rw [show t182 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 128) from rfl, hadd 128 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t183 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 160) from rfl, hadd 160 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t184 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 192) from rfl, hadd 192 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t185 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 224) from rfl, hadd 224 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t186 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 256) from rfl, hadd 256 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t187 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 288) from rfl, hadd 288 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t188 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 320) from rfl, hadd 320 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t189 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 352) from rfl, hadd 352 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t190 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 384) from rfl, hadd 384 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t191 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 416) from rfl, hadd 416 (by omega) (by omega), Option.some.injEq] at ha; omega

private theorem eval_sdPsum_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n q t j : Nat}
    (tv : TidVals env M₀ t) (cv : ConsIterVals env M₀ n q) (ht1 : 128 ≤ t) (ht2 : t < 384) (hj : j < 10) :
    ∀ addr, evalInt env M₀ (sdPsumAddrTerm j) = some addr →
      1152 + 512 * ((q % 2 : Nat) : ℤ) ≤ addr ∧ addr + 8 ≤ 1472 + 512 * ((q % 2 : Nat) : ℤ) := by
  intro addr ha
  have e181 := eval_t181 tv cv ht1 ht2
  have hadd : ∀ c : ℤ, 0 ≤ c → c ≤ 1440 →
      evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const c)) =
      some (((512 * (q % 2) + 8 * (t % 4) : Nat) : ℤ) + c) := fun c hc0 hc =>
    evalInt_ibin e181 (evalInt_const _ _ c) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  interval_cases j <;> simp only [sdPsumAddrTerm] at ha
  · rw [show t212 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 1152) from rfl, hadd 1152 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t213 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 1184) from rfl, hadd 1184 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t214 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 1216) from rfl, hadd 1216 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t215 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 1248) from rfl, hadd 1248 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t216 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 1280) from rfl, hadd 1280 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t217 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 1312) from rfl, hadd 1312 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t218 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 1344) from rfl, hadd 1344 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t219 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 1376) from rfl, hadd 1376 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t220 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 1408) from rfl, hadd 1408 (by omega) (by omega), Option.some.injEq] at ha; omega
  · rw [show t221 = .app2 (.ibin .add ⟨.b, .w32⟩) t181 (.const 1440) from rfl, hadd 1440 (by omega) (by omega), Option.some.injEq] at ha; omega

private theorem eval_sdQ_addr {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t s : Nat}
    (tv : TidVals env M₀ t) (ht1 : 128 ≤ t) (ht2 : t < 384) (hs : s < 10) :
    ∀ addr, evalInt env M₀ (sdQAddrTerm s) = some addr →
      addr = ((191488 + 20480 * (if t < 256 then 0 else 1) + 2048 * s + 16 * ((t - 128) % 128) : Nat) : ℤ) := by
  intro addr ha
  have e413 := tv.ht413 ht1
  have hadd : ∀ c : ℤ, 0 ≤ c → c ≤ 209920 →
      evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t413 (.const c)) =
      some (((20480 * (if t < 256 then 0 else 1) + 16 * ((t - 128) % 128) : Nat) : ℤ) + c) := fun c hc0 hc =>
    evalInt_ibin e413 (evalInt_const _ _ c) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      exact Int.emod_eq_of_lt (by split_ifs <;> omega) (by split_ifs <;> omega))
  interval_cases s <;> simp only [sdQAddrTerm] at ha
  · rw [show t414 = .app2 (.ibin .add ⟨.b, .w32⟩) t413 (.const 191488) from rfl, hadd 191488 (by omega) (by omega), Option.some.injEq] at ha; split_ifs at ha ⊢ <;> omega
  · rw [show t415 = .app2 (.ibin .add ⟨.b, .w32⟩) t413 (.const 193536) from rfl, hadd 193536 (by omega) (by omega), Option.some.injEq] at ha; split_ifs at ha ⊢ <;> omega
  · rw [show t416 = .app2 (.ibin .add ⟨.b, .w32⟩) t413 (.const 195584) from rfl, hadd 195584 (by omega) (by omega), Option.some.injEq] at ha; split_ifs at ha ⊢ <;> omega
  · rw [show t417 = .app2 (.ibin .add ⟨.b, .w32⟩) t413 (.const 197632) from rfl, hadd 197632 (by omega) (by omega), Option.some.injEq] at ha; split_ifs at ha ⊢ <;> omega
  · rw [show t418 = .app2 (.ibin .add ⟨.b, .w32⟩) t413 (.const 199680) from rfl, hadd 199680 (by omega) (by omega), Option.some.injEq] at ha; split_ifs at ha ⊢ <;> omega
  · rw [show t419 = .app2 (.ibin .add ⟨.b, .w32⟩) t413 (.const 201728) from rfl, hadd 201728 (by omega) (by omega), Option.some.injEq] at ha; split_ifs at ha ⊢ <;> omega
  · rw [show t420 = .app2 (.ibin .add ⟨.b, .w32⟩) t413 (.const 203776) from rfl, hadd 203776 (by omega) (by omega), Option.some.injEq] at ha; split_ifs at ha ⊢ <;> omega
  · rw [show t421 = .app2 (.ibin .add ⟨.b, .w32⟩) t413 (.const 205824) from rfl, hadd 205824 (by omega) (by omega), Option.some.injEq] at ha; split_ifs at ha ⊢ <;> omega
  · rw [show t422 = .app2 (.ibin .add ⟨.b, .w32⟩) t413 (.const 207872) from rfl, hadd 207872 (by omega) (by omega), Option.some.injEq] at ha; split_ifs at ha ⊢ <;> omega
  · rw [show t423 = .app2 (.ibin .add ⟨.b, .w32⟩) t413 (.const 209920) from rfl, hadd 209920 (by omega) (by omega), Option.some.injEq] at ha; split_ifs at ha ⊢ <;> omega

/-! ### 3.5 `sdS` and `sdV`/`sdK` Swizzled Address Functions, Injectivity, & Evaluators -/

private theorem xor3_inj {a b c : Nat} (h : a ^^^ b = a ^^^ c) : b = c := by
  have h2 := congrArg (a ^^^ ·) h
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
  exact h2

private theorem xor3_lt8 {a b : Nat} (ha : a < 8) (hb : b < 8) : a ^^^ b < 8 := by
  have h : ∀ x < 8, ∀ y < 8, x ^^^ y < 8 := by decide
  exact h a ha b hb

private def sdSAddr (st s t p : Nat) : Nat :=
  let w := t / 32 - 4
  let r := 32 * w + 8 * (p / 2) + 2 * (t % 4) + (p % 2)
  let wg := r / 128
  let wInWg := (r / 32) % 4
  let half := (r / 16) % 2
  let sub := (r / 8) % 2
  let row8 := r % 8
  let mid := 16 * (row8 ^^^ (2 * wInWg + sub))
  20480 * st + 150528 + 10240 * wg + 2048 * s + 1024 * half + 128 * row8 + mid + 2 * ((t % 32) / 4)

private theorem sdS_linear_props {st wg s h r x l : Nat}
    (hst : st < 2) (hwg : wg < 2) (hs : s < 5) (hh : h < 2) (hr : r < 8) (hx : x < 8) (hl : l < 8) :
    let v := 20480 * st + 150528 + 10240 * wg + 2048 * s + 1024 * h + 128 * r + 16 * x + 2 * l
    150528 + 20480 * st ≤ v ∧ v + 2 ≤ 171008 + 20480 * st ∧ v % 2 = 0 := by
  dsimp only; omega

private theorem sdS_linear_inj {st wg₁ s₁ h₁ r₁ x₁ l₁ wg₂ s₂ h₂ r₂ x₂ l₂ : Nat}
    (hs₁ : s₁ < 5) (hh₁ : h₁ < 2) (hr₁ : r₁ < 8) (hx₁ : x₁ < 8) (hl₁ : l₁ < 8)
    (hs₂ : s₂ < 5) (hh₂ : h₂ < 2) (hr₂ : r₂ < 8) (hx₂ : x₂ < 8) (hl₂ : l₂ < 8)
    (heq : 20480 * st + 150528 + 10240 * wg₁ + 2048 * s₁ + 1024 * h₁ + 128 * r₁ + 16 * x₁ + 2 * l₁ =
           20480 * st + 150528 + 10240 * wg₂ + 2048 * s₂ + 1024 * h₂ + 128 * r₂ + 16 * x₂ + 2 * l₂) :
    wg₁ = wg₂ ∧ s₁ = s₂ ∧ h₁ = h₂ ∧ r₁ = r₂ ∧ x₁ = x₂ ∧ l₁ = l₂ := by omega

private theorem sdSAddr_props (st s t p : Nat) (hst : st < 2) (hs : s < 5)
    (ht1 : 128 ≤ t) (ht2 : t < 384) (hp : p < 8) :
    150528 + 20480 * st ≤ sdSAddr st s t p ∧
    sdSAddr st s t p + 2 ≤ 171008 + 20480 * st ∧
    sdSAddr st s t p % 2 = 0 := by
  dsimp only [sdSAddr]
  set r := 32 * (t / 32 - 4) + 8 * (p / 2) + 2 * (t % 4) + p % 2
  have hr256 : r < 256 := by omega
  exact sdS_linear_props hst (by omega) hs (by omega) (by omega) (xor3_lt8 (by omega) (by omega)) (by omega)

private theorem sdS_r_inj {r₁ r₂ : Nat}
    (h1 : r₁ / 128 = r₂ / 128) (h2 : r₁ / 16 % 2 = r₂ / 16 % 2)
    (h3 : r₁ % 8 = r₂ % 8) (h4 : 2 * (r₁ / 32 % 4) + r₁ / 8 % 2 = 2 * (r₂ / 32 % 4) + r₂ / 8 % 2) :
    r₁ = r₂ := by omega

private theorem sdS_tp_inj {t₁ p₁ t₂ p₂ : Nat}
    (ht1l : 128 ≤ t₁) (ht1h : t₁ < 384) (hp₁ : p₁ < 8)
    (ht2l : 128 ≤ t₂) (ht2h : t₂ < 384) (hp₂ : p₂ < 8)
    (hr : 32 * (t₁ / 32 - 4) + 8 * (p₁ / 2) + 2 * (t₁ % 4) + p₁ % 2 =
          32 * (t₂ / 32 - 4) + 8 * (p₂ / 2) + 2 * (t₂ % 4) + p₂ % 2)
    (hlane : t₁ % 32 / 4 = t₂ % 32 / 4) :
    t₁ = t₂ ∧ p₁ = p₂ := by omega

private theorem sdSAddr_injective {st s₁ t₁ p₁ s₂ t₂ p₂ : Nat}
    (hs₁ : s₁ < 5) (ht1l : 128 ≤ t₁) (ht1h : t₁ < 384) (hp₁ : p₁ < 8)
    (hs₂ : s₂ < 5) (ht2l : 128 ≤ t₂) (ht2h : t₂ < 384) (hp₂ : p₂ < 8)
    (heq : sdSAddr st s₁ t₁ p₁ = sdSAddr st s₂ t₂ p₂) :
    s₁ = s₂ ∧ t₁ = t₂ ∧ p₁ = p₂ := by
  dsimp only [sdSAddr] at heq
  set r₁ := 32 * (t₁ / 32 - 4) + 8 * (p₁ / 2) + 2 * (t₁ % 4) + p₁ % 2
  set r₂ := 32 * (t₂ / 32 - 4) + 8 * (p₂ / 2) + 2 * (t₂ % 4) + p₂ % 2
  obtain ⟨hwg, hs_eq, hhalf, hrow8, hx_eq, hlane⟩ :=
    sdS_linear_inj hs₁ (by omega) (by omega) (xor3_lt8 (by omega) (by omega)) (by omega)
                   hs₂ (by omega) (by omega) (xor3_lt8 (by omega) (by omega)) (by omega) heq
  have hinner : 2 * (r₁ / 32 % 4) + r₁ / 8 % 2 = 2 * (r₂ / 32 % 4) + r₂ / 8 % 2 := by
    apply xor3_inj (a := r₁ % 8)
    rw [← hrow8] at hx_eq
    exact hx_eq
  have hr_eq : r₁ = r₂ := sdS_r_inj hwg hhalf hrow8 hinner
  obtain ⟨ht_eq, hp_eq⟩ := sdS_tp_inj ht1l ht1h hp₁ ht2l ht2h hp₂ hr_eq hlane
  exact ⟨hs_eq, ht_eq, hp_eq⟩

private def sdVKAddr (base s t p : Nat) : Nat :=
  let w := t / 32 - 4
  let r := 32 * w + 8 * (p / 2) + (t % 32) / 4
  let row16 := r % 16
  let half := (r / 16) % 2
  let mid := 16 * ((row16 % 8) ^^^ (2 * (s % 4) + half))
  base + 16384 * (s / 4) + 2048 * w + 128 * row16 + mid + 4 * (t % 4) + 2 * (p % 2)

private theorem sdVK_linear_props {base s4 w row16 x t4 p2 : Nat}
    (hs4 : s4 < 2) (hw : w < 8) (hrow : row16 < 16) (hx : x < 8) (ht4 : t4 < 4) (hp2 : p2 < 2) :
    let v := base + 16384 * s4 + 2048 * w + 128 * row16 + 16 * x + 4 * t4 + 2 * p2
    base ≤ v ∧ v + 2 ≤ base + 32768 ∧ (base % 2 = 0 → v % 2 = 0) := by
  dsimp only; omega

private theorem sdVK_linear_inj {base s4₁ w₁ row₁ x₁ t4₁ p2₁ s4₂ w₂ row₂ x₂ t4₂ p2₂ : Nat}
    (hw₁ : w₁ < 8) (hrow₁ : row₁ < 16) (hx₁ : x₁ < 8) (ht4₁ : t4₁ < 4) (hp2₁ : p2₁ < 2)
    (hw₂ : w₂ < 8) (hrow₂ : row₂ < 16) (hx₂ : x₂ < 8) (ht4₂ : t4₂ < 4) (hp2₂ : p2₂ < 2)
    (heq : base + 16384 * s4₁ + 2048 * w₁ + 128 * row₁ + 16 * x₁ + 4 * t4₁ + 2 * p2₁ =
           base + 16384 * s4₂ + 2048 * w₂ + 128 * row₂ + 16 * x₂ + 4 * t4₂ + 2 * p2₂) :
    s4₁ = s4₂ ∧ w₁ = w₂ ∧ row₁ = row₂ ∧ x₁ = x₂ ∧ t4₁ = t4₂ ∧ p2₁ = p2₂ := by omega

private theorem sdVKAddr_props (base s t p : Nat) (hbase : base % 2 = 0) (hs : s < 8)
    (ht1 : 128 ≤ t) (ht2 : t < 384) (hp : p < 8) :
    base ≤ sdVKAddr base s t p ∧
    sdVKAddr base s t p + 2 ≤ base + 32768 ∧
    sdVKAddr base s t p % 2 = 0 := by
  dsimp only [sdVKAddr]
  set r := 32 * (t / 32 - 4) + 8 * (p / 2) + (t % 32) / 4
  have h := sdVK_linear_props (base := base) (s4 := s / 4) (w := t / 32 - 4)
    (row16 := r % 16) (x := (r % 16 % 8) ^^^ (2 * (s % 4) + (r / 16) % 2))
    (t4 := t % 4) (p2 := p % 2)
    (by omega) (by omega) (by omega) (xor3_lt8 (by omega) (by omega)) (by omega) (by omega)
  exact ⟨h.1, h.2.1, h.2.2 hbase⟩

private theorem sdVK_r_decomp {w p l : Nat} (hp : p < 8) (hl : l < 8) :
    (32 * w + 8 * (p / 2) + l) % 16 = 8 * ((p / 2) % 2) + l ∧
    (32 * w + 8 * (p / 2) + l) / 16 % 2 = p / 4 := by omega

private theorem sdVK_tp_inj {s₁ t₁ p₁ s₂ t₂ p₂ : Nat}
    (ht1l : 128 ≤ t₁) (ht1h : t₁ < 384) (hp₁ : p₁ < 8)
    (ht2l : 128 ≤ t₂) (ht2h : t₂ < 384) (hp₂ : p₂ < 8)
    (hs4 : s₁ / 4 = s₂ / 4) (hw : t₁ / 32 - 4 = t₂ / 32 - 4)
    (hrow : 8 * ((p₁ / 2) % 2) + t₁ % 32 / 4 = 8 * ((p₂ / 2) % 2) + t₂ % 32 / 4)
    (hinner : 2 * (s₁ % 4) + p₁ / 4 = 2 * (s₂ % 4) + p₂ / 4)
    (ht4 : t₁ % 4 = t₂ % 4) (hp2 : p₁ % 2 = p₂ % 2) :
    s₁ = s₂ ∧ t₁ = t₂ ∧ p₁ = p₂ := by omega

private theorem sdVKAddr_injective {base s₁ t₁ p₁ s₂ t₂ p₂ : Nat}
    (hs₁ : s₁ < 8) (ht1l : 128 ≤ t₁) (ht1h : t₁ < 384) (hp₁ : p₁ < 8)
    (hs₂ : s₂ < 8) (ht2l : 128 ≤ t₂) (ht2h : t₂ < 384) (hp₂ : p₂ < 8)
    (heq : sdVKAddr base s₁ t₁ p₁ = sdVKAddr base s₂ t₂ p₂) :
    s₁ = s₂ ∧ t₁ = t₂ ∧ p₁ = p₂ := by
  dsimp only [sdVKAddr] at heq
  set r₁ := 32 * (t₁ / 32 - 4) + 8 * (p₁ / 2) + (t₁ % 32) / 4
  set r₂ := 32 * (t₂ / 32 - 4) + 8 * (p₂ / 2) + (t₂ % 32) / 4
  obtain ⟨hs4, hw, hrow, hx_eq, ht4, hp2⟩ :=
    sdVK_linear_inj (by omega) (by omega) (xor3_lt8 (by omega) (by omega)) (by omega) (by omega)
                    (by omega) (by omega) (xor3_lt8 (by omega) (by omega)) (by omega) (by omega) heq
  have hinner : 2 * (s₁ % 4) + (r₁ / 16) % 2 = 2 * (s₂ % 4) + (r₂ / 16) % 2 := by
    apply xor3_inj (a := (r₁ % 16) % 8)
    rw [← hrow] at hx_eq
    exact hx_eq
  obtain ⟨hr1m, hr1d⟩ := sdVK_r_decomp (w := t₁ / 32 - 4) (p := p₁) (l := (t₁ % 32) / 4) hp₁ (by omega)
  obtain ⟨hr2m, hr2d⟩ := sdVK_r_decomp (w := t₂ / 32 - 4) (p := p₂) (l := (t₂ % 32) / 4) hp₂ (by omega)
  rw [show r₁ % 16 = 8 * ((p₁ / 2) % 2) + t₁ % 32 / 4 from hr1m,
      show r₂ % 16 = 8 * ((p₂ / 2) % 2) + t₂ % 32 / 4 from hr2m] at hrow
  rw [show r₁ / 16 % 2 = p₁ / 4 from hr1d,
      show r₂ / 16 % 2 = p₂ / 4 from hr2d] at hinner
  exact sdVK_tp_inj ht1l ht1h hp₁ ht2l ht2h hp₂ hs4 hw hrow hinner ht4 hp2

private theorem swiz112_eq (A B : Nat) (hB : B < 8) :
    let raw := 128 * A + 16 * B
    (((raw >>> 3) &&& 112) ^^^ raw) = 128 * A + 16 * ((A % 8) ^^^ B) := by
  dsimp only
  have hshr : (128 * A + 16 * B) >>> 3 = 16 * A + 2 * B := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  rw [hshr]
  have hmask : ((16 * A + 2 * B) &&& 112) = 16 * (A % 8) := by
    apply Nat.eq_of_testBit_eq; intro k
    have hlow : ∀ c < 8, ∀ m < 16, ((16 * c + m) &&& 112) = 16 * c := fun c hc m hm => by
      have h := land_clear_low_bits (x := 16 * c + m) (m := 112) (k := 4) (b := 7) (by omega) (by decide) (by decide)
      rw [h]; omega
    have h1 : (16 * A + 2 * B) = 128 * (A / 8) + (16 * (A % 8) + 2 * B) := by omega
    rw [h1]
    have hlo : 16 * (A % 8) + 2 * B < 128 := by omega
    have hdisj : (128 * (A / 8) + (16 * (A % 8) + 2 * B)).testBit k =
        if k < 7 then (16 * (A % 8) + 2 * B).testBit k else (A / 8).testBit (k - 7) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      by_cases hk : k < 7
      · simp only [hk, ↓reduceIte]
        have hpow : 2 ^ k ∣ 128 := by rw [show (128 : Nat) = 2 ^ 7 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨q, hq⟩ := hpow
        have hdiv : (128 * (A / 8) + (16 * (A % 8) + 2 * B)) / 2 ^ k =
            q * (A / 8) + (16 * (A % 8) + 2 * B) / 2 ^ k := by
          rw [show 128 * (A / 8) = 2 ^ k * (q * (A / 8)) by rw [hq]; ring]
          exact Nat.mul_add_div (Nat.two_pow_pos k) _ _
        have hqeven : 2 ∣ q := by
          have : 2 ^ k * 2 ∣ 128 := by
            rw [← Nat.pow_succ, show (128 : Nat) = 2 ^ 7 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
          rw [hq] at this; exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos k)).mp this
        obtain ⟨q', rfl⟩ := hqeven
        rw [hdiv, Nat.mul_assoc 2 q', Nat.mul_add_mod]
      · simp only [hk, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ k = 128 * 2 ^ (k - 7) := by
          rw [show (128 : Nat) = 2 ^ 7 by decide, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, show 128 * (A / 8) + (16 * (A % 8) + 2 * B) = (16 * (A % 8) + 2 * B) + 128 * (A / 8) by omega]
        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 128),
          Nat.div_eq_of_lt hlo, Nat.zero_add]
    simp only [Nat.testBit_and, hdisj]
    by_cases hk : k < 7
    · simp only [hk, ↓reduceIte]
      have := congrArg (fun n => n.testBit k) (hlow (A % 8) (by omega) (2 * B) (by omega))
      simpa [Nat.testBit_and] using this
    · have h112 : (112 : Nat).testBit k = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega)
      have h16 : (16 * (A % 8)).testBit k = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega)
      simp [hk, h112, h16]
  rw [hmask]
  apply Nat.eq_of_testBit_eq; intro k
  have h16_split : ∀ X Y : Nat, Y < 8 →
      (128 * X + 16 * Y).testBit k =
        if k < 4 then false
        else if k < 7 then Y.testBit (k - 4)
        else X.testBit (k - 7) := by
    intro X Y hY
    by_cases hk4 : k < 4
    · simp only [hk4, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
      have hd : 2 ^ k * 2 ∣ 16 := by rw [← Nat.pow_succ, show (16 : Nat) = 2 ^ 4 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := hd
      have : (128 * X + 16 * Y) / 2 ^ k = 2 * (q * (8 * X + Y)) := by
        have h1 : 128 * X + 16 * Y = 2 ^ k * (2 * (q * (8 * X + Y))) := by
          have : 128 * X + 16 * Y = 16 * (8 * X + Y) := by omega
          rw [this, hq]; ring
        rw [h1, Nat.mul_div_right _ (Nat.two_pow_pos k)]
      rw [this]; simp
    · simp only [hk4, ↓reduceIte]
      by_cases hk7 : k < 7
      · simp only [hk7, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ k = 16 * 2 ^ (k - 4) := by
          rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul,
          show 128 * X + 16 * Y = 16 * (8 * X + Y) by omega,
          Nat.mul_div_right _ (by decide : 0 < 16)]
        have hd : 2 ^ (k - 4) * 2 ∣ 8 := by rw [← Nat.pow_succ, show (8 : Nat) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨q, hq⟩ := hd
        have hdiv : (8 * X + Y) / 2 ^ (k - 4) = 2 * (q * X) + Y / 2 ^ (k - 4) := by
          rw [show 8 * X = 2 ^ (k - 4) * (2 * (q * X)) by rw [hq]; ring]
          exact Nat.mul_add_div (Nat.two_pow_pos _) _ _
        rw [hdiv, Nat.mul_add_mod]
      · simp only [hk7, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ k = 128 * 2 ^ (k - 7) := by
          rw [show (128 : Nat) = 2 ^ 7 by decide, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul,
          show 128 * X + 16 * Y = 16 * Y + 128 * X by omega,
          Nat.add_mul_div_left _ _ (by decide : 0 < 128),
          Nat.div_eq_of_lt (by omega : 16 * Y < 128), Nat.zero_add]
  have h0 : 16 * (A % 8) = 128 * 0 + 16 * (A % 8) := by omega
  rw [Nat.testBit_xor, h0, h16_split 0 (A % 8) (by omega), h16_split A B hB,
    h16_split A ((A % 8) ^^^ B) (xor3_lt8 (by omega) hB)]
  split_ifs <;> simp [Nat.testBit_xor]

private def sdSRowTerm (rTerm : SymTerm) : SymTerm :=
  SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) ((t48)) (SymTerm.const 20480) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.const 15))) (SymTerm.const 13)))) (SymTerm.const 65528))) (SymTerm.const 64)) ((SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.const 15))) (SymTerm.const 9))) (SymTerm.const 7))) (SymTerm.const 5120)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) ((SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 11))) (SymTerm.const 5))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 11))) (SymTerm.const 5))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 11))) (SymTerm.const 5))) (SymTerm.const 192)) (SymTerm.const 6))) (SymTerm.const 252))))) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) ((SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.const 15))) (SymTerm.const 13)))) (SymTerm.const 3))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.const 15))) (SymTerm.const 13)))) (SymTerm.const 3))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.const 15))) (SymTerm.const 13)))) (SymTerm.const 3))) (SymTerm.const 7)) (SymTerm.const 1))) (SymTerm.const 254))))) (SymTerm.const 8))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w32) (Width.w32)) ((SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 4))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 15))) (SymTerm.const 8190)))))) (SymTerm.const 9)))) (SymTerm.const 1)) (SymTerm.const 150528))) (SymTerm.const 3)) (SymTerm.const 112)) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.const 15))) (SymTerm.const 13)))) (SymTerm.const 65528))) (SymTerm.const 64)) ((SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt true (Width.w16) true (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.const 15))) (SymTerm.const 9))) (SymTerm.const 7))) (SymTerm.const 5120)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) ((SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 11))) (SymTerm.const 5))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 11))) (SymTerm.const 5))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 11))) (SymTerm.const 5))) (SymTerm.const 192)) (SymTerm.const 6))) (SymTerm.const 252))))) (SymTerm.const 16)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) ((SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.const 15))) (SymTerm.const 13)))) (SymTerm.const 3))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.const 15))) (SymTerm.const 13)))) (SymTerm.const 3))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.const 15))) (SymTerm.const 13)))) (SymTerm.const 3))) (SymTerm.const 7)) (SymTerm.const 1))) (SymTerm.const 254))))) (SymTerm.const 8))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w32) (Width.w32)) ((SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 4))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 15))) (SymTerm.const 8190)))))) (SymTerm.const 9)))) (SymTerm.const 1)) (SymTerm.const 150528))))

private theorem eval_sdS_row {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {rTerm : SymTerm} {r st : Nat}
    (hr : evalInt env M₀ rTerm = some (r : ℤ)) (hr256 : r < 256)
    (hst : evalInt env M₀ t48 = some (st : ℤ)) (hst2 : st < 2) :
    evalInt env M₀ (sdSRowTerm rTerm) =
      some ((20480 * st + 150528 + 10240 * (r / 128) + 1024 * ((r / 16) % 2) +
        128 * (r % 8) + 16 * ((r % 8) ^^^ (2 * ((r / 32) % 4) + (r / 8) % 2)) : Nat) : ℤ) := by
  unfold sdSRowTerm
  have hs15 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩) rTerm (.const 15)) = some 0 :=
    evalInt_shr hr (evalInt_const _ _ 15) (by
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte,
        Option.some.injEq, show min (15 : ℤ).toNat 16 = 15 by decide]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : (r : ℤ) / 2 ^ 15 = 0 := by omega
      rw [this]; decide)
  have hs13 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) rTerm (.const 15)) (.const 13)) = some 0 :=
    evalInt_shr hs15 (evalInt_const _ _ 13) (by decide)
  have hr226 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm
      (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) rTerm (.const 15)) (.const 13))) = some (r : ℤ) :=
    evalInt_ibin hr hs13 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have hm65528 : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩)
      (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) rTerm (.const 15)) (.const 13)))
      (.const 65528)) = some ((8 * (r / 8) : Nat) : ℤ) := by
    have h := evalInt_and_nat (ty := ⟨.b, .w16⟩) (by decide) hr226 (evalInt_const _ _ 65528) (by simp [Width.bits]; omega) (by decide)
    have hd := land_clear_low_bits (x := r) (m := 65528) (k := 3) (b := 8) (by omega) (by decide) (by decide)
    rw [h, hd]; rfl
  have hrow8 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) rTerm
      (.app2 (.ibin .and ⟨.b, .w16⟩)
        (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) rTerm (.const 15)) (.const 13)))
        (.const 65528))) = some ((r % 8 : Nat) : ℤ) :=
    evalInt_ibin hr hm65528 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : (r : ℤ) - ((8 * (r / 8) : Nat) : ℤ) = ((r % 8 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hmul64 : evalInt env M₀ (.app2 (.mulWide ⟨.s, .w16⟩)
      (.app2 (.ibin .sub ⟨.s, .w16⟩) rTerm
        (.app2 (.ibin .and ⟨.b, .w16⟩)
          (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) rTerm (.const 15)) (.const 13)))
          (.const 65528))) (.const 64)) = some ((64 * (r % 8) : Nat) : ℤ) :=
    evalInt_mulWide hrow8 (evalInt_const _ _ 64) (by
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := ((r % 8 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w16_nonneg (z := 64) (by omega) (by omega), Option.some.injEq]
      have : ((r % 8 : Nat) : ℤ) * 64 = ((64 * (r % 8) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hs9 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) rTerm (.const 15)) (.const 9)) = some 0 :=
    evalInt_shr hs15 (evalInt_const _ _ 9) (by decide)
  have ha9 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm
      (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) rTerm (.const 15)) (.const 9))) = some (r : ℤ) :=
    evalInt_ibin hr hs9 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have hs7 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩)
      (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) rTerm (.const 15)) (.const 9)))
      (.const 7)) = some ((r / 128 : Nat) : ℤ) :=
    evalInt_shr ha9 (evalInt_const _ _ 7) (by
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte,
        Option.some.injEq, show min (7 : ℤ).toNat 16 = 7 by decide]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : (r : ℤ) / 2 ^ 7 = ((r / 128 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hcv7 : evalInt env M₀ (.app1 (.cvt true .w16 true .w32 .w32)
      (.app2 (.shr ⟨.s, .w16⟩)
        (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) rTerm (.const 15)) (.const 9)))
        (.const 7))) = some ((r / 128 : Nat) : ℤ) :=
    evalInt_cvt_nat hs7 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have h227 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩)
      (.app1 (.cvt true .w16 true .w32 .w32)
        (.app2 (.shr ⟨.s, .w16⟩)
          (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) rTerm (.const 15)) (.const 9)))
          (.const 7))) (.const 5120)) = some ((5120 * (r / 128) : Nat) : ℤ) :=
    evalInt_ibin hcv7 (evalInt_const _ _ 5120) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w32_nonneg (z := ((r / 128 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w32_nonneg (z := 5120) (by omega) (by omega), Option.map_some, Option.some.injEq]
      have : ((r / 128 : Nat) : ℤ) * 5120 = ((5120 * (r / 128) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h228 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩)
      (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 11))) (.const 5)) = some ((r / 32 : Nat) : ℤ) := by
    have hs11 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 11)) = some 0 :=
      evalInt_shr hr (evalInt_const _ _ 11) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
        rw [show min (11 : ℤ).toNat 16 = 11 by decide]
        have : (r : ℤ) / 2 ^ 11 = 0 := by omega
        rw [this]; decide)
    have ha11 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 11))) = some (r : ℤ) :=
      evalInt_ibin hr hs11 (by
        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
          toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
        exact Int.emod_eq_of_lt (by omega) (by omega))
    exact evalInt_shr ha11 (evalInt_const _ _ 5) (by
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte,
        Option.some.injEq, show min (5 : ℤ).toNat 16 = 5 by decide]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : (r : ℤ) / 2 ^ 5 = ((r / 32 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h229 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩)
      (.app2 (.shr ⟨.s, .w16⟩) (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 11))) (.const 5))
      (.app2 (.ibin .and ⟨.b, .w16⟩)
        (.app2 (.ibin .add ⟨.s, .w16⟩)
          (.app2 (.shr ⟨.s, .w16⟩) (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 11))) (.const 5))
          (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.ibin .and ⟨.b, .w16⟩)
            (.app2 (.shr ⟨.s, .w16⟩) (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 11))) (.const 5))
            (.const 192)) (.const 6)))
        (.const 252))) = some (((r / 32) % 4 : Nat) : ℤ) := by
    have h192 := (evalInt_and_nat (ty := ⟨.b, .w16⟩) (by decide) h228 (evalInt_const _ _ 192) (by simp [Width.bits]; omega) (by decide)).trans
      (by rw [land_zero_of_disj (x := r / 32) (m := 192) (b := 3) (by omega) (by decide)]; rfl :
        some (((r / 32 &&& 192 : Nat) : ℤ)) = some 0)
    have hs6 := evalInt_shr (ty := ⟨.u, .w16⟩) h192 (evalInt_const _ _ 6) (z := 0) (by decide)
    have ha := evalInt_ibin (op := .add) (ty := ⟨.s, .w16⟩) h228 hs6 (z := ((r / 32 : Nat) : ℤ)) (by
        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w16_nonneg (z := ((r / 32 : Nat) : ℤ)) (by omega) (by omega),
          toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]
        exact Int.emod_eq_of_lt (by omega) (by omega))
    have hm252 := (evalInt_and_nat (ty := ⟨.b, .w16⟩) (by decide) ha (evalInt_const _ _ 252) (by simp [Width.bits]; omega) (by decide)).trans
      (by rw [land_clear_low_bits (x := r / 32) (m := 252) (k := 2) (b := 3) (by omega) (by decide) (by decide)]; rfl :
        some (((r / 32 &&& 252 : Nat) : ℤ)) = some ((4 * ((r / 32) / 4) : Nat) : ℤ))
    exact evalInt_ibin h228 hm252 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : ((r / 32 : Nat) : ℤ) - ((4 * ((r / 32) / 4) : Nat) : ℤ) = (((r / 32) % 4 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ha1_230 := evalInt_ibin (op := .add) (ty := ⟨.s, .w32⟩) hmul64 h227 (z := ((5120 * (r / 128) + 64 * (r % 8) : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w32_nonneg (by omega) (by omega)]; try rw [toSigned_w32_nonneg (by omega) (by omega)]
      have : ((64 * (r % 8) : Nat) : ℤ) + ((5120 * (r / 128) : Nat) : ℤ) = ((5120 * (r / 128) + 64 * (r % 8) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hcv_230 := evalInt_cvt_nat (ss := true) (sw := .w8) (ds := true) (dw := .w16) (ow := .w16) h229 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have hmul16_230 := evalInt_mulWide (ty := ⟨.s, .w16⟩) hcv_230 (evalInt_const _ _ 16) (z := ((16 * ((r / 32) % 4) : Nat) : ℤ)) (by
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := (((r / 32) % 4 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w16_nonneg (z := 16) (by omega) (by omega), Option.some.injEq]
      have : (((r / 32) % 4 : Nat) : ℤ) * 16 = ((16 * ((r / 32) % 4) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h230 := evalInt_ibin (op := .add) (ty := ⟨.s, .w32⟩) ha1_230 hmul16_230 (z := ((5120 * (r / 128) + 64 * (r % 8) + 16 * ((r / 32) % 4) : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w32_nonneg (by omega) (by omega)]; try rw [toSigned_w32_nonneg (by omega) (by omega)]
      have : ((5120 * (r / 128) + 64 * (r % 8) : Nat) : ℤ) + ((16 * ((r / 32) % 4) : Nat) : ℤ) =
          ((5120 * (r / 128) + 64 * (r % 8) + 16 * ((r / 32) % 4) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h231 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩) _ (.const 3)) = some ((r / 8 : Nat) : ℤ) :=
    evalInt_shr hr226 (evalInt_const _ _ 3) (by
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte,
        Option.some.injEq, show min (3 : ℤ).toNat 16 = 3 by decide]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : (r : ℤ) / 2 ^ 3 = ((r / 8 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hs7_232 := evalInt_shr (ty := ⟨.u, .w16⟩) h231 (evalInt_const _ _ 7) (z := 0) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
        rw [show min (7 : ℤ).toNat 16 = 7 by decide]
        have : ((r / 8 : Nat) : ℤ) / 2 ^ 7 = 0 := by omega
        rw [this]; decide)
  have ha1_232 := evalInt_ibin (op := .and) (ty := ⟨.b, .w16⟩) hs7_232 (evalInt_const _ _ 1) (z := 0) (by decide)
  have hadd_232 := evalInt_ibin (op := .add) (ty := ⟨.s, .w16⟩) h231 ha1_232 (z := ((r / 8 : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w16_nonneg (z := ((r / 8 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have hm254_232 := (evalInt_and_nat (ty := ⟨.b, .w16⟩) (by decide) hadd_232 (evalInt_const _ _ 254) (by simp [Width.bits]; omega) (by decide)).trans
      (by rw [land_clear_low_bits (x := r / 8) (m := 254) (k := 1) (b := 5) (by omega) (by decide) (by decide)]; rfl :
        some (((r / 8 &&& 254 : Nat) : ℤ)) = some ((2 * ((r / 8) / 2) : Nat) : ℤ))
  have h232 := evalInt_ibin (op := .sub) (ty := ⟨.s, .w16⟩) h231 hm254_232 (z := (((r / 8) % 2 : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : ((r / 8 : Nat) : ℤ) - ((2 * ((r / 8) / 2) : Nat) : ℤ) = (((r / 8) % 2 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h233 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 12))) = some (r : ℤ) := by
    have hs12 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 12)) = some 0 :=
      evalInt_shr hr (evalInt_const _ _ 12) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
        rw [show min (12 : ℤ).toNat 16 = 12 by decide]
        have : (r : ℤ) / 2 ^ 12 = 0 := by omega
        rw [this]; decide)
    exact evalInt_ibin hr hs12 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have h234 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) _ (.const 4)) = some ((r / 16 : Nat) : ℤ) :=
    evalInt_shr h233 (evalInt_const _ _ 4) (by
      simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
      rw [show min (4 : ℤ).toNat 16 = 4 by decide]
      have : (r : ℤ) / 2 ^ 4 = ((r / 16 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hs15_235 := evalInt_shr (ty := ⟨.u, .w16⟩) h233 (evalInt_const _ _ 15) (z := 0) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
        rw [show min (15 : ℤ).toNat 16 = 15 by decide]
        have : (r : ℤ) / 2 ^ 15 = 0 := by omega
        rw [this]; decide)
  have hadd_235 := evalInt_ibin (op := .add) (ty := ⟨.s, .w16⟩) h234 hs15_235 (z := ((r / 16 : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w16_nonneg (z := ((r / 16 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have hm8190_235 := (evalInt_and_nat (ty := ⟨.b, .w16⟩) (by decide) hadd_235 (evalInt_const _ _ 8190) (by simp [Width.bits]; omega) (by decide)).trans
      (by rw [land_clear_low_bits (x := r / 16) (m := 8190) (k := 1) (b := 4) (by omega) (by decide) (by decide)]; rfl :
        some (((r / 16 &&& 8190 : Nat) : ℤ)) = some ((2 * ((r / 16) / 2) : Nat) : ℤ))
  have hsub_235 := evalInt_ibin (op := .sub) (ty := ⟨.s, .w16⟩) h234 hm8190_235 (z := (((r / 16) % 2 : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : ((r / 16 : Nat) : ℤ) - ((2 * ((r / 16) / 2) : Nat) : ℤ) = (((r / 16) % 2 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h235 := evalInt_cvt (ss := false) (sw := .w16) (ds := false) (dw := .w32) (ow := .w32) hsub_235 (z := (((r / 16) % 2 : Nat) : ℤ)) (by
      simp only [Fn1.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, false_and, Option.some.injEq]
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)])
  have hcv2_236 := evalInt_cvt_nat (ss := true) (sw := .w8) (ds := true) (dw := .w16) (ow := .w16) h232 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have hmul8_236 := evalInt_mulWide (ty := ⟨.s, .w16⟩) hcv2_236 (evalInt_const _ _ 8) (z := ((8 * ((r / 8) % 2) : Nat) : ℤ)) (by
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := (((r / 8) % 2 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w16_nonneg (z := 8) (by omega) (by omega), Option.some.injEq]
      have : (((r / 8) % 2 : Nat) : ℤ) * 8 = ((8 * ((r / 8) % 2) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ha1_236 := evalInt_ibin (op := .add) (ty := ⟨.s, .w32⟩) h230 hmul8_236 (z := ((5120 * (r / 128) + 64 * (r % 8) + 16 * ((r / 32) % 4) + 8 * ((r / 8) % 2) : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w32_nonneg (by omega) (by omega)]; try rw [toSigned_w32_nonneg (by omega) (by omega)]
      have : ((5120 * (r / 128) + 64 * (r % 8) + 16 * ((r / 32) % 4) : Nat) : ℤ) + ((8 * ((r / 8) % 2) : Nat) : ℤ) =
          ((5120 * (r / 128) + 64 * (r % 8) + 16 * ((r / 32) % 4) + 8 * ((r / 8) % 2) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hcv5_236 := evalInt_cvt_nat (ss := true) (sw := .w8) (ds := true) (dw := .w32) (ow := .w32) h235 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have hsh9_236 := evalInt_shl (ty := ⟨.b, .w32⟩) hcv5_236 (evalInt_const _ _ 9) (z := ((512 * ((r / 16) % 2) : Nat) : ℤ)) (by
      have hm2 : (r / 16) % 2 = 0 ∨ (r / 16) % 2 = 1 := by omega
      rcases hm2 with h | h <;> simp [h] <;> decide)
  have h236 := evalInt_ibin (op := .add) (ty := ⟨.s, .w32⟩) ha1_236 hsh9_236
      (z := ((5120 * (r / 128) + 512 * ((r / 16) % 2) + 64 * (r % 8) + 16 * ((r / 32) % 4) + 8 * ((r / 8) % 2) : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w32_nonneg (by omega) (by omega)]; try rw [toSigned_w32_nonneg (by omega) (by omega)]
      have : ((5120 * (r / 128) + 64 * (r % 8) + 16 * ((r / 32) % 4) + 8 * ((r / 8) % 2) : Nat) : ℤ) +
          ((512 * ((r / 16) % 2) : Nat) : ℤ) =
          ((5120 * (r / 128) + 512 * ((r / 16) % 2) + 64 * (r % 8) + 16 * ((r / 32) % 4) + 8 * ((r / 8) % 2) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  set A := 1176 + 80 * (r / 128) + 8 * ((r / 16) % 2) + r % 8
  set B := 2 * ((r / 32) % 4) + (r / 8) % 2
  have hB : B < 8 := by omega
  have hsh1_237 := evalInt_shl (ty := ⟨.b, .w32⟩) h236 (evalInt_const _ _ 1)
      (z := ((10240 * (r / 128) + 1024 * ((r / 16) % 2) + 128 * (r % 8) + 16 * B : Nat) : ℤ)) (by
      simp only [Fn2.eval, Width.bits, Option.some.injEq, show min (1 : ℤ).toNat 32 = 1 by decide]
      have hmul : ((5120 * (r / 128) + 512 * ((r / 16) % 2) + 64 * (r % 8) + 16 * ((r / 32) % 4) + 8 * ((r / 8) % 2) : Nat) : ℤ) * 2 ^ 1 =
          ((10240 * (r / 128) + 1024 * ((r / 16) % 2) + 128 * (r % 8) + 16 * B : Nat) : ℤ) := by omega
      rw [hmul, Int.emod_eq_of_lt (by omega) (by omega)])
  have h237 := evalInt_ibin (op := .add) (ty := ⟨.s, .w32⟩) hsh1_237 (evalInt_const _ _ 150528) (z := ((128 * A + 16 * B : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w32_nonneg (by omega) (by omega)]; try rw [toSigned_w32_nonneg (by omega) (by omega)]
      have : ((10240 * (r / 128) + 1024 * ((r / 16) % 2) + 128 * (r % 8) + 16 * B : Nat) : ℤ) + 150528 =
          ((128 * A + 16 * B : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hs3_sw := evalInt_shr (ty := ⟨.u, .w32⟩) h237 (evalInt_const _ _ 3) (z := (((128 * A + 16 * B) >>> 3 : Nat) : ℤ)) (by
      simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq,
        show min (3 : ℤ).toNat 32 = 3 by decide]
      rw [Nat.shiftRight_eq_div_pow]
      have : ((128 * A + 16 * B : Nat) : ℤ) / 2 ^ 3 = (((128 * A + 16 * B) / 2 ^ 3 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hm112_sw := evalInt_and_nat (ty := ⟨.b, .w32⟩) (by decide) hs3_sw (evalInt_const _ _ 112) (by simp [Width.bits]; rw [Nat.shiftRight_eq_div_pow]; omega) (by decide)
  have hswiz := (evalInt_xor_nat (ty := ⟨.b, .w32⟩) (by decide) hm112_sw h237
      (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by simp [Width.bits]; omega)).trans
      (by rw [swiz112_eq A B hB])
  have hA8 : A % 8 = r % 8 := by omega
  have h128A : 128 * A = 150528 + 10240 * (r / 128) + 1024 * ((r / 16) % 2) + 128 * (r % 8) := by omega
  exact evalInt_madLo hst (evalInt_const _ _ 20480) hswiz (by
    simp only [Fn3.eval, Width.bits, Option.some.injEq]
    have hx := xor3_lt8 (a := r % 8) (b := B) (by omega) hB
    rw [hA8, h128A]
    have : (st : ℤ) * 20480 + ((150528 + 10240 * (r / 128) + 1024 * ((r / 16) % 2) + 128 * (r % 8) + 16 * ((r % 8) ^^^ B) : Nat) : ℤ) =
        ((20480 * st + 150528 + 10240 * (r / 128) + 1024 * ((r / 16) % 2) + 128 * (r % 8) + 16 * ((r % 8) ^^^ B) : Nat) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)])

private def sdVKRowTerm (base : ℤ) (rTerm : SymTerm) : SymTerm :=
  SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) ((SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 11))) (SymTerm.const 5)) (SymTerm.const 1024)) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 65520)))) (SymTerm.const 64)))) ((SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) ((SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 4))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 15))) (SymTerm.const 8190))))) (SymTerm.const 8)))) (SymTerm.const 1))) (SymTerm.const base))) (SymTerm.const 3)) (SymTerm.const 112)) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) ((SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 11))) (SymTerm.const 5)) (SymTerm.const 1024)) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 65520)))) (SymTerm.const 64)))) ((SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) ((SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 4))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 15))) (SymTerm.const 8190))))) (SymTerm.const 8)))) (SymTerm.const 1))) (SymTerm.const base)))

private theorem eval_sdVK_row {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {rTerm : SymTerm} {base r : Nat}
    (hbase : base = 44032 ∨ base = 76800)
    (hr : evalInt env M₀ rTerm = some (r : ℤ)) (hr256 : r < 256) :
    evalInt env M₀ (sdVKRowTerm (base : ℤ) rTerm) =
      some ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * (((r % 16) % 8) ^^^ ((r / 16) % 2)) : Nat) : ℤ) := by
  unfold sdVKRowTerm
  have hs11 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 11)) = some 0 :=
    evalInt_shr hr (evalInt_const _ _ 11) (by
      simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
      rw [show min (11 : ℤ).toNat 16 = 11 by decide]
      have : (r : ℤ) / 2 ^ 11 = 0 := by omega
      rw [this]; decide)
  have ha11 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 11))) = some (r : ℤ) :=
    evalInt_ibin hr hs11 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have hs5 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩) _ (.const 5)) = some ((r / 32 : Nat) : ℤ) :=
    evalInt_shr ha11 (evalInt_const _ _ 5) (by
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte,
        Option.some.injEq, show min (5 : ℤ).toNat 16 = 5 by decide]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : (r : ℤ) / 2 ^ 5 = ((r / 32 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h1024 : evalInt env M₀ (.app2 (.mulWide ⟨.s, .w16⟩) _ (.const 1024)) = some ((1024 * (r / 32) : Nat) : ℤ) :=
    evalInt_mulWide hs5 (evalInt_const _ _ 1024) (by
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := ((r / 32 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w16_nonneg (z := 1024) (by omega) (by omega), Option.some.injEq]
      have : ((r / 32 : Nat) : ℤ) * 1024 = ((1024 * (r / 32) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h425 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 12))) = some (r : ℤ) := by
    have hs12 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 12)) = some 0 :=
      evalInt_shr hr (evalInt_const _ _ 12) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
        rw [show min (12 : ℤ).toNat 16 = 12 by decide]
        have : (r : ℤ) / 2 ^ 12 = 0 := by omega
        rw [this]; decide)
    exact evalInt_ibin hr hs12 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have hm65520 := (evalInt_and_nat (ty := ⟨.b, .w16⟩) (by decide) h425 (evalInt_const _ _ 65520) (by simp [Width.bits]; omega) (by decide)).trans
    (by rw [land_clear_low_bits (x := r) (m := 65520) (k := 4) (b := 8) (by omega) (by decide) (by decide)]; rfl :
      some (((r &&& 65520 : Nat) : ℤ)) = some ((16 * (r / 16) : Nat) : ℤ))
  have h426 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) rTerm _) = some ((r % 16 : Nat) : ℤ) :=
    evalInt_ibin hr hm65520 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : (r : ℤ) - ((16 * (r / 16) : Nat) : ℤ) = ((r % 16 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h64 : evalInt env M₀ (.app2 (.mulWide ⟨.s, .w16⟩) _ (.const 64)) = some ((64 * (r % 16) : Nat) : ℤ) :=
    evalInt_mulWide h426 (evalInt_const _ _ 64) (by
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := ((r % 16 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w16_nonneg (z := 64) (by omega) (by omega), Option.some.injEq]
      have : ((r % 16 : Nat) : ℤ) * 64 = ((64 * (r % 16) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h427 := evalInt_ibin (op := .add) (ty := ⟨.s, .w32⟩) h1024 h64 (z := ((1024 * (r / 32) + 64 * (r % 16) : Nat) : ℤ)) (by
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
      Option.map_some, Option.some.injEq]; rw [toSigned_w32_nonneg (by omega) (by omega)]; try rw [toSigned_w32_nonneg (by omega) (by omega)]
    have : ((1024 * (r / 32) : Nat) : ℤ) + ((64 * (r % 16) : Nat) : ℤ) = ((1024 * (r / 32) + 64 * (r % 16) : Nat) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h428 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) _ (.const 4)) = some ((r / 16 : Nat) : ℤ) :=
    evalInt_shr h425 (evalInt_const _ _ 4) (by
      simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
      rw [show min (4 : ℤ).toNat 16 = 4 by decide]
      have : (r : ℤ) / 2 ^ 4 = ((r / 16 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hs15_429 := evalInt_shr (ty := ⟨.u, .w16⟩) h425 (evalInt_const _ _ 15) (z := 0) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
        rw [show min (15 : ℤ).toNat 16 = 15 by decide]
        have : (r : ℤ) / 2 ^ 15 = 0 := by omega
        rw [this]; decide)
  have hadd_429 := evalInt_ibin (op := .add) (ty := ⟨.s, .w16⟩) h428 hs15_429 (z := ((r / 16 : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w16_nonneg (z := ((r / 16 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have hm8190_429 := (evalInt_and_nat (ty := ⟨.b, .w16⟩) (by decide) hadd_429 (evalInt_const _ _ 8190) (by simp [Width.bits]; omega) (by decide)).trans
      (by rw [land_clear_low_bits (x := r / 16) (m := 8190) (k := 1) (b := 4) (by omega) (by decide) (by decide)]; rfl :
        some (((r / 16 &&& 8190 : Nat) : ℤ)) = some ((2 * ((r / 16) / 2) : Nat) : ℤ))
  have hsub_429 := evalInt_ibin (op := .sub) (ty := ⟨.s, .w16⟩) h428 hm8190_429 (z := (((r / 16) % 2 : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : ((r / 16 : Nat) : ℤ) - ((2 * ((r / 16) / 2) : Nat) : ℤ) = (((r / 16) % 2 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h429 := evalInt_cvt_nat (ss := true) (sw := .w8) (ds := true) (dw := .w16) (ow := .w16) hsub_429 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have h430 := evalInt_mulWide (ty := ⟨.s, .w16⟩) h429 (evalInt_const _ _ 8) (z := ((8 * ((r / 16) % 2) : Nat) : ℤ)) (by
    simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := (((r / 16) % 2 : Nat) : ℤ)) (by omega) (by omega),
      toSigned_w16_nonneg (z := 8) (by omega) (by omega), Option.some.injEq]
    have : (((r / 16) % 2 : Nat) : ℤ) * 8 = ((8 * ((r / 16) % 2) : Nat) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h431_in := evalInt_ibin (op := .add) (ty := ⟨.s, .w32⟩) h427 h430 (z := ((1024 * (r / 32) + 64 * (r % 16) + 8 * ((r / 16) % 2) : Nat) : ℤ)) (by
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
      Option.map_some, Option.some.injEq]; rw [toSigned_w32_nonneg (by omega) (by omega)]; try rw [toSigned_w32_nonneg (by omega) (by omega)]
    have : ((1024 * (r / 32) + 64 * (r % 16) : Nat) : ℤ) + ((8 * ((r / 16) % 2) : Nat) : ℤ) =
        ((1024 * (r / 32) + 64 * (r % 16) + 8 * ((r / 16) % 2) : Nat) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h431 := evalInt_shl (ty := ⟨.b, .w32⟩) h431_in (evalInt_const _ _ 1) (z := ((2048 * (r / 32) + 128 * (r % 16) + 16 * ((r / 16) % 2) : Nat) : ℤ)) (by
    simp only [Fn2.eval, Width.bits, Option.some.injEq, show min (1 : ℤ).toNat 32 = 1 by decide]
    have hmul : ((1024 * (r / 32) + 64 * (r % 16) + 8 * ((r / 16) % 2) : Nat) : ℤ) * 2 ^ 1 =
        ((2048 * (r / 32) + 128 * (r % 16) + 16 * ((r / 16) % 2) : Nat) : ℤ) := by omega
    rw [hmul, Int.emod_eq_of_lt (by omega) (by omega)])
  set A := base / 128 + 16 * (r / 32) + r % 16
  set B := (r / 16) % 2
  have hB : B < 8 := by omega
  have hbase_div : 128 * (base / 128) = base ∧ (base / 128) % 8 = 0 := by rcases hbase with rfl | rfl <;> decide
  have h432 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) _ (.const (base : ℤ))) = some ((128 * A + 16 * B : Nat) : ℤ) :=
    evalInt_ibin h431 (evalInt_const _ _ (base : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w32_nonneg (by omega) (by omega)]; try rw [toSigned_w32_nonneg (by omega) (by omega)]
      have : ((2048 * (r / 32) + 128 * (r % 16) + 16 * B : Nat) : ℤ) + (base : ℤ) =
          ((128 * A + 16 * B : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hs3 := evalInt_shr (ty := ⟨.u, .w32⟩) h432 (evalInt_const _ _ 3) (z := (((128 * A + 16 * B) >>> 3 : Nat) : ℤ)) (by
    simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq,
      show min (3 : ℤ).toNat 32 = 3 by decide]
    rw [Nat.shiftRight_eq_div_pow]
    have : ((128 * A + 16 * B : Nat) : ℤ) / 2 ^ 3 = (((128 * A + 16 * B) / 2 ^ 3 : Nat) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hm112 := evalInt_and_nat (ty := ⟨.b, .w32⟩) (by decide) hs3 (evalInt_const _ _ 112) (by simp [Width.bits]; rw [Nat.shiftRight_eq_div_pow]; omega) (by decide)
  have hA8 : A % 8 = (r % 16) % 8 := by omega
  have h128A : 128 * A = base + 2048 * (r / 32) + 128 * (r % 16) := by omega
  have hxor := evalInt_xor_nat (ty := ⟨.b, .w32⟩) (by decide) hm112 h432
      (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by simp [Width.bits]; rcases hbase with rfl | rfl <;> omega)
  rw [hxor, swiz112_eq A B hB, hA8, h128A]

private def sdVKD32Term (rTerm : SymTerm) : SymTerm :=
  SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 65520)))) ((SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 65520)))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) ((SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 65520))))) (SymTerm.const 12)) (SymTerm.const 7))) (SymTerm.const 248))))) (SymTerm.const 64)) ((SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) ((SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 4))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 15))) (SymTerm.const 8190))))) (SymTerm.const 8))))) (SymTerm.const 128)) (SymTerm.const 0)) (SymTerm.const 16) (SymTerm.const 4294967280)) (SymTerm.const 1)

private def sdVKD64Term (rTerm : SymTerm) : SymTerm :=
  SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 65520)))) ((SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 65520)))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) ((SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 65520))))) (SymTerm.const 12)) (SymTerm.const 7))) (SymTerm.const 248))))) (SymTerm.const 64)) ((SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w16 }) ((SymTerm.app1 (Fn1.cvt true (Width.w8) true (Width.w16) (Width.w16)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 4))) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w16 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 4))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w16 }) ((rTerm)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w16 }) ((rTerm)) (SymTerm.const 12)))) (SymTerm.const 15))) (SymTerm.const 8190))))) (SymTerm.const 8))))) (SymTerm.const 256)) (SymTerm.const 0)) (SymTerm.const 32) (SymTerm.const 4294967264)) (SymTerm.const 1)

private theorem eval_sdVK_d32_d64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {rTerm : SymTerm} {r : Nat}
    (hr : evalInt env M₀ rTerm = some (r : ℤ)) (hr256 : r < 256) :
    evalInt env M₀ (sdVKD32Term rTerm) = some (if (r % 16) % 4 < 2 then 32 else 4294967264) ∧
    evalInt env M₀ (sdVKD64Term rTerm) = some (if (r % 16) % 8 < 4 then 64 else 4294967232) := by
  have h425 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) rTerm (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 12))) = some (r : ℤ) := by
    have hs12 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) rTerm (.const 12)) = some 0 :=
      evalInt_shr hr (evalInt_const _ _ 12) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
        rw [show min (12 : ℤ).toNat 16 = 12 by decide]
        have : (r : ℤ) / 2 ^ 12 = 0 := by omega
        rw [this]; decide)
    exact evalInt_ibin hr hs12 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have hm65520 := (evalInt_and_nat (ty := ⟨.b, .w16⟩) (by decide) h425 (evalInt_const _ _ 65520) (by simp [Width.bits]; omega) (by decide)).trans
    (by rw [land_clear_low_bits (x := r) (m := 65520) (k := 4) (b := 8) (by omega) (by decide) (by decide)]; rfl :
      some (((r &&& 65520 : Nat) : ℤ)) = some ((16 * (r / 16) : Nat) : ℤ))
  have h426 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) rTerm _) = some ((r % 16 : Nat) : ℤ) :=
    evalInt_ibin hr hm65520 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : (r : ℤ) - ((16 * (r / 16) : Nat) : ℤ) = ((r % 16 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hcv_468 := evalInt_cvt_nat (ss := true) (sw := .w8) (ds := true) (dw := .w16) (ow := .w16) h426 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have hs12_468 := evalInt_shr (ty := ⟨.u, .w16⟩) hcv_468 (evalInt_const _ _ 12) (z := 0) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
        rw [show min (12 : ℤ).toNat 16 = 12 by decide]
        have : ((r % 16 : Nat) : ℤ) / 2 ^ 12 = 0 := by omega
        rw [this]; decide)
  have ha7_468 := evalInt_ibin (op := .and) (ty := ⟨.b, .w16⟩) hs12_468 (evalInt_const _ _ 7) (z := 0) (by decide)
  have hadd_468 := evalInt_ibin (op := .add) (ty := ⟨.s, .w16⟩) h426 ha7_468 (z := ((r % 16 : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w16_nonneg (z := ((r % 16 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have h468 := (evalInt_and_nat (ty := ⟨.b, .w16⟩) (by decide) hadd_468 (evalInt_const _ _ 248) (by simp [Width.bits]; omega) (by decide)).trans
    (by rw [land_clear_low_bits (x := r % 16) (m := 248) (k := 3) (b := 4) (by omega) (by decide) (by decide)]; rfl :
      some (((r % 16 &&& 248 : Nat) : ℤ)) = some ((8 * ((r % 16) / 8) : Nat) : ℤ))
  have h428 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) _ (.const 4)) = some ((r / 16 : Nat) : ℤ) :=
    evalInt_shr h425 (evalInt_const _ _ 4) (by
      simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
      rw [show min (4 : ℤ).toNat 16 = 4 by decide]
      have : (r : ℤ) / 2 ^ 4 = ((r / 16 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hs15_429 := evalInt_shr (ty := ⟨.u, .w16⟩) h425 (evalInt_const _ _ 15) (z := 0) (by
        simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
        rw [show min (15 : ℤ).toNat 16 = 15 by decide]
        have : (r : ℤ) / 2 ^ 15 = 0 := by omega
        rw [this]; decide)
  have hadd_429 := evalInt_ibin (op := .add) (ty := ⟨.s, .w16⟩) h428 hs15_429 (z := ((r / 16 : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w16_nonneg (z := ((r / 16 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w16_nonneg (z := 0) (by omega) (by omega), Option.map_some, Option.some.injEq, add_zero]
      exact Int.emod_eq_of_lt (by omega) (by omega))
  have hm8190_429 := (evalInt_and_nat (ty := ⟨.b, .w16⟩) (by decide) hadd_429 (evalInt_const _ _ 8190) (by simp [Width.bits]; omega) (by decide)).trans
      (by rw [land_clear_low_bits (x := r / 16) (m := 8190) (k := 1) (b := 4) (by omega) (by decide) (by decide)]; rfl :
        some (((r / 16 &&& 8190 : Nat) : ℤ)) = some ((2 * ((r / 16) / 2) : Nat) : ℤ))
  have hsub_429 := evalInt_ibin (op := .sub) (ty := ⟨.s, .w16⟩) h428 hm8190_429 (z := (((r / 16) % 2 : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : ((r / 16 : Nat) : ℤ) - ((2 * ((r / 16) / 2) : Nat) : ℤ) = (((r / 16) % 2 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h429 := evalInt_cvt_nat (ss := true) (sw := .w8) (ds := true) (dw := .w16) (ow := .w16) hsub_429 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have h430 := evalInt_mulWide (ty := ⟨.s, .w16⟩) h429 (evalInt_const _ _ 8) (z := ((8 * ((r / 16) % 2) : Nat) : ℤ)) (by
    simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := (((r / 16) % 2 : Nat) : ℤ)) (by omega) (by omega),
      toSigned_w16_nonneg (z := 8) (by omega) (by omega), Option.some.injEq]
    have : (((r / 16) % 2 : Nat) : ℤ) * 8 = ((8 * ((r / 16) % 2) : Nat) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hsub_469 := evalInt_ibin (op := .sub) (ty := ⟨.s, .w16⟩) h426 h468 (z := (((r % 16) % 8 : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w16_nonneg (by omega) (by omega)]; try rw [toSigned_w16_nonneg (by omega) (by omega)]
      have : ((r % 16 : Nat) : ℤ) - ((8 * ((r % 16) / 8) : Nat) : ℤ) = (((r % 16) % 8 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hcv_469 := evalInt_cvt_nat (ss := true) (sw := .w8) (ds := true) (dw := .w16) (ow := .w16) hsub_469 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have hmul_469 := evalInt_mulWide (ty := ⟨.s, .w16⟩) hcv_469 (evalInt_const _ _ 64) (z := ((64 * ((r % 16) % 8) : Nat) : ℤ)) (by
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, toSigned_w16_nonneg (z := (((r % 16) % 8 : Nat) : ℤ)) (by omega) (by omega),
        toSigned_w16_nonneg (z := 64) (by omega) (by omega), Option.some.injEq]
      have : (((r % 16) % 8 : Nat) : ℤ) * 64 = ((64 * ((r % 16) % 8) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have h469 := evalInt_ibin (op := .add) (ty := ⟨.s, .w32⟩) hmul_469 h430 (z := ((64 * ((r % 16) % 8) + 8 * ((r / 16) % 2) : Nat) : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
        Option.map_some, Option.some.injEq]; rw [toSigned_w32_nonneg (by omega) (by omega)]; try rw [toSigned_w32_nonneg (by omega) (by omega)]
      have : ((64 * ((r % 16) % 8) : Nat) : ℤ) + ((8 * ((r / 16) % 2) : Nat) : ℤ) =
          ((64 * ((r % 16) % 8) + 8 * ((r / 16) % 2) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  set r8 := (r % 16) % 8
  set hb := (r / 16) % 2
  have hr8 : r8 < 8 := by omega
  have hhb : hb < 2 := by omega
  constructor
  · unfold sdVKD32Term
    have hd128 : ∀ x < 8, ∀ y < 2, ((64 * x + 8 * y) &&& 128) = if x % 4 < 2 then 0 else 128 := by decide
    have hm128 := (evalInt_and_nat (ty := ⟨.b, .w32⟩) (by decide) h469 (evalInt_const _ _ 128) (by simp [Width.bits]; omega) (by decide)).trans
      (by rw [hd128 r8 hr8 hb hhb]; split_ifs <;> rfl :
        some (((64 * r8 + 8 * hb &&& 128 : Nat) : ℤ)) = some (if r8 % 4 < 2 then 0 else 128))
    have hcmp := evalInt_setp (cmp := .eq) (ty := ⟨.b, .w32⟩) hm128 (evalInt_const _ _ 0) (z := if r8 % 4 < 2 then 1 else 0) (by split_ifs <;> decide)
    have hsel := evalInt_selp hcmp (evalInt_const _ _ 16) (evalInt_const _ _ 4294967280)
    have hsh := evalInt_shl (ty := ⟨.b, .w32⟩) hsel (evalInt_const _ _ 1) (z := if (r % 16) % 4 < 2 then 32 else 4294967264) (by
      have hiff : r8 % 4 < 2 ↔ (r % 16) % 4 < 2 := by omega
      by_cases hc : r8 % 4 < 2
      · rw [if_pos hc, if_pos (hiff.mp hc)]; decide
      · rw [if_neg hc, if_neg (mt hiff.mpr hc)]; decide)
    exact hsh
  · unfold sdVKD64Term
    have hd256 : ∀ x < 8, ∀ y < 2, ((64 * x + 8 * y) &&& 256) = if x < 4 then 0 else 256 := by decide
    have hm256 := (evalInt_and_nat (ty := ⟨.b, .w32⟩) (by decide) h469 (evalInt_const _ _ 256) (by simp [Width.bits]; omega) (by decide)).trans
      (by rw [hd256 r8 hr8 hb hhb]; split_ifs <;> rfl :
        some (((64 * r8 + 8 * hb &&& 256 : Nat) : ℤ)) = some (if r8 < 4 then 0 else 256))
    have hcmp := evalInt_setp (cmp := .eq) (ty := ⟨.b, .w32⟩) hm256 (evalInt_const _ _ 0) (z := if r8 < 4 then 1 else 0) (by split_ifs <;> decide)
    have hsel := evalInt_selp hcmp (evalInt_const _ _ 32) (evalInt_const _ _ 4294967264)
    have hsh := evalInt_shl (ty := ⟨.b, .w32⟩) hsel (evalInt_const _ _ 1) (z := if (r % 16) % 8 < 4 then 64 else 4294967232) (by
      have hiff : r8 < 4 ↔ (r % 16) % 8 < 4 := Iff.rfl
      by_cases hc : r8 < 4
      · rw [if_pos hc, if_pos (hiff.mp hc)]; decide
      · rw [if_neg hc, if_neg (mt hiff.mpr hc)]; decide)
    exact hsh

private def sdSAddrTerm (j : Nat) : SymTerm :=
  match j with
  | 0 => t357
  | 1 => t361
  | 2 => t365
  | 3 => t369
  | _ => t373

private def sdVAddrTerm (j : Nat) : SymTerm :=
  match j with
  | 0 => t467
  | 1 => t485
  | 2 => t495
  | 3 => t501
  | 4 => t507
  | 5 => t513
  | 6 => t519
  | _ => t525

private def sdKAddrTerm (j : Nat) : SymTerm :=
  match j with
  | 0 => t538
  | 1 => t544
  | 2 => t550
  | 3 => t556
  | 4 => t562
  | 5 => t568
  | 6 => t574
  | _ => t580

private theorem sdVK_add_d32 {x r16 h : Nat} (hx_lo : 44032 ≤ x) (hx_hi : x < 109568)
    (hr16 : r16 < 16) (hh : h < 2)
    (hx_eq : x = (x / 128) * 128 + 16 * ((r16 % 8) ^^^ h)) :
    (toSigned .w32 (x : ℤ) + toSigned .w32 (if r16 % 4 < 2 then 32 else 4294967264)) % 4294967296 =
      (((x / 128) * 128 + 16 * ((r16 % 8) ^^^ (2 + h)) : Nat) : ℤ) := by
  have hx_s : toSigned .w32 (x : ℤ) = (x : ℤ) := toSigned_w32_nonneg (by omega) (by omega)
  rw [hx_s]
  have hd : ∀ a < 8, ∀ b < 2,
      (((16 * (a ^^^ b) : Nat) : ℤ) + (if a % 4 < 2 then 32 else -32)) = ((16 * (a ^^^ (2 + b)) : Nat) : ℤ) := by decide
  have hiff : r16 % 4 < 2 ↔ (r16 % 8) % 4 < 2 := by omega
  have hspec := hd (r16 % 8) (by omega) h hh
  have hx16 : ((x / 128) * 128 + 16 * ((r16 % 8) ^^^ (2 + h))) < 4294967296 := by
    have := xor3_lt8 (a := r16 % 8) (b := 2 + h) (by omega) (by omega); omega
  by_cases hc : r16 % 4 < 2
  · have hc' : (r16 % 8) % 4 < 2 := hiff.mp hc
    simp only [hc, ↓reduceIte, show toSigned .w32 32 = 32 by decide]
    simp only [hc', ↓reduceIte] at hspec
    have heq : (x : ℤ) + 32 = (((x / 128) * 128 + 16 * ((r16 % 8) ^^^ (2 + h)) : Nat) : ℤ) := by omega
    rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
  · have hc' : ¬((r16 % 8) % 4 < 2) := fun h' => hc (hiff.mpr h')
    simp only [hc, ↓reduceIte, show toSigned .w32 4294967264 = -32 by decide]
    simp only [hc', ↓reduceIte] at hspec
    have heq : (x : ℤ) + -32 = (((x / 128) * 128 + 16 * ((r16 % 8) ^^^ (2 + h)) : Nat) : ℤ) := by omega
    rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem sdVK_add_d64 {x r16 h : Nat} (hx_lo : 44032 ≤ x) (hx_hi : x < 109568)
    (hr16 : r16 < 16) (hh : h < 4)
    (hx_eq : x = (x / 128) * 128 + 16 * ((r16 % 8) ^^^ h)) :
    (toSigned .w32 (x : ℤ) + toSigned .w32 (if r16 % 8 < 4 then 64 else 4294967232)) % 4294967296 =
      (((x / 128) * 128 + 16 * ((r16 % 8) ^^^ (4 + h)) : Nat) : ℤ) := by
  have hx_s : toSigned .w32 (x : ℤ) = (x : ℤ) := toSigned_w32_nonneg (by omega) (by omega)
  rw [hx_s]
  have hd : ∀ a < 8, ∀ b < 4,
      (((16 * (a ^^^ b) : Nat) : ℤ) + (if a < 4 then 64 else -64)) = ((16 * (a ^^^ (4 + b)) : Nat) : ℤ) := by decide
  have hspec := hd (r16 % 8) (by omega) h hh
  have hx16 : ((x / 128) * 128 + 16 * ((r16 % 8) ^^^ (4 + h))) < 4294967296 := by
    have := xor3_lt8 (a := r16 % 8) (b := 4 + h) (by omega) (by omega); omega
  by_cases hc : r16 % 8 < 4
  · simp only [hc, ↓reduceIte, show toSigned .w32 64 = 64 by decide] at hspec ⊢
    have heq : (x : ℤ) + 64 = (((x / 128) * 128 + 16 * ((r16 % 8) ^^^ (4 + h)) : Nat) : ℤ) := by omega
    rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
  · simp only [hc, ↓reduceIte, show toSigned .w32 4294967232 = -64 by decide] at hspec ⊢
    have heq : (x : ℤ) + -64 = (((x / 128) * 128 + 16 * ((r16 % 8) ^^^ (4 + h)) : Nat) : ℤ) := by omega
    rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_part_eq {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {p c : Nat}
    (hp : env .accessPart = some (.int (p : ℤ))) (hp8 : p < 8) (hc8 : c < 8) :
    evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var .accessPart) (.const (c : ℤ))) =
      some (if p = c then 1 else 0) :=
  evalInt_setp (evalInt_var_int hp) (evalInt_const _ _ (c : ℤ)) (by
    interval_cases p <;> interval_cases c <;> decide)

private theorem eval_rTerm {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {baseT offT : SymTerm} {b o : Nat}
    (hb : evalInt env M₀ baseT = some (b : ℤ)) (ho : evalInt env M₀ offT = some (o : ℤ))
    (hlo : 128 ≤ b + o) (hhi : b + o < 384) :
    evalInt env M₀ (.app1 (.cvt false .w32 false .w16 .w16)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.u, .w32⟩) baseT offT) (.const 4294967168))) =
      some ((b + o - 128 : Nat) : ℤ) := by
  have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) baseT offT) = some ((b + o : Nat) : ℤ) :=
    evalInt_ibin hb ho (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : (b : ℤ) + (o : ℤ) = ((b + o : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ha2 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.u, .w32⟩) baseT offT) (.const 4294967168)) =
      some ((b + o - 128 : Nat) : ℤ) :=
    evalInt_ibin ha1 (evalInt_const _ _ 4294967168) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, toSigned_w32_nonneg (z := ((b + o : Nat) : ℤ)) (by omega) (by omega),
        Option.map_some, Option.some.injEq]
      exact toSigned_w32_sub128 hlo (by omega))
  exact evalInt_cvt ha2 (by
    simp only [Fn1.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, false_and, Option.some.injEq]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)])

private theorem eval_sdS_write_addr {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n q t p s : Nat}
    (tv : TidVals env M₀ t) (cv : ConsIterVals env M₀ n q)
    (hp_ev : env .accessPart = some (.int (p : ℤ)))
    (ht1 : 128 ≤ t) (ht2 : t < 384) (hp : p < 8) (hs : s < 5) :
    evalInt env M₀ (sdSAddrTerm s) = some ((sdSAddr (q % 2) s t p : Nat) : ℤ) := by
  have ht259 : evalInt env M₀ t259 = some ((32 * (t / 32) + 8 : Nat) : ℤ) :=
    evalInt_ibin tv.ht152 (evalInt_const _ _ 8) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : ((32 * (t / 32) : Nat) : ℤ) + 8 = ((32 * (t / 32) + 8 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht292 : evalInt env M₀ t292 = some ((32 * (t / 32) + 16 : Nat) : ℤ) :=
    evalInt_ibin tv.ht152 (evalInt_const _ _ 16) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : ((32 * (t / 32) : Nat) : ℤ) + 16 = ((32 * (t / 32) + 16 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht325 : evalInt env M₀ t325 = some ((32 * (t / 32) + 24 : Nat) : ℤ) :=
    evalInt_ibin tv.ht152 (evalInt_const _ _ 24) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : ((32 * (t / 32) : Nat) : ℤ) + 24 = ((32 * (t / 32) + 24 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  set w := t / 32 - 4
  have er0 : evalInt env M₀ t224 = some ((32 * w + 2 * (t % 4) : Nat) : ℤ) := by
    have h := eval_rTerm tv.ht152 tv.ht223 (by omega) (by omega)
    simpa [t224, show 32 * (t / 32) + 2 * (t % 4) - 128 = 32 * w + 2 * (t % 4) by omega] using h
  have er1 : evalInt env M₀ t243 = some ((32 * w + 2 * (t % 4) + 1 : Nat) : ℤ) := by
    have h := eval_rTerm tv.ht152 tv.ht242 (by omega) (by omega)
    simpa [t243, show 32 * (t / 32) + (2 * (t % 4) + 1) - 128 = 32 * w + 2 * (t % 4) + 1 by omega] using h
  have er2 : evalInt env M₀ t260 = some ((32 * w + 8 + 2 * (t % 4) : Nat) : ℤ) := by
    have h := eval_rTerm ht259 tv.ht223 (by omega) (by omega)
    simpa [t260, show 32 * (t / 32) + 8 + 2 * (t % 4) - 128 = 32 * w + 8 + 2 * (t % 4) by omega] using h
  have er3 : evalInt env M₀ t276 = some ((32 * w + 8 + 2 * (t % 4) + 1 : Nat) : ℤ) := by
    have h := eval_rTerm ht259 tv.ht242 (by omega) (by omega)
    simpa [t276, show 32 * (t / 32) + 8 + (2 * (t % 4) + 1) - 128 = 32 * w + 8 + 2 * (t % 4) + 1 by omega] using h
  have er4 : evalInt env M₀ t293 = some ((32 * w + 16 + 2 * (t % 4) : Nat) : ℤ) := by
    have h := eval_rTerm ht292 tv.ht223 (by omega) (by omega)
    simpa [t293, show 32 * (t / 32) + 16 + 2 * (t % 4) - 128 = 32 * w + 16 + 2 * (t % 4) by omega] using h
  have er5 : evalInt env M₀ t309 = some ((32 * w + 16 + 2 * (t % 4) + 1 : Nat) : ℤ) := by
    have h := eval_rTerm ht292 tv.ht242 (by omega) (by omega)
    simpa [t309, show 32 * (t / 32) + 16 + (2 * (t % 4) + 1) - 128 = 32 * w + 16 + 2 * (t % 4) + 1 by omega] using h
  have er6 : evalInt env M₀ t326 = some ((32 * w + 24 + 2 * (t % 4) : Nat) : ℤ) := by
    have h := eval_rTerm ht325 tv.ht223 (by omega) (by omega)
    simpa [t326, show 32 * (t / 32) + 24 + 2 * (t % 4) - 128 = 32 * w + 24 + 2 * (t % 4) by omega] using h
  have er7 : evalInt env M₀ t341 = some ((32 * w + 24 + 2 * (t % 4) + 1 : Nat) : ℤ) := by
    have h := eval_rTerm ht325 tv.ht242 (by omega) (by omega)
    simpa [t341, show 32 * (t / 32) + 24 + (2 * (t % 4) + 1) - 128 = 32 * w + 24 + 2 * (t % 4) + 1 by omega] using h
  have eb0 := (show evalInt env M₀ t238 = evalInt env M₀ (sdSRowTerm t224) from rfl).trans (eval_sdS_row er0 (by omega) cv.ht48 (by omega))
  have eb1 := (show evalInt env M₀ t257 = evalInt env M₀ (sdSRowTerm t243) from rfl).trans (eval_sdS_row er1 (by omega) cv.ht48 (by omega))
  have eb2 := (show evalInt env M₀ t274 = evalInt env M₀ (sdSRowTerm t260) from rfl).trans (eval_sdS_row er2 (by omega) cv.ht48 (by omega))
  have eb3 := (show evalInt env M₀ t290 = evalInt env M₀ (sdSRowTerm t276) from rfl).trans (eval_sdS_row er3 (by omega) cv.ht48 (by omega))
  have eb4 := (show evalInt env M₀ t307 = evalInt env M₀ (sdSRowTerm t293) from rfl).trans (eval_sdS_row er4 (by omega) cv.ht48 (by omega))
  have eb5 := (show evalInt env M₀ t323 = evalInt env M₀ (sdSRowTerm t309) from rfl).trans (eval_sdS_row er5 (by omega) cv.ht48 (by omega))
  have eb6 := (show evalInt env M₀ t340 = evalInt env M₀ (sdSRowTerm t326) from rfl).trans (eval_sdS_row er6 (by omega) cv.ht48 (by omega))
  have eb7 := (show evalInt env M₀ t355 = evalInt env M₀ (sdSRowTerm t341) from rfl).trans (eval_sdS_row er7 (by omega) cv.ht48 (by omega))
  have ep0 : evalInt env M₀ t222 = some (if p = 0 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 0) (by decide)
  have ep1 : evalInt env M₀ t241 = some (if p = 1 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 1) (by decide)
  have ep2 : evalInt env M₀ t258 = some (if p = 2 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 2) (by decide)
  have ep3 : evalInt env M₀ t275 = some (if p = 3 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 3) (by decide)
  have ep4 : evalInt env M₀ t291 = some (if p = 4 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 4) (by decide)
  have ep5 : evalInt env M₀ t308 = some (if p = 5 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 5) (by decide)
  have ep6 : evalInt env M₀ t324 = some (if p = 6 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 6) (by decide)
  have hmk0 : ∀ {T : SymTerm} {v : Nat}, evalInt env M₀ T = some (v : ℤ) → v < 500000 →
      evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) T t240) = some ((v + 2 * ((t % 32) / 4) : Nat) : ℤ) := fun {T v} hT hv =>
    evalInt_ibin hT tv.ht240 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : (v : ℤ) + ((2 * ((t % 32) / 4) : Nat) : ℤ) = ((v + 2 * ((t % 32) / 4) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hmkC : ∀ {T : SymTerm} {v : Nat} (c : ℤ), evalInt env M₀ T = some (v : ℤ) → v < 500000 → 0 ≤ c → c ≤ 8192 →
      evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.b, .w32⟩) T (.const c)) t240) =
        some ((v + c.toNat + 2 * ((t % 32) / 4) : Nat) : ℤ) := fun {T v} c hT hv hc0 hc => by
    have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) T (.const c)) = some ((v + c.toNat : Nat) : ℤ) :=
      evalInt_ibin hT (evalInt_const _ _ c) (by
        simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
        have : (v : ℤ) + c = ((v + c.toNat : Nat) : ℤ) := by omega
        rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
    exact evalInt_ibin h1 tv.ht240 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : ((v + c.toNat : Nat) : ℤ) + ((2 * ((t % 32) / 4) : Nat) : ℤ) = ((v + c.toNat + 2 * ((t % 32) / 4) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hbd : ∀ {r : Nat}, r < 256 →
      20480 * (q % 2) + 150528 + 10240 * (r / 128) + 1024 * ((r / 16) % 2) +
        128 * (r % 8) + 16 * ((r % 8) ^^^ (2 * ((r / 32) % 4) + (r / 8) % 2)) < 500000 := fun {r} hr => by
    have := xor3_lt8 (a := r % 8) (b := 2 * ((r / 32) % 4) + (r / 8) % 2) (by omega) (by omega); omega
  have hfin : ∀ r s0 : Nat, r = 32 * w + 8 * (p / 2) + 2 * (t % 4) + p % 2 →
      ((20480 * (q % 2) + 150528 + 10240 * (r / 128) + 1024 * ((r / 16) % 2) +
        128 * (r % 8) + 16 * ((r % 8) ^^^ (2 * ((r / 32) % 4) + (r / 8) % 2)) + 2048 * s0 + 2 * ((t % 32) / 4) : Nat) : ℤ) =
      ((sdSAddr (q % 2) s0 t p : Nat) : ℤ) := fun r s0 hr_eq => by
    subst hr_eq; simp only [sdSAddr, w]; omega
  interval_cases s
  · simp only [sdSAddrTerm]; dsimp only [t357, t356]
    interval_cases p <;> simp only [Nat.reduceEqDiff, ↓reduceIte] at ep0 ep1 ep2 ep3 ep4 ep5 ep6
    · rw [evalInt_selp_true ep0 (hmk0 eb0 (hbd (r := 32 * w + 2 * (t % 4)) (by omega)))]; have hrf := hfin (32 * w + 2 * (t % 4)) 0 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_true ep1 (hmk0 eb1 (hbd (r := 32 * w + 2 * (t % 4) + 1) (by omega))))]; have hrf := hfin (32 * w + 2 * (t % 4) + 1) 0 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_true ep2 (hmk0 eb2 (hbd (r := 32 * w + 8 + 2 * (t % 4)) (by omega)))))]; have hrf := hfin (32 * w + 8 + 2 * (t % 4)) 0 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_true ep3 (hmk0 eb3 (hbd (r := 32 * w + 8 + 2 * (t % 4) + 1) (by omega))))))]; have hrf := hfin (32 * w + 8 + 2 * (t % 4) + 1) 0 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_true ep4 (hmk0 eb4 (hbd (r := 32 * w + 16 + 2 * (t % 4)) (by omega)))))))]; have hrf := hfin (32 * w + 16 + 2 * (t % 4)) 0 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_true ep5 (hmk0 eb5 (hbd (r := 32 * w + 16 + 2 * (t % 4) + 1) (by omega))))))))]; have hrf := hfin (32 * w + 16 + 2 * (t % 4) + 1) 0 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_false ep5 (evalInt_selp_true ep6 (hmk0 eb6 (hbd (r := 32 * w + 24 + 2 * (t % 4)) (by omega)))))))))]; have hrf := hfin (32 * w + 24 + 2 * (t % 4)) 0 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_false ep5 (evalInt_selp_false ep6 (hmk0 eb7 (hbd (r := 32 * w + 24 + 2 * (t % 4) + 1) (by omega)))))))))]; have hrf := hfin (32 * w + 24 + 2 * (t % 4) + 1) 0 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
  · simp only [sdSAddrTerm]; dsimp only [t361, t360, t359, t358]
    interval_cases p <;> simp only [Nat.reduceEqDiff, ↓reduceIte] at ep0 ep1 ep2 ep3 ep4 ep5 ep6
    · rw [evalInt_selp_true ep0 (hmkC 2048 eb0 (hbd (r := 32 * w + 2 * (t % 4)) (by omega)) (by omega) (by omega))]; have hrf := hfin (32 * w + 2 * (t % 4)) 1 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_true ep1 (hmkC 2048 eb1 (hbd (r := 32 * w + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega)))]; have hrf := hfin (32 * w + 2 * (t % 4) + 1) 1 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_true ep2 (hmkC 2048 eb2 (hbd (r := 32 * w + 8 + 2 * (t % 4)) (by omega)) (by omega) (by omega))))]; have hrf := hfin (32 * w + 8 + 2 * (t % 4)) 1 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_true ep3 (hmkC 2048 eb3 (hbd (r := 32 * w + 8 + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega)))))]; have hrf := hfin (32 * w + 8 + 2 * (t % 4) + 1) 1 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_true ep4 (hmkC 2048 eb4 (hbd (r := 32 * w + 16 + 2 * (t % 4)) (by omega)) (by omega) (by omega))))))]; have hrf := hfin (32 * w + 16 + 2 * (t % 4)) 1 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_true ep5 (hmkC 2048 eb5 (hbd (r := 32 * w + 16 + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega)))))))]; have hrf := hfin (32 * w + 16 + 2 * (t % 4) + 1) 1 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_false ep5 (evalInt_selp_true ep6 (hmkC 2048 eb6 (hbd (r := 32 * w + 24 + 2 * (t % 4)) (by omega)) (by omega) (by omega))))))))]; have hrf := hfin (32 * w + 24 + 2 * (t % 4)) 1 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_false ep5 (evalInt_selp_false ep6 (hmkC 2048 eb7 (hbd (r := 32 * w + 24 + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega))))))))]; have hrf := hfin (32 * w + 24 + 2 * (t % 4) + 1) 1 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
  · simp only [sdSAddrTerm]; dsimp only [t365, t364, t363, t362]
    interval_cases p <;> simp only [Nat.reduceEqDiff, ↓reduceIte] at ep0 ep1 ep2 ep3 ep4 ep5 ep6
    · rw [evalInt_selp_true ep0 (hmkC 4096 eb0 (hbd (r := 32 * w + 2 * (t % 4)) (by omega)) (by omega) (by omega))]; have hrf := hfin (32 * w + 2 * (t % 4)) 2 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_true ep1 (hmkC 4096 eb1 (hbd (r := 32 * w + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega)))]; have hrf := hfin (32 * w + 2 * (t % 4) + 1) 2 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_true ep2 (hmkC 4096 eb2 (hbd (r := 32 * w + 8 + 2 * (t % 4)) (by omega)) (by omega) (by omega))))]; have hrf := hfin (32 * w + 8 + 2 * (t % 4)) 2 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_true ep3 (hmkC 4096 eb3 (hbd (r := 32 * w + 8 + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega)))))]; have hrf := hfin (32 * w + 8 + 2 * (t % 4) + 1) 2 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_true ep4 (hmkC 4096 eb4 (hbd (r := 32 * w + 16 + 2 * (t % 4)) (by omega)) (by omega) (by omega))))))]; have hrf := hfin (32 * w + 16 + 2 * (t % 4)) 2 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_true ep5 (hmkC 4096 eb5 (hbd (r := 32 * w + 16 + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega)))))))]; have hrf := hfin (32 * w + 16 + 2 * (t % 4) + 1) 2 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_false ep5 (evalInt_selp_true ep6 (hmkC 4096 eb6 (hbd (r := 32 * w + 24 + 2 * (t % 4)) (by omega)) (by omega) (by omega))))))))]; have hrf := hfin (32 * w + 24 + 2 * (t % 4)) 2 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_false ep5 (evalInt_selp_false ep6 (hmkC 4096 eb7 (hbd (r := 32 * w + 24 + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega))))))))]; have hrf := hfin (32 * w + 24 + 2 * (t % 4) + 1) 2 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
  · simp only [sdSAddrTerm]; dsimp only [t369, t368, t367, t366]
    interval_cases p <;> simp only [Nat.reduceEqDiff, ↓reduceIte] at ep0 ep1 ep2 ep3 ep4 ep5 ep6
    · rw [evalInt_selp_true ep0 (hmkC 6144 eb0 (hbd (r := 32 * w + 2 * (t % 4)) (by omega)) (by omega) (by omega))]; have hrf := hfin (32 * w + 2 * (t % 4)) 3 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_true ep1 (hmkC 6144 eb1 (hbd (r := 32 * w + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega)))]; have hrf := hfin (32 * w + 2 * (t % 4) + 1) 3 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_true ep2 (hmkC 6144 eb2 (hbd (r := 32 * w + 8 + 2 * (t % 4)) (by omega)) (by omega) (by omega))))]; have hrf := hfin (32 * w + 8 + 2 * (t % 4)) 3 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_true ep3 (hmkC 6144 eb3 (hbd (r := 32 * w + 8 + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega)))))]; have hrf := hfin (32 * w + 8 + 2 * (t % 4) + 1) 3 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_true ep4 (hmkC 6144 eb4 (hbd (r := 32 * w + 16 + 2 * (t % 4)) (by omega)) (by omega) (by omega))))))]; have hrf := hfin (32 * w + 16 + 2 * (t % 4)) 3 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_true ep5 (hmkC 6144 eb5 (hbd (r := 32 * w + 16 + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega)))))))]; have hrf := hfin (32 * w + 16 + 2 * (t % 4) + 1) 3 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_false ep5 (evalInt_selp_true ep6 (hmkC 6144 eb6 (hbd (r := 32 * w + 24 + 2 * (t % 4)) (by omega)) (by omega) (by omega))))))))]; have hrf := hfin (32 * w + 24 + 2 * (t % 4)) 3 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_false ep5 (evalInt_selp_false ep6 (hmkC 6144 eb7 (hbd (r := 32 * w + 24 + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega))))))))]; have hrf := hfin (32 * w + 24 + 2 * (t % 4) + 1) 3 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
  · simp only [sdSAddrTerm]; dsimp only [t373, t372, t371, t370]
    interval_cases p <;> simp only [Nat.reduceEqDiff, ↓reduceIte] at ep0 ep1 ep2 ep3 ep4 ep5 ep6
    · rw [evalInt_selp_true ep0 (hmkC 8192 eb0 (hbd (r := 32 * w + 2 * (t % 4)) (by omega)) (by omega) (by omega))]; have hrf := hfin (32 * w + 2 * (t % 4)) 4 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_true ep1 (hmkC 8192 eb1 (hbd (r := 32 * w + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega)))]; have hrf := hfin (32 * w + 2 * (t % 4) + 1) 4 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_true ep2 (hmkC 8192 eb2 (hbd (r := 32 * w + 8 + 2 * (t % 4)) (by omega)) (by omega) (by omega))))]; have hrf := hfin (32 * w + 8 + 2 * (t % 4)) 4 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_true ep3 (hmkC 8192 eb3 (hbd (r := 32 * w + 8 + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega)))))]; have hrf := hfin (32 * w + 8 + 2 * (t % 4) + 1) 4 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_true ep4 (hmkC 8192 eb4 (hbd (r := 32 * w + 16 + 2 * (t % 4)) (by omega)) (by omega) (by omega))))))]; have hrf := hfin (32 * w + 16 + 2 * (t % 4)) 4 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_true ep5 (hmkC 8192 eb5 (hbd (r := 32 * w + 16 + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega)))))))]; have hrf := hfin (32 * w + 16 + 2 * (t % 4) + 1) 4 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_false ep5 (evalInt_selp_true ep6 (hmkC 8192 eb6 (hbd (r := 32 * w + 24 + 2 * (t % 4)) (by omega)) (by omega) (by omega))))))))]; have hrf := hfin (32 * w + 24 + 2 * (t % 4)) 4 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)
    · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_false ep5 (evalInt_selp_false ep6 (hmkC 8192 eb7 (hbd (r := 32 * w + 24 + 2 * (t % 4) + 1) (by omega)) (by omega) (by omega))))))))]; have hrf := hfin (32 * w + 24 + 2 * (t % 4) + 1) 4 (by omega); exact congrArg some (by simpa [Nat.reduceMul, Nat.add_assoc] using hrf)

private theorem eval_sdVK_selp {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {base s t p : Nat} {b0 b1 b2 b3 : SymTerm}
    (tv : TidVals env M₀ t) (hp_ev : env .accessPart = some (.int (p : ℤ)))
    (ht1 : 128 ≤ t) (ht2 : t < 384) (hp : p < 8) (hs : s < 8) (hbase : base = 44032 ∨ base = 76800)
    (eb0 : evalInt env M₀ b0 = some ((base + 16384 * (s / 4) + 2048 * (t / 32 - 4) +
      128 * ((32 * (t / 32 - 4) + (t % 32) / 4) % 16) +
      16 * (((32 * (t / 32 - 4) + (t % 32) / 4) % 16 % 8) ^^^ (2 * (s % 4) + (32 * (t / 32 - 4) + (t % 32) / 4) / 16 % 2)) : Nat) : ℤ))
    (eb1 : evalInt env M₀ b1 = some ((base + 16384 * (s / 4) + 2048 * (t / 32 - 4) +
      128 * ((32 * (t / 32 - 4) + 8 + (t % 32) / 4) % 16) +
      16 * (((32 * (t / 32 - 4) + 8 + (t % 32) / 4) % 16 % 8) ^^^ (2 * (s % 4) + (32 * (t / 32 - 4) + 8 + (t % 32) / 4) / 16 % 2)) : Nat) : ℤ))
    (eb2 : evalInt env M₀ b2 = some ((base + 16384 * (s / 4) + 2048 * (t / 32 - 4) +
      128 * ((32 * (t / 32 - 4) + 16 + (t % 32) / 4) % 16) +
      16 * (((32 * (t / 32 - 4) + 16 + (t % 32) / 4) % 16 % 8) ^^^ (2 * (s % 4) + (32 * (t / 32 - 4) + 16 + (t % 32) / 4) / 16 % 2)) : Nat) : ℤ))
    (eb3 : evalInt env M₀ b3 = some ((base + 16384 * (s / 4) + 2048 * (t / 32 - 4) +
      128 * ((32 * (t / 32 - 4) + 24 + (t % 32) / 4) % 16) +
      16 * (((32 * (t / 32 - 4) + 24 + (t % 32) / 4) % 16 % 8) ^^^ (2 * (s % 4) + (32 * (t / 32 - 4) + 24 + (t % 32) / 4) / 16 % 2)) : Nat) : ℤ)) :
    evalInt env M₀ (.app3 .selp t222 (.app2 (.ibin .add ⟨.u, .w32⟩) b0 t434)
      (.app3 .selp t241 (.app2 (.ibin .add ⟨.u, .w32⟩) b0 t435)
        (.app3 .selp t258 (.app2 (.ibin .add ⟨.u, .w32⟩) b1 t434)
          (.app3 .selp t275 (.app2 (.ibin .add ⟨.u, .w32⟩) b1 t435)
            (.app3 .selp t291 (.app2 (.ibin .add ⟨.u, .w32⟩) b2 t434)
              (.app3 .selp t308 (.app2 (.ibin .add ⟨.u, .w32⟩) b2 t435)
                (.app3 .selp t324 (.app2 (.ibin .add ⟨.u, .w32⟩) b3 t434)
                  (.app2 (.ibin .add ⟨.u, .w32⟩) b3 t435)))))))) =
      some ((sdVKAddr base s t p : Nat) : ℤ) := by
  have ep0 : evalInt env M₀ t222 = some (if p = 0 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 0) (by decide)
  have ep1 : evalInt env M₀ t241 = some (if p = 1 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 1) (by decide)
  have ep2 : evalInt env M₀ t258 = some (if p = 2 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 2) (by decide)
  have ep3 : evalInt env M₀ t275 = some (if p = 3 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 3) (by decide)
  have ep4 : evalInt env M₀ t291 = some (if p = 4 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 4) (by decide)
  have ep5 : evalInt env M₀ t308 = some (if p = 5 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 5) (by decide)
  have ep6 : evalInt env M₀ t324 = some (if p = 6 then 1 else 0) := eval_part_eq (M₀ := M₀) hp_ev hp (c := 6) (by decide)
  have hmkLo : ∀ {T : SymTerm} {v : Nat}, evalInt env M₀ T = some (v : ℤ) → v < 200000 →
      evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) T t434) = some ((v + 4 * (t % 4) : Nat) : ℤ) := fun {T v} hT hv =>
    evalInt_ibin hT tv.ht434 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : (v : ℤ) + ((4 * (t % 4) : Nat) : ℤ) = ((v + 4 * (t % 4) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hmkHi : ∀ {T : SymTerm} {v : Nat}, evalInt env M₀ T = some (v : ℤ) → v < 200000 →
      evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) T t435) = some ((v + (4 * (t % 4) + 2) : Nat) : ℤ) := fun {T v} hT hv =>
    evalInt_ibin hT tv.ht435 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : (v : ℤ) + ((4 * (t % 4) + 2 : Nat) : ℤ) = ((v + (4 * (t % 4) + 2) : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hbd : ∀ {r : Nat}, r < 256 →
      base + 16384 * (s / 4) + 2048 * (t / 32 - 4) + 128 * (r % 16) +
        16 * ((r % 16 % 8) ^^^ (2 * (s % 4) + r / 16 % 2)) < 200000 := fun {r} hr => by
    have := xor3_lt8 (a := r % 16 % 8) (b := 2 * (s % 4) + r / 16 % 2) (by omega) (by omega); omega
  interval_cases p <;> simp only [Nat.reduceEqDiff, ↓reduceIte] at ep0 ep1 ep2 ep3 ep4 ep5 ep6
  · rw [evalInt_selp_true ep0 (hmkLo eb0 (hbd (r := 32 * (t / 32 - 4) + (t % 32) / 4) (by omega)))]; simp only [sdVKAddr, Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, Nat.add_zero, Nat.add_assoc]
  · rw [evalInt_selp_false ep0 (evalInt_selp_true ep1 (hmkHi eb0 (hbd (r := 32 * (t / 32 - 4) + (t % 32) / 4) (by omega))))]; simp only [sdVKAddr, Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, Nat.add_zero, Nat.add_assoc]
  · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_true ep2 (hmkLo eb1 (hbd (r := 32 * (t / 32 - 4) + 8 + (t % 32) / 4) (by omega)))))]; simp only [sdVKAddr, Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, Nat.add_zero, Nat.add_assoc]
  · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_true ep3 (hmkHi eb1 (hbd (r := 32 * (t / 32 - 4) + 8 + (t % 32) / 4) (by omega))))))]; simp only [sdVKAddr, Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, Nat.add_zero, Nat.add_assoc]
  · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_true ep4 (hmkLo eb2 (hbd (r := 32 * (t / 32 - 4) + 16 + (t % 32) / 4) (by omega)))))))]; simp only [sdVKAddr, Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, Nat.add_zero, Nat.add_assoc]
  · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_true ep5 (hmkHi eb2 (hbd (r := 32 * (t / 32 - 4) + 16 + (t % 32) / 4) (by omega))))))))]; simp only [sdVKAddr, Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, Nat.add_zero, Nat.add_assoc]
  · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_false ep5 (evalInt_selp_true ep6 (hmkLo eb3 (hbd (r := 32 * (t / 32 - 4) + 24 + (t % 32) / 4) (by omega)))))))))]; simp only [sdVKAddr, Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, Nat.add_zero, Nat.add_assoc]
  · rw [evalInt_selp_false ep0 (evalInt_selp_false ep1 (evalInt_selp_false ep2 (evalInt_selp_false ep3 (evalInt_selp_false ep4 (evalInt_selp_false ep5 (evalInt_selp_false ep6 (hmkHi eb3 (hbd (r := 32 * (t / 32 - 4) + 24 + (t % 32) / 4) (by omega)))))))))]; simp only [sdVKAddr, Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, Nat.add_zero, Nat.add_assoc]

private theorem eval_sdVK_write_addr {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t p s : Nat}
    (tv : TidVals env M₀ t) (hp_ev : env .accessPart = some (.int (p : ℤ)))
    (ht1 : 128 ≤ t) (ht2 : t < 384) (hp : p < 8) (hs : s < 8) :
    evalInt env M₀ (sdVAddrTerm s) = some ((sdVKAddr 44032 s t p : Nat) : ℤ) ∧
    evalInt env M₀ (sdKAddrTerm s) = some ((sdVKAddr 76800 s t p : Nat) : ℤ) := by
  have ht259 : evalInt env M₀ t259 = some ((32 * (t / 32) + 8 : Nat) : ℤ) :=
    evalInt_ibin tv.ht152 (evalInt_const _ _ 8) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : ((32 * (t / 32) : Nat) : ℤ) + 8 = ((32 * (t / 32) + 8 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht292 : evalInt env M₀ t292 = some ((32 * (t / 32) + 16 : Nat) : ℤ) :=
    evalInt_ibin tv.ht152 (evalInt_const _ _ 16) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : ((32 * (t / 32) : Nat) : ℤ) + 16 = ((32 * (t / 32) + 16 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht325 : evalInt env M₀ t325 = some ((32 * (t / 32) + 24 : Nat) : ℤ) :=
    evalInt_ibin tv.ht152 (evalInt_const _ _ 24) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : ((32 * (t / 32) : Nat) : ℤ) + 24 = ((32 * (t / 32) + 24 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  set w := t / 32 - 4
  set l4 := (t % 32) / 4
  have er0 : evalInt env M₀ t424 = some ((32 * w + l4 : Nat) : ℤ) := by
    have h := eval_rTerm tv.ht152 tv.ht239 (by omega) (by omega)
    rwa [show 32 * (t / 32) + t % 32 / 4 - 128 = 32 * w + l4 by omega] at h
  have er1 : evalInt env M₀ t436 = some ((32 * w + 8 + l4 : Nat) : ℤ) := by
    have h := eval_rTerm ht259 tv.ht239 (by omega) (by omega)
    rwa [show 32 * (t / 32) + 8 + t % 32 / 4 - 128 = 32 * w + 8 + l4 by omega] at h
  have er2 : evalInt env M₀ t446 = some ((32 * w + 16 + l4 : Nat) : ℤ) := by
    have h := eval_rTerm ht292 tv.ht239 (by omega) (by omega)
    rwa [show 32 * (t / 32) + 16 + t % 32 / 4 - 128 = 32 * w + 16 + l4 by omega] at h
  have er3 : evalInt env M₀ t456 = some ((32 * w + 24 + l4 : Nat) : ℤ) := by
    have h := eval_rTerm ht325 tv.ht239 (by omega) (by omega)
    rwa [show 32 * (t / 32) + 24 + t % 32 / 4 - 128 = 32 * w + 24 + l4 by omega] at h
  obtain ⟨hd32_0, hd64_0⟩ := eval_sdVK_d32_d64 er0 (by omega)
  obtain ⟨hd32_1, hd64_1⟩ := eval_sdVK_d32_d64 er1 (by omega)
  obtain ⟨hd32_2, hd64_2⟩ := eval_sdVK_d32_d64 er2 (by omega)
  obtain ⟨hd32_3, hd64_3⟩ := eval_sdVK_d32_d64 er3 (by omega)
  have hstep32 : ∀ {base r : Nat} {T D : SymTerm}, (base = 44032 ∨ base = 76800) → r < 256 →
      evalInt env M₀ T = some ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (r / 16 % 2)) : Nat) : ℤ) →
      evalInt env M₀ D = some (if (r % 16) % 4 < 2 then 32 else 4294967264) →
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) T D) =
        some ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (2 + r / 16 % 2)) : Nat) : ℤ) := fun {base r T D} hb hr hT hD =>
    evalInt_ibin hT hD (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
      have hdiv : (base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (r / 16 % 2))) / 128 * 128 =
          base + 2048 * (r / 32) + 128 * (r % 16) := by
        have := xor3_lt8 (a := r % 16 % 8) (b := r / 16 % 2) (by omega) (by omega); rcases hb with rfl | rfl <;> omega
      have h := sdVK_add_d32 (x := base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (r / 16 % 2)))
        (r16 := r % 16) (h := r / 16 % 2) (by omega) (by
          have := xor3_lt8 (a := r % 16 % 8) (b := r / 16 % 2) (by omega) (by omega); rcases hb with rfl | rfl <;> omega)
        (by omega) (by omega) (by omega)
      rw [hdiv] at h; exact h)
  have hstep64 : ∀ {base r h0 : Nat} {T D : SymTerm}, (base = 44032 ∨ base = 76800) → r < 256 → h0 < 2 →
      evalInt env M₀ T = some ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (2 * h0 + r / 16 % 2)) : Nat) : ℤ) →
      evalInt env M₀ D = some (if (r % 16) % 8 < 4 then 64 else 4294967232) →
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) T D) =
        some ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (2 * (2 + h0) + r / 16 % 2)) : Nat) : ℤ) := fun {base r h0 T D} hb hr hh0 hT hD =>
    evalInt_ibin hT hD (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
      have hdiv : (base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (2 * h0 + r / 16 % 2))) / 128 * 128 =
          base + 2048 * (r / 32) + 128 * (r % 16) := by
        have := xor3_lt8 (a := r % 16 % 8) (b := 2 * h0 + r / 16 % 2) (by omega) (by omega); rcases hb with rfl | rfl <;> omega
      have h := sdVK_add_d64 (x := base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (2 * h0 + r / 16 % 2)))
        (r16 := r % 16) (h := 2 * h0 + r / 16 % 2) (by omega) (by
          have := xor3_lt8 (a := r % 16 % 8) (b := 2 * h0 + r / 16 % 2) (by omega) (by omega); rcases hb with rfl | rfl <;> omega)
        (by omega) (by omega) (by omega)
      rw [hdiv] at h
      simpa [show 4 + (2 * h0 + r / 16 % 2) = 2 * (2 + h0) + r / 16 % 2 by omega] using h)
  have hstep32_hi : ∀ {base r : Nat} {T D : SymTerm}, (base = 44032 ∨ base = 76800) → r < 256 →
      evalInt env M₀ T = some ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (4 + r / 16 % 2)) : Nat) : ℤ) →
      evalInt env M₀ D = some (if (r % 16) % 4 < 2 then 32 else 4294967264) →
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) T D) =
        some ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (6 + r / 16 % 2)) : Nat) : ℤ) := fun {base r T D} hb hr hT hD =>
    evalInt_ibin hT hD (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
      have hx_s : toSigned .w32 ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (4 + r / 16 % 2)) : Nat) : ℤ) =
          ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (4 + r / 16 % 2)) : Nat) : ℤ) := by
        have := xor3_lt8 (a := r % 16 % 8) (b := 4 + r / 16 % 2) (by omega) (by omega); exact toSigned_w32_nonneg (by omega) (by rcases hb with rfl | rfl <;> omega)
      rw [hx_s]
      have hd : ∀ a < 8, ∀ b < 2,
          (((16 * (a ^^^ (4 + b)) : Nat) : ℤ) + (if a % 4 < 2 then 32 else -32)) = ((16 * (a ^^^ (6 + b)) : Nat) : ℤ) := by decide
      have hiff : (r % 16) % 4 < 2 ↔ (r % 16 % 8) % 4 < 2 := by omega
      have hspec := hd (r % 16 % 8) (by omega) (r / 16 % 2) (by omega)
      have hx16 := xor3_lt8 (a := r % 16 % 8) (b := 6 + r / 16 % 2) (by omega) (by omega)
      by_cases hc : (r % 16) % 4 < 2
      · have hc' := hiff.mp hc
        simp only [hc, ↓reduceIte, show toSigned .w32 32 = 32 by decide]
        simp only [hc', ↓reduceIte] at hspec
        have heq : ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (4 + r / 16 % 2)) : Nat) : ℤ) + 32 =
            ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (6 + r / 16 % 2)) : Nat) : ℤ) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by rcases hb with rfl | rfl <;> omega)]
      · have hc' : ¬((r % 16 % 8) % 4 < 2) := fun h' => hc (hiff.mpr h')
        simp only [hc, ↓reduceIte, show toSigned .w32 4294967264 = -32 by decide]
        simp only [hc', ↓reduceIte] at hspec
        have heq : ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (4 + r / 16 % 2)) : Nat) : ℤ) + -32 =
            ((base + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ (6 + r / 16 % 2)) : Nat) : ℤ) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by rcases hb with rfl | rfl <;> omega)])
  have hadd16k : ∀ {T : SymTerm} {v : Nat}, evalInt env M₀ T = some (v : ℤ) → v < 200000 →
      evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) T (.const 16384)) = some ((v + 16384 : Nat) : ℤ) := fun {T v} hT hv =>
    evalInt_ibin hT (evalInt_const _ _ 16384) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
      have : (v : ℤ) + 16384 = ((v + 16384 : Nat) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hw0 : (32 * w + l4) / 32 = w := by omega
  have hw1 : (32 * w + 8 + l4) / 32 = w := by omega
  have hw2 : (32 * w + 16 + l4) / 32 = w := by omega
  have hw3 : (32 * w + 24 + l4) / 32 = w := by omega
  -- Evaluate sdV rows (base = 44032) and sdK rows (base = 76800)
  have evV0 := (show evalInt env M₀ t433 = evalInt env M₀ (sdVKRowTerm 44032 t424) from rfl).trans (eval_sdVK_row (Or.inl rfl) er0 (by omega))
  have evV1 := (show evalInt env M₀ t445 = evalInt env M₀ (sdVKRowTerm 44032 t436) from rfl).trans (eval_sdVK_row (Or.inl rfl) er1 (by omega))
  have evV2 := (show evalInt env M₀ t455 = evalInt env M₀ (sdVKRowTerm 44032 t446) from rfl).trans (eval_sdVK_row (Or.inl rfl) er2 (by omega))
  have evV3 := (show evalInt env M₀ t465 = evalInt env M₀ (sdVKRowTerm 44032 t456) from rfl).trans (eval_sdVK_row (Or.inl rfl) er3 (by omega))
  have evK0 := (show evalInt env M₀ t530 = evalInt env M₀ (sdVKRowTerm 76800 t424) from rfl).trans (eval_sdVK_row (Or.inr rfl) er0 (by omega))
  have evK1 := (show evalInt env M₀ t532 = evalInt env M₀ (sdVKRowTerm 76800 t436) from rfl).trans (eval_sdVK_row (Or.inr rfl) er1 (by omega))
  have evK2 := (show evalInt env M₀ t534 = evalInt env M₀ (sdVKRowTerm 76800 t446) from rfl).trans (eval_sdVK_row (Or.inr rfl) er2 (by omega))
  have evK3 := (show evalInt env M₀ t536 = evalInt env M₀ (sdVKRowTerm 76800 t456) from rfl).trans (eval_sdVK_row (Or.inr rfl) er3 (by omega))
  -- s = 1 (+d32)
  have evV1_0 : evalInt env M₀ t471 = _ := hstep32 (Or.inl rfl) (by omega) evV0 (by rwa [show t470 = sdVKD32Term t424 from rfl])
  have evV1_1 : evalInt env M₀ t475 = _ := hstep32 (Or.inl rfl) (by omega) evV1 (by rwa [show t474 = sdVKD32Term t436 from rfl])
  have evV1_2 : evalInt env M₀ t479 = _ := hstep32 (Or.inl rfl) (by omega) evV2 (by rwa [show t478 = sdVKD32Term t446 from rfl])
  have evV1_3 : evalInt env M₀ t483 = _ := hstep32 (Or.inl rfl) (by omega) evV3 (by rwa [show t482 = sdVKD32Term t456 from rfl])
  have evK1_0 : evalInt env M₀ t539 = _ := hstep32 (Or.inr rfl) (by omega) evK0 (by rwa [show t470 = sdVKD32Term t424 from rfl])
  have evK1_1 : evalInt env M₀ t540 = _ := hstep32 (Or.inr rfl) (by omega) evK1 (by rwa [show t474 = sdVKD32Term t436 from rfl])
  have evK1_2 : evalInt env M₀ t541 = _ := hstep32 (Or.inr rfl) (by omega) evK2 (by rwa [show t478 = sdVKD32Term t446 from rfl])
  have evK1_3 : evalInt env M₀ t542 = _ := hstep32 (Or.inr rfl) (by omega) evK3 (by rwa [show t482 = sdVKD32Term t456 from rfl])
  -- s = 2 (+d64)
  have evV2_0 : evalInt env M₀ t487 = _ := hstep64 (r := 32 * w + l4) (h0 := 0) (Or.inl rfl) (by omega) (by omega) (by simpa using evV0) (by rwa [show t486 = sdVKD64Term t424 from rfl])
  have evV2_1 : evalInt env M₀ t489 = _ := hstep64 (r := 32 * w + 8 + l4) (h0 := 0) (Or.inl rfl) (by omega) (by omega) (by simpa using evV1) (by rwa [show t488 = sdVKD64Term t436 from rfl])
  have evV2_2 : evalInt env M₀ t491 = _ := hstep64 (r := 32 * w + 16 + l4) (h0 := 0) (Or.inl rfl) (by omega) (by omega) (by simpa using evV2) (by rwa [show t490 = sdVKD64Term t446 from rfl])
  have evV2_3 : evalInt env M₀ t493 = _ := hstep64 (r := 32 * w + 24 + l4) (h0 := 0) (Or.inl rfl) (by omega) (by omega) (by simpa using evV3) (by rwa [show t492 = sdVKD64Term t456 from rfl])
  have evK2_0 : evalInt env M₀ t545 = _ := hstep64 (r := 32 * w + l4) (h0 := 0) (Or.inr rfl) (by omega) (by omega) (by simpa using evK0) (by rwa [show t486 = sdVKD64Term t424 from rfl])
  have evK2_1 : evalInt env M₀ t546 = _ := hstep64 (r := 32 * w + 8 + l4) (h0 := 0) (Or.inr rfl) (by omega) (by omega) (by simpa using evK1) (by rwa [show t488 = sdVKD64Term t436 from rfl])
  have evK2_2 : evalInt env M₀ t547 = _ := hstep64 (r := 32 * w + 16 + l4) (h0 := 0) (Or.inr rfl) (by omega) (by omega) (by simpa using evK2) (by rwa [show t490 = sdVKD64Term t446 from rfl])
  have evK2_3 : evalInt env M₀ t548 = _ := hstep64 (r := 32 * w + 24 + l4) (h0 := 0) (Or.inr rfl) (by omega) (by omega) (by simpa using evK3) (by rwa [show t492 = sdVKD64Term t456 from rfl])
  -- s = 3 (+d64+d32)
  have evV3_0 : evalInt env M₀ t496 = _ := hstep32_hi (r := 32 * w + l4) (Or.inl rfl) (by omega) (by simpa using evV2_0) (by rwa [show t470 = sdVKD32Term t424 from rfl])
  have evV3_1 : evalInt env M₀ t497 = _ := hstep32_hi (r := 32 * w + 8 + l4) (Or.inl rfl) (by omega) (by simpa using evV2_1) (by rwa [show t474 = sdVKD32Term t436 from rfl])
  have evV3_2 : evalInt env M₀ t498 = _ := hstep32_hi (r := 32 * w + 16 + l4) (Or.inl rfl) (by omega) (by simpa using evV2_2) (by rwa [show t478 = sdVKD32Term t446 from rfl])
  have evV3_3 : evalInt env M₀ t499 = _ := hstep32_hi (r := 32 * w + 24 + l4) (Or.inl rfl) (by omega) (by simpa using evV2_3) (by rwa [show t482 = sdVKD32Term t456 from rfl])
  have evK3_0 : evalInt env M₀ t551 = _ := hstep32_hi (r := 32 * w + l4) (Or.inr rfl) (by omega) (by simpa using evK2_0) (by rwa [show t470 = sdVKD32Term t424 from rfl])
  have evK3_1 : evalInt env M₀ t552 = _ := hstep32_hi (r := 32 * w + 8 + l4) (Or.inr rfl) (by omega) (by simpa using evK2_1) (by rwa [show t474 = sdVKD32Term t436 from rfl])
  have evK3_2 : evalInt env M₀ t553 = _ := hstep32_hi (r := 32 * w + 16 + l4) (Or.inr rfl) (by omega) (by simpa using evK2_2) (by rwa [show t478 = sdVKD32Term t446 from rfl])
  have evK3_3 : evalInt env M₀ t554 = _ := hstep32_hi (r := 32 * w + 24 + l4) (Or.inr rfl) (by omega) (by simpa using evK2_3) (by rwa [show t482 = sdVKD32Term t456 from rfl])
  have hlt200 : ∀ {b r k : Nat}, b ≤ 76800 → r < 256 → k < 8 →
      b + 2048 * (r / 32) + 128 * (r % 16) + 16 * ((r % 16 % 8) ^^^ k) < 200000 := fun {b r k} hb hr hk => by
    have := xor3_lt8 (a := r % 16 % 8) (b := k) (by omega) hk; omega
  interval_cases s
  · constructor
    · simp only [sdVAddrTerm]; dsimp only [t467, t466]
      exact eval_sdVK_selp (s := 0) tv hp_ev ht1 ht2 hp (by omega) (Or.inl rfl)
        (by simpa [hw0, w, l4] using evV0) (by simpa [hw1, w, l4] using evV1) (by simpa [hw2, w, l4] using evV2) (by simpa [hw3, w, l4] using evV3)
    · simp only [sdKAddrTerm]; dsimp only [t538, t537]
      exact eval_sdVK_selp (s := 0) tv hp_ev ht1 ht2 hp (by omega) (Or.inr rfl)
        (by simpa [hw0, w, l4] using evK0) (by simpa [hw1, w, l4] using evK1) (by simpa [hw2, w, l4] using evK2) (by simpa [hw3, w, l4] using evK3)
  · constructor
    · simp only [sdVAddrTerm]; dsimp only [t485, t484]
      exact eval_sdVK_selp (s := 1) tv hp_ev ht1 ht2 hp (by omega) (Or.inl rfl)
        (by simpa [hw0, w, l4] using evV1_0) (by simpa [hw1, w, l4] using evV1_1) (by simpa [hw2, w, l4] using evV1_2) (by simpa [hw3, w, l4] using evV1_3)
    · simp only [sdKAddrTerm]; dsimp only [t544, t543]
      exact eval_sdVK_selp (s := 1) tv hp_ev ht1 ht2 hp (by omega) (Or.inr rfl)
        (by simpa [hw0, w, l4] using evK1_0) (by simpa [hw1, w, l4] using evK1_1) (by simpa [hw2, w, l4] using evK1_2) (by simpa [hw3, w, l4] using evK1_3)
  · constructor
    · simp only [sdVAddrTerm]; dsimp only [t495, t494]
      exact eval_sdVK_selp (s := 2) tv hp_ev ht1 ht2 hp (by omega) (Or.inl rfl)
        (by simpa [hw0, w, l4] using evV2_0) (by simpa [hw1, w, l4] using evV2_1) (by simpa [hw2, w, l4] using evV2_2) (by simpa [hw3, w, l4] using evV2_3)
    · simp only [sdKAddrTerm]; dsimp only [t550, t549]
      exact eval_sdVK_selp (s := 2) tv hp_ev ht1 ht2 hp (by omega) (Or.inr rfl)
        (by simpa [hw0, w, l4] using evK2_0) (by simpa [hw1, w, l4] using evK2_1) (by simpa [hw2, w, l4] using evK2_2) (by simpa [hw3, w, l4] using evK2_3)
  · constructor
    · simp only [sdVAddrTerm]; dsimp only [t501, t500]
      exact eval_sdVK_selp (s := 3) tv hp_ev ht1 ht2 hp (by omega) (Or.inl rfl)
        (by simpa [hw0, w, l4] using evV3_0) (by simpa [hw1, w, l4] using evV3_1) (by simpa [hw2, w, l4] using evV3_2) (by simpa [hw3, w, l4] using evV3_3)
    · simp only [sdKAddrTerm]; dsimp only [t556, t555]
      exact eval_sdVK_selp (s := 3) tv hp_ev ht1 ht2 hp (by omega) (Or.inr rfl)
        (by simpa [hw0, w, l4] using evK3_0) (by simpa [hw1, w, l4] using evK3_1) (by simpa [hw2, w, l4] using evK3_2) (by simpa [hw3, w, l4] using evK3_3)
  · constructor
    · simp only [sdVAddrTerm]; dsimp only [t507, t506]
      exact eval_sdVK_selp (s := 4) tv hp_ev ht1 ht2 hp (by omega) (Or.inl rfl) (by dsimp only [t502]; rw [hadd16k evV0 (hlt200 (b := 44032) (r := 32 * w + l4) (k := (32 * w + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw0, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t503]; rw [hadd16k evV1 (hlt200 (b := 44032) (r := 32 * w + 8 + l4) (k := (32 * w + 8 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw1, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t504]; rw [hadd16k evV2 (hlt200 (b := 44032) (r := 32 * w + 16 + l4) (k := (32 * w + 16 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw2, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t505]; rw [hadd16k evV3 (hlt200 (b := 44032) (r := 32 * w + 24 + l4) (k := (32 * w + 24 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw3, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega)
    · simp only [sdKAddrTerm]; dsimp only [t562, t561]
      exact eval_sdVK_selp (s := 4) tv hp_ev ht1 ht2 hp (by omega) (Or.inr rfl) (by dsimp only [t557]; rw [hadd16k evK0 (hlt200 (b := 76800) (r := 32 * w + l4) (k := (32 * w + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw0, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t558]; rw [hadd16k evK1 (hlt200 (b := 76800) (r := 32 * w + 8 + l4) (k := (32 * w + 8 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw1, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t559]; rw [hadd16k evK2 (hlt200 (b := 76800) (r := 32 * w + 16 + l4) (k := (32 * w + 16 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw2, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t560]; rw [hadd16k evK3 (hlt200 (b := 76800) (r := 32 * w + 24 + l4) (k := (32 * w + 24 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw3, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega)
  · constructor
    · simp only [sdVAddrTerm]; dsimp only [t513, t512]
      exact eval_sdVK_selp (s := 5) tv hp_ev ht1 ht2 hp (by omega) (Or.inl rfl) (by dsimp only [t508]; rw [hadd16k evV1_0 (hlt200 (b := 44032) (r := 32 * w + l4) (k := 2 + (32 * w + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw0, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t509]; rw [hadd16k evV1_1 (hlt200 (b := 44032) (r := 32 * w + 8 + l4) (k := 2 + (32 * w + 8 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw1, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t510]; rw [hadd16k evV1_2 (hlt200 (b := 44032) (r := 32 * w + 16 + l4) (k := 2 + (32 * w + 16 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw2, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t511]; rw [hadd16k evV1_3 (hlt200 (b := 44032) (r := 32 * w + 24 + l4) (k := 2 + (32 * w + 24 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw3, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega)
    · simp only [sdKAddrTerm]; dsimp only [t568, t567]
      exact eval_sdVK_selp (s := 5) tv hp_ev ht1 ht2 hp (by omega) (Or.inr rfl) (by dsimp only [t563]; rw [hadd16k evK1_0 (hlt200 (b := 76800) (r := 32 * w + l4) (k := 2 + (32 * w + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw0, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t564]; rw [hadd16k evK1_1 (hlt200 (b := 76800) (r := 32 * w + 8 + l4) (k := 2 + (32 * w + 8 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw1, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t565]; rw [hadd16k evK1_2 (hlt200 (b := 76800) (r := 32 * w + 16 + l4) (k := 2 + (32 * w + 16 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw2, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t566]; rw [hadd16k evK1_3 (hlt200 (b := 76800) (r := 32 * w + 24 + l4) (k := 2 + (32 * w + 24 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw3, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega)
  · constructor
    · simp only [sdVAddrTerm]; dsimp only [t519, t518]
      exact eval_sdVK_selp (s := 6) tv hp_ev ht1 ht2 hp (by omega) (Or.inl rfl) (by dsimp only [t514]; rw [hadd16k evV2_0 (hlt200 (b := 44032) (r := 32 * w + l4) (k := 2 * (2 + 0) + (32 * w + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw0, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t515]; rw [hadd16k evV2_1 (hlt200 (b := 44032) (r := 32 * w + 8 + l4) (k := 2 * (2 + 0) + (32 * w + 8 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw1, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t516]; rw [hadd16k evV2_2 (hlt200 (b := 44032) (r := 32 * w + 16 + l4) (k := 2 * (2 + 0) + (32 * w + 16 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw2, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t517]; rw [hadd16k evV2_3 (hlt200 (b := 44032) (r := 32 * w + 24 + l4) (k := 2 * (2 + 0) + (32 * w + 24 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw3, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega)
    · simp only [sdKAddrTerm]; dsimp only [t574, t573]
      exact eval_sdVK_selp (s := 6) tv hp_ev ht1 ht2 hp (by omega) (Or.inr rfl) (by dsimp only [t569]; rw [hadd16k evK2_0 (hlt200 (b := 76800) (r := 32 * w + l4) (k := 2 * (2 + 0) + (32 * w + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw0, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t570]; rw [hadd16k evK2_1 (hlt200 (b := 76800) (r := 32 * w + 8 + l4) (k := 2 * (2 + 0) + (32 * w + 8 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw1, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t571]; rw [hadd16k evK2_2 (hlt200 (b := 76800) (r := 32 * w + 16 + l4) (k := 2 * (2 + 0) + (32 * w + 16 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw2, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t572]; rw [hadd16k evK2_3 (hlt200 (b := 76800) (r := 32 * w + 24 + l4) (k := 2 * (2 + 0) + (32 * w + 24 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw3, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega)
  · constructor
    · simp only [sdVAddrTerm]; dsimp only [t525, t524]
      exact eval_sdVK_selp (s := 7) tv hp_ev ht1 ht2 hp (by omega) (Or.inl rfl) (by dsimp only [t520]; rw [hadd16k evV3_0 (hlt200 (b := 44032) (r := 32 * w + l4) (k := 6 + (32 * w + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw0, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t521]; rw [hadd16k evV3_1 (hlt200 (b := 44032) (r := 32 * w + 8 + l4) (k := 6 + (32 * w + 8 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw1, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t522]; rw [hadd16k evV3_2 (hlt200 (b := 44032) (r := 32 * w + 16 + l4) (k := 6 + (32 * w + 16 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw2, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t523]; rw [hadd16k evV3_3 (hlt200 (b := 44032) (r := 32 * w + 24 + l4) (k := 6 + (32 * w + 24 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw3, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega)
    · simp only [sdKAddrTerm]; dsimp only [t580, t579]
      exact eval_sdVK_selp (s := 7) tv hp_ev ht1 ht2 hp (by omega) (Or.inr rfl) (by dsimp only [t575]; rw [hadd16k evK3_0 (hlt200 (b := 76800) (r := 32 * w + l4) (k := 6 + (32 * w + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw0, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t576]; rw [hadd16k evK3_1 (hlt200 (b := 76800) (r := 32 * w + 8 + l4) (k := 6 + (32 * w + 8 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw1, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t577]; rw [hadd16k evK3_2 (hlt200 (b := 76800) (r := 32 * w + 16 + l4) (k := 6 + (32 * w + 16 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw2, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega) (by dsimp only [t578]; rw [hadd16k evK3_3 (hlt200 (b := 76800) (r := 32 * w + 24 + l4) (k := 6 + (32 * w + 24 + l4) / 16 % 2) (by decide) (by omega) (by omega))]; simp only [hw3, w, l4, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.zero_add, Nat.add_zero]; congr 1; omega)

/-! ## 4. Program Membership Helpers on `DLF.threadProg n t` -/

private theorem mem_getElem? {α : Type} {xs : List α} {x : α} (h : x ∈ xs) :
    ∃ (i : Nat), xs[i]? = some x := by
  induction xs with
  | nil => cases h
  | cons a tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := ih htl; exact ⟨i + 1, hi⟩

private theorem prodProg_mem_mbarFullQ_pro {n : Nat} :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? = some (.contrib (mbarObjId 0) 1, 0, DLF.qBase 0 + 30) :=
  mem_getElem? (by simp [DLF.threadProg, DLF.prodProg, DLF.prodPrologue, DLF.optL])

private theorem prodProg_mem_mbarFullO_pro {n : Nat} :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? = some (.contrib (mbarObjId 32) 1, 0, DLF.qBase 0 + 230) :=
  mem_getElem? (by simp [DLF.threadProg, DLF.prodProg, DLF.prodPrologue, DLF.optL])

private theorem prodProg_mem_mbarEmptyQ_loop {n k : Nat} (hk : k < n - 1) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.waitParity (mbarObjId (if k % 2 = 1 then 16 else 24)) (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0),
        (if k % 2 = 1 then (k / 2 : ℤ) else (k / 2 : ℤ) - 1), DLF.qBase (k + 1) + 10) := by
  refine mem_getElem? ?_
  have hn2 : 2 ≤ n := by omega
  simp only [DLF.threadProg, ↓reduceIte, DLF.prodProg, hn2, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, hk, by simp [DLF.prodIter]⟩

private theorem prodProg_mem_mbarFullQ_loop {n k : Nat} (hk : k < n - 1) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.contrib (mbarObjId (if k % 2 = 1 then 0 else 8)) 1,
        (if k % 2 = 1 then ((k / 2 + 1 : Nat) : ℤ) else ((k / 2 : Nat) : ℤ)), DLF.qBase (k + 1) + 30) := by
  refine mem_getElem? ?_
  have hn2 : 2 ≤ n := by omega
  simp only [DLF.threadProg, ↓reduceIte, DLF.prodProg, hn2, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, hk, by simp [DLF.prodIter, DLF.optL]⟩

private theorem prodProg_mem_w1_loopQ {n k u : Nat} (hk : k < n - 1) (hu : u < 3) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.waitRound (warpObjId 0 1), ((16 + 8 * k + (u + 1) : Nat) : ℤ), DLF.qBase (k + 1) + 42 + 20 * u) := by
  refine mem_getElem? ?_
  have hn2 : 2 ≤ n := by omega
  simp only [DLF.threadProg, ↓reduceIte, DLF.prodProg, hn2, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inr ⟨k, hk, ?_⟩
  interval_cases u
  · simp [DLF.prodIter, DLF.symPair, Nat.add_assoc]
  · simp [DLF.prodIter, DLF.symPair, Nat.add_assoc, show (16 + 8 * k + 2 : ℤ) = 16 + 8 * k + 2 by omega]
  · simp [DLF.prodIter, DLF.symPair, Nat.add_assoc, show (16 + 8 * k + 3 : ℤ) = 16 + 8 * k + 3 by omega]

private theorem prodProg_mem_mbarEmptyO_loop {n k : Nat} (hk : k < n - 1) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.waitParity (mbarObjId (if k % 2 = 1 then 48 else 56)) (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0),
        (if k % 2 = 1 then (k / 2 : ℤ) else (k / 2 : ℤ) - 1), DLF.qBase (k + 1) + 210) := by
  refine mem_getElem? ?_
  have hn2 : 2 ≤ n := by omega
  simp only [DLF.threadProg, ↓reduceIte, DLF.prodProg, hn2, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, hk, by simp [DLF.prodIter]⟩

private theorem prodProg_mem_mbarFullO_loop {n k : Nat} (hk : k < n - 1) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.contrib (mbarObjId (if k % 2 = 1 then 32 else 40)) 1,
        (if k % 2 = 1 then ((k / 2 + 1 : Nat) : ℤ) else ((k / 2 : Nat) : ℤ)), DLF.qBase (k + 1) + 230) := by
  refine mem_getElem? ?_
  have hn2 : 2 ≤ n := by omega
  simp only [DLF.threadProg, ↓reduceIte, DLF.prodProg, hn2, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, hk, by simp [DLF.prodIter, DLF.optL]⟩

private theorem prodProg_mem_w1_loopO {n k u : Nat} (hk : k < n - 1) (hu : u < 3) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.waitRound (warpObjId 0 1), ((16 + 8 * k + (u + 5) : Nat) : ℤ), DLF.qBase (k + 1) + 242 + 20 * u) := by
  refine mem_getElem? ?_
  have hn2 : 2 ≤ n := by omega
  simp only [DLF.threadProg, ↓reduceIte, DLF.prodProg, hn2, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inr ⟨k, hk, ?_⟩
  interval_cases u
  · simp [DLF.prodIter, DLF.symPair, Nat.add_assoc]
  · simp [DLF.prodIter, DLF.symPair, Nat.add_assoc]
  · simp [DLF.prodIter, DLF.symPair, Nat.add_assoc]

private theorem threadProg_g2_eq {n t : Nat} (ht1 : 32 ≤ t) (ht2 : t < 64) :
    DLF.threadProg n t = DLF.g2Prog n := by
  unfold DLF.threadProg
  have h0 : ¬(t = 0) := by omega
  have h1 : ¬(t < 32) := by omega
  simp [h0, h1, ht2]

private theorem g2Prog_mem_barW {n t q : Nat} (ht1 : 32 ≤ t) (ht2 : t < 64) (hq : q < n) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (barObjId 9) 1, (q : ℤ), DLF.qBase q + 410)) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (barObjId 10) 1, (q : ℤ), DLF.qBase q + 420)) := by
  rw [threadProg_g2_eq ht1 ht2]
  constructor
  · exact mem_getElem? (by simp only [DLF.g2Prog, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inr ⟨q, hq, by simp [DLF.g2Iter]⟩)
  · exact mem_getElem? (by simp only [DLF.g2Prog, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inr ⟨q, hq, by simp [DLF.g2Iter]⟩)

private theorem g2Prog_mem_barA {n t q : Nat} (ht1 : 32 ≤ t) (ht2 : t < 64) (hq : q < n) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (barObjId 6), (q : ℤ), DLF.qBase q + 1502)) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (barObjId 7), (q : ℤ), DLF.qBase q + 1602)) := by
  rw [threadProg_g2_eq ht1 ht2]
  constructor
  · exact mem_getElem? (by simp only [DLF.g2Prog, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inr ⟨q, hq, by simp [DLF.g2Iter, DLF.symPair, Nat.add_assoc]⟩)
  · exact mem_getElem? (by simp only [DLF.g2Prog, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inr ⟨q, hq, by simp [DLF.g2Iter, DLF.symPair, Nat.add_assoc]⟩)

private theorem threadProg_cons_eq {n t : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) :
    DLF.threadProg n t = DLF.consProg (t / 32) (if t < 256 then 1 else 2) (t % 32 == 0) n := by
  unfold DLF.threadProg
  have h0 : ¬(t = 0) := by omega
  have h1 : ¬(t < 32) := by omega
  have h2 : ¬(t < 64) := by omega
  have h3 : ¬(t < 128) := by omega
  by_cases hwg : t < 256 <;> simp [h0, h1, h2, h3, ht2, hwg]

private theorem consProg_mem_mbarFullQ {n t q : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.waitParity (mbarObjId (if q % 2 = 0 then 0 else 8)) ((q % 4) / 2), ((q / 2 : Nat) : ℤ), DLF.cSlot q 0) := by
  rw [threadProg_cons_eq ht1 ht2]
  exact mem_getElem? (by simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inl (Or.inr ⟨q, hq, by simp [DLF.consIter]⟩))

private theorem consProg_mem_mbarFullO {n t q : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.waitParity (mbarObjId (if q % 2 = 0 then 32 else 40)) ((q % 4) / 2), ((q / 2 : Nat) : ℤ), DLF.cSlot q 27) := by
  rw [threadProg_cons_eq ht1 ht2]
  exact mem_getElem? (by simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inl (Or.inr ⟨q, hq, by simp [DLF.consIter]⟩))

private theorem consProg_mem_bar5 {n t q : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (barObjId 5) 1, (q : ℤ), DLF.cSlot q 77)) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (barObjId 5), (q : ℤ), DLF.cSlot q 77 + 4)) := by
  rw [threadProg_cons_eq ht1 ht2]
  constructor
  · exact mem_getElem? (by simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inl (Or.inr ⟨q, hq, by simp [DLF.consIter, DLF.symPair]⟩))
  · exact mem_getElem? (by simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inl (Or.inr ⟨q, hq, by simp [DLF.consIter, DLF.symPair, Nat.add_assoc]⟩))

private theorem consProg_mem_mbarEmptyO {n t q : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hlead : t % 32 = 0) (hq : q < n) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.contrib (mbarObjId (if q % 2 = 0 then 48 else 56)) 1, ((q / 2 : Nat) : ℤ), DLF.cSlot q 108) := by
  rw [threadProg_cons_eq ht1 ht2]
  exact mem_getElem? (by simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inl (Or.inr ⟨q, hq, by simp [DLF.consIter, DLF.optL, hlead]⟩))

private theorem consProg_mem_barW {n t q : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.waitRound (barObjId (if t < 256 then 9 else 10)), (q : ℤ), DLF.cSlot q 129 + 4) := by
  rw [threadProg_cons_eq ht1 ht2]
  refine mem_getElem? ?_
  simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
  by_cases hwg : t < 256 <;> simp [hwg, DLF.consIter, DLF.symPair, Nat.add_assoc]

private theorem consProg_mem_barA {n t q : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.contrib (barObjId (if t < 256 then 6 else 7)) 1, (q : ℤ), DLF.cSlot q 131) := by
  rw [threadProg_cons_eq ht1 ht2]
  refine mem_getElem? ?_
  simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
  by_cases hwg : t < 256 <;> simp [hwg, DLF.consIter]

private theorem consProg_mem_mbarEmptyQ {n t q : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hlead : t % 32 = 0) (hq : q < n) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.contrib (mbarObjId (if q % 2 = 0 then 16 else 24)) 1, ((q / 2 : Nat) : ℤ), DLF.cSlot q 135) := by
  rw [threadProg_cons_eq ht1 ht2]
  exact mem_getElem? (by simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inl (Or.inr ⟨q, hq, by simp [DLF.consIter, DLF.optL, hlead]⟩))

private theorem wgBatchActs_mem_w2 {w wg q slot0 wOff gOff m j : Nat} (hj : j < m) :
    (.contrib (warpObjId w 2) 1, ((wOff + j : Nat) : ℤ), DLF.cSlot q (slot0 + 3 * j)) ∈ DLF.wgBatchActs w wg q slot0 wOff gOff m ∧
    (.waitRound (warpObjId w 2), ((wOff + j : Nat) : ℤ), DLF.cSlot q (slot0 + 3 * j) + 4) ∈ DLF.wgBatchActs w wg q slot0 wOff gOff m := by
  constructor
  · simp only [DLF.wgBatchActs, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl ⟨j, hj, by simp [DLF.symPair]⟩
  · simp only [DLF.wgBatchActs, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl ⟨j, hj, by simp [DLF.symPair, Nat.add_assoc]⟩

private theorem consProg_mem_w2_b0 {n t q j : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) (hj : j < 8) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + j : Nat) : ℤ), DLF.cSlot q (1 + 3 * j))) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + j : Nat) : ℤ), DLF.cSlot q (1 + 3 * j) + 4)) := by
  rw [threadProg_cons_eq ht1 ht2]
  constructor
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨_, Or.inr (Or.inl rfl), (wgBatchActs_mem_w2 hj).1⟩
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨_, Or.inr (Or.inl rfl), (wgBatchActs_mem_w2 hj).2⟩

private theorem consProg_mem_w2_b1 {n t q j : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) (hj : j < 8) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + 9 + j : Nat) : ℤ), DLF.cSlot q (28 + 3 * j))) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + 9 + j : Nat) : ℤ), DLF.cSlot q (28 + 3 * j) + 4)) := by
  rw [threadProg_cons_eq ht1 ht2]
  constructor
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), (wgBatchActs_mem_w2 hj).1⟩
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), (wgBatchActs_mem_w2 hj).2⟩

private theorem consProg_mem_w2_19 {n t q : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + 19 : Nat) : ℤ), DLF.cSlot q 58)) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + 19 : Nat) : ℤ), DLF.cSlot q 58 + 4)) := by
  rw [threadProg_cons_eq ht1 ht2]
  constructor
  · exact mem_getElem? (by simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inl (Or.inr ⟨q, hq, by simp [DLF.consIter, DLF.symPair]⟩))
  · exact mem_getElem? (by simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inl (Or.inr ⟨q, hq, by simp [DLF.consIter, DLF.symPair, Nat.add_assoc]⟩))

private theorem consProg_mem_w2_b2 {n t q j : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) (hj : j < 5) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + 20 + j : Nat) : ℤ), DLF.cSlot q (60 + 3 * j))) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + 20 + j : Nat) : ℤ), DLF.cSlot q (60 + 3 * j) + 4)) := by
  rw [threadProg_cons_eq ht1 ht2]
  constructor
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), (wgBatchActs_mem_w2 hj).1⟩
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), (wgBatchActs_mem_w2 hj).2⟩

private theorem consProg_mem_w2_b3 {n t q j : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) (hj : j < 8) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + 26 + j : Nat) : ℤ), DLF.cSlot q (79 + 3 * j))) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + 26 + j : Nat) : ℤ), DLF.cSlot q (79 + 3 * j) + 4)) := by
  rw [threadProg_cons_eq ht1 ht2]
  constructor
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))), (wgBatchActs_mem_w2 hj).1⟩
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))), (wgBatchActs_mem_w2 hj).2⟩

private theorem consProg_mem_w2_b4 {n t q j : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) (hj : j < 5) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + 36 + j : Nat) : ℤ), DLF.cSlot q (109 + 3 * j))) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + 36 + j : Nat) : ℤ), DLF.cSlot q (109 + 3 * j) + 4)) := by
  rw [threadProg_cons_eq ht1 ht2]
  constructor
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))), (wgBatchActs_mem_w2 hj).1⟩
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))), (wgBatchActs_mem_w2 hj).2⟩

private theorem consProg_mem_bar1 {n t r : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hr : r < 4) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (barObjId 1) 1, (r : ℤ), 2000 * (n + 2) + 20 * r + 8)) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (barObjId 1), (r : ℤ), 2000 * (n + 2) + 20 * r + 12)) := by
  rw [threadProg_cons_eq ht1 ht2]
  interval_cases r <;> constructor <;>
    exact mem_getElem? (by simp [DLF.consProg, DLF.consEpilogue, DLF.symPair, Nat.add_assoc])

private def w2Batch0 (j : Nat) : SymTerm :=
  match j with
  | 0 => t59
  | 1 => t60
  | 2 => t61
  | 3 => t62
  | 4 => t63
  | 5 => t64
  | 6 => t65
  | _ => t66

private def w2Batch1 (j : Nat) : SymTerm :=
  match j with
  | 0 => t71
  | 1 => t72
  | 2 => t73
  | 3 => t74
  | 4 => t75
  | 5 => t76
  | 6 => t77
  | _ => t78

private def w2Batch2 (j : Nat) : SymTerm :=
  match j with
  | 0 => t82
  | 1 => t83
  | 2 => t84
  | 3 => t85
  | _ => t86

private def w2Batch3 (j : Nat) : SymTerm :=
  match j with
  | 0 => t88
  | 1 => t89
  | 2 => t90
  | 3 => t91
  | 4 => t92
  | 5 => t93
  | 6 => t94
  | _ => t95

private def w2Batch4 (j : Nat) : SymTerm :=
  match j with
  | 0 => t101
  | 1 => t102
  | 2 => t103
  | 3 => t104
  | _ => t105

/-! ## 5. Syntactic Specification & Chunked Verification of All 458 `sharedAccesses` -/

private def consGroupSpec (off : Nat) (wg : Nat) (gStr gLoop gEpi : SymTerm) (a : SharedAccessSummary) : Prop :=
  if off < 16 then
    if off % 2 = 0 then
      -- sK WGMMA1 read
      a.write = false ∧ a.async = true ∧ a.bytes = 8192 ∧ a.parts = 1 ∧
      a.guard = gLoop ∧ a.addr = sKWgmma1Addr (off / 2) ∧ a.iters = [(0, t43)] ∧
      { obj := 0, isContrib := false, num := .const 0 } ∈ a.epoch.syncStarts ∧
      { obj := 6, isContrib := true, num := .const 0 } ∈ a.epoch.syncEnds
    else
      -- sQ WGMMA1 read
      a.write = false ∧ a.async = true ∧ a.bytes = 10240 ∧ a.parts = 1 ∧
      a.guard = gLoop ∧ a.addr = sQWgmma1Addr (off / 2) ∧ a.iters = [(0, t43)] ∧
      { obj := 0, isContrib := false, num := t20, cond := t50 } ∈ a.epoch.syncStarts ∧
      { obj := 40, isContrib := false, num := t135, cond := t52 } ∈ a.epoch.syncStarts ∧
      { obj := 2, isContrib := true, num := w2Batch0 (off / 2), perWarp := true } ∈ a.epoch.syncEnds
  else if off < 26 then
    -- sLSE read
    a.write = false ∧ a.async = false ∧ a.bytes = 8 ∧ a.parts = 1 ∧
    a.guard = gLoop ∧ a.addr = sLSEAddrTerm (off - 16) ∧ a.iters = [(0, t43)] ∧
    { obj := 0, isContrib := false, num := t20, cond := t50 } ∈ a.epoch.syncStarts ∧
    { obj := 40, isContrib := false, num := t135, cond := t52 } ∈ a.epoch.syncStarts ∧
    { obj := 26, isContrib := true, num := .var (.iter 0), proxyFenced := true } ∈ a.epoch.syncEnds
  else if off < 42 then
    if off % 2 = 0 then
      -- sV WGMMA read
      a.write = false ∧ a.async = true ∧ a.bytes = 8192 ∧ a.parts = 1 ∧
      a.guard = gLoop ∧ a.addr = sVWgmmaAddr ((off - 26) / 2) ∧ a.iters = [(0, t43)] ∧
      { obj := 160, isContrib := false, num := .const 0 } ∈ a.epoch.syncStarts ∧
      { obj := 6, isContrib := true, num := .const 0 } ∈ a.epoch.syncEnds
    else
      -- sdO WGMMA1 read
      a.write = false ∧ a.async = true ∧ a.bytes = 10240 ∧ a.parts = 1 ∧
      a.guard = gLoop ∧ a.addr = sdOWgmma1Addr ((off - 26) / 2) ∧ a.iters = [(0, t43)] ∧
      { obj := 160, isContrib := false, num := t20, cond := t69 } ∈ a.epoch.syncStarts ∧
      { obj := 200, isContrib := false, num := t135, cond := t70 } ∈ a.epoch.syncStarts ∧
      { obj := 2, isContrib := true, num := w2Batch1 ((off - 26) / 2), perWarp := true } ∈ a.epoch.syncEnds
  else if off < 52 then
    -- sdPsum read
    a.write = false ∧ a.async = false ∧ a.bytes = 8 ∧ a.parts = 1 ∧
    a.guard = gLoop ∧ a.addr = sdPsumAddrTerm (off - 42) ∧ a.iters = [(0, t43)] ∧
    { obj := 160, isContrib := false, num := t20, cond := t69 } ∈ a.epoch.syncStarts ∧
    { obj := 200, isContrib := false, num := t135, cond := t70 } ∈ a.epoch.syncStarts ∧
    { obj := 26, isContrib := true, num := .var (.iter 0), proxyFenced := true } ∈ a.epoch.syncEnds
  else if off < 57 then
    -- sdS write
    a.write = true ∧ a.async = false ∧ a.bytes = 2 ∧ a.parts = 8 ∧
    a.guard = gLoop ∧ a.addr = sdSAddrTerm (off - 52) ∧ a.iters = [(0, t43)] ∧
    { obj := 0, isContrib := false, num := t20, cond := t50 } ∈ a.epoch.syncStarts ∧
    { obj := 40, isContrib := false, num := t135, cond := t52 } ∈ a.epoch.syncStarts ∧
    { obj := 26, isContrib := true, num := .var (.iter 0), proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 2, isContrib := true, num := t88, perWarp := true, proxyFenced := true } ∈ a.epoch.syncEnds
  else if off < 62 then
    -- sdO WGMMA2 read
    a.write = false ∧ a.async = true ∧ a.bytes = 12288 ∧ a.parts = 1 ∧
    a.guard = gLoop ∧ a.addr = sdOWgmma2Addr (off - 57) ∧ a.iters = [(0, t43)] ∧
    { obj := 160, isContrib := false, num := t20, cond := t69 } ∈ a.epoch.syncStarts ∧
    { obj := 200, isContrib := false, num := t135, cond := t70 } ∈ a.epoch.syncStarts ∧
    { obj := 2, isContrib := true, num := w2Batch2 (off - 57), perWarp := true } ∈ a.epoch.syncEnds
  else if off < 78 then
    if off % 2 = 0 then
      -- sK WGMMA2 read
      a.write = false ∧ a.async = true ∧ a.bytes = 2048 ∧ a.parts = 1 ∧
      a.guard = gLoop ∧ a.addr = sKWgmma2Addr ((off - 62) / 2) ∧ a.iters = [(0, t43)] ∧
      { obj := 0, isContrib := false, num := .const 0 } ∈ a.epoch.syncStarts ∧
      { obj := 6, isContrib := true, num := .const 0 } ∈ a.epoch.syncEnds
    else
      -- sdS WGMMA read
      a.write = false ∧ a.async = true ∧ a.bytes = 10240 ∧ a.parts = 1 ∧
      a.guard = gLoop ∧ a.addr = sdSWgmmaAddr ((off - 62) / 2) ∧ a.iters = [(0, t43)] ∧
      { obj := 26, isContrib := false, num := .var (.iter 0) } ∈ a.epoch.syncStarts ∧
      { obj := 2, isContrib := true, num := w2Batch3 ((off - 62) / 2), perWarp := true } ∈ a.epoch.syncEnds
  else if off < 83 then
    -- sQ WGMMA2 read
    a.write = false ∧ a.async = true ∧ a.bytes = 12288 ∧ a.parts = 1 ∧
    a.guard = gLoop ∧ a.addr = sQWgmma2Addr (off - 78) ∧ a.iters = [(0, t43)] ∧
    { obj := 0, isContrib := false, num := t20, cond := t50 } ∈ a.epoch.syncStarts ∧
    { obj := 40, isContrib := false, num := t135, cond := t52 } ∈ a.epoch.syncStarts ∧
    { obj := 2, isContrib := true, num := w2Batch4 (off - 78), perWarp := true } ∈ a.epoch.syncEnds
  else if off < 93 then
    -- sdQ write
    a.write = true ∧ a.async = false ∧ a.bytes = 16 ∧ a.parts = 1 ∧
    a.guard = gLoop ∧ a.addr = sdQAddrTerm (off - 83) ∧ a.iters = [(0, t43)] ∧
    { obj := if wg = 0 then 46 else 51, isContrib := false, num := .var (.iter 0) } ∈ a.epoch.syncStarts ∧
    { obj := if wg = 0 then 31 else 36, isContrib := true, num := .var (.iter 0), proxyFenced := true } ∈ a.epoch.syncEnds
  else if off < 101 then
    -- sdV write
    a.write = true ∧ a.async = false ∧ a.bytes = 2 ∧ a.parts = 8 ∧
    a.guard = gStr ∧ a.addr = sdVAddrTerm (off - 93) ∧ a.iters = [] ∧
    { obj := 6, isContrib := false, num := .const 0 } ∈ a.epoch.syncStarts ∧
    { obj := 6, isContrib := true, num := .const 1, proxyFenced := true } ∈ a.epoch.syncEnds
  else if off = 101 then
    -- sdV TMA read (grp 4 & 5 only)
    a.write = false ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 2 ∧
    a.guard = gEpi ∧ a.addr = t528 ∧ a.iters = [] ∧
    { obj := 6, isContrib := false, num := .const 1 } ∈ a.epoch.syncStarts
  else if off < 110 then
    -- sdK write
    a.write = true ∧ a.async = false ∧ a.bytes = 2 ∧ a.parts = 8 ∧
    a.guard = gStr ∧ a.addr = sdKAddrTerm (off - 102) ∧ a.iters = [] ∧
    { obj := 6, isContrib := false, num := .const 2 } ∈ a.epoch.syncStarts ∧
    { obj := 6, isContrib := true, num := .const 3, proxyFenced := true } ∈ a.epoch.syncEnds
  else
    -- sdK TMA read (grp 4 & 5 only)
    a.write = false ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 2 ∧
    a.guard = gEpi ∧ a.addr = t581 ∧ a.iters = [] ∧
    { obj := 6, isContrib := false, num := .const 3 } ∈ a.epoch.syncStarts

-- Map index i (18..457) to (base, canonOff ∈ 0..110, wg, gStr, gLoop, gEpi)
-- Note: grp 6 (240..348) and grp 7 (349..457) omit off 101 & 110, so raw off 101..108 maps to canonOff 102..109!
private def consGroupInfo (i : Nat) : Nat × Nat × Nat × SymTerm × SymTerm × SymTerm :=
  if i < 129 then (18, i - 18, 0, t150, t151, t527)
  else if i < 240 then (129, i - 129, 0, t582, t583, t584)
  else if i < 349 then
    let r := i - 240
    (240, if r < 101 then r else r + 1, 1, t586, t587, t586)
  else
    let r := i - 349
    (349, if r < 101 then r else r + 1, 1, t588, t589, t588)

private def AccessSpec (i : Nat) (a : SharedAccessSummary) : Prop :=
  match i with
  | 0 => -- sK pro h=0
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t132 ∧ a.addr = .const 76800 ∧ a.iters = [] ∧
    { obj := 0, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 1 => -- sK pro h=1
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t132 ∧ a.addr = .const 93184 ∧ a.iters = [] ∧
    { obj := 0, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 2 => -- sQ pro h=0
    a.write = true ∧ a.async = true ∧ a.bytes = 10240 ∧ a.parts = 1 ∧
    a.guard = t132 ∧ a.addr = .const 3072 ∧ a.iters = [] ∧
    { obj := 0, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 3 => -- sQ pro h=1
    a.write = true ∧ a.async = true ∧ a.bytes = 10240 ∧ a.parts = 1 ∧
    a.guard = t132 ∧ a.addr = .const 13312 ∧ a.iters = [] ∧
    { obj := 0, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 4 => -- sLSE pro
    a.write = true ∧ a.async = true ∧ a.bytes = 320 ∧ a.parts = 1 ∧
    a.guard = t132 ∧ a.addr = .const 128 ∧ a.iters = [] ∧
    { obj := 0, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 5 => -- sV pro h=0
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t132 ∧ a.addr = .const 44032 ∧ a.iters = [] ∧
    { obj := 160, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 6 => -- sV pro h=1
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t132 ∧ a.addr = .const 60416 ∧ a.iters = [] ∧
    { obj := 160, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 7 => -- sdO pro h=0
    a.write = true ∧ a.async = true ∧ a.bytes = 10240 ∧ a.parts = 1 ∧
    a.guard = t132 ∧ a.addr = .const 109568 ∧ a.iters = [] ∧
    { obj := 160, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 8 => -- sdO pro h=1
    a.write = true ∧ a.async = true ∧ a.bytes = 10240 ∧ a.parts = 1 ∧
    a.guard = t132 ∧ a.addr = .const 119808 ∧ a.iters = [] ∧
    { obj := 160, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 9 => -- sdPsum pro
    a.write = true ∧ a.async = true ∧ a.bytes = 320 ∧ a.parts = 1 ∧
    a.guard = t132 ∧ a.addr = .const 1152 ∧ a.iters = [] ∧
    { obj := 160, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 10 => -- sQ loop h=0
    a.write = true ∧ a.async = true ∧ a.bytes = 10240 ∧ a.parts = 1 ∧
    a.guard = t133 ∧ a.addr = .app2 (.ibin .add ⟨.b, .w32⟩) t134 (.const 3072) ∧ a.iters = [(0, t7)] ∧
    { obj := 80, isContrib := false, num := t135, cond := t13 } ∈ a.epoch.syncStarts ∧
    { obj := 120, isContrib := false, num := t136, cond := t16 } ∈ a.epoch.syncStarts ∧
    { obj := 1, isContrib := false, num := t26, perWarp := true } ∈ a.epoch.syncStarts ∧
    { obj := 0, isContrib := true, num := t21, cond := t19, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 40, isContrib := true, num := t23, cond := t22, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 11 => -- sQ loop h=1
    a.write = true ∧ a.async = true ∧ a.bytes = 10240 ∧ a.parts = 1 ∧
    a.guard = t133 ∧ a.addr = .app2 (.ibin .add ⟨.b, .w32⟩) t134 (.const 13312) ∧ a.iters = [(0, t7)] ∧
    { obj := 80, isContrib := false, num := t135, cond := t13 } ∈ a.epoch.syncStarts ∧
    { obj := 120, isContrib := false, num := t136, cond := t16 } ∈ a.epoch.syncStarts ∧
    { obj := 1, isContrib := false, num := t27, perWarp := true } ∈ a.epoch.syncStarts ∧
    { obj := 0, isContrib := true, num := t21, cond := t19, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 40, isContrib := true, num := t23, cond := t22, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 12 => -- sLSE loop
    a.write = true ∧ a.async = true ∧ a.bytes = 320 ∧ a.parts = 1 ∧
    a.guard = t133 ∧ a.addr = .app2 (.ibin .add ⟨.s, .w32⟩) t137 (.const 128) ∧ a.iters = [(0, t7)] ∧
    { obj := 80, isContrib := false, num := t135, cond := t13 } ∈ a.epoch.syncStarts ∧
    { obj := 120, isContrib := false, num := t136, cond := t16 } ∈ a.epoch.syncStarts ∧
    { obj := 1, isContrib := false, num := t28, perWarp := true } ∈ a.epoch.syncStarts ∧
    { obj := 0, isContrib := true, num := t21, cond := t19, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 40, isContrib := true, num := t23, cond := t22, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 13 => -- sdO loop h=0
    a.write = true ∧ a.async = true ∧ a.bytes = 10240 ∧ a.parts = 1 ∧
    a.guard = t133 ∧ a.addr = .app2 (.ibin .add ⟨.b, .w32⟩) t134 (.const 109568) ∧ a.iters = [(0, t7)] ∧
    { obj := 240, isContrib := false, num := t135, cond := t30 } ∈ a.epoch.syncStarts ∧
    { obj := 280, isContrib := false, num := t136, cond := t31 } ∈ a.epoch.syncStarts ∧
    { obj := 1, isContrib := false, num := t34, perWarp := true } ∈ a.epoch.syncStarts ∧
    { obj := 160, isContrib := true, num := t21, cond := t36, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 200, isContrib := true, num := t23, cond := t37, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 14 => -- sdO loop h=1
    a.write = true ∧ a.async = true ∧ a.bytes = 10240 ∧ a.parts = 1 ∧
    a.guard = t133 ∧ a.addr = .app2 (.ibin .add ⟨.b, .w32⟩) t134 (.const 119808) ∧ a.iters = [(0, t7)] ∧
    { obj := 240, isContrib := false, num := t135, cond := t30 } ∈ a.epoch.syncStarts ∧
    { obj := 280, isContrib := false, num := t136, cond := t31 } ∈ a.epoch.syncStarts ∧
    { obj := 1, isContrib := false, num := t38, perWarp := true } ∈ a.epoch.syncStarts ∧
    { obj := 160, isContrib := true, num := t21, cond := t36, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 200, isContrib := true, num := t23, cond := t37, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 15 => -- sdPsum loop
    a.write = true ∧ a.async = true ∧ a.bytes = 320 ∧ a.parts = 1 ∧
    a.guard = t133 ∧ a.addr = .app2 (.ibin .add ⟨.s, .w32⟩) t137 (.const 1152) ∧ a.iters = [(0, t7)] ∧
    { obj := 240, isContrib := false, num := t135, cond := t30 } ∈ a.epoch.syncStarts ∧
    { obj := 280, isContrib := false, num := t136, cond := t31 } ∈ a.epoch.syncStarts ∧
    { obj := 1, isContrib := false, num := t39, perWarp := true } ∈ a.epoch.syncStarts ∧
    { obj := 160, isContrib := true, num := t21, cond := t36, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 200, isContrib := true, num := t23, cond := t37, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 16 => -- sdQ WG0 cp.reduce.async.bulk read
    a.write = false ∧ a.async = true ∧ a.bytes = 20480 ∧ a.parts = 1 ∧
    a.guard = t140 ∧ a.addr = .const 191488 ∧ a.iters = [(0, t43)] ∧
    { obj := 31, isContrib := false, num := .var (.iter 0) } ∈ a.epoch.syncStarts ∧
    { obj := 46, isContrib := true, num := t141, cond := t142 } ∈ a.epoch.syncEnds
  | 17 => -- sdQ WG1 cp.reduce.async.bulk read
    a.write = false ∧ a.async = true ∧ a.bytes = 20480 ∧ a.parts = 1 ∧
    a.guard = t140 ∧ a.addr = .const 211968 ∧ a.iters = [(0, t43)] ∧
    { obj := 36, isContrib := false, num := .var (.iter 0) } ∈ a.epoch.syncStarts ∧
    { obj := 51, isContrib := true, num := t141, cond := t142 } ∈ a.epoch.syncEnds
  | n =>
    let info := consGroupInfo n
    consGroupSpec info.2.1 info.2.2.1 info.2.2.2.1 info.2.2.2.2.1 info.2.2.2.2.2 a

private def AllSharedSpecN : Nat → List SharedAccessSummary → Prop
  | _, [] => True
  | k, a :: rest => AccessSpec k a ∧ AllSharedSpecN (k + 1) rest

private theorem allSharedSpecN_getElem? {k : Nat} {xs : List SharedAccessSummary}
    (h : AllSharedSpecN k xs) {j : Nat} {a : SharedAccessSummary} (hj : xs[j]? = some a) :
    AccessSpec (k + j) a := by
  induction xs generalizing k j with
  | nil => simp at hj
  | cons x rest ih =>
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; simpa using h.1
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      have := ih h.2 hj
      rwa [show k + 1 + j' = k + (j' + 1) by omega] at this

private theorem allSharedSpecN_append {k : Nat} {xs ys : List SharedAccessSummary}
    (hx : AllSharedSpecN k xs) (hy : AllSharedSpecN (k + xs.length) ys) :
    AllSharedSpecN k (xs ++ ys) := by
  induction xs generalizing k with
  | nil => simpa using hy
  | cons x rest ih =>
    refine ⟨hx.1, ih hx.2 ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy

private theorem mem_anchor_tac {x : SyncAnchorSummary} {xs : List SyncAnchorSummary}
    (h : x ∈ xs) : x ∈ xs := h

private theorem spec_chunk0 :
    AllSharedSpecN 0 ((summary.sharedAccesses.drop 0).take 18) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.head _)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_chunk1 :
    AllSharedSpecN 18 ((summary.sharedAccesses.drop 18).take 56) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_chunk2 :
    AllSharedSpecN 74 ((summary.sharedAccesses.drop 74).take 55) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_chunk3 :
    AllSharedSpecN 129 ((summary.sharedAccesses.drop 129).take 56) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_chunk4 :
    AllSharedSpecN 185 ((summary.sharedAccesses.drop 185).take 55) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_chunk5 :
    AllSharedSpecN 240 ((summary.sharedAccesses.drop 240).take 55) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_chunk6 :
    AllSharedSpecN 295 ((summary.sharedAccesses.drop 295).take 54) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_chunk7 :
    AllSharedSpecN 349 ((summary.sharedAccesses.drop 349).take 55) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_chunk8 :
    AllSharedSpecN 404 ((summary.sharedAccesses.drop 404).take 54) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), List.Mem.tail _ (List.Mem.head _)⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem all_shared_spec : AllSharedSpecN 0 summary.sharedAccesses := by
  have hlen : summary.sharedAccesses.length = 458 := rfl
  have hsplit : ∀ {α : Type} (l : List α) (a b : Nat), a ≤ b →
      (l.drop a).take (b - a) ++ l.drop b = l.drop a := by
    intro α l a b h
    have h1 := List.take_append_drop (b - a) (l.drop a)
    rw [List.drop_drop, Nat.add_sub_cancel' h] at h1
    exact h1
  have h404 : AllSharedSpecN 404 (summary.sharedAccesses.drop 404) := by
    have h := spec_chunk8
    rwa [List.take_of_length_le (by simp [hlen])] at h
  have h349 : AllSharedSpecN 349 (summary.sharedAccesses.drop 349) := by
    rw [← hsplit summary.sharedAccesses 349 404 (by decide)]
    exact allSharedSpecN_append spec_chunk7 (by simpa [hlen] using h404)
  have h295 : AllSharedSpecN 295 (summary.sharedAccesses.drop 295) := by
    rw [← hsplit summary.sharedAccesses 295 349 (by decide)]
    exact allSharedSpecN_append spec_chunk6 (by simpa [hlen] using h349)
  have h240 : AllSharedSpecN 240 (summary.sharedAccesses.drop 240) := by
    rw [← hsplit summary.sharedAccesses 240 295 (by decide)]
    exact allSharedSpecN_append spec_chunk5 (by simpa [hlen] using h295)
  have h185 : AllSharedSpecN 185 (summary.sharedAccesses.drop 185) := by
    rw [← hsplit summary.sharedAccesses 185 240 (by decide)]
    exact allSharedSpecN_append spec_chunk4 (by simpa [hlen] using h240)
  have h129 : AllSharedSpecN 129 (summary.sharedAccesses.drop 129) := by
    rw [← hsplit summary.sharedAccesses 129 185 (by decide)]
    exact allSharedSpecN_append spec_chunk3 (by simpa [hlen] using h185)
  have h74 : AllSharedSpecN 74 (summary.sharedAccesses.drop 74) := by
    rw [← hsplit summary.sharedAccesses 74 129 (by decide)]
    exact allSharedSpecN_append spec_chunk2 (by simpa [hlen] using h129)
  have h18 : AllSharedSpecN 18 (summary.sharedAccesses.drop 18) := by
    rw [← hsplit summary.sharedAccesses 18 74 (by decide)]
    exact allSharedSpecN_append spec_chunk1 (by simpa [hlen] using h74)
  have h0 : AllSharedSpecN 0 (summary.sharedAccesses.drop 0) := by
    rw [← hsplit summary.sharedAccesses 0 18 (by decide)]
    exact allSharedSpecN_append spec_chunk0 (by simpa [hlen] using h18)
  simpa using h0

private theorem accessSpec_of_getElem? {i : Nat} {a : SharedAccessSummary}
    (h : summary.sharedAccesses[i]? = some a) : AccessSpec i a ∧ i < 458 := by
  have hi : i < 458 := by
    have hlt : i < summary.sharedAccesses.length := by
      cases Nat.lt_or_ge i summary.sharedAccesses.length with
      | inl hlt => exact hlt
      | inr hge => rw [List.getElem?_eq_none hge] at h; cases h
    exact hlt
  exact ⟨by simpa using allSharedSpecN_getElem? all_shared_spec h, hi⟩

/-! ## 6. Occurrence Classification (`ClassifyOcc`) & `shared_drf` -/

private def consGroupBase (t : Nat) : Nat :=
  if t < 256 then (if t % 32 = 0 then 18 else 129)
  else (if t % 32 = 0 then 240 else 349)

private theorem allMbarRel_dlf : DrfSummary.allMbarArrivesReleasing DLF.summary = true := by
  simp [DrfSummary.allMbarArrivesReleasing, DLF.summary, DrfSummary.itemsAllMbarArrivesReleasing]

private theorem evalItemsDyn_no_waitRound_mbar (tid : Nat) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) :
    ∀ (items : List SyncItemSummary) (iters : List (Nat × Nat)) (st : DlfSummary.DynEvalState),
      (∀ p ∈ (DlfSummary.evalItemsDyn tid env M₀ iters st items).1, ∀ o, p.1 = .waitRound o → o % 5 ≠ 0) ∧
      (∀ cp ∈ (DlfSummary.evalItemsDyn tid env M₀ iters st items).2.1, ∀ p ∈ cp, ∀ o, p.1 = .waitRound o → o % 5 ≠ 0)
  | [], _, _ => by simp [DlfSummary.evalItemsDyn]
  | item :: rest, iters, st => by
    have hcur : ∀ (a : List (SyncAct × ℤ)) (c : List (List (SyncAct × ℤ))) (st1 : DlfSummary.DynEvalState),
        (∀ p ∈ a, ∀ o, p.1 = .waitRound o → o % 5 ≠ 0) →
        (∀ cp ∈ c, ∀ p ∈ cp, ∀ o, p.1 = .waitRound o → o % 5 ≠ 0) →
        (∀ p ∈ (a ++ (DlfSummary.evalItemsDyn tid env M₀ iters st1 rest).1), ∀ o, p.1 = .waitRound o → o % 5 ≠ 0) ∧
        (∀ cp ∈ (c ++ (DlfSummary.evalItemsDyn tid env M₀ iters st1 rest).2.1), ∀ p ∈ cp, ∀ o, p.1 = .waitRound o → o % 5 ≠ 0) := by
      intro a c st1 ha hc
      have hrest := evalItemsDyn_no_waitRound_mbar tid env M₀ rest iters st1
      exact ⟨fun p hp o ho => by rcases List.mem_append.mp hp with h1 | h2; exact ha p h1 o ho; exact hrest.1 p h2 o ho,
        fun cp hcp p hp o ho => by rcases List.mem_append.mp hcp with h1 | h2; exact hc cp h1 p hp o ho; exact hrest.2 cp h2 p hp o ho⟩
    unfold DlfSummary.evalItemsDyn
    dsimp only
    cases item with
    | op _ _ guard op numTerm =>
      dsimp only
      split_ifs
      · exact hcur [] [] st (fun _ h => by cases h) (fun _ h => by cases h)
      · cases op with
        | barSync id _ =>
          exact hcur _ _ _ (fun p hp o ho => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; cases ho; cases ho; simp [barObjId]) (fun _ h => by cases h)
        | barSyncNum id _ =>
          exact hcur _ _ _ (fun p hp o ho => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; cases ho; cases ho; simp [barObjId]) (fun _ h => by cases h)
        | warpSyncNum objIdx _ =>
          exact hcur _ _ _ (fun p hp o ho => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; cases ho; cases ho; simp [warpObjId]) (fun _ h => by cases h)
        | barArrive _ _ | mbarArrive _ _ _ _ | mbarWaitParity _ _ | wgIssue _ =>
          exact hcur _ _ _ (fun p hp o ho => by simp at hp; rcases hp with rfl; cases ho) (fun _ h => by cases h)
        | mbarExpectTx _ _ | wgCommit _ =>
          exact hcur [] [] _ (fun _ h => by cases h) (fun _ h => by cases h)
        | tmaLoad b bt =>
          exact hcur _ _ _ (fun p hp o ho => by simp at hp; rcases hp with rfl; cases ho)
            (fun cp hcp p hp o ho => by simp at hcp; subst hcp; simp at hp; rcases hp with rfl | rfl <;> cases ho)
        | wgWait w keep =>
          dsimp only
          cases ((st.wgCommits.lookup w).getD [])[keep]? with
          | none => exact hcur [] [] st (fun _ h => by cases h) (fun _ h => by cases h)
          | some m =>
            dsimp only
            split_ifs
            · exact hcur _ _ _ (fun p hp o ho => by simp at hp; rcases hp with rfl; cases ho) (fun _ h => by cases h)
            · exact hcur [] [] st (fun _ h => by cases h) (fun _ h => by cases h)
        | warpCollective _ _ | barSyncAt _ _ | cpIssue _ _ | cpWait _ | tmaLoadAt _ _ _
        | mbarArriveDyn _ _ _ _ | mbarWaitParityDyn _ _ | tmaLoadDyn _ _ _ =>
          exact hcur [] [] st (fun _ h => by cases h) (fun _ h => by cases h)
    | loop depth _ _ guard trips _ body =>
      dsimp only
      split_ifs
      · exact hcur [] [] st (fun _ h => by cases h) (fun _ h => by cases h)
      · have hfold : ∀ (ks : List Nat) (acc : List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) × DlfSummary.DynEvalState),
            (∀ p ∈ acc.1, ∀ o, p.1 = .waitRound o → o % 5 ≠ 0) →
            (∀ cp ∈ acc.2.1, ∀ p ∈ cp, ∀ o, p.1 = .waitRound o → o % 5 ≠ 0) →
            let res := ks.foldl (init := acc) fun (aAcc, cAcc, stAcc) k =>
              let (bA, bC, stNext) := DlfSummary.evalItemsDyn tid env M₀ ((depth, k) :: iters) stAcc body
              (aAcc ++ bA, cAcc ++ bC, stNext)
            (∀ p ∈ res.1, ∀ o, p.1 = .waitRound o → o % 5 ≠ 0) ∧
            (∀ cp ∈ res.2.1, ∀ p ∈ cp, ∀ o, p.1 = .waitRound o → o % 5 ≠ 0) := by
          intro ks
          induction ks with
          | nil => intro acc ha hc; exact ⟨ha, hc⟩
          | cons k ks ih =>
            intro acc ha hc
            have hb := evalItemsDyn_no_waitRound_mbar tid env M₀ body ((depth, k) :: iters) acc.2.2
            exact ih _
              (fun p hp o ho => by rcases List.mem_append.mp hp with h1 | h2; exact ha p h1 o ho; exact hb.1 p h2 o ho)
              (fun cp hcp p hp o ho => by rcases List.mem_append.mp hcp with h1 | h2; exact hc cp h1 p hp o ho; exact hb.2 cp h2 p hp o ho)
        have hf := hfold (List.range ((evalInt (iterListEnv env iters) M₀ trips).getD 0).toNat) ([], [], st)
          (fun _ h => by cases h) (fun _ h => by cases h)
        exact hcur _ _ _ hf.1 hf.2

private theorem no_waitRound_mbar_dlf {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3}
    {w : SyncEv (DLF.summary.numSyncThreads L cid M₀ cuts)} {o : Nat}
    (ho : o % 5 = 0) (hact : (DLF.summary.syncModel L cid M₀ cuts).act w.1 w.2 = some (.waitRound o)) : False := by
  have hmem : ∃ n, (.waitRound o, n) ∈ (DLF.summary.allEvaluatedThreads L cid M₀ cuts)[w.1.1]'w.1.2 := by
    unfold DlfSummary.syncModel SyncModel.act at hact
    rw [List.getElem?_map] at hact
    cases hg : ((DLF.summary.allEvaluatedThreads L cid M₀ cuts)[w.1.1]'w.1.2)[w.2]? with
    | none => rw [hg] at hact; cases hact
    | some p =>
      rw [hg, Option.map_some, Option.some.injEq] at hact
      exact ⟨p.2, by rw [← hact]; exact List.mem_of_getElem? hg⟩
  obtain ⟨n, hn⟩ := hmem
  have hthMem : (DLF.summary.allEvaluatedThreads L cid M₀ cuts)[w.1.1]'w.1.2 ∈
      (DLF.summary.allEvaluatedThreads L cid M₀ cuts).toList := Array.getElem_mem_toList w.1.2
  have hthList : (DLF.summary.allEvaluatedThreads L cid M₀ cuts).toList =
      ((List.range DLF.summary.ntid).map (DLF.summary.evalCtaThread L cid M₀ cuts)).map (·.1.1) ++
      ((List.range DLF.summary.ntid).map (DLF.summary.evalCtaThread L cid M₀ cuts)).flatMap (·.2) := rfl
  rw [hthList] at hthMem
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hthMem
  rcases hthMem with ⟨_, ⟨t, _, rfl⟩, heq⟩ | ⟨_, ⟨t, _, rfl⟩, hcp⟩
  · rw [← heq] at hn
    unfold DlfSummary.evalCtaThread at hn
    simp only [show DLF.summary.dynamicCopyWg = true by rfl, ↓reduceIte] at hn
    cases hfind : DLF.summary.groups.find? (fun g => g.threads.contains t) with
    | none => rw [hfind] at hn; cases hn
    | some g =>
      rw [hfind] at hn
      exact (evalItemsDyn_no_waitRound_mbar t (cutThreadEnv cuts L cid t) M₀ g.items [] {}).1 _ hn o rfl ho
  · unfold DlfSummary.evalCtaThread at hcp
    simp only [show DLF.summary.dynamicCopyWg = true by rfl, ↓reduceIte] at hcp
    cases hfind : DLF.summary.groups.find? (fun g => g.threads.contains t) with
    | none => rw [hfind] at hcp; cases hcp
    | some g =>
      rw [hfind] at hcp
      exact (evalItemsDyn_no_waitRound_mbar t (cutThreadEnv cuts L cid t) M₀ g.items [] {}).2 _ hcp _ hn o rfl ho

private theorem cta_of_waitObj_noncopy {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (DLF.summary.allEvaluatedThreads L cid M₀ cuts).size),
      (DLF.summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = DLF.stripRank (DLF.threadProg n t))
    {e : SyncEv (DLF.summary.numSyncThreads L cid M₀ cuts)} {o : Nat}
    (hw : (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some o) (hnc : o % 5 ≠ 2) :
    e.1.1 < 384 := by
  rcases e with ⟨t, idx⟩
  by_contra hge
  dsimp only at hge
  have hact : (DLF.summary.syncModel L cid M₀ cuts).act t idx =
      ((DLF.threadProg n t.1)[idx]?.map (·.1)) := by
    simp only [DlfSummary.syncModel, SyncModel.act, hths t.1 t.2, DLF.stripRank, List.getElem?_map]
    cases (DLF.threadProg n t.1)[idx]? <;> rfl
  have htp : DLF.threadProg n t.1 = DLF.copyProg (t.1 - 384) := by
    unfold DLF.threadProg
    simp only [show t.1 ≠ 0 by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 64) by omega,
      show ¬(t.1 < 128) by omega, show ¬(t.1 < 256) by omega, show ¬(t.1 < 384) by omega, ↓reduceIte]
  rw [htp] at hact
  unfold DLF.copyProg at hact
  split_ifs at hact <;> (try dsimp only at hact) <;> (try split_ifs at hact) <;> (
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.map_some] at hact
      simp only [SyncModel.waitObj?, SyncModel.actAt, hact, Option.some.injEq] at hw
      rw [← hw] at hnc; simp [copyObjId] at hnc
    | succ k =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some] at hact
        simp only [SyncModel.waitObj?, SyncModel.actAt, hact] at hw; cases hw
      | succ k' =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil, Option.map_none] at hact
        simp only [SyncModel.waitObj?, SyncModel.actAt, hact] at hw; cases hw)

private theorem beforeWhen_of_sameThread_before {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (DLF.summary.allEvaluatedThreads L cid M₀ cuts).size),
      (DLF.summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = DLF.stripRank (DLF.threadProg n t))
    (hNCW : (DLF.summary.syncModel L cid M₀ cuts).NoCircularWait (DLF.summary.syncPlan L cid M₀ cuts))
    {t : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)} {i j : Nat} {p₁ p₂ : DLF.RankedAct}
    (hi : (DLF.threadProg n t.1)[i]? = some p₁) (hj : (DLF.threadProg n t.1)[j]? = some p₂)
    (hb : (DLF.summary.syncModel L cid M₀ cuts).Before (DLF.summary.syncPlan L cid M₀ cuts) (t, i) (t, j)) :
    (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
      (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (t, i) (t, j) := by
  have hlen : ((DLF.summary.syncModel L cid M₀ cuts).prog t).length = (DLF.threadProg n t.1).length := by
    simp [DlfSummary.syncModel, hths t.1 t.2, DLF.stripRank]
  have hi' : i < ((DLF.summary.syncModel L cid M₀ cuts).prog t).length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
  have hj' : j < ((DLF.summary.syncModel L cid M₀ cuts).prog t).length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨rank, hrank⟩ := hNCW
  have hts : (DLF.summary.syncModel L cid M₀ cuts).Axioms (DLF.summary.syncPlan L cid M₀ cuts) (fun e => (rank e : ℤ)) :=
    fun a b hab => Int.ofNat_lt.mpr (hrank a b hab)
  have hij : i < j := by
    by_contra hle
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hji
    · exact absurd (hb _ hts) (lt_irrefl _)
    · have h1 := hb _ hts
      have h2 := SyncModel.before_of_prog_lt (M := DLF.summary.syncModel L cid M₀ cuts)
        (P := DLF.summary.syncPlan L cid M₀ cuts) t hji hi' _ hts
      omega
  exact SyncModel.BeforeWhen.of_prog hij hj'

private theorem beforeWhen_of_contrib_le_mbar {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (DLF.summary.allEvaluatedThreads L cid M₀ cuts).size),
      (DLF.summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = DLF.stripRank (DLF.threadProg n t))
    (hE : (DLF.summary.syncModel L cid M₀ cuts).Exact (DLF.summary.syncPlan L cid M₀ cuts))
    (hW : (DLF.summary.syncModel L cid M₀ cuts).WellNumbered (DLF.summary.syncPlan L cid M₀ cuts))
    {o : Nat} (ho : o % 5 = 0)
    {c w : SyncEv (DLF.summary.numSyncThreads L cid M₀ cuts)}
    (hc : (DLF.summary.syncModel L cid M₀ cuts).contribObj? c = some o)
    (hw : (DLF.summary.syncModel L cid M₀ cuts).waitObj? w = some o)
    (hle : (DLF.summary.syncPlan L cid M₀ cuts).num c ≤ (DLF.summary.syncPlan L cid M₀ cuts).num w) :
    (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
      (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) c w := by
  have hwcta : w.1.1 < 384 := cta_of_waitObj_noncopy hths hw (by omega)
  have hallow : ∀ i', DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts c (w.1, i') :=
    fun _ => ⟨fun _ => hwcta, fun _ o' ho' => by rw [hc, Option.some.injEq] at ho'; subst ho'; exact ⟨by omega, by omega⟩,
      fun _ _ => allMbarRel_dlf⟩
  rcases SyncModel.waitObj?_eq.mp hw with ⟨p, hact⟩ | hact
  · exact SyncModel.BeforeWhen.of_contrib_le_waitParity hE hW hc hact hle hallow
  · exact absurd hact (fun h => no_waitRound_mbar_dlf ho h)

private theorem beforeWhen_of_contrib_le_wait_via_earlier {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (DLF.summary.allEvaluatedThreads L cid M₀ cuts).size),
      (DLF.summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = DLF.stripRank (DLF.threadProg n t))
    (hE : (DLF.summary.syncModel L cid M₀ cuts).Exact (DLF.summary.syncPlan L cid M₀ cuts))
    (hN : (DLF.summary.syncModel L cid M₀ cuts).Enough (DLF.summary.syncPlan L cid M₀ cuts))
    (hG1 : (DLF.summary.syncModel L cid M₀ cuts).NoEarlyArrival (DLF.summary.syncPlan L cid M₀ cuts))
    (hNCW : (DLF.summary.syncModel L cid M₀ cuts).NoCircularWait (DLF.summary.syncPlan L cid M₀ cuts))
    (hW : (DLF.summary.syncModel L cid M₀ cuts).WellNumbered (DLF.summary.syncPlan L cid M₀ cuts))
    {o : Nat} (hnc : o % 5 ≠ 2 ∧ o % 5 ≠ 3)
    {c w : SyncEv (DLF.summary.numSyncThreads L cid M₀ cuts)}
    (hc : (DLF.summary.syncModel L cid M₀ cuts).contribObj? c = some o)
    (hw : (DLF.summary.syncModel L cid M₀ cuts).waitObj? w = some o)
    (hle : (DLF.summary.syncPlan L cid M₀ cuts).num c ≤ (DLF.summary.syncPlan L cid M₀ cuts).num w)
    (hearlier : (DLF.summary.syncPlan L cid M₀ cuts).num c < (DLF.summary.syncPlan L cid M₀ cuts).num w →
      ∃ (i₀ rk₀ : Nat), (DLF.threadProg n w.1.1)[i₀]? = some (SyncAct.waitRound o, (DLF.summary.syncPlan L cid M₀ cuts).num c, rk₀)) :
    (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
      (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) c w := by
  have hwcta : w.1.1 < 384 := cta_of_waitObj_noncopy hths hw hnc.1
  by_cases heq : (DLF.summary.syncPlan L cid M₀ cuts).num c = (DLF.summary.syncPlan L cid M₀ cuts).num w
  · exact SyncModel.BeforeWhen.of_edge (.phase hc hw heq
      ⟨fun _ => hwcta, fun _ o' ho' => by rw [hc, Option.some.injEq] at ho'; subst ho'; exact hnc,
       fun _ _ => allMbarRel_dlf⟩)
  · have hlt : (DLF.summary.syncPlan L cid M₀ cuts).num c < (DLF.summary.syncPlan L cid M₀ cuts).num w := by omega
    obtain ⟨i₀, rk₀, hi₀⟩ := hearlier hlt
    obtain ⟨hw₀, hn₀⟩ := DLF.waitRound_of_getElem? hths (t := w.1) hi₀
    have hact₀ : (DLF.summary.syncModel L cid M₀ cuts).act w.1 i₀ = some (.waitRound o) := by
      simp only [DlfSummary.syncModel, SyncModel.act, hths w.1.1 w.1.2, DLF.stripRank, List.getElem?_map, hi₀]
      rfl
    have hphase : (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
        (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) c (w.1, i₀) :=
      SyncModel.BeforeWhen.of_edge (.phase hc hw₀ hn₀.symm
        ⟨fun _ => hwcta, fun _ o' ho' => by rw [hc, Option.some.injEq] at ho'; subst ho'; exact hnc,
         fun _ _ => allMbarRel_dlf⟩)
    obtain ⟨a, hi0pos, hprevAct, hprevNum⟩ := hW.round w.1 i₀ o hact₀
    have hcprev : (DLF.summary.syncModel L cid M₀ cuts).contribObj? (w.1, i₀ - 1) = some o := by
      simp [SyncModel.contribObj?, SyncModel.actAt, hprevAct]
    have hbefPrev : (DLF.summary.syncModel L cid M₀ cuts).Before (DLF.summary.syncPlan L cid M₀ cuts) (w.1, i₀ - 1) w :=
      SyncModel.Before.of_contrib_le_wait hE hN hG1 hcprev hw (by rw [hprevNum, hn₀]; exact hle)
    obtain ⟨rank, hrank⟩ := hNCW
    have hts : (DLF.summary.syncModel L cid M₀ cuts).Axioms (DLF.summary.syncPlan L cid M₀ cuts) (fun e => (rank e : ℤ)) :=
      fun a b hab => Int.ofNat_lt.mpr (hrank a b hab)
    have hi0Lt : i₀ < ((DLF.summary.syncModel L cid M₀ cuts).prog w.1).length := SyncModel.act_lt hact₀
    have hw2Lt : w.2 < ((DLF.summary.syncModel L cid M₀ cuts).prog w.1).length := by
      rcases SyncModel.waitObj?_eq.mp hw with ⟨_, h⟩ | h <;> exact SyncModel.act_lt h
    have hi0LtW : i₀ < w.2 := by
      by_contra hnot
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hnot) with heqi | hlti
      · have hweq : w = (w.1, i₀) := Prod.ext rfl heqi
        rw [hweq, hn₀] at hlt; exact lt_irrefl _ hlt
      · have h1 := hbefPrev _ hts
        rcases Nat.eq_or_lt_of_le (show w.2 ≤ i₀ - 1 by omega) with heqp | hltp
        · have hweq : w = (w.1, i₀ - 1) := Prod.ext rfl heqp
          rw [hweq] at h1; exact lt_irrefl _ h1
        · have h2 := SyncModel.before_of_prog_lt (M := DLF.summary.syncModel L cid M₀ cuts)
            (P := DLF.summary.syncPlan L cid M₀ cuts) w.1 hltp (by omega) _ hts
          have hweq : (w.1, w.2) = w := rfl
          rw [hweq] at h2; omega
    exact hphase.trans (SyncModel.BeforeWhen.of_prog hi0LtW hw2Lt)

private inductive ClassifyOcc (L : Launch ℝ) (M₀ : Mem ℝ) (cuts : CutVal) (cid : Dim3) (n : Nat)
    (i : Nat) (a : SharedAccessSummary) (t p : Nat) (iters : List (Nat × Nat)) : Prop where
  | qPipeWrite (stage kind step : Nat)
      (hst : stage < 2) (hkind : kind < 3) (hstep : step < n) (hpar : step % 2 = stage)
      (ht : t = 0) (hp : p = 0)
      (hi : i = if step = 0 then (if kind = 0 then 4 else 1 + kind) else (if kind = 0 then 12 else 9 + kind))
      (hwr : a.write = true) (has : a.async = true)
      (hB : a.bytes = if kind = 0 then 320 else 10240)
      (hit : iters = if step = 0 then [] else [(0, step - 1)])
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        addr = if kind = 0 then 128 + 512 * (stage : ℤ)
               else if kind = 1 then 3072 + 20480 * (stage : ℤ)
               else 13312 + 20480 * (stage : ℤ))
      (hEnd : ∃ an ∈ a.epoch.syncEnds, an.proxyFenced = true ∧
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat),
          t0.1 = 0 ∧
          (DLF.threadProg n 0)[idx]? = some (.contrib (mbarObjId (if stage = 0 then 0 else 8)) 1,
            ((step / 2 : Nat) : ℤ), DLF.qBase step + 30) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an (t0, idx))
      (hStartM : 1 ≤ step → ∃ an ∈ a.epoch.syncStarts,
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat),
          t0.1 = 0 ∧
          (DLF.summary.syncModel L cid M₀ cuts).waitObj? (t0, idx) = some (mbarObjId (if stage = 0 then 16 else 24)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num (t0, idx) = ((step / 2 : Nat) : ℤ) - 1 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an (t0, idx))
      (hStartW : 1 ≤ step → ∃ an ∈ a.epoch.syncStarts,
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx rk : Nat),
          t0.1 = 0 ∧
          DLF.qBase step + 40 ≤ rk ∧
          (DLF.threadProg n 0)[idx]? = some (.waitRound (warpObjId 0 1),
            ((16 + 8 * (step - 1) + (if kind = 0 then 3 else kind) : Nat) : ℤ), rk) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an (t0, idx))
  | qPipeRead (stage step : Nat)
      (hst : stage < 2) (hstep : step < n) (hpar : step % 2 = stage)
      (hwr : a.write = false)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        (128 + 512 * (stage : ℤ) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 448 + 512 * (stage : ℤ) ∧ 0 < a.bytes) ∨
        (3072 + 20480 * (stage : ℤ) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 23552 + 20480 * (stage : ℤ) ∧ 0 < a.bytes))
      (hStart : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (mbarObjId (if stage = 0 then 0 else 8)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = ((step / 2 : Nat) : ℤ) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEnd : ∃ an ∈ a.epoch.syncEnds, (a.async = true ∨ an.proxyFenced = true) ∧ ∃ e₁ eM,
        DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
          cuts L cid M₀ t iters an e₁ ∧
        (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
        (DLF.summary.syncModel L cid M₀ cuts).contribObj? eM = some (mbarObjId (if stage = 0 then 16 else 24)) ∧
        (DLF.summary.syncPlan L cid M₀ cuts).num eM = ((step / 2 : Nat) : ℤ))
  | oPipeWrite (stage kind step : Nat)
      (hst : stage < 2) (hkind : kind < 3) (hstep : step < n) (hpar : step % 2 = stage)
      (ht : t = 0) (hp : p = 0)
      (hi : i = if step = 0 then (if kind = 0 then 9 else 6 + kind) else (if kind = 0 then 15 else 12 + kind))
      (hwr : a.write = true) (has : a.async = true)
      (hB : a.bytes = if kind = 0 then 320 else 10240)
      (hit : iters = if step = 0 then [] else [(0, step - 1)])
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        addr = if kind = 0 then 1152 + 512 * (stage : ℤ)
               else if kind = 1 then 109568 + 20480 * (stage : ℤ)
               else 119808 + 20480 * (stage : ℤ))
      (hEnd : ∃ an ∈ a.epoch.syncEnds, an.proxyFenced = true ∧
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat),
          t0.1 = 0 ∧
          (DLF.threadProg n 0)[idx]? = some (.contrib (mbarObjId (if stage = 0 then 32 else 40)) 1,
            ((step / 2 : Nat) : ℤ), DLF.qBase step + 230) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an (t0, idx))
      (hStartM : 1 ≤ step → ∃ an ∈ a.epoch.syncStarts,
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat),
          t0.1 = 0 ∧
          (DLF.summary.syncModel L cid M₀ cuts).waitObj? (t0, idx) = some (mbarObjId (if stage = 0 then 48 else 56)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num (t0, idx) = ((step / 2 : Nat) : ℤ) - 1 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an (t0, idx))
      (hStartW : 1 ≤ step → ∃ an ∈ a.epoch.syncStarts,
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx rk : Nat),
          t0.1 = 0 ∧
          DLF.qBase step + 240 ≤ rk ∧
          (DLF.threadProg n 0)[idx]? = some (.waitRound (warpObjId 0 1),
            ((16 + 8 * (step - 1) + (if kind = 0 then 7 else 4 + kind) : Nat) : ℤ), rk) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an (t0, idx))
  | oPipeRead (stage step : Nat)
      (hst : stage < 2) (hstep : step < n) (hpar : step % 2 = stage)
      (hwr : a.write = false)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        (1152 + 512 * (stage : ℤ) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 1472 + 512 * (stage : ℤ) ∧ 0 < a.bytes) ∨
        (109568 + 20480 * (stage : ℤ) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 130048 + 20480 * (stage : ℤ) ∧ 0 < a.bytes))
      (hStart : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (mbarObjId (if stage = 0 then 32 else 40)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = ((step / 2 : Nat) : ℤ) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEnd : ∃ an ∈ a.epoch.syncEnds, (a.async = true ∨ an.proxyFenced = true) ∧ ∃ e₁ eM,
        DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
          cuts L cid M₀ t iters an e₁ ∧
        (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
        (DLF.summary.syncModel L cid M₀ cuts).contribObj? eM = some (mbarObjId (if stage = 0 then 48 else 56)) ∧
        (DLF.summary.syncPlan L cid M₀ cuts).num eM = ((step / 2 : Nat) : ℤ))
  | sKVWrite (isK h : Nat)
      (hisK : isK < 2) (hh : h < 2) (ht : t = 0) (hp : p = 0) (hit : iters = [])
      (hi : i = if isK = 0 then 5 + h else h)
      (hwr : a.write = true) (has : a.async = true) (hB : a.bytes = 16384)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        addr = (if isK = 0 then 44032 else 76800) + 16384 * (h : ℤ))
      (hEnd : ∃ an ∈ a.epoch.syncEnds, an.proxyFenced = true ∧
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).contribObj? e = some (mbarObjId (if isK = 0 then 32 else 0)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = 0 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
  | sKVRead (isK : Nat)
      (hisK : isK < 2) (hwr : a.write = false) (has : a.async = true)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        (if isK = 0 then 44032 else 76800) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ (if isK = 0 then 76800 else 109568) ∧ 0 < a.bytes)
      (hStart : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (mbarObjId (if isK = 0 then 32 else 0)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = 0 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEndB1 : ∃ an ∈ a.epoch.syncEnds,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).contribObj? e = some (barObjId 1) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = 0 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
  | sdKVWrite (isK s : Nat)
      (hisK : isK < 2) (hs : s < 8) (ht_lo : 128 ≤ t) (ht_hi : t < 384) (hp : p < 8) (hit : iters = [])
      (hi : i = consGroupBase t + (if isK = 0 then 93 + s else (if t < 256 then 102 + s else 101 + s)))
      (hwr : a.write = true) (has : a.async = false) (hB : a.bytes = 2)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        addr = (sdVKAddr (if isK = 0 then 44032 else 76800) s t p : ℤ))
      (hStartB1 : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, e.1.1 = t ∧ (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (barObjId 1) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = (if isK = 0 then 0 else 2) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEndB1 : ∃ an ∈ a.epoch.syncEnds, an.proxyFenced = true ∧
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).contribObj? e = some (barObjId 1) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = (if isK = 0 then 1 else 3) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
  | sdKVRead (isK : Nat)
      (hisK : isK < 2) (hwr : a.write = false) (has : a.async = true) (hB : a.bytes = 16384)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        (if isK = 0 then 44032 else 76800) ≤ addr ∧ addr + 16384 ≤ (if isK = 0 then 76800 else 109568))
      (hStartB1 : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (128 ≤ e.1.1 ∧ e.1.1 < 384) ∧ (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (barObjId 1) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = (if isK = 0 then 1 else 3) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
  | sdSWrite (stage s step : Nat)
      (hst : stage < 2) (hs : s < 5) (hstep : step < n) (hpar : step % 2 = stage)
      (ht_lo : 128 ≤ t) (ht_hi : t < 384) (hp : p < 8) (hit : iters = [(0, step)])
      (hi : i = consGroupBase t + 52 + s)
      (hwr : a.write = true) (has : a.async = false) (hB : a.bytes = 2)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        addr = (sdSAddr stage s t p : ℤ))
      (hStartQ : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (mbarObjId (if stage = 0 then 0 else 8)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = ((step / 2 : Nat) : ℤ) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEndB5 : ∃ an ∈ a.epoch.syncEnds, an.proxyFenced = true ∧
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).contribObj? e = some (barObjId 5) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = (step : ℤ) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEndQ : ∃ an ∈ a.epoch.syncEnds, an.proxyFenced = true ∧ ∃ e₁ eM,
        DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
          cuts L cid M₀ t iters an e₁ ∧
        (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
        (DLF.summary.syncModel L cid M₀ cuts).contribObj? eM = some (mbarObjId (if stage = 0 then 16 else 24)) ∧
        (DLF.summary.syncPlan L cid M₀ cuts).num eM = ((step / 2 : Nat) : ℤ))
  | sdSRead (stage step : Nat)
      (hst : stage < 2) (hstep : step < n) (hpar : step % 2 = stage)
      (hwr : a.write = false) (has : a.async = true) (hB : a.bytes = 10240)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        150528 + 20480 * (stage : ℤ) ≤ addr ∧ addr + 10240 ≤ 171008 + 20480 * (stage : ℤ))
      (hStartB5 : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (128 ≤ e.1.1 ∧ e.1.1 < 384) ∧ (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (barObjId 5) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = (step : ℤ) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEndQ : ∃ an ∈ a.epoch.syncEnds, ∃ e₁ eM,
        DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
          cuts L cid M₀ t iters an e₁ ∧
        (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
        (DLF.summary.syncModel L cid M₀ cuts).contribObj? eM = some (mbarObjId (if stage = 0 then 16 else 24)) ∧
        (DLF.summary.syncPlan L cid M₀ cuts).num eM = ((step / 2 : Nat) : ℤ))
  | sdQWrite (wg s step : Nat)
      (hwg : wg < 2) (hs : s < 10) (hstep : step < n)
      (ht_lo : 128 + 128 * wg ≤ t) (ht_hi : t < 256 + 128 * wg) (hp : p = 0) (hit : iters = [(0, step)])
      (hi : i = consGroupBase t + 83 + s)
      (hwr : a.write = true) (has : a.async = false) (hB : a.bytes = 16)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        addr = ((191488 + 20480 * wg + 2048 * s + 16 * ((t - 128) % 128) : Nat) : ℤ))
      (hStartW : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, e.1.1 = t ∧ (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (barObjId (if wg = 0 then 9 else 10)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = (step : ℤ) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEndA : ∃ an ∈ a.epoch.syncEnds, an.proxyFenced = true ∧
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).contribObj? e = some (barObjId (if wg = 0 then 6 else 7)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = (step : ℤ) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
  | sdQRead (wg step : Nat)
      (hwg : wg < 2) (hstep : step < n)
      (hwr : a.write = false) (has : a.async = true) (hB : a.bytes = 20480)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        addr = 191488 + 20480 * (wg : ℤ))
      (hStartA : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (32 ≤ e.1.1 ∧ e.1.1 < 64) ∧ (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (barObjId (if wg = 0 then 6 else 7)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = (step : ℤ) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEndW : step + 1 < n → ∃ an ∈ a.epoch.syncEnds,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).contribObj? e = some (barObjId (if wg = 0 then 9 else 10)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = ((step + 1 : Nat) : ℤ) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)

private theorem classify_occ {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {z0 z3 : ℤ} {n : Nat}
    (hz0_lo : 1 ≤ z0) (hz0_hi : z0 < 2 ^ 31)
    (hp0 : ∀ t, cutThreadEnv cuts L cid t (.param 0 .w32) = some (.int z0))
    (htid : ∀ t, cutThreadEnv cuts L cid t .tid = some (.int (t : ℤ)))
    (ht3_0 : evalInt (cutThreadEnv cuts L cid 0) M₀ DLF.t3 = some z3)
    (hz3_lo : 0 ≤ z3) (hz3_hi : z3 < 2 ^ 32)
    (hz3_s_lo : -26843546 ≤ ({ basic := Basic.s, width := Width.w32 } : ITy).read z3)
    (hz3_s_hi : ({ basic := Basic.s, width := Width.w32 } : ITy).read z3 ≤ 26843547)
    (hn_eq : n = (if ({ basic := Basic.s, width := Width.w32 } : ITy).read z3 < 1 then 0
      else (({ basic := Basic.s, width := Width.w32 } : ITy).read z3).toNat))
    (hn1 : 1 ≤ n) (hn_hi : n ≤ 26843547)
    (hsz : (DLF.summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + DLF.numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (DLF.summary.allEvaluatedThreads L cid M₀ cuts).size),
      (DLF.summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = DLF.stripRank (DLF.threadProg n t))
    (hNCW : (DLF.summary.syncModel L cid M₀ cuts).NoCircularWait (DLF.summary.syncPlan L cid M₀ cuts))
    {i : Nat} {a : SharedAccessSummary} (hget : summary.sharedAccesses[i]? = some a)
    {t p : Nat} {iters : List (Nat × Nat)}
    (hocc : summary.ActiveSharedOcc L cid M₀ cuts a t p iters) :
    ClassifyOcc L M₀ cuts cid n i a t p iters := by
  set M := DLF.summary.syncModel L cid M₀ cuts
  set P := DLF.summary.syncPlan L cid M₀ cuts
  let mkFin : ∀ u < 384, Fin (DLF.summary.numSyncThreads L cid M₀ cuts) := fun u hu =>
    ⟨u, by simp only [DlfSummary.numSyncThreads, hsz]; omega⟩
  obtain ⟨hspec, hi458⟩ := accessSpec_of_getElem? hget
  obtain ⟨ht384, hp_lt, hvit, hguard⟩ := hocc
  have ht384' : t < 384 := ht384
  have hp0_acc : accessValEnv cuts L cid t p iters (.param 0 .w32) = some (.int z0) := by simp [accessValEnv, hp0]
  have hp0_sync : iterListEnv (cutThreadEnv cuts L cid t) iters (.param 0 .w32) = some (.int z0) := by simp [iterListEnv, hp0]
  have htid_acc : accessValEnv cuts L cid t p iters .tid = some (.int (t : ℤ)) := by simp [accessValEnv, htid]
  have hpart_acc : accessValEnv cuts L cid t p iters .accessPart = some (.int (p : ℤ)) := by simp [accessValEnv]
  have mkOv : ∀ {env : Var → Option (Val ℝ)}, env (.param 0 .w32) = some (.int z0) → OuterVals env M₀ n := fun {env} hp0e => by
    have ht3e : evalInt env M₀ DLF.t3 = some z3 := by
      rw [DLF.evalVal_t3_eq (env2 := cutThreadEnv cuts L cid 0) (by rw [hp0e, hp0 0])]; exact ht3_0
    exact eval_outerVals hp0e hz0_lo hz0_hi ht3e hz3_lo hz3_hi hz3_s_lo hz3_s_hi hn_eq hn1
  have ovA := mkOv hp0_acc
  have ovS := mkOv hp0_sync
  have tvA := eval_tidVals (M₀ := M₀) htid_acc ht384'
  have htrips_prod : 2 ≤ n → ∀ k : Nat, evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t7 = some ((n - 1 : Nat) : ℤ) :=
    fun hn2 k => (mkOv (by simp [iterListEnv, hp0])).ht7 hn2
  have htrips_cons : ∀ k : Nat, evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t43 = some (n : ℤ) :=
    fun k => (mkOv (by simp [iterListEnv, hp0])).ht43
  -- Helper: warp2 contrib → warp leader waitRound → leader mbarEmptyQ / mbarEmptyO
  have h_w2_to_mbarQ : ∀ {q u_idx w2_slot : Nat} {an : SyncAnchorSummary}
      (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) (hw2_lt : w2_slot + 4 < 135)
      (hmem_w2 : (∃ (idx : Nat), (DLF.threadProg n t)[idx]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + u_idx : Nat) : ℤ), DLF.cSlot q w2_slot)) ∧
                 (∃ (idx : Nat), (DLF.threadProg n (32 * (t / 32)))[idx]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + u_idx : Nat) : ℤ), DLF.cSlot q w2_slot + 4)))
      (hm_an : an.cond = .const 1 ∧ an.obj = 2 ∧ an.perWarp = true ∧ an.isContrib = true ∧
        evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, q)]) M₀ an.num = some ((44 * q + u_idx : Nat) : ℤ)),
      ∃ e₁ eM,
        DrfSummary.AnchorEventMatches M P cuts L cid M₀ t [(0, q)] an e₁ ∧
        M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
        M.contribObj? eM = some (mbarObjId (if q % 2 = 0 then 16 else 24)) ∧
        P.num eM = ((q / 2 : Nat) : ℤ) := by
    intro q u_idx w2_slot an ht1 ht2 hq hw2_lt hmem_w2 ⟨hcd, hobj, hpw, hic, hnev⟩
    set tl := 32 * (t / 32)
    have htl1 : 128 ≤ tl := by omega
    have htl2 : tl < 384 := by omega
    have htl_lead : tl % 32 = 0 := by omega
    obtain ⟨idx1, hidx1⟩ := hmem_w2.1
    obtain ⟨hc1, _, hnum1⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx1
    obtain ⟨idxW, hidxW⟩ := hmem_w2.2
    obtain ⟨hwW, hnumW⟩ := DLF.waitRound_of_getElem? hths (t := mkFin tl htl2) hidxW
    obtain ⟨idxM, hidxM⟩ := consProg_mem_mbarEmptyQ (n := n) htl1 htl2 htl_lead hq
    obtain ⟨hcM, _, hnumM⟩ := DLF.contrib_of_getElem? hths (t := mkFin tl htl2) hidxM
    have h1W : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin t ht2, idx1) (mkFin tl htl2, idxW) :=
      SyncModel.BeforeWhen.of_edge (.phase hc1 hwW (by rw [hnum1, hnumW])
        ⟨fun _ => htl2, fun _ o ho => by rw [hc1, Option.some.injEq] at ho; subst ho; simp [warpObjId], fun _ _ => allMbarRel_dlf⟩)
    have hWM : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin tl htl2, idxW) (mkFin tl htl2, idxM) :=
      beforeWhen_of_sameThread_before hths hNCW hidxW hidxM
        (DLF.before_of_rank_lt hths (t := mkFin tl htl2) hidxW hidxM (by dsimp only [DLF.cSlot]; omega))
    refine ⟨(mkFin t ht2, idx1), (mkFin tl htl2, idxM), ?_, h1W.trans hWM, hcM, hnumM⟩
    refine ⟨by rw [hcd]; exact holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, ?_, ?_⟩
    · simp only [SyncAnchorSummary.resolvedObj, hpw, hobj, hic, ↓reduceIte]; exact hc1
    · rw [hnev, hnum1]
  have h_w2_to_mbarO : ∀ {q u_idx w2_slot : Nat} {an : SyncAnchorSummary}
      (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n) (hw2_lt : w2_slot + 4 < 108)
      (hmem_w2 : (∃ (idx : Nat), (DLF.threadProg n t)[idx]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + u_idx : Nat) : ℤ), DLF.cSlot q w2_slot)) ∧
                 (∃ (idx : Nat), (DLF.threadProg n (32 * (t / 32)))[idx]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + u_idx : Nat) : ℤ), DLF.cSlot q w2_slot + 4)))
      (hm_an : an.cond = .const 1 ∧ an.obj = 2 ∧ an.perWarp = true ∧ an.isContrib = true ∧
        evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, q)]) M₀ an.num = some ((44 * q + u_idx : Nat) : ℤ)),
      ∃ e₁ eM,
        DrfSummary.AnchorEventMatches M P cuts L cid M₀ t [(0, q)] an e₁ ∧
        M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
        M.contribObj? eM = some (mbarObjId (if q % 2 = 0 then 48 else 56)) ∧
        P.num eM = ((q / 2 : Nat) : ℤ) := by
    intro q u_idx w2_slot an ht1 ht2 hq hw2_lt hmem_w2 ⟨hcd, hobj, hpw, hic, hnev⟩
    set tl := 32 * (t / 32)
    have htl1 : 128 ≤ tl := by omega
    have htl2 : tl < 384 := by omega
    have htl_lead : tl % 32 = 0 := by omega
    obtain ⟨idx1, hidx1⟩ := hmem_w2.1
    obtain ⟨hc1, _, hnum1⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx1
    obtain ⟨idxW, hidxW⟩ := hmem_w2.2
    obtain ⟨hwW, hnumW⟩ := DLF.waitRound_of_getElem? hths (t := mkFin tl htl2) hidxW
    obtain ⟨idxM, hidxM⟩ := consProg_mem_mbarEmptyO (n := n) htl1 htl2 htl_lead hq
    obtain ⟨hcM, _, hnumM⟩ := DLF.contrib_of_getElem? hths (t := mkFin tl htl2) hidxM
    have h1W : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin t ht2, idx1) (mkFin tl htl2, idxW) :=
      SyncModel.BeforeWhen.of_edge (.phase hc1 hwW (by rw [hnum1, hnumW])
        ⟨fun _ => htl2, fun _ o ho => by rw [hc1, Option.some.injEq] at ho; subst ho; simp [warpObjId], fun _ _ => allMbarRel_dlf⟩)
    have hWM : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin tl htl2, idxW) (mkFin tl htl2, idxM) :=
      beforeWhen_of_sameThread_before hths hNCW hidxW hidxM
        (DLF.before_of_rank_lt hths (t := mkFin tl htl2) hidxW hidxM (by dsimp only [DLF.cSlot]; omega))
    refine ⟨(mkFin t ht2, idx1), (mkFin tl htl2, idxM), ?_, h1W.trans hWM, hcM, hnumM⟩
    refine ⟨by rw [hcd]; exact holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, ?_, ?_⟩
    · simp only [SyncAnchorSummary.resolvedObj, hpw, hobj, hic, ↓reduceIte]; exact hc1
    · rw [hnev, hnum1]
  have h_bar5_to_mbarQ : ∀ {q : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n),
      ∃ e₁ eM,
        DrfSummary.AnchorEventMatches M P cuts L cid M₀ t [(0, q)]
          { obj := 26, isContrib := true, num := .var (.iter 0), proxyFenced := true } e₁ ∧
        M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
        M.contribObj? eM = some (mbarObjId (if q % 2 = 0 then 16 else 24)) ∧
        P.num eM = ((q / 2 : Nat) : ℤ) := by
    intro q ht1 ht2 hq
    set tl := 32 * (t / 32)
    have htl1 : 128 ≤ tl := by omega
    have htl2 : tl < 384 := by omega
    have htl_lead : tl % 32 = 0 := by omega
    obtain ⟨idx1, hidx1⟩ := (consProg_mem_bar5 (n := n) ht1 ht2 hq).1
    obtain ⟨hc1, _, hnum1⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx1
    obtain ⟨idxW, hidxW⟩ := (consProg_mem_bar5 (n := n) htl1 htl2 hq).2
    obtain ⟨hwW, hnumW⟩ := DLF.waitRound_of_getElem? hths (t := mkFin tl htl2) hidxW
    obtain ⟨idxM, hidxM⟩ := consProg_mem_mbarEmptyQ (n := n) htl1 htl2 htl_lead hq
    obtain ⟨hcM, _, hnumM⟩ := DLF.contrib_of_getElem? hths (t := mkFin tl htl2) hidxM
    have h1W : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin t ht2, idx1) (mkFin tl htl2, idxW) :=
      SyncModel.BeforeWhen.of_edge (.phase hc1 hwW (by rw [hnum1, hnumW])
        ⟨fun _ => htl2, fun _ o ho => by rw [hc1, Option.some.injEq] at ho; subst ho; simp [barObjId], fun _ _ => allMbarRel_dlf⟩)
    have hWM : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin tl htl2, idxW) (mkFin tl htl2, idxM) :=
      beforeWhen_of_sameThread_before hths hNCW hidxW hidxM
        (DLF.before_of_rank_lt hths (t := mkFin tl htl2) hidxW hidxM (by dsimp only [DLF.cSlot]; omega))
    refine ⟨(mkFin t ht2, idx1), (mkFin tl htl2, idxM), ?_, h1W.trans hWM, hcM, hnumM⟩
    refine ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, ?_, ?_⟩
    · simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc1
    · rw [evalInt_var_int (z := (q : ℤ)) (by simp [iterListEnv]), hnum1]
  have h_bar5_to_mbarO : ∀ {q : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hq : q < n),
      ∃ e₁ eM,
        DrfSummary.AnchorEventMatches M P cuts L cid M₀ t [(0, q)]
          { obj := 26, isContrib := true, num := .var (.iter 0), proxyFenced := true } e₁ ∧
        M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
        M.contribObj? eM = some (mbarObjId (if q % 2 = 0 then 48 else 56)) ∧
        P.num eM = ((q / 2 : Nat) : ℤ) := by
    intro q ht1 ht2 hq
    set tl := 32 * (t / 32)
    have htl1 : 128 ≤ tl := by omega
    have htl2 : tl < 384 := by omega
    have htl_lead : tl % 32 = 0 := by omega
    obtain ⟨idx1, hidx1⟩ := (consProg_mem_bar5 (n := n) ht1 ht2 hq).1
    obtain ⟨hc1, _, hnum1⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx1
    obtain ⟨idxW, hidxW⟩ := (consProg_mem_bar5 (n := n) htl1 htl2 hq).2
    obtain ⟨hwW, hnumW⟩ := DLF.waitRound_of_getElem? hths (t := mkFin tl htl2) hidxW
    obtain ⟨idxM, hidxM⟩ := consProg_mem_mbarEmptyO (n := n) htl1 htl2 htl_lead hq
    obtain ⟨hcM, _, hnumM⟩ := DLF.contrib_of_getElem? hths (t := mkFin tl htl2) hidxM
    have h1W : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin t ht2, idx1) (mkFin tl htl2, idxW) :=
      SyncModel.BeforeWhen.of_edge (.phase hc1 hwW (by rw [hnum1, hnumW])
        ⟨fun _ => htl2, fun _ o ho => by rw [hc1, Option.some.injEq] at ho; subst ho; simp [barObjId], fun _ _ => allMbarRel_dlf⟩)
    have hWM : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin tl htl2, idxW) (mkFin tl htl2, idxM) :=
      beforeWhen_of_sameThread_before hths hNCW hidxW hidxM
        (DLF.before_of_rank_lt hths (t := mkFin tl htl2) hidxW hidxM (by dsimp only [DLF.cSlot]; omega))
    refine ⟨(mkFin t ht2, idx1), (mkFin tl htl2, idxM), ?_, h1W.trans hWM, hcM, hnumM⟩
    refine ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, ?_, ?_⟩
    · simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc1
    · rw [evalInt_var_int (z := (q : ℤ)) (by simp [iterListEnv]), hnum1]
  by_cases hi18 : i < 18
  · -- Producer (0..15) and Copy Warp (16..17)
    have hprod_t0 : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t132 → t = 0 := fun hg => by
      rw [holdsIn_iff_evalInt_one, tvA.ht132, Option.some.injEq] at hg; split_ifs at hg <;> omega
    have hprod_loop_t0 : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t133 → 2 ≤ n ∧ t = 0 := fun hg => by
      rw [holdsIn_iff_evalInt_one] at hg; unfold t133 at hg
      have h133 := evalInt_pbin_and ovA.ht4 tvA.ht132
      rw [h133, Option.some.injEq] at hg
      by_cases hn2 : 2 ≤ n
      · by_cases ht0 : t = 0
        · exact ⟨hn2, ht0⟩
        · simp [hn2, ht0] at hg
      · simp [hn2] at hg
    interval_cases i <;> dsimp only [AccessSpec] at hspec
    · -- id 0: sK pro h=0
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have ht0 := hprod_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      subst ht0 hp0'
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullQ_pro (n := n)
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ClassifyOcc.sKVWrite 1 0 (by omega) (by omega) rfl rfl rfl rfl hwr has hB
        (fun addr ha => by rw [haddr, evalInt_const, Option.some.injEq] at ha; omega)
        ⟨_, hE, rfl, (mkFin 0 (by omega), idx), hc, hnum, ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
    · -- id 1: sK pro h=1
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have ht0 := hprod_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      subst ht0 hp0'
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullQ_pro (n := n)
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ClassifyOcc.sKVWrite 1 1 (by omega) (by omega) rfl rfl rfl rfl hwr has hB
        (fun addr ha => by rw [haddr, evalInt_const, Option.some.injEq] at ha; omega)
        ⟨_, hE, rfl, (mkFin 0 (by omega), idx), hc, hnum, ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
    · -- id 2: sQ pro h=0 (qPipeWrite stage=0 kind=1 step=0)
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have ht0 := hprod_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      subst ht0 hp0'
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullQ_pro (n := n)
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ClassifyOcc.qPipeWrite 0 1 0 (by omega) (by omega) hn1 rfl rfl rfl rfl hwr has hB rfl
        (fun addr ha => by rw [haddr, evalInt_const, Option.some.injEq] at ha; omega)
        ⟨_, hE, rfl, mkFin 0 (by omega), idx, rfl, hidx, ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
        (fun h => by omega) (fun h => by omega)
    · -- id 3: sQ pro h=1 (qPipeWrite stage=0 kind=2 step=0)
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have ht0 := hprod_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      subst ht0 hp0'
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullQ_pro (n := n)
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ClassifyOcc.qPipeWrite 0 2 0 (by omega) (by omega) hn1 rfl rfl rfl rfl hwr has hB rfl
        (fun addr ha => by rw [haddr, evalInt_const, Option.some.injEq] at ha; omega)
        ⟨_, hE, rfl, mkFin 0 (by omega), idx, rfl, hidx, ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
        (fun h => by omega) (fun h => by omega)
    · -- id 4: sLSE pro (qPipeWrite stage=0 kind=0 step=0)
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have ht0 := hprod_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      subst ht0 hp0'
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullQ_pro (n := n)
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ClassifyOcc.qPipeWrite 0 0 0 (by omega) (by omega) hn1 rfl rfl rfl rfl hwr has hB rfl
        (fun addr ha => by rw [haddr, evalInt_const, Option.some.injEq] at ha; omega)
        ⟨_, hE, rfl, mkFin 0 (by omega), idx, rfl, hidx, ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
        (fun h => by omega) (fun h => by omega)
    · -- id 5: sV pro h=0
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have ht0 := hprod_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      subst ht0 hp0'
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullO_pro (n := n)
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ClassifyOcc.sKVWrite 0 0 (by omega) (by omega) rfl rfl rfl rfl hwr has hB
        (fun addr ha => by rw [haddr, evalInt_const, Option.some.injEq] at ha; omega)
        ⟨_, hE, rfl, (mkFin 0 (by omega), idx), hc, hnum, ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
    · -- id 6: sV pro h=1
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have ht0 := hprod_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      subst ht0 hp0'
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullO_pro (n := n)
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ClassifyOcc.sKVWrite 0 1 (by omega) (by omega) rfl rfl rfl rfl hwr has hB
        (fun addr ha => by rw [haddr, evalInt_const, Option.some.injEq] at ha; omega)
        ⟨_, hE, rfl, (mkFin 0 (by omega), idx), hc, hnum, ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
    · -- id 7: sdO pro h=0 (oPipeWrite stage=0 kind=1 step=0)
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have ht0 := hprod_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      subst ht0 hp0'
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullO_pro (n := n)
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ClassifyOcc.oPipeWrite 0 1 0 (by omega) (by omega) hn1 rfl rfl rfl rfl hwr has hB rfl
        (fun addr ha => by rw [haddr, evalInt_const, Option.some.injEq] at ha; omega)
        ⟨_, hE, rfl, mkFin 0 (by omega), idx, rfl, hidx, ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
        (fun h => by omega) (fun h => by omega)
    · -- id 8: sdO pro h=1 (oPipeWrite stage=0 kind=2 step=0)
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have ht0 := hprod_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      subst ht0 hp0'
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullO_pro (n := n)
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ClassifyOcc.oPipeWrite 0 2 0 (by omega) (by omega) hn1 rfl rfl rfl rfl hwr has hB rfl
        (fun addr ha => by rw [haddr, evalInt_const, Option.some.injEq] at ha; omega)
        ⟨_, hE, rfl, mkFin 0 (by omega), idx, rfl, hidx, ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
        (fun h => by omega) (fun h => by omega)
    · -- id 9: sdPsum pro (oPipeWrite stage=0 kind=0 step=0)
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have ht0 := hprod_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      subst ht0 hp0'
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullO_pro (n := n)
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ClassifyOcc.oPipeWrite 0 0 0 (by omega) (by omega) hn1 rfl rfl rfl rfl hwr has hB rfl
        (fun addr ha => by rw [haddr, evalInt_const, Option.some.injEq] at ha; omega)
        ⟨_, hE, rfl, mkFin 0 (by omega), idx, rfl, hidx, ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
        (fun h => by omega) (fun h => by omega)
    · -- id 10: qPipeWrite loop kind=1
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hSW, hE1, hE2⟩ := hspec
      obtain ⟨hn2, ht0⟩ := hprod_loop_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      obtain ⟨k, hkn, hit_eq⟩ := validIters_single (hit ▸ hvit) (htrips_prod hn2)
      subst ht0 hp0' hit_eq
      have pvA := eval_prodIterVals ovA (by simp [accessValEnv]) hkn hn_hi
      have pvS := eval_prodIterVals ovS (by simp [iterListEnv]) hkn hn_hi
      refine ClassifyOcc.qPipeWrite ((k + 1) % 2) 1 (k + 1) (by omega) (by omega) (by omega) rfl rfl rfl (by simp) hwr has hB (by simp)
        (fun addr ha => by
          rw [haddr] at ha
          have he : evalInt (accessValEnv cuts L cid 0 0 [(0, k)]) M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t134 (.const 3072)) =
              some (3072 + 20480 * (((k + 1) % 2 : Nat) : ℤ)) :=
            evalInt_ibin pvA.ht134 (evalInt_const _ _ 3072) (by
              simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
              have hmod2 : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
              rcases hmod2 with h | h <;> simp [h] <;> decide)
          rw [he, Option.some.injEq] at ha; omega)
        ?_ ?_ ?_
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullQ_loop hkn
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 1
        · have hst : (k + 1) % 2 = 0 := by omega
          have hd : (k + 1) / 2 = k / 2 + 1 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE1, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst, hd] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht19, hkpar]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [pvS.ht21, hnum]⟩⟩
        · have hk0 : k % 2 = 0 := by omega
          have hst : (k + 1) % 2 = 1 := by omega
          have hd : (k + 1) / 2 = k / 2 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE2, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst, hd] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht22, hk0]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [pvS.ht23, hnum]; exact congrArg some (by omega)⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_mbarEmptyQ_loop hkn
        obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 1
        · have hst : (k + 1) % 2 = 0 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS1, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht13, hkpar]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [pvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
        · have hk0 : k % 2 = 0 := by omega
          have hst : (k + 1) % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS2, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht16, hk0]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [pvS.ht136, hnum]; exact congrArg some (by omega)⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_w1_loopQ (u := 0) hkn (by omega)
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        refine ⟨_, hSW, mkFin 0 (by omega), idx, DLF.qBase (k + 1) + 42, rfl, by omega, by simpa using hidx,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hw,
           by rw [pvS.ht26, hnum]⟩⟩
    · -- id 11: qPipeWrite loop kind=2
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hSW, hE1, hE2⟩ := hspec
      obtain ⟨hn2, ht0⟩ := hprod_loop_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      obtain ⟨k, hkn, hit_eq⟩ := validIters_single (hit ▸ hvit) (htrips_prod hn2)
      subst ht0 hp0' hit_eq
      have pvA := eval_prodIterVals ovA (by simp [accessValEnv]) hkn hn_hi
      have pvS := eval_prodIterVals ovS (by simp [iterListEnv]) hkn hn_hi
      refine ClassifyOcc.qPipeWrite ((k + 1) % 2) 2 (k + 1) (by omega) (by omega) (by omega) rfl rfl rfl (by simp) hwr has hB (by simp)
        (fun addr ha => by
          rw [haddr] at ha
          have he : evalInt (accessValEnv cuts L cid 0 0 [(0, k)]) M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t134 (.const 13312)) =
              some (13312 + 20480 * (((k + 1) % 2 : Nat) : ℤ)) :=
            evalInt_ibin pvA.ht134 (evalInt_const _ _ 13312) (by
              simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
              have hmod2 : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
              rcases hmod2 with h | h <;> simp [h] <;> decide)
          rw [he, Option.some.injEq] at ha; omega)
        ?_ ?_ ?_
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullQ_loop hkn
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 1
        · have hst : (k + 1) % 2 = 0 := by omega
          have hd : (k + 1) / 2 = k / 2 + 1 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE1, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst, hd] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht19, hkpar]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [pvS.ht21, hnum]⟩⟩
        · have hk0 : k % 2 = 0 := by omega
          have hst : (k + 1) % 2 = 1 := by omega
          have hd : (k + 1) / 2 = k / 2 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE2, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst, hd] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht22, hk0]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [pvS.ht23, hnum]; exact congrArg some (by omega)⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_mbarEmptyQ_loop hkn
        obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 1
        · have hst : (k + 1) % 2 = 0 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS1, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht13, hkpar]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [pvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
        · have hk0 : k % 2 = 0 := by omega
          have hst : (k + 1) % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS2, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht16, hk0]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [pvS.ht136, hnum]; exact congrArg some (by omega)⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_w1_loopQ (u := 1) hkn (by omega)
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        refine ⟨_, hSW, mkFin 0 (by omega), idx, DLF.qBase (k + 1) + 62, rfl, by omega, by simpa using hidx,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hw,
           by rw [pvS.ht27, hnum]⟩⟩
    · -- id 12: qPipeWrite loop kind=0
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hSW, hE1, hE2⟩ := hspec
      obtain ⟨hn2, ht0⟩ := hprod_loop_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      obtain ⟨k, hkn, hit_eq⟩ := validIters_single (hit ▸ hvit) (htrips_prod hn2)
      subst ht0 hp0' hit_eq
      have pvA := eval_prodIterVals ovA (by simp [accessValEnv]) hkn hn_hi
      have pvS := eval_prodIterVals ovS (by simp [iterListEnv]) hkn hn_hi
      refine ClassifyOcc.qPipeWrite ((k + 1) % 2) 0 (k + 1) (by omega) (by omega) (by omega) rfl rfl rfl (by simp) hwr has hB (by simp)
        (fun addr ha => by
          rw [haddr] at ha
          have he : evalInt (accessValEnv cuts L cid 0 0 [(0, k)]) M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t137 (.const 128)) =
              some (128 + 512 * (((k + 1) % 2 : Nat) : ℤ)) :=
            evalInt_ibin pvA.ht137 (evalInt_const _ _ 128) (by
              have hmod2 : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
              rcases hmod2 with h | h <;> simp [h] <;> decide)
          rw [he, Option.some.injEq] at ha; omega)
        ?_ ?_ ?_
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullQ_loop hkn
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 1
        · have hst : (k + 1) % 2 = 0 := by omega
          have hd : (k + 1) / 2 = k / 2 + 1 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE1, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst, hd] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht19, hkpar]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [pvS.ht21, hnum]⟩⟩
        · have hk0 : k % 2 = 0 := by omega
          have hst : (k + 1) % 2 = 1 := by omega
          have hd : (k + 1) / 2 = k / 2 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE2, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst, hd] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht22, hk0]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [pvS.ht23, hnum]; exact congrArg some (by omega)⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_mbarEmptyQ_loop hkn
        obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 1
        · have hst : (k + 1) % 2 = 0 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS1, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht13, hkpar]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [pvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
        · have hk0 : k % 2 = 0 := by omega
          have hst : (k + 1) % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS2, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht16, hk0]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [pvS.ht136, hnum]; exact congrArg some (by omega)⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_w1_loopQ (u := 2) hkn (by omega)
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        refine ⟨_, hSW, mkFin 0 (by omega), idx, DLF.qBase (k + 1) + 82, rfl, by omega, by simpa using hidx,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hw,
           by rw [pvS.ht28, hnum]⟩⟩
    · -- id 13: oPipeWrite loop kind=1
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hSW, hE1, hE2⟩ := hspec
      obtain ⟨hn2, ht0⟩ := hprod_loop_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      obtain ⟨k, hkn, hit_eq⟩ := validIters_single (hit ▸ hvit) (htrips_prod hn2)
      subst ht0 hp0' hit_eq
      have pvA := eval_prodIterVals ovA (by simp [accessValEnv]) hkn hn_hi
      have pvS := eval_prodIterVals ovS (by simp [iterListEnv]) hkn hn_hi
      refine ClassifyOcc.oPipeWrite ((k + 1) % 2) 1 (k + 1) (by omega) (by omega) (by omega) rfl rfl rfl (by simp) hwr has hB (by simp)
        (fun addr ha => by
          rw [haddr] at ha
          have he : evalInt (accessValEnv cuts L cid 0 0 [(0, k)]) M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t134 (.const 109568)) =
              some (109568 + 20480 * (((k + 1) % 2 : Nat) : ℤ)) :=
            evalInt_ibin pvA.ht134 (evalInt_const _ _ 109568) (by
              simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
              have hmod2 : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
              rcases hmod2 with h | h <;> simp [h] <;> decide)
          rw [he, Option.some.injEq] at ha; omega)
        ?_ ?_ ?_
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullO_loop hkn
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 1
        · have hst : (k + 1) % 2 = 0 := by omega
          have hd : (k + 1) / 2 = k / 2 + 1 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE1, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst, hd] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht36, hkpar]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [pvS.ht21, hnum]⟩⟩
        · have hk0 : k % 2 = 0 := by omega
          have hst : (k + 1) % 2 = 1 := by omega
          have hd : (k + 1) / 2 = k / 2 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE2, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst, hd] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht37, hk0]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [pvS.ht23, hnum]; exact congrArg some (by omega)⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_mbarEmptyO_loop hkn
        obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 1
        · have hst : (k + 1) % 2 = 0 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS1, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht30, hkpar]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [pvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
        · have hk0 : k % 2 = 0 := by omega
          have hst : (k + 1) % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS2, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht31, hk0]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [pvS.ht136, hnum]; exact congrArg some (by omega)⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_w1_loopO (u := 0) hkn (by omega)
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        refine ⟨_, hSW, mkFin 0 (by omega), idx, DLF.qBase (k + 1) + 242, rfl, by omega, by simpa using hidx,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hw,
           by rw [pvS.ht34, hnum]⟩⟩
    · -- id 14: oPipeWrite loop kind=2
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hSW, hE1, hE2⟩ := hspec
      obtain ⟨hn2, ht0⟩ := hprod_loop_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      obtain ⟨k, hkn, hit_eq⟩ := validIters_single (hit ▸ hvit) (htrips_prod hn2)
      subst ht0 hp0' hit_eq
      have pvA := eval_prodIterVals ovA (by simp [accessValEnv]) hkn hn_hi
      have pvS := eval_prodIterVals ovS (by simp [iterListEnv]) hkn hn_hi
      refine ClassifyOcc.oPipeWrite ((k + 1) % 2) 2 (k + 1) (by omega) (by omega) (by omega) rfl rfl rfl (by simp) hwr has hB (by simp)
        (fun addr ha => by
          rw [haddr] at ha
          have he : evalInt (accessValEnv cuts L cid 0 0 [(0, k)]) M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t134 (.const 119808)) =
              some (119808 + 20480 * (((k + 1) % 2 : Nat) : ℤ)) :=
            evalInt_ibin pvA.ht134 (evalInt_const _ _ 119808) (by
              simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
              have hmod2 : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
              rcases hmod2 with h | h <;> simp [h] <;> decide)
          rw [he, Option.some.injEq] at ha; omega)
        ?_ ?_ ?_
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullO_loop hkn
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 1
        · have hst : (k + 1) % 2 = 0 := by omega
          have hd : (k + 1) / 2 = k / 2 + 1 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE1, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst, hd] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht36, hkpar]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [pvS.ht21, hnum]⟩⟩
        · have hk0 : k % 2 = 0 := by omega
          have hst : (k + 1) % 2 = 1 := by omega
          have hd : (k + 1) / 2 = k / 2 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE2, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst, hd] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht37, hk0]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [pvS.ht23, hnum]; exact congrArg some (by omega)⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_mbarEmptyO_loop hkn
        obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 1
        · have hst : (k + 1) % 2 = 0 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS1, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht30, hkpar]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [pvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
        · have hk0 : k % 2 = 0 := by omega
          have hst : (k + 1) % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS2, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht31, hk0]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [pvS.ht136, hnum]; exact congrArg some (by omega)⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_w1_loopO (u := 1) hkn (by omega)
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        refine ⟨_, hSW, mkFin 0 (by omega), idx, DLF.qBase (k + 1) + 262, rfl, by omega, by simpa using hidx,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hw,
           by rw [pvS.ht38, hnum]⟩⟩
    · -- id 15: oPipeWrite loop kind=0
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hSW, hE1, hE2⟩ := hspec
      obtain ⟨hn2, ht0⟩ := hprod_loop_t0 (hgd ▸ hguard)
      have hp0' : p = 0 := by omega
      obtain ⟨k, hkn, hit_eq⟩ := validIters_single (hit ▸ hvit) (htrips_prod hn2)
      subst ht0 hp0' hit_eq
      have pvA := eval_prodIterVals ovA (by simp [accessValEnv]) hkn hn_hi
      have pvS := eval_prodIterVals ovS (by simp [iterListEnv]) hkn hn_hi
      refine ClassifyOcc.oPipeWrite ((k + 1) % 2) 0 (k + 1) (by omega) (by omega) (by omega) rfl rfl rfl (by simp) hwr has hB (by simp)
        (fun addr ha => by
          rw [haddr] at ha
          have he : evalInt (accessValEnv cuts L cid 0 0 [(0, k)]) M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t137 (.const 1152)) =
              some (1152 + 512 * (((k + 1) % 2 : Nat) : ℤ)) :=
            evalInt_ibin pvA.ht137 (evalInt_const _ _ 1152) (by
              have hmod2 : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
              rcases hmod2 with h | h <;> simp [h] <;> decide)
          rw [he, Option.some.injEq] at ha; omega)
        ?_ ?_ ?_
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarFullO_loop hkn
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 1
        · have hst : (k + 1) % 2 = 0 := by omega
          have hd : (k + 1) / 2 = k / 2 + 1 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE1, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst, hd] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht36, hkpar]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [pvS.ht21, hnum]⟩⟩
        · have hk0 : k % 2 = 0 := by omega
          have hst : (k + 1) % 2 = 1 := by omega
          have hd : (k + 1) / 2 = k / 2 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE2, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst, hd] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht37, hk0]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [pvS.ht23, hnum]; exact congrArg some (by omega)⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_mbarEmptyO_loop hkn
        obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 1
        · have hst : (k + 1) % 2 = 0 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS1, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht30, hkpar]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [pvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
        · have hk0 : k % 2 = 0 := by omega
          have hst : (k + 1) % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS2, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [pvS.ht31, hk0]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [pvS.ht136, hnum]; exact congrArg some (by omega)⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_w1_loopO (u := 2) hkn (by omega)
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        refine ⟨_, hSW, mkFin 0 (by omega), idx, DLF.qBase (k + 1) + 282, rfl, by omega, by simpa using hidx,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hw,
           by rw [pvS.ht39, hnum]⟩⟩
    · -- id 16: sdQRead wg=0
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hSA, hEW⟩ := hspec
      obtain ⟨q, hqn, hit_eq⟩ := validIters_single (hit ▸ hvit) htrips_cons
      subst hit_eq
      have ht_g2 : 32 ≤ t ∧ t < 64 := by
        rw [hgd, holdsIn_iff_evalInt_one] at hguard; unfold t140 at hguard
        have h1 := evalInt_pbin_and ovA.ht40 tvA.ht131
        have h2 := evalInt_pbin_and h1 tvA.ht139
        rw [h2, Option.some.injEq] at hguard
        by_cases h32 : 32 ≤ t ∧ t < 64
        · exact h32
        · simp [h32] at hguard
      have cvS := eval_consIterVals ovS (by simp [iterListEnv]) hqn hn_hi
      refine ClassifyOcc.sdQRead 0 q (by omega) hqn hwr has hB
        (fun addr ha => by rw [haddr, evalInt_const, Option.some.injEq] at ha; omega) ?_ ?_
      · obtain ⟨idx, hidx⟩ := (g2Prog_mem_barA (n := n) ht_g2.1 ht_g2.2 hqn).1
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin t (by omega)) hidx
        exact ⟨_, hSA, (mkFin t (by omega), idx), ht_g2, hw, hnum,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hw,
           by rw [evalInt_var_int (z := (q : ℤ)) (by simp [iterListEnv]), hnum]⟩⟩
      · intro hqn1
        obtain ⟨idx, hidx⟩ := (g2Prog_mem_barW (n := n) ht_g2.1 ht_g2.2 hqn1).1
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin t (by omega)) hidx
        exact ⟨_, hEW, (mkFin t (by omega), idx), hc, hnum,
          ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht142]; simp [hqn1]), Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc,
           by rw [cvS.ht141, hnum]⟩⟩
    · -- id 17: sdQRead wg=1
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hSA, hEW⟩ := hspec
      obtain ⟨q, hqn, hit_eq⟩ := validIters_single (hit ▸ hvit) htrips_cons
      subst hit_eq
      have ht_g2 : 32 ≤ t ∧ t < 64 := by
        rw [hgd, holdsIn_iff_evalInt_one] at hguard; unfold t140 at hguard
        have h1 := evalInt_pbin_and ovA.ht40 tvA.ht131
        have h2 := evalInt_pbin_and h1 tvA.ht139
        rw [h2, Option.some.injEq] at hguard
        by_cases h32 : 32 ≤ t ∧ t < 64
        · exact h32
        · simp [h32] at hguard
      have cvS := eval_consIterVals ovS (by simp [iterListEnv]) hqn hn_hi
      refine ClassifyOcc.sdQRead 1 q (by omega) hqn hwr has hB
        (fun addr ha => by rw [haddr, evalInt_const, Option.some.injEq] at ha; omega) ?_ ?_
      · obtain ⟨idx, hidx⟩ := (g2Prog_mem_barA (n := n) ht_g2.1 ht_g2.2 hqn).2
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin t (by omega)) hidx
        exact ⟨_, hSA, (mkFin t (by omega), idx), ht_g2, hw, hnum,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hw,
           by rw [evalInt_var_int (z := (q : ℤ)) (by simp [iterListEnv]), hnum]⟩⟩
      · intro hqn1
        obtain ⟨idx, hidx⟩ := (g2Prog_mem_barW (n := n) ht_g2.1 ht_g2.2 hqn1).2
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin t (by omega)) hidx
        exact ⟨_, hEW, (mkFin t (by omega), idx), hc, hnum,
          ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht142]; simp [hqn1]), Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc,
           by rw [cvS.ht141, hnum]⟩⟩
  · -- Consumer entries 18..457 (grp 4, 5, 6, 7)
    have hspec_c : consGroupSpec (consGroupInfo i).2.1 (consGroupInfo i).2.2.1
        (consGroupInfo i).2.2.2.1 (consGroupInfo i).2.2.2.2.1 (consGroupInfo i).2.2.2.2.2 a := by
      have hi18' : 18 ≤ i := by omega
      match i, hi18', hspec with
      | n + 18, _, hs => exact hs
    set base := (consGroupInfo i).1
    set off  := (consGroupInfo i).2.1
    set wg   := (consGroupInfo i).2.2.1
    set gStr := (consGroupInfo i).2.2.2.1
    set gLoop := (consGroupInfo i).2.2.2.2.1
    set gEpi := (consGroupInfo i).2.2.2.2.2
    have hinfo_props :
        wg < 2 ∧ off < 111 ∧
        (off < 101 → i = base + off) ∧
        (102 ≤ off → off < 110 → i = base + (if wg = 0 then off else off - 1)) ∧
        (HoldsIn (accessValEnv cuts L cid t p iters) M₀ gStr →
          128 + 128 * wg ≤ t ∧ t < 256 + 128 * wg ∧ consGroupBase t = base) ∧
        (HoldsIn (accessValEnv cuts L cid t p iters) M₀ gLoop →
          128 + 128 * wg ≤ t ∧ t < 256 + 128 * wg ∧ consGroupBase t = base) ∧
        (HoldsIn (accessValEnv cuts L cid t p iters) M₀ gEpi →
          128 + 128 * wg ≤ t ∧ t < 256 + 128 * wg ∧ consGroupBase t = base) := by
      have extract_loop : ∀ g : SymTerm,
          (HoldsIn (accessValEnv cuts L cid t p iters) M₀ g → 128 + 128 * wg ≤ t ∧ t < 256 + 128 * wg ∧ consGroupBase t = base) →
          ∀ P : Prop, [Decidable P] → evalInt (accessValEnv cuts L cid t p iters) M₀ g = some (if P then 1 else 0) →
          HoldsIn (accessValEnv cuts L cid t p iters) M₀ (.app2 (.pbin .and) t40 g) →
          128 + 128 * wg ≤ t ∧ t < 256 + 128 * wg ∧ consGroupBase t = base := by
        intro g hg P _ heg hl
        rw [holdsIn_iff_evalInt_one] at hl
        have hp := evalInt_pbin_and ovA.ht40 heg
        rw [hp, Option.some.injEq] at hl
        by_cases hP : P
        · exact hg (holdsIn_iff_evalInt_one.mpr (by rw [heg, if_pos hP]))
        · simp [hP] at hl
      by_cases h1 : i < 129
      · have hinf : base = 18 ∧ off = i - 18 ∧ wg = 0 ∧ gStr = t150 ∧ gLoop = t151 ∧ gEpi = t527 := by
          simp [base, off, wg, gStr, gLoop, gEpi, consGroupInfo, h1]
        obtain ⟨hb, ho, hwg, hgs, hgl, hge⟩ := hinf
        have hstr : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t150 →
            128 + 128 * wg ≤ t ∧ t < 256 + 128 * wg ∧ consGroupBase t = base := fun h => by
          rw [holdsIn_iff_evalInt_one, tvA.ht150, Option.some.injEq] at h
          have hc : 128 ≤ t ∧ t < 256 ∧ t % 32 = 0 := by split_ifs at h <;> first | assumption | omega
          exact ⟨by omega, by omega, by simp [consGroupBase, hb, hc.2.1, hc.2.2]⟩
        have hepi : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t527 →
            128 + 128 * wg ≤ t ∧ t < 256 + 128 * wg ∧ consGroupBase t = base := fun h => by
          rw [holdsIn_iff_evalInt_one, tvA.ht527, Option.some.injEq] at h
          have ht128 : t = 128 := by split_ifs at h <;> omega
          subst ht128; exact ⟨by omega, by omega, by simp [consGroupBase, hb]⟩
        exact ⟨by omega, by omega, fun _ => by omega, fun _ _ => by simp only [hwg, ↓reduceIte]; omega,
          by rw [hgs]; exact hstr,
          by rw [hgl]; exact extract_loop t150 hstr _ tvA.ht150,
          by rw [hge]; exact hepi⟩
      · by_cases h2 : i < 240
        · have hinf : base = 129 ∧ off = i - 129 ∧ wg = 0 ∧ gStr = t582 ∧ gLoop = t583 ∧ gEpi = t584 := by
            simp [base, off, wg, gStr, gLoop, gEpi, consGroupInfo, h1, h2]
          obtain ⟨hb, ho, hwg, hgs, hgl, hge⟩ := hinf
          have hstr : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t582 →
              128 + 128 * wg ≤ t ∧ t < 256 + 128 * wg ∧ consGroupBase t = base := fun h => by
            rw [holdsIn_iff_evalInt_one, tvA.ht582, Option.some.injEq] at h
            have hc : 128 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 := by split_ifs at h <;> first | assumption | omega
            exact ⟨by omega, by omega, by simp [consGroupBase, hb, hc.2.1, hc.2.2]⟩
          have hepi : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t584 →
              128 + 128 * wg ≤ t ∧ t < 256 + 128 * wg ∧ consGroupBase t = base := fun h => by
            rw [holdsIn_iff_evalInt_one, tvA.ht584, Option.some.injEq] at h
            have hc : 128 < t ∧ t < 160 := by split_ifs at h <;> first | assumption | omega
            exact ⟨by omega, by omega, by simp [consGroupBase, hb, show t < 256 by omega, show t % 32 ≠ 0 by omega]⟩
          exact ⟨by omega, by omega, fun _ => by omega, fun _ _ => by simp only [hwg, ↓reduceIte]; omega,
            by rw [hgs]; exact hstr,
            by rw [hgl]; exact extract_loop t582 hstr _ tvA.ht582,
            by rw [hge]; exact hepi⟩
        · by_cases h3 : i < 349
          · have hinf : base = 240 ∧ off = (if i - 240 < 101 then i - 240 else i - 240 + 1) ∧ wg = 1 ∧ gStr = t586 ∧ gLoop = t587 ∧ gEpi = t586 := by
              simp [base, off, wg, gStr, gLoop, gEpi, consGroupInfo, h1, h2, h3]
            obtain ⟨hb, ho, hwg, hgs, hgl, hge⟩ := hinf
            have hstr : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t586 →
                128 + 128 * wg ≤ t ∧ t < 256 + 128 * wg ∧ consGroupBase t = base := fun h => by
              rw [holdsIn_iff_evalInt_one, tvA.ht586, Option.some.injEq] at h
              have hc : 256 ≤ t ∧ t < 384 ∧ t % 32 = 0 := by split_ifs at h <;> first | assumption | omega
              exact ⟨by omega, by omega, by simp [consGroupBase, hb, show ¬(t < 256) by omega, hc.2.2]⟩
            exact ⟨by omega, by split_ifs at ho <;> omega, fun _ => by split_ifs at ho <;> omega, fun _ _ => by simp only [hwg, Nat.one_ne_zero, ↓reduceIte]; split_ifs at ho <;> omega,
              by rw [hgs]; exact hstr,
              by rw [hgl]; exact extract_loop t586 hstr _ tvA.ht586,
              by rw [hge]; exact hstr⟩
          · have hinf : base = 349 ∧ off = (if i - 349 < 101 then i - 349 else i - 349 + 1) ∧ wg = 1 ∧ gStr = t588 ∧ gLoop = t589 ∧ gEpi = t588 := by
              simp [base, off, wg, gStr, gLoop, gEpi, consGroupInfo, h1, h2, h3]
            obtain ⟨hb, ho, hwg, hgs, hgl, hge⟩ := hinf
            have hstr : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t588 →
                128 + 128 * wg ≤ t ∧ t < 256 + 128 * wg ∧ consGroupBase t = base := fun h => by
              rw [holdsIn_iff_evalInt_one, tvA.ht588, Option.some.injEq] at h
              have hc : 256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0 := by split_ifs at h <;> first | assumption | omega
              exact ⟨by omega, by omega, by simp [consGroupBase, hb, show ¬(t < 256) by omega, hc.2.2]⟩
            exact ⟨by omega, by split_ifs at ho <;> omega, fun _ => by split_ifs at ho <;> omega, fun _ _ => by simp only [hwg, Nat.one_ne_zero, ↓reduceIte]; split_ifs at ho <;> omega,
              by rw [hgs]; exact hstr,
              by rw [hgl]; exact extract_loop t588 hstr _ tvA.ht588,
              by rw [hge]; exact hstr⟩
    obtain ⟨hwg2, hoff111, hi_lt101, hi_102, hgStr_ok, hgLoop_ok, hgEpi_ok⟩ := hinfo_props
    dsimp only [consGroupSpec] at hspec_c
    -- Dispatch across the 13 offset ranges of `consGroupSpec`
    by_cases h16 : off < 16
    · simp only [h16, ↓reduceIte] at hspec_c
      by_cases hmod : off % 2 = 0
      · -- sK WGMMA1 read
        simp only [hmod, ↓reduceIte] at hspec_c
        obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS0, hEB1⟩ := hspec_c
        obtain ⟨htl, hth, _⟩ := hgLoop_ok (hgd ▸ hguard)
        have ht1 : 128 ≤ t := by omega
        have ht2 : t < 384 := by omega
        refine ClassifyOcc.sKVRead 1 (by omega) hwr has
          (fun addr ha => by rw [haddr] at ha; have h := eval_sK_wgmma1_range tvA ht1 ht2 (j := off / 2) (by omega) addr ha; simp [hB]; omega) ?_ ?_
        · obtain ⟨idx, hidx⟩ := consProg_mem_mbarFullQ (n := n) ht1 ht2 hn1
          obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
          exact ⟨_, hS0, (mkFin t ht2, idx), by simpa using hw, by simpa using hnum,
            ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw, by simp [evalInt_const, hnum]⟩⟩
        · obtain ⟨idx, hidx⟩ := (consProg_mem_bar1 (n := n) (r := 0) ht1 ht2 (by omega)).1
          obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx
          exact ⟨_, hEB1, (mkFin t ht2, idx), hc, hnum,
            ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
      · -- sQ WGMMA1 read
        simp only [hmod, ↓reduceIte] at hspec_c
        obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hEW2⟩ := hspec_c
        obtain ⟨htl, hth, _⟩ := hgLoop_ok (hgd ▸ hguard)
        have ht1 : 128 ≤ t := by omega
        have ht2 : t < 384 := by omega
        obtain ⟨q, hqn, hit_eq⟩ := validIters_single (hit ▸ hvit) htrips_cons; subst hit_eq
        have cvA := eval_consIterVals ovA (by simp [accessValEnv]) hqn hn_hi
        have cvS := eval_consIterVals ovS (by simp [iterListEnv]) hqn hn_hi
        set j := off / 2; have hj8 : j < 8 := by omega
        refine ClassifyOcc.qPipeRead (q % 2) q (by omega) hqn rfl hwr
          (fun addr ha => Or.inr (by rw [haddr] at ha; have h := eval_sQ_wgmma1_range cvA hj8 addr ha; simp [hB]; omega)) ?_ ?_
        · obtain ⟨idx, hidx⟩ := consProg_mem_mbarFullQ (n := n) ht1 ht2 hqn
          obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
          by_cases hpar : q % 2 = 0
          · simp only [hpar, ↓reduceIte] at hw hnum
            exact ⟨_, hS1, (mkFin t ht2, idx), by simpa [hpar] using hw, hnum,
              ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht50, hpar]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw, by rw [cvS.ht20, hnum]⟩⟩
          · have hpar1 : q % 2 = 1 := by omega
            simp only [hpar, ↓reduceIte] at hw hnum
            exact ⟨_, hS2, (mkFin t ht2, idx), by simpa [hpar1] using hw, hnum,
              ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht52, hpar1]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
               by rw [cvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
        · have hnev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, q)]) M₀ (w2Batch0 j) = some ((44 * q + j : Nat) : ℤ) := by
            interval_cases j <;> simp only [w2Batch0]
            · exact cvS.ht59
            · exact cvS.ht60
            · exact cvS.ht61
            · exact cvS.ht62
            · exact cvS.ht63
            · exact cvS.ht64
            · exact cvS.ht65
            · exact cvS.ht66
          have hmem_w2 : (∃ (idx : Nat), (DLF.threadProg n t)[idx]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + j : Nat) : ℤ), DLF.cSlot q (1 + 3 * j))) ∧
              (∃ (idx : Nat), (DLF.threadProg n (32 * (t / 32)))[idx]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + j : Nat) : ℤ), DLF.cSlot q (1 + 3 * j) + 4)) :=
            ⟨(consProg_mem_w2_b0 (n := n) ht1 ht2 hqn hj8).1, by simpa [show 32 * (t / 32) / 32 = t / 32 by omega] using (consProg_mem_w2_b0 (n := n) (t := 32 * (t / 32)) (by omega) (by omega) hqn hj8).2⟩
          exact ⟨_, hEW2, Or.inl has, h_w2_to_mbarQ ht1 ht2 hqn (by omega) hmem_w2 ⟨rfl, rfl, rfl, rfl, hnev⟩⟩
    · simp only [h16, ↓reduceIte] at hspec_c
      by_cases h26 : off < 26
      · -- sLSE read
        simp only [h26, ↓reduceIte] at hspec_c
        obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hEW2⟩ := hspec_c
        obtain ⟨htl, hth, _⟩ := hgLoop_ok (hgd ▸ hguard)
        have ht1 : 128 ≤ t := by omega
        have ht2 : t < 384 := by omega
        obtain ⟨q, hqn, hit_eq⟩ := validIters_single (hit ▸ hvit) htrips_cons; subst hit_eq
        have cvA := eval_consIterVals ovA (by simp [accessValEnv]) hqn hn_hi
        have cvS := eval_consIterVals ovS (by simp [iterListEnv]) hqn hn_hi
        refine ClassifyOcc.qPipeRead (q % 2) q (by omega) hqn rfl hwr
          (fun addr ha => Or.inl (by rw [haddr] at ha; have h := eval_sLSE_range tvA cvA ht1 ht2 (j := off - 16) (by omega) addr ha; simp [hB]; omega)) ?_ ?_
        · obtain ⟨idx, hidx⟩ := consProg_mem_mbarFullQ (n := n) ht1 ht2 hqn
          obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
          by_cases hpar : q % 2 = 0
          · simp only [hpar, ↓reduceIte] at hw hnum
            exact ⟨_, hS1, (mkFin t ht2, idx), by simpa [hpar] using hw, hnum,
              ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht50, hpar]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw, by rw [cvS.ht20, hnum]⟩⟩
          · have hpar1 : q % 2 = 1 := by omega
            simp only [hpar, ↓reduceIte] at hw hnum
            exact ⟨_, hS2, (mkFin t ht2, idx), by simpa [hpar1] using hw, hnum,
              ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht52, hpar1]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
               by rw [cvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
        · exact ⟨_, hEW2, Or.inr rfl, h_bar5_to_mbarQ ht1 ht2 hqn⟩
      · simp only [h26, ↓reduceIte] at hspec_c
        by_cases h42 : off < 42
        · simp only [h42, ↓reduceIte] at hspec_c
          by_cases hmod : off % 2 = 0
          · -- sV WGMMA read
            simp only [hmod, ↓reduceIte] at hspec_c
            obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS0, hEB1⟩ := hspec_c
            obtain ⟨htl, hth, _⟩ := hgLoop_ok (hgd ▸ hguard)
            have ht1 : 128 ≤ t := by omega
            have ht2 : t < 384 := by omega
            refine ClassifyOcc.sKVRead 0 (by omega) hwr has
              (fun addr ha => by rw [haddr] at ha; have h := eval_sV_wgmma_range tvA ht1 ht2 (j := (off - 26) / 2) (by omega) addr ha; simp [hB]; omega) ?_ ?_
            · obtain ⟨idx, hidx⟩ := consProg_mem_mbarFullO (n := n) ht1 ht2 hn1
              obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
              exact ⟨_, hS0, (mkFin t ht2, idx), by simpa using hw, by simpa using hnum,
                ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw, by simp [evalInt_const, hnum]⟩⟩
            · obtain ⟨idx, hidx⟩ := (consProg_mem_bar1 (n := n) (r := 0) ht1 ht2 (by omega)).1
              obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx
              exact ⟨_, hEB1, (mkFin t ht2, idx), hc, hnum,
                ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
          · -- sdO WGMMA1 read
            simp only [hmod, ↓reduceIte] at hspec_c
            obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hEW2⟩ := hspec_c
            obtain ⟨htl, hth, _⟩ := hgLoop_ok (hgd ▸ hguard)
            have ht1 : 128 ≤ t := by omega
            have ht2 : t < 384 := by omega
            obtain ⟨q, hqn, hit_eq⟩ := validIters_single (hit ▸ hvit) htrips_cons; subst hit_eq
            have cvA := eval_consIterVals ovA (by simp [accessValEnv]) hqn hn_hi
            have cvS := eval_consIterVals ovS (by simp [iterListEnv]) hqn hn_hi
            set j := (off - 26) / 2; have hj8 : j < 8 := by omega
            refine ClassifyOcc.oPipeRead (q % 2) q (by omega) hqn rfl hwr
              (fun addr ha => Or.inr (by rw [haddr] at ha; have h := eval_sdO_wgmma1_range cvA hj8 addr ha; simp [hB]; omega)) ?_ ?_
            · obtain ⟨idx, hidx⟩ := consProg_mem_mbarFullO (n := n) ht1 ht2 hqn
              obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
              by_cases hpar : q % 2 = 0
              · simp only [hpar, ↓reduceIte] at hw hnum
                exact ⟨_, hS1, (mkFin t ht2, idx), by simpa [hpar] using hw, hnum,
                  ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht69, hpar]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw, by rw [cvS.ht20, hnum]⟩⟩
              · have hpar1 : q % 2 = 1 := by omega
                simp only [hpar, ↓reduceIte] at hw hnum
                exact ⟨_, hS2, (mkFin t ht2, idx), by simpa [hpar1] using hw, hnum,
                  ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht70, hpar1]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                   by rw [cvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
            · have hnev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, q)]) M₀ (w2Batch1 j) = some ((44 * q + (9 + j) : Nat) : ℤ) := by
                interval_cases j <;> simp only [w2Batch1]
                · exact cvS.ht71
                · exact cvS.ht72
                · exact cvS.ht73
                · exact cvS.ht74
                · exact cvS.ht75
                · exact cvS.ht76
                · exact cvS.ht77
                · exact cvS.ht78
              have hmem_w2 : (∃ (idx : Nat), (DLF.threadProg n t)[idx]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + (9 + j) : Nat) : ℤ), DLF.cSlot q (28 + 3 * j))) ∧
                  (∃ (idx : Nat), (DLF.threadProg n (32 * (t / 32)))[idx]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + (9 + j) : Nat) : ℤ), DLF.cSlot q (28 + 3 * j) + 4)) :=
                ⟨by simpa [Nat.add_assoc] using (consProg_mem_w2_b1 (n := n) ht1 ht2 hqn hj8).1,
                 by simpa [Nat.add_assoc, show 32 * (t / 32) / 32 = t / 32 by omega] using (consProg_mem_w2_b1 (n := n) (t := 32 * (t / 32)) (by omega) (by omega) hqn hj8).2⟩
              exact ⟨_, hEW2, Or.inl has, h_w2_to_mbarO ht1 ht2 hqn (by omega) hmem_w2 ⟨rfl, rfl, rfl, rfl, hnev⟩⟩
        · simp only [h42, ↓reduceIte] at hspec_c
          by_cases h52 : off < 52
          · -- sdPsum read
            simp only [h52, ↓reduceIte] at hspec_c
            obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hEW2⟩ := hspec_c
            obtain ⟨htl, hth, _⟩ := hgLoop_ok (hgd ▸ hguard)
            have ht1 : 128 ≤ t := by omega
            have ht2 : t < 384 := by omega
            obtain ⟨q, hqn, hit_eq⟩ := validIters_single (hit ▸ hvit) htrips_cons; subst hit_eq
            have cvA := eval_consIterVals ovA (by simp [accessValEnv]) hqn hn_hi
            have cvS := eval_consIterVals ovS (by simp [iterListEnv]) hqn hn_hi
            refine ClassifyOcc.oPipeRead (q % 2) q (by omega) hqn rfl hwr
              (fun addr ha => Or.inl (by rw [haddr] at ha; have h := eval_sdPsum_range tvA cvA ht1 ht2 (j := off - 42) (by omega) addr ha; simp [hB]; omega)) ?_ ?_
            · obtain ⟨idx, hidx⟩ := consProg_mem_mbarFullO (n := n) ht1 ht2 hqn
              obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
              by_cases hpar : q % 2 = 0
              · simp only [hpar, ↓reduceIte] at hw hnum
                exact ⟨_, hS1, (mkFin t ht2, idx), by simpa [hpar] using hw, hnum,
                  ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht69, hpar]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw, by rw [cvS.ht20, hnum]⟩⟩
              · have hpar1 : q % 2 = 1 := by omega
                simp only [hpar, ↓reduceIte] at hw hnum
                exact ⟨_, hS2, (mkFin t ht2, idx), by simpa [hpar1] using hw, hnum,
                  ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht70, hpar1]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                   by rw [cvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
            · exact ⟨_, hEW2, Or.inr rfl, h_bar5_to_mbarO ht1 ht2 hqn⟩
          · simp only [h52, ↓reduceIte] at hspec_c
            by_cases h57 : off < 57
            · -- sdS write
              simp only [h57, ↓reduceIte] at hspec_c
              obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hEB5, hEW2⟩ := hspec_c
              obtain ⟨htl, hth, hcb⟩ := hgLoop_ok (hgd ▸ hguard)
              have ht1 : 128 ≤ t := by omega
              have ht2 : t < 384 := by omega
              obtain ⟨q, hqn, hit_eq⟩ := validIters_single (hit ▸ hvit) htrips_cons; subst hit_eq
              have cvA := eval_consIterVals ovA (by simp [accessValEnv]) hqn hn_hi
              have cvS := eval_consIterVals ovS (by simp [iterListEnv]) hqn hn_hi
              have hp8 : p < 8 := by omega
              refine ClassifyOcc.sdSWrite (q % 2) (off - 52) q (by omega) (by omega) hqn rfl ht1 ht2 hp8 rfl
                (by rw [hcb, hi_lt101 (by omega)]; omega) hwr has hB
                (fun addr ha => by
                  rw [haddr, eval_sdS_write_addr tvA cvA hpart_acc ht1 ht2 hp8 (by omega), Option.some.injEq] at ha; omega)
                ?_ ?_ ?_
              · obtain ⟨idx, hidx⟩ := consProg_mem_mbarFullQ (n := n) ht1 ht2 hqn
                obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
                by_cases hpar : q % 2 = 0
                · simp only [hpar, ↓reduceIte] at hw hnum
                  exact ⟨_, hS1, (mkFin t ht2, idx), by simpa [hpar] using hw, hnum,
                    ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht50, hpar]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw, by rw [cvS.ht20, hnum]⟩⟩
                · have hpar1 : q % 2 = 1 := by omega
                  simp only [hpar, ↓reduceIte] at hw hnum
                  exact ⟨_, hS2, (mkFin t ht2, idx), by simpa [hpar1] using hw, hnum,
                    ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht52, hpar1]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                     by rw [cvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
              · obtain ⟨idx, hidx⟩ := (consProg_mem_bar5 (n := n) ht1 ht2 hqn).1
                obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx
                exact ⟨_, hEB5, rfl, (mkFin t ht2, idx), hc, hnum,
                  ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc,
                   by rw [evalInt_var_int (z := (q : ℤ)) (by simp [iterListEnv]), hnum]⟩⟩
              · exact ⟨_, hEB5, rfl, h_bar5_to_mbarQ ht1 ht2 hqn⟩
            · simp only [h57, ↓reduceIte] at hspec_c
              by_cases h62 : off < 62
              · -- sdO WGMMA2 read
                simp only [h62, ↓reduceIte] at hspec_c
                obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hEW2⟩ := hspec_c
                obtain ⟨htl, hth, _⟩ := hgLoop_ok (hgd ▸ hguard)
                have ht1 : 128 ≤ t := by omega
                have ht2 : t < 384 := by omega
                obtain ⟨q, hqn, hit_eq⟩ := validIters_single (hit ▸ hvit) htrips_cons; subst hit_eq
                have cvA := eval_consIterVals ovA (by simp [accessValEnv]) hqn hn_hi
                have cvS := eval_consIterVals ovS (by simp [iterListEnv]) hqn hn_hi
                set j := off - 57; have hj5 : j < 5 := by omega
                refine ClassifyOcc.oPipeRead (q % 2) q (by omega) hqn rfl hwr
                  (fun addr ha => Or.inr (by rw [haddr] at ha; have h := eval_sdO_wgmma2_range cvA hj5 addr ha; simp [hB]; omega)) ?_ ?_
                · obtain ⟨idx, hidx⟩ := consProg_mem_mbarFullO (n := n) ht1 ht2 hqn
                  obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
                  by_cases hpar : q % 2 = 0
                  · simp only [hpar, ↓reduceIte] at hw hnum
                    exact ⟨_, hS1, (mkFin t ht2, idx), by simpa [hpar] using hw, hnum,
                      ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht69, hpar]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw, by rw [cvS.ht20, hnum]⟩⟩
                  · have hpar1 : q % 2 = 1 := by omega
                    simp only [hpar, ↓reduceIte] at hw hnum
                    exact ⟨_, hS2, (mkFin t ht2, idx), by simpa [hpar1] using hw, hnum,
                      ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht70, hpar1]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                       by rw [cvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
                · have hnev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, q)]) M₀ (w2Batch2 j) = some ((44 * q + (20 + j) : Nat) : ℤ) := by
                    interval_cases j <;> simp only [w2Batch2]
                    · exact cvS.ht82
                    · exact cvS.ht83
                    · exact cvS.ht84
                    · exact cvS.ht85
                    · exact cvS.ht86
                  have hmem_w2 : (∃ (idx : Nat), (DLF.threadProg n t)[idx]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + (20 + j) : Nat) : ℤ), DLF.cSlot q (60 + 3 * j))) ∧
                      (∃ (idx : Nat), (DLF.threadProg n (32 * (t / 32)))[idx]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + (20 + j) : Nat) : ℤ), DLF.cSlot q (60 + 3 * j) + 4)) :=
                    ⟨by simpa [Nat.add_assoc] using (consProg_mem_w2_b2 (n := n) ht1 ht2 hqn hj5).1,
                     by simpa [Nat.add_assoc, show 32 * (t / 32) / 32 = t / 32 by omega] using (consProg_mem_w2_b2 (n := n) (t := 32 * (t / 32)) (by omega) (by omega) hqn hj5).2⟩
                  exact ⟨_, hEW2, Or.inl has, h_w2_to_mbarO ht1 ht2 hqn (by omega) hmem_w2 ⟨rfl, rfl, rfl, rfl, hnev⟩⟩
              · simp only [h62, ↓reduceIte] at hspec_c
                by_cases h78 : off < 78
                · simp only [h78, ↓reduceIte] at hspec_c
                  by_cases hmod : off % 2 = 0
                  · -- sK WGMMA2 read
                    simp only [hmod, ↓reduceIte] at hspec_c
                    obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS0, hEB1⟩ := hspec_c
                    obtain ⟨htl, hth, _⟩ := hgLoop_ok (hgd ▸ hguard)
                    have ht1 : 128 ≤ t := by omega
                    have ht2 : t < 384 := by omega
                    refine ClassifyOcc.sKVRead 1 (by omega) hwr has
                      (fun addr ha => by rw [haddr] at ha; have h := eval_sK_wgmma2_range tvA ht1 ht2 (j := (off - 62) / 2) (by omega) addr ha; simp [hB]; omega) ?_ ?_
                    · obtain ⟨idx, hidx⟩ := consProg_mem_mbarFullQ (n := n) ht1 ht2 hn1
                      obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
                      exact ⟨_, hS0, (mkFin t ht2, idx), by simpa using hw, by simpa using hnum,
                        ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw, by simp [evalInt_const, hnum]⟩⟩
                    · obtain ⟨idx, hidx⟩ := (consProg_mem_bar1 (n := n) (r := 0) ht1 ht2 (by omega)).1
                      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx
                      exact ⟨_, hEB1, (mkFin t ht2, idx), hc, hnum,
                        ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
                  · -- sdS WGMMA read
                    simp only [hmod, ↓reduceIte] at hspec_c
                    obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hSB5, hEW2⟩ := hspec_c
                    obtain ⟨htl, hth, _⟩ := hgLoop_ok (hgd ▸ hguard)
                    have ht1 : 128 ≤ t := by omega
                    have ht2 : t < 384 := by omega
                    obtain ⟨q, hqn, hit_eq⟩ := validIters_single (hit ▸ hvit) htrips_cons; subst hit_eq
                    have cvA := eval_consIterVals ovA (by simp [accessValEnv]) hqn hn_hi
                    have cvS := eval_consIterVals ovS (by simp [iterListEnv]) hqn hn_hi
                    set j := (off - 62) / 2; have hj8 : j < 8 := by omega
                    refine ClassifyOcc.sdSRead (q % 2) q (by omega) hqn rfl hwr has hB
                      (fun addr ha => by rw [haddr] at ha; exact eval_sdS_wgmma_range cvA hj8 addr ha) ?_ ?_
                    · obtain ⟨idx, hidx⟩ := (consProg_mem_bar5 (n := n) ht1 ht2 hqn).2
                      obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin t ht2) hidx
                      exact ⟨_, hSB5, (mkFin t ht2, idx), ⟨ht1, ht2⟩, hw, hnum,
                        ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hw,
                         by rw [evalInt_var_int (z := (q : ℤ)) (by simp [iterListEnv]), hnum]⟩⟩
                    · have hnev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, q)]) M₀ (w2Batch3 j) = some ((44 * q + (26 + j) : Nat) : ℤ) := by
                        interval_cases j <;> simp only [w2Batch3]
                        · exact cvS.ht88
                        · exact cvS.ht89
                        · exact cvS.ht90
                        · exact cvS.ht91
                        · exact cvS.ht92
                        · exact cvS.ht93
                        · exact cvS.ht94
                        · exact cvS.ht95
                      have hmem_w2 : (∃ (idx : Nat), (DLF.threadProg n t)[idx]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + (26 + j) : Nat) : ℤ), DLF.cSlot q (79 + 3 * j))) ∧
                          (∃ (idx : Nat), (DLF.threadProg n (32 * (t / 32)))[idx]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + (26 + j) : Nat) : ℤ), DLF.cSlot q (79 + 3 * j) + 4)) :=
                        ⟨by simpa [Nat.add_assoc] using (consProg_mem_w2_b3 (n := n) ht1 ht2 hqn hj8).1,
                         by simpa [Nat.add_assoc, show 32 * (t / 32) / 32 = t / 32 by omega] using (consProg_mem_w2_b3 (n := n) (t := 32 * (t / 32)) (by omega) (by omega) hqn hj8).2⟩
                      exact ⟨_, hEW2, h_w2_to_mbarQ ht1 ht2 hqn (by omega) hmem_w2 ⟨rfl, rfl, rfl, rfl, hnev⟩⟩
                · simp only [h78, ↓reduceIte] at hspec_c
                  by_cases h83 : off < 83
                  · -- sQ WGMMA2 read
                    simp only [h83, ↓reduceIte] at hspec_c
                    obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hEW2⟩ := hspec_c
                    obtain ⟨htl, hth, _⟩ := hgLoop_ok (hgd ▸ hguard)
                    have ht1 : 128 ≤ t := by omega
                    have ht2 : t < 384 := by omega
                    obtain ⟨q, hqn, hit_eq⟩ := validIters_single (hit ▸ hvit) htrips_cons; subst hit_eq
                    have cvA := eval_consIterVals ovA (by simp [accessValEnv]) hqn hn_hi
                    have cvS := eval_consIterVals ovS (by simp [iterListEnv]) hqn hn_hi
                    set j := off - 78; have hj5 : j < 5 := by omega
                    refine ClassifyOcc.qPipeRead (q % 2) q (by omega) hqn rfl hwr
                      (fun addr ha => Or.inr (by rw [haddr] at ha; have h := eval_sQ_wgmma2_range cvA hj5 addr ha; simp [hB]; omega)) ?_ ?_
                    · obtain ⟨idx, hidx⟩ := consProg_mem_mbarFullQ (n := n) ht1 ht2 hqn
                      obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
                      by_cases hpar : q % 2 = 0
                      · simp only [hpar, ↓reduceIte] at hw hnum
                        exact ⟨_, hS1, (mkFin t ht2, idx), by simpa [hpar] using hw, hnum,
                          ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht50, hpar]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw, by rw [cvS.ht20, hnum]⟩⟩
                      · have hpar1 : q % 2 = 1 := by omega
                        simp only [hpar, ↓reduceIte] at hw hnum
                        exact ⟨_, hS2, (mkFin t ht2, idx), by simpa [hpar1] using hw, hnum,
                          ⟨holdsIn_iff_evalInt_one.mpr (by rw [cvS.ht52, hpar1]; rfl), Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                           by rw [cvS.ht135, hnum]; exact congrArg some (by omega)⟩⟩
                    · have hnev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, q)]) M₀ (w2Batch4 j) = some ((44 * q + (36 + j) : Nat) : ℤ) := by
                        interval_cases j <;> simp only [w2Batch4]
                        · exact cvS.ht101
                        · exact cvS.ht102
                        · exact cvS.ht103
                        · exact cvS.ht104
                        · exact cvS.ht105
                      have hmem_w2 : (∃ (idx : Nat), (DLF.threadProg n t)[idx]? = some (.contrib (warpObjId (t / 32) 2) 1, ((44 * q + (36 + j) : Nat) : ℤ), DLF.cSlot q (109 + 3 * j))) ∧
                          (∃ (idx : Nat), (DLF.threadProg n (32 * (t / 32)))[idx]? = some (.waitRound (warpObjId (t / 32) 2), ((44 * q + (36 + j) : Nat) : ℤ), DLF.cSlot q (109 + 3 * j) + 4)) :=
                        ⟨by simpa [Nat.add_assoc] using (consProg_mem_w2_b4 (n := n) ht1 ht2 hqn hj5).1,
                         by simpa [Nat.add_assoc, show 32 * (t / 32) / 32 = t / 32 by omega] using (consProg_mem_w2_b4 (n := n) (t := 32 * (t / 32)) (by omega) (by omega) hqn hj5).2⟩
                      exact ⟨_, hEW2, Or.inl has, h_w2_to_mbarQ ht1 ht2 hqn (by omega) hmem_w2 ⟨rfl, rfl, rfl, rfl, hnev⟩⟩
                  · simp only [h83, ↓reduceIte] at hspec_c
                    by_cases h93 : off < 93
                    · -- sdQ write
                      simp only [h93, ↓reduceIte] at hspec_c
                      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hSW, hEA⟩ := hspec_c
                      obtain ⟨htl, hth, hcb⟩ := hgLoop_ok (hgd ▸ hguard)
                      have ht1 : 128 ≤ t := by omega
                      have ht2 : t < 384 := by omega
                      have hp0' : p = 0 := by omega
                      subst hp0'
                      obtain ⟨q, hqn, hit_eq⟩ := validIters_single (hit ▸ hvit) htrips_cons; subst hit_eq
                      have hwg_iff : (if t < 256 then (0 : Nat) else 1) = wg := by
                        by_cases hlt : t < 256 <;> simp [hlt] <;> omega
                      refine ClassifyOcc.sdQWrite wg (off - 83) q hwg2 (by omega) hqn htl hth rfl rfl
                        (by rw [hcb, hi_lt101 (by omega)]; omega) hwr has hB
                        (fun addr ha => by
                          rw [haddr] at ha
                          have h := eval_sdQ_addr tvA ht1 ht2 (s := off - 83) (by omega) addr ha
                          rwa [hwg_iff] at h) ?_ ?_
                      · obtain ⟨idx, hidx⟩ := consProg_mem_barW (n := n) ht1 ht2 hqn
                        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin t ht2) hidx
                        have hbo : (if t < 256 then 9 else 10) = (if wg = 0 then 9 else 10) := by
                          by_cases hlt : t < 256 <;> simp [hlt] <;> omega
                        rw [hbo] at hw
                        exact ⟨_, hSW, (mkFin t ht2, idx), rfl, hw, hnum,
                          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
                           by by_cases hwg0 : wg = 0 <;> simp [hwg0, SyncAnchorSummary.resolvedObj, barObjId] at hw ⊢ <;> exact hw,
                           by rw [evalInt_var_int (z := (q : ℤ)) (by simp [iterListEnv]), hnum]⟩⟩
                      · obtain ⟨idx, hidx⟩ := consProg_mem_barA (n := n) ht1 ht2 hqn
                        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx
                        have hbo : (if t < 256 then 6 else 7) = (if wg = 0 then 6 else 7) := by
                          by_cases hlt : t < 256 <;> simp [hlt] <;> omega
                        rw [hbo] at hc
                        exact ⟨_, hEA, rfl, (mkFin t ht2, idx), hc, hnum,
                          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
                           by by_cases hwg0 : wg = 0 <;> simp [hwg0, SyncAnchorSummary.resolvedObj, barObjId] at hc ⊢ <;> exact hc,
                           by rw [evalInt_var_int (z := (q : ℤ)) (by simp [iterListEnv]), hnum]⟩⟩
                    · simp only [h93, ↓reduceIte] at hspec_c
                      by_cases h101 : off < 101
                      · -- sdV write
                        simp only [h101, ↓reduceIte] at hspec_c
                        obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hSB1, hEB1⟩ := hspec_c
                        obtain ⟨htl, hth, hcb⟩ := hgStr_ok (hgd ▸ hguard)
                        have ht1 : 128 ≤ t := by omega
                        have ht2 : t < 384 := by omega
                        have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
                        have hp8 : p < 8 := by omega
                        refine ClassifyOcc.sdKVWrite 0 (off - 93) (by omega) (by omega) ht1 ht2 hp8 rfl
                          (by rw [hcb, hi_lt101 h101]; simp; omega) hwr has hB
                          (fun addr ha => by
                            rw [haddr, (eval_sdVK_write_addr tvA hpart_acc ht1 ht2 hp8 (s := off - 93) (by omega)).1, Option.some.injEq] at ha; simpa using ha.symm) ?_ ?_
                        · obtain ⟨idx, hidx⟩ := (consProg_mem_bar1 (n := n) (r := 0) ht1 ht2 (by omega)).2
                          obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin t ht2) hidx
                          exact ⟨_, hSB1, (mkFin t ht2, idx), rfl, hw, hnum,
                            ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hw, by simp [evalInt_const, hnum]⟩⟩
                        · obtain ⟨idx, hidx⟩ := (consProg_mem_bar1 (n := n) (r := 1) ht1 ht2 (by omega)).1
                          obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx
                          exact ⟨_, hEB1, rfl, (mkFin t ht2, idx), hc, hnum,
                            ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
                      · simp only [h101, ↓reduceIte] at hspec_c
                        by_cases heq101 : off = 101
                        · -- sdV TMA read
                          simp only [heq101, ↓reduceIte] at hspec_c
                          obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hSB1⟩ := hspec_c
                          obtain ⟨htl, hth, _⟩ := hgEpi_ok (hgd ▸ hguard)
                          have ht1 : 128 ≤ t := by omega
                          have ht2 : t < 384 := by omega
                          have hp2 : p < 2 := by omega
                          refine ClassifyOcc.sdKVRead 0 (by omega) hwr has hB
                            (fun addr ha => by
                              rw [haddr] at ha; unfold t528 at ha
                              have ep0 : evalInt _ M₀ t222 = some (if p = 0 then 1 else 0) := eval_part_eq (M₀ := M₀) hpart_acc (by omega) (c := 0) (by decide)
                              rw [evalInt_selp ep0 (evalInt_const _ _ 44032) (evalInt_const _ _ 60416), Option.some.injEq] at ha
                              split_ifs at ha <;> omega) ?_
                          obtain ⟨idx, hidx⟩ := (consProg_mem_bar1 (n := n) (r := 1) ht1 ht2 (by omega)).2
                          obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin t ht2) hidx
                          exact ⟨_, hSB1, (mkFin t ht2, idx), ⟨ht1, ht2⟩, hw, hnum,
                            ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hw, by simp [evalInt_const, hnum]⟩⟩
                        · simp only [heq101, ↓reduceIte] at hspec_c
                          by_cases h110 : off < 110
                          · -- sdK write
                            simp only [h110, ↓reduceIte] at hspec_c
                            obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hSB1, hEB1⟩ := hspec_c
                            obtain ⟨htl, hth, hcb⟩ := hgStr_ok (hgd ▸ hguard)
                            have ht1 : 128 ≤ t := by omega
                            have ht2 : t < 384 := by omega
                            have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
                            have hp8 : p < 8 := by omega
                            refine ClassifyOcc.sdKVWrite 1 (off - 102) (by omega) (by omega) ht1 ht2 hp8 rfl
                              (by rw [hcb, hi_102 (by omega) h110]; by_cases hwg0 : wg = 0 <;> simp [hwg0, show (t < 256) ↔ (wg = 0) by omega] <;> omega) hwr has hB
                              (fun addr ha => by
                                rw [haddr, (eval_sdVK_write_addr tvA hpart_acc ht1 ht2 hp8 (s := off - 102) (by omega)).2, Option.some.injEq] at ha; simpa using ha.symm) ?_ ?_
                            · obtain ⟨idx, hidx⟩ := (consProg_mem_bar1 (n := n) (r := 2) ht1 ht2 (by omega)).2
                              obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin t ht2) hidx
                              exact ⟨_, hSB1, (mkFin t ht2, idx), rfl, hw, hnum,
                                ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hw, by simp [evalInt_const, hnum]⟩⟩
                            · obtain ⟨idx, hidx⟩ := (consProg_mem_bar1 (n := n) (r := 3) ht1 ht2 (by omega)).1
                              obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx
                              exact ⟨_, hEB1, rfl, (mkFin t ht2, idx), hc, hnum,
                                ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc, by simp [evalInt_const, hnum]⟩⟩
                          · -- sdK TMA read
                            simp only [h110, ↓reduceIte] at hspec_c
                            obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hSB1⟩ := hspec_c
                            obtain ⟨htl, hth, _⟩ := hgEpi_ok (hgd ▸ hguard)
                            have ht1 : 128 ≤ t := by omega
                            have ht2 : t < 384 := by omega
                            have hp2 : p < 2 := by omega
                            refine ClassifyOcc.sdKVRead 1 (by omega) hwr has hB
                              (fun addr ha => by
                                rw [haddr] at ha; unfold t581 at ha
                                have ep0 : evalInt _ M₀ t222 = some (if p = 0 then 1 else 0) := eval_part_eq (M₀ := M₀) hpart_acc (by omega) (c := 0) (by decide)
                                rw [evalInt_selp ep0 (evalInt_const _ _ 76800) (evalInt_const _ _ 93184), Option.some.injEq] at ha
                                split_ifs at ha <;> omega) ?_
                            obtain ⟨idx, hidx⟩ := (consProg_mem_bar1 (n := n) (r := 3) ht1 ht2 (by omega)).2
                            obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin t ht2) hidx
                            exact ⟨_, hSB1, (mkFin t ht2, idx), ⟨ht1, ht2⟩, hw, hnum,
                              ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hw, by simp [evalInt_const, hnum]⟩⟩

private theorem syncModelOrdered_of_dlf {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    {an₁ an₂ : SyncAnchorSummary}
    (han₁ : an₁ ∈ a₁.epoch.syncEnds) (han₂ : an₂ ∈ a₂.epoch.syncStarts)
    (hproxy : a₁.async = a₂.async ∨ a₁.async = true ∨ an₁.proxyFenced = true)
    {e₁ e₂ : SyncEv (DLF.summary.numSyncThreads L cid M₀ cuts)}
    (hm₁ : DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
      cuts L cid M₀ t₁ it₁ an₁ e₁)
    (hm₂ : DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
      cuts L cid M₀ t₂ it₂ an₂ e₂)
    (hbef : (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
      (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ e₂) :
    summary.SyncModelOrdered cuts L cid M₀ a₁ t₁ it₁ a₂ t₂ it₂ := by
  unfold DrfSummary.SyncModelOrdered
  rw [sync_eq]
  exact ⟨an₁, han₁, an₂, han₂, hproxy, e₁, e₂, hm₁, hm₂, hbef⟩

private inductive SmemBuf
  | qPipe0 | qPipe1 | oPipe0 | oPipe1 | kv0 | kv1 | sdS0 | sdS1 | sdQ0 | sdQ1
  deriving DecidableEq

private def qPipeBuf (st : Nat) : SmemBuf := if st = 0 then .qPipe0 else .qPipe1
private def oPipeBuf (st : Nat) : SmemBuf := if st = 0 then .oPipe0 else .oPipe1
private def kvBuf    (ik : Nat) : SmemBuf := if ik = 0 then .kv0    else .kv1
private def sdSBuf   (st : Nat) : SmemBuf := if st = 0 then .sdS0   else .sdS1
private def sdQBuf   (wg : Nat) : SmemBuf := if wg = 0 then .sdQ0   else .sdQ1

private def slotBounds : Fin 14 → ℤ × ℤ
  | ⟨0, _⟩  => (128, 448)
  | ⟨1, _⟩  => (640, 960)
  | ⟨2, _⟩  => (1152, 1472)
  | ⟨3, _⟩  => (1664, 1984)
  | ⟨4, _⟩  => (3072, 23552)
  | ⟨5, _⟩  => (23552, 44032)
  | ⟨6, _⟩  => (44032, 76800)
  | ⟨7, _⟩  => (76800, 109568)
  | ⟨8, _⟩  => (109568, 130048)
  | ⟨9, _⟩  => (130048, 150528)
  | ⟨10, _⟩ => (150528, 171008)
  | ⟨11, _⟩ => (171008, 191488)
  | ⟨12, _⟩ => (191488, 211968)
  | ⟨13, _⟩ => (211968, 232448)

private def slotOwner : Fin 14 → SmemBuf
  | ⟨0, _⟩  => .qPipe0
  | ⟨1, _⟩  => .qPipe1
  | ⟨2, _⟩  => .oPipe0
  | ⟨3, _⟩  => .oPipe1
  | ⟨4, _⟩  => .qPipe0
  | ⟨5, _⟩  => .qPipe1
  | ⟨6, _⟩  => .kv0
  | ⟨7, _⟩  => .kv1
  | ⟨8, _⟩  => .oPipe0
  | ⟨9, _⟩  => .oPipe1
  | ⟨10, _⟩ => .sdS0
  | ⟨11, _⟩ => .sdS1
  | ⟨12, _⟩ => .sdQ0
  | ⟨13, _⟩ => .sdQ1

private theorem hslot_mono : ∀ i j : Fin 14, i < j → (slotBounds i).2 ≤ (slotBounds j).1 := by
  decide

private theorem hslot_bounds : ∀ i : Fin 14, 0 ≤ (slotBounds i).1 ∧ (slotBounds i).2 ≤ 4294967296 := by
  decide

private def InSmemBuf (buf : SmemBuf) (addr : ℤ) (bytes : Nat) : Prop :=
  0 < bytes ∧ ∃ k : Fin 14, slotOwner k = buf ∧ (slotBounds k).1 ≤ addr ∧ addr + (bytes : ℤ) ≤ (slotBounds k).2

private theorem disjoint_of_ne_buf {b₁ b₂ : SmemBuf} {a b : ℤ} {n₁ n₂ : Nat}
    (hne : b₁ ≠ b₂) (h₁ : InSmemBuf b₁ a n₁) (h₂ : InSmemBuf b₂ b n₂) :
    DisjointMod 4294967296 a (n₁ : ℤ) b (n₂ : ℤ) := by
  obtain ⟨hn₁, k₁, ho₁, hlo₁, hhi₁⟩ := h₁
  obtain ⟨hn₂, k₂, ho₂, hlo₂, hhi₂⟩ := h₂
  have hkne : k₁ ≠ k₂ := fun h => hne (by rw [← ho₁, ← ho₂, h])
  have hb₁ := hslot_bounds k₁
  have hb₂ := hslot_bounds k₂
  have hsep : a + (n₁ : ℤ) ≤ b ∨ b + (n₂ : ℤ) ≤ a := by
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · left; exact le_trans hhi₁ (le_trans (hslot_mono k₁ k₂ hlt) hlo₂)
    · right; exact le_trans hhi₂ (le_trans (hslot_mono k₂ k₁ hgt) hlo₁)
  exact disjointMod_of_bounds (by omega) (by omega) hn₁ hn₂ (by omega) (by omega) hsep

private theorem inBuf_qPipeWrite {st k bytes : Nat} {addr : ℤ}
    (hst : st < 2) (hk : k < 3)
    (hB : bytes = if k = 0 then 320 else 10240)
    (haddr : addr = if k = 0 then 128 + 512 * (st : ℤ) else if k = 1 then 3072 + 20480 * (st : ℤ) else 13312 + 20480 * (st : ℤ)) :
    InSmemBuf (qPipeBuf st) addr bytes := by
  unfold qPipeBuf InSmemBuf
  by_cases hst0 : st = 0
  · by_cases hk0 : k = 0
    · refine ⟨by simp [hB, hk0], ⟨0, by decide⟩, by simp [slotOwner, hst0], ?_, ?_⟩ <;> (simp [slotBounds, haddr, hB, hst0, hk0])
    · refine ⟨by simp [hB, hk0], ⟨4, by decide⟩, by simp [slotOwner, hst0], ?_, ?_⟩ <;> (by_cases hk1 : k = 1 <;> simp [slotBounds, haddr, hB, hst0, hk0, hk1])
  · have hst1 : st = 1 := by omega
    by_cases hk0 : k = 0
    · refine ⟨by simp [hB, hk0], ⟨1, by decide⟩, by simp [slotOwner, hst1], ?_, ?_⟩ <;> (simp [slotBounds, haddr, hB, hst1, hk0])
    · refine ⟨by simp [hB, hk0], ⟨5, by decide⟩, by simp [slotOwner, hst1], ?_, ?_⟩ <;> (by_cases hk1 : k = 1 <;> simp [slotBounds, haddr, hB, hst1, hk0, hk1])

private theorem inBuf_qPipeRead {st bytes : Nat} {addr : ℤ} (hst : st < 2)
    (haddr : (128 + 512 * (st : ℤ) ≤ addr ∧ addr + (bytes : ℤ) ≤ 448 + 512 * (st : ℤ) ∧ 0 < bytes) ∨
             (3072 + 20480 * (st : ℤ) ≤ addr ∧ addr + (bytes : ℤ) ≤ 23552 + 20480 * (st : ℤ) ∧ 0 < bytes)) :
    InSmemBuf (qPipeBuf st) addr bytes := by
  unfold qPipeBuf InSmemBuf
  by_cases hst0 : st = 0
  · subst hst0
    rcases haddr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h3, ⟨0, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩
    · exact ⟨h3, ⟨4, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩
  · have hst1 : st = 1 := by omega
    subst hst1
    rcases haddr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h3, ⟨1, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩
    · exact ⟨h3, ⟨5, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩

private theorem inBuf_oPipeWrite {st k bytes : Nat} {addr : ℤ}
    (hst : st < 2) (hk : k < 3)
    (hB : bytes = if k = 0 then 320 else 10240)
    (haddr : addr = if k = 0 then 1152 + 512 * (st : ℤ) else if k = 1 then 109568 + 20480 * (st : ℤ) else 119808 + 20480 * (st : ℤ)) :
    InSmemBuf (oPipeBuf st) addr bytes := by
  unfold oPipeBuf InSmemBuf
  by_cases hst0 : st = 0
  · by_cases hk0 : k = 0
    · refine ⟨by simp [hB, hk0], ⟨2, by decide⟩, by simp [slotOwner, hst0], ?_, ?_⟩ <;> (simp [slotBounds, haddr, hB, hst0, hk0])
    · refine ⟨by simp [hB, hk0], ⟨8, by decide⟩, by simp [slotOwner, hst0], ?_, ?_⟩ <;> (by_cases hk1 : k = 1 <;> simp [slotBounds, haddr, hB, hst0, hk0, hk1])
  · have hst1 : st = 1 := by omega
    by_cases hk0 : k = 0
    · refine ⟨by simp [hB, hk0], ⟨3, by decide⟩, by simp [slotOwner, hst1], ?_, ?_⟩ <;> (simp [slotBounds, haddr, hB, hst1, hk0])
    · refine ⟨by simp [hB, hk0], ⟨9, by decide⟩, by simp [slotOwner, hst1], ?_, ?_⟩ <;> (by_cases hk1 : k = 1 <;> simp [slotBounds, haddr, hB, hst1, hk0, hk1])

private theorem inBuf_oPipeRead {st bytes : Nat} {addr : ℤ} (hst : st < 2)
    (haddr : (1152 + 512 * (st : ℤ) ≤ addr ∧ addr + (bytes : ℤ) ≤ 1472 + 512 * (st : ℤ) ∧ 0 < bytes) ∨
             (109568 + 20480 * (st : ℤ) ≤ addr ∧ addr + (bytes : ℤ) ≤ 130048 + 20480 * (st : ℤ) ∧ 0 < bytes)) :
    InSmemBuf (oPipeBuf st) addr bytes := by
  unfold oPipeBuf InSmemBuf
  by_cases hst0 : st = 0
  · subst hst0
    rcases haddr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h3, ⟨2, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩
    · exact ⟨h3, ⟨8, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩
  · have hst1 : st = 1 := by omega
    subst hst1
    rcases haddr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h3, ⟨3, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩
    · exact ⟨h3, ⟨9, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩

private theorem inBuf_sKVWrite {ik h bytes : Nat} {addr : ℤ}
    (hik : ik < 2) (hh : h < 2) (hB : bytes = 16384)
    (haddr : addr = (if ik = 0 then 44032 else 76800) + 16384 * (h : ℤ)) :
    InSmemBuf (kvBuf ik) addr bytes := by
  unfold kvBuf InSmemBuf
  by_cases hik0 : ik = 0
  · refine ⟨by omega, ⟨6, by decide⟩, by simp [slotOwner, hik0], ?_, ?_⟩ <;> (simp only [slotBounds, hik0, ↓reduceIte] at haddr ⊢; omega)
  · refine ⟨by omega, ⟨7, by decide⟩, by simp [slotOwner, hik0], ?_, ?_⟩ <;> (simp only [slotBounds, hik0, ↓reduceIte] at haddr ⊢; omega)

private theorem inBuf_sKVRead {ik bytes : Nat} {addr : ℤ}
    (haddr : (if ik = 0 then 44032 else 76800) ≤ addr ∧ addr + (bytes : ℤ) ≤ (if ik = 0 then 76800 else 109568) ∧ 0 < bytes) :
    InSmemBuf (kvBuf ik) addr bytes := by
  unfold kvBuf InSmemBuf
  by_cases hik0 : ik = 0
  · simp only [hik0, ↓reduceIte] at haddr ⊢
    exact ⟨haddr.2.2, ⟨6, by decide⟩, rfl, haddr.1, haddr.2.1⟩
  · simp only [hik0, ↓reduceIte] at haddr ⊢
    exact ⟨haddr.2.2, ⟨7, by decide⟩, rfl, haddr.1, haddr.2.1⟩

private theorem inBuf_sdKVWrite {ik s t p bytes : Nat} {addr : ℤ}
    (hs : s < 8) (htl : 128 ≤ t) (hth : t < 384) (hp : p < 8) (hB : bytes = 2)
    (haddr : addr = (sdVKAddr (if ik = 0 then 44032 else 76800) s t p : ℤ)) :
    InSmemBuf (kvBuf ik) addr bytes := by
  unfold kvBuf InSmemBuf
  by_cases hik0 : ik = 0
  · have hpr := sdVKAddr_props 44032 s t p (by decide) hs htl hth hp
    simp only [hik0, ↓reduceIte] at haddr ⊢
    exact ⟨by omega, ⟨6, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩
  · have hpr := sdVKAddr_props 76800 s t p (by decide) hs htl hth hp
    simp only [hik0, ↓reduceIte] at haddr ⊢
    exact ⟨by omega, ⟨7, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩

private theorem inBuf_sdKVRead {ik bytes : Nat} {addr : ℤ} (hB : bytes = 16384)
    (haddr : (if ik = 0 then 44032 else 76800) ≤ addr ∧ addr + 16384 ≤ (if ik = 0 then 76800 else 109568)) :
    InSmemBuf (kvBuf ik) addr bytes := by
  unfold kvBuf InSmemBuf
  by_cases hik0 : ik = 0
  · simp only [hik0, ↓reduceIte] at haddr ⊢
    exact ⟨by omega, ⟨6, by decide⟩, rfl, haddr.1, by rw [hB]; exact haddr.2⟩
  · simp only [hik0, ↓reduceIte] at haddr ⊢
    exact ⟨by omega, ⟨7, by decide⟩, rfl, haddr.1, by rw [hB]; exact haddr.2⟩

private theorem inBuf_sdSWrite {st s t p bytes : Nat} {addr : ℤ}
    (hst : st < 2) (hs : s < 5) (htl : 128 ≤ t) (hth : t < 384) (hp : p < 8) (hB : bytes = 2)
    (haddr : addr = (sdSAddr st s t p : ℤ)) :
    InSmemBuf (sdSBuf st) addr bytes := by
  unfold sdSBuf InSmemBuf
  have hpr := sdSAddr_props st s t p hst hs htl hth hp
  by_cases hst0 : st = 0
  · subst hst0
    exact ⟨by omega, ⟨10, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩
  · have hst1 : st = 1 := by omega
    subst hst1
    exact ⟨by omega, ⟨11, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩

private theorem inBuf_sdSRead {st bytes : Nat} {addr : ℤ} (hst : st < 2) (hB : bytes = 10240)
    (haddr : 150528 + 20480 * (st : ℤ) ≤ addr ∧ addr + 10240 ≤ 171008 + 20480 * (st : ℤ)) :
    InSmemBuf (sdSBuf st) addr bytes := by
  unfold sdSBuf InSmemBuf
  by_cases hst0 : st = 0
  · subst hst0
    exact ⟨by omega, ⟨10, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩
  · have hst1 : st = 1 := by omega
    subst hst1
    exact ⟨by omega, ⟨11, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩

private theorem inBuf_sdQWrite {wg s t bytes : Nat} {addr : ℤ}
    (hwg : wg < 2) (hs : s < 10) (hB : bytes = 16)
    (haddr : addr = ((191488 + 20480 * wg + 2048 * s + 16 * ((t - 128) % 128) : Nat) : ℤ)) :
    InSmemBuf (sdQBuf wg) addr bytes := by
  unfold sdQBuf InSmemBuf
  by_cases hwg0 : wg = 0
  · subst hwg0
    exact ⟨by omega, ⟨12, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩
  · have hwg1 : wg = 1 := by omega
    subst hwg1
    exact ⟨by omega, ⟨13, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩

private theorem inBuf_sdQRead {wg bytes : Nat} {addr : ℤ}
    (hwg : wg < 2) (hB : bytes = 20480)
    (haddr : addr = 191488 + 20480 * (wg : ℤ)) :
    InSmemBuf (sdQBuf wg) addr bytes := by
  unfold sdQBuf InSmemBuf
  by_cases hwg0 : wg = 0
  · subst hwg0
    exact ⟨by omega, ⟨12, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩
  · have hwg1 : wg = 1 := by omega
    subst hwg1
    exact ⟨by omega, ⟨13, by decide⟩, rfl, by dsimp [slotBounds]; omega, by dsimp [slotBounds]; omega⟩

private theorem shared_drf_from_classify {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    {i j : Nat} {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hn1 : 1 ≤ n)
    (hsz : (DLF.summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + DLF.numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (DLF.summary.allEvaluatedThreads L cid M₀ cuts).size),
      (DLF.summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = DLF.stripRank (DLF.threadProg n t))
    (hE : (DLF.summary.syncModel L cid M₀ cuts).Exact (DLF.summary.syncPlan L cid M₀ cuts))
    (hN : (DLF.summary.syncModel L cid M₀ cuts).Enough (DLF.summary.syncPlan L cid M₀ cuts))
    (hG1 : (DLF.summary.syncModel L cid M₀ cuts).NoEarlyArrival (DLF.summary.syncPlan L cid M₀ cuts))
    (hNCW : (DLF.summary.syncModel L cid M₀ cuts).NoCircularWait (DLF.summary.syncPlan L cid M₀ cuts))
    (hW : (DLF.summary.syncModel L cid M₀ cuts).WellNumbered (DLF.summary.syncPlan L cid M₀ cuts))
    (hwr : a₁.write = true ∨ a₂.write = true)
    (hne : (i, t₁, p₁, it₁) ≠ (j, t₂, p₂, it₂))
    (hc₁ : ClassifyOcc L M₀ cuts cid n i a₁ t₁ p₁ it₁)
    (hc₂ : ClassifyOcc L M₀ cuts cid n j a₂ t₂ p₂ it₂) :
    summary.SharedOrderedInCta cuts L cid M₀ a₁ t₁ it₁ a₂ t₂ it₂ ∨
      ∀ a b, evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some a →
        evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some b →
        DisjointMod 4294967296 a (a₁.bytes : ℤ) b (a₂.bytes : ℤ) := by
  let mkFin : ∀ u < 384, Fin (DLF.summary.numSyncThreads L cid M₀ cuts) := fun u hu =>
    ⟨u, by simp only [DlfSummary.numSyncThreads, hsz]; omega⟩
  have h_one_hop_eq : ∀ {x y : SharedAccessSummary} {tx ty : Nat} {ix iy : List (Nat × Nat)}
      {o : Nat} {r₁ r₂ : ℤ}, o % 5 ≠ 2 ∧ o % 5 ≠ 3 → r₁ = r₂ →
      (∃ an₁ ∈ x.epoch.syncEnds, ∃ an₂ ∈ y.epoch.syncStarts,
        (x.async = y.async ∨ x.async = true ∨ an₁.proxyFenced = true) ∧
        (∃ e₁, (DLF.summary.syncModel L cid M₀ cuts).contribObj? e₁ = some o ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e₁ = r₁ ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ tx ix an₁ e₁) ∧
        (∃ e₂, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e₂ = some o ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e₂ = r₂ ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ ty iy an₂ e₂)) →
      summary.SyncModelOrdered cuts L cid M₀ x tx ix y ty iy := by
    intro x y tx ty ix iy o r₁ r₂ hnc heq ⟨an₁, han₁, an₂, han₂, hpx, ⟨e₁, hc₁', hn₁, hm₁⟩, ⟨e₂, hw₂', hn₂, hm₂⟩⟩
    have hwcta := cta_of_waitObj_noncopy hths hw₂' hnc.1
    exact syncModelOrdered_of_dlf han₁ han₂ hpx hm₁ hm₂
      (SyncModel.BeforeWhen.of_edge (.phase hc₁' hw₂' (by rw [hn₁, hn₂, heq])
        ⟨fun _ => hwcta, fun _ o' ho' => by rw [hc₁', Option.some.injEq] at ho'; subst ho'; exact hnc, fun _ _ => allMbarRel_dlf⟩))
  have h_one_hop_bar : ∀ {x y : SharedAccessSummary} {tx ty : Nat} {ix iy : List (Nat × Nat)}
      {o : Nat} {r₁ r₂ : ℤ}, o % 5 ≠ 2 ∧ o % 5 ≠ 3 → r₁ ≤ r₂ →
      (∃ an₁ ∈ x.epoch.syncEnds, ∃ an₂ ∈ y.epoch.syncStarts,
        (x.async = y.async ∨ x.async = true ∨ an₁.proxyFenced = true) ∧
        (∃ e₁, (DLF.summary.syncModel L cid M₀ cuts).contribObj? e₁ = some o ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e₁ = r₁ ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ tx ix an₁ e₁) ∧
        (∃ e₂, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e₂ = some o ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e₂ = r₂ ∧
          (r₁ < r₂ → ∃ (i₀ rk₀ : Nat), (DLF.threadProg n e₂.1.1)[i₀]? = some (SyncAct.waitRound o, r₁, rk₀)) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ ty iy an₂ e₂)) →
      summary.SyncModelOrdered cuts L cid M₀ x tx ix y ty iy := by
    intro x y tx ty ix iy o r₁ r₂ hnc hle ⟨an₁, han₁, an₂, han₂, hpx, ⟨e₁, hc₁', hn₁, hm₁⟩, ⟨e₂, hw₂', hn₂, hearl, hm₂⟩⟩
    exact syncModelOrdered_of_dlf han₁ han₂ hpx hm₁ hm₂
      (beforeWhen_of_contrib_le_wait_via_earlier hths hE hN hG1 hNCW hW hnc hc₁' hw₂' (by rw [hn₁, hn₂]; exact hle)
        (fun hlt => by rw [hn₁]; exact hearl (by rw [← hn₁, ← hn₂]; exact hlt)))
  have h_pipe_WW : ∀ {x y : SharedAccessSummary} {tx ty : Nat} {ix iy : List (Nat × Nat)}
      {obF : Nat} {r₁ r₂ : ℤ} {s₁ s₂ offF offW : Nat},
      s₁ < s₂ → offF < offW →
      (∃ an ∈ x.epoch.syncEnds, an.proxyFenced = true ∧
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat), t0.1 = 0 ∧
          (DLF.threadProg n 0)[idx]? = some (.contrib (mbarObjId obF) 1, r₁, DLF.qBase s₁ + offF) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ tx ix an (t0, idx)) →
      (1 ≤ s₂ → ∃ an ∈ y.epoch.syncStarts,
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx rk : Nat), t0.1 = 0 ∧
          DLF.qBase s₂ + offW ≤ rk ∧
          (DLF.threadProg n 0)[idx]? = some (.waitRound (warpObjId 0 1), r₂, rk) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ ty iy an (t0, idx)) →
      summary.SyncModelOrdered cuts L cid M₀ x tx ix y ty iy := by
    intro x y tx ty ix iy obF r₁ r₂ s₁ s₂ offF offW hlt hoff hEnd hSW
    obtain ⟨an₁, han₁, hpf₁, t0₁, idx₁, ht0₁, hget₁, hm₁⟩ := hEnd
    obtain ⟨an₂, han₂, t0₂, idx₂, rk₂, ht0₂, hrk₂, hget₂, hm₂⟩ := hSW (by omega)
    have ht0_eq : t0₁ = t0₂ := Fin.ext (by omega); subst ht0_eq
    have hbef := beforeWhen_of_sameThread_before hths hNCW (by rw [ht0₁]; exact hget₁) (by rw [ht0₁]; exact hget₂)
      (DLF.before_of_rank_lt hths (t := t0₁) (by rw [ht0₁]; exact hget₁) (by rw [ht0₁]; exact hget₂)
        (by dsimp only; unfold DLF.qBase at hrk₂ ⊢; omega))
    exact syncModelOrdered_of_dlf han₁ han₂ (Or.inr (Or.inr hpf₁)) hm₁ hm₂ hbef
  have h_pipe_WR : ∀ {x y : SharedAccessSummary} {tx ty : Nat} {ix iy : List (Nat × Nat)}
      {obF obE st s₁ s₂ offF : Nat},
      s₁ % 2 = st → s₂ % 2 = st →
      (∃ an ∈ x.epoch.syncEnds, an.proxyFenced = true ∧
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat), t0.1 = 0 ∧
          (DLF.threadProg n 0)[idx]? = some (.contrib (mbarObjId obF) 1, ((s₁ / 2 : Nat) : ℤ), DLF.qBase s₁ + offF) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ tx ix an (t0, idx)) →
      (1 ≤ s₁ → ∃ an ∈ x.epoch.syncStarts,
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat), t0.1 = 0 ∧
          (DLF.summary.syncModel L cid M₀ cuts).waitObj? (t0, idx) = some (mbarObjId obE) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num (t0, idx) = ((s₁ / 2 : Nat) : ℤ) - 1 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ tx ix an (t0, idx)) →
      (∃ an ∈ y.epoch.syncStarts,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (mbarObjId obF) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = ((s₂ / 2 : Nat) : ℤ) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ ty iy an e) →
      (∃ an ∈ y.epoch.syncEnds, (y.async = true ∨ an.proxyFenced = true) ∧ ∃ e₁ eM,
        DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
          cuts L cid M₀ ty iy an e₁ ∧
        (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
        (DLF.summary.syncModel L cid M₀ cuts).contribObj? eM = some (mbarObjId obE) ∧
        (DLF.summary.syncPlan L cid M₀ cuts).num eM = ((s₂ / 2 : Nat) : ℤ)) →
      summary.SharedOrderedInCta cuts L cid M₀ x tx ix y ty iy := by
    intro x y tx ty ix iy obF obE st s₁ s₂ offF hp1 hp2 hEndx hSMx hSy hEndy
    by_cases hle : s₁ ≤ s₂
    · obtain ⟨an₁, han₁, hpf₁, t0, idx₁, ht0, hget₁, hm₁⟩ := hEndx
      obtain ⟨an₂, han₂, e₂, hw₂, hnum₂, hm₂⟩ := hSy
      obtain ⟨hc₁, _, hnum₁⟩ := DLF.contrib_of_getElem? hths (t := t0) (by rw [ht0]; exact hget₁)
      have hbef := beforeWhen_of_contrib_le_mbar hths hE hW (by simp [mbarObjId]) hc₁ hw₂ (by rw [hnum₁, hnum₂]; omega)
      exact Or.inr (Or.inl (syncModelOrdered_of_dlf han₁ han₂ (Or.inr (Or.inr hpf₁)) hm₁ hm₂ hbef))
    · obtain ⟨an₂, han₂, hpx₂, e₂, eM, hm₂, hbef₁, hcM, hnumM⟩ := hEndy
      obtain ⟨an₁, han₁, t0, idx₁, ht0, hw₁, hnum₁, hm₁⟩ := hSMx (by omega)
      have hbef₂ := beforeWhen_of_contrib_le_mbar hths hE hW (by simp [mbarObjId]) hcM hw₁ (by rw [hnumM, hnum₁]; omega)
      exact Or.inr (Or.inr (syncModelOrdered_of_dlf han₂ han₁ (Or.inr hpx₂) hm₂ hm₁ (hbef₁.trans hbef₂)))
  have h_mbarQ_chain : ∀ {st q₁ q₂ : Nat} {eM eW : SyncEv (DLF.summary.numSyncThreads L cid M₀ cuts)},
      q₁ % 2 = st → q₂ % 2 = st → q₁ < q₂ → q₂ < n →
      (DLF.summary.syncModel L cid M₀ cuts).contribObj? eM = some (mbarObjId (if st = 0 then 16 else 24)) →
      (DLF.summary.syncPlan L cid M₀ cuts).num eM = ((q₁ / 2 : Nat) : ℤ) →
      (DLF.summary.syncModel L cid M₀ cuts).waitObj? eW = some (mbarObjId (if st = 0 then 0 else 8)) →
      (DLF.summary.syncPlan L cid M₀ cuts).num eW = ((q₂ / 2 : Nat) : ℤ) →
      (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
        (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) eM eW := by
    intro st q₁ q₂ eM eW hp1 hp2 hlt hq2 hcM hnM hwW hnW
    have hk : q₁ + 1 < n - 1 := by omega
    obtain ⟨idxE, hidxE⟩ := prodProg_mem_mbarEmptyQ_loop (n := n) hk
    obtain ⟨_, hwE, hnE⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidxE
    obtain ⟨idxF, hidxF⟩ := prodProg_mem_mbarFullQ_loop (n := n) hk
    obtain ⟨hcF, _, hnF⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidxF
    have h12 : (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
        (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin 0 (by omega), idxE) (mkFin 0 (by omega), idxF) :=
      beforeWhen_of_sameThread_before hths hNCW hidxE hidxF
        (DLF.before_of_rank_lt hths (t := mkFin 0 (by omega)) hidxE hidxF (by dsimp only; omega))
    by_cases hst0 : st = 0
    · have hk1 : (q₁ + 1) % 2 = 1 := by omega
      simp only [hst0, ↓reduceIte] at hcM hwW
      simp only [hk1, ↓reduceIte] at hwE hnE hcF hnF
      have h1 := beforeWhen_of_contrib_le_mbar hths hE hW (by simp [mbarObjId]) hcM hwE (by rw [hnM, hnE]; omega)
      have h2 := beforeWhen_of_contrib_le_mbar hths hE hW (by simp [mbarObjId]) hcF hwW (by rw [hnF, hnW]; omega)
      exact (h1.trans h12).trans h2
    · have hk0 : ¬((q₁ + 1) % 2 = 1) := by omega
      simp only [hst0, ↓reduceIte] at hcM hwW
      simp only [hk0, ↓reduceIte] at hwE hnE hcF hnF
      have h1 := beforeWhen_of_contrib_le_mbar hths hE hW (by simp [mbarObjId]) hcM hwE (by rw [hnM, hnE]; omega)
      have h2 := beforeWhen_of_contrib_le_mbar hths hE hW (by simp [mbarObjId]) hcF hwW (by rw [hnF, hnW]; omega)
      exact (h1.trans h12).trans h2
  have h_sKV_to_bar1 : ∀ {isK : Nat} {rT : ℤ} {e₁ e₂ : SyncEv (DLF.summary.numSyncThreads L cid M₀ cuts)},
      0 ≤ rT → 128 ≤ e₂.1.1 → e₂.1.1 < 384 →
      (DLF.summary.syncModel L cid M₀ cuts).contribObj? e₁ = some (mbarObjId (if isK = 0 then 32 else 0)) →
      (DLF.summary.syncPlan L cid M₀ cuts).num e₁ = 0 →
      (DLF.summary.syncModel L cid M₀ cuts).waitObj? e₂ = some (barObjId 1) →
      (DLF.summary.syncPlan L cid M₀ cuts).num e₂ = rT →
      (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
        (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ e₂ := by
    intro isK rT e₁ e₂ hrT he2l he2h hc₁ hn₁ hw₂ hn₂
    obtain ⟨idxB, hidxB⟩ := (consProg_mem_bar1 (n := n) (t := 128) (r := 0) (by omega) (by omega) (by omega)).1
    obtain ⟨hcB, _, hnB⟩ := DLF.contrib_of_getElem? hths (t := mkFin 128 (by omega)) hidxB
    have hB2 := beforeWhen_of_contrib_le_wait_via_earlier hths hE hN hG1 hNCW hW (by decide) hcB hw₂ (by rw [hnB, hn₂]; exact hrT)
      (fun _ => by
        obtain ⟨i₀, hi₀⟩ := (consProg_mem_bar1 (n := n) (t := e₂.1.1) (r := 0) he2l he2h (by omega)).2
        exact ⟨i₀, _, by rw [hnB]; exact hi₀⟩)
    by_cases hisK0 : isK = 0
    · simp only [hisK0, ↓reduceIte] at hc₁
      obtain ⟨idxM, hidxM⟩ := consProg_mem_mbarFullO (n := n) (t := 128) (q := 0) (by omega) (by omega) hn1
      obtain ⟨_, hwM, hnM⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 128 (by omega)) hidxM
      have h1M := beforeWhen_of_contrib_le_mbar hths hE hW (by simp [mbarObjId]) hc₁ (by simpa using hwM) (by simpa [hn₁] using hnM.symm.le)
      have hMB := beforeWhen_of_sameThread_before hths hNCW hidxM hidxB
        (DLF.before_of_rank_lt hths (t := mkFin 128 (by omega)) hidxM hidxB (by dsimp only [DLF.cSlot, DLF.qBase]; omega))
      exact (h1M.trans hMB).trans hB2
    · simp only [hisK0, ↓reduceIte] at hc₁
      obtain ⟨idxM, hidxM⟩ := consProg_mem_mbarFullQ (n := n) (t := 128) (q := 0) (by omega) (by omega) hn1
      obtain ⟨_, hwM, hnM⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 128 (by omega)) hidxM
      have h1M := beforeWhen_of_contrib_le_mbar hths hE hW (by simp [mbarObjId]) hc₁ (by simpa using hwM) (by simpa [hn₁] using hnM.symm.le)
      have hMB := beforeWhen_of_sameThread_before hths hNCW hidxM hidxB
        (DLF.before_of_rank_lt hths (t := mkFin 128 (by omega)) hidxM hidxB (by dsimp only [DLF.cSlot, DLF.qBase]; omega))
      exact (h1M.trans hMB).trans hB2
  have h_sdQ_WW : ∀ {wg q₁ q₂ : Nat} {eA eW : SyncEv (DLF.summary.numSyncThreads L cid M₀ cuts)},
      q₁ < q₂ → q₂ < n →
      (DLF.summary.syncModel L cid M₀ cuts).contribObj? eA = some (barObjId (if wg = 0 then 6 else 7)) →
      (DLF.summary.syncPlan L cid M₀ cuts).num eA = (q₁ : ℤ) →
      (DLF.summary.syncModel L cid M₀ cuts).waitObj? eW = some (barObjId (if wg = 0 then 9 else 10)) →
      (DLF.summary.syncPlan L cid M₀ cuts).num eW = (q₂ : ℤ) →
      (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
        (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) eA eW := by
    intro wg q₁ q₂ eA eW hlt hq2 hcA hnA hwW hnW
    by_cases hwg0 : wg = 0
    · simp only [hwg0, ↓reduceIte] at hcA hwW
      obtain ⟨idxA, hidxA⟩ := (g2Prog_mem_barA (n := n) (t := 32) (q := q₁) (by omega) (by omega) (by omega)).1
      obtain ⟨hwA, hnA'⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 32 (by omega)) hidxA
      obtain ⟨idxW, hidxW⟩ := (g2Prog_mem_barW (n := n) (t := 32) (q := q₂) (by omega) (by omega) hq2).1
      obtain ⟨hcW, _, hnW'⟩ := DLF.contrib_of_getElem? hths (t := mkFin 32 (by omega)) hidxW
      have h1 : (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) eA (mkFin 32 (by omega), idxA) :=
        SyncModel.BeforeWhen.of_edge (.phase hcA hwA (by rw [hnA, hnA'])
          ⟨fun _ => show 32 < 384 by omega, fun _ o' ho' => by rw [hcA, Option.some.injEq] at ho'; subst ho'; decide, fun _ _ => allMbarRel_dlf⟩)
      have h2 := beforeWhen_of_sameThread_before hths hNCW hidxA hidxW
        (DLF.before_of_rank_lt hths (t := mkFin 32 (by omega)) hidxA hidxW (by dsimp only [DLF.qBase]; omega))
      have hctaW := cta_of_waitObj_noncopy hths hwW (by decide)
      have h3 : (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin 32 (by omega), idxW) eW :=
        SyncModel.BeforeWhen.of_edge (.phase hcW hwW (by rw [hnW', hnW])
          ⟨fun _ => hctaW, fun _ o' ho' => by rw [hcW, Option.some.injEq] at ho'; subst ho'; decide, fun _ _ => allMbarRel_dlf⟩)
      exact (h1.trans h2).trans h3
    · simp only [hwg0, ↓reduceIte] at hcA hwW
      obtain ⟨idxA, hidxA⟩ := (g2Prog_mem_barA (n := n) (t := 32) (q := q₁) (by omega) (by omega) (by omega)).2
      obtain ⟨hwA, hnA'⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 32 (by omega)) hidxA
      obtain ⟨idxW, hidxW⟩ := (g2Prog_mem_barW (n := n) (t := 32) (q := q₂) (by omega) (by omega) hq2).2
      obtain ⟨hcW, _, hnW'⟩ := DLF.contrib_of_getElem? hths (t := mkFin 32 (by omega)) hidxW
      have h1 : (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) eA (mkFin 32 (by omega), idxA) :=
        SyncModel.BeforeWhen.of_edge (.phase hcA hwA (by rw [hnA, hnA'])
          ⟨fun _ => show 32 < 384 by omega, fun _ o' ho' => by rw [hcA, Option.some.injEq] at ho'; subst ho'; decide, fun _ _ => allMbarRel_dlf⟩)
      have h2 := beforeWhen_of_sameThread_before hths hNCW hidxA hidxW
        (DLF.before_of_rank_lt hths (t := mkFin 32 (by omega)) hidxA hidxW (by dsimp only [DLF.qBase]; omega))
      have hctaW := cta_of_waitObj_noncopy hths hwW (by decide)
      have h3 : (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin 32 (by omega), idxW) eW :=
        SyncModel.BeforeWhen.of_edge (.phase hcW hwW (by rw [hnW', hnW])
          ⟨fun _ => hctaW, fun _ o' ho' => by rw [hcW, Option.some.injEq] at ho'; subst ho'; decide, fun _ _ => allMbarRel_dlf⟩)
      exact (h1.trans h2).trans h3
  have hcross : ∀ {b₁ b₂ : SmemBuf},
      (∀ a, evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some a → InSmemBuf b₁ a a₁.bytes) →
      (∀ b, evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some b → InSmemBuf b₂ b a₂.bytes) →
      b₁ ≠ b₂ →
      summary.SharedOrderedInCta cuts L cid M₀ a₁ t₁ it₁ a₂ t₂ it₂ ∨
        ∀ a b, evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some a →
          evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some b →
          DisjointMod 4294967296 a (a₁.bytes : ℤ) b (a₂.bytes : ℤ) :=
    fun hb₁ hb₂ hne' => Or.inr fun a b ha hb => disjoint_of_ne_buf hne' (hb₁ a ha) (hb₂ b hb)
  cases hc₁ with
  | qPipeWrite st₁ k₁ s₁ hst₁ hk₁ hs₁ hp₁ ht₁ hpt₁ hi₁ hw₁ has₁ hB₁ hit₁ had₁ hE₁ hSM₁ hSW₁ =>
    have hb₁ := fun a h => inBuf_qPipeWrite hst₁ hk₁ hB₁ (had₁ a h)
    cases hc₂ with
    | qPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
      · exact Or.inl (Or.inr (Or.inl (h_pipe_WW hlt (by omega) hE₁ hSW₂)))
      · subst heq
        by_cases hkeq : k₁ = k₂
        · subst hkeq; exact absurd (by simp [hi₁, hi₂, ht₁, ht₂, hpt₁, hpt₂, hit₁, hit₂]) hne
        · exact Or.inr fun a b ha hb => by
            have h₁ := had₁ a ha; have h₂ := had₂ b hb
            have hst_eq : st₁ = st₂ := by omega
            subst hst_eq
            interval_cases k₁ <;> interval_cases k₂ <;>
              simp only [Nat.reduceEqDiff, ↓reduceIte] at h₁ h₂ hB₁ hB₂ <;>
              exact disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact Or.inl (Or.inr (Or.inr (h_pipe_WW hgt (by omega) hE₂ hSW₁)))
    | qPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      by_cases hst : st₁ = st₂
      · subst hst; exact Or.inl (h_pipe_WR hp₁ hp₂ hE₁ hSM₁ hS₂ hE₂)
      · exact hcross hb₁ (fun b h => inBuf_qPipeRead hst₂ (had₂ b h)) (by unfold qPipeBuf; split_ifs <;> first | decide | omega)
    | oPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeRead hst₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVWrite ik₂ h₂ hik₂ hh₂ ht₂ hpt₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_sKVWrite hik₂ hh₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVRead ik₂ hik₂ hw₂ has₂ had₂ hS₂ hEB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sKVRead (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdKVWrite ik₂ s₂ hik₂ hs₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSB1₂ hEB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdKVWrite hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdKVRead ik₂ hik₂ hw₂ has₂ hB₂ had₂ hSB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdKVRead hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSWrite st₂ s₂ q₂ hst₂ hs₂ hq₂ hpar₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSQ₂ hEB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSWrite hst₂ hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSRead st₂ q₂ hst₂ hq₂ hpar₂ hw₂ has₂ hB₂ had₂ hSB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSRead hst₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQWrite wg₂ s₂ q₂ hwg₂ hs₂ hq₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSW₂ hEA₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQWrite hwg₂ hs₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQRead wg₂ q₂ hwg₂ hq₂ hw₂ has₂ hB₂ had₂ hSA₂ hEW₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQRead hwg₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
  | qPipeRead st₁ s₁ hst₁ hs₁ hp₁ hw₁ had₁ hS₁ hE₁ =>
    have hb₁ := fun a h => inBuf_qPipeRead hst₁ (had₁ a h)
    cases hc₂ with
    | qPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      by_cases hst : st₁ = st₂
      · subst hst; exact Or.inl (h_pipe_WR hp₂ hp₁ hE₂ hSM₂ hS₁ hE₁).symm
      · exact hcross hb₁ (fun b h => inBuf_qPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by unfold qPipeBuf; split_ifs <;> first | decide | omega)
    | qPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | oPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sKVWrite ik₂ h₂ hik₂ hh₂ ht₂ hpt₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_sKVWrite hik₂ hh₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVRead ik₂ hik₂ hw₂ has₂ had₂ hS₂ hEB1₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdKVWrite ik₂ s₂ hik₂ hs₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSB1₂ hEB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdKVWrite hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdKVRead ik₂ hik₂ hw₂ has₂ hB₂ had₂ hSB1₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdSWrite st₂ s₂ q₂ hst₂ hs₂ hq₂ hpar₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSQ₂ hEB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSWrite hst₂ hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSRead st₂ q₂ hst₂ hq₂ hpar₂ hw₂ has₂ hB₂ had₂ hSB5₂ hEQ₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdQWrite wg₂ s₂ q₂ hwg₂ hs₂ hq₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSW₂ hEA₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQWrite hwg₂ hs₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQRead wg₂ q₂ hwg₂ hq₂ hw₂ has₂ hB₂ had₂ hSA₂ hEW₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
  | oPipeWrite st₁ k₁ s₁ hst₁ hk₁ hs₁ hp₁ ht₁ hpt₁ hi₁ hw₁ has₁ hB₁ hit₁ had₁ hE₁ hSM₁ hSW₁ =>
    have hb₁ := fun a h => inBuf_oPipeWrite hst₁ hk₁ hB₁ (had₁ a h)
    cases hc₂ with
    | qPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | qPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeRead hst₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
      · exact Or.inl (Or.inr (Or.inl (h_pipe_WW hlt (by omega) hE₁ hSW₂)))
      · subst heq
        by_cases hkeq : k₁ = k₂
        · subst hkeq; exact absurd (by simp [hi₁, hi₂, ht₁, ht₂, hpt₁, hpt₂, hit₁, hit₂]) hne
        · exact Or.inr fun a b ha hb => by
            have h₁ := had₁ a ha; have h₂ := had₂ b hb
            have hst_eq : st₁ = st₂ := by omega
            subst hst_eq
            interval_cases k₁ <;> interval_cases k₂ <;>
              simp only [Nat.reduceEqDiff, ↓reduceIte] at h₁ h₂ hB₁ hB₂ <;>
              exact disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact Or.inl (Or.inr (Or.inr (h_pipe_WW hgt (by omega) hE₂ hSW₁)))
    | oPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      by_cases hst : st₁ = st₂
      · subst hst; exact Or.inl (h_pipe_WR hp₁ hp₂ hE₁ hSM₁ hS₂ hE₂)
      · exact hcross hb₁ (fun b h => inBuf_oPipeRead hst₂ (had₂ b h)) (by unfold oPipeBuf; split_ifs <;> first | decide | omega)
    | sKVWrite ik₂ h₂ hik₂ hh₂ ht₂ hpt₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_sKVWrite hik₂ hh₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVRead ik₂ hik₂ hw₂ has₂ had₂ hS₂ hEB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sKVRead (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdKVWrite ik₂ s₂ hik₂ hs₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSB1₂ hEB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdKVWrite hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdKVRead ik₂ hik₂ hw₂ has₂ hB₂ had₂ hSB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdKVRead hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSWrite st₂ s₂ q₂ hst₂ hs₂ hq₂ hpar₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSQ₂ hEB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSWrite hst₂ hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSRead st₂ q₂ hst₂ hq₂ hpar₂ hw₂ has₂ hB₂ had₂ hSB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSRead hst₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQWrite wg₂ s₂ q₂ hwg₂ hs₂ hq₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSW₂ hEA₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQWrite hwg₂ hs₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQRead wg₂ q₂ hwg₂ hq₂ hw₂ has₂ hB₂ had₂ hSA₂ hEW₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQRead hwg₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
  | oPipeRead st₁ s₁ hst₁ hs₁ hp₁ hw₁ had₁ hS₁ hE₁ =>
    have hb₁ := fun a h => inBuf_oPipeRead hst₁ (had₁ a h)
    cases hc₂ with
    | qPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | qPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | oPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      by_cases hst : st₁ = st₂
      · subst hst; exact Or.inl (h_pipe_WR hp₂ hp₁ hE₂ hSM₂ hS₁ hE₁).symm
      · exact hcross hb₁ (fun b h => inBuf_oPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by unfold oPipeBuf; split_ifs <;> first | decide | omega)
    | oPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sKVWrite ik₂ h₂ hik₂ hh₂ ht₂ hpt₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_sKVWrite hik₂ hh₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVRead ik₂ hik₂ hw₂ has₂ had₂ hS₂ hEB1₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdKVWrite ik₂ s₂ hik₂ hs₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSB1₂ hEB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdKVWrite hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdKVRead ik₂ hik₂ hw₂ has₂ hB₂ had₂ hSB1₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdSWrite st₂ s₂ q₂ hst₂ hs₂ hq₂ hpar₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSQ₂ hEB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSWrite hst₂ hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSRead st₂ q₂ hst₂ hq₂ hpar₂ hw₂ has₂ hB₂ had₂ hSB5₂ hEQ₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdQWrite wg₂ s₂ q₂ hwg₂ hs₂ hq₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSW₂ hEA₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQWrite hwg₂ hs₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQRead wg₂ q₂ hwg₂ hq₂ hw₂ has₂ hB₂ had₂ hSA₂ hEW₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
  | sKVWrite ik₁ h₁ hik₁ hh₁ ht₁ hpt₁ hit₁ hi₁ hw₁ has₁ hB₁ had₁ hE₁ =>
    have hb₁ := fun a h => inBuf_sKVWrite hik₁ hh₁ hB₁ (had₁ a h)
    cases hc₂ with
    | qPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | qPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeRead hst₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeRead hst₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVWrite ik₂ h₂ hik₂ hh₂ ht₂ hpt₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hE₂ =>
      by_cases heq : ik₁ = ik₂ ∧ h₁ = h₂
      · obtain ⟨rfl, rfl⟩ := heq; exact absurd (by simp [hi₁, hi₂, ht₁, ht₂, hpt₁, hpt₂, hit₁, hit₂]) hne
      · exact Or.inr fun a b ha hb => by
          have h₁' := had₁ a ha; have h₂' := had₂ b hb
          by_cases hik1 : ik₁ = 0 <;> by_cases hik2 : ik₂ = 0 <;>
            simp only [hik1, hik2, ↓reduceIte] at h₁' h₂' <;>
            exact disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    | sKVRead ik₂ hik₂ hw₂ has₂ had₂ hS₂ hEB1₂ =>
      by_cases heq : ik₁ = ik₂
      · subst heq
        obtain ⟨an₁, han₁, hpf₁, e₁, hc₁', hn₁, hm₁⟩ := hE₁
        obtain ⟨an₂, han₂, e₂, hw₂', hn₂, hm₂⟩ := hS₂
        exact Or.inl (Or.inr (Or.inl (h_one_hop_eq (by simp [mbarObjId]; split_ifs <;> decide) rfl ⟨an₁, han₁, an₂, han₂, Or.inr (Or.inr hpf₁), ⟨e₁, hc₁', hn₁, hm₁⟩, ⟨e₂, hw₂', hn₂, hm₂⟩⟩)))
      · exact hcross hb₁ (fun b h => inBuf_sKVRead (had₂ b h)) (by unfold kvBuf; split_ifs <;> first | decide | omega)
    | sdKVWrite ik₂ s₂ hik₂ hs₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSB1₂ hEB1₂ =>
      by_cases heq : ik₁ = ik₂
      · subst heq
        obtain ⟨an₁, han₁, hpf₁, e₁, hc₁', hn₁, hm₁⟩ := hE₁
        obtain ⟨an₂, han₂, e₂, he₂, hw₂', hn₂, hm₂⟩ := hSB1₂
        exact Or.inl (Or.inr (Or.inl (syncModelOrdered_of_dlf han₁ han₂ (Or.inr (Or.inr hpf₁)) hm₁ hm₂
          (h_sKV_to_bar1 (by split_ifs <;> omega) (by omega) (by omega) hc₁' hn₁ hw₂' hn₂))))
      · exact hcross hb₁ (fun b h => inBuf_sdKVWrite hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by unfold kvBuf; split_ifs <;> first | decide | omega)
    | sdKVRead ik₂ hik₂ hw₂ has₂ hB₂ had₂ hSB1₂ =>
      by_cases heq : ik₁ = ik₂
      · subst heq
        obtain ⟨an₁, han₁, hpf₁, e₁, hc₁', hn₁, hm₁⟩ := hE₁
        obtain ⟨an₂, han₂, e₂, he₂, hw₂', hn₂, hm₂⟩ := hSB1₂
        exact Or.inl (Or.inr (Or.inl (syncModelOrdered_of_dlf han₁ han₂ (Or.inr (Or.inr hpf₁)) hm₁ hm₂
          (h_sKV_to_bar1 (by split_ifs <;> omega) he₂.1 he₂.2 hc₁' hn₁ hw₂' hn₂))))
      · exact hcross hb₁ (fun b h => inBuf_sdKVRead hB₂ (had₂ b h)) (by unfold kvBuf; split_ifs <;> first | decide | omega)
    | sdSWrite st₂ s₂ q₂ hst₂ hs₂ hq₂ hpar₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSQ₂ hEB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSWrite hst₂ hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSRead st₂ q₂ hst₂ hq₂ hpar₂ hw₂ has₂ hB₂ had₂ hSB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSRead hst₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQWrite wg₂ s₂ q₂ hwg₂ hs₂ hq₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSW₂ hEA₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQWrite hwg₂ hs₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQRead wg₂ q₂ hwg₂ hq₂ hw₂ has₂ hB₂ had₂ hSA₂ hEW₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQRead hwg₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
  | sKVRead ik₁ hik₁ hw₁ has₁ had₁ hS₁ hEB1₁ =>
    have hb₁ := fun a h => inBuf_sKVRead (had₁ a h)
    cases hc₂ with
    | qPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | qPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | oPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sKVWrite ik₂ h₂ hik₂ hh₂ ht₂ hpt₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hE₂ =>
      by_cases heq : ik₁ = ik₂
      · subst heq
        obtain ⟨an₂, han₂, hpf₂, e₂, hc₂', hn₂, hm₂⟩ := hE₂
        obtain ⟨an₁, han₁, e₁, hw₁', hn₁, hm₁⟩ := hS₁
        exact Or.inl (Or.inr (Or.inr (h_one_hop_eq (by simp [mbarObjId]; split_ifs <;> decide) rfl ⟨an₂, han₂, an₁, han₁, Or.inr (Or.inr hpf₂), ⟨e₂, hc₂', hn₂, hm₂⟩, ⟨e₁, hw₁', hn₁, hm₁⟩⟩)))
      · exact hcross hb₁ (fun b h => inBuf_sKVWrite hik₂ hh₂ hB₂ (had₂ b h)) (by unfold kvBuf; split_ifs <;> first | decide | omega)
    | sKVRead ik₂ hik₂ hw₂ has₂ had₂ hS₂ hEB1₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdKVWrite ik₂ s₂ hik₂ hs₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSB1₂ hEB1₂ =>
      by_cases heq : ik₁ = ik₂
      · subst heq
        obtain ⟨an₁, han₁, e₁, hc₁', hn₁, hm₁⟩ := hEB1₁
        obtain ⟨an₂, han₂, e₂, he₂, hw₂', hn₂, hm₂⟩ := hSB1₂
        exact Or.inl (Or.inr (Or.inl (h_one_hop_bar (by decide) (by split_ifs <;> omega)
          ⟨an₁, han₁, an₂, han₂, Or.inr (Or.inl has₁), ⟨e₁, hc₁', hn₁, hm₁⟩,
           ⟨e₂, hw₂', hn₂, fun _ => by
             obtain ⟨i₀, hi₀⟩ := (consProg_mem_bar1 (n := n) (t := e₂.1.1) (r := 0) (by omega) (by omega) (by omega)).2
             exact ⟨i₀, _, hi₀⟩, hm₂⟩⟩)))
      · exact hcross hb₁ (fun b h => inBuf_sdKVWrite hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by unfold kvBuf; split_ifs <;> first | decide | omega)
    | sdKVRead ik₂ hik₂ hw₂ has₂ hB₂ had₂ hSB1₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdSWrite st₂ s₂ q₂ hst₂ hs₂ hq₂ hpar₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSQ₂ hEB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSWrite hst₂ hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSRead st₂ q₂ hst₂ hq₂ hpar₂ hw₂ has₂ hB₂ had₂ hSB5₂ hEQ₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdQWrite wg₂ s₂ q₂ hwg₂ hs₂ hq₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSW₂ hEA₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQWrite hwg₂ hs₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQRead wg₂ q₂ hwg₂ hq₂ hw₂ has₂ hB₂ had₂ hSA₂ hEW₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
  | sdKVWrite ik₁ s₁ hik₁ hs₁ htl₁ hth₁ hp₁ hit₁ hi₁ hw₁ has₁ hB₁ had₁ hSB1₁ hEB1₁ =>
    have hb₁ := fun a h => inBuf_sdKVWrite hs₁ htl₁ hth₁ hp₁ hB₁ (had₁ a h)
    cases hc₂ with
    | qPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | qPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeRead hst₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeRead hst₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVWrite ik₂ h₂ hik₂ hh₂ ht₂ hpt₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hE₂ =>
      by_cases heq : ik₁ = ik₂
      · subst heq
        obtain ⟨an₂, han₂, hpf₂, e₂, hc₂', hn₂, hm₂⟩ := hE₂
        obtain ⟨an₁, han₁, e₁, he₁, hw₁', hn₁, hm₁⟩ := hSB1₁
        exact Or.inl (Or.inr (Or.inr (syncModelOrdered_of_dlf han₂ han₁ (Or.inr (Or.inr hpf₂)) hm₂ hm₁
          (h_sKV_to_bar1 (by split_ifs <;> omega) (by omega) (by omega) hc₂' hn₂ hw₁' hn₁))))
      · exact hcross hb₁ (fun b h => inBuf_sKVWrite hik₂ hh₂ hB₂ (had₂ b h)) (by unfold kvBuf; split_ifs <;> first | decide | omega)
    | sKVRead ik₂ hik₂ hw₂ has₂ had₂ hS₂ hEB1₂ =>
      by_cases heq : ik₁ = ik₂
      · subst heq
        obtain ⟨an₂, han₂, e₂, hc₂', hn₂, hm₂⟩ := hEB1₂
        obtain ⟨an₁, han₁, e₁, he₁, hw₁', hn₁, hm₁⟩ := hSB1₁
        exact Or.inl (Or.inr (Or.inr (h_one_hop_bar (by decide) (by split_ifs <;> omega)
          ⟨an₂, han₂, an₁, han₁, Or.inr (Or.inl has₂), ⟨e₂, hc₂', hn₂, hm₂⟩,
           ⟨e₁, hw₁', hn₁, fun _ => by
             obtain ⟨i₀, hi₀⟩ := (consProg_mem_bar1 (n := n) (t := e₁.1.1) (r := 0) (by omega) (by omega) (by omega)).2
             exact ⟨i₀, _, hi₀⟩, hm₁⟩⟩)))
      · exact hcross hb₁ (fun b h => inBuf_sKVRead (had₂ b h)) (by unfold kvBuf; split_ifs <;> first | decide | omega)
    | sdKVWrite ik₂ s₂ hik₂ hs₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSB1₂ hEB1₂ =>
      by_cases heq : ik₁ = ik₂
      · subst heq
        have haddr_ne : sdVKAddr (if ik₁ = 0 then 44032 else 76800) s₁ t₁ p₁ ≠
            sdVKAddr (if ik₁ = 0 then 44032 else 76800) s₂ t₂ p₂ := by
          intro h
          obtain ⟨rfl, rfl, rfl⟩ := sdVKAddr_injective hs₁ htl₁ hth₁ hp₁ hs₂ htl₂ hth₂ hp₂ h
          exact hne (by simp [hi₁, hi₂, hit₁, hit₂])
        have hpr₁ := sdVKAddr_props (if ik₁ = 0 then 44032 else 76800) s₁ t₁ p₁ (by split_ifs <;> decide) hs₁ htl₁ hth₁ hp₁
        have hpr₂ := sdVKAddr_props (if ik₁ = 0 then 44032 else 76800) s₂ t₂ p₂ (by split_ifs <;> decide) hs₂ htl₂ hth₂ hp₂
        exact Or.inr fun a b ha hb => by
          have h₁' := had₁ a ha; have h₂' := had₂ b hb
          by_cases hik0 : ik₁ = 0 <;> simp only [hik0, ↓reduceIte] at h₁' h₂' hpr₁ hpr₂ haddr_ne <;>
            exact disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact hcross hb₁ (fun b h => inBuf_sdKVWrite hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by unfold kvBuf; split_ifs <;> first | decide | omega)
    | sdKVRead ik₂ hik₂ hw₂ has₂ hB₂ had₂ hSB1₂ =>
      by_cases heq : ik₁ = ik₂
      · subst heq
        obtain ⟨an₁, han₁, hpf₁, e₁, hc₁', hn₁, hm₁⟩ := hEB1₁
        obtain ⟨an₂, han₂, e₂, _, hw₂', hn₂, hm₂⟩ := hSB1₂
        exact Or.inl (Or.inr (Or.inl (h_one_hop_eq (by decide) rfl ⟨an₁, han₁, an₂, han₂, Or.inr (Or.inr hpf₁), ⟨e₁, hc₁', hn₁, hm₁⟩, ⟨e₂, hw₂', hn₂, hm₂⟩⟩)))
      · exact hcross hb₁ (fun b h => inBuf_sdKVRead hB₂ (had₂ b h)) (by unfold kvBuf; split_ifs <;> first | decide | omega)
    | sdSWrite st₂ s₂ q₂ hst₂ hs₂ hq₂ hpar₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSQ₂ hEB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSWrite hst₂ hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSRead st₂ q₂ hst₂ hq₂ hpar₂ hw₂ has₂ hB₂ had₂ hSB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSRead hst₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQWrite wg₂ s₂ q₂ hwg₂ hs₂ hq₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSW₂ hEA₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQWrite hwg₂ hs₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQRead wg₂ q₂ hwg₂ hq₂ hw₂ has₂ hB₂ had₂ hSA₂ hEW₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQRead hwg₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
  | sdKVRead ik₁ hik₁ hw₁ has₁ hB₁ had₁ hSB1₁ =>
    have hb₁ := fun a h => inBuf_sdKVRead hB₁ (had₁ a h)
    cases hc₂ with
    | qPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | qPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | oPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sKVWrite ik₂ h₂ hik₂ hh₂ ht₂ hpt₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hE₂ =>
      by_cases heq : ik₁ = ik₂
      · subst heq
        obtain ⟨an₂, han₂, hpf₂, e₂, hc₂', hn₂, hm₂⟩ := hE₂
        obtain ⟨an₁, han₁, e₁, he₁, hw₁', hn₁, hm₁⟩ := hSB1₁
        exact Or.inl (Or.inr (Or.inr (syncModelOrdered_of_dlf han₂ han₁ (Or.inr (Or.inr hpf₂)) hm₂ hm₁
          (h_sKV_to_bar1 (by split_ifs <;> omega) he₁.1 he₁.2 hc₂' hn₂ hw₁' hn₁))))
      · exact hcross hb₁ (fun b h => inBuf_sKVWrite hik₂ hh₂ hB₂ (had₂ b h)) (by unfold kvBuf; split_ifs <;> first | decide | omega)
    | sKVRead ik₂ hik₂ hw₂ has₂ had₂ hS₂ hEB1₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdKVWrite ik₂ s₂ hik₂ hs₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSB1₂ hEB1₂ =>
      by_cases heq : ik₁ = ik₂
      · subst heq
        obtain ⟨an₂, han₂, hpf₂, e₂, hc₂', hn₂, hm₂⟩ := hEB1₂
        obtain ⟨an₁, han₁, e₁, _, hw₁', hn₁, hm₁⟩ := hSB1₁
        exact Or.inl (Or.inr (Or.inr (h_one_hop_eq (by decide) rfl ⟨an₂, han₂, an₁, han₁, Or.inr (Or.inr hpf₂), ⟨e₂, hc₂', hn₂, hm₂⟩, ⟨e₁, hw₁', hn₁, hm₁⟩⟩)))
      · exact hcross hb₁ (fun b h => inBuf_sdKVWrite hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by unfold kvBuf; split_ifs <;> first | decide | omega)
    | sdKVRead ik₂ hik₂ hw₂ has₂ hB₂ had₂ hSB1₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdSWrite st₂ s₂ q₂ hst₂ hs₂ hq₂ hpar₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSQ₂ hEB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSWrite hst₂ hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSRead st₂ q₂ hst₂ hq₂ hpar₂ hw₂ has₂ hB₂ had₂ hSB5₂ hEQ₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdQWrite wg₂ s₂ q₂ hwg₂ hs₂ hq₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSW₂ hEA₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQWrite hwg₂ hs₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQRead wg₂ q₂ hwg₂ hq₂ hw₂ has₂ hB₂ had₂ hSA₂ hEW₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
  | sdSWrite st₁ s₁ q₁ hst₁ hs₁ hq₁ hpar₁ htl₁ hth₁ hp₁ hit₁ hi₁ hw₁ has₁ hB₁ had₁ hSQ₁ hEB5₁ hEQ₁ =>
    have hb₁ := fun a h => inBuf_sdSWrite hst₁ hs₁ htl₁ hth₁ hp₁ hB₁ (had₁ a h)
    cases hc₂ with
    | qPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | qPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeRead hst₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeRead hst₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVWrite ik₂ h₂ hik₂ hh₂ ht₂ hpt₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_sKVWrite hik₂ hh₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVRead ik₂ hik₂ hw₂ has₂ had₂ hS₂ hEB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sKVRead (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdKVWrite ik₂ s₂ hik₂ hs₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSB1₂ hEB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdKVWrite hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdKVRead ik₂ hik₂ hw₂ has₂ hB₂ had₂ hSB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdKVRead hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSWrite st₂ s₂ q₂ hst₂ hs₂ hq₂ hpar₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSQ₂ hEB5₂ hEQ₂ =>
      by_cases hst : st₁ = st₂
      · subst hst
        rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
        · obtain ⟨an₁, han₁, hpf₁, e₁, eM, hm₁, hbef₁, hcM, hnM⟩ := hEQ₁
          obtain ⟨an₂, han₂, e₂, hw₂', hn₂, hm₂⟩ := hSQ₂
          have hbef₂ := h_mbarQ_chain hpar₁ hpar₂ hlt hq₂ hcM hnM hw₂' hn₂
          exact Or.inl (Or.inr (Or.inl (syncModelOrdered_of_dlf han₁ han₂ (Or.inr (Or.inr hpf₁)) hm₁ hm₂ (hbef₁.trans hbef₂))))
        · subst heq
          have haddr_ne : sdSAddr st₁ s₁ t₁ p₁ ≠ sdSAddr st₁ s₂ t₂ p₂ := by
            intro h
            obtain ⟨rfl, rfl, rfl⟩ := sdSAddr_injective hs₁ htl₁ hth₁ hp₁ hs₂ htl₂ hth₂ hp₂ h
            exact hne (by simp [hi₁, hi₂, hit₁, hit₂])
          have hpr₁ := sdSAddr_props st₁ s₁ t₁ p₁ hst₁ hs₁ htl₁ hth₁ hp₁
          have hpr₂ := sdSAddr_props st₁ s₂ t₂ p₂ hst₁ hs₂ htl₂ hth₂ hp₂
          exact Or.inr fun a b ha hb => by
            have h₁' := had₁ a ha; have h₂' := had₂ b hb
            exact disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · obtain ⟨an₂, han₂, hpf₂, e₂, eM, hm₂, hbef₁, hcM, hnM⟩ := hEQ₂
          obtain ⟨an₁, han₁, e₁, hw₁', hn₁, hm₁⟩ := hSQ₁
          have hbef₂ := h_mbarQ_chain hpar₂ hpar₁ hgt hq₁ hcM hnM hw₁' hn₁
          exact Or.inl (Or.inr (Or.inr (syncModelOrdered_of_dlf han₂ han₁ (Or.inr (Or.inr hpf₂)) hm₂ hm₁ (hbef₁.trans hbef₂))))
      · exact hcross hb₁ (fun b h => inBuf_sdSWrite hst₂ hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by unfold sdSBuf; split_ifs <;> first | decide | omega)
    | sdSRead st₂ q₂ hst₂ hq₂ hpar₂ hw₂ has₂ hB₂ had₂ hSB5₂ hEQ₂ =>
      by_cases hst : st₁ = st₂
      · subst hst
        by_cases hle : q₁ ≤ q₂
        · obtain ⟨an₁, han₁, hpf₁, e₁, hc₁', hn₁, hm₁⟩ := hEB5₁
          obtain ⟨an₂, han₂, e₂, he₂, hw₂', hn₂, hm₂⟩ := hSB5₂
          exact Or.inl (Or.inr (Or.inl (h_one_hop_bar (by decide) (by omega)
            ⟨an₁, han₁, an₂, han₂, Or.inr (Or.inr hpf₁), ⟨e₁, hc₁', hn₁, hm₁⟩,
             ⟨e₂, hw₂', hn₂, fun _ => by
               obtain ⟨i₀, hi₀⟩ := (consProg_mem_bar5 (n := n) (t := e₂.1.1) (q := q₁) he₂.1 he₂.2 hq₁).2
               exact ⟨i₀, _, hi₀⟩, hm₂⟩⟩)))
        · obtain ⟨an₂, han₂, e₂, eM, hm₂, hbef₁, hcM, hnM⟩ := hEQ₂
          obtain ⟨an₁, han₁, e₁, hw₁', hn₁, hm₁⟩ := hSQ₁
          have hbef₂ := h_mbarQ_chain hpar₂ hpar₁ (by omega) hq₁ hcM hnM hw₁' hn₁
          exact Or.inl (Or.inr (Or.inr (syncModelOrdered_of_dlf han₂ han₁ (Or.inr (Or.inl has₂)) hm₂ hm₁ (hbef₁.trans hbef₂))))
      · exact hcross hb₁ (fun b h => inBuf_sdSRead hst₂ hB₂ (had₂ b h)) (by unfold sdSBuf; split_ifs <;> first | decide | omega)
    | sdQWrite wg₂ s₂ q₂ hwg₂ hs₂ hq₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSW₂ hEA₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQWrite hwg₂ hs₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQRead wg₂ q₂ hwg₂ hq₂ hw₂ has₂ hB₂ had₂ hSA₂ hEW₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQRead hwg₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
  | sdSRead st₁ q₁ hst₁ hq₁ hpar₁ hw₁ has₁ hB₁ had₁ hSB5₁ hEQ₁ =>
    have hb₁ := fun a h => inBuf_sdSRead hst₁ hB₁ (had₁ a h)
    cases hc₂ with
    | qPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | qPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | oPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sKVWrite ik₂ h₂ hik₂ hh₂ ht₂ hpt₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_sKVWrite hik₂ hh₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVRead ik₂ hik₂ hw₂ has₂ had₂ hS₂ hEB1₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdKVWrite ik₂ s₂ hik₂ hs₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSB1₂ hEB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdKVWrite hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdKVRead ik₂ hik₂ hw₂ has₂ hB₂ had₂ hSB1₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdSWrite st₂ s₂ q₂ hst₂ hs₂ hq₂ hpar₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSQ₂ hEB5₂ hEQ₂ =>
      by_cases hst : st₁ = st₂
      · subst hst
        by_cases hle : q₂ ≤ q₁
        · obtain ⟨an₂, han₂, hpf₂, e₂, hc₂', hn₂, hm₂⟩ := hEB5₂
          obtain ⟨an₁, han₁, e₁, he₁, hw₁', hn₁, hm₁⟩ := hSB5₁
          exact Or.inl (Or.inr (Or.inr (h_one_hop_bar (by decide) (by omega)
            ⟨an₂, han₂, an₁, han₁, Or.inr (Or.inr hpf₂), ⟨e₂, hc₂', hn₂, hm₂⟩,
             ⟨e₁, hw₁', hn₁, fun _ => by
               obtain ⟨i₀, hi₀⟩ := (consProg_mem_bar5 (n := n) (t := e₁.1.1) (q := q₂) he₁.1 he₁.2 hq₂).2
               exact ⟨i₀, _, hi₀⟩, hm₁⟩⟩)))
        · obtain ⟨an₁, han₁, e₁, eM, hm₁, hbef₁, hcM, hnM⟩ := hEQ₁
          obtain ⟨an₂, han₂, e₂, hw₂', hn₂, hm₂⟩ := hSQ₂
          have hbef₂ := h_mbarQ_chain hpar₁ hpar₂ (by omega) hq₂ hcM hnM hw₂' hn₂
          exact Or.inl (Or.inr (Or.inl (syncModelOrdered_of_dlf han₁ han₂ (Or.inr (Or.inl has₁)) hm₁ hm₂ (hbef₁.trans hbef₂))))
      · exact hcross hb₁ (fun b h => inBuf_sdSWrite hst₂ hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by unfold sdSBuf; split_ifs <;> first | decide | omega)
    | sdSRead st₂ q₂ hst₂ hq₂ hpar₂ hw₂ has₂ hB₂ had₂ hSB5₂ hEQ₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdQWrite wg₂ s₂ q₂ hwg₂ hs₂ hq₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSW₂ hEA₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdQWrite hwg₂ hs₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQRead wg₂ q₂ hwg₂ hq₂ hw₂ has₂ hB₂ had₂ hSA₂ hEW₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
  | sdQWrite wg₁ s₁ q₁ hwg₁ hs₁ hq₁ htl₁ hth₁ hp₁ hit₁ hi₁ hw₁ has₁ hB₁ had₁ hSW₁ hEA₁ =>
    have hb₁ := fun a h => inBuf_sdQWrite hwg₁ hs₁ hB₁ (had₁ a h)
    cases hc₂ with
    | qPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | qPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeRead hst₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeRead hst₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVWrite ik₂ h₂ hik₂ hh₂ ht₂ hpt₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_sKVWrite hik₂ hh₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVRead ik₂ hik₂ hw₂ has₂ had₂ hS₂ hEB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sKVRead (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdKVWrite ik₂ s₂ hik₂ hs₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSB1₂ hEB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdKVWrite hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdKVRead ik₂ hik₂ hw₂ has₂ hB₂ had₂ hSB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdKVRead hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSWrite st₂ s₂ q₂ hst₂ hs₂ hq₂ hpar₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSQ₂ hEB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSWrite hst₂ hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSRead st₂ q₂ hst₂ hq₂ hpar₂ hw₂ has₂ hB₂ had₂ hSB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSRead hst₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdQWrite wg₂ s₂ q₂ hwg₂ hs₂ hq₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSW₂ hEA₂ =>
      by_cases hwg : wg₁ = wg₂
      · subst hwg
        rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
        · obtain ⟨an₁, han₁, hpf₁, e₁, hc₁', hn₁, hm₁⟩ := hEA₁
          obtain ⟨an₂, han₂, e₂, _, hw₂', hn₂, hm₂⟩ := hSW₂
          exact Or.inl (Or.inr (Or.inl (syncModelOrdered_of_dlf han₁ han₂ (Or.inr (Or.inr hpf₁)) hm₁ hm₂
            (h_sdQ_WW hlt hq₂ hc₁' hn₁ hw₂' hn₂))))
        · subst heq
          by_cases hsame : s₁ = s₂ ∧ t₁ = t₂
          · obtain ⟨rfl, rfl⟩ := hsame; exact absurd (by simp [hi₁, hi₂, hp₁, hp₂, hit₁, hit₂]) hne
          · exact Or.inr fun a b ha hb => by
              have h₁' := had₁ a ha; have h₂' := had₂ b hb
              exact disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · obtain ⟨an₂, han₂, hpf₂, e₂, hc₂', hn₂, hm₂⟩ := hEA₂
          obtain ⟨an₁, han₁, e₁, _, hw₁', hn₁, hm₁⟩ := hSW₁
          exact Or.inl (Or.inr (Or.inr (syncModelOrdered_of_dlf han₂ han₁ (Or.inr (Or.inr hpf₂)) hm₂ hm₁
            (h_sdQ_WW hgt hq₁ hc₂' hn₂ hw₁' hn₁))))
      · exact hcross hb₁ (fun b h => inBuf_sdQWrite hwg₂ hs₂ hB₂ (had₂ b h)) (by unfold sdQBuf; split_ifs <;> first | decide | omega)
    | sdQRead wg₂ q₂ hwg₂ hq₂ hw₂ has₂ hB₂ had₂ hSA₂ hEW₂ =>
      by_cases hwg : wg₁ = wg₂
      · subst hwg
        by_cases hle : q₁ ≤ q₂
        · obtain ⟨an₁, han₁, hpf₁, e₁, hc₁', hn₁, hm₁⟩ := hEA₁
          obtain ⟨an₂, han₂, e₂, he₂, hw₂', hn₂, hm₂⟩ := hSA₂
          exact Or.inl (Or.inr (Or.inl (h_one_hop_bar (by split_ifs <;> decide) (by omega)
            ⟨an₁, han₁, an₂, han₂, Or.inr (Or.inr hpf₁), ⟨e₁, hc₁', hn₁, hm₁⟩,
             ⟨e₂, hw₂', hn₂, fun _ => by
               by_cases hwg0 : wg₁ = 0
               · simp only [hwg0, ↓reduceIte]
                 obtain ⟨i₀, hi₀⟩ := (g2Prog_mem_barA (n := n) (t := e₂.1.1) (q := q₁) he₂.1 he₂.2 hq₁).1
                 exact ⟨i₀, _, hi₀⟩
               · simp only [hwg0, ↓reduceIte]
                 obtain ⟨i₀, hi₀⟩ := (g2Prog_mem_barA (n := n) (t := e₂.1.1) (q := q₁) he₂.1 he₂.2 hq₁).2
                 exact ⟨i₀, _, hi₀⟩, hm₂⟩⟩)))
        · obtain ⟨an₂, han₂, e₂, hc₂', hn₂, hm₂⟩ := hEW₂ (by omega)
          obtain ⟨an₁, han₁, e₁, he₁, hw₁', hn₁, hm₁⟩ := hSW₁
          exact Or.inl (Or.inr (Or.inr (h_one_hop_bar (by split_ifs <;> decide) (by omega)
            ⟨an₂, han₂, an₁, han₁, Or.inr (Or.inl has₂), ⟨e₂, hc₂', hn₂, hm₂⟩,
             ⟨e₁, hw₁', hn₁, fun _ => by
               obtain ⟨i₀, hi₀⟩ := consProg_mem_barW (n := n) (t := e₁.1.1) (q := q₂ + 1) (by omega) (by omega) (by omega)
               exact ⟨i₀, _, by simpa [he₁, show (t₁ < 256) ↔ wg₁ = 0 by omega] using hi₀⟩, hm₁⟩⟩)))
      · exact hcross hb₁ (fun b h => inBuf_sdQRead hwg₂ hB₂ (had₂ b h)) (by unfold sdQBuf; split_ifs <;> first | decide | omega)
  | sdQRead wg₁ q₁ hwg₁ hq₁ hw₁ has₁ hB₁ had₁ hSA₁ hEW₁ =>
    have hb₁ := fun a h => inBuf_sdQRead hwg₁ hB₁ (had₁ a h)
    cases hc₂ with
    | qPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_qPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | qPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | oPipeWrite st₂ k₂ s₂ hst₂ hk₂ hs₂ hp₂ ht₂ hpt₂ hi₂ hw₂ has₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂ =>
      exact hcross hb₁ (fun b h => inBuf_oPipeWrite hst₂ hk₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | oPipeRead st₂ s₂ hst₂ hs₂ hp₂ hw₂ had₂ hS₂ hE₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sKVWrite ik₂ h₂ hik₂ hh₂ ht₂ hpt₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hE₂ =>
      exact hcross hb₁ (fun b h => inBuf_sKVWrite hik₂ hh₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sKVRead ik₂ hik₂ hw₂ has₂ had₂ hS₂ hEB1₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdKVWrite ik₂ s₂ hik₂ hs₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSB1₂ hEB1₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdKVWrite hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdKVRead ik₂ hik₂ hw₂ has₂ hB₂ had₂ hSB1₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdSWrite st₂ s₂ q₂ hst₂ hs₂ hq₂ hpar₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSQ₂ hEB5₂ hEQ₂ =>
      exact hcross hb₁ (fun b h => inBuf_sdSWrite hst₂ hs₂ htl₂ hth₂ hp₂ hB₂ (had₂ b h)) (by dsimp only [qPipeBuf, oPipeBuf, kvBuf, sdSBuf, sdQBuf]; split_ifs <;> decide)
    | sdSRead st₂ q₂ hst₂ hq₂ hpar₂ hw₂ has₂ hB₂ had₂ hSB5₂ hEQ₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h
    | sdQWrite wg₂ s₂ q₂ hwg₂ hs₂ hq₂ htl₂ hth₂ hp₂ hit₂ hi₂ hw₂ has₂ hB₂ had₂ hSW₂ hEA₂ =>
      by_cases hwg : wg₁ = wg₂
      · subst hwg
        by_cases hle : q₂ ≤ q₁
        · obtain ⟨an₂, han₂, hpf₂, e₂, hc₂', hn₂, hm₂⟩ := hEA₂
          obtain ⟨an₁, han₁, e₁, he₁, hw₁', hn₁, hm₁⟩ := hSA₁
          exact Or.inl (Or.inr (Or.inr (h_one_hop_bar (by split_ifs <;> decide) (by omega)
            ⟨an₂, han₂, an₁, han₁, Or.inr (Or.inr hpf₂), ⟨e₂, hc₂', hn₂, hm₂⟩,
             ⟨e₁, hw₁', hn₁, fun _ => by
               by_cases hwg0 : wg₁ = 0
               · simp only [hwg0, ↓reduceIte]
                 obtain ⟨i₀, hi₀⟩ := (g2Prog_mem_barA (n := n) (t := e₁.1.1) (q := q₂) he₁.1 he₁.2 hq₂).1
                 exact ⟨i₀, _, hi₀⟩
               · simp only [hwg0, ↓reduceIte]
                 obtain ⟨i₀, hi₀⟩ := (g2Prog_mem_barA (n := n) (t := e₁.1.1) (q := q₂) he₁.1 he₁.2 hq₂).2
                 exact ⟨i₀, _, hi₀⟩, hm₁⟩⟩)))
        · obtain ⟨an₁, han₁, e₁, hc₁', hn₁, hm₁⟩ := hEW₁ (by omega)
          obtain ⟨an₂, han₂, e₂, he₂, hw₂', hn₂, hm₂⟩ := hSW₂
          exact Or.inl (Or.inr (Or.inl (h_one_hop_bar (by split_ifs <;> decide) (by omega)
            ⟨an₁, han₁, an₂, han₂, Or.inr (Or.inl has₁), ⟨e₁, hc₁', hn₁, hm₁⟩,
             ⟨e₂, hw₂', hn₂, fun _ => by
               obtain ⟨i₀, hi₀⟩ := consProg_mem_barW (n := n) (t := e₂.1.1) (q := q₁ + 1) (by omega) (by omega) (by omega)
               exact ⟨i₀, _, by simpa [he₂, show (t₂ < 256) ↔ wg₁ = 0 by omega] using hi₀⟩, hm₂⟩⟩)))
      · exact hcross hb₁ (fun b h => inBuf_sdQWrite hwg₂ hs₂ hB₂ (had₂ b h)) (by unfold sdQBuf; split_ifs <;> first | decide | omega)
    | sdQRead wg₂ q₂ hwg₂ hq₂ hw₂ has₂ hB₂ had₂ hSA₂ hEW₂ =>
      rcases hwr with h | h <;> simp only [hw₁, hw₂] at h <;> cases h

/-- Intra-CTA shared-memory Data-Race-Freedom across all 458 × 458 pairs of `summary.sharedAccesses`. -/
theorem shared_drf :
    summary.SharedDataRaceFree (memSpec (𝕜 := ℝ)) params binding DLF.SafeTmaLaunch := by
  intro i _ j _
  unfold DrfSummary.SharedPairSafe
  cases ha₁ : summary.sharedAccesses[i]? with
  | none => trivial
  | some a₁ =>
    cases ha₂ : summary.sharedAccesses[j]? with
    | none => trivial
    | some a₂ =>
      intro hwr L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne
      have hL_dlf : DLF.summary.LaunchFits (memSpec (𝕜 := ℝ)).block L := by rwa [← sync_eq]
      have hcuts_dlf : DLF.summary.CutValSatisfies L M₀ cuts := by rwa [← sync_eq]
      obtain ⟨z0, hload0, hz0_lo, hz0_hi⟩ := extract_param0_pos hL_dlf hpre
      have hp0 : ∀ t, cutThreadEnv cuts L cid t (.param 0 .w32) = some (.int z0) := fun t => by
        simp [cutThreadEnv, withCutVal, threadEnv, hload0]
      have htid : ∀ t, cutThreadEnv cuts L cid t .tid = some (.int (t : ℤ)) := fun t => by
        simp [cutThreadEnv, withCutVal, threadEnv]
      obtain ⟨z3, ht3_0, hz3_lo, hz3_hi, hz3_s_lo, hz3_s_hi⟩ :=
        DLF.eval_t3_bounded (hp0 0) (by omega) (by omega)
      set n : Nat := if ({ basic := Basic.s, width := Width.w32 } : ITy).read z3 < 1 then 0
        else (({ basic := Basic.s, width := Width.w32 } : ITy).read z3).toNat
      have hn_hi : n ≤ 26843547 := by dsimp [n]; split_ifs <;> omega
      have hn1 : 1 ≤ n := by
        have ht3_pos : 1 ≤ ({ basic := Basic.s, width := Width.w32 } : ITy).read z3 := by
          unfold DLF.t3 at ht3_0
          have hv0 : evalInt (cutThreadEnv cuts L cid 0) M₀ (.var (.param 0 .w32)) = some z0 := evalInt_var_int (hp0 0)
          have h0 : evalInt (cutThreadEnv cuts L cid 0) M₀ DLF.t0 =
              some ((z0 * 1717986919 / 4294967296) % 4294967296) :=
            evalInt_ibin hv0 (evalInt_const _ _ 1717986919) (by
              simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
                toSigned_w32_nonneg (z := z0) (by omega) (by omega),
                show toSigned .w32 1717986919 = 1717986919 by decide,
                show (2 : ℤ) ^ 32 = 4294967296 by decide, Option.map_some, Option.some.injEq])
          have hq_lo : 0 ≤ z0 * 1717986919 / 4294967296 := by omega
          have hq_hi : z0 * 1717986919 / 4294967296 < 2 ^ 31 := by omega
          have hq_mod : (z0 * 1717986919 / 4294967296) % 4294967296 = z0 * 1717986919 / 4294967296 :=
            Int.emod_eq_of_lt hq_lo (by omega)
          rw [hq_mod] at h0
          set q0 := z0 * 1717986919 / 4294967296
          have h1 : evalInt (cutThreadEnv cuts L cid 0) M₀ DLF.t1 = some (q0 / 32) := by
            unfold DLF.t1
            have hs5 : evalInt (cutThreadEnv cuts L cid 0) M₀ (.app2 (.shr ⟨.s, .w32⟩) DLF.t0 (.const 5)) = some (q0 / 32) :=
              evalInt_shr h0 (evalInt_const _ _ 5) (by
                simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte,
                  toSigned_w32_nonneg (z := q0) (by omega) (by omega),
                  show min (5 : ℤ).toNat 32 = 5 by decide, Option.some.injEq]
                exact Int.emod_eq_of_lt (by omega) (by omega))
            have hs31 : evalInt (cutThreadEnv cuts L cid 0) M₀ (.app2 (.shr ⟨.u, .w32⟩) DLF.t0 (.const 31)) = some 0 :=
              evalInt_shr h0 (evalInt_const _ _ 31) (by
                simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte,
                  show min (31 : ℤ).toNat 32 = 31 by decide, Option.some.injEq]
                have : q0 / 2 ^ 31 = 0 := by omega
                rw [this]; decide)
            exact evalInt_ibin hs5 hs31 (by
              simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
                toSigned_w32_nonneg (z := q0 / 32) (by omega) (by omega),
                show toSigned .w32 0 = 0 by decide, add_zero, Option.map_some, Option.some.injEq]
              exact Int.emod_eq_of_lt (by omega) (by omega))
          have h2 : evalInt (cutThreadEnv cuts L cid 0) M₀ DLF.t2 = some (if z0 ≠ (q0 / 32) * 80 then 1 else 0) := by
            unfold DLF.t2
            have hgt : evalInt (cutThreadEnv cuts L cid 0) M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 4294967295)) = some 1 :=
              evalInt_setp hv0 (evalInt_const _ _ 4294967295) (by
                simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte,
                  toSigned_w32_nonneg (z := z0) (by omega) (by omega),
                  show toSigned .w32 4294967295 = -1 by decide, Cmp.eval, decide_eq_true_eq, Option.some.injEq]; split_ifs <;> omega)
            have hmul : evalInt (cutThreadEnv cuts L cid 0) M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) DLF.t1 (.const 80)) = some ((q0 / 32) * 80) :=
              evalInt_ibin h1 (evalInt_const _ _ 80) (by
                simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
                  toSigned_w32_nonneg (z := q0 / 32) (by omega) (by omega),
                  show toSigned .w32 80 = 80 by decide, Option.map_some, Option.some.injEq]
                exact Int.emod_eq_of_lt (by omega) (by omega))
            have hne80 : evalInt (cutThreadEnv cuts L cid 0) M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.param 0 .w32))
                (.app2 (.ibin .mulLo ⟨.s, .w32⟩) DLF.t1 (.const 80))) = some (if z0 ≠ (q0 / 32) * 80 then 1 else 0) :=
              evalInt_setp hv0 hmul (by
                simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq, Option.some.injEq])
            have hand := evalInt_pbin_and hgt hne80
            rw [evalInt_selp hand (evalInt_const _ _ 1) (evalInt_const _ _ 0), Option.some.injEq]
            split_ifs <;> simp_all
          have h3 : evalInt (cutThreadEnv cuts L cid 0) M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) DLF.t1 DLF.t2) =
              some (q0 / 32 + if z0 ≠ (q0 / 32) * 80 then 1 else 0) :=
            evalInt_ibin h1 h2 (by
              simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
                toSigned_w32_nonneg (z := q0 / 32) (by omega) (by omega),
                Option.map_some, Option.some.injEq]
              split_ifs
              · rw [show toSigned .w32 1 = 1 by decide, Int.emod_eq_of_lt (by omega) (by omega)]
              · rw [show toSigned .w32 0 = 0 by decide, add_zero, Int.emod_eq_of_lt (by omega) (by omega)])
          rw [h3, Option.some.injEq] at ht3_0; subst ht3_0
          simp only [ITy.read, Width.bits, ↓reduceIte, toSigned]
          split_ifs <;> omega
        dsimp [n]; split_ifs <;> omega
      have ht_all : ∀ t,
          evalInt (cutThreadEnv cuts L cid t) M₀ DLF.t39 = some (if 1 ≤ n then 1 else 0) ∧
          evalInt (cutThreadEnv cuts L cid t) M₀ DLF.t4 = some (if 2 ≤ n then 1 else 0) ∧
          (1 ≤ n → evalInt (cutThreadEnv cuts L cid t) M₀ DLF.t42 = some (n : ℤ)) ∧
          (2 ≤ n → evalInt (cutThreadEnv cuts L cid t) M₀ DLF.t7 = some ((n - 1 : Nat) : ℤ)) := fun t => by
        have ht3_eq : evalInt (cutThreadEnv cuts L cid t) M₀ DLF.t3 = some z3 := by
          rw [DLF.evalVal_t3_eq (env2 := cutThreadEnv cuts L cid 0) (by rw [hp0 t, hp0 0])]; exact ht3_0
        have htr := DLF.eval_trip_terms ht3_eq hz3_lo hz3_hi hz3_s_lo hz3_s_hi
        exact ⟨htr.1, htr.2.1, htr.2.2.1, htr.2.2.2.1⟩
      obtain ⟨hsz, hths⟩ := DLF.ths_spec hSafe hn_hi
        (fun t => (ht_all t).1) (fun t => (ht_all t).2.1)
        (fun t => (ht_all t).2.2.1) (fun t => (ht_all t).2.2.2)
      obtain ⟨hE, hN, hG1, _, hNCW, hW⟩ := DLF.dlf_six_conditions L M₀ sz s inp cuts cid hSafe hL_dlf hM hSpec hpre hcuts_dlf hcid
      have hc₁ := classify_occ hz0_lo hz0_hi hp0 htid ht3_0 hz3_lo hz3_hi hz3_s_lo hz3_s_hi rfl hn1 hn_hi hsz hths hNCW ha₁ hocc₁
      have hc₂ := classify_occ hz0_lo hz0_hi hp0 htid ht3_0 hz3_lo hz3_hi hz3_s_lo hz3_s_hi rfl hn1 hn_hi hsz hths hNCW ha₂ hocc₂
      rcases shared_drf_from_classify hn1 hsz hths hE hN hG1 hNCW hW hwr hne hc₁ hc₂ with hord | hdisj
      · exact Or.inl hord
      · exact Or.inr fun a b ha hb => Or.inl (hdisj a b ha hb)

end SharedDrf

/-! ## 7. Master Concrete Kernel Data-Race-Freedom & DRF-SC Theorem -/

/-- Concrete kernel-instantiated Data-Race-Freedom & DRF-SC theorem for Hopper
`FlashAttentionBackwardSm90` (`c5dd280e2d`): proves CTA synchronization deadlock-freedom,
intra-CTA shared-memory data-race-freedom (all 458 × 458 access pairs across `sLSE`, `sdPsum`,
`sQ`, `sV`/`sdV`, `sK`/`sdK`, `sdO`, `sdS`, `sdQ`), inter-CTA & intra-CTA global `OneWriter`
freedom (`mdQaccum`, `mdK`, `mdV`), and end-to-end PTX weak-memory DRF-SC across all valid
launches satisfying `DLF.SafeTmaLaunch`. -/
theorem drf_holds :
    summary.DataRaceFreeUnder (memSpec (𝕜 := ℝ)) params binding DLF.SafeTmaLaunch :=
  summary.dataRaceFreeUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

#print axioms cta_sync_deadlock_free
#print axioms global_one_writer
#print axioms shared_drf
#print axioms drf_holds

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_sm.c5dd280e2d.DRF

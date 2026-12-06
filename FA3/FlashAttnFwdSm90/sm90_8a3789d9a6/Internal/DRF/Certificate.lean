import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DRF.Summary
import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DLF.Certificate
import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DRF.SoundCore
import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DRF.AccessChecks
import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DRF.TaggedHb

/-! Standalone, `ProofCore`-only Data-Race-Freedom & DRF-SC proof instantiating
this kernel's concrete `summary` (`sync`, `sharedAccesses`, `globalWrites`) via
genuine `SyncModel.Before` proof-tracking (`TaggedHb` + `SoundCore` + `AccessChecks`,
zero `Check`, zero `HB`, zero SMT, zero `sorryAx`, zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 2000000
set_option maxHeartbeats 32000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf PtxSem.Symbolic.Reconstruct.DlfDrf.DlfSummary
open PtxSem.Symbolic.Reconstruct.DlfDrf.DrfSummary (BenignSharedOverlap)
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnFwdSm90INS1_25CollectiveMainloopFwdSm90ILi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi128EEENS7_ILi224EEESA_EEELi128ENS_12float_e4m3_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEENS1_21CollectiveEpilogueFwdINS6_IJSA_SA_SB_EEES9_NS_10bfloat16_tESF_Li256ELb0ELb0ELb0ELb1EEENS1_29StaticPersistentTileSchedulerILb0EEEEEEEEEvNT_6ParamsE
open FA_3.FlashAttnFwdSm90.«8a3789d9a6».DLF (FwdSafe FwdParams BaseEnv ACtx AVal evalA evalAC ACtxMatches
  EnvMatches baseEnv_of_safe envMatches_of_base evalIntExt_of_evalA groupIdxOfTid mkLin mkLin_isExact mkLin_evalZ)
open FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF.SoundCore
open FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF.TaggedHb

namespace FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF

private abbrev dSum : DlfSummary := FA_3.FlashAttnFwdSm90.«8a3789d9a6».DLF.summary
private abbrev AC := AccessChecks.AccCls

/-! ### Part 1: CTA Sync Deadlock Freedom & Global One-Writer -/

theorem cta_sync_six_conditions :
    summary.sync.AllCtasConditionsHoldHB (memSpec (𝕜 := ℝ)) params binding FwdSafe :=
  DlfSummary.allCtasConditionsHoldHB_of_syncEq rfl rfl rfl rfl rfl rfl rfl rfl rfl
    FA_3.FlashAttnFwdSm90.«8a3789d9a6».DLF.dlf_six_conditions

theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding FwdSafe :=
  DlfSummary.allCtasDeadlockFree_of_conditionsHB cta_sync_six_conditions

private theorem global_writes_checked :
    DrfSummary.checkGlobalWritesUniformSpanBytes summary.structuralView = true := by decide +kernel

private theorem hbuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ (sz : (memSpec (𝕜 := 𝕜)).Sizes) layout,
      ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjoint layout.outputs = true := by
  intro sz layout hlay
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90.FlashAttnFwdSm90_spec] at sz hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq; rfl

theorem global_one_writer :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) FwdSafe := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout := fun sz => ⟨_, rfl⟩
  exact summary.globalOneWriter_of_uniformSpanBytes_distinctBuffers hlayout (hbuf_poly (𝕜 := ℝ)) global_writes_checked

/-! ### Part 2: Extended Active Occurrence (`ActiveSharedOccExt`) & Env Helpers -/

/-- Extended active occurrence using `evalIntExt` for both trip counts and guard (non-vacuous for carried terms). -/
def ValidItersExt (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (specIters : List (Nat × SymTerm)) (iters : List (Nat × Nat)) : Prop :=
  iters.map (·.1) = specIters.map (·.1) ∧
  ∀ d trips k, (d, trips) ∈ specIters → (d, k) ∈ iters →
    ∃ n, evalIntExt dSum.carriedFolds true (iterListEnv env iters) M₀ trips = some n ∧ (k : ℤ) < n

def ActiveSharedOccExt (L : Launch ℝ) (cid : Dim3) (M₀ : Mem ℝ) (cuts : CutVal)
    (a : SharedAccessSummary) (t p : Nat) (iters : List (Nat × Nat)) : Prop :=
  t < summary.ntid ∧ p < a.parts ∧
  ValidItersExt (cutThreadEnv cuts L cid t) M₀ a.iters iters ∧
  evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.guard = some 1

private theorem accessValEnv_baseEnv {P : FwdParams} {cuts : CutVal} {L : Launch ℝ} {cid : Dim3}
    {t p : Nat} {iters : List (Nat × Nat)} (hb : BaseEnv P (cutThreadEnv cuts L cid t)) :
    BaseEnv P (accessValEnv cuts L cid t p iters) :=
  { hctaid := hb.hctaid, hncta := hb.hncta, htot := hb.htot, hp376 := hb.hp376,
    hp388 := hb.hp388, hp96 := hb.hp96, htm448 := hb.htm448, htm640 := hb.htm640, htm832 := hb.htm832 }

private theorem iterListEnv_baseEnv {P : FwdParams} {cuts : CutVal} {L : Launch ℝ} {cid : Dim3}
    {t : Nat} {iters : List (Nat × Nat)} (hb : BaseEnv P (cutThreadEnv cuts L cid t)) :
    BaseEnv P (iterListEnv (cutThreadEnv cuts L cid t) iters) :=
  { hctaid := hb.hctaid, hncta := hb.hncta, htot := hb.htot, hp376 := hb.hp376,
    hp388 := hb.hp388, hp96 := hb.hp96, htm448 := hb.htm448, htm640 := hb.htm640, htm832 := hb.htm832 }

private theorem evalIntExt_pbin_and_eq_one {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {l r : SymTerm}
    (h : evalIntExt dSum.carriedFolds true env M₀ (.app2 (.pbin .and) l r) = some 1) :
    evalIntExt dSum.carriedFolds true env M₀ l = some 1 ∧
    evalIntExt dSum.carriedFolds true env M₀ r = some 1 := by
  unfold evalIntExt evalValExt at h ⊢
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalValWith, Option.bind_eq_bind] at h ⊢
  cases hl : evalValWith (evalCarried dSum.carriedFolds env M₀) true env M₀ l with
  | none => rw [hl] at h; cases h
  | some vl =>
    rw [hl] at h; simp only [Option.bind_some] at h
    cases hr : evalValWith (evalCarried dSum.carriedFolds env M₀) true env M₀ r with
    | none => rw [hr] at h; cases h
    | some vr =>
      rw [hr] at h; simp only [Option.bind_some] at h
      cases vl with
      | int zl =>
        cases vr with
        | int zr =>
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some, Option.bind_some] at h
          split_ifs at h with hc
          · simp only [Bool.and_eq_true, beq_iff_eq] at hc
            rw [hc.1, hc.2]; exact ⟨rfl, rfl⟩
          · cases h
        | num _ _ =>
          simp [Fn2.evalVal, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs, Scratch.r, exec,
                Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, upd, beq_iff_eq] at h
        | pair _ _ =>
          simp [Fn2.evalVal, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs, Scratch.r, exec,
                Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, upd, beq_iff_eq] at h
      | num _ _ =>
        simp [Fn2.evalVal, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs, Scratch.r, exec,
              Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, upd, beq_iff_eq] at h
      | pair _ _ =>
        simp [Fn2.evalVal, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs, Scratch.r, exec,
              Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, upd, beq_iff_eq] at h

private theorem tid_eq_zero_of_gi0 {t : Nat} (ht : t < 384) (h : groupIdxOfTid t = 0) : t = 0 := by
  unfold groupIdxOfTid at h; split_ifs at h <;> simp_all <;> omega

private theorem tid_lt_128_of_gi_lt3 {t : Nat} (ht : t < 384) (h : groupIdxOfTid t < 3) : t < 128 := by
  unfold groupIdxOfTid at h; split_ifs at h <;> simp_all <;> omega

private theorem tid_cons_of_gi {t : Nat} (ht : t < 384) (h1 : 3 ≤ groupIdxOfTid t) (h2 : groupIdxOfTid t < 9) :
    128 ≤ t ∧ t < 384 := by
  unfold groupIdxOfTid at h1 h2; split_ifs at h1 h2 <;> simp_all <;> omega

private theorem tid_wg1_of_gi {t : Nat} (ht : t < 384) (h : groupIdxOfTid t = 3 ∨ groupIdxOfTid t = 4) :
    128 ≤ t ∧ t < 256 := by
  unfold groupIdxOfTid at h; split_ifs at h <;> simp_all <;> omega

private theorem tid_wg2_of_gi {t : Nat} (ht : t < 384) (h1 : 5 ≤ groupIdxOfTid t) (h2 : groupIdxOfTid t < 9) :
    256 ≤ t ∧ t < 384 := by
  unfold groupIdxOfTid at h1 h2; split_ifs at h1 h2 <;> simp_all <;> omega

private theorem tid_eq_352_of_gi7 {t : Nat} (ht : t < 384) (h : groupIdxOfTid t = 7) : t = 352 := by
  unfold groupIdxOfTid at h; split_ifs at h <;> simp_all <;> omega

private theorem l0Place_eq (gi : Nat) : AccessChecks.l0Place gi = TaggedHb.l0Place gi := rfl
private theorem l1Place_eq (gi : Nat) : AccessChecks.l1Place gi = TaggedHb.l1Place gi := rfl
private theorem consInnerWg1Pl_eq (gi : Nat) : AccessChecks.consInnerWg1Pl gi = TaggedHb.consInnerWg1Pl gi := rfl
private theorem consTailBar1CPl_eq (gi : Nat) : AccessChecks.consTailBar1CPl gi = TaggedHb.consTailBar1CPl gi := rfl

private def hasTid : SymTerm → Bool
  | .var .tid => true
  | .const _ | .var _ | .unknown => false
  | .app1 _ a => hasTid a
  | .app2 _ a b => hasTid a || hasTid b
  | .app3 _ a b c => hasTid a || hasTid b || hasTid c

private def hasPart : SymTerm → Bool
  | .var .accessPart => true
  | .const _ | .var _ | .unknown => false
  | .app1 _ a => hasPart a
  | .app2 _ a b => hasPart a || hasPart b
  | .app3 _ a b c => hasPart a || hasPart b || hasPart c

private theorem evalPure_noTid_eq {atoms : List (SymTerm × ℤ)} {t₁ t₂ part : Nat} {e : SymTerm}
    (hnt : hasTid e = false) :
    evalPure atoms t₁ part e = evalPure atoms t₂ part e := by
  induction e with
  | const z => rfl
  | unknown => rfl
  | var v => cases v <;> simp [hasTid, evalPure] at hnt ⊢
  | app1 f a iha =>
    simp only [hasTid] at hnt; simp only [evalPure, iha hnt]
  | app2 f a b iha ihb =>
    simp only [hasTid, Bool.or_eq_false_iff] at hnt; simp only [evalPure, iha hnt.1, ihb hnt.2]
  | app3 f a b c iha ihb ihc =>
    simp only [hasTid, Bool.or_eq_false_iff] at hnt; simp only [evalPure, iha hnt.1.1, ihb hnt.1.2, ihc hnt.2]

private theorem evalPure_noPart_eq {atoms : List (SymTerm × ℤ)} {tid p₁ p₂ : Nat} {e : SymTerm}
    (hnp : hasPart e = false) :
    evalPure atoms tid p₁ e = evalPure atoms tid p₂ e := by
  induction e with
  | const z => rfl
  | unknown => rfl
  | var v => cases v <;> simp [hasPart, evalPure] at hnp ⊢
  | app1 f a iha =>
    simp only [hasPart] at hnp; simp only [evalPure, iha hnp]
  | app2 f a b iha ihb =>
    simp only [hasPart, Bool.or_eq_false_iff] at hnp; simp only [evalPure, iha hnp.1, ihb hnp.2]
  | app3 f a b c iha ihb ihc =>
    simp only [hasPart, Bool.or_eq_false_iff] at hnp; simp only [evalPure, iha hnp.1.1, ihb hnp.1.2, ihc hnp.2]

private theorem thm_constAddrs_noTid :
    summary.sharedAccesses.all (fun a =>
      if !a.write && a.engine && a.bytes != 8192 then !hasTid a.addr else true) = true := by decide +kernel

private theorem thm_grpPreds_noPart :
    (List.range 9).all (fun gi => !hasPart (AccessChecks.grpPredOf gi)) = true := by decide +kernel

private theorem thm_iters_noReduce :
    summary.sharedAccesses.all (fun a => a.iters.all fun p => !hasReduce p.2) = true := by decide +kernel

/-! ### Part 3: Concrete Evaluations from `AccessChecks.thm_tripAndGuards` & `thm_grpPreds` -/

private theorem thm_termT328_T0 :
    ([false, true].all fun isN1 => [0, 1].all fun nMod2 =>
      if isN1 && nMod2 != 1 then true
      else
        let ctx : ACtx := { isT0 := true, isN1 := isN1, hasNMod4 := false, hasKMod2 := false, hasEnd := false,
                            hasIter0 := false, hasIter1 := false, nMod4 := nMod2, tidZero := false }
        evalAC ctx AccessChecks.termT328 == some (.const 0)) = true := by decide +kernel

private theorem evalAC_evalIntExt {P : FwdParams} {k m tid : Nat} {M₀ : Mem ℝ}
    {ctx : ACtx} {env : Var → Option (Val ℝ)} {t : SymTerm} {av : AVal}
    (hc : ACtxMatches P k m tid ctx)
    (hb : BaseEnv P env) (htid : env .tid = some (.int (tid : ℤ)))
    (hi0 : ctx.hasIter0 = true → env (.iter 0) = some (.int (k : ℤ)))
    (hi1 : ctx.hasIter1 = true → env (.iter 1) = some (.int (m : ℤ)))
    (hcm : ctx.carMode = 0) (hbd : ctx.hasBound = false) (hk : k < 2147483648)
    (hev : evalAC ctx t = some av) (hex : av.isExact = true) :
    evalIntExt dSum.carriedFolds true env M₀ t = some (av.evalZ P k m) := by
  obtain ⟨z, hz, hsat⟩ := evalIntExt_of_evalA (M₀ := M₀) hc (envMatches_of_base hb htid hi0 hi1 hcm hbd hk) hev
  rw [AVal.satisfies_eq_evalZ hex hsat] at hz; exact hz

private theorem eval_grpPred {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {gi t p : Nat}
    (hgi : gi < 9) (ht : t < 384)
    (htid : env .tid = some (.int (t : ℤ))) (hpart : env .accessPart = some (.int (p : ℤ))) :
    evalIntExt dSum.carriedFolds true env M₀ (AccessChecks.grpPredOf gi) =
      some (if groupIdxOfTid t == gi then 1 else 0) := by
  have h1 := List.all_eq_true.mp AccessChecks.thm_grpPreds gi (List.mem_range.mpr hgi)
  have h2 := List.all_eq_true.mp h1 t (List.mem_range.mpr ht)
  rw [beq_iff_eq] at h2
  have hnp : hasPart (AccessChecks.grpPredOf gi) = false := by
    have h := List.all_eq_true.mp thm_grpPreds_noPart gi (List.mem_range.mpr hgi)
    cases hhp : hasPart (AccessChecks.grpPredOf gi) <;> simp [hhp] at h ⊢
  rw [evalPure_noPart_eq (p₂ := p) hnp] at h2
  exact evalPure_sound (atoms := []) (fun _ h => by cases h) htid hpart h2

private theorem eval_grpPred_imp {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {gi t p : Nat}
    (hgi : gi < 9) (ht : t < 384)
    (htid : env .tid = some (.int (t : ℤ))) (hpart : env .accessPart = some (.int (p : ℤ)))
    (hev : evalIntExt dSum.carriedFolds true env M₀ (AccessChecks.grpPredOf gi) = some 1) :
    groupIdxOfTid t = gi := by
  have h := eval_grpPred (M₀ := M₀) hgi ht htid hpart
  rw [hev] at h; simp only [Option.some.injEq] at h
  split_ifs at h with hg
  · exact beq_iff_eq.mp hg
  · omega

private theorem eval_termT328_T0 {P : FwdParams} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : Nat}
    (hb : BaseEnv P env) (htid : env .tid = some (.int (t : ℤ))) (hT0 : P.T = 0) :
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.termT328 = some 0 := by
  have h1 := List.all_eq_true.mp thm_termT328_T0 (decide (P.N = 1)) (by cases decide (P.N = 1) <;> simp)
  have h2 := List.all_eq_true.mp h1 (P.N % 2) (by have : P.N % 2 < 2 := Nat.mod_lt _ (by omega); interval_cases (P.N % 2) <;> simp)
  have hns : (decide (P.N = 1) && (P.N % 2 != 1)) = false := by by_cases hN1 : P.N = 1 <;> simp [hN1]
  rw [hns] at h2; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h2
  let ctx : ACtx := { isT0 := true, isN1 := decide (P.N = 1), hasNMod4 := false, hasKMod2 := false,
                      hasEnd := false, hasIter0 := false, hasIter1 := false, nMod4 := P.N % 2, tidZero := false }
  have hcm : ACtxMatches P 0 0 t ctx :=
    { hisT0 := (decide_eq_true hT0).symm, hisN1 := rfl, hnMod2 := by simp [ctx], hnMod4 := by simp [ctx],
      hkMod2 := by simp [ctx], hb0Mod4 := by simp [ctx], hmMod4 := by simp [ctx],
      hbEndMod4 := by simp [ctx], htMod2 := by simp [ctx], htidZero := by simp [ctx],
      hk_lt := by omega, hm_le := by omega }
  simpa [AVal.evalZ] using evalAC_evalIntExt (M₀ := M₀) hcm hb htid (by simp [ctx]) (by simp [ctx]) rfl rfl (by omega) h2 rfl

private theorem tripGuards_parts :
    (([false, true].all fun isT0 => [false, true].all fun isN1 => [0, 1].all fun nMod2 =>
       if isN1 && nMod2 != 1 then true
       else
         let ctx : ACtx := { isT0 := isT0, isN1 := isN1, hasNMod4 := false, hasKMod2 := false, hasEnd := false,
                             hasIter0 := false, hasIter1 := false, nMod4 := nMod2, tidZero := false }
         evalAC ctx AccessChecks.termT1 == some (.const (if isT0 then 0 else 1)) &&
         (isT0 || evalAC ctx AccessChecks.termT5 == some (mkLin ctx 1 0 0 0 0 0 0))) = true) ∧
    (([false, true].all fun isN1 => [0, 1, 2, 3].all fun nMod4 =>
       if isN1 && nMod4 != 1 then true
       else [0, 1].all fun kMod2 => [0, 1, 2, 3].all fun b0Mod4 =>
         if b0Mod4 % 2 != (kMod2 * nMod4) % 2 then true
         else
           let ctx : ACtx := { isT0 := false, isN1 := isN1, hasNMod4 := true, hasKMod2 := true, hasEnd := false,
                               hasIter0 := true, hasIter1 := false,
                               nMod4 := nMod4, kMod2 := kMod2, b0Mod4 := b0Mod4, tidZero := false }
           let s0 := b0Mod4 % 2
           let sL := (b0Mod4 + nMod4 + 3) % 2
           evalAC ctx AccessChecks.termT328 == some (.const (if isN1 then 0 else 1)) &&
           (isN1 || evalAC ctx AccessChecks.termT32 == some (mkLin ctx 0 1 0 0 0 0 (-1))) &&
           evalAC ctx AccessChecks.termStageG0 == some (.const (if s0 == 0 then 1 else 0)) &&
           evalAC ctx AccessChecks.termStageG1 == some (.const (if s0 == 1 then 1 else 0)) &&
           evalAC ctx AccessChecks.stageT7 == some (.const (s0 : ℤ)) &&
           evalAC ctx AccessChecks.stageT191 == some (.const (s0 : ℤ)) &&
           evalAC ctx AccessChecks.stageT147 == some (.const (sL : ℤ)) &&
           evalAC ctx AccessChecks.stageT295 == some (.const (sL : ℤ))) = true) ∧
    (([0, 1].all fun nMod2 => [0, 1, 2, 3].all fun b0Mod4 =>
       if nMod2 == 0 && b0Mod4 % 2 != 0 then true
       else [0, 1, 2, 3].all fun mMod4 =>
         let ctx : ACtx := { isT0 := false, isN1 := false, hasNMod4 := false, hasKMod2 := false, hasEnd := false,
                             hasIter0 := true, hasIter1 := true,
                             nMod4 := nMod2, b0Mod4 := b0Mod4, mMod4 := mMod4, tidZero := false }
         let sCur := (b0Mod4 + mMod4) % 2
         let sNext := (b0Mod4 + mMod4 + 1) % 2
         evalAC ctx AccessChecks.termStageGN0 == some (.const (if sNext == 0 then 1 else 0)) &&
         evalAC ctx AccessChecks.termStageGN1 == some (.const (if sNext == 1 then 1 else 0)) &&
         evalAC ctx AccessChecks.stageT65 == some (.const (sNext : ℤ)) &&
         evalAC ctx AccessChecks.stageT231 == some (.const (sNext : ℤ)) &&
         evalAC ctx AccessChecks.stageT62 == some (.const (sCur : ℤ)) &&
         evalAC ctx AccessChecks.stageT229 == some (.const (sCur : ℤ))) = true) := by
  have h := AccessChecks.thm_tripAndGuards
  unfold AccessChecks.checkTripAndGuards at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem eval_top_T1_T5 {P : FwdParams} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : Nat}
    (hb : BaseEnv P env) (htid : env .tid = some (.int (t : ℤ))) :
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.termT1 = some (if P.T = 0 then 0 else 1) ∧
    (0 < P.T → evalIntExt dSum.carriedFolds true env M₀ AccessChecks.termT5 = some (P.T : ℤ)) := by
  have h1 := List.all_eq_true.mp tripGuards_parts.1 (decide (P.T = 0)) (by cases decide (P.T = 0) <;> simp)
  have h2 := List.all_eq_true.mp h1 (decide (P.N = 1)) (by cases decide (P.N = 1) <;> simp)
  have h3 := List.all_eq_true.mp h2 (P.N % 2) (by have : P.N % 2 < 2 := Nat.mod_lt _ (by omega); interval_cases (P.N % 2) <;> simp)
  have hnotSkip : (decide (P.N = 1) && (P.N % 2 != 1)) = false := by
    by_cases hN1 : P.N = 1 <;> simp [hN1]
  rw [hnotSkip] at h3; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h3
  let ctx : ACtx := { isT0 := decide (P.T = 0), isN1 := decide (P.N = 1), hasNMod4 := false, hasKMod2 := false,
                      hasEnd := false, hasIter0 := false, hasIter1 := false, nMod4 := P.N % 2, tidZero := false }
  have hcm : ACtxMatches P 0 0 t ctx :=
    { hisT0 := rfl, hisN1 := rfl, hnMod2 := by simp [ctx], hnMod4 := by simp [ctx],
      hkMod2 := by simp [ctx], hb0Mod4 := by simp [ctx], hmMod4 := by simp [ctx],
      hbEndMod4 := by simp [ctx], htMod2 := by simp [ctx], htidZero := by simp [ctx],
      hk_lt := by omega, hm_le := by omega }
  refine ⟨?_, ?_⟩
  · have ht1 := evalAC_evalIntExt (M₀ := M₀) hcm hb htid (by simp [ctx]) (by simp [ctx]) rfl rfl (by omega) (beq_iff_eq.mp h3.1) rfl
    by_cases hT0 : P.T = 0 <;> simpa [ctx, AVal.evalZ, hT0] using ht1
  · intro hTpos
    have hT0 : decide (P.T = 0) = false := decide_eq_false (by omega)
    have h5 : evalAC ctx AccessChecks.termT5 = some (mkLin ctx 1 0 0 0 0 0 0) := by
      have h5' := h3.2
      change (decide (P.T = 0) || (evalAC ctx AccessChecks.termT5 == some (mkLin ctx 1 0 0 0 0 0 0))) = true at h5'
      rw [hT0] at h5'; simpa using h5'
    have ht5 := evalAC_evalIntExt (M₀ := M₀) hcm hb htid (by simp [ctx]) (by simp [ctx]) rfl rfl (by omega) h5 (mkLin_isExact _ _ _ _ _ _ _ _)
    have hml : (mkLin ctx 1 0 0 0 0 0 0).evalZ P 0 0 = (P.T : ℤ) := by
      rw [mkLin_evalZ hcm]; omega
    simpa [hml] using ht5

private theorem eval_head_terms {P : FwdParams} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t k : Nat}
    (hb : BaseEnv P env) (htid : env .tid = some (.int (t : ℤ)))
    (hi0 : env (.iter 0) = some (.int (k : ℤ))) (hk : k < P.T) :
    let s0 := (k * P.N) % 2
    let sL := (k * P.N + (P.N - 1)) % 2
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.termT328 = some (if P.N = 1 then 0 else 1) ∧
    (2 ≤ P.N → evalIntExt dSum.carriedFolds true env M₀ AccessChecks.termT32 = some ((P.N - 1 : Nat) : ℤ)) ∧
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.termStageG0 = some (if s0 = 0 then 1 else 0) ∧
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.termStageG1 = some (if s0 = 1 then 1 else 0) ∧
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.stageT7 = some (s0 : ℤ) ∧
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.stageT191 = some (s0 : ℤ) ∧
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.stageT147 = some (sL : ℤ) ∧
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.stageT295 = some (sL : ℤ) := by
  have hTpos : P.T ≠ 0 := by omega
  have hNpos := P.hN_pos
  have hklt := P.hT_lt
  have h1 := List.all_eq_true.mp tripGuards_parts.2.1 (decide (P.N = 1)) (by cases decide (P.N = 1) <;> simp)
  have h2 := List.all_eq_true.mp h1 (P.N % 4) (by have : P.N % 4 < 4 := Nat.mod_lt _ (by omega); interval_cases (P.N % 4) <;> simp)
  have hns1 : (decide (P.N = 1) && (P.N % 4 != 1)) = false := by by_cases hN1 : P.N = 1 <;> simp [hN1]
  rw [hns1] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 (k % 2) (by have : k % 2 < 2 := Nat.mod_lt _ (by omega); interval_cases (k % 2) <;> simp)
  have h4 := List.all_eq_true.mp h3 ((k * P.N) % 4) (by have : (k * P.N) % 4 < 4 := Nat.mod_lt _ (by omega); interval_cases ((k * P.N) % 4) <;> simp)
  have hns2 : (((k * P.N) % 4) % 2 != (k % 2 * (P.N % 4)) % 2) = false := by
    have : ((k * P.N) % 4) % 2 = (k % 2 * (P.N % 4)) % 2 := by
      have hm1 : ((k * P.N) % 4) % 2 = (k * P.N) % 2 := by omega
      have hm2 : (k % 2 * (P.N % 4)) % 2 = (k * P.N) % 2 := by
        rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), Nat.mod_mod, ← Nat.mul_mod]
      omega
    simp [this]
  rw [hns2] at h4; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h4
  let ctx : ACtx := { isT0 := false, isN1 := decide (P.N = 1), hasNMod4 := true, hasKMod2 := true, hasEnd := false,
                      hasIter0 := true, hasIter1 := false, nMod4 := P.N % 4, kMod2 := k % 2, b0Mod4 := (k * P.N) % 4, tidZero := false }
  have hcm : ACtxMatches P k 0 t ctx :=
    { hisT0 := (decide_eq_false hTpos).symm, hisN1 := rfl,
      hnMod2 := by simp [ctx], hnMod4 := by simp [ctx],
      hkMod2 := by simp [ctx], hb0Mod4 := by simp [ctx], hmMod4 := by simp [ctx],
      hbEndMod4 := by simp [ctx], htMod2 := by simp [ctx], htidZero := by simp [ctx],
      hk_lt := by omega, hm_le := by omega }
  have hs0 : ((k * P.N) % 4) % 2 = (k * P.N) % 2 := by omega
  have hsL : ((k * P.N) % 4 + P.N % 4 + 3) % 2 = (k * P.N + (P.N - 1)) % 2 := by omega
  have run := fun {tm : SymTerm} {av : AVal} (he : evalAC ctx tm = some av) (hex : av.isExact = true) =>
    evalAC_evalIntExt (M₀ := M₀) hcm hb htid (fun _ => hi0) (by simp [ctx]) rfl rfl (by omega) he hex
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := run (beq_iff_eq.mp h4.1.1.1.1.1.1.1) rfl
    by_cases hN1 : P.N = 1 <;> simpa [ctx, AVal.evalZ, hN1] using this
  · intro hN2
    have hN1f : decide (P.N = 1) = false := decide_eq_false (by omega)
    have h32 : evalAC ctx AccessChecks.termT32 = some (mkLin ctx 0 1 0 0 0 0 (-1)) := by
      have h32' := h4.1.1.1.1.1.1.2
      change (decide (P.N = 1) || (evalAC ctx AccessChecks.termT32 == some (mkLin ctx 0 1 0 0 0 0 (-1)))) = true at h32'
      rw [hN1f] at h32'; simpa using h32'
    have := run h32 (mkLin_isExact _ _ _ _ _ _ _ _)
    have hml : (mkLin ctx 0 1 0 0 0 0 (-1)).evalZ P k 0 = ((P.N - 1 : Nat) : ℤ) := by
      rw [mkLin_evalZ hcm]; omega
    simpa [hml] using this
  · have := run (beq_iff_eq.mp h4.1.1.1.1.1.2) rfl
    simpa [AVal.evalZ, hs0] using this
  · have := run (beq_iff_eq.mp h4.1.1.1.1.2) rfl
    simpa [AVal.evalZ, hs0] using this
  · have := run (beq_iff_eq.mp h4.1.1.1.2) rfl
    simpa [AVal.evalZ, hs0] using this
  · have := run (beq_iff_eq.mp h4.1.1.2) rfl
    simpa [AVal.evalZ, hs0] using this
  · have := run (beq_iff_eq.mp h4.1.2) rfl
    simpa [AVal.evalZ, hsL] using this
  · have := run (beq_iff_eq.mp h4.2) rfl
    simpa [AVal.evalZ, hsL] using this

private theorem eval_inner_terms {P : FwdParams} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t k m : Nat}
    (hb : BaseEnv P env) (htid : env .tid = some (.int (t : ℤ)))
    (hi0 : env (.iter 0) = some (.int (k : ℤ))) (hi1 : env (.iter 1) = some (.int (m : ℤ)))
    (hk : k < P.T) (hm : m < P.N - 1) :
    let sCur := (k * P.N + m) % 2
    let sNext := (k * P.N + m + 1) % 2
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.termStageGN0 = some (if sNext = 0 then 1 else 0) ∧
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.termStageGN1 = some (if sNext = 1 then 1 else 0) ∧
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.stageT65 = some (sNext : ℤ) ∧
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.stageT231 = some (sNext : ℤ) ∧
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.stageT62 = some (sCur : ℤ) ∧
    evalIntExt dSum.carriedFolds true env M₀ AccessChecks.stageT229 = some (sCur : ℤ) := by
  have hTpos : P.T ≠ 0 := by omega
  have hN1 : P.N ≠ 1 := by omega
  have hklt := P.hT_lt
  have h1 := List.all_eq_true.mp tripGuards_parts.2.2 (P.N % 2) (by have : P.N % 2 < 2 := Nat.mod_lt _ (by omega); interval_cases (P.N % 2) <;> simp)
  have h2 := List.all_eq_true.mp h1 ((k * P.N) % 4) (by have : (k * P.N) % 4 < 4 := Nat.mod_lt _ (by omega); interval_cases ((k * P.N) % 4) <;> simp)
  have hns : (P.N % 2 == 0 && ((k * P.N) % 4) % 2 != 0) = false := by
    by_cases he : P.N % 2 = 0
    · have : (k * P.N) % 2 = 0 := by rw [Nat.mul_mod, he]; simp
      have : ((k * P.N) % 4) % 2 = 0 := by omega
      simp [he, this]
    · simp [he]
  rw [hns] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 (m % 4) (by have : m % 4 < 4 := Nat.mod_lt _ (by omega); interval_cases (m % 4) <;> simp)
  simp only [Bool.and_eq_true] at h3
  let ctx : ACtx := { isT0 := false, isN1 := false, hasNMod4 := false, hasKMod2 := false, hasEnd := false,
                      hasIter0 := true, hasIter1 := true, nMod4 := P.N % 2, b0Mod4 := (k * P.N) % 4, mMod4 := m % 4, tidZero := false }
  have hcm : ACtxMatches P k m t ctx :=
    { hisT0 := (decide_eq_false hTpos).symm, hisN1 := (decide_eq_false hN1).symm,
      hnMod2 := by simp [ctx], hnMod4 := by simp [ctx], hkMod2 := by simp [ctx],
      hb0Mod4 := by simp [ctx], hmMod4 := by simp [ctx], hbEndMod4 := by simp [ctx],
      htMod2 := by simp [ctx], htidZero := by simp [ctx], hk_lt := by omega, hm_le := by omega }
  have hsCur : ((k * P.N) % 4 + m % 4) % 2 = (k * P.N + m) % 2 := by omega
  have hsNext : ((k * P.N) % 4 + m % 4 + 1) % 2 = (k * P.N + m + 1) % 2 := by omega
  have run := fun {tm : SymTerm} {av : AVal} (he : evalAC ctx tm = some av) (hex : av.isExact = true) =>
    evalAC_evalIntExt (M₀ := M₀) hcm hb htid (fun _ => hi0) (fun _ => hi1) rfl rfl (by omega) he hex
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [AVal.evalZ, hsNext] using run (beq_iff_eq.mp h3.1.1.1.1.1) rfl
  · simpa [AVal.evalZ, hsNext] using run (beq_iff_eq.mp h3.1.1.1.1.2) rfl
  · simpa [AVal.evalZ, hsNext] using run (beq_iff_eq.mp h3.1.1.1.2) rfl
  · simpa [AVal.evalZ, hsNext] using run (beq_iff_eq.mp h3.1.1.2) rfl
  · simpa [AVal.evalZ, hsCur] using run (beq_iff_eq.mp h3.1.2) rfl
  · simpa [AVal.evalZ, hsCur] using run (beq_iff_eq.mp h3.2) rfl

/-! ### Part 4: Guard/Iter Decoding, Chunk Disjointness & Cross-Family Bridge -/

private theorem decode_1D {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    {gi t p : Nat} {a : SharedAccessSummary} {iters : List (Nat × Nat)}
    (hgi : gi < 9) (ht : t < 384)
    (hb : BaseEnv P (cutThreadEnv cuts L cid t))
    (his : AccessChecks.isIters1D a.iters = true)
    (hg : AccessChecks.isGuard1D gi a.guard = true)
    (hv : ValidItersExt (cutThreadEnv cuts L cid t) M₀ a.iters iters)
    (hev : evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.guard = some 1) :
    ∃ k < P.T, iters = [(0, k)] ∧ groupIdxOfTid t = gi := by
  unfold AccessChecks.isGuard1D at hg
  cases hga : a.guard with
  | app2 f l r =>
    rw [hga] at hg hev
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [Bool.and_eq_true, symTermEq_iff] at hg
        rcases hg with ⟨rfl, rfl⟩
        obtain ⟨hzl, hzr⟩ := evalIntExt_pbin_and_eq_one hev
        have ht1 := (eval_top_T1_T5 (env := accessValEnv cuts L cid t p iters) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl).1
        rw [hzl] at ht1; simp only [Option.some.injEq] at ht1
        have hTpos : 0 < P.T := by by_cases h0 : P.T = 0 <;> simp [h0] at ht1 <;> omega
        have hgt := eval_grpPred_imp (env := accessValEnv cuts L cid t p iters) (M₀ := M₀) hgi ht rfl rfl hzr
        unfold AccessChecks.isIters1D at his
        cases hit : a.iters with
        | nil => rw [hit] at his; cases his
        | cons p0 rest =>
          rcases p0 with ⟨d0, tm0⟩
          cases d0 with | succ _ => rw [hit] at his; cases his | zero =>
          cases rest with | cons _ _ => rw [hit] at his; cases his | nil =>
          rw [hit] at his hv; simp only [symTermEq_iff] at his; subst his
          obtain ⟨hmap, hbd⟩ := hv
          cases iters with | nil => simp at hmap | cons q0 rq =>
          cases rq with | cons _ _ => simp at hmap | nil =>
          rcases q0 with ⟨dq, k⟩
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap; subst hmap
          obtain ⟨n, hn, hkn⟩ := hbd 0 AccessChecks.termT5 k (by simp) (by simp)
          have ht5 := (eval_top_T1_T5 (env := iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) (M₀ := M₀) (t := t) (iterListEnv_baseEnv hb) rfl).2 hTpos
          rw [ht5] at hn; simp only [Option.some.injEq] at hn; subst hn
          exact ⟨k, by omega, rfl, hgt⟩
      | _ => cases hg
    | _ => cases hg
  | _ => rw [hga] at hg; cases hg

private theorem decode_2D {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    {gi t p : Nat} {a : SharedAccessSummary} {iters : List (Nat × Nat)}
    (hgi : gi < 9) (ht : t < 384)
    (hb : BaseEnv P (cutThreadEnv cuts L cid t))
    (his : AccessChecks.isIters2D a.iters = true)
    (hg : AccessChecks.isGuard2D gi a.guard = true)
    (hv : ValidItersExt (cutThreadEnv cuts L cid t) M₀ a.iters iters)
    (hev : evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.guard = some 1) :
    ∃ k < P.T, ∃ m < P.N - 1, iters = [(1, m), (0, k)] ∧ groupIdxOfTid t = gi := by
  unfold AccessChecks.isGuard2D at hg
  cases hga : a.guard with
  | app2 f l r =>
    rw [hga] at hg hev
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [Bool.and_eq_true, symTermEq_iff] at hg
        rcases hg with ⟨rfl, rfl⟩
        obtain ⟨hzl, hzr⟩ := evalIntExt_pbin_and_eq_one hev
        have hgt := eval_grpPred_imp (env := accessValEnv cuts L cid t p iters) (M₀ := M₀) hgi ht rfl rfl hzr
        have hTpos : 0 < P.T := by
          by_contra hT0
          have hTeq : P.T = 0 := by omega
          have h0 := eval_termT328_T0 (env := accessValEnv cuts L cid t p iters) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl hTeq
          rw [hzl] at h0; simp only [Option.some.injEq] at h0; omega
        unfold AccessChecks.isIters2D at his
        cases hit : a.iters with
        | nil => rw [hit] at his; cases his
        | cons p1 r1 =>
          rcases p1 with ⟨d1, tm1⟩; cases d1 with | zero => rw [hit] at his; cases his | succ d1' =>
          cases d1' with | succ _ => rw [hit] at his; cases his | zero =>
          cases r1 with | nil => rw [hit] at his; cases his | cons p0 r0 =>
          rcases p0 with ⟨d0, tm0⟩; cases d0 with | succ _ => rw [hit] at his; cases his | zero =>
          cases r0 with | cons _ _ => rw [hit] at his; cases his | nil =>
          rw [hit] at his hv; simp only [Bool.and_eq_true, symTermEq_iff] at his; rcases his with ⟨rfl, rfl⟩
          obtain ⟨hmap, hbd⟩ := hv
          cases iters with | nil => simp at hmap | cons q1 rq1 =>
          cases rq1 with | nil => simp at hmap | cons q0 rq0 =>
          cases rq0 with | cons _ _ => simp at hmap | nil =>
          rcases q1 with ⟨dq1, m⟩; rcases q0 with ⟨dq0, k⟩
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap; rcases hmap with ⟨rfl, rfl⟩
          obtain ⟨n0, hn0, hk0⟩ := hbd 0 AccessChecks.termT5 k (by simp) (by simp)
          have ht5 := (eval_top_T1_T5 (env := iterListEnv (cutThreadEnv cuts L cid t) [(1, m), (0, k)]) (M₀ := M₀) (t := t) (iterListEnv_baseEnv hb) rfl).2 hTpos
          rw [ht5] at hn0; simp only [Option.some.injEq] at hn0; subst hn0
          have hkLt : k < P.T := by omega
          have hi0A : accessValEnv cuts L cid t p [(1, m), (0, k)] (.iter 0) = some (.int (k : ℤ)) := rfl
          have ht328 := (eval_head_terms (env := accessValEnv cuts L cid t p [(1, m), (0, k)]) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl hi0A hkLt).1
          rw [hzl] at ht328; simp only [Option.some.injEq] at ht328
          have hN2 : 2 ≤ P.N := by
            have := P.hN_pos; by_cases hN1 : P.N = 1 <;> simp [hN1] at ht328 <;> omega
          obtain ⟨n1, hn1, hm1⟩ := hbd 1 AccessChecks.termT32 m (by simp) (by simp)
          have hi0I : iterListEnv (cutThreadEnv cuts L cid t) [(1, m), (0, k)] (.iter 0) = some (.int (k : ℤ)) := rfl
          have ht32 := (eval_head_terms (env := iterListEnv (cutThreadEnv cuts L cid t) [(1, m), (0, k)]) (M₀ := M₀) (t := t) (iterListEnv_baseEnv hb) rfl hi0I hkLt).2.1 hN2
          rw [ht32] at hn1; simp only [Option.some.injEq] at hn1; subst hn1
          exact ⟨k, hkLt, m, by omega, rfl, hgt⟩
      | _ => cases hg
    | _ => cases hg
  | _ => rw [hga] at hg; cases hg

private theorem decode_headStage {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    {s t p : Nat} {a : SharedAccessSummary} {iters : List (Nat × Nat)}
    (hs : s = 0 ∨ s = 1) (ht : t < 384)
    (hb : BaseEnv P (cutThreadEnv cuts L cid t))
    (his : AccessChecks.isIters1D a.iters = true)
    (hg : AccessChecks.isGuardHeadStage s a.guard = true)
    (hv : ValidItersExt (cutThreadEnv cuts L cid t) M₀ a.iters iters)
    (hev : evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.guard = some 1) :
    ∃ k < P.T, iters = [(0, k)] ∧ t = 0 ∧ s = (k * P.N) % 2 := by
  unfold AccessChecks.isGuardHeadStage at hg
  cases hga : a.guard with
  | app2 f l r =>
    rw [hga] at hg hev
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [Bool.and_eq_true, symTermEq_iff] at hg
        rcases hg with ⟨hgl, rfl⟩
        obtain ⟨hzl, hzr⟩ := evalIntExt_pbin_and_eq_one hev
        have ⟨k, hk, hit, hgi0⟩ := decode_1D (a := { a with guard := l }) (by omega) ht hb his hgl hv hzl
        subst hit
        have ht0 := tid_eq_zero_of_gi0 ht hgi0
        have hi0 : accessValEnv cuts L cid t p [(0, k)] (.iter 0) = some (.int (k : ℤ)) := rfl
        have hhd := eval_head_terms (env := accessValEnv cuts L cid t p [(0, k)]) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl hi0 hk
        rcases hs with rfl | rfl
        · have hg0 := hhd.2.2.1; simp only [beq_self_eq_true, ↓reduceIte] at hzr
          rw [hzr] at hg0; simp only [Option.some.injEq] at hg0
          exact ⟨k, hk, rfl, ht0, by split_ifs at hg0 with h <;> omega⟩
        · have hg1 := hhd.2.2.2.1; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hzr
          rw [hzr] at hg1; simp only [Option.some.injEq] at hg1
          exact ⟨k, hk, rfl, ht0, by split_ifs at hg1 with h <;> omega⟩
      | _ => cases hg
    | _ => cases hg
  | _ => rw [hga] at hg; cases hg

private theorem decode_innerStage {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    {s t p : Nat} {a : SharedAccessSummary} {iters : List (Nat × Nat)}
    (hs : s = 0 ∨ s = 1) (ht : t < 384)
    (hb : BaseEnv P (cutThreadEnv cuts L cid t))
    (his : AccessChecks.isIters2D a.iters = true)
    (hg : AccessChecks.isGuardInnerStage s a.guard = true)
    (hv : ValidItersExt (cutThreadEnv cuts L cid t) M₀ a.iters iters)
    (hev : evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.guard = some 1) :
    ∃ k < P.T, ∃ m < P.N - 1, iters = [(1, m), (0, k)] ∧ t = 0 ∧ s = (k * P.N + m + 1) % 2 := by
  unfold AccessChecks.isGuardInnerStage at hg
  cases hga : a.guard with
  | app2 f l r =>
    rw [hga] at hg hev
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [Bool.and_eq_true, symTermEq_iff] at hg
        rcases hg with ⟨hgl, rfl⟩
        obtain ⟨hzl, hzr⟩ := evalIntExt_pbin_and_eq_one hev
        have ⟨k, hk, m, hm, hit, hgi0⟩ := decode_2D (a := { a with guard := l }) (by omega) ht hb his hgl hv hzl
        subst hit
        have ht0 := tid_eq_zero_of_gi0 ht hgi0
        have hi0 : accessValEnv cuts L cid t p [(1, m), (0, k)] (.iter 0) = some (.int (k : ℤ)) := rfl
        have hi1 : accessValEnv cuts L cid t p [(1, m), (0, k)] (.iter 1) = some (.int (m : ℤ)) := rfl
        have hin := eval_inner_terms (env := accessValEnv cuts L cid t p [(1, m), (0, k)]) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl hi0 hi1 hk hm
        rcases hs with rfl | rfl
        · have hg0 := hin.1; simp only [beq_self_eq_true, ↓reduceIte] at hzr
          rw [hzr] at hg0; simp only [Option.some.injEq] at hg0
          exact ⟨k, hk, m, hm, rfl, ht0, by split_ifs at hg0 with h <;> omega⟩
        · have hg1 := hin.2.1; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hzr
          rw [hzr] at hg1; simp only [Option.some.injEq] at hg1
          exact ⟨k, hk, m, hm, rfl, ht0, by split_ifs at hg1 with h <;> omega⟩
      | _ => cases hg
    | _ => cases hg
  | _ => rw [hga] at hg; cases hg

private theorem chunk_bounds_and_disj {atoms : List (SymTerm × ℤ)} {addrs : List SymTerm}
    {wLo wCnt baseOff maxChunk : Nat}
    (hmax : maxChunk ≤ 4096) (hcap : (baseOff : ℤ) + 16 * (maxChunk : ℤ) < 4294967296)
    (hchk : checkChunksClean atoms addrs wLo wCnt baseOff maxChunk = true)
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {sub t p : Nat}
    (hsub : sub < addrs.length) (htLo : 4 * wLo ≤ t) (htHi : t < 4 * (wLo + wCnt)) (ht384 : t < 384)
    (hp : p < 8)
    (hat : ∀ q ∈ atoms, evalIntExt dSum.carriedFolds true env M₀ q.1 = some q.2)
    (htid : env .tid = some (.int (t : ℤ))) (hpart : env .accessPart = some (.int (p : ℤ))) :
    ∃ ch < maxChunk,
      chunkOf atoms addrs wLo baseOff sub (t / 4 - wLo) (p / 2) = some ch ∧
      evalIntExt dSum.carriedFolds true env M₀ (addrs[sub]'hsub) =
        some ((baseOff : ℤ) + 16 * (ch : ℤ) + 4 * ((t % 4 : Nat) : ℤ) + 2 * ((p % 2 : Nat) : ℤ)) := by
  have hn : t / 4 - wLo < wCnt := by omega
  have hq : p / 2 < 4 := by omega
  obtain ⟨ch, hchLt, hch⟩ := (checkChunksClean_sound hmax hcap hchk).1 sub hsub (t / 4 - wLo) hn (p / 2) hq
  refine ⟨ch, hchLt, hch, ?_⟩
  unfold chunkOf at hch
  rw [List.getElem?_eq_getElem hsub] at hch; dsimp only at hch
  cases hex : extractBases4 (addrs[sub]'hsub) with
  | none => rw [hex] at hch; cases hch
  | some bs =>
    rw [hex] at hch; dsimp only at hch
    have hqLen : p / 2 < bs.length := by rw [extractBases4_length hex]; omega
    rw [List.getElem?_eq_getElem hqLen] at hch; dsimp only at hch
    cases hev : evalDiv4Exact atoms (wLo + (t / 4 - wLo)) (bs[p / 2]'hqLen) with
    | none => rw [hev] at hch; cases hch
    | some zb =>
      rw [hev] at hch; dsimp only at hch
      split_ifs at hch with hzb
      simp only [Option.some.injEq] at hch
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hzb
      unfold evalDiv4Exact at hev
      cases hed : evalDiv4 atoms (wLo + (t / 4 - wLo)) (bs[p / 2]'hqLen) with
      | none => rw [hed] at hev; cases hev
      | some dv =>
        rw [hed] at hev
        cases dv with
        | exact zb' =>
          simp only [Option.some.injEq] at hev; subst zb'
          have htEq : 4 * (wLo + (t / 4 - wLo)) + t % 4 = t := by omega
          have hbeval : evalIntExt dSum.carriedFolds true env M₀ (bs[p / 2]'hqLen) = some zb :=
            evalDiv4_sound hat (by omega : t % 4 < 4) (by rw [htEq]; exact htid) hed
          have hzbEq : zb = (baseOff : ℤ) + 16 * (ch : ℤ) := by omega
          have hres := extractBases4_sound ht384 hp htid hpart hex hbeval (by omega) (by omega)
          simpa [hzbEq] using hres
        | tidRange _ => cases hev
        | tidMod32 _ => cases hev

private theorem chunk_disjoint_2B {atoms : List (SymTerm × ℤ)} {addrs : List SymTerm}
    {wLo wCnt baseOff maxChunk : Nat}
    (hmax : maxChunk ≤ 4096) (hcap : (baseOff : ℤ) + 16 * (maxChunk : ℤ) < 4294967296)
    (hchk : checkChunksClean atoms addrs wLo wCnt baseOff maxChunk = true)
    {sub₁ sub₂ t₁ t₂ p₁ p₂ ch₁ ch₂ : Nat} {addr₁ addr₂ : ℤ}
    (hsub₁ : sub₁ < addrs.length) (hsub₂ : sub₂ < addrs.length)
    (ht₁Lo : 4 * wLo ≤ t₁) (ht₁Hi : t₁ < 4 * (wLo + wCnt))
    (ht₂Lo : 4 * wLo ≤ t₂) (ht₂Hi : t₂ < 4 * (wLo + wCnt))
    (hp₁ : p₁ < 8) (hp₂ : p₂ < 8)
    (hch₁Lt : ch₁ < maxChunk) (hch₂Lt : ch₂ < maxChunk)
    (hch₁ : chunkOf atoms addrs wLo baseOff sub₁ (t₁ / 4 - wLo) (p₁ / 2) = some ch₁)
    (hch₂ : chunkOf atoms addrs wLo baseOff sub₂ (t₂ / 4 - wLo) (p₂ / 2) = some ch₂)
    (ha₁ : addr₁ = (baseOff : ℤ) + 16 * (ch₁ : ℤ) + 4 * ((t₁ % 4 : Nat) : ℤ) + 2 * ((p₁ % 2 : Nat) : ℤ))
    (ha₂ : addr₂ = (baseOff : ℤ) + 16 * (ch₂ : ℤ) + 4 * ((t₂ % 4 : Nat) : ℤ) + 2 * ((p₂ % 2 : Nat) : ℤ))
    (hne : (sub₁, t₁, p₁) ≠ (sub₂, t₂, p₂)) :
    DisjointMod 4294967296 addr₁ 2 addr₂ 2 := by
  have hm1 : t₁ % 4 < 4 := Nat.mod_lt _ (by omega)
  have hm2 : t₂ % 4 < 4 := Nat.mod_lt _ (by omega)
  have hp1m : p₁ % 2 < 2 := Nat.mod_lt _ (by omega)
  have hp2m : p₂ % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases hchEq : ch₁ = ch₂
  · subst hchEq
    have ⟨hs, hn, hq⟩ := (checkChunksClean_sound hmax hcap hchk).2
      sub₁ hsub₁ (t₁ / 4 - wLo) (by omega) (p₁ / 2) (by omega)
      sub₂ hsub₂ (t₂ / 4 - wLo) (by omega) (p₂ / 2) (by omega) ch₁ hch₁ hch₂
    have hdiff : 4 * (t₁ % 4) + 2 * (p₁ % 2) ≠ 4 * (t₂ % 4) + 2 * (p₂ % 2) := by
      intro heq
      have htEq : t₁ = t₂ := by omega
      have hpEq : p₁ = p₂ := by omega
      exact hne (by simp [hs, htEq, hpEq])
    have hgap : addr₁ + 2 ≤ addr₂ ∨ addr₂ + 2 ≤ addr₁ := by omega
    exact disjointMod_of_intervals (lo₁ := addr₁) (hi₁ := addr₁ + 2) (lo₂ := addr₂) (hi₂ := addr₂ + 2)
      (by decide) (by decide) (le_refl _) (le_refl _) (le_refl _) (le_refl _) hgap
      (by omega) (by omega) (by omega) (by omega)
  · have hgap : addr₁ + 2 ≤ addr₂ ∨ addr₂ + 2 ≤ addr₁ := by omega
    exact disjointMod_of_intervals (lo₁ := addr₁) (hi₁ := addr₁ + 2) (lo₂ := addr₂) (hi₂ := addr₂ + 2)
      (by decide) (by decide) (le_refl _) (le_refl _) (le_refl _) (le_refl _) hgap
      (by omega) (by omega) (by omega) (by omega)

private theorem before_vtFullC_to_consTailSync
    {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts)
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ k₂ b₁ p₂ : Nat} {iters₁ : List (Nat × Nat)}
    {tid₁ idx₁ : Nat} {tag₁ : SyncActTag}
    (hb₁ : b₁ < P.T * P.N) (hdivLe : b₁ / P.N ≤ k₂)
    (eC : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib (Fwd2D.oVtFull (b₁ % 2)) 1) ((b₁ / 2 : Nat) : ℤ))
    (hrel : tag₁.releasing = true)
    (hDone₁ : dSum.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ iters₁ eC.ev)
    (ht₂Lo : 128 ≤ t₂) (ht₂Hi : t₂ < 384) (hk₂ : k₂ < P.T)
    (hpath₂ : a₂.syncPath = [TaggedHb.l0Place (groupIdxOfTid t₂), p₂]) (hp₂ : 80 ≤ p₂) :
    SyncBeforeNoPf L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ [(0, k₂)] := by
  have hNpos := P.hN_pos
  have ⟨hk₁, hm₁, hbm₁⟩ := batch_decomp hNpos hb₁
  by_cases hlt : b₁ % P.N < P.N - 1
  · have hl1Lt : TaggedHb.l1Place (groupIdxOfTid t₂) < p₂ := by
      have : TaggedHb.l1Place (groupIdxOfTid t₂) ≤ 22 := by unfold TaggedHb.l1Place; split_ifs <;> omega
      omega
    by_cases hwg1 : t₂ < 256
    · have eW := ev_wg1_inner_vtFullW hT ht₂Lo hwg1 hk₁ hlt
      rw [hbm₁] at eW
      have hSt : dSum.EvAtOrBeforeStart L cid M₀ cuts a₂ t₂ [(0, k₂)] eW.ev := by
        apply start_of_ev (iters := [(0, k₂)]) eW rfl rfl
        rw [hpath₂]
        have hl0 : TaggedHb.l0Place (groupIdxOfTid t₂) = 27 := by
          have := groupIdxOfTid_wg1 ht₂Lo hwg1; rcases this with h | h <;> simp [TaggedHb.l0Place, h]
        rw [hl0]
        rcases Nat.eq_or_lt_of_le hdivLe with heq | hltK
        · rw [heq]; exact progPosLt_of_same_outer_lt rfl rfl hl1Lt
        · exact progPosLt_of_outer_lt (k₁ := b₁ / P.N) (k₂ := k₂) rfl rfl hltK
      exact syncBefore_of_ev hDone₁ hSt (evInfo_hop_eq eC eW hrel ht₂Hi (Or.inl ⟨_, rfl⟩) rfl)
    · have hwg2 : 256 ≤ t₂ := by omega
      have eW1 := ev_wg1_inner_vtFullW hT (t := 128) (by omega) (by omega) hk₁ hlt
      rw [hbm₁] at eW1
      have eC10 := ev_t128_inner_bar10C hT hk₁ hlt
      have eW10 := ev_wg2_inner_bar10W hT hwg2 ht₂Hi hk₁ hlt
      have hSt : dSum.EvAtOrBeforeStart L cid M₀ cuts a₂ t₂ [(0, k₂)] eW10.ev := by
        apply start_of_ev (iters := [(0, k₂)]) eW10 rfl rfl
        rw [hpath₂]
        have hl0 : TaggedHb.l0Place (groupIdxOfTid t₂) = 26 := by
          have ⟨h1, h2⟩ := groupIdxOfTid_wg2 hwg2 ht₂Hi
          unfold TaggedHb.l0Place; generalize groupIdxOfTid t₂ = gi at h1 h2 ⊢; interval_cases gi <;> rfl
        rw [hl0]
        rcases Nat.eq_or_lt_of_le hdivLe with heq | hltK
        · rw [heq]; exact progPosLt_of_same_outer_lt rfl rfl hl1Lt
        · exact progPosLt_of_outer_lt (k₁ := b₁ / P.N) (k₂ := k₂) rfl rfl hltK
      have hb1 := evInfo_hop_eq eC eW1 hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
      have hb2 := evInfo_prog_lt eW1 eC10 (by unfold groupIdxOfTid; simp)
      have hb3 := evInfo_hop_eq eC10 eW10 rfl ht₂Hi (Or.inr rfl) rfl
      exact syncBefore_of_ev hDone₁ hSt ((hb1.trans hb2).trans hb3)
  · have hbm' : b₁ / P.N * P.N + (P.N - 1) = b₁ := by omega
    have eW := ev_cons_tail_vtFullW hT ht₂Lo ht₂Hi hk₁
    rw [hbm'] at eW
    have hltPl : consTailVtFullPl (groupIdxOfTid t₂) + b₁ % 2 < p₂ := by
      have : consTailVtFullPl (groupIdxOfTid t₂) ≤ 24 := by unfold consTailVtFullPl; split_ifs <;> omega
      omega
    have hSt : dSum.EvAtOrBeforeStart L cid M₀ cuts a₂ t₂ [(0, k₂)] eW.ev := by
      apply start_of_ev (iters := [(0, k₂)]) eW rfl rfl
      rw [hpath₂]
      rcases Nat.eq_or_lt_of_le hdivLe with heq | hltK
      · rw [heq]; exact progPosLt_of_same_outer_lt rfl rfl hltPl
      · exact progPosLt_of_outer_lt (k₁ := b₁ / P.N) (k₂ := k₂) rfl rfl hltK
    exact syncBefore_of_ev hDone₁ hSt (evInfo_hop_eq eC eW hrel ht₂Hi (Or.inl ⟨_, rfl⟩) rfl)

/-! ### Part 5: 10-Role Unified Decoding (`BufRole`) & Pairwise Proof -/

/-- Unified 10-role representation of all 406 shared-memory accesses with exact bounds & sync endpoints. -/
inductive BufRole (P : FwdParams) (L : Launch ℝ) (cid : Dim3) (M₀ : Mem ℝ) (cuts : CutVal)
    (a : SharedAccessSummary) (t p : Nat) (iters : List (Nat × Nat)) : Prop where
  | vW (b : Nat) (hb : b < P.T * P.N) (ht : t = 0) (hp : p = 0)
      (hBounds : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        58368 + 28672 * ((b % 2 : Nat) : ℤ) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 87040 + 28672 * ((b % 2 : Nat) : ℤ))
      (hDone : ∃ tid idx tag, tag.releasing = true ∧
        ∃ e : EvInfo L cid M₀ cuts tid idx tag (.contrib (Fwd2D.oVFull (b % 2)) 28672) ((b / 2 : Nat) : ℤ),
          dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev)
      (hStart : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts 0 (idxT0VEmptyW P.N b) tag (.waitParity (Fwd2D.oVEmpty (b % 2)) pr) (((b / 2 : Nat) : ℤ) - 1),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters e.ev)
      (hUniq : (b % P.N = 0 ∧ iters = [(0, b / P.N)] ∧ AccessChecks.classifyAccess a = some (.vWriteHead (b % 2))) ∨
               (0 < b % P.N ∧ iters = [(1, b % P.N - 1), (0, b / P.N)] ∧ AccessChecks.classifyAccess a = some (.vWriteInner (b % 2))))
  | vR (b : Nat) (hb : b < P.T * P.N) (ht : t < 128) (hRd : a.write = false)
      (hBounds : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        58368 + 28672 * ((b % 2 : Nat) : ℤ) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 87040 + 28672 * ((b % 2 : Nat) : ℤ))
      (hStart : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts t (idxWg0VFullW (groupIdxOfTid t) P.N b) tag (.waitParity (Fwd2D.oVFull (b % 2)) pr) ((b / 2 : Nat) : ℤ),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters e.ev)
      (hDone : ∃ idx tag, tag.releasing = true ∧
        ∃ e : EvInfo L cid M₀ cuts t idx tag (.contrib Fwd2D.oBar2 1) (b : ℤ),
          dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev)
  | kW (b : Nat) (hb : b < P.T * P.N) (ht : t = 0) (hp : p = 0)
      (hBounds : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        132096 + 28672 * ((b % 2 : Nat) : ℤ) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 160768 + 28672 * ((b % 2 : Nat) : ℤ))
      (hDone : ∃ tid idx tag, tag.releasing = true ∧
        ∃ e : EvInfo L cid M₀ cuts tid idx tag (.contrib (Fwd2D.oKFull (b % 2)) 28672) ((b / 2 : Nat) : ℤ),
          dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev)
      (hStart : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts 0 (idxT0KEmptyW P.N b) tag (.waitParity (Fwd2D.oKEmpty (b % 2)) pr) (((b / 2 : Nat) : ℤ) - 1),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters e.ev)
      (hUniq : (b % P.N = 0 ∧ iters = [(0, b / P.N)] ∧ AccessChecks.classifyAccess a = some (.kWriteHead (b % 2))) ∨
               (0 < b % P.N ∧ iters = [(1, b % P.N - 1), (0, b / P.N)] ∧ AccessChecks.classifyAccess a = some (.kWriteInner (b % 2))))
  | kR (b : Nat) (hb : b < P.T * P.N) (hRd : a.write = false)
      (hBounds : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        132096 + 28672 * ((b % 2 : Nat) : ℤ) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 160768 + 28672 * ((b % 2 : Nat) : ℤ))
      (hStart : ∃ tid tag pr w, 128 ≤ tid ∧ tid < 384 ∧ (256 ≤ tid → b % P.N = 0) ∧
        ∃ e : EvInfo L cid M₀ cuts tid (idxConsKFullW (groupIdxOfTid tid) P.N b) tag (.waitParity (Fwd2D.oKFull (b % 2)) pr) ((b / 2 : Nat) : ℤ),
          dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters w ∧
          (e.ev = w ∨ MemBefore L cid M₀ cuts e.ev w))
      (hDone : ∃ tid idx tag c, tag.releasing = true ∧
        ∃ e : EvInfo L cid M₀ cuts tid idx tag (.contrib (Fwd2D.oKEmpty (b % 2)) 1) ((b / 2 : Nat) : ℤ),
          dSum.EvAtOrAfterDone L cid M₀ cuts a t iters c ∧
          MemBefore L cid M₀ cuts c e.ev)
  | qW (k : Nat) (hk : k < P.T) (ht : t = 0) (hp : p = 0) (hit : iters = [(0, k)])
      (hcls : AccessChecks.classifyAccess a = some .qWriteHead)
      (hBounds : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        115712 ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 132096)
      (hDone : ∃ tid idx tag, tag.releasing = true ∧
        ∃ e : EvInfo L cid M₀ cuts tid idx tag (.contrib Fwd2D.oQFull 16384) (k : ℤ),
          dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev)
      (hStart : ∃ tag, ∃ e : EvInfo L cid M₀ cuts 0 (idxHead 0 P.N k 7) tag (.waitRound Fwd2D.oBar8) (k : ℤ),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters e.ev)
  | qR (k : Nat) (hk : k < P.T) (htLo : 128 ≤ t) (htHi : t < 384) (hRd : a.write = false)
      (hBounds : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        115712 ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 132096)
      (hStart : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts t (idxHead (groupIdxOfTid t) P.N k 0) tag (.waitParity Fwd2D.oQFull pr) (k : ℤ),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters e.ev)
      (hDone : ∃ idx tag, tag.releasing = true ∧
        ∃ e : EvInfo L cid M₀ cuts t idx tag (.contrib Fwd2D.oBar8 1) ((k + 1 : Nat) : ℤ),
          dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev)
  | vtW (k b sub : Nat) (isTail : Bool) (hk : k < P.T) (hb : b < P.T * P.N)
      (hkb : k = b / P.N) (hbLe : b ≤ k * P.N + (P.N - 1))
      (ht : t < 128) (hp : p < 8) (hbytes : a.bytes = 2)
      (hBounds : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        1024 + 28672 * ((b % 2 : Nat) : ℤ) ≤ addr ∧ addr + 2 ≤ 29696 + 28672 * ((b % 2 : Nat) : ℤ))
      (hStartBarO : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts t (idxHead (groupIdxOfTid t) P.N k (wg0BarOIdx (groupIdxOfTid t))) tag (.waitParity Fwd2D.oBarO pr) ((k : ℤ) - 1),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters e.ev)
      (hStartVtEmpty : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts t (idxWg0VtEmptyW (groupIdxOfTid t) P.N b) tag (.waitParity (Fwd2D.oVtEmpty (b % 2)) pr) (((b / 2 : Nat) : ℤ) - 1),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters e.ev)
      (hDoneVtFull : ∃ idx tag, tag.releasing = true ∧
        ∃ e : EvInfo L cid M₀ cuts t idx tag (.contrib (Fwd2D.oVtFull (b % 2)) 1) ((b / 2 : Nat) : ℤ),
          dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev)
      (hChunk :
        let addrs := if isTail then AccessChecks.vtTailAddrs else AccessChecks.vtInnerAddrs
        let stTerm := if isTail then AccessChecks.stageT147 else AccessChecks.stageT62
        let baseOff := if b % 2 = 0 then 1024 else 29696
        (isTail = decide (b % P.N = P.N - 1)) ∧
        iters = (if isTail then [(0, k)] else [(1, b % P.N), (0, k)]) ∧
        AccessChecks.classifyAccess a = some (if isTail then .vtWriteTail (groupIdxOfTid t) sub else .vtWriteInner (groupIdxOfTid t) sub) ∧
        sub < addrs.length ∧
        ∃ ch < 1792,
          chunkOf [(stTerm, ((b % 2 : Nat) : ℤ))] addrs 0 baseOff sub (t / 4) (p / 2) = some ch ∧
          evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.addr =
            some ((baseOff : ℤ) + 16 * (ch : ℤ) + 4 * ((t % 4 : Nat) : ℤ) + 2 * ((p % 2 : Nat) : ℤ)))
  | vtR (k b : Nat) (hk : k < P.T) (hb : b < P.T * P.N) (hkb : k = b / P.N) (hRd : a.write = false)
      (hBounds : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        1024 + 28672 * ((b % 2 : Nat) : ℤ) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 29696 + 28672 * ((b % 2 : Nat) : ℤ))
      (hStartVtFull : ∃ tid tag pr w, 128 ≤ tid ∧ tid < 384 ∧ (256 ≤ tid → b % P.N = P.N - 1) ∧
        ∃ e : EvInfo L cid M₀ cuts tid (idxConsVtFullW (groupIdxOfTid tid) P.N b) tag (.waitParity (Fwd2D.oVtFull (b % 2)) pr) ((b / 2 : Nat) : ℤ),
          dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters w ∧
          (e.ev = w ∨ MemBefore L cid M₀ cuts e.ev w))
      (hDoneVtEmpty : ∃ idx tag, tag.releasing = true ∧
        ∃ e : EvInfo L cid M₀ cuts t idx tag (.contrib (Fwd2D.oVtEmpty (b % 2)) 1) ((b / 2 : Nat) : ℤ),
          dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev)
      (hDoneBar1 : ∃ idx tag, tag.releasing = true ∧
        ∃ e : EvInfo L cid M₀ cuts t idx tag (.contrib Fwd2D.oBar1 1) ((2 * k : Nat) : ℤ),
          dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev)
  | oW (k sub : Nat) (hk : k < P.T) (htLo : 128 ≤ t) (htHi : t < 384) (hp : p < 8)
      (hit : iters = [(0, k)]) (hbytes : a.bytes = 2)
      (hpath : ∃ p2 ≥ 80, a.syncPath = [TaggedHb.l0Place (groupIdxOfTid t), p2])
      (hBounds : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        0 ≤ addr ∧ addr + 2 ≤ 32768)
      (hStartBar1 : ∃ tag, ∃ e : EvInfo L cid M₀ cuts t (idxTail (groupIdxOfTid t) P.N k 6) tag (.waitRound Fwd2D.oBar1) ((2 * k : Nat) : ℤ),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters e.ev)
      (hStartVtFullTail : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts t (idxTail (groupIdxOfTid t) P.N k 1) tag
          (.waitParity (Fwd2D.oVtFull ((k * P.N + (P.N - 1)) % 2)) pr) (((k * P.N + (P.N - 1)) / 2 : Nat) : ℤ),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters e.ev)
      (hDoneBar1 : ∃ idx tag, tag.releasing = true ∧
        ∃ e : EvInfo L cid M₀ cuts t idx tag (.contrib Fwd2D.oBar1 1) ((2 * k + 1 : Nat) : ℤ),
          dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev)
      (hChunk : AccessChecks.classifyAccess a = some (.oWrite (groupIdxOfTid t) sub) ∧
        sub < AccessChecks.oAddrs.length ∧
        ∃ ch < 2048,
          chunkOf [] AccessChecks.oAddrs 32 0 sub (t / 4 - 32) (p / 2) = some ch ∧
          evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.addr =
            some (16 * (ch : ℤ) + 4 * ((t % 4 : Nat) : ℤ) + 2 * ((p % 2 : Nat) : ℤ)))
  | oR (k : Nat) (hk : k < P.T) (ht : t = 352) (hit : iters = [(0, k)]) (hRd : a.write = false)
      (hpath : ∃ p2 ≥ 80, a.syncPath = [TaggedHb.l0Place (groupIdxOfTid t), p2])
      (hBounds : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        0 ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 32768)
      (hStartBar1 : ∃ tag, ∃ e : EvInfo L cid M₀ cuts 352 (idxTail 7 P.N k 9) tag (.waitRound Fwd2D.oBar1) ((2 * k + 1 : Nat) : ℤ),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters e.ev)
      (hDoneBarO : ∃ idx tag, tag.releasing = true ∧
        ∃ e : EvInfo L cid M₀ cuts 352 idx tag (.contrib Fwd2D.oBarO 1) (k : ℤ),
          dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev)

private theorem findIdx?_eq_some_getElem {α : Type} {p : α → Bool} {xs : List α} {i : Nat}
    (h : xs.findIdx? p = some i) : ∃ hi : i < xs.length, p (xs[i]'hi) = true := by
  induction xs generalizing i with
  | nil => simp [List.findIdx?_nil] at h
  | cons x rest ih =>
    rw [List.findIdx?_cons] at h
    cases hp : p x with
    | true => simp [hp] at h; subst h; exact ⟨by simp, hp⟩
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : rest.findIdx? p with
      | none => rw [hf] at h; cases h
      | some j =>
        rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨hj, hpj⟩ := ih hf
        exact ⟨by simp; omega, by simpa using hpj⟩

private theorem if_eq_some_elim {α : Type} {c : Bool} {t e : Option α} {x : α}
    (h : (if c = true then t else e) = some x) :
    (c = true ∧ t = some x) ∨ (c = false ∧ e = some x) := by
  cases c
  · right; exact ⟨rfl, by simpa using h⟩
  · left; exact ⟨rfl, by simpa using h⟩

private theorem batch_lt_mul {k m T N : Nat} (hk : k < T) (hm : m < N) :
    k * N + m < T * N := by
  have : (k + 1) * N ≤ T * N := Nat.mul_le_mul_right N hk
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private theorem batch_le_of_k_le {b k₁ k₂ N : Nat} (hb : b ≤ k₁ * N + (N - 1)) (hle : k₁ ≤ k₂) :
    b ≤ k₂ * N + (N - 1) := by
  have := Nat.mul_le_mul_right N hle
  omega

private theorem decodeOcc {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hbAll : ∀ t < 384, BaseEnv P (cutThreadEnv cuts L cid t))
    (hT : TaggedEq P L cid M₀ cuts)
    {a : SharedAccessSummary} {cls : AC} {t p : Nat} {iters : List (Nat × Nat)}
    (haMem : a ∈ summary.sharedAccesses)
    (hcls : AccessChecks.classifyAccess a = some cls)
    (hocc : ActiveSharedOccExt L cid M₀ cuts a t p iters) :
    BufRole P L cid M₀ cuts a t p iters := by
  obtain ⟨ht, hp, hv, hgrd⟩ := hocc
  have ht384 : t < 384 := ht
  have hb := hbAll t ht384
  have hNpos := P.hN_pos
  have hclsOrig := hcls
  unfold AccessChecks.classifyAccess at hcls
  dsimp only at hcls
  rcases if_eq_some_elim hcls with ⟨_, hcls⟩ | ⟨hddF, hcls⟩
  · cases hcls
  have hdd0 : a.doneDelta = 0 := by simp at hddF; exact hddF
  rcases if_eq_some_elim hcls with ⟨h1, hcls⟩ | ⟨_, hcls⟩
  · rcases if_eq_some_elim hcls with ⟨hq1, hcls⟩ | ⟨_, hcls⟩
    · -- qWriteHead
      simp only [Option.some.injEq] at hcls; subst hcls
      simp only [Bool.and_eq_true, beq_iff_eq] at h1 hq1
      have ⟨k, hk, hit, hgi0⟩ := decode_1D (by omega) ht384 hb hq1.1.1.1.2 hq1.1.2 hv hgrd
      subst hit
      have ht0 := tid_eq_zero_of_gi0 ht384 hgi0; subst ht0
      have hp0 : p = 0 := by omega
      subst hp0
      have haddr := evalPure_sound (atoms := []) (env := accessValEnv cuts L cid 0 0 [(0, k)]) (M₀ := M₀)
        (fun _ h => by cases h) rfl rfl hq1.2
      refine BufRole.qW k hk rfl rfl rfl hclsOrig (fun addr ha => by rw [haddr] at ha; cases ha; omega) ?_ ?_
      · exact ⟨_, _, _, rfl, ev_copyQ0 hT hk, done_of_copy _ h1.1.2 rfl rfl hq1.1.1.2.symm rfl⟩
      · exact ⟨_, ev_t0_head_bar8W hT hk, start_of_ev _ rfl rfl (by rw [hq1.1.1.2]; exact progPosLt_of_same_outer_lt rfl rfl (by omega))⟩
    rcases if_eq_some_elim hcls with ⟨h2, hcls⟩ | ⟨_, hcls⟩
    · rcases if_eq_some_elim hcls with ⟨hv0, hcls⟩ | ⟨_, hcls⟩
      · -- vWriteHead 0
        simp only [Option.some.injEq] at hcls; subst hcls
        simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 hv0
        have ⟨k, hk, hit, ht0, hs0⟩ := decode_headStage (Or.inl rfl) ht384 hb h2.2 hv0.1.2 hv hgrd
        subst hit; subst ht0; have hp0 : p = 0 := by omega
        subst hp0
        have hst := (eval_head_terms (env := accessValEnv cuts L cid 0 0 [(0, k)]) (M₀ := M₀) (t := 0) (accessValEnv_baseEnv hb) rfl rfl hk).2.2.2.2.1
        have haddr := evalPure_sound (atoms := [(AccessChecks.stageT7, 0)]) (env := accessValEnv cuts L cid 0 0 [(0, k)]) (M₀ := M₀)
          (fun q hq => by simp at hq; subst hq; simpa [← hs0] using hst) rfl rfl hv0.2
        have hbLt : k * P.N < P.T * P.N := Nat.mul_lt_mul_of_pos_right hk hNpos
        have hidx : idxT0VEmptyW P.N (k * P.N) = idxHead 0 P.N k 0 := by
          simp [idxT0VEmptyW, Nat.mul_mod_left, Nat.mul_div_cancel k hNpos]
        refine BufRole.vW (k * P.N) hbLt rfl rfl (fun addr ha => by rw [haddr] at ha; cases ha; rw [← hs0]; omega) ?_ ?_ ?_
        · refine ⟨_, _, _, rfl, ev_copyV0 hT hk, done_of_copy _ h1.1.2 rfl rfl ?_ rfl⟩; simp [hv0.1.1, ← hs0]
        · rw [hidx]; refine ⟨_, _, ev_t0_head_vEmptyW hT hk, start_of_ev _ rfl rfl ?_⟩
          rw [hv0.1.1, ← hs0]; exact progPosLt_of_same_outer_lt rfl rfl (by omega)
        · left; refine ⟨Nat.mul_mod_left k P.N, ?_, ?_⟩
          · rw [Nat.mul_div_cancel k hNpos]
          · simpa [← hs0] using hclsOrig
      rcases if_eq_some_elim hcls with ⟨hv1, hcls⟩ | ⟨_, hcls⟩
      · -- vWriteHead 1
        simp only [Option.some.injEq] at hcls; subst hcls
        simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 hv1
        have ⟨k, hk, hit, ht0, hs1⟩ := decode_headStage (Or.inr rfl) ht384 hb h2.2 hv1.1.2 hv hgrd
        subst hit; subst ht0; have hp0 : p = 0 := by omega
        subst hp0
        have hst := (eval_head_terms (env := accessValEnv cuts L cid 0 0 [(0, k)]) (M₀ := M₀) (t := 0) (accessValEnv_baseEnv hb) rfl rfl hk).2.2.2.2.1
        have haddr := evalPure_sound (atoms := [(AccessChecks.stageT7, 1)]) (env := accessValEnv cuts L cid 0 0 [(0, k)]) (M₀ := M₀)
          (fun q hq => by simp at hq; subst hq; simpa [← hs1] using hst) rfl rfl hv1.2
        have hbLt : k * P.N < P.T * P.N := Nat.mul_lt_mul_of_pos_right hk hNpos
        have hidx : idxT0VEmptyW P.N (k * P.N) = idxHead 0 P.N k 0 := by
          simp [idxT0VEmptyW, Nat.mul_mod_left, Nat.mul_div_cancel k hNpos]
        refine BufRole.vW (k * P.N) hbLt rfl rfl (fun addr ha => by rw [haddr] at ha; cases ha; rw [← hs1]; omega) ?_ ?_ ?_
        · refine ⟨_, _, _, rfl, ev_copyV0 hT hk, done_of_copy _ h1.1.2 rfl rfl ?_ rfl⟩; simp [hv1.1.1, ← hs1]
        · rw [hidx]; refine ⟨_, _, ev_t0_head_vEmptyW hT hk, start_of_ev _ rfl rfl ?_⟩
          rw [hv1.1.1, ← hs1]; exact progPosLt_of_same_outer_lt rfl rfl (by omega)
        · left; refine ⟨Nat.mul_mod_left k P.N, ?_, ?_⟩
          · rw [Nat.mul_div_cancel k hNpos]
          · simpa [← hs1] using hclsOrig
      rcases if_eq_some_elim hcls with ⟨hk0, hcls⟩ | ⟨_, hcls⟩
      · -- kWriteHead 0
        simp only [Option.some.injEq] at hcls; subst hcls
        simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 hk0
        have ⟨k, hk, hit, ht0, hs0⟩ := decode_headStage (Or.inl rfl) ht384 hb h2.2 hk0.1.2 hv hgrd
        subst hit; subst ht0; have hp0 : p = 0 := by omega
        subst hp0
        have hst := (eval_head_terms (env := accessValEnv cuts L cid 0 0 [(0, k)]) (M₀ := M₀) (t := 0) (accessValEnv_baseEnv hb) rfl rfl hk).2.2.2.2.1
        have haddr := evalPure_sound (atoms := [(AccessChecks.stageT7, 0)]) (env := accessValEnv cuts L cid 0 0 [(0, k)]) (M₀ := M₀)
          (fun q hq => by simp at hq; subst hq; simpa [← hs0] using hst) rfl rfl hk0.2
        have hbLt : k * P.N < P.T * P.N := Nat.mul_lt_mul_of_pos_right hk hNpos
        have hidx : idxT0KEmptyW P.N (k * P.N) = idxHead 0 P.N k 3 := by
          simp [idxT0KEmptyW, Nat.mul_mod_left, Nat.mul_div_cancel k hNpos]
        refine BufRole.kW (k * P.N) hbLt rfl rfl (fun addr ha => by rw [haddr] at ha; cases ha; rw [← hs0]; omega) ?_ ?_ ?_
        · refine ⟨_, _, _, rfl, ev_copyK0 hT hk, done_of_copy _ h1.1.2 rfl rfl ?_ rfl⟩; simp [hk0.1.1, ← hs0]
        · rw [hidx]; refine ⟨_, _, ev_t0_head_kEmptyW hT hk, start_of_ev _ rfl rfl ?_⟩
          rw [hk0.1.1, ← hs0]; exact progPosLt_of_same_outer_lt rfl rfl (by omega)
        · left; refine ⟨Nat.mul_mod_left k P.N, ?_, ?_⟩
          · rw [Nat.mul_div_cancel k hNpos]
          · simpa [← hs0] using hclsOrig
      rcases if_eq_some_elim hcls with ⟨hk1, hcls⟩ | ⟨_, hcls⟩
      · -- kWriteHead 1
        simp only [Option.some.injEq] at hcls; subst hcls
        simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 hk1
        have ⟨k, hk, hit, ht0, hs1⟩ := decode_headStage (Or.inr rfl) ht384 hb h2.2 hk1.1.2 hv hgrd
        subst hit; subst ht0; have hp0 : p = 0 := by omega
        subst hp0
        have hst := (eval_head_terms (env := accessValEnv cuts L cid 0 0 [(0, k)]) (M₀ := M₀) (t := 0) (accessValEnv_baseEnv hb) rfl rfl hk).2.2.2.2.1
        have haddr := evalPure_sound (atoms := [(AccessChecks.stageT7, 1)]) (env := accessValEnv cuts L cid 0 0 [(0, k)]) (M₀ := M₀)
          (fun q hq => by simp at hq; subst hq; simpa [← hs1] using hst) rfl rfl hk1.2
        have hbLt : k * P.N < P.T * P.N := Nat.mul_lt_mul_of_pos_right hk hNpos
        have hidx : idxT0KEmptyW P.N (k * P.N) = idxHead 0 P.N k 3 := by
          simp [idxT0KEmptyW, Nat.mul_mod_left, Nat.mul_div_cancel k hNpos]
        refine BufRole.kW (k * P.N) hbLt rfl rfl (fun addr ha => by rw [haddr] at ha; cases ha; rw [← hs1]; omega) ?_ ?_ ?_
        · refine ⟨_, _, _, rfl, ev_copyK0 hT hk, done_of_copy _ h1.1.2 rfl rfl ?_ rfl⟩; simp [hk1.1.1, ← hs1]
        · rw [hidx]; refine ⟨_, _, ev_t0_head_kEmptyW hT hk, start_of_ev _ rfl rfl ?_⟩
          rw [hk1.1.1, ← hs1]; exact progPosLt_of_same_outer_lt rfl rfl (by omega)
        · left; refine ⟨Nat.mul_mod_left k P.N, ?_, ?_⟩
          · rw [Nat.mul_div_cancel k hNpos]
          · simpa [← hs1] using hclsOrig
      cases hcls
    rcases if_eq_some_elim hcls with ⟨h3, hcls⟩ | ⟨_, hcls⟩
    · rcases if_eq_some_elim hcls with ⟨hvi0, hcls⟩ | ⟨_, hcls⟩
      · -- vWriteInner 0
        simp only [Option.some.injEq] at hcls; subst hcls
        simp only [Bool.and_eq_true, beq_iff_eq] at h1 h3 hvi0
        have ⟨k, hk, m, hm, hit, ht0, hs0⟩ := decode_innerStage (Or.inl rfl) ht384 hb h3.2 hvi0.1.2 hv hgrd
        subst hit; subst ht0; have hp0 : p = 0 := by omega
        subst hp0
        have hst := (eval_inner_terms (env := accessValEnv cuts L cid 0 0 [(1, m), (0, k)]) (M₀ := M₀) (t := 0) (accessValEnv_baseEnv hb) rfl rfl rfl hk hm).2.2.1
        have haddr := evalPure_sound (atoms := [(AccessChecks.stageT65, 0)]) (env := accessValEnv cuts L cid 0 0 [(1, m), (0, k)]) (M₀ := M₀)
          (fun q hq => by simp at hq; subst hq; simpa [← hs0] using hst) rfl rfl hvi0.2
        have hbLt : k * P.N + m + 1 < P.T * P.N := by simpa [Nat.add_assoc] using batch_lt_mul hk (m := m + 1) (by omega)
        have hbm : (k * P.N + m + 1) % P.N = m + 1 := by
          have : k * P.N + m + 1 = (m + 1) + k * P.N := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hbk : (k * P.N + m + 1) / P.N = k := by
          have : k * P.N + m + 1 = (m + 1) + k * P.N := by omega
          rw [this, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hidx : idxT0VEmptyW P.N (k * P.N + m + 1) = idxInner 0 P.N k m 0 := by
          simp [idxT0VEmptyW, hbm, hbk]
        refine BufRole.vW (k * P.N + m + 1) hbLt rfl rfl (fun addr ha => by rw [haddr] at ha; cases ha; rw [← hs0]; omega) ?_ ?_ ?_
        · refine ⟨_, _, _, rfl, ev_copyV1 hT hk hm, done_of_copy _ h1.1.2 rfl rfl ?_ rfl⟩; simp [hvi0.1.1, ← hs0]
        · rw [hidx]; refine ⟨_, _, ev_t0_inner_vEmptyW hT hk hm, start_of_ev _ rfl rfl ?_⟩
          rw [hvi0.1.1, ← hs0]; exact progPosLt_of_same_inner_lt (by omega)
        · right; refine ⟨by omega, by simp [hbm, hbk], by simpa [← hs0] using hclsOrig⟩
      rcases if_eq_some_elim hcls with ⟨hvi1, hcls⟩ | ⟨_, hcls⟩
      · -- vWriteInner 1
        simp only [Option.some.injEq] at hcls; subst hcls
        simp only [Bool.and_eq_true, beq_iff_eq] at h1 h3 hvi1
        have ⟨k, hk, m, hm, hit, ht0, hs1⟩ := decode_innerStage (Or.inr rfl) ht384 hb h3.2 hvi1.1.2 hv hgrd
        subst hit; subst ht0; have hp0 : p = 0 := by omega
        subst hp0
        have hst := (eval_inner_terms (env := accessValEnv cuts L cid 0 0 [(1, m), (0, k)]) (M₀ := M₀) (t := 0) (accessValEnv_baseEnv hb) rfl rfl rfl hk hm).2.2.1
        have haddr := evalPure_sound (atoms := [(AccessChecks.stageT65, 1)]) (env := accessValEnv cuts L cid 0 0 [(1, m), (0, k)]) (M₀ := M₀)
          (fun q hq => by simp at hq; subst hq; simpa [← hs1] using hst) rfl rfl hvi1.2
        have hbLt : k * P.N + m + 1 < P.T * P.N := by simpa [Nat.add_assoc] using batch_lt_mul hk (m := m + 1) (by omega)
        have hbm : (k * P.N + m + 1) % P.N = m + 1 := by
          have : k * P.N + m + 1 = (m + 1) + k * P.N := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hbk : (k * P.N + m + 1) / P.N = k := by
          have : k * P.N + m + 1 = (m + 1) + k * P.N := by omega
          rw [this, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hidx : idxT0VEmptyW P.N (k * P.N + m + 1) = idxInner 0 P.N k m 0 := by
          simp [idxT0VEmptyW, hbm, hbk]
        refine BufRole.vW (k * P.N + m + 1) hbLt rfl rfl (fun addr ha => by rw [haddr] at ha; cases ha; rw [← hs1]; omega) ?_ ?_ ?_
        · refine ⟨_, _, _, rfl, ev_copyV1 hT hk hm, done_of_copy _ h1.1.2 rfl rfl ?_ rfl⟩; simp [hvi1.1.1, ← hs1]
        · rw [hidx]; refine ⟨_, _, ev_t0_inner_vEmptyW hT hk hm, start_of_ev _ rfl rfl ?_⟩
          rw [hvi1.1.1, ← hs1]; exact progPosLt_of_same_inner_lt (by omega)
        · right; refine ⟨by omega, by simp [hbm, hbk], by simpa [← hs1] using hclsOrig⟩
      rcases if_eq_some_elim hcls with ⟨hki0, hcls⟩ | ⟨_, hcls⟩
      · -- kWriteInner 0
        simp only [Option.some.injEq] at hcls; subst hcls
        simp only [Bool.and_eq_true, beq_iff_eq] at h1 h3 hki0
        have ⟨k, hk, m, hm, hit, ht0, hs0⟩ := decode_innerStage (Or.inl rfl) ht384 hb h3.2 hki0.1.2 hv hgrd
        subst hit; subst ht0; have hp0 : p = 0 := by omega
        subst hp0
        have hst := (eval_inner_terms (env := accessValEnv cuts L cid 0 0 [(1, m), (0, k)]) (M₀ := M₀) (t := 0) (accessValEnv_baseEnv hb) rfl rfl rfl hk hm).2.2.1
        have haddr := evalPure_sound (atoms := [(AccessChecks.stageT65, 0)]) (env := accessValEnv cuts L cid 0 0 [(1, m), (0, k)]) (M₀ := M₀)
          (fun q hq => by simp at hq; subst hq; simpa [← hs0] using hst) rfl rfl hki0.2
        have hbLt : k * P.N + m + 1 < P.T * P.N := by simpa [Nat.add_assoc] using batch_lt_mul hk (m := m + 1) (by omega)
        have hbm : (k * P.N + m + 1) % P.N = m + 1 := by
          have : k * P.N + m + 1 = (m + 1) + k * P.N := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hbk : (k * P.N + m + 1) / P.N = k := by
          have : k * P.N + m + 1 = (m + 1) + k * P.N := by omega
          rw [this, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hidx : idxT0KEmptyW P.N (k * P.N + m + 1) = idxInner 0 P.N k m 3 := by
          simp [idxT0KEmptyW, hbm, hbk]
        refine BufRole.kW (k * P.N + m + 1) hbLt rfl rfl (fun addr ha => by rw [haddr] at ha; cases ha; rw [← hs0]; omega) ?_ ?_ ?_
        · refine ⟨_, _, _, rfl, ev_copyK1 hT hk hm, done_of_copy _ h1.1.2 rfl rfl ?_ rfl⟩; simp [hki0.1.1, ← hs0]
        · rw [hidx]; refine ⟨_, _, ev_t0_inner_kEmptyW hT hk hm, start_of_ev _ rfl rfl ?_⟩
          rw [hki0.1.1, ← hs0]; exact progPosLt_of_same_inner_lt (by omega)
        · right; refine ⟨by omega, by simp [hbm, hbk], by simpa [← hs0] using hclsOrig⟩
      rcases if_eq_some_elim hcls with ⟨hki1, hcls⟩ | ⟨_, hcls⟩
      · -- kWriteInner 1
        simp only [Option.some.injEq] at hcls; subst hcls
        simp only [Bool.and_eq_true, beq_iff_eq] at h1 h3 hki1
        have ⟨k, hk, m, hm, hit, ht0, hs1⟩ := decode_innerStage (Or.inr rfl) ht384 hb h3.2 hki1.1.2 hv hgrd
        subst hit; subst ht0; have hp0 : p = 0 := by omega
        subst hp0
        have hst := (eval_inner_terms (env := accessValEnv cuts L cid 0 0 [(1, m), (0, k)]) (M₀ := M₀) (t := 0) (accessValEnv_baseEnv hb) rfl rfl rfl hk hm).2.2.1
        have haddr := evalPure_sound (atoms := [(AccessChecks.stageT65, 1)]) (env := accessValEnv cuts L cid 0 0 [(1, m), (0, k)]) (M₀ := M₀)
          (fun q hq => by simp at hq; subst hq; simpa [← hs1] using hst) rfl rfl hki1.2
        have hbLt : k * P.N + m + 1 < P.T * P.N := by simpa [Nat.add_assoc] using batch_lt_mul hk (m := m + 1) (by omega)
        have hbm : (k * P.N + m + 1) % P.N = m + 1 := by
          have : k * P.N + m + 1 = (m + 1) + k * P.N := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hbk : (k * P.N + m + 1) / P.N = k := by
          have : k * P.N + m + 1 = (m + 1) + k * P.N := by omega
          rw [this, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hidx : idxT0KEmptyW P.N (k * P.N + m + 1) = idxInner 0 P.N k m 3 := by
          simp [idxT0KEmptyW, hbm, hbk]
        refine BufRole.kW (k * P.N + m + 1) hbLt rfl rfl (fun addr ha => by rw [haddr] at ha; cases ha; rw [← hs1]; omega) ?_ ?_ ?_
        · refine ⟨_, _, _, rfl, ev_copyK1 hT hk hm, done_of_copy _ h1.1.2 rfl rfl ?_ rfl⟩; simp [hki1.1.1, ← hs1]
        · rw [hidx]; refine ⟨_, _, ev_t0_inner_kEmptyW hT hk hm, start_of_ev _ rfl rfl ?_⟩
          rw [hki1.1.1, ← hs1]; exact progPosLt_of_same_inner_lt (by omega)
        · right; refine ⟨by omega, by simp [hbm, hbk], by simpa [← hs1] using hclsOrig⟩
      cases hcls
    cases hcls
  rcases if_eq_some_elim hcls with ⟨hwg0, hcls⟩ | ⟨_, hcls⟩
  · rcases if_eq_some_elim hcls with ⟨hwg0i, hcls⟩ | ⟨_, hcls⟩
    · rcases if_eq_some_elim hcls with ⟨hwg0nw, hcls⟩ | ⟨_, hcls⟩
      · -- vReadInner
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hwg0 hwg0i hwg0nw
        rcases if_eq_some_elim hcls with ⟨hva, hcls⟩ | ⟨_, hcls⟩; swap; cases hcls
        simp only [Option.some.injEq] at hcls; subst hcls
        have ⟨k, hk, m, hm, hit, hgiEq⟩ := decode_2D (by omega) ht384 hb hwg0i.1.1 hwg0i.2 hv hgrd
        subst hit
        have ht128 := tid_lt_128_of_gi_lt3 ht384 (by omega)
        have hp8 : p < 8 := by omega
        have hbLt : k * P.N + m < P.T * P.N := batch_lt_mul hk (by omega)
        have hbk : (k * P.N + m) / P.N = k := by
          have : k * P.N + m = m + k * P.N := by omega
          rw [this, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hbm : (k * P.N + m) % P.N = m := by
          have : k * P.N + m = m + k * P.N := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hidx : idxWg0VFullW (groupIdxOfTid t) P.N (k * P.N + m) = idxInner (groupIdxOfTid t) P.N k m (wg0InnerOff (groupIdxOfTid t)) := by
          simp [idxWg0VFullW, hbm, hbk, hm]
        obtain ⟨ad, hadMem, hadEq⟩ := List.any_eq_true.mp hva
        rw [symTermEq_iff] at hadEq
        have hst := (eval_inner_terms (env := accessValEnv cuts L cid t p [(1, m), (0, k)]) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl rfl rfl hk hm).2.2.2.2.1
        have hB : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p [(1, m), (0, k)]) M₀ a.addr = some addr →
            58368 + 28672 * (((k * P.N + m) % 2 : Nat) : ℤ) ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 87040 + 28672 * (((k * P.N + m) % 2 : Nat) : ℤ) := by
          intro addr ha; rw [hadEq] at ha
          by_cases hs0 : (k * P.N + m) % 2 = 0
          · obtain ⟨z, hz, hlo, hhi⟩ := checkBounds8V_sound (by omega) (by omega) AccessChecks.thm_vReadIn0 ht128 hp8 hadMem
              (fun q hq => by simp at hq; subst hq; simpa [hs0] using hst) rfl rfl
            rw [hz] at ha; cases ha; rw [hs0, hwg0.1.2]; omega
          · have hs1 : (k * P.N + m) % 2 = 1 := by omega
            obtain ⟨z, hz, hlo, hhi⟩ := checkBounds8V_sound (by omega) (by omega) AccessChecks.thm_vReadIn1 ht128 hp8 hadMem
              (fun q hq => by simp at hq; subst hq; simpa [hs1] using hst) rfl rfl
            rw [hz] at ha; cases ha; rw [hs1, hwg0.1.2]; omega
        refine BufRole.vR (k * P.N + m) hbLt ht128 hwg0nw hB ?_ ?_
        · rw [hidx]; refine ⟨_, _, ev_wg0_inner_vFullW hT ht128 hk hm, start_of_ev _ rfl rfl ?_⟩
          rw [hwg0i.1.2, ← hgiEq, l0Place_eq, l1Place_eq]
          apply progPosLt_of_same_inner_lt
          have hgi3 : groupIdxOfTid t < 3 := by omega
          unfold wg0InnerBasePl AccessChecks.wg0InnerPl
          generalize groupIdxOfTid t = g at hgi3 ⊢; interval_cases g <;> simp <;> omega
        · refine ⟨_, _, rfl, ev_wg0_inner_bar2C hT ht128 hk hm, done_of_sync _ hwg0.1.1.2 rfl rfl rfl ?_⟩
          rw [hwg0i.1.2, ← hgiEq, l0Place_eq, l1Place_eq]
          apply progPosLe_of_same_inner_le
          have hgi3 : groupIdxOfTid t < 3 := by omega
          unfold wg0InnerBasePl AccessChecks.wg0InnerPl
          generalize groupIdxOfTid t = g at hgi3 ⊢; interval_cases g <;> simp <;> omega
      · -- vtWriteInner
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hwg0 hwg0i
        cases hfi : AccessChecks.vtInnerAddrs.findIdx? (symTermEq a.addr) with
        | none => rw [hfi] at hcls; cases hcls
        | some sub =>
          rw [hfi] at hcls; simp only [Option.some.injEq] at hcls; subst hcls
          obtain ⟨hsubLt, hsubEq⟩ := findIdx?_eq_some_getElem hfi
          rw [symTermEq_iff] at hsubEq
          have ⟨k, hk, m, hm, hit, hgiEq⟩ := decode_2D (by omega) ht384 hb hwg0i.1.1 hwg0i.2 hv hgrd
          subst hit
          have ht128 := tid_lt_128_of_gi_lt3 ht384 (by omega)
          have hp8 : p < 8 := by omega
          have hbLt : k * P.N + m < P.T * P.N := batch_lt_mul hk (by omega)
          have hbk : k = (k * P.N + m) / P.N := by
            have : k * P.N + m = m + k * P.N := by omega
            rw [this, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hbm : (k * P.N + m) % P.N = m := by
            have : k * P.N + m = m + k * P.N := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hidx : idxWg0VtEmptyW (groupIdxOfTid t) P.N (k * P.N + m) = idxInner (groupIdxOfTid t) P.N k m (wg0InnerOff (groupIdxOfTid t) + 1) := by
            simp [idxWg0VtEmptyW, hbm, ← hbk, hm]
          have hst := (eval_inner_terms (env := accessValEnv cuts L cid t p [(1, m), (0, k)]) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl rfl rfl hk hm).2.2.2.2.1
          have hCh : ∃ ch < 1792,
              chunkOf [(AccessChecks.stageT62, (((k * P.N + m) % 2 : Nat) : ℤ))] AccessChecks.vtInnerAddrs 0
                (if (k * P.N + m) % 2 = 0 then 1024 else 29696) sub (t / 4) (p / 2) = some ch ∧
              evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p [(1, m), (0, k)]) M₀ a.addr =
                some (((if (k * P.N + m) % 2 = 0 then 1024 else 29696 : Nat) : ℤ) + 16 * (ch : ℤ) + 4 * ((t % 4 : Nat) : ℤ) + 2 * ((p % 2 : Nat) : ℤ)) := by
            rw [hsubEq]
            by_cases hs0 : (k * P.N + m) % 2 = 0
            · simp only [hs0, ↓reduceIte, Nat.cast_zero]
              simpa using chunk_bounds_and_disj (wLo := 0) (wCnt := 32) (baseOff := 1024) (maxChunk := 1792)
                (by omega) (by omega) AccessChecks.thm_VtIn0_disj hsubLt (by omega) (by omega) ht384 hp8
                (fun q hq => by simp at hq; subst hq; simpa [hs0] using hst) rfl rfl
            · have hs1 : (k * P.N + m) % 2 = 1 := by omega
              simp only [hs1, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, Nat.cast_one]
              simpa using chunk_bounds_and_disj (wLo := 0) (wCnt := 32) (baseOff := 29696) (maxChunk := 1792)
                (by omega) (by omega) AccessChecks.thm_VtIn1_disj hsubLt (by omega) (by omega) ht384 hp8
                (fun q hq => by simp at hq; subst hq; simpa [hs1] using hst) rfl rfl
          obtain ⟨ch, hchLt, hchEq, haddrEq⟩ := hCh
          have hB : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p [(1, m), (0, k)]) M₀ a.addr = some addr →
              1024 + 28672 * (((k * P.N + m) % 2 : Nat) : ℤ) ≤ addr ∧ addr + 2 ≤ 29696 + 28672 * (((k * P.N + m) % 2 : Nat) : ℤ) := by
            intro addr ha; rw [haddrEq] at ha; cases ha
            have : t % 4 < 4 := Nat.mod_lt _ (by omega); have : p % 2 < 2 := Nat.mod_lt _ (by omega)
            split_ifs <;> omega
          refine BufRole.vtW k (k * P.N + m) sub false hk hbLt hbk (by omega) ht128 hp8 hwg0.1.2 hB ?_ ?_ ?_ ?_
          · refine ⟨_, _, ev_wg0_head_barOW hT ht128 hk, start_of_ev _ rfl rfl ?_⟩
            rw [hwg0i.1.2, ← hgiEq, l0Place_eq, l1Place_eq]
            apply progPosLt_of_same_outer_lt (k := k) rfl rfl
            have hgi3 : groupIdxOfTid t < 3 := by omega
            unfold wg0BarOPl TaggedHb.l1Place
            generalize groupIdxOfTid t = g at hgi3 ⊢; interval_cases g <;> simp <;> omega
          · rw [hidx]; refine ⟨_, _, ev_wg0_inner_vtEmptyW hT ht128 hk hm, start_of_ev _ rfl rfl ?_⟩
            rw [hwg0i.1.2, ← hgiEq, l0Place_eq, l1Place_eq]
            apply progPosLt_of_same_inner_lt
            have hgi3 : groupIdxOfTid t < 3 := by omega
            unfold wg0InnerBasePl AccessChecks.wg0InnerPl
            generalize groupIdxOfTid t = g at hgi3 ⊢; interval_cases g <;> simp <;> omega
          · refine ⟨_, _, rfl, ev_wg0_inner_vtFullC hT ht128 hk hm, done_of_sync _ hwg0.1.1.2 rfl rfl rfl ?_⟩
            rw [hwg0i.1.2, ← hgiEq, l0Place_eq, l1Place_eq]
            apply progPosLe_of_same_inner_le
            have hgi3 : groupIdxOfTid t < 3 := by omega
            unfold wg0InnerBasePl AccessChecks.wg0InnerPl
            generalize groupIdxOfTid t = g at hgi3 ⊢; interval_cases g <;> simp <;> omega
          · refine ⟨by simp [hbm]; omega, by simp [hbm], by simpa [hgiEq] using hclsOrig, hsubLt, ch, hchLt, hchEq, haddrEq⟩
    rcases if_eq_some_elim hcls with ⟨hwg0t, hcls⟩ | ⟨_, hcls⟩
    · rcases if_eq_some_elim hcls with ⟨hwg0tnw, hcls⟩ | ⟨_, hcls⟩
      · -- vReadTail
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hwg0 hwg0t hwg0tnw
        rcases if_eq_some_elim hcls with ⟨hva, hcls⟩ | ⟨_, hcls⟩; swap; cases hcls
        simp only [Option.some.injEq] at hcls; subst hcls
        have ⟨k, hk, hit, hgiEq⟩ := decode_1D (by omega) ht384 hb hwg0t.1.1 hwg0t.2 hv hgrd
        subst hit
        have ht128 := tid_lt_128_of_gi_lt3 ht384 (by omega)
        have hp8 : p < 8 := by omega
        have hbLt : k * P.N + (P.N - 1) < P.T * P.N := batch_lt_mul hk (by omega)
        have hbk : (k * P.N + (P.N - 1)) / P.N = k := by
          have : k * P.N + (P.N - 1) = (P.N - 1) + k * P.N := by omega
          rw [this, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hbm : (k * P.N + (P.N - 1)) % P.N = P.N - 1 := by
          have : k * P.N + (P.N - 1) = (P.N - 1) + k * P.N := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hidx : idxWg0VFullW (groupIdxOfTid t) P.N (k * P.N + (P.N - 1)) = idxTail (groupIdxOfTid t) P.N k 0 := by
          simp [idxWg0VFullW, hbm, hbk]
        obtain ⟨ad, hadMem, hadEq⟩ := List.any_eq_true.mp hva
        rw [symTermEq_iff] at hadEq
        have hst := (eval_head_terms (env := accessValEnv cuts L cid t p [(0, k)]) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl rfl hk).2.2.2.2.2.2.1
        have hB : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p [(0, k)]) M₀ a.addr = some addr →
            58368 + 28672 * (((k * P.N + (P.N - 1)) % 2 : Nat) : ℤ) ≤ addr ∧
            addr + (a.bytes : ℤ) ≤ 87040 + 28672 * (((k * P.N + (P.N - 1)) % 2 : Nat) : ℤ) := by
          intro addr ha; rw [hadEq] at ha
          by_cases hs0 : (k * P.N + (P.N - 1)) % 2 = 0
          · obtain ⟨z, hz, hlo, hhi⟩ := checkBounds8V_sound (by omega) (by omega) AccessChecks.thm_vReadTl0 ht128 hp8 hadMem
              (fun q hq => by simp at hq; subst hq; simpa [hs0] using hst) rfl rfl
            rw [hz] at ha; cases ha; rw [hs0, hwg0.1.2]; omega
          · have hs1 : (k * P.N + (P.N - 1)) % 2 = 1 := by omega
            obtain ⟨z, hz, hlo, hhi⟩ := checkBounds8V_sound (by omega) (by omega) AccessChecks.thm_vReadTl1 ht128 hp8 hadMem
              (fun q hq => by simp at hq; subst hq; simpa [hs1] using hst) rfl rfl
            rw [hz] at ha; cases ha; rw [hs1, hwg0.1.2]; omega
        refine BufRole.vR (k * P.N + (P.N - 1)) hbLt ht128 hwg0tnw hB ?_ ?_
        · rw [hidx]; refine ⟨_, _, ev_wg0_tail_vFullW hT ht128 hk, start_of_ev _ rfl rfl ?_⟩
          rw [hwg0t.1.2, ← hgiEq, l0Place_eq]
          apply progPosLt_of_same_outer_lt rfl rfl
          have hgi3 : groupIdxOfTid t < 3 := by omega
          unfold wg0TailBasePl AccessChecks.wg0TailPl
          generalize groupIdxOfTid t = g at hgi3 ⊢; interval_cases g <;> simp <;> omega
        · refine ⟨_, _, rfl, ev_wg0_tail_bar2C hT ht128 hk, done_of_sync _ hwg0.1.1.2 rfl rfl rfl ?_⟩
          rw [hwg0t.1.2, ← hgiEq, l0Place_eq]
          apply progPosLe_of_same_outer_le
          have hgi3 : groupIdxOfTid t < 3 := by omega
          unfold wg0TailBasePl AccessChecks.wg0TailPl
          generalize groupIdxOfTid t = g at hgi3 ⊢; interval_cases g <;> simp <;> omega
      · -- vtWriteTail
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hwg0 hwg0t
        cases hfi : AccessChecks.vtTailAddrs.findIdx? (symTermEq a.addr) with
        | none => rw [hfi] at hcls; cases hcls
        | some sub =>
          rw [hfi] at hcls; simp only [Option.some.injEq] at hcls; subst hcls
          obtain ⟨hsubLt, hsubEq⟩ := findIdx?_eq_some_getElem hfi
          rw [symTermEq_iff] at hsubEq
          have ⟨k, hk, hit, hgiEq⟩ := decode_1D (by omega) ht384 hb hwg0t.1.1 hwg0t.2 hv hgrd
          subst hit
          have ht128 := tid_lt_128_of_gi_lt3 ht384 (by omega)
          have hp8 : p < 8 := by omega
          have hbLt : k * P.N + (P.N - 1) < P.T * P.N := batch_lt_mul hk (by omega)
          have hbk : k = (k * P.N + (P.N - 1)) / P.N := by
            have : k * P.N + (P.N - 1) = (P.N - 1) + k * P.N := by omega
            rw [this, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hbm : (k * P.N + (P.N - 1)) % P.N = P.N - 1 := by
            have : k * P.N + (P.N - 1) = (P.N - 1) + k * P.N := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hidx : idxWg0VtEmptyW (groupIdxOfTid t) P.N (k * P.N + (P.N - 1)) = idxTail (groupIdxOfTid t) P.N k 1 := by
            simp [idxWg0VtEmptyW, hbm, ← hbk]
          have hst := (eval_head_terms (env := accessValEnv cuts L cid t p [(0, k)]) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl rfl hk).2.2.2.2.2.2.1
          have hCh : ∃ ch < 1792,
              chunkOf [(AccessChecks.stageT147, (((k * P.N + (P.N - 1)) % 2 : Nat) : ℤ))] AccessChecks.vtTailAddrs 0
                (if (k * P.N + (P.N - 1)) % 2 = 0 then 1024 else 29696) sub (t / 4) (p / 2) = some ch ∧
              evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p [(0, k)]) M₀ a.addr =
                some (((if (k * P.N + (P.N - 1)) % 2 = 0 then 1024 else 29696 : Nat) : ℤ) + 16 * (ch : ℤ) + 4 * ((t % 4 : Nat) : ℤ) + 2 * ((p % 2 : Nat) : ℤ)) := by
            rw [hsubEq]
            by_cases hs0 : (k * P.N + (P.N - 1)) % 2 = 0
            · simp only [hs0, ↓reduceIte, Nat.cast_zero]
              simpa using chunk_bounds_and_disj (wLo := 0) (wCnt := 32) (baseOff := 1024) (maxChunk := 1792)
                (by omega) (by omega) AccessChecks.thm_VtTl0_disj hsubLt (by omega) (by omega) ht384 hp8
                (fun q hq => by simp at hq; subst hq; simpa [hs0] using hst) rfl rfl
            · have hs1 : (k * P.N + (P.N - 1)) % 2 = 1 := by omega
              simp only [hs1, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, Nat.cast_one]
              simpa using chunk_bounds_and_disj (wLo := 0) (wCnt := 32) (baseOff := 29696) (maxChunk := 1792)
                (by omega) (by omega) AccessChecks.thm_VtTl1_disj hsubLt (by omega) (by omega) ht384 hp8
                (fun q hq => by simp at hq; subst hq; simpa [hs1] using hst) rfl rfl
          obtain ⟨ch, hchLt, hchEq, haddrEq⟩ := hCh
          have hB : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p [(0, k)]) M₀ a.addr = some addr →
              1024 + 28672 * (((k * P.N + (P.N - 1)) % 2 : Nat) : ℤ) ≤ addr ∧
              addr + 2 ≤ 29696 + 28672 * (((k * P.N + (P.N - 1)) % 2 : Nat) : ℤ) := by
            intro addr ha; rw [haddrEq] at ha; cases ha
            have : t % 4 < 4 := Nat.mod_lt _ (by omega); have : p % 2 < 2 := Nat.mod_lt _ (by omega)
            split_ifs <;> omega
          refine BufRole.vtW k (k * P.N + (P.N - 1)) sub true hk hbLt hbk (by omega) ht128 hp8 hwg0.1.2 hB ?_ ?_ ?_ ?_
          · refine ⟨_, _, ev_wg0_head_barOW hT ht128 hk, start_of_ev _ rfl rfl ?_⟩
            rw [hwg0t.1.2, ← hgiEq, l0Place_eq]
            apply progPosLt_of_same_outer_lt (k := k) rfl rfl
            have hgi3 : groupIdxOfTid t < 3 := by omega
            unfold wg0BarOPl AccessChecks.wg0TailPl
            generalize groupIdxOfTid t = g at hgi3 ⊢; interval_cases g <;> simp <;> omega
          · rw [hidx]; refine ⟨_, _, ev_wg0_tail_vtEmptyW hT ht128 hk, start_of_ev _ rfl rfl ?_⟩
            rw [hwg0t.1.2, ← hgiEq, l0Place_eq]
            apply progPosLt_of_same_outer_lt (k := k) rfl rfl
            have hgi3 : groupIdxOfTid t < 3 := by omega
            unfold wg0TailBasePl AccessChecks.wg0TailPl
            generalize groupIdxOfTid t = g at hgi3 ⊢; interval_cases g <;> simp <;> omega
          · refine ⟨_, _, rfl, ev_wg0_tail_vtFullC hT ht128 hk, done_of_sync _ hwg0.1.1.2 rfl rfl rfl ?_⟩
            rw [hwg0t.1.2, ← hgiEq, l0Place_eq]
            apply progPosLe_of_same_outer_le
            have hgi3 : groupIdxOfTid t < 3 := by omega
            unfold wg0TailBasePl AccessChecks.wg0TailPl
            generalize groupIdxOfTid t = g at hgi3 ⊢; interval_cases g <;> simp <;> omega
          · refine ⟨by simp [hbm], rfl, by simpa [hgiEq] using hclsOrig, hsubLt, ch, hchLt, hchEq, haddrEq⟩
    cases hcls
  rcases if_eq_some_elim hcls with ⟨hoW, hcls⟩ | ⟨_, hcls⟩
  · rcases if_eq_some_elim hcls with ⟨hoWi, hcls⟩ | ⟨_, hcls⟩
    · -- oWrite
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hoW hoWi
      cases hfi : AccessChecks.oAddrs.findIdx? (symTermEq a.addr) with
      | none => rw [hfi] at hcls; cases hcls
      | some sub =>
        rw [hfi] at hcls; simp only [Option.some.injEq] at hcls; subst hcls
        obtain ⟨hsubLt, hsubEq⟩ := findIdx?_eq_some_getElem hfi
        rw [symTermEq_iff] at hsubEq
        have ⟨k, hk, hit, hgiEq⟩ := decode_1D (by omega) ht384 hb hoWi.1.1 hoWi.2 hv hgrd
        subst hit
        have ⟨htLo, htHi⟩ := tid_cons_of_gi ht384 (by omega) (by omega)
        have hp8 : p < 8 := by omega
        have ⟨ch, hchLt, hchEq, haddrEq⟩ := chunk_bounds_and_disj (wLo := 32) (wCnt := 64) (baseOff := 0) (maxChunk := 2048)
          (by omega) (by omega) AccessChecks.thm_O_disj hsubLt (by omega) (by omega) ht384 hp8
          (fun _ h => by cases h) (env := accessValEnv cuts L cid t p [(0, k)]) (M₀ := M₀) rfl rfl
        rw [← hsubEq] at haddrEq
        have hB : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t p [(0, k)]) M₀ a.addr = some addr →
            0 ≤ addr ∧ addr + 2 ≤ 32768 := by
          intro addr ha; rw [haddrEq] at ha; cases ha
          have : t % 4 < 4 := Nat.mod_lt _ (by omega); have : p % 2 < 2 := Nat.mod_lt _ (by omega); omega
        have hp2Ge : 80 ≤ TaggedHb.consTailBar1CPl (groupIdxOfTid t) := by
          unfold TaggedHb.consTailBar1CPl; split_ifs <;> omega
        have hpathEq : a.syncPath = [TaggedHb.l0Place (groupIdxOfTid t), TaggedHb.consTailBar1CPl (groupIdxOfTid t)] := by
          rw [hoWi.1.2, ← hgiEq, l0Place_eq, consTailBar1CPl_eq]
        refine BufRole.oW k sub hk htLo htHi hp8 rfl hoW.1.2 ⟨_, hp2Ge, hpathEq⟩ hB ?_ ?_ ?_ ?_
        · refine ⟨_, ev_cons_tail_bar1W_2k hT htLo htHi hk, start_of_ev _ rfl rfl ?_⟩
          rw [hpathEq]; apply progPosLt_of_same_outer_lt rfl rfl
          unfold consTailBar1WPl TaggedHb.consTailBar1CPl; split_ifs <;> omega
        · refine ⟨_, _, ev_cons_tail_vtFullW hT htLo htHi hk, start_of_ev _ rfl rfl ?_⟩
          rw [hpathEq]; apply progPosLt_of_same_outer_lt rfl rfl
          unfold consTailVtFullPl TaggedHb.consTailBar1CPl; split_ifs <;> omega
        · refine ⟨_, _, rfl, ev_cons_tail_bar1C_2k1 hT htLo htHi hk, done_of_sync _ hoW.1.1.2 rfl rfl rfl ?_⟩
          rw [hpathEq]; exact progPosLe_of_same_outer_le (by omega)
        · exact ⟨by simpa [hgiEq] using hclsOrig, hsubLt, ch, hchLt, hchEq, by simpa using haddrEq⟩
    cases hcls
  rcases if_eq_some_elim hcls with ⟨hoR, hcls⟩ | ⟨_, hcls⟩
  · rcases if_eq_some_elim hcls with ⟨hoRi, hcls⟩ | ⟨_, hcls⟩
    · -- oRead
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hoR hoRi
      simp only [Option.some.injEq] at hcls; subst hcls
      have ⟨k, hk, hit, hgiEq⟩ := decode_1D (by omega) ht384 hb hoRi.1.1.1.1.1.1 hoRi.1.1.2 hv hgrd
      subst hit
      have ht352 := tid_eq_352_of_gi7 ht384 (by omega); subst ht352
      have hp2 : p < 2 := by omega
      have hnt : hasTid a.addr = false := by
        have h := List.all_eq_true.mp thm_constAddrs_noTid a haMem
        simp [hoR.1.1.1.2, hoR.1.1.2, hoR.1.2] at h; exact h
      have hB : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid 352 p [(0, k)]) M₀ a.addr = some addr →
          0 ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 32768 := by
        intro addr ha
        interval_cases p
        · have he := evalPure_sound (atoms := []) (env := accessValEnv cuts L cid 352 0 [(0, k)]) (M₀ := M₀)
            (fun _ h => by cases h) rfl rfl (by rw [evalPure_noTid_eq (t₂ := 0) hnt]; exact hoRi.1.2)
          rw [he] at ha; cases ha; omega
        · have he := evalPure_sound (atoms := []) (env := accessValEnv cuts L cid 352 1 [(0, k)]) (M₀ := M₀)
            (fun _ h => by cases h) rfl rfl (by rw [evalPure_noTid_eq (t₂ := 0) hnt]; exact hoRi.2)
          rw [he] at ha; cases ha; omega
      refine BufRole.oR k hk rfl rfl hoR.1.1.1.2 ⟨86, by omega, by simpa [TaggedHb.l0Place, groupIdxOfTid] using hoRi.1.1.1.1.1.2⟩ hB ?_ ?_
      · refine ⟨_, ev_t352_tail_bar1W_2k1 hT hk, start_of_ev _ rfl rfl ?_⟩
        rw [hoRi.1.1.1.1.1.2]; exact progPosLt_of_same_outer_lt rfl rfl (by omega)
      · refine ⟨_, _, rfl, ev_t352_tail_barOC hT hk, done_of_eng _ hoR.1.1.2 (by rw [hoRi.1.1.1.1.2]; simp) (by rw [hoR.1.1.1.1, hoRi.1.1.1.1.1.2]; exact hoRi.1.1.1.2) (by omega) rfl rfl ?_⟩
        rw [hoRi.1.1.1.1.2]; exact progPosLe_of_same_outer_le (by omega)
    cases hcls
  rcases if_eq_some_elim hcls with ⟨heng, hcls⟩ | ⟨_, hcls⟩
  · rcases if_eq_some_elim hcls with ⟨hqR, hcls⟩ | ⟨_, hcls⟩
    · rcases if_eq_some_elim hcls with ⟨hqRh, hcls⟩ | ⟨_, hcls⟩
      · -- qReadHead
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at heng hqR hqRh
        cases hsp : a.syncPath with
        | nil => rw [hsp] at hcls; cases hcls
        | cons p0 r0 =>
          cases r0 with
          | nil => rw [hsp] at hcls; cases hcls
          | cons p1 r1 =>
            cases r1 with
            | cons _ _ => rw [hsp] at hcls; cases hcls
            | nil =>
              rw [hsp] at hcls; dsimp only at hcls
              rcases if_eq_some_elim hcls with ⟨hpl, hcls⟩ | ⟨_, hcls⟩; swap; cases hcls
              simp only [Option.some.injEq] at hcls; subst hcls
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpl
              have ⟨k, hk, hit, hgiEq⟩ := decode_1D (by omega) ht384 hb hqRh.1.1 hqRh.1.2 hv hgrd
              subst hit
              have ⟨htLo, htHi⟩ := tid_cons_of_gi ht384 (by omega) (by omega)
              have hp0 : p = 0 := by omega
              subst hp0
              obtain ⟨ad, hadMem, hadEq⟩ := List.any_eq_true.mp hqR.2
              rw [symTermEq_iff] at hadEq
              have hB : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t 0 [(0, k)]) M₀ a.addr = some addr →
                  115712 ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 132096 := by
                intro addr ha; rw [hadEq] at ha
                have h1 := List.all_eq_true.mp AccessChecks.thm_qReadBounds ad hadMem
                have h2 := List.all_eq_true.mp h1 (t - 128) (List.mem_range.mpr (by omega))
                have htEq : 128 + (t - 128) = t := by omega
                rw [htEq] at h2
                cases hev : evalPure [] t 0 ad with
                | none => rw [hev] at h2; cases h2
                | some z =>
                  rw [hev] at h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                  have hz := evalPure_sound (atoms := []) (env := accessValEnv cuts L cid t 0 [(0, k)]) (M₀ := M₀)
                    (fun _ h => by cases h) rfl rfl hev
                  rw [hz] at ha; cases ha; omega
              refine BufRole.qR k hk htLo htHi heng.1.1.1.2 hB ?_ ?_
              · refine ⟨_, _, ev_cons_head_qFullW hT htLo htHi hk, start_of_ev _ rfl rfl ?_⟩
                rw [hsp, hpl.1.1, ← hgiEq, l0Place_eq]; exact progPosLt_of_same_outer_lt rfl rfl (by omega)
              · refine ⟨_, _, rfl, ev_cons_tail_bar8C hT htLo htHi hk, done_of_eng _ heng.1.1.2 (by rw [hqRh.2]; simp) heng.2 (by omega) rfl rfl ?_⟩
                rw [hqRh.2, ← hgiEq, l0Place_eq]; apply progPosLe_of_same_outer_le
                unfold consTailBar8Pl; split_ifs <;> omega
      rcases if_eq_some_elim hcls with ⟨hqRi, hcls⟩ | ⟨_, hcls⟩
      · -- qReadInner
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at heng hqR hqRi
        cases hsp : a.syncPath with
        | nil => rw [hsp] at hcls; cases hcls
        | cons p0 r0 =>
          cases r0 with
          | nil => rw [hsp] at hcls; cases hcls
          | cons p1 r1 =>
            cases r1 with
            | nil => rw [hsp] at hcls; cases hcls
            | cons p2 r2 =>
              cases r2 with
              | cons _ _ => rw [hsp] at hcls; cases hcls
              | nil =>
                rw [hsp] at hcls; dsimp only at hcls
                rcases if_eq_some_elim hcls with ⟨hpl, hcls⟩ | ⟨_, hcls⟩; swap; cases hcls
                simp only [Option.some.injEq] at hcls; subst hcls
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpl
                have ⟨k, hk, m, hm, hit, hgiEq⟩ := decode_2D (by omega) ht384 hb hqRi.1.1 hqRi.1.2 hv hgrd
                subst hit
                have ⟨htLo, htHi⟩ := tid_cons_of_gi ht384 (by omega) (by omega)
                have hp0 : p = 0 := by omega
                subst hp0
                obtain ⟨ad, hadMem, hadEq⟩ := List.any_eq_true.mp hqR.2
                rw [symTermEq_iff] at hadEq
                have hB : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t 0 [(1, m), (0, k)]) M₀ a.addr = some addr →
                    115712 ≤ addr ∧ addr + (a.bytes : ℤ) ≤ 132096 := by
                  intro addr ha; rw [hadEq] at ha
                  have h1 := List.all_eq_true.mp AccessChecks.thm_qReadBounds ad hadMem
                  have h2 := List.all_eq_true.mp h1 (t - 128) (List.mem_range.mpr (by omega))
                  have htEq : 128 + (t - 128) = t := by omega
                  rw [htEq] at h2
                  cases hev : evalPure [] t 0 ad with
                  | none => rw [hev] at h2; cases h2
                  | some z =>
                    rw [hev] at h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                    have hz := evalPure_sound (atoms := []) (env := accessValEnv cuts L cid t 0 [(1, m), (0, k)]) (M₀ := M₀)
                      (fun _ h => by cases h) rfl rfl hev
                    rw [hz] at ha; cases ha; omega
                refine BufRole.qR k hk htLo htHi heng.1.1.1.2 hB ?_ ?_
                · refine ⟨_, _, ev_cons_head_qFullW hT htLo htHi hk, start_of_ev _ rfl rfl ?_⟩
                  rw [hsp, hpl.1.1.1, hpl.1.1.2, ← hgiEq, l0Place_eq, l1Place_eq]
                  apply progPosLt_of_same_outer_lt (k := k) rfl rfl
                  have ⟨h1, h2⟩ := groupIdxOfTid_cons htLo htHi
                  unfold TaggedHb.l1Place; generalize groupIdxOfTid t = g at h1 h2 ⊢; interval_cases g <;> simp <;> omega
                · refine ⟨_, _, rfl, ev_cons_tail_bar8C hT htLo htHi hk, done_of_eng _ heng.1.1.2 (by rw [hqRi.2]; simp) heng.2 (by omega) rfl rfl ?_⟩
                  rw [hqRi.2, ← hgiEq, l0Place_eq, l1Place_eq]
                  left; apply progPosLt_of_same_outer_lt (k := k) rfl rfl
                  have ⟨h1, h2⟩ := groupIdxOfTid_cons htLo htHi
                  unfold TaggedHb.l1Place consTailBar8Pl; generalize groupIdxOfTid t = g at h1 h2 ⊢; interval_cases g <;> simp <;> omega
      cases hcls
    rcases if_eq_some_elim hcls with ⟨hkR, hcls⟩ | ⟨_, hcls⟩
    · rcases if_eq_some_elim hcls with ⟨hkRh, hcls⟩ | ⟨_, hcls⟩
      · -- kReadHead
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at heng hkR hkRh
        cases hsp : a.syncPath with
        | nil => rw [hsp] at hcls; cases hcls
        | cons p0 r0 =>
          cases r0 with
          | nil => rw [hsp] at hcls; cases hcls
          | cons p1 r1 =>
            cases r1 with
            | cons _ _ => rw [hsp] at hcls; cases hcls
            | nil =>
              rw [hsp] at hcls; dsimp only at hcls
              rcases if_eq_some_elim hcls with ⟨hpl, hcls⟩ | ⟨_, hcls⟩; swap; cases hcls
              simp only [Option.some.injEq] at hcls; subst hcls
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpl
              have ⟨k, hk, hit, hgiEq⟩ := decode_1D (by omega) ht384 hb hkRh.1.1.1.1 hkRh.1.1.1.2 hv hgrd
              subst hit
              have ⟨htLo, htHi⟩ := tid_cons_of_gi ht384 (by omega) (by omega)
              have hp0 : p = 0 := by omega
              subst hp0
              have hbLt : k * P.N < P.T * P.N := Nat.mul_lt_mul_of_pos_right hk hNpos
              have hnt : hasTid a.addr = false := by
                have h := List.all_eq_true.mp thm_constAddrs_noTid a haMem
                simp [heng.1.1.1.2, heng.1.1.2, hkR] at h; exact h
              have hst := (eval_head_terms (env := accessValEnv cuts L cid t 0 [(0, k)]) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl rfl hk).2.2.2.2.2.1
              have hB : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t 0 [(0, k)]) M₀ a.addr = some addr →
                  132096 + 28672 * (((k * P.N) % 2 : Nat) : ℤ) ≤ addr ∧
                  addr + (a.bytes : ℤ) ≤ 160768 + 28672 * (((k * P.N) % 2 : Nat) : ℤ) := by
                intro addr ha
                by_cases hs0 : (k * P.N) % 2 = 0
                · have hz := evalPure_sound (atoms := [(AccessChecks.stageT191, 0)]) (env := accessValEnv cuts L cid t 0 [(0, k)]) (M₀ := M₀)
                    (fun q hq => by simp at hq; subst hq; simpa [hs0] using hst) rfl rfl (by rw [evalPure_noTid_eq (t₂ := 0) hnt]; exact hkRh.1.2)
                  rw [hz] at ha; cases ha; rw [hs0, hkR]; omega
                · have hs1 : (k * P.N) % 2 = 1 := by omega
                  have hz := evalPure_sound (atoms := [(AccessChecks.stageT191, 1)]) (env := accessValEnv cuts L cid t 0 [(0, k)]) (M₀ := M₀)
                    (fun q hq => by simp at hq; subst hq; simpa [hs1] using hst) rfl rfl (by rw [evalPure_noTid_eq (t₂ := 0) hnt]; exact hkRh.2)
                  rw [hz] at ha; cases ha; rw [hs1, hkR]; omega
              refine BufRole.kR (k * P.N) hbLt heng.1.1.1.2 hB ?_ ?_
              · have eW := ev_cons_head_kFullW hT htLo htHi hk
                have hidx : idxConsKFullW (groupIdxOfTid t) P.N (k * P.N) = idxHead (groupIdxOfTid t) P.N k 1 := by
                  simp [idxConsKFullW, Nat.mul_mod_left, Nat.mul_div_cancel k hNpos]
                rw [← hidx] at eW
                refine ⟨t, _, _, eW.ev, htLo, htHi, fun _ => Nat.mul_mod_left k P.N, eW, start_of_ev eW rfl rfl ?_, Or.inl rfl⟩
                rw [hsp, hpl.1.1, ← hgiEq, l0Place_eq]; exact progPosLt_of_same_outer_lt rfl rfl (by omega)
              · by_cases hwg1 : t < 256
                · have hwgId : consWgId (groupIdxOfTid t) = 1 := by
                    have := groupIdxOfTid_wg1 htLo hwg1; rcases this with h | h <;> simp [consWgId, h]
                  have e0 := ev_cons_head_wgWait hT htLo htHi hk
                  have eL := ev_cons_head_wgWait hT (t := 128) (by omega) (by omega) hk
                  have eC := ev_t128_head_kEmptyC hT hk
                  have eL' : EvInfo L cid M₀ cuts 128 (preLen 3 + k * tileLen 3 P.N + 3) ⟨128, [27, 14], [(0, k)], false, true⟩ (.waitParity (Fwd2D.oWg (consWgId (groupIdxOfTid t)) (2 * (k * P.N))) 0) 0 := by
                    rw [hwgId]; simpa [groupIdxOfTid, consWgId, TaggedHb.l0Place] using eL
                  have hDone : dSum.EvAtOrAfterDone L cid M₀ cuts a t [(0, k)] eL'.ev :=
                    done_of_wgmma e0 eL' heng.1.1.2 (by rw [hkRh.1.1.2]; simp) heng.2 (by omega) rfl rfl
                      (by rw [hkRh.1.1.2, ← hgiEq, l0Place_eq]) rfl (by unfold Fwd2D.oWg; omega) rfl
                  exact ⟨128, _, _, eL'.ev, rfl, eC, hDone, evInfo_prog_lt eL' eC (show preLen 3 + k * tileLen 3 P.N + 3 < preLen 3 + k * tileLen 3 P.N + 4 by omega)⟩
                · have hwg2 : 256 ≤ t := by omega
                  have hwgId : consWgId (groupIdxOfTid t) = 2 := by
                    have ⟨h1, h2⟩ := groupIdxOfTid_wg2 hwg2 htHi
                    unfold consWgId; generalize groupIdxOfTid t = g at h1 h2 ⊢; interval_cases g <;> rfl
                  have e0 := ev_cons_head_wgWait hT htLo htHi hk
                  have eL := ev_cons_head_wgWait hT (t := 256) (by omega) (by omega) hk
                  have eC := ev_t256_head_kEmptyC hT hk
                  have eL' : EvInfo L cid M₀ cuts 256 (preLen 5 + k * tileLen 5 P.N + 3) ⟨256, [26, 14], [(0, k)], false, true⟩ (.waitParity (Fwd2D.oWg (consWgId (groupIdxOfTid t)) (2 * (k * P.N))) 0) 0 := by
                    rw [hwgId]; simpa [groupIdxOfTid, consWgId, TaggedHb.l0Place] using eL
                  have hDone : dSum.EvAtOrAfterDone L cid M₀ cuts a t [(0, k)] eL'.ev :=
                    done_of_wgmma e0 eL' heng.1.1.2 (by rw [hkRh.1.1.2]; simp) heng.2 (by omega) rfl rfl
                      (by rw [hkRh.1.1.2, ← hgiEq, l0Place_eq]) rfl (by unfold Fwd2D.oWg; omega) rfl
                  exact ⟨256, _, _, eL'.ev, rfl, eC, hDone, evInfo_prog_lt eL' eC (show preLen 5 + k * tileLen 5 P.N + 3 < preLen 5 + k * tileLen 5 P.N + 4 by omega)⟩
      rcases if_eq_some_elim hcls with ⟨hkRi, hcls⟩ | ⟨_, hcls⟩
      · -- kReadInner
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at heng hkR hkRi
        cases hsp : a.syncPath with
        | nil => rw [hsp] at hcls; cases hcls
        | cons p0 r0 =>
          cases r0 with
          | nil => rw [hsp] at hcls; cases hcls
          | cons p1 r1 =>
            cases r1 with
            | nil => rw [hsp] at hcls; cases hcls
            | cons p2 r2 =>
              cases r2 with
              | cons _ _ => rw [hsp] at hcls; cases hcls
              | nil =>
                rw [hsp] at hcls; dsimp only at hcls
                rcases if_eq_some_elim hcls with ⟨hpl, hcls⟩ | ⟨_, hcls⟩; swap; cases hcls
                simp only [Option.some.injEq] at hcls; subst hcls
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpl
                have ⟨k, hk, m, hm, hit, hgiEq⟩ := decode_2D (by omega) ht384 hb hkRi.1.1.1.1 hkRi.1.1.1.2 hv hgrd
                subst hit
                have ⟨htLo, htHi⟩ := tid_cons_of_gi ht384 (by omega) (by omega)
                have hp0 : p = 0 := by omega
                subst hp0
                have hbLt : k * P.N + m + 1 < P.T * P.N := by simpa [Nat.add_assoc] using batch_lt_mul hk (m := m + 1) (by omega)
                have hnt : hasTid a.addr = false := by
                  have h := List.all_eq_true.mp thm_constAddrs_noTid a haMem
                  simp [heng.1.1.1.2, heng.1.1.2, hkR] at h; exact h
                have hst := (eval_inner_terms (env := accessValEnv cuts L cid t 0 [(1, m), (0, k)]) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl rfl rfl hk hm).2.2.2.1
                have hB : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t 0 [(1, m), (0, k)]) M₀ a.addr = some addr →
                    132096 + 28672 * (((k * P.N + m + 1) % 2 : Nat) : ℤ) ≤ addr ∧
                    addr + (a.bytes : ℤ) ≤ 160768 + 28672 * (((k * P.N + m + 1) % 2 : Nat) : ℤ) := by
                  intro addr ha
                  by_cases hs0 : (k * P.N + m + 1) % 2 = 0
                  · have hz := evalPure_sound (atoms := [(AccessChecks.stageT231, 0)]) (env := accessValEnv cuts L cid t 0 [(1, m), (0, k)]) (M₀ := M₀)
                      (fun q hq => by simp at hq; subst hq; simpa [hs0] using hst) rfl rfl (by rw [evalPure_noTid_eq (t₂ := 0) hnt]; exact hkRi.1.2)
                    rw [hz] at ha; cases ha; rw [hs0, hkR]; omega
                  · have hs1 : (k * P.N + m + 1) % 2 = 1 := by omega
                    have hz := evalPure_sound (atoms := [(AccessChecks.stageT231, 1)]) (env := accessValEnv cuts L cid t 0 [(1, m), (0, k)]) (M₀ := M₀)
                      (fun q hq => by simp at hq; subst hq; simpa [hs1] using hst) rfl rfl (by rw [evalPure_noTid_eq (t₂ := 0) hnt]; exact hkRi.2)
                    rw [hz] at ha; cases ha; rw [hs1, hkR]; omega
                refine BufRole.kR (k * P.N + m + 1) hbLt heng.1.1.1.2 hB ?_ ?_
                · have hbm : (k * P.N + m + 1) % P.N = m + 1 := by
                    have : k * P.N + m + 1 = (m + 1) + k * P.N := by omega
                    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  have hbk : (k * P.N + m + 1) / P.N = k := by
                    have : k * P.N + m + 1 = (m + 1) + k * P.N := by omega
                    rw [this, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
                  by_cases hwg1 : t < 256
                  · have hgi4 : a.group ≤ 4 := by have := groupIdxOfTid_wg1 htLo hwg1; omega
                    have hp2Ge : 3 ≤ p2 := by have := hpl.1.2; simp [hgi4] at this; exact this
                    have eW := ev_wg1_inner_kFullW hT htLo hwg1 hk hm
                    have hidx : idxConsKFullW (groupIdxOfTid t) P.N (k * P.N + m + 1) = idxInner (groupIdxOfTid t) P.N k m 0 := by
                      simp [idxConsKFullW, hbm, hbk]
                    rw [← hidx] at eW
                    refine ⟨t, _, _, eW.ev, htLo, htHi, by omega, eW, start_of_ev eW rfl rfl ?_, Or.inl rfl⟩
                    rw [hsp, hpl.1.1.1, hpl.1.1.2, ← hgiEq, l0Place_eq, l1Place_eq]
                    have hl0 : TaggedHb.l0Place (groupIdxOfTid t) = 27 := by
                      have := groupIdxOfTid_wg1 htLo hwg1; rcases this with h | h <;> simp [TaggedHb.l0Place, h]
                    rw [hl0]; exact progPosLt_of_same_inner_lt (by omega)
                  · have hwg2 : 256 ≤ t := by omega
                    have hgi5 : ¬(a.group ≤ 4) := by have ⟨h1, _⟩ := groupIdxOfTid_wg2 hwg2 htHi; omega
                    have hp2Ge : 1 ≤ p2 := by have := hpl.1.2; simp [hgi5] at this; exact this
                    have eW1 := ev_wg1_inner_kFullW hT (t := 128) (by omega) (by omega) hk hm
                    have eC10 := ev_t128_inner_bar10C hT hk hm
                    have eW10 := ev_wg2_inner_bar10W hT hwg2 htHi hk hm
                    have hidx : idxConsKFullW (groupIdxOfTid 128) P.N (k * P.N + m + 1) = idxInner (groupIdxOfTid 128) P.N k m 0 := by
                      simp [idxConsKFullW, hbm, hbk]
                    have hSt : dSum.EvAtOrBeforeStart L cid M₀ cuts a t [(1, m), (0, k)] eW10.ev := by
                      apply start_of_ev eW10 rfl rfl
                      rw [hsp, hpl.1.1.1, hpl.1.1.2, ← hgiEq, l0Place_eq, l1Place_eq]
                      have hl0 : TaggedHb.l0Place (groupIdxOfTid t) = 26 := by
                        have ⟨h1, h2⟩ := groupIdxOfTid_wg2 hwg2 htHi
                        unfold TaggedHb.l0Place; generalize groupIdxOfTid t = g at h1 h2 ⊢; interval_cases g <;> rfl
                      rw [hl0]; exact progPosLt_of_same_inner_lt (by omega)
                    rw [← hidx] at eW1
                    have hBef := (evInfo_prog_lt eW1 eC10 (by rw [hidx]; unfold groupIdxOfTid; simp)).trans
                      (evInfo_hop_eq eC10 eW10 rfl htHi (Or.inr rfl) rfl)
                    exact ⟨128, _, _, eW10.ev, by omega, by omega, by omega, eW1, hSt, Or.inr hBef⟩
                · by_cases hwg1 : t < 256
                  · have hwgId : consWgId (groupIdxOfTid t) = 1 := by
                      have := groupIdxOfTid_wg1 htLo hwg1; rcases this with h | h <;> simp [consWgId, h]
                    have e0 := ev_cons_inner_wg1Wait hT htLo htHi hk hm
                    have eL := ev_cons_inner_wg1Wait hT (t := 128) (by omega) (by omega) hk hm
                    have eC := ev_t128_inner_kEmptyC hT hk hm
                    have eL' : EvInfo L cid M₀ cuts 128 (preLen 3 + k * tileLen 3 P.N + headLen 3 + m * innerLen 3 + 7) ⟨128, [27, 22, 32], [(1, m), (0, k)], false, true⟩ (.waitParity (Fwd2D.oWg (consWgId (groupIdxOfTid t)) (2 * (k * P.N + m) + 1)) 0) 0 := by
                      rw [hwgId]; simpa [groupIdxOfTid, consWgId, TaggedHb.l0Place, TaggedHb.l1Place, TaggedHb.consInnerWg1Pl, consInnerWg1Idx] using eL
                    have hDone : dSum.EvAtOrAfterDone L cid M₀ cuts a t [(1, m), (0, k)] eL'.ev :=
                      done_of_wgmma e0 eL' heng.1.1.2 (by rw [hkRi.1.1.2]; simp) heng.2 (by omega) rfl rfl
                        (by rw [hkRi.1.1.2, ← hgiEq, l0Place_eq, l1Place_eq, consInnerWg1Pl_eq]) rfl (by unfold Fwd2D.oWg; omega) rfl
                    exact ⟨128, _, _, eL'.ev, rfl, eC, hDone, evInfo_prog_lt eL' eC (show preLen 3 + k * tileLen 3 P.N + headLen 3 + m * innerLen 3 + 7 < preLen 3 + k * tileLen 3 P.N + headLen 3 + m * innerLen 3 + 8 by omega)⟩
                  · have hwg2 : 256 ≤ t := by omega
                    have hwgId : consWgId (groupIdxOfTid t) = 2 := by
                      have ⟨h1, h2⟩ := groupIdxOfTid_wg2 hwg2 htHi
                      unfold consWgId; generalize groupIdxOfTid t = g at h1 h2 ⊢; interval_cases g <;> rfl
                    have e0 := ev_cons_inner_wg1Wait hT htLo htHi hk hm
                    have eL := ev_cons_inner_wg1Wait hT (t := 256) (by omega) (by omega) hk hm
                    have eC := ev_t256_inner_kEmptyC hT hk hm
                    have eL' : EvInfo L cid M₀ cuts 256 (preLen 5 + k * tileLen 5 P.N + headLen 5 + m * innerLen 5 + 5) ⟨256, [26, 22, 28], [(1, m), (0, k)], false, true⟩ (.waitParity (Fwd2D.oWg (consWgId (groupIdxOfTid t)) (2 * (k * P.N + m) + 1)) 0) 0 := by
                      rw [hwgId]; simpa [groupIdxOfTid, consWgId, TaggedHb.l0Place, TaggedHb.l1Place, TaggedHb.consInnerWg1Pl, consInnerWg1Idx] using eL
                    have hDone : dSum.EvAtOrAfterDone L cid M₀ cuts a t [(1, m), (0, k)] eL'.ev :=
                      done_of_wgmma e0 eL' heng.1.1.2 (by rw [hkRi.1.1.2]; simp) heng.2 (by omega) rfl rfl
                        (by rw [hkRi.1.1.2, ← hgiEq, l0Place_eq, l1Place_eq, consInnerWg1Pl_eq]) rfl (by unfold Fwd2D.oWg; omega) rfl
                    exact ⟨256, _, _, eL'.ev, rfl, eC, hDone, evInfo_prog_lt eL' eC (show preLen 5 + k * tileLen 5 P.N + headLen 5 + m * innerLen 5 + 5 < preLen 5 + k * tileLen 5 P.N + headLen 5 + m * innerLen 5 + 6 by omega)⟩
      cases hcls
    rcases if_eq_some_elim hcls with ⟨hvtR, hcls⟩ | ⟨_, hcls⟩
    · rcases if_eq_some_elim hcls with ⟨hvtRi, hcls⟩ | ⟨_, hcls⟩
      · -- vtReadInner
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at heng hvtR hvtRi
        cases hsp : a.syncPath with
        | nil => rw [hsp] at hcls; cases hcls
        | cons p0 r0 =>
          cases r0 with
          | nil => rw [hsp] at hcls; cases hcls
          | cons p1 r1 =>
            cases r1 with
            | nil => rw [hsp] at hcls; cases hcls
            | cons p2 r2 =>
              cases r2 with
              | cons _ _ => rw [hsp] at hcls; cases hcls
              | nil =>
                rw [hsp] at hcls; dsimp only at hcls
                rcases if_eq_some_elim hcls with ⟨hpl, hcls⟩ | ⟨_, hcls⟩; swap; cases hcls
                simp only [Option.some.injEq] at hcls; subst hcls
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpl
                have ⟨k, hk, m, hm, hit, hgiEq⟩ := decode_2D (by omega) ht384 hb hvtRi.1.1.1 hvtRi.1.1.2 hv hgrd
                subst hit
                have ⟨htLo, htHi⟩ := tid_cons_of_gi ht384 (by omega) (by omega)
                have hp0 : p = 0 := by omega
                subst hp0
                have hbLt : k * P.N + m < P.T * P.N := batch_lt_mul hk (by omega)
                have hbk : k = (k * P.N + m) / P.N := by
                  have : k * P.N + m = m + k * P.N := by omega
                  rw [this, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
                have hnt : hasTid a.addr = false := by
                  have h := List.all_eq_true.mp thm_constAddrs_noTid a haMem
                  simp [heng.1.1.1.2, heng.1.1.2, hvtR] at h; exact h
                have hst := (eval_inner_terms (env := accessValEnv cuts L cid t 0 [(1, m), (0, k)]) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl rfl rfl hk hm).2.2.2.2.2
                have hB : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t 0 [(1, m), (0, k)]) M₀ a.addr = some addr →
                    1024 + 28672 * (((k * P.N + m) % 2 : Nat) : ℤ) ≤ addr ∧
                    addr + (a.bytes : ℤ) ≤ 29696 + 28672 * (((k * P.N + m) % 2 : Nat) : ℤ) := by
                  intro addr ha
                  have hEv := hvtRi.2
                  cases he0 : evalPure [(AccessChecks.stageT229, 0)] 0 0 a.addr with
                  | none => rw [he0] at hEv; cases hEv
                  | some z0 =>
                    cases he1 : evalPure [(AccessChecks.stageT229, 1)] 0 0 a.addr with
                    | none => rw [he0, he1] at hEv; cases hEv
                    | some z1 =>
                      rw [he0, he1] at hEv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hEv
                      by_cases hs0 : (k * P.N + m) % 2 = 0
                      · have hz := evalPure_sound (atoms := [(AccessChecks.stageT229, 0)]) (env := accessValEnv cuts L cid t 0 [(1, m), (0, k)]) (M₀ := M₀)
                          (fun q hq => by simp at hq; subst hq; simpa [hs0] using hst) rfl rfl (by rw [evalPure_noTid_eq (t₂ := 0) hnt]; exact he0)
                        rw [hz] at ha; cases ha; rw [hs0, hvtR]; omega
                      · have hs1 : (k * P.N + m) % 2 = 1 := by omega
                        have hz := evalPure_sound (atoms := [(AccessChecks.stageT229, 1)]) (env := accessValEnv cuts L cid t 0 [(1, m), (0, k)]) (M₀ := M₀)
                          (fun q hq => by simp at hq; subst hq; simpa [hs1] using hst) rfl rfl (by rw [evalPure_noTid_eq (t₂ := 0) hnt]; exact he1)
                        rw [hz] at ha; cases ha; rw [hs1, hvtR]; omega
                refine BufRole.vtR k (k * P.N + m) hk hbLt hbk heng.1.1.1.2 hB ?_ ?_ ?_
                · have hbm : (k * P.N + m) % P.N = m := by
                    have : k * P.N + m = m + k * P.N := by omega
                    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  by_cases hwg1 : t < 256
                  · have hgi4 : a.group ≤ 4 := by have := groupIdxOfTid_wg1 htLo hwg1; omega
                    have hp2Ge : 15 ≤ p2 := by have := hpl.1.2; simp [hgi4] at this; exact this
                    have eW := ev_wg1_inner_vtFullW hT htLo hwg1 hk hm
                    have hidx : idxConsVtFullW (groupIdxOfTid t) P.N (k * P.N + m) = idxInner (groupIdxOfTid t) P.N k m 4 := by
                      simp [idxConsVtFullW, hbm, ← hbk, hm]
                    rw [← hidx] at eW
                    refine ⟨t, _, _, eW.ev, htLo, htHi, by omega, eW, start_of_ev eW rfl rfl ?_, Or.inl rfl⟩
                    rw [hsp, hpl.1.1.1, hpl.1.1.2, ← hgiEq, l0Place_eq, l1Place_eq]
                    have hl0 : TaggedHb.l0Place (groupIdxOfTid t) = 27 := by
                      have := groupIdxOfTid_wg1 htLo hwg1; rcases this with h | h <;> simp [TaggedHb.l0Place, h]
                    rw [hl0]; exact progPosLt_of_same_inner_lt (by omega)
                  · have hwg2 : 256 ≤ t := by omega
                    have hgi5 : ¬(a.group ≤ 4) := by have ⟨h1, _⟩ := groupIdxOfTid_wg2 hwg2 htHi; omega
                    have hp2Ge : 11 ≤ p2 := by have := hpl.1.2; simp [hgi5] at this; exact this
                    have eW1 := ev_wg1_inner_vtFullW hT (t := 128) (by omega) (by omega) hk hm
                    have eC10 := ev_t128_inner_bar10C hT hk hm
                    have eW10 := ev_wg2_inner_bar10W hT hwg2 htHi hk hm
                    have hidx : idxConsVtFullW (groupIdxOfTid 128) P.N (k * P.N + m) = idxInner (groupIdxOfTid 128) P.N k m 4 := by
                      simp [idxConsVtFullW, hbm, ← hbk, hm]
                    have hSt : dSum.EvAtOrBeforeStart L cid M₀ cuts a t [(1, m), (0, k)] eW10.ev := by
                      apply start_of_ev eW10 rfl rfl
                      rw [hsp, hpl.1.1.1, hpl.1.1.2, ← hgiEq, l0Place_eq, l1Place_eq]
                      have hl0 : TaggedHb.l0Place (groupIdxOfTid t) = 26 := by
                        have ⟨h1, h2⟩ := groupIdxOfTid_wg2 hwg2 htHi
                        unfold TaggedHb.l0Place; generalize groupIdxOfTid t = g at h1 h2 ⊢; interval_cases g <;> rfl
                      rw [hl0]; exact progPosLt_of_same_inner_lt (by omega)
                    rw [← hidx] at eW1
                    have hBef := (evInfo_prog_lt eW1 eC10 (by rw [hidx]; unfold groupIdxOfTid; simp)).trans
                      (evInfo_hop_eq eC10 eW10 rfl htHi (Or.inr rfl) rfl)
                    exact ⟨128, _, _, eW10.ev, by omega, by omega, by omega, eW1, hSt, Or.inr hBef⟩
                · refine ⟨_, _, rfl, ev_cons_inner_vtEmptyC hT htLo htHi hk hm, done_of_eng _ heng.1.1.2 (by rw [hvtRi.1.2]; simp) heng.2 (by omega) rfl rfl ?_⟩
                  rw [hvtRi.1.2, ← hgiEq, l0Place_eq, l1Place_eq, consInnerWg1Pl_eq]
                  apply progPosLe_of_same_inner_le
                  have ⟨h1, h2⟩ := groupIdxOfTid_cons htLo htHi
                  unfold TaggedHb.consInnerWg1Pl consInnerVtEmptyPl; generalize groupIdxOfTid t = g at h1 h2 ⊢; interval_cases g <;> simp <;> omega
                · refine ⟨_, _, rfl, ev_cons_tail_bar1C_2k hT htLo htHi hk, done_of_eng _ heng.1.1.2 (by rw [hvtRi.1.2]; simp) heng.2 (by omega) rfl rfl ?_⟩
                  rw [hvtRi.1.2, ← hgiEq, l0Place_eq, l1Place_eq]
                  left; apply progPosLt_of_same_outer_lt (k := k) rfl rfl
                  have ⟨h1, h2⟩ := groupIdxOfTid_cons htLo htHi
                  unfold TaggedHb.l1Place consTailBar1WPl; generalize groupIdxOfTid t = g at h1 h2 ⊢; interval_cases g <;> simp <;> omega
      rcases if_eq_some_elim hcls with ⟨hvtRt, hcls⟩ | ⟨_, hcls⟩
      · -- vtReadTail
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at heng hvtR hvtRt
        cases hsp : a.syncPath with
        | nil => rw [hsp] at hcls; cases hcls
        | cons p0 r0 =>
          cases r0 with
          | nil => rw [hsp] at hcls; cases hcls
          | cons p1 r1 =>
            cases r1 with
            | cons _ _ => rw [hsp] at hcls; cases hcls
            | nil =>
              rw [hsp] at hcls; dsimp only at hcls
              rcases if_eq_some_elim hcls with ⟨hpl, hcls⟩ | ⟨_, hcls⟩; swap; cases hcls
              simp only [Option.some.injEq] at hcls; subst hcls
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpl
              have ⟨k, hk, hit, hgiEq⟩ := decode_1D (by omega) ht384 hb hvtRt.1.1.1 hvtRt.1.1.2 hv hgrd
              subst hit
              have ⟨htLo, htHi⟩ := tid_cons_of_gi ht384 (by omega) (by omega)
              have hp0 : p = 0 := by omega
              subst hp0
              have hbLt : k * P.N + (P.N - 1) < P.T * P.N := batch_lt_mul hk (by omega)
              have hbk : k = (k * P.N + (P.N - 1)) / P.N := by
                have : k * P.N + (P.N - 1) = (P.N - 1) + k * P.N := by omega
                rw [this, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
              have hnt : hasTid a.addr = false := by
                have h := List.all_eq_true.mp thm_constAddrs_noTid a haMem
                simp [heng.1.1.1.2, heng.1.1.2, hvtR] at h; exact h
              have hst := (eval_head_terms (env := accessValEnv cuts L cid t 0 [(0, k)]) (M₀ := M₀) (t := t) (accessValEnv_baseEnv hb) rfl rfl hk).2.2.2.2.2.2.2
              have hB : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t 0 [(0, k)]) M₀ a.addr = some addr →
                  1024 + 28672 * (((k * P.N + (P.N - 1)) % 2 : Nat) : ℤ) ≤ addr ∧
                  addr + (a.bytes : ℤ) ≤ 29696 + 28672 * (((k * P.N + (P.N - 1)) % 2 : Nat) : ℤ) := by
                intro addr ha
                have hEv := hvtRt.2
                cases he0 : evalPure [(AccessChecks.stageT295, 0)] 0 0 a.addr with
                | none => rw [he0] at hEv; cases hEv
                | some z0 =>
                  cases he1 : evalPure [(AccessChecks.stageT295, 1)] 0 0 a.addr with
                  | none => rw [he0, he1] at hEv; cases hEv
                  | some z1 =>
                    rw [he0, he1] at hEv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hEv
                    by_cases hs0 : (k * P.N + (P.N - 1)) % 2 = 0
                    · have hz := evalPure_sound (atoms := [(AccessChecks.stageT295, 0)]) (env := accessValEnv cuts L cid t 0 [(0, k)]) (M₀ := M₀)
                        (fun q hq => by simp at hq; subst hq; simpa [hs0] using hst) rfl rfl (by rw [evalPure_noTid_eq (t₂ := 0) hnt]; exact he0)
                      rw [hz] at ha; cases ha; rw [hs0, hvtR]; omega
                    · have hs1 : (k * P.N + (P.N - 1)) % 2 = 1 := by omega
                      have hz := evalPure_sound (atoms := [(AccessChecks.stageT295, 1)]) (env := accessValEnv cuts L cid t 0 [(0, k)]) (M₀ := M₀)
                        (fun q hq => by simp at hq; subst hq; simpa [hs1] using hst) rfl rfl (by rw [evalPure_noTid_eq (t₂ := 0) hnt]; exact he1)
                      rw [hz] at ha; cases ha; rw [hs1, hvtR]; omega
              refine BufRole.vtR k (k * P.N + (P.N - 1)) hk hbLt hbk heng.1.1.1.2 hB ?_ ?_ ?_
              · have hbm : (k * P.N + (P.N - 1)) % P.N = P.N - 1 := by
                  have : k * P.N + (P.N - 1) = (P.N - 1) + k * P.N := by omega
                  rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                have eW := ev_cons_tail_vtFullW hT htLo htHi hk
                have hidx : idxConsVtFullW (groupIdxOfTid t) P.N (k * P.N + (P.N - 1)) = idxTail (groupIdxOfTid t) P.N k 1 := by
                  simp [idxConsVtFullW, hbm, ← hbk]
                rw [← hidx] at eW
                refine ⟨t, _, _, eW.ev, htLo, htHi, fun _ => hbm, eW, start_of_ev eW rfl rfl ?_, Or.inl rfl⟩
                rw [hsp, hpl.1.1, ← hgiEq, l0Place_eq]; apply progPosLt_of_same_outer_lt rfl rfl
                have hp1Lo := hpl.1.2; rw [← hgiEq] at hp1Lo
                unfold consTailVtFullPl; split_ifs at hp1Lo ⊢ <;> omega
              · refine ⟨_, _, rfl, ev_cons_tail_vtEmptyC hT htLo htHi hk, done_of_eng _ heng.1.1.2 (by rw [hvtRt.1.2]; simp) heng.2 (by omega) rfl rfl ?_⟩
                rw [hvtRt.1.2, ← hgiEq, l0Place_eq]; apply progPosLe_of_same_outer_le
                unfold consTailVtEmptyPl; split_ifs <;> omega
              · refine ⟨_, _, rfl, ev_cons_tail_bar1C_2k hT htLo htHi hk, done_of_eng _ heng.1.1.2 (by rw [hvtRt.1.2]; simp) heng.2 (by omega) rfl rfl ?_⟩
                rw [hvtRt.1.2, ← hgiEq, l0Place_eq]; apply progPosLe_of_same_outer_le
                unfold consTailBar1WPl; split_ifs <;> omega
      cases hcls
    cases hcls
  cases hcls

/-! ### Part 6: Uniqueness Extraction & 10-Role Pairwise Dispatch -/

private theorem access_len : summary.sharedAccesses.length = 406 := by
  have h := AccessChecks.thm_accesses_all
  unfold AccessChecks.checkAllAccesses at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.length_map] at h
  exact h.1.1

private theorem access_classified {i : Nat} (hi : i < summary.sharedAccesses.length) :
    ∃ cls, AccessChecks.classifyAccess (summary.sharedAccesses[i]'hi) = some cls := by
  have h := AccessChecks.thm_accesses_all
  unfold AccessChecks.checkAllAccesses at h
  simp only [Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.1.2 (AccessChecks.classifyAccess (summary.sharedAccesses[i]'hi))
    (List.mem_map_of_mem (List.getElem_mem hi))
  cases hc : AccessChecks.classifyAccess (summary.sharedAccesses[i]'hi) with
  | none => rw [hc] at hall; cases hall
  | some cls => exact ⟨cls, rfl⟩

private theorem write_cls_unique {i j : Nat} (hi : i < summary.sharedAccesses.length) (hj : j < summary.sharedAccesses.length)
    {c : AC}
    (hc1 : AccessChecks.classifyAccess (summary.sharedAccesses[i]'hi) = some c)
    (hc2 : AccessChecks.classifyAccess (summary.sharedAccesses[j]'hj) = some c)
    (hw : (∃ s, c = .vWriteHead s) ∨ (∃ s, c = .kWriteHead s) ∨ c = .qWriteHead ∨
          (∃ s, c = .vWriteInner s) ∨ (∃ s, c = .kWriteInner s) ∨
          (∃ g s, c = .vtWriteInner g s) ∨ (∃ g s, c = .vtWriteTail g s) ∨ (∃ g s, c = .oWrite g s)) :
    i = j := by
  have h := AccessChecks.thm_accesses_all
  unfold AccessChecks.checkAllAccesses at h
  simp only [Bool.and_eq_true] at h
  have hlen : summary.sharedAccesses.length = 406 := access_len
  have hi' : i < 406 := by omega
  have hj' : j < 406 := by omega
  have h1 := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi')
  have hgetI : (summary.sharedAccesses.map AccessChecks.classifyAccess)[i]! = some c := by
    rw [getElem!_pos _ i (by simp; omega), List.getElem_map]; exact hc1
  have hgetJ : (summary.sharedAccesses.map AccessChecks.classifyAccess)[j]! = some c := by
    rw [getElem!_pos _ j (by simp; omega), List.getElem_map]; exact hc2
  rw [hgetI] at h1
  rcases hw with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨g, s, rfl⟩ | ⟨g, s, rfl⟩ | ⟨g, s, rfl⟩
  all_goals
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj')
    rw [hgetJ] at h2
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_true] at h2
    rcases h2 with hEq | hBad
    · exact hEq
    · simp at hBad

private theorem thm_bytes_pos : summary.sharedAccesses.all (fun a => 1 ≤ a.bytes) = true := by
  decide +kernel

private theorem bytes_pos {i : Nat} (hi : i < summary.sharedAccesses.length) :
    1 ≤ (summary.sharedAccesses[i]'hi).bytes := by
  have h := List.all_eq_true.mp thm_bytes_pos _ (List.getElem_mem hi)
  exact decide_eq_true_eq.mp h

private theorem disjoint_of_bounds {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    {lo₁ hi₁ lo₂ hi₂ : ℤ}
    (h1 : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr →
      lo₁ ≤ addr ∧ addr + (a₁.bytes : ℤ) ≤ hi₁)
    (h2 : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr →
      lo₂ ≤ addr ∧ addr + (a₂.bytes : ℤ) ≤ hi₂)
    (hlo₁ : 0 ≤ lo₁) (hhi₁ : hi₁ < 4294967296) (hlo₂ : 0 ≤ lo₂) (hhi₂ : hi₂ < 4294967296)
    (hsep : hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁)
    (hb₁ : 1 ≤ a₁.bytes := by omega) (hb₂ : 1 ≤ a₂.bytes := by omega) :
    ∀ addr₁ addr₂,
      evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
      BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁
        (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ := by
  intro addr₁ addr₂ he₁ he₂
  have ⟨hl1, hh1⟩ := h1 addr₁ he₁
  have ⟨hl2, hh2⟩ := h2 addr₂ he₂
  left; exact disjointMod_of_intervals hb₁ hb₂ hl1 hh1 hl2 hh2 hsep hlo₁ hlo₂ (by omega) (by omega)

-- Directed ordered helpers for asymmetric pairs
private theorem ord_vW_vR {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts)
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ b₁ b₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hb₁pos : 1 ≤ a₁.bytes) (hb₂pos : 1 ≤ a₂.bytes)
    (hb₁ : b₁ < P.T * P.N) (hb₂ : b₂ < P.T * P.N) (ht₂ : t₂ < 128)
    (hB₁ : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr →
      58368 + 28672 * ((b₁ % 2 : Nat) : ℤ) ≤ addr ∧ addr + (a₁.bytes : ℤ) ≤ 87040 + 28672 * ((b₁ % 2 : Nat) : ℤ))
    (hB₂ : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr →
      58368 + 28672 * ((b₂ % 2 : Nat) : ℤ) ≤ addr ∧ addr + (a₂.bytes : ℤ) ≤ 87040 + 28672 * ((b₂ % 2 : Nat) : ℤ))
    (hDone₁ : ∃ tid idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts tid idx tag (.contrib (Fwd2D.oVFull (b₁ % 2)) 28672) ((b₁ / 2 : Nat) : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hStart₁ : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts 0 (idxT0VEmptyW P.N b₁) tag (.waitParity (Fwd2D.oVEmpty (b₁ % 2)) pr) (((b₁ / 2 : Nat) : ℤ) - 1),
      dSum.EvAtOrBeforeStart L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hStart₂ : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts t₂ (idxWg0VFullW (groupIdxOfTid t₂) P.N b₂) tag (.waitParity (Fwd2D.oVFull (b₂ % 2)) pr) ((b₂ / 2 : Nat) : ℤ),
      dSum.EvAtOrBeforeStart L cid M₀ cuts a₂ t₂ it₂ e.ev)
    (hDone₂ : ∃ idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts t₂ idx tag (.contrib Fwd2D.oBar2 1) (b₂ : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₂ t₂ it₂ e.ev) :
    SyncHbOrderedNoPf L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ ∨
    ∀ addr₁ addr₂,
      evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
      BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁
        (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ := by
  by_cases hpar : b₁ % 2 = b₂ % 2
  · left
    by_cases hle : b₁ ≤ b₂
    · left
      obtain ⟨_, _, _, hrel, eC, hD⟩ := hDone₁; obtain ⟨_, _, eW, hS⟩ := hStart₂
      exact syncBefore_of_ev hD hS (hop_vFull_le hT ht₂ hb₁ hle eC hrel eW)
    · right
      obtain ⟨_, _, hrel, eC, hD⟩ := hDone₂; obtain ⟨_, _, eW, hS⟩ := hStart₁
      have ⟨hk₂, hm₂, hbm₂⟩ := batch_decomp P.hN_pos hb₂
      by_cases hlt : b₂ % P.N < P.N - 1
      · have eBW := ev_t0_inner_bar2W hT hk₂ hlt
        have eVC := ev_t0_inner_vEmptyC hT hk₂ hlt
        rw [hbm₂] at eBW eVC
        have hb1 := evInfo_hop_eq eC eBW hrel (by omega) (Or.inr rfl) rfl
        have hb2 := evInfo_prog_lt eBW eVC (by simp only [Nat.add_lt_add_iff_left]; omega)
        have hb3 := hop_vEmpty_le hT hb₂ hb₁ (by omega) hpar.symm eVC rfl eW
        exact syncBefore_of_ev hD hS ((hb1.trans hb2).trans hb3)
      · have hmeq : b₂ % P.N = P.N - 1 := by omega
        have hbm2' : b₂ / P.N * P.N + (P.N - 1) = b₂ := by omega
        have eBW := ev_t0_tail_bar2W hT hk₂
        have eVC := ev_t0_tail_vEmptyC hT hk₂
        rw [hbm2'] at eBW eVC
        have hb1 := evInfo_hop_eq eC eBW hrel (by omega) (Or.inr rfl) rfl
        have hb2 := evInfo_prog_lt eBW eVC (by simp only [Nat.add_lt_add_iff_left]; omega)
        have hb3 := hop_vEmpty_le hT hb₂ hb₁ (by omega) hpar.symm eVC rfl eW
        exact syncBefore_of_ev hD hS ((hb1.trans hb2).trans hb3)
  · right
    have : b₁ % 2 < 2 := Nat.mod_lt _ (by omega); have : b₂ % 2 < 2 := Nat.mod_lt _ (by omega)
    exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem ord_kW_kR {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts)
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ b₁ b₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hb₁pos : 1 ≤ a₁.bytes) (hb₂pos : 1 ≤ a₂.bytes)
    (hb₁ : b₁ < P.T * P.N) (hb₂ : b₂ < P.T * P.N)
    (hB₁ : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr →
      132096 + 28672 * ((b₁ % 2 : Nat) : ℤ) ≤ addr ∧ addr + (a₁.bytes : ℤ) ≤ 160768 + 28672 * ((b₁ % 2 : Nat) : ℤ))
    (hB₂ : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr →
      132096 + 28672 * ((b₂ % 2 : Nat) : ℤ) ≤ addr ∧ addr + (a₂.bytes : ℤ) ≤ 160768 + 28672 * ((b₂ % 2 : Nat) : ℤ))
    (hDone₁ : ∃ tid idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts tid idx tag (.contrib (Fwd2D.oKFull (b₁ % 2)) 28672) ((b₁ / 2 : Nat) : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hStart₁ : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts 0 (idxT0KEmptyW P.N b₁) tag (.waitParity (Fwd2D.oKEmpty (b₁ % 2)) pr) (((b₁ / 2 : Nat) : ℤ) - 1),
      dSum.EvAtOrBeforeStart L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hStart₂ : ∃ tid tag pr w, 128 ≤ tid ∧ tid < 384 ∧ (256 ≤ tid → b₂ % P.N = 0) ∧
      ∃ e : EvInfo L cid M₀ cuts tid (idxConsKFullW (groupIdxOfTid tid) P.N b₂) tag (.waitParity (Fwd2D.oKFull (b₂ % 2)) pr) ((b₂ / 2 : Nat) : ℤ),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a₂ t₂ it₂ w ∧
        (e.ev = w ∨ MemBefore L cid M₀ cuts e.ev w))
    (hDone₂ : ∃ tid idx tag c, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts tid idx tag (.contrib (Fwd2D.oKEmpty (b₂ % 2)) 1) ((b₂ / 2 : Nat) : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₂ t₂ it₂ c ∧
        MemBefore L cid M₀ cuts c e.ev) :
    SyncHbOrderedNoPf L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ ∨
    ∀ addr₁ addr₂,
      evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
      BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁
        (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ := by
  by_cases hpar : b₁ % 2 = b₂ % 2
  · left
    by_cases hle : b₁ ≤ b₂
    · left
      obtain ⟨_, _, _, hrel, eC, hD⟩ := hDone₁; obtain ⟨_, _, _, w, htLo, htHi, hwg2, eW, hS, hW⟩ := hStart₂
      have hb1 := hop_kFull_le hT htLo htHi hwg2 hb₁ hle eC hrel eW
      rcases hW with rfl | hb2
      · exact syncBefore_of_ev hD hS hb1
      · exact syncBefore_of_ev hD hS (hb1.trans hb2)
    · right
      obtain ⟨_, _, _, c, hrel, eC, hD, hC⟩ := hDone₂; obtain ⟨_, _, eW, hS⟩ := hStart₁
      exact syncBefore_of_ev hD hS (hC.trans (hop_kEmpty_le hT hb₂ hb₁ (by omega) hpar.symm eC hrel eW))
  · right
    have : b₁ % 2 < 2 := Nat.mod_lt _ (by omega); have : b₂ % 2 < 2 := Nat.mod_lt _ (by omega)
    exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem ord_qW_qR {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts)
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ k₁ k₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hk₁ : k₁ < P.T) (ht₂Lo : 128 ≤ t₂) (ht₂Hi : t₂ < 384)
    (hDone₁ : ∃ tid idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts tid idx tag (.contrib Fwd2D.oQFull 16384) (k₁ : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hStart₁ : ∃ tag, ∃ e : EvInfo L cid M₀ cuts 0 (idxHead 0 P.N k₁ 7) tag (.waitRound Fwd2D.oBar8) (k₁ : ℤ),
      dSum.EvAtOrBeforeStart L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hStart₂ : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts t₂ (idxHead (groupIdxOfTid t₂) P.N k₂ 0) tag (.waitParity Fwd2D.oQFull pr) (k₂ : ℤ),
      dSum.EvAtOrBeforeStart L cid M₀ cuts a₂ t₂ it₂ e.ev)
    (hDone₂ : ∃ idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts t₂ idx tag (.contrib Fwd2D.oBar8 1) ((k₂ + 1 : Nat) : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₂ t₂ it₂ e.ev) :
    SyncHbOrderedNoPf L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  by_cases hle : k₁ ≤ k₂
  · left
    obtain ⟨_, _, _, hrel, eC, hD⟩ := hDone₁; obtain ⟨_, _, eW, hS⟩ := hStart₂
    exact syncBefore_of_ev hD hS (hop_qFull_le hT ht₂Lo ht₂Hi hk₁ hle eC hrel eW)
  · right
    obtain ⟨_, _, hrel, eC, hD⟩ := hDone₂; obtain ⟨_, eW, hS⟩ := hStart₁
    exact syncBefore_of_ev hD hS (hop_bar8_le hT hk₁ (by omega) eC hrel eW)

private theorem ord_vtW_vtR {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts)
    {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ b₁ b₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hb₁ : b₁ < P.T * P.N) (hb₂ : b₂ < P.T * P.N) (ht₁ : t₁ < 128)
    (hbytes₁ : a₁.bytes = 2) (hb₂pos : 1 ≤ a₂.bytes)
    (hB₁ : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr →
      1024 + 28672 * ((b₁ % 2 : Nat) : ℤ) ≤ addr ∧ addr + 2 ≤ 29696 + 28672 * ((b₁ % 2 : Nat) : ℤ))
    (hB₂ : ∀ addr, evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr →
      1024 + 28672 * ((b₂ % 2 : Nat) : ℤ) ≤ addr ∧ addr + (a₂.bytes : ℤ) ≤ 29696 + 28672 * ((b₂ % 2 : Nat) : ℤ))
    (hStartVtEmpty₁ : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts t₁ (idxWg0VtEmptyW (groupIdxOfTid t₁) P.N b₁) tag (.waitParity (Fwd2D.oVtEmpty (b₁ % 2)) pr) (((b₁ / 2 : Nat) : ℤ) - 1),
      dSum.EvAtOrBeforeStart L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hDoneVtFull₁ : ∃ idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts t₁ idx tag (.contrib (Fwd2D.oVtFull (b₁ % 2)) 1) ((b₁ / 2 : Nat) : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hStartVtFull₂ : ∃ tid tag pr w, 128 ≤ tid ∧ tid < 384 ∧ (256 ≤ tid → b₂ % P.N = P.N - 1) ∧
      ∃ e : EvInfo L cid M₀ cuts tid (idxConsVtFullW (groupIdxOfTid tid) P.N b₂) tag (.waitParity (Fwd2D.oVtFull (b₂ % 2)) pr) ((b₂ / 2 : Nat) : ℤ),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a₂ t₂ it₂ w ∧
        (e.ev = w ∨ MemBefore L cid M₀ cuts e.ev w))
    (hDoneVtEmpty₂ : ∃ idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts t₂ idx tag (.contrib (Fwd2D.oVtEmpty (b₂ % 2)) 1) ((b₂ / 2 : Nat) : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₂ t₂ it₂ e.ev) :
    SyncHbOrderedNoPf L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ ∨
    ∀ addr₁ addr₂,
      evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
      evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
      DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
      BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁
        (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ := by
  by_cases hpar : b₁ % 2 = b₂ % 2
  · left
    by_cases hle : b₁ ≤ b₂
    · left
      obtain ⟨_, _, hrel, eC, hD⟩ := hDoneVtFull₁; obtain ⟨_, _, _, w, htLo, htHi, hwg2, eW, hS, hW⟩ := hStartVtFull₂
      have hb1 := hop_vtFull_le hT htLo htHi hwg2 hb₁ hle eC hrel eW
      rcases hW with rfl | hb2
      · exact syncBefore_of_ev hD hS hb1
      · exact syncBefore_of_ev hD hS (hb1.trans hb2)
    · right
      obtain ⟨_, _, hrel, eC, hD⟩ := hDoneVtEmpty₂; obtain ⟨_, _, eW, hS⟩ := hStartVtEmpty₁
      exact syncBefore_of_ev hD hS (hop_vtEmpty_le hT ht₁ hb₂ hb₁ (by omega) hpar.symm eC hrel eW)
  · right
    have : b₁ % 2 < 2 := Nat.mod_lt _ (by omega); have : b₂ % 2 < 2 := Nat.mod_lt _ (by omega)
    exact disjoint_of_bounds (fun a ha => by rw [hbytes₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem ord_oW_oR {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts)
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ k₁ k₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hk₁ : k₁ < P.T) (ht₁Hi : t₁ < 384)
    (hStartVtFull₁ : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts t₁ (idxTail (groupIdxOfTid t₁) P.N k₁ 1) tag
        (.waitParity (Fwd2D.oVtFull ((k₁ * P.N + (P.N - 1)) % 2)) pr) (((k₁ * P.N + (P.N - 1)) / 2 : Nat) : ℤ),
      dSum.EvAtOrBeforeStart L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hDoneBar1₁ : ∃ idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts t₁ idx tag (.contrib Fwd2D.oBar1 1) ((2 * k₁ + 1 : Nat) : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hStartBar1₂ : ∃ tag, ∃ e : EvInfo L cid M₀ cuts 352 (idxTail 7 P.N k₂ 9) tag (.waitRound Fwd2D.oBar1) ((2 * k₂ + 1 : Nat) : ℤ),
      dSum.EvAtOrBeforeStart L cid M₀ cuts a₂ t₂ it₂ e.ev)
    (hDoneBarO₂ : ∃ idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts 352 idx tag (.contrib Fwd2D.oBarO 1) (k₂ : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₂ t₂ it₂ e.ev) :
    SyncHbOrderedNoPf L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  by_cases hle : k₁ ≤ k₂
  · left
    obtain ⟨_, _, hrel, eC, hD⟩ := hDoneBar1₁; obtain ⟨_, eW, hS⟩ := hStartBar1₂
    exact syncBefore_of_ev hD hS (hop_bar1_2k1_le hT hk₁ hle eC hrel eW)
  · right
    obtain ⟨_, _, hrel, eC, hD⟩ := hDoneBarO₂; obtain ⟨_, _, eW, hS⟩ := hStartVtFull₁
    have hNpos := P.hN_pos
    obtain ⟨_, _, hrelVt, eVtC, hMid⟩ := before_t0_barOW_vtFullC_le hT (k_w := k₂ + 1) (k := k₁) (by omega) hk₁ (by omega) (m := P.N - 1) (by omega)
    have hb1 := evInfo_hop_eq eC (ev_wg0_head_barOW hT (t := 0) (by omega) (k := k₂ + 1) (by omega)) hrel (by omega) (Or.inl ⟨_, rfl⟩) (by omega)
    have hb3 := evInfo_hop_eq eVtC eW hrelVt ht₁Hi (Or.inl ⟨_, rfl⟩) rfl
    exact syncBefore_of_ev hD hS ((hb1.trans hMid).trans hb3)

private theorem ord_vtW_oW {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts)
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ k₁ b₁ k₂ : Nat} {it₁ : List (Nat × Nat)}
    (hk₁ : k₁ < P.T) (hb₁ : b₁ < P.T * P.N) (hkb₁ : k₁ = b₁ / P.N) (ht₁ : t₁ < 128) (hk₂ : k₂ < P.T)
    (ht₂Lo : 128 ≤ t₂) (ht₂Hi : t₂ < 384)
    (hpath₂ : ∃ p2 ≥ 80, a₂.syncPath = [TaggedHb.l0Place (groupIdxOfTid t₂), p2])
    (hStartBarO₁ : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts t₁ (idxHead (groupIdxOfTid t₁) P.N k₁ (wg0BarOIdx (groupIdxOfTid t₁))) tag (.waitParity Fwd2D.oBarO pr) ((k₁ : ℤ) - 1),
      dSum.EvAtOrBeforeStart L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hDoneVtFull₁ : ∃ idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts t₁ idx tag (.contrib (Fwd2D.oVtFull (b₁ % 2)) 1) ((b₁ / 2 : Nat) : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hDoneBar1₂ : ∃ idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts t₂ idx tag (.contrib Fwd2D.oBar1 1) ((2 * k₂ + 1 : Nat) : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₂ t₂ [(0, k₂)] e.ev) :
    SyncHbOrderedNoPf L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ [(0, k₂)] := by
  by_cases hle : k₁ ≤ k₂
  · left
    obtain ⟨_, _, hrel, eC, hD⟩ := hDoneVtFull₁; obtain ⟨p2, hp2, hpEq⟩ := hpath₂
    exact before_vtFullC_to_consTailSync hT hb₁ (by omega) eC hrel hD ht₂Lo ht₂Hi hk₂ hpEq hp2
  · right
    obtain ⟨_, _, hrel, eC, hD⟩ := hDoneBar1₂; obtain ⟨_, _, eW, hS⟩ := hStartBarO₁
    have hb1 := evInfo_hop_eq eC (ev_t352_tail_bar1W_2k1 hT hk₂) hrel (by omega) (Or.inr rfl) rfl
    have hb2 := before_bar1W_t352_barOC hT hk₂
    have hb3 := hop_barO_le hT ht₁ hk₁ (by omega) (ev_t352_tail_barOC hT hk₂) rfl eW
    exact syncBefore_of_ev hD hS ((hb1.trans hb2).trans hb3)

private theorem ord_vtW_oR {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts)
    {a₁ a₂ : SharedAccessSummary} {t₁ k₁ b₁ k₂ : Nat} {it₁ : List (Nat × Nat)}
    (hk₁ : k₁ < P.T) (hb₁ : b₁ < P.T * P.N) (hkb₁ : k₁ = b₁ / P.N) (ht₁ : t₁ < 128) (hk₂ : k₂ < P.T)
    (hpath₂ : ∃ p2 ≥ 80, a₂.syncPath = [TaggedHb.l0Place (groupIdxOfTid 352), p2])
    (hStartBarO₁ : ∃ tag pr, ∃ e : EvInfo L cid M₀ cuts t₁ (idxHead (groupIdxOfTid t₁) P.N k₁ (wg0BarOIdx (groupIdxOfTid t₁))) tag (.waitParity Fwd2D.oBarO pr) ((k₁ : ℤ) - 1),
      dSum.EvAtOrBeforeStart L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hDoneVtFull₁ : ∃ idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts t₁ idx tag (.contrib (Fwd2D.oVtFull (b₁ % 2)) 1) ((b₁ / 2 : Nat) : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hDoneBarO₂ : ∃ idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts 352 idx tag (.contrib Fwd2D.oBarO 1) (k₂ : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₂ 352 [(0, k₂)] e.ev) :
    SyncHbOrderedNoPf L cid M₀ cuts a₁ t₁ it₁ a₂ 352 [(0, k₂)] := by
  by_cases hle : k₁ ≤ k₂
  · left
    obtain ⟨_, _, hrel, eC, hD⟩ := hDoneVtFull₁; obtain ⟨p2, hp2, hpEq⟩ := hpath₂
    exact before_vtFullC_to_consTailSync hT hb₁ (by omega) eC hrel hD (by omega) (by omega) hk₂ hpEq hp2
  · right
    obtain ⟨_, _, hrel, eC, hD⟩ := hDoneBarO₂; obtain ⟨_, _, eW, hS⟩ := hStartBarO₁
    exact syncBefore_of_ev hD hS (hop_barO_le hT ht₁ hk₁ (by omega) eC hrel eW)

private theorem ord_vtR_oW {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts)
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ k₁ b₁ k₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hk₁ : k₁ < P.T) (hb₁ : b₁ < P.T * P.N) (hkb₁ : k₁ = b₁ / P.N) (hk₂ : k₂ < P.T)
    (ht₂Lo : 128 ≤ t₂) (ht₂Hi : t₂ < 384)
    (hStartVtFull₁ : ∃ tid tag pr w, 128 ≤ tid ∧ tid < 384 ∧ (256 ≤ tid → b₁ % P.N = P.N - 1) ∧
      ∃ e : EvInfo L cid M₀ cuts tid (idxConsVtFullW (groupIdxOfTid tid) P.N b₁) tag (.waitParity (Fwd2D.oVtFull (b₁ % 2)) pr) ((b₁ / 2 : Nat) : ℤ),
        dSum.EvAtOrBeforeStart L cid M₀ cuts a₁ t₁ it₁ w ∧
        (e.ev = w ∨ MemBefore L cid M₀ cuts e.ev w))
    (hDoneBar1₁ : ∃ idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts t₁ idx tag (.contrib Fwd2D.oBar1 1) ((2 * k₁ : Nat) : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ it₁ e.ev)
    (hStartBar1₂ : ∃ tag, ∃ e : EvInfo L cid M₀ cuts t₂ (idxTail (groupIdxOfTid t₂) P.N k₂ 6) tag (.waitRound Fwd2D.oBar1) ((2 * k₂ : Nat) : ℤ),
      dSum.EvAtOrBeforeStart L cid M₀ cuts a₂ t₂ it₂ e.ev)
    (hDoneBar1₂ : ∃ idx tag, tag.releasing = true ∧
      ∃ e : EvInfo L cid M₀ cuts t₂ idx tag (.contrib Fwd2D.oBar1 1) ((2 * k₂ + 1 : Nat) : ℤ),
        dSum.EvAtOrAfterDone L cid M₀ cuts a₂ t₂ it₂ e.ev) :
    SyncHbOrderedNoPf L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ := by
  by_cases hle : k₁ ≤ k₂
  · left
    obtain ⟨_, _, hrel, eC, hD⟩ := hDoneBar1₁; obtain ⟨_, eW, hS⟩ := hStartBar1₂
    exact syncBefore_of_ev hD hS (hop_bar1_2k_le hT ht₂Lo ht₂Hi hk₁ hle eC hrel eW)
  · right
    obtain ⟨_, _, hrel, eC, hD⟩ := hDoneBar1₂; obtain ⟨_, _, _, w, htLo1, htHi1, hwg2, eW, hS, hW⟩ := hStartVtFull₁
    have ⟨hk₁', hm₁, hbm₁⟩ := batch_decomp P.hN_pos hb₁
    obtain ⟨_, _, hrelVt, eVtC, hMid2⟩ := before_t0_barOW_vtFullC_le hT (k_w := k₂ + 1) (k := b₁ / P.N) (by omega) hk₁' (by omega) hm₁
    rw [hbm₁] at eVtC
    have hb1 := evInfo_hop_eq eC (ev_t352_tail_bar1W_2k1 hT hk₂) hrel (by omega) (Or.inr rfl) rfl
    have hb2 := before_bar1W_t352_barOC hT hk₂
    have hb3 := evInfo_hop_eq (ev_t352_tail_barOC hT hk₂) (ev_wg0_head_barOW hT (t := 0) (by omega) (k := k₂ + 1) (by omega)) rfl (by omega) (Or.inl ⟨_, rfl⟩) (by omega)
    have hb4 := evInfo_hop_eq eVtC eW hrelVt htHi1 (Or.inl ⟨_, rfl⟩) rfl
    have hChain := (((hb1.trans hb2).trans hb3).trans hMid2).trans hb4
    rcases hW with rfl | hb5
    · exact syncBefore_of_ev hD hS hChain
    · exact syncBefore_of_ev hD hS (hChain.trans hb5)

private theorem pair_safe_roles {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts)
    {i j : Nat} (hi : i < summary.sharedAccesses.length) (hj : j < summary.sharedAccesses.length)
    {t₁ p₁ t₂ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)}
    (hwr : (summary.sharedAccesses[i]'hi).write = true ∨ (summary.sharedAccesses[j]'hj).write = true)
    (hne : (i, t₁, p₁, it₁) ≠ (j, t₂, p₂, it₂))
    (r₁ : BufRole P L cid M₀ cuts (summary.sharedAccesses[i]'hi) t₁ p₁ it₁)
    (r₂ : BufRole P L cid M₀ cuts (summary.sharedAccesses[j]'hj) t₂ p₂ it₂) :
    SyncHbOrderedNoPf L cid M₀ cuts (summary.sharedAccesses[i]'hi) t₁ it₁ (summary.sharedAccesses[j]'hj) t₂ it₂ ∨
    ∀ addr₁ addr₂,
      evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₁ p₁ it₁) M₀ (summary.sharedAccesses[i]'hi).addr = some addr₁ →
      evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₂ p₂ it₂) M₀ (summary.sharedAccesses[j]'hj).addr = some addr₂ →
      DisjointMod 4294967296 addr₁ (summary.sharedAccesses[i]'hi).bytes addr₂ (summary.sharedAccesses[j]'hj).bytes ∨
      BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) (summary.sharedAccesses[i]'hi) addr₁
        (accessValEnv cuts L cid t₂ p₂ it₂) (summary.sharedAccesses[j]'hj) addr₂ := by
  have symmDisj : ∀ {a₁ a₂ : SharedAccessSummary} {t₁ p₁ t₂ p₂ : Nat} {it₁ it₂ : List (Nat × Nat)},
      (SyncHbOrderedNoPf L cid M₀ cuts a₂ t₂ it₂ a₁ t₁ it₁ ∨
        ∀ addr₂ addr₁,
          evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
          evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
          DisjointMod 4294967296 addr₂ a₂.bytes addr₁ a₁.bytes ∨
          BenignSharedOverlap M₀ (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁) →
      SyncHbOrderedNoPf L cid M₀ cuts a₁ t₁ it₁ a₂ t₂ it₂ ∨
      ∀ addr₁ addr₂,
        evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₁ p₁ it₁) M₀ a₁.addr = some addr₁ →
        evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₂ p₂ it₂) M₀ a₂.addr = some addr₂ →
        DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
        BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) a₁ addr₁ (accessValEnv cuts L cid t₂ p₂ it₂) a₂ addr₂ := by
    intro a₁ a₂ t₁ p₁ t₂ p₂ it₁ it₂ h
    rcases h with hord | hd
    · exact Or.inl hord.symm
    · right; intro addr₁ addr₂ he₁ he₂
      rcases hd addr₂ addr₁ he₂ he₁ with h1 | h2
      · exact Or.inl (disjointMod_symm h1)
      · exact Or.inr h2.symm
  have hb₁pos : 1 ≤ (summary.sharedAccesses[i]'hi).bytes := bytes_pos hi
  have hb₂pos : 1 ≤ (summary.sharedAccesses[j]'hj).bytes := bytes_pos hj
  cases r₁ with
  | vW b₁ hb₁ ht₁ hp₁ hB₁ hD₁ hS₁ hU₁ =>
    cases r₂ with
    | vW b₂ hb₂ ht₂ hp₂ hB₂ hD₂ hS₂ hU₂ =>
      by_cases hpar : b₁ % 2 = b₂ % 2
      · by_cases heq : b₁ = b₂
        · subst heq; subst ht₁; subst ht₂; subst hp₁; subst hp₂
          have hSame : it₁ = it₂ ∧ i = j := by
            rcases hU₁ with ⟨hm1, hit1, hc1⟩ | ⟨hm1, hit1, hc1⟩ <;>
            rcases hU₂ with ⟨hm2, hit2, hc2⟩ | ⟨hm2, hit2, hc2⟩
            · exact ⟨by rw [hit1, hit2], write_cls_unique hi hj hc1 hc2 (Or.inl ⟨_, rfl⟩)⟩
            · omega
            · omega
            · exact ⟨by rw [hit1, hit2], write_cls_unique hi hj hc1 hc2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))⟩
          exact False.elim (hne (by simp [hSame.1, hSame.2]))
        · left
          by_cases hlt : b₁ < b₂
          · left
            obtain ⟨_, _, _, hrel, eC, hD⟩ := hD₁; obtain ⟨_, _, eW, hS⟩ := hS₂
            have ⟨hk₁, hm₁, hbm₁⟩ := batch_decomp P.hN_pos hb₁
            obtain ⟨_, _, _, _, _, hrelM, eMW, eMC, hMid⟩ := before_vFullW_t0_vEmptyC hT hk₁ hm₁
            rw [hbm₁] at eMW eMC
            have hb1 := evInfo_hop_eq eC eMW hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
            have hb3 := hop_vEmpty_le hT hb₁ hb₂ hlt hpar eMC hrelM eW
            exact syncBefore_of_ev hD hS ((hb1.trans hMid).trans hb3)
          · right
            obtain ⟨_, _, _, hrel, eC, hD⟩ := hD₂; obtain ⟨_, _, eW, hS⟩ := hS₁
            have ⟨hk₂, hm₂, hbm₂⟩ := batch_decomp P.hN_pos hb₂
            obtain ⟨_, _, _, _, _, hrelM, eMW, eMC, hMid⟩ := before_vFullW_t0_vEmptyC hT hk₂ hm₂
            rw [hbm₂] at eMW eMC
            have hb1 := evInfo_hop_eq eC eMW hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
            have hb3 := hop_vEmpty_le hT hb₂ hb₁ (by omega) hpar.symm eMC hrelM eW
            exact syncBefore_of_ev hD hS ((hb1.trans hMid).trans hb3)
      · right
        have : b₁ % 2 < 2 := Nat.mod_lt _ (by omega); have : b₂ % 2 < 2 := Nat.mod_lt _ (by omega)
        exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vR b₂ hb₂ ht₂ _ hB₂ hS₂ hD₂ => exact ord_vW_vR hT hb₁pos hb₂pos hb₁ hb₂ ht₂ hB₁ hB₂ hD₁ hS₁ hS₂ hD₂
    | kW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kR b₂ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | qW k₂ _ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | qR k₂ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vtW _ b₂ _ _ _ _ _ _ _ _ hby₂ hB₂ _ _ _ _ =>
      right; exact disjoint_of_bounds hB₁ (fun a ha => by rw [hby₂]; exact hB₂ a ha) (by omega) (by omega) (by omega) (by omega) (by omega)
    | vtR _ b₂ _ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | oW _ _ _ _ _ _ _ hby₂ _ hB₂ _ _ _ _ =>
      right; exact disjoint_of_bounds hB₁ (fun a ha => by rw [hby₂]; exact hB₂ a ha) (by omega) (by omega) (by omega) (by omega) (by omega)
    | oR _ _ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
  | vR b₁ hb₁ ht₁ hRd₁ hB₁ hS₁ hD₁ =>
    cases r₂ with
    | vW b₂ hb₂ _ _ hB₂ hD₂ hS₂ _ => exact symmDisj (ord_vW_vR hT hb₂pos hb₁pos hb₂ hb₁ ht₁ hB₂ hB₁ hD₂ hS₂ hS₁ hD₁)
    | kW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | qW k₂ _ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vtW _ b₂ _ _ _ _ _ _ _ _ hby₂ hB₂ _ _ _ _ =>
      right; exact disjoint_of_bounds hB₁ (fun a ha => by rw [hby₂]; exact hB₂ a ha) (by omega) (by omega) (by omega) (by omega) (by omega)
    | oW _ _ _ _ _ _ _ hby₂ _ hB₂ _ _ _ _ =>
      right; exact disjoint_of_bounds hB₁ (fun a ha => by rw [hby₂]; exact hB₂ a ha) (by omega) (by omega) (by omega) (by omega) (by omega)
    | vR _ _ _ hRd₂ _ _ _ | kR _ _ hRd₂ _ _ _ | qR _ _ _ _ hRd₂ _ _ _ | vtR _ _ _ _ _ hRd₂ _ _ _ _ | oR _ _ _ _ hRd₂ _ _ _ _ =>
      simp [hRd₁, hRd₂] at hwr
  | kW b₁ hb₁ ht₁ hp₁ hB₁ hD₁ hS₁ hU₁ =>
    cases r₂ with
    | vW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vR b₂ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kW b₂ hb₂ ht₂ hp₂ hB₂ hD₂ hS₂ hU₂ =>
      by_cases hpar : b₁ % 2 = b₂ % 2
      · by_cases heq : b₁ = b₂
        · subst heq; subst ht₁; subst ht₂; subst hp₁; subst hp₂
          have hSame : it₁ = it₂ ∧ i = j := by
            rcases hU₁ with ⟨hm1, hit1, hc1⟩ | ⟨hm1, hit1, hc1⟩ <;>
            rcases hU₂ with ⟨hm2, hit2, hc2⟩ | ⟨hm2, hit2, hc2⟩
            · exact ⟨by rw [hit1, hit2], write_cls_unique hi hj hc1 hc2 (Or.inr (Or.inl ⟨_, rfl⟩))⟩
            · omega
            · omega
            · exact ⟨by rw [hit1, hit2], write_cls_unique hi hj hc1 hc2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))⟩
          exact False.elim (hne (by simp [hSame.1, hSame.2]))
        · left
          by_cases hlt : b₁ < b₂
          · left
            obtain ⟨_, _, _, hrel, eC, hD⟩ := hD₁; obtain ⟨_, _, eW, hS⟩ := hS₂
            have ⟨hk₁, hm₁, hbm₁⟩ := batch_decomp P.hN_pos hb₁
            obtain ⟨_, _, _, _, _, hrelM, eMW, eMC, hMid⟩ := before_kFullW_t128_kEmptyC hT hk₁ hm₁
            rw [hbm₁] at eMW eMC
            have hb1 := evInfo_hop_eq eC eMW hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
            have hb3 := hop_kEmpty_le hT hb₁ hb₂ hlt hpar eMC hrelM eW
            exact syncBefore_of_ev hD hS ((hb1.trans hMid).trans hb3)
          · right
            obtain ⟨_, _, _, hrel, eC, hD⟩ := hD₂; obtain ⟨_, _, eW, hS⟩ := hS₁
            have ⟨hk₂, hm₂, hbm₂⟩ := batch_decomp P.hN_pos hb₂
            obtain ⟨_, _, _, _, _, hrelM, eMW, eMC, hMid⟩ := before_kFullW_t128_kEmptyC hT hk₂ hm₂
            rw [hbm₂] at eMW eMC
            have hb1 := evInfo_hop_eq eC eMW hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
            have hb3 := hop_kEmpty_le hT hb₂ hb₁ (by omega) hpar.symm eMC hrelM eW
            exact syncBefore_of_ev hD hS ((hb1.trans hMid).trans hb3)
      · right
        have : b₁ % 2 < 2 := Nat.mod_lt _ (by omega); have : b₂ % 2 < 2 := Nat.mod_lt _ (by omega)
        exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kR b₂ hb₂ _ hB₂ hS₂ hD₂ => exact ord_kW_kR hT hb₁pos hb₂pos hb₁ hb₂ hB₁ hB₂ hD₁ hS₁ hS₂ hD₂
    | qW k₂ _ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | qR k₂ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vtW _ b₂ _ _ _ _ _ _ _ _ hby₂ hB₂ _ _ _ _ =>
      right; exact disjoint_of_bounds hB₁ (fun a ha => by rw [hby₂]; exact hB₂ a ha) (by omega) (by omega) (by omega) (by omega) (by omega)
    | vtR _ b₂ _ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | oW _ _ _ _ _ _ _ hby₂ _ hB₂ _ _ _ _ =>
      right; exact disjoint_of_bounds hB₁ (fun a ha => by rw [hby₂]; exact hB₂ a ha) (by omega) (by omega) (by omega) (by omega) (by omega)
    | oR _ _ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
  | kR b₁ hb₁ hRd₁ hB₁ hS₁ hD₁ =>
    cases r₂ with
    | vW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kW b₂ hb₂ _ _ hB₂ hD₂ hS₂ _ => exact symmDisj (ord_kW_kR hT hb₂pos hb₁pos hb₂ hb₁ hB₂ hB₁ hD₂ hS₂ hS₁ hD₁)
    | qW k₂ _ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vtW _ b₂ _ _ _ _ _ _ _ _ hby₂ hB₂ _ _ _ _ =>
      right; exact disjoint_of_bounds hB₁ (fun a ha => by rw [hby₂]; exact hB₂ a ha) (by omega) (by omega) (by omega) (by omega) (by omega)
    | oW _ _ _ _ _ _ _ hby₂ _ hB₂ _ _ _ _ =>
      right; exact disjoint_of_bounds hB₁ (fun a ha => by rw [hby₂]; exact hB₂ a ha) (by omega) (by omega) (by omega) (by omega) (by omega)
    | vR _ _ _ hRd₂ _ _ _ | kR _ _ hRd₂ _ _ _ | qR _ _ _ _ hRd₂ _ _ _ | vtR _ _ _ _ _ hRd₂ _ _ _ _ | oR _ _ _ _ hRd₂ _ _ _ _ =>
      simp [hRd₁, hRd₂] at hwr
  | qW k₁ hk₁ ht₁ hp₁ hit₁ hcls₁ hB₁ hD₁ hS₁ =>
    cases r₂ with
    | vW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vR b₂ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kR b₂ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | qW k₂ hk₂ ht₂ hp₂ hit₂ hcls₂ hB₂ hD₂ hS₂ =>
      by_cases heq : k₁ = k₂
      · subst heq; subst ht₁; subst ht₂; subst hp₁; subst hp₂; subst hit₁; subst hit₂
        have hij := write_cls_unique hi hj hcls₁ hcls₂ (Or.inr (Or.inr (Or.inl rfl)))
        exact False.elim (hne (by simp [hij]))
      · left
        by_cases hlt : k₁ < k₂
        · left
          obtain ⟨_, _, _, hrel, eC, hD⟩ := hD₁; obtain ⟨_, eW, hS⟩ := hS₂
          have hb1 := evInfo_hop_eq eC (ev_cons_head_qFullW hT (t := 128) (by omega) (by omega) hk₁) hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
          have hb2 := before_qFullW_t128_bar8C hT hk₁
          have hb3 := hop_bar8_le hT hk₂ hlt (ev_cons_tail_bar8C hT (t := 128) (by omega) (by omega) hk₁) rfl eW
          exact syncBefore_of_ev hD hS ((hb1.trans hb2).trans hb3)
        · right
          obtain ⟨_, _, _, hrel, eC, hD⟩ := hD₂; obtain ⟨_, eW, hS⟩ := hS₁
          have hb1 := evInfo_hop_eq eC (ev_cons_head_qFullW hT (t := 128) (by omega) (by omega) hk₂) hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
          have hb2 := before_qFullW_t128_bar8C hT hk₂
          have hb3 := hop_bar8_le hT hk₁ (by omega) (ev_cons_tail_bar8C hT (t := 128) (by omega) (by omega) hk₂) rfl eW
          exact syncBefore_of_ev hD hS ((hb1.trans hb2).trans hb3)
    | qR k₂ _ ht₂Lo ht₂Hi _ _ hS₂ hD₂ => exact Or.inl (ord_qW_qR hT hk₁ ht₂Lo ht₂Hi hD₁ hS₁ hS₂ hD₂)
    | vtW _ b₂ _ _ _ _ _ _ _ _ hby₂ hB₂ _ _ _ _ =>
      right; exact disjoint_of_bounds hB₁ (fun a ha => by rw [hby₂]; exact hB₂ a ha) (by omega) (by omega) (by omega) (by omega) (by omega)
    | vtR _ b₂ _ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | oW _ _ _ _ _ _ _ hby₂ _ hB₂ _ _ _ _ =>
      right; exact disjoint_of_bounds hB₁ (fun a ha => by rw [hby₂]; exact hB₂ a ha) (by omega) (by omega) (by omega) (by omega) (by omega)
    | oR _ _ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
  | qR k₁ _ ht₁Lo ht₁Hi hRd₁ hB₁ hS₁ hD₁ =>
    cases r₂ with
    | vW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | qW k₂ hk₂ _ _ _ _ _ hD₂ hS₂ => exact Or.inl (ord_qW_qR hT hk₂ ht₁Lo ht₁Hi hD₂ hS₂ hS₁ hD₁).symm
    | vtW _ b₂ _ _ _ _ _ _ _ _ hby₂ hB₂ _ _ _ _ =>
      right; exact disjoint_of_bounds hB₁ (fun a ha => by rw [hby₂]; exact hB₂ a ha) (by omega) (by omega) (by omega) (by omega) (by omega)
    | oW _ _ _ _ _ _ _ hby₂ _ hB₂ _ _ _ _ =>
      right; exact disjoint_of_bounds hB₁ (fun a ha => by rw [hby₂]; exact hB₂ a ha) (by omega) (by omega) (by omega) (by omega) (by omega)
    | vR _ _ _ hRd₂ _ _ _ | kR _ _ hRd₂ _ _ _ | qR _ _ _ _ hRd₂ _ _ _ | vtR _ _ _ _ _ hRd₂ _ _ _ _ | oR _ _ _ _ hRd₂ _ _ _ _ =>
      simp [hRd₁, hRd₂] at hwr
  | vtW k₁ b₁ sub₁ isT₁ hk₁ hb₁ hkb₁ hbLe₁ ht₁ hp₁ hby₁ hB₁ hSBarO₁ hSVtE₁ hDVtF₁ hCh₁ =>
    cases r₂ with
    | vW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vR b₂ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kR b₂ _ _ hB₂ _ _ => right; exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | qW k₂ _ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | qR k₂ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vtW k₂ b₂ sub₂ isT₂ hk₂ hb₂ hkb₂ hbLe₂ ht₂ hp₂ hby₂ hB₂ hSBarO₂ hSVtE₂ hDVtF₂ hCh₂ =>
      by_cases hpar : b₁ % 2 = b₂ % 2
      · by_cases heq : b₁ = b₂
        · subst heq
          have hkEq : k₁ = k₂ := by rw [hkb₁, hkb₂]
          subst hkEq
          obtain ⟨his1, hit1, hc1, hsub1, ch1, hch1Lt, hch1, ha1⟩ := hCh₁
          obtain ⟨his2, hit2, hc2, hsub2, ch2, hch2Lt, hch2, ha2⟩ := hCh₂
          have htEq : isT₁ = isT₂ := by rw [his1, his2]
          subst htEq
          have hitEq : it₁ = it₂ := by rw [hit1, hit2]
          have hSubNe : (sub₁, t₁, p₁) ≠ (sub₂, t₂, p₂) := by
            intro hEq
            simp only [Prod.mk.injEq] at hEq
            rcases hEq with ⟨rfl, rfl, rfl⟩
            have hij : i = j := by
              cases isT₁
              · exact write_cls_unique hi hj hc1 hc2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
              · exact write_cls_unique hi hj hc1 hc2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))
            exact hne (by simp [hij, hitEq])
          right; intro addr₁ addr₂ he₁ he₂
          rw [ha1] at he₁; cases he₁; rw [ha2] at he₂; cases he₂
          left; rw [hby₁, hby₂]
          cases isT₁ <;> by_cases hs0 : b₁ % 2 = 0
          · simp only [Bool.false_eq_true, ↓reduceIte, hs0, Nat.cast_zero] at hsub1 hsub2 hch1 hch2 ⊢
            exact chunk_disjoint_2B (wLo := 0) (wCnt := 32) (baseOff := 1024) (maxChunk := 1792)
              (by omega) (by omega) AccessChecks.thm_VtIn0_disj hsub1 hsub2 (by omega) (by omega) (by omega) (by omega)
              hp₁ hp₂ hch1Lt hch2Lt (by simpa using hch1) (by simpa using hch2) rfl rfl hSubNe
          · have hs1 : b₁ % 2 = 1 := by omega
            simp only [Bool.false_eq_true, ↓reduceIte, hs1, show (1 : Nat) ≠ 0 by omega, Nat.cast_one] at hsub1 hsub2 hch1 hch2 ⊢
            exact chunk_disjoint_2B (wLo := 0) (wCnt := 32) (baseOff := 29696) (maxChunk := 1792)
              (by omega) (by omega) AccessChecks.thm_VtIn1_disj hsub1 hsub2 (by omega) (by omega) (by omega) (by omega)
              hp₁ hp₂ hch1Lt hch2Lt (by simpa using hch1) (by simpa using hch2) rfl rfl hSubNe
          · simp only [↓reduceIte, hs0, Nat.cast_zero] at hsub1 hsub2 hch1 hch2 ⊢
            exact chunk_disjoint_2B (wLo := 0) (wCnt := 32) (baseOff := 1024) (maxChunk := 1792)
              (by omega) (by omega) AccessChecks.thm_VtTl0_disj hsub1 hsub2 (by omega) (by omega) (by omega) (by omega)
              hp₁ hp₂ hch1Lt hch2Lt (by simpa using hch1) (by simpa using hch2) rfl rfl hSubNe
          · have hs1 : b₁ % 2 = 1 := by omega
            simp only [↓reduceIte, hs1, show (1 : Nat) ≠ 0 by omega, Nat.cast_one] at hsub1 hsub2 hch1 hch2 ⊢
            exact chunk_disjoint_2B (wLo := 0) (wCnt := 32) (baseOff := 29696) (maxChunk := 1792)
              (by omega) (by omega) AccessChecks.thm_VtTl1_disj hsub1 hsub2 (by omega) (by omega) (by omega) (by omega)
              hp₁ hp₂ hch1Lt hch2Lt (by simpa using hch1) (by simpa using hch2) rfl rfl hSubNe
        · left
          by_cases hlt : b₁ < b₂
          · left
            obtain ⟨_, _, hrel, eC, hD⟩ := hDVtF₁; obtain ⟨_, _, eW, hS⟩ := hSVtE₂
            have ⟨hk1', hm1', hbm1'⟩ := batch_decomp P.hN_pos hb₁
            obtain ⟨_, _, _, _, _, hrelM, eMW, eMC, hMid⟩ := before_vtFullW_t128_vtEmptyC hT hk1' hm1'
            rw [hbm1'] at eMW eMC
            have hb1 := evInfo_hop_eq eC eMW hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
            have hb3 := hop_vtEmpty_le hT ht₂ hb₁ hb₂ hlt hpar eMC hrelM eW
            exact syncBefore_of_ev hD hS ((hb1.trans hMid).trans hb3)
          · right
            obtain ⟨_, _, hrel, eC, hD⟩ := hDVtF₂; obtain ⟨_, _, eW, hS⟩ := hSVtE₁
            have ⟨hk2', hm2', hbm2'⟩ := batch_decomp P.hN_pos hb₂
            obtain ⟨_, _, _, _, _, hrelM, eMW, eMC, hMid⟩ := before_vtFullW_t128_vtEmptyC hT hk2' hm2'
            rw [hbm2'] at eMW eMC
            have hb1 := evInfo_hop_eq eC eMW hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
            have hb3 := hop_vtEmpty_le hT ht₁ hb₂ hb₁ (by omega) hpar.symm eMC hrelM eW
            exact syncBefore_of_ev hD hS ((hb1.trans hMid).trans hb3)
      · right
        have : b₁ % 2 < 2 := Nat.mod_lt _ (by omega); have : b₂ % 2 < 2 := Nat.mod_lt _ (by omega)
        exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) (fun a ha => by rw [hby₂]; exact hB₂ a ha)
          (by omega) (by omega) (by omega) (by omega) (by omega)
    | vtR _ b₂ _ hb₂ _ _ hB₂ hSVtF₂ hDVtE₂ _ => exact ord_vtW_vtR hT hb₁ hb₂ ht₁ hby₁ hb₂pos hB₁ hB₂ hSVtE₁ hDVtF₁ hSVtF₂ hDVtE₂
    | oW k₂ _ hk₂ ht₂Lo ht₂Hi _ hit₂ _ hpath₂ _ _ _ hDBar1₂ _ =>
      subst hit₂; exact Or.inl (ord_vtW_oW hT hk₁ hb₁ hkb₁ ht₁ hk₂ ht₂Lo ht₂Hi hpath₂ hSBarO₁ hDVtF₁ hDBar1₂)
    | oR k₂ hk₂ ht₂ hit₂ _ hpath₂ _ _ hDBarO₂ =>
      subst ht₂; subst hit₂; exact Or.inl (ord_vtW_oR hT hk₁ hb₁ hkb₁ ht₁ hk₂ hpath₂ hSBarO₁ hDVtF₁ hDBarO₂)
  | vtR k₁ b₁ hk₁ hb₁ hkb₁ hRd₁ hB₁ hSVtF₁ hDVtE₁ hDBar1₁ =>
    cases r₂ with
    | vW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | qW k₂ _ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vtW _ b₂ _ _ _ hb₂ _ _ ht₂ _ hby₂ hB₂ _ hSVtE₂ hDVtF₂ _ =>
      exact symmDisj (ord_vtW_vtR hT hb₂ hb₁ ht₂ hby₂ hb₁pos hB₂ hB₁ hSVtE₂ hDVtF₂ hSVtF₁ hDVtE₁)
    | oW k₂ _ hk₂ ht₂Lo ht₂Hi _ _ _ _ _ hSBar1₂ _ hDBar1₂ _ =>
      exact Or.inl (ord_vtR_oW hT hk₁ hb₁ hkb₁ hk₂ ht₂Lo ht₂Hi hSVtF₁ hDBar1₁ hSBar1₂ hDBar1₂)
    | vR _ _ _ hRd₂ _ _ _ | kR _ _ hRd₂ _ _ _ | qR _ _ _ _ hRd₂ _ _ _ | vtR _ _ _ _ _ hRd₂ _ _ _ _ | oR _ _ _ _ hRd₂ _ _ _ _ =>
      simp [hRd₁, hRd₂] at hwr
  | oW k₁ sub₁ hk₁ ht₁Lo ht₁Hi hp₁ hit₁ hby₁ hpath₁ hB₁ hSBar1₁ hSVtF₁ hDBar1₁ hCh₁ =>
    cases r₂ with
    | vW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vR b₂ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kR b₂ _ _ hB₂ _ _ => right; exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | qW k₂ _ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | qR k₂ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds (fun a ha => by rw [hby₁]; exact hB₁ a ha) hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vtW k₂ b₂ _ _ hk₂ hb₂ hkb₂ _ ht₂ _ _ _ hSBarO₂ _ hDVtF₂ _ =>
      subst hit₁; exact Or.inl (ord_vtW_oW hT hk₂ hb₂ hkb₂ ht₂ hk₁ ht₁Lo ht₁Hi hpath₁ hSBarO₂ hDVtF₂ hDBar1₁).symm
    | vtR k₂ b₂ hk₂ hb₂ hkb₂ _ _ hSVtF₂ _ hDBar1₂ =>
      exact Or.inl (ord_vtR_oW hT hk₂ hb₂ hkb₂ hk₁ ht₁Lo ht₁Hi hSVtF₂ hDBar1₂ hSBar1₁ hDBar1₁).symm
    | oW k₂ sub₂ hk₂ ht₂Lo ht₂Hi hp₂ hit₂ hby₂ _ hB₂ hSBar1₂ hSVtF₂ hDBar1₂ hCh₂ =>
      by_cases heq : k₁ = k₂
      · subst heq; subst hit₁; subst hit₂
        obtain ⟨hc1, hsub1, ch1, hch1Lt, hch1, ha1⟩ := hCh₁
        obtain ⟨hc2, hsub2, ch2, hch2Lt, hch2, ha2⟩ := hCh₂
        have hSubNe : (sub₁, t₁, p₁) ≠ (sub₂, t₂, p₂) := by
          intro hEq; simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
          have hij := write_cls_unique hi hj hc1 hc2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))))
          exact hne (by simp [hij])
        right; intro addr₁ addr₂ he₁ he₂
        rw [ha1] at he₁; cases he₁; rw [ha2] at he₂; cases he₂
        left; rw [hby₁, hby₂]
        exact chunk_disjoint_2B (wLo := 32) (wCnt := 64) (baseOff := 0) (maxChunk := 2048)
          (by omega) (by omega) AccessChecks.thm_O_disj hsub1 hsub2 (by omega) (by omega) (by omega) (by omega)
          hp₁ hp₂ hch1Lt hch2Lt hch1 hch2 (by simp) (by simp) hSubNe
      · left
        have hNpos := P.hN_pos
        by_cases hlt : k₁ < k₂
        · left
          obtain ⟨_, _, hrel, eC, hD⟩ := hDBar1₁; obtain ⟨_, _, eW, hS⟩ := hSVtF₂
          obtain ⟨_, _, hrelVt, eVtC, hMid⟩ := before_t0_barOW_vtFullC_le hT (k_w := k₁ + 1) (k := k₂) (by omega) hk₂ (by omega) (m := P.N - 1) (by omega)
          have hb1 := evInfo_hop_eq eC (ev_t352_tail_bar1W_2k1 hT hk₁) hrel (by omega) (Or.inr rfl) rfl
          have hb2 := before_bar1W_t352_barOC hT hk₁
          have hb3 := evInfo_hop_eq (ev_t352_tail_barOC hT hk₁) (ev_wg0_head_barOW hT (t := 0) (by omega) (k := k₁ + 1) (by omega)) rfl (by omega) (Or.inl ⟨_, rfl⟩) (by omega)
          have hb4 := evInfo_hop_eq eVtC eW hrelVt ht₂Hi (Or.inl ⟨_, rfl⟩) rfl
          exact syncBefore_of_ev hD hS ((((hb1.trans hb2).trans hb3).trans hMid).trans hb4)
        · right
          obtain ⟨_, _, hrel, eC, hD⟩ := hDBar1₂; obtain ⟨_, _, eW, hS⟩ := hSVtF₁
          obtain ⟨_, _, hrelVt, eVtC, hMid⟩ := before_t0_barOW_vtFullC_le hT (k_w := k₂ + 1) (k := k₁) (by omega) hk₁ (by omega) (m := P.N - 1) (by omega)
          have hb1 := evInfo_hop_eq eC (ev_t352_tail_bar1W_2k1 hT hk₂) hrel (by omega) (Or.inr rfl) rfl
          have hb2 := before_bar1W_t352_barOC hT hk₂
          have hb3 := evInfo_hop_eq (ev_t352_tail_barOC hT hk₂) (ev_wg0_head_barOW hT (t := 0) (by omega) (k := k₂ + 1) (by omega)) rfl (by omega) (Or.inl ⟨_, rfl⟩) (by omega)
          have hb4 := evInfo_hop_eq eVtC eW hrelVt ht₁Hi (Or.inl ⟨_, rfl⟩) rfl
          exact syncBefore_of_ev hD hS ((((hb1.trans hb2).trans hb3).trans hMid).trans hb4)
    | oR k₂ _ _ _ _ _ _ hSBar1₂ hDBarO₂ =>
      exact Or.inl (ord_oW_oR hT hk₁ ht₁Hi hSVtF₁ hDBar1₁ hSBar1₂ hDBarO₂)
  | oR k₁ hk₁ ht₁ hit₁ hRd₁ hpath₁ hB₁ hSBar1₁ hDBarO₁ =>
    cases r₂ with
    | vW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | kW b₂ _ _ _ hB₂ _ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | qW k₂ _ _ _ _ _ hB₂ _ _ => right; exact disjoint_of_bounds hB₁ hB₂ (by omega) (by omega) (by omega) (by omega) (by omega)
    | vtW k₂ b₂ _ _ hk₂ hb₂ hkb₂ _ ht₂ _ _ _ hSBarO₂ _ hDVtF₂ _ =>
      subst ht₁; subst hit₁; exact Or.inl (ord_vtW_oR hT hk₂ hb₂ hkb₂ ht₂ hk₁ hpath₁ hSBarO₂ hDVtF₂ hDBarO₁).symm
    | oW k₂ _ hk₂ _ ht₂Hi _ _ _ _ _ _ hSVtF₂ hDBar1₂ _ =>
      exact Or.inl (ord_oW_oR hT hk₂ ht₂Hi hSVtF₂ hDBar1₂ hSBar1₁ hDBarO₁).symm
    | vR _ _ _ hRd₂ _ _ _ | kR _ _ hRd₂ _ _ _ | qR _ _ _ _ hRd₂ _ _ _ | vtR _ _ _ _ _ hRd₂ _ _ _ _ | oR _ _ _ _ hRd₂ _ _ _ _ =>
      simp [hRd₁, hRd₂] at hwr

/-! ### Part 7: Generic Cross-Proxy Fence Upgrade (`HasProxyFenceBeforeEv`), `shared_drf_ext`, `shared_drf`, and `drf_holds` -/

private def hasCarriedOrReduce : SymTerm → Bool
  | .const _ | .var _ | .unknown => false
  | .app1 _ a => hasCarriedOrReduce a
  | .app2 (.carried _ _ _) _ _ => true
  | .app2 (.initElem _ _) _ _ => true
  | .app2 (.cutValue _ _) _ _ => true
  | .app2 (.readOf _ _ _) _ _ => true
  | .app2 _ a b => hasCarriedOrReduce a || hasCarriedOrReduce b
  | .app3 (.reduce _ _) _ _ _ => true
  | .app3 (.wgElemOf _ _ _) _ _ _ => true
  | .app3 (.familyReadOf _ _ _) _ _ _ => true
  | .app3 _ a b c => hasCarriedOrReduce a || hasCarriedOrReduce b || hasCarriedOrReduce c

private theorem evalValWith_imp_evalVal {onCarried : Nat → Nat → Nat → ℤ → ℤ → Option (Val ℝ)}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : SymTerm}
    (hnc : hasCarriedOrReduce t = false) {v : Val ℝ}
    (h : evalValWith onCarried true env M₀ t = some v) :
    t.evalVal env M₀ = some v := by
  induction t generalizing v with
  | const z => simpa [SymTerm.evalVal, evalValWith] using h
  | var x => simpa [SymTerm.evalVal, evalValWith] using h
  | unknown => simp [evalValWith] at h
  | app1 f a ih =>
    simp only [evalValWith, Option.bind_eq_bind] at h
    cases ha : evalValWith onCarried true env M₀ a with
    | none => rw [ha] at h; cases h
    | some va =>
      rw [ha] at h; simp only [Option.bind_some] at h
      simp only [SymTerm.evalVal, Option.bind_eq_bind, ih hnc ha, Option.bind_some, h]
  | app2 f a b iha ihb =>
    cases f with
    | carried _ _ _ | initElem _ _ | cutValue _ _ | readOf _ _ _ => simp [hasCarriedOrReduce] at hnc
    | _ =>
      simp only [hasCarriedOrReduce, Bool.or_eq_false_iff] at hnc
      simp only [evalValWith, Option.bind_eq_bind] at h
      cases ha : evalValWith onCarried true env M₀ a with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h; simp only [Option.bind_some] at h
        cases hb : evalValWith onCarried true env M₀ b with
        | none => rw [hb] at h; cases h
        | some vb =>
          rw [hb] at h; simp only [Option.bind_some] at h
          simp only [SymTerm.evalVal, Option.bind_eq_bind, iha hnc.1 ha, ihb hnc.2 hb, Option.bind_some, h]
  | app3 f a b c iha ihb ihc =>
    cases f with
    | reduce _ _ => simp [hasCarriedOrReduce] at hnc
    | selp =>
      simp only [hasCarriedOrReduce, Bool.or_eq_false_iff] at hnc
      simp only [evalValWith, Option.bind_eq_bind] at h
      cases ha : evalValWith onCarried true env M₀ a with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h; simp only [Option.bind_some] at h
        simp only [SymTerm.evalVal, Option.bind_eq_bind, iha hnc.1.1 ha, Option.bind_some]
        split_ifs at h ⊢
        · exact ihb hnc.1.2 h
        · exact ihc hnc.2 h
    | wgElemOf _ _ _ | familyReadOf _ _ _ => simp [hasCarriedOrReduce] at hnc
    | _ =>
      simp only [hasCarriedOrReduce, Bool.or_eq_false_iff] at hnc
      simp only [evalValWith, Option.bind_eq_bind] at h
      cases ha : evalValWith onCarried true env M₀ a with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h; simp only [Option.bind_some] at h
        cases hb : evalValWith onCarried true env M₀ b with
        | none => rw [hb] at h; cases h
        | some vb =>
          rw [hb] at h; simp only [Option.bind_some] at h
          cases hc : evalValWith onCarried true env M₀ c with
          | none => rw [hc] at h; cases h
          | some vc =>
            rw [hc] at h; simp only [Option.bind_some] at h
            simp only [SymTerm.evalVal, Option.bind_eq_bind, iha hnc.1.1 ha, ihb hnc.1.2 hb, ihc hnc.2 hc, Option.bind_some, h]

private theorem evalIntExt_imp_evalInt {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : SymTerm} {z : ℤ}
    (hnc : hasCarriedOrReduce t = false)
    (h : evalIntExt dSum.carriedFolds true env M₀ t = some z) :
    evalInt env M₀ t = some z := by
  unfold evalIntExt evalValExt at h
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  cases hv : evalValWith (evalCarried dSum.carriedFolds env M₀) true env M₀ t with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    cases v with
    | int z' =>
      simp only [Option.some.injEq] at h; subst h
      unfold evalInt; rw [evalValWith_imp_evalVal hnc hv]
    | _ => cases h

private theorem evalVal_noPart_congr {env₁ env₂ : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : SymTerm}
    (hnc : hasCarriedOrReduce t = false) (hnp : hasPart t = false)
    (heq : ∀ x, x ≠ .accessPart → env₁ x = env₂ x) :
    t.evalVal env₁ M₀ = t.evalVal env₂ M₀ := by
  induction t with
  | const _ | unknown => rfl
  | var x =>
    by_cases hx : x = .accessPart
    · subst hx; simp [hasPart] at hnp
    · exact heq x hx
  | app1 f a ih => simp [SymTerm.evalVal, ih hnc hnp]
  | app2 f a b iha ihb =>
    cases f with
    | carried _ _ _ | initElem _ _ | cutValue _ _ | readOf _ _ _ => simp [hasCarriedOrReduce] at hnc
    | _ =>
      simp only [hasCarriedOrReduce, hasPart, Bool.or_eq_false_iff] at hnc hnp
      simp only [SymTerm.evalVal, iha hnc.1 hnp.1, ihb hnc.2 hnp.2, Option.bind_eq_bind]
      cases a.evalVal env₂ M₀ with
      | none => rfl
      | some v1 =>
        cases b.evalVal env₂ M₀ with
        | none => rfl
        | some v2 =>
          simp only [Option.bind_some]
          cases v1 <;> cases v2 <;> rfl
  | app3 f a b c iha ihb ihc =>
    cases f with
    | reduce _ _ | wgElemOf _ _ _ | familyReadOf _ _ _ => simp [hasCarriedOrReduce] at hnc
    | selp =>
      simp only [hasCarriedOrReduce, hasPart, Bool.or_eq_false_iff] at hnc hnp
      simp only [SymTerm.evalVal, iha hnc.1.1 hnp.1.1, Option.bind_eq_bind]
      cases a.evalVal env₂ M₀ with
      | none => rfl
      | some va => simp only [Option.bind_some]; split_ifs <;> [exact ihb hnc.1.2 hnp.1.2; exact ihc hnc.2 hnp.2]
    | _ =>
      simp only [hasCarriedOrReduce, hasPart, Bool.or_eq_false_iff] at hnc hnp
      simp [SymTerm.evalVal, iha hnc.1.1 hnp.1.1, ihb hnc.1.2 hnp.1.2, ihc hnc.2 hnp.2]

private theorem iterListEnv_swap_01 (env : Var → Option (Val ℝ)) (k m : Nat) :
    iterListEnv env [(0, k), (1, m)] = iterListEnv env [(1, m), (0, k)] := by
  funext x
  cases x with
  | iter d => cases d <;> simp [iterListEnv, List.lookup]
  | _ => rfl

private theorem programPosCmp_refl_equiv : ∀ (d : Nat) (p : List Nat) (it₁ it₂ : List (Nat × Nat)),
    (∀ j, it₁.lookup j = it₂.lookup j) → programPosCmp d p it₁ p it₂ = .eq
  | _, [], _, _, _ => rfl
  | d, a :: r, it₁, it₂, h => by
    unfold programPosCmp
    simp only [lt_irrefl, ↓reduceIte]
    cases r with
    | nil => rfl
    | cons b r' =>
      simp only [h d, lt_irrefl, ↓reduceIte]
      exact programPosCmp_refl_equiv (d + 1) (b :: r') it₁ it₂ h

private theorem programPosCmp_left_equiv : ∀ (d : Nat) (p₁ p₂ : List Nat) (it₁ it₂ it₃ : List (Nat × Nat)),
    (∀ j, it₁.lookup j = it₂.lookup j) →
    programPosCmp d p₁ it₁ p₂ it₃ = programPosCmp d p₁ it₂ p₂ it₃
  | _, [], [], _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _, _ => rfl
  | d, a :: r₁, b :: r₂, it₁, it₂, it₃, h => by
    unfold programPosCmp
    split_ifs
    · rfl
    · rfl
    · cases r₁ <;> cases r₂
      · rfl
      · rfl
      · rfl
      · simp only [h d]
        split_ifs
        · rfl
        · rfl
        · exact programPosCmp_left_equiv (d + 1) _ _ it₁ it₂ it₃ h

private def hasMatchingProxyFence (a : SharedAccessSummary) : Bool :=
  summary.proxyFences.any fun f =>
    f.group == a.group &&
    f.syncPath == a.syncPath &&
    decide (a.syncOrder < f.syncOrder) &&
    symTermEq f.guard a.guard &&
    !hasPart f.guard &&
    !hasCarriedOrReduce f.guard &&
    f.iters.all (fun p => !hasCarriedOrReduce p.2) &&
    ((match f.iters, a.iters with
      | [(0, ft0)], [(0, at0)] => symTermEq ft0 at0
      | [(0, ft0), (1, ft1)], [(1, at1), (0, at0)] => symTermEq ft0 at0 && symTermEq ft1 at1
      | _, _ => false))

private theorem thm_async_eq_engine :
    summary.sharedAccesses.all (fun a => a.async == a.engine) = true := by decide +kernel

private theorem thm_generic_proxyFences :
    summary.sharedAccesses.all (fun a => a.async || hasMatchingProxyFence a) = true := by decide +kernel

private theorem hasProxyFenceBeforeEv_of_done
    {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    {a : SharedAccessSummary} {t p : Nat} {iters : List (Nat × Nat)}
    {c : SyncEv (dSum.numSyncThreads L cid M₀ cuts)}
    (haMem : a ∈ summary.sharedAccesses)
    (hocc : ActiveSharedOccExt L cid M₀ cuts a t p iters)
    (hDone : dSum.EvAtOrAfterDone L cid M₀ cuts a t iters c)
    (hAsync : a.async = false) :
    summary.HasProxyFenceBeforeEv L cid M₀ cuts a t iters c := by
  have heng : a.engine = false := by
    have h := List.all_eq_true.mp thm_async_eq_engine a haMem
    simp only [beq_iff_eq] at h; rw [← h, hAsync]
  rcases hDone with ⟨tag_c, htag_c, htid_c, hrest⟩ | ⟨hengT, _⟩ | ⟨hengT, _⟩
  · simp only [heng, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨hcp_c, _, hposLe⟩
    have hmpf : hasMatchingProxyFence a = true := by
      have h := List.all_eq_true.mp thm_generic_proxyFences a haMem
      simpa [hAsync] using h
    obtain ⟨f, hfMem, hfChk⟩ := List.any_eq_true.mp hmpf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, symTermEq_iff, Bool.not_eq_true'] at hfChk
    rcases hfChk with ⟨⟨⟨⟨⟨⟨⟨hfGrp, hfPath⟩, hfOrd⟩, hfGrd⟩, hfNoPart⟩, hfNoCR⟩, hfItersNoCR⟩, hfItersMatch⟩
    obtain ⟨htLt, _, ⟨hmap, hbd⟩, hgrdExt⟩ := hocc
    refine ⟨tag_c, htag_c, htid_c, hcp_c, f, hfMem, ?_⟩
    cases hfi : f.iters with
    | nil => rw [hfi] at hfItersMatch; cases hfItersMatch
    | cons fp0 frest =>
      rcases fp0 with ⟨fd0, ft0⟩
      cases fd0 with
      | succ _ => rw [hfi] at hfItersMatch; cases hfItersMatch
      | zero =>
        cases frest with
        | nil =>
          rw [hfi] at hfItersMatch hfItersNoCR
          cases hai : a.iters with
          | nil => rw [hai] at hfItersMatch; cases hfItersMatch
          | cons ap0 arest =>
            rcases ap0 with ⟨ad0, at0⟩
            cases ad0 with | succ _ => rw [hai] at hfItersMatch; cases hfItersMatch | zero =>
            cases arest with | cons _ _ => rw [hai] at hfItersMatch; cases hfItersMatch | nil =>
            rw [hai] at hfItersMatch hmap hbd
            simp only [symTermEq_iff] at hfItersMatch
            refine ⟨iters, hfGrp, ⟨htLt, ?_, ?_⟩, Or.inr ⟨?_, hfOrd⟩, ?_⟩
            · refine ⟨by rw [hfi, hmap]; rfl, ?_⟩
              intro d trips k hmemF hmemI
              rw [hfi] at hmemF; simp only [List.mem_singleton, Prod.mk.injEq] at hmemF
              rcases hmemF with ⟨rfl, htr⟩; rw [htr]
              obtain ⟨n, hn, hkn⟩ := hbd 0 at0 k (by simp) hmemI
              have hnoCR : hasCarriedOrReduce ft0 = false := by
                have := List.all_eq_true.mp hfItersNoCR (0, ft0) (by simp); simpa using this
              rw [← hfItersMatch] at hn
              exact ⟨n, evalIntExt_imp_evalInt hnoCR hn, hkn⟩
            · have hgrdInt := evalIntExt_imp_evalInt (by rw [← hfGrd]; exact hfNoCR) hgrdExt
              rw [← hfGrd] at hgrdInt
              unfold HoldsIn
              have hcongr := evalVal_noPart_congr (M₀ := M₀) (env₁ := accessValEnv cuts L cid t p iters)
                (env₂ := iterListEnv (cutThreadEnv cuts L cid t) iters) hfNoCR hfNoPart
                (fun x hx => by
                  cases x with
                  | accessPart => exact absurd rfl hx
                  | iter d =>
                    simp only [accessValEnv, iterListEnv]
                    cases List.lookup d iters <;> simp [cutThreadEnv, withCutVal, threadEnv]
                  | _ => rfl)
              unfold evalInt at hgrdInt
              cases hv : f.guard.evalVal (accessValEnv cuts L cid t p iters) M₀ with
              | none => rw [hv] at hgrdInt; cases hgrdInt
              | some v =>
                rw [hv] at hgrdInt; cases v with
                | int z =>
                  simp only [Option.some.injEq] at hgrdInt; subst hgrdInt
                  rw [← hcongr, hv]
                | _ => cases hgrdInt
            · rw [hfPath]; exact programPosCmp_refl_equiv 0 a.syncPath iters iters (fun _ => rfl)
            · rw [hfPath]; exact hposLe
        | cons fp1 frest2 =>
          rcases fp1 with ⟨fd1, ft1⟩
          cases fd1 with | zero => rw [hfi] at hfItersMatch; cases hfItersMatch | succ fd1' =>
          cases fd1' with | succ _ => rw [hfi] at hfItersMatch; cases hfItersMatch | zero =>
          cases frest2 with | cons _ _ => rw [hfi] at hfItersMatch; cases hfItersMatch | nil =>
          rw [hfi] at hfItersMatch hfItersNoCR
          cases hai : a.iters with
          | nil => rw [hai] at hfItersMatch; cases hfItersMatch
          | cons ap1 arest1 =>
            rcases ap1 with ⟨ad1, at1⟩
            cases ad1 with | zero => rw [hai] at hfItersMatch; cases hfItersMatch | succ ad1' =>
            cases ad1' with | succ _ => rw [hai] at hfItersMatch; cases hfItersMatch | zero =>
            cases arest1 with | nil => rw [hai] at hfItersMatch; cases hfItersMatch | cons ap0 arest0 =>
            rcases ap0 with ⟨ad0, at0⟩
            cases ad0 with | succ _ => rw [hai] at hfItersMatch; cases hfItersMatch | zero =>
            cases arest0 with | cons _ _ => rw [hai] at hfItersMatch; cases hfItersMatch | nil =>
            rw [hai] at hfItersMatch hmap hbd
            simp only [Bool.and_eq_true, symTermEq_iff] at hfItersMatch
            rcases hfItersMatch with ⟨hft0, hft1⟩
            cases iters with | nil => simp at hmap | cons q1 rq1 =>
            cases rq1 with | nil => simp at hmap | cons q0 rq0 =>
            cases rq0 with | cons _ _ => simp at hmap | nil =>
            rcases q1 with ⟨dq1, m⟩; rcases q0 with ⟨dq0, k⟩
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
            rcases hmap with ⟨rfl, rfl⟩
            have hEqLook : ∀ j, [(1, m), (0, k)].lookup j = [(0, k), (1, m)].lookup j := by
              intro j; cases j with | zero => rfl | succ j' => cases j' <;> rfl
            refine ⟨[(0, k), (1, m)], hfGrp, ⟨htLt, ?_, ?_⟩, Or.inr ⟨?_, hfOrd⟩, ?_⟩
            · refine ⟨by rw [hfi]; rfl, ?_⟩
              intro d trips val hmemF hmemI
              rw [hfi] at hmemF
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmemF hmemI
              rcases hmemF with ⟨rfl, htr⟩ | ⟨rfl, htr⟩
              · rw [htr]
                rcases hmemI with ⟨_, hvEq⟩ | ⟨hbad, _⟩
                · rw [hvEq]
                  obtain ⟨n, hn, hkn⟩ := hbd 0 at0 k (by simp) (by simp)
                  have hnoCR : hasCarriedOrReduce ft0 = false := by
                    have := List.all_eq_true.mp hfItersNoCR (0, ft0) (by simp); simpa using this
                  rw [← hft0, ← iterListEnv_swap_01] at hn
                  exact ⟨n, evalIntExt_imp_evalInt hnoCR hn, hkn⟩
                · omega
              · rw [htr]
                rcases hmemI with ⟨hbad, _⟩ | ⟨_, hvEq⟩
                · omega
                · rw [hvEq]
                  obtain ⟨n, hn, hmn⟩ := hbd 1 at1 m (by simp) (by simp)
                  have hnoCR : hasCarriedOrReduce ft1 = false := by
                    have := List.all_eq_true.mp hfItersNoCR (1, ft1) (by simp); simpa using this
                  rw [← hft1, ← iterListEnv_swap_01] at hn
                  exact ⟨n, evalIntExt_imp_evalInt hnoCR hn, hmn⟩
            · have hgrdInt := evalIntExt_imp_evalInt (by rw [← hfGrd]; exact hfNoCR) hgrdExt
              rw [← hfGrd] at hgrdInt
              unfold HoldsIn
              have hcongr := evalVal_noPart_congr (M₀ := M₀)
                (env₁ := accessValEnv cuts L cid t p [(1, m), (0, k)])
                (env₂ := iterListEnv (cutThreadEnv cuts L cid t) [(0, k), (1, m)]) hfNoCR hfNoPart
                (fun x hx => by
                  rw [iterListEnv_swap_01]
                  cases x with
                  | accessPart => exact absurd rfl hx
                  | iter d =>
                    simp only [accessValEnv, iterListEnv]
                    cases List.lookup d [(1, m), (0, k)] <;> simp [cutThreadEnv, withCutVal, threadEnv]
                  | _ => rfl)
              unfold evalInt at hgrdInt
              cases hv : f.guard.evalVal (accessValEnv cuts L cid t p [(1, m), (0, k)]) M₀ with
              | none => rw [hv] at hgrdInt; cases hgrdInt
              | some v =>
                rw [hv] at hgrdInt; cases v with
                | int z =>
                  simp only [Option.some.injEq] at hgrdInt; subst hgrdInt
                  rw [← hcongr, hv]
                | _ => cases hgrdInt
            · rw [hfPath]; exact programPosCmp_refl_equiv 0 a.syncPath [(1, m), (0, k)] [(0, k), (1, m)] hEqLook
            · rw [hfPath]
              rcases hposLe with hlt | heq
              · left; rw [← programPosCmp_left_equiv 0 a.syncPath tag_c.path [(1, m), (0, k)] [(0, k), (1, m)] tag_c.iters hEqLook]; exact hlt
              · right; rw [← programPosCmp_left_equiv 0 a.syncPath tag_c.path [(1, m), (0, k)] [(0, k), (1, m)] tag_c.iters hEqLook]; exact heq
  · rw [heng] at hengT; cases hengT
  · rw [heng] at hengT; cases hengT

/-- Non-vacuous intra-CTA shared-memory DRF over `ActiveSharedOccExt` (extended `evalIntExt` guards & trip counts). -/
theorem shared_drf_ext :
    ∀ i (hi : i < summary.sharedAccesses.length), ∀ j (hj : j < summary.sharedAccesses.length),
      ((summary.sharedAccesses[i]'hi).write = true ∨ (summary.sharedAccesses[j]'hj).write = true) →
      ∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : (memSpec (𝕜 := ℝ)).Sizes)
        (s : (memSpec (𝕜 := ℝ)).State sz) (inp : (memSpec (𝕜 := ℝ)).In sz) (cuts : CutVal) (cid : Dim3),
        FwdSafe L M₀ sz →
        summary.sync.LaunchFits (memSpec (𝕜 := ℝ)).block L → MemIntFits M₀ → (memSpec (𝕜 := ℝ)).Specialized L →
        (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s inp M₀ →
        summary.sync.CutValSatisfies L M₀ cuts →
        cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z →
        ∀ (t₁ p₁ : Nat) (it₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (it₂ : List (Nat × Nat)),
          ActiveSharedOccExt L cid M₀ cuts (summary.sharedAccesses[i]'hi) t₁ p₁ it₁ →
          ActiveSharedOccExt L cid M₀ cuts (summary.sharedAccesses[j]'hj) t₂ p₂ it₂ →
          (i, t₁, p₁, it₁) ≠ (j, t₂, p₂, it₂) →
          summary.SyncHbOrdered L cid M₀ cuts (summary.sharedAccesses[i]'hi) t₁ it₁ (summary.sharedAccesses[j]'hj) t₂ it₂ ∨
          ∀ addr₁ addr₂,
            evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₁ p₁ it₁) M₀ (summary.sharedAccesses[i]'hi).addr = some addr₁ →
            evalIntExt dSum.carriedFolds true (accessValEnv cuts L cid t₂ p₂ it₂) M₀ (summary.sharedAccesses[j]'hj).addr = some addr₂ →
            DisjointMod 4294967296 addr₁ (summary.sharedAccesses[i]'hi).bytes addr₂ (summary.sharedAccesses[j]'hj).bytes ∨
            BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁) (summary.sharedAccesses[i]'hi) addr₁
              (accessValEnv cuts L cid t₂ p₂ it₂) (summary.sharedAccesses[j]'hj) addr₂ := by
  intro i hi j hj hwr L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne
  obtain ⟨P, hbAll, htidAll⟩ := baseEnv_of_safe L M₀ sz s inp cuts cid hSafe hL hpre hcid
  have hT := taggedEq_of_base (M₀ := M₀) hbAll htidAll
  obtain ⟨c₁, hc₁⟩ := access_classified hi
  obtain ⟨c₂, hc₂⟩ := access_classified hj
  have r₁ := decodeOcc hbAll hT (List.getElem_mem hi) hc₁ hocc₁
  have r₂ := decodeOcc hbAll hT (List.getElem_mem hj) hc₂ hocc₂
  rcases pair_safe_roles hT hi hj hwr hne r₁ r₂ with hord | hdisj
  · left
    rcases hord with ⟨c, w, hDone, hStart, hBef⟩ | ⟨c, w, hDone, hStart, hBef⟩
    · exact Or.inl (Or.inr ⟨c, w, hDone, hStart, hBef, fun hAs _ =>
        hasProxyFenceBeforeEv_of_done (List.getElem_mem hi) hocc₁ hDone hAs⟩)
    · exact Or.inr (Or.inr ⟨c, w, hDone, hStart, hBef, fun hAs _ =>
        hasProxyFenceBeforeEv_of_done (List.getElem_mem hj) hocc₂ hDone hAs⟩)
  · exact Or.inr hdisj

private theorem activeSharedOcc_to_ext {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    {i : Nat} (hi : i < summary.sharedAccesses.length)
    {t p : Nat} {iters : List (Nat × Nat)}
    (hocc : summary.ActiveSharedOcc L cid M₀ cuts (summary.sharedAccesses[i]'hi) t p iters) :
    ActiveSharedOccExt L cid M₀ cuts (summary.sharedAccesses[i]'hi) t p iters := by
  obtain ⟨ht, hp, ⟨hmap, hbd⟩, hgrd⟩ := hocc
  have hnrAll := AccessChecks.thm_guards_noReduce
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnrAll
  have hnrT5 : hasReduce AccessChecks.termT5 = false := hnrAll.1.1
  have hnrT32 : hasReduce AccessChecks.termT32 = false := hnrAll.1.2
  have hnrG : hasReduce (summary.sharedAccesses[i]'hi).guard = false := by
    have h := List.all_eq_true.mp hnrAll.2 _ (List.getElem_mem hi)
    cases hhr : hasReduce (summary.sharedAccesses[i]'hi).guard <;> simp [hhr] at h ⊢
  have hncIter : ∀ s c' i' za zb, iterListEnv (cutThreadEnv cuts L cid t) iters (.carriedAt s c' i' za zb) = none :=
    fun _ _ _ _ _ => rfl
  have hncAcc : ∀ s c' i' za zb, accessValEnv cuts L cid t p iters (.carriedAt s c' i' za zb) = none :=
    fun _ _ _ _ _ => rfl
  refine ⟨ht, hp, ⟨hmap, ?_⟩, holdsIn_imp_evalIntExt hncAcc hnrG hgrd⟩
  intro d trips k hmemS hmemI
  obtain ⟨n, hn, hkn⟩ := hbd d trips k hmemS hmemI
  have hnrTr : hasReduce trips = false := by
    have h1 := List.all_eq_true.mp thm_iters_noReduce _ (List.getElem_mem hi)
    have h2 := List.all_eq_true.mp h1 (d, trips) hmemS
    cases hhr : hasReduce trips <;> simp [hhr] at h2 ⊢
  exact ⟨n, evalInt_imp_evalIntExt hncIter hnrTr hn, hkn⟩

/-- Standard proof-tracked intra-CTA shared-memory Data-Race-Freedom (`TrackedSharedDRF`). -/
theorem shared_drf :
    summary.TrackedSharedDRF (memSpec (𝕜 := ℝ)) params binding FwdSafe := by
  intro i hi j hj
  unfold DrfSummary.TrackedPairSafe
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  intro hwr L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne
  exact shared_drf_ext i hi j hj hwr L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
    t₁ p₁ it₁ t₂ p₂ it₂ (activeSharedOcc_to_ext hi hocc₁) (activeSharedOcc_to_ext hj hocc₂) hne

/-- Master kernel-instantiated Data-Race-Freedom & DRF-SC (`TrackedDRFUnder`) theorem. -/
theorem drf_holds :
    summary.TrackedDRFUnder (memSpec (𝕜 := ℝ)) params binding FwdSafe :=
  summary.trackedDRFUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

#print axioms cta_sync_deadlock_free
#print axioms shared_drf_ext
#print axioms shared_drf
#print axioms global_one_writer
#print axioms drf_holds

end FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF

import FA3.FlashAttnBwdSm90.sm90_0fb4469546.Internal.DRF.Summary
import FA3.FlashAttnBwdSm90.sm90_0fb4469546.Internal.DLF.Certificate
import FA3.FlashAttnBwdSm90.sm90_0fb4469546.Internal.DRF.Common
import FA3.FlashAttnBwdSm90.sm90_0fb4469546.Internal.DRF.Case_n1
import FA3.FlashAttnBwdSm90.sm90_0fb4469546.Internal.DRF.Case_n2
import FA3.FlashAttnBwdSm90.sm90_0fb4469546.Internal.DRF.Case_n3
import FA3.FlashAttnBwdSm90.sm90_0fb4469546.Internal.DRF.Case_even
import FA3.FlashAttnBwdSm90.sm90_0fb4469546.Internal.DRF.Case_odd

/-! Standalone, `ProofCore`-only Data-Race-Freedom & DRF-SC proof instantiating
this kernel's concrete `summary` (`sync`, `sharedAccesses`, `globalWrites`) via
genuine `SyncModel.Before` proof-tracking (`LoopDrf`, zero `Check`, zero SMT,
zero `sorryAx`, zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 2000000
set_option maxHeartbeats 64000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE

namespace FA_3.FlashAttnBwdSm90.«0fb4469546».DRF

theorem cta_sync_six_conditions :
    summary.sync.AllCtasConditionsHold (memSpec (𝕜 := ℝ)) params binding (fun L M₀ _ => (memSpec (𝕜 := ℝ)).pre L M₀) :=
  DlfSummary.allCtasConditionsHold_of_syncEq rfl rfl rfl rfl rfl rfl rfl FA_3.FlashAttnBwdSm90.«0fb4469546».DLF.dlf_six_conditions

theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun L M₀ _ => (memSpec (𝕜 := ℝ)).pre L M₀) :=
  DlfSummary.allCtasDeadlockFree_of_conditions cta_sync_six_conditions

private theorem wsa_and {α : Type} {o : Option α} {f g : α → Bool}
    (hf : withStaticAddrs o f = true) (hg : withStaticAddrs o g = true) :
    withStaticAddrs o (fun x => f x && g x) = true := by
  cases o with
  | none => cases hf
  | some x => simp only [withStaticAddrs] at hf hg ⊢; exact Bool.and_eq_true_iff.mpr ⟨hf, hg⟩

private theorem chkAllDrf :
    withStaticAddrs (buildStaticAddrsDag staticDag tmapVals summary.ntid staticSpecs) (fun staticAddrs =>
      checkLoopDrfCase summary { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1 } tmapVals [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)), (ld_nc_tGt0, .aff (Aff3.const 1)), (ld_nc_tLt81, .aff (Aff3.const 1)), (ld_nc_tLt161, .aff (Aff3.const 1)), (ld_nc_tN, .aff (Aff3.const 1))] shTop_n1 shLoop_n1 64 staticAddrs spec_n1 &&
      checkLoopDrfCase summary { xMax := 0, qMax := 1, nQ := 0, nC := 2, sumMax := 2 } tmapVals [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)), (ld_nc_tGt0, .aff (Aff3.const 1)), (ld_nc_tLt81, .aff (Aff3.const 0)), (ld_nc_tLt161, .aff (Aff3.const 1)), (ld_nc_tN, .aff (Aff3.const 2))] shTop_n2 shLoop_n2 64 staticAddrs spec_n2 &&
      checkLoopDrfCase summary { xMax := 0, qMax := 1, nQ := 0, nC := 3, sumMax := 3 } tmapVals [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)), (ld_nc_tGt0, .aff (Aff3.const 1)), (ld_nc_tLt81, .aff (Aff3.const 0)), (ld_nc_tLt161, .aff (Aff3.const 0)), (ld_nc_tN, .aff (Aff3.const 3))] shTop_n3 shLoop_n3 64 staticAddrs spec_n3 &&
      checkLoopDrfCase summary { xMax := 0, qMax := 209715, nQ := 2, nC := 2, sumMax := 419432 } tmapVals [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)), (ld_nc_tGt0, .aff (Aff3.const 1)), (ld_nc_tLt81, .aff (Aff3.const 0)), (ld_nc_tLt161, .aff (Aff3.const 0)), (ld_nc_tN, .aff ⟨0, 2, 0, 2⟩)] shTop_even shLoop_even 64 staticAddrs spec_even &&
      checkLoopDrfCase summary { xMax := 0, qMax := 209714, nQ := 2, nC := 3, sumMax := 419432 } tmapVals [(ld_nc_tNeg, .aff (Aff3.const 0)), (ld_nc_tAct, .aff (Aff3.const 1)), (ld_nc_tLt1, .aff (Aff3.const 0)), (ld_nc_tGt0, .aff (Aff3.const 1)), (ld_nc_tLt81, .aff (Aff3.const 0)), (ld_nc_tLt161, .aff (Aff3.const 0)), (ld_nc_tN, .aff ⟨0, 2, 0, 3⟩)] shTop_odd shLoop_odd 64 staticAddrs spec_odd) = true :=
  wsa_and (wsa_and (wsa_and (wsa_and (chkDrf_n1) chkDrf_n2) chkDrf_n3) chkDrf_even) chkDrf_odd

/-- Intra-CTA shared-memory Data-Race-Freedom via genuine `SyncModel.Before` chains (`LoopDrf`). -/
theorem shared_drf :
    summary.TrackedSharedDRF (memSpec (𝕜 := ℝ)) params binding (fun L M₀ _ => (memSpec (𝕜 := ℝ)).pre L M₀) := by
  apply DrfSummary.trackedSharedDRF_of_upper
  intro i hi j hj hij
  unfold DrfSummary.TrackedPairSafe
  cases ha₁ : summary.sharedAccesses[i]? with | none => trivial | some a₁ =>
  cases ha₂ : summary.sharedAccesses[j]? with | none => trivial | some a₂ =>
  intro hwr L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
  have ⟨hE, _, _, _, _, hW⟩ := cta_sync_six_conditions L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
  have htm := htmaps_of_checkTmapValsLaid (cid := cid) (cuts := cuts) hSafe.2.2.2.1 tmap_vals_laid
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90.FlashAttnBwdSm90_spec] at hpre
  have h20 := eval_of_getElem?_holds hpre.2 (k := 20) rfl
  have h31 := eval_of_getElem?_holds hpre.2 (k := 31) rfl
  have hParam0 := param_w32_bounds_of_holds (off := 0) hL.2.2.2.2.2 h20 h31 (by decide +kernel)
  exact nonCausalMagicDiv80_gt0_trackedSharedDRF_at htm (by have := hL.2.2.2.2.1; have := hcid.2.2; omega) hParam0 hE hW chkAllDrf
    i hi j hj hij a₁ a₂ ha₁ ha₂ hwr

private theorem global_writes_checked :
    DrfSummary.checkGlobalWritesUniformSpanBytes summary.structuralView = true := by decide +kernel

private theorem hbuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ (sz : (memSpec (𝕜 := 𝕜)).Sizes) layout,
      ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjoint layout.outputs = true := by
  intro sz layout hlay
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90.FlashAttnBwdSm90_spec] at sz hlay ⊢
  repeat split at hlay
  all_goals
    injection hlay with hlay_eq; subst hlay_eq
    repeat split
    all_goals rfl

/-- Inter-CTA & intra-CTA global `OneWriter` freedom across all `summary.globalWrites`. -/
theorem global_one_writer :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) (fun L M₀ _ => (memSpec (𝕜 := ℝ)).pre L M₀) := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout := by
    intro sz
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90.FlashAttnBwdSm90_spec]
    repeat split
    all_goals exact ⟨_, rfl⟩
  exact summary.globalOneWriter_of_uniformSpanBytes_distinctBuffers hlayout (hbuf_poly (𝕜 := ℝ)) global_writes_checked

/-- Master kernel-instantiated Data-Race-Freedom (`TrackedDRFUnder`) theorem. -/
theorem drf_holds :
    summary.TrackedDRFUnder (memSpec (𝕜 := ℝ)) params binding (fun L M₀ _ => (memSpec (𝕜 := ℝ)).pre L M₀) :=
  summary.trackedDRFUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

#print axioms cta_sync_deadlock_free
#print axioms shared_drf
#print axioms global_one_writer
#print axioms drf_holds

end FA_3.FlashAttnBwdSm90.«0fb4469546».DRF

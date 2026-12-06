import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Summary
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DLF.Certificate
import Reconstruct.DlfDrf.MbarSyncReplay
import Reconstruct.DlfDrf.PipeDrf2D
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_inact
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_n1
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_n2
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_n3
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_n4
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_n5
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_n6
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_m1
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_m2
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_m3
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_m4
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_m5
import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Case_m0

/-! Standalone, `ProofCore`-only Data-Race-Freedom & DRF-SC proof instantiating
this kernel's concrete `summary` (`sync`, `sharedAccesses`, `globalWrites`) via
genuine 2D `SyncModel.Before` proof-tracking (`PipeDrf2D`, zero `Check`, zero SMT,
zero `sorryAx`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open PtxSem.Symbolic.Reconstruct.DlfDrf.PipeDrf2D
open _ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC_

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.DRF

def tmapSpecs : List (Nat × Nat) := [(320, 512), (448, 1024), (64, 16384), (192, 32768)]
private def tmapVals : List (Nat × ℤ) := tmapSpecs.map (fun x => (x.1, Int.ofNat x.2))

theorem cta_sync_six_conditions :
    summary.sync.AllCtasConditionsHold (memSpec (𝕜 := ℝ)) params binding
      (fun L _ _ => DlfSummary.TmaBytesFit tmapSpecs L) :=
  DlfSummary.allCtasConditionsHold_of_syncEq rfl rfl rfl rfl rfl rfl rfl DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.DLF.dlf_six_conditions

theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding
      (fun L _ _ => DlfSummary.TmaBytesFit tmapSpecs L) :=
  DlfSummary.allCtasDeadlockFree_of_conditions cta_sync_six_conditions

/-- Intra-CTA shared-memory Data-Race-Freedom via genuine 2D `SyncModel.Before` chains (`PipeDrf2D`). -/
theorem shared_drf :
    summary.TrackedSharedDRF (memSpec (𝕜 := ℝ)) params binding
      (fun L _ _ => DlfSummary.TmaBytesFit tmapSpecs L) := by
  apply DrfSummary.trackedSharedDRF_of_upper
  intro i hi j hj hij
  unfold DrfSummary.TrackedPairSafe
  cases ha₁ : summary.sharedAccesses[i]? with | none => trivial | some a₁ =>
  cases ha₂ : summary.sharedAccesses[j]? with | none => trivial | some a₂ =>
  intro hwr L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
  have ⟨hE, _, _, _, _, hW⟩ := cta_sync_six_conditions L M₀ sz s inp cuts cid hSafe hL hM hSpec hpre hcuts hcid
  have htm := htmaps_of_tmaBytesFit (cid := cid) (cuts := cuts) hSafe
  exact dgSm100Magic148_periodic_drf2DFast (paramOff := 8) (shlAmt := 6) (P := 6) (minHead := 1) (qMax := 4836674)
    (by omega) (by omega) (by omega) (by norm_num) (Nat.lt_trans hcid.1 hL.2.2.1) htm hE hW
    chkInactNoneDrf chkDrf_inact chkSyncRules_inact
    (fun ⟨i, hi⟩ => match i with | 0 => specDrf_n1 | 1 => specDrf_n2 | 2 => specDrf_n3 | 3 => specDrf_n4 | 4 => specDrf_n5 | 5 => specDrf_n6 | _ + 6 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => shTopDrf_n1 | 1 => shTopDrf_n2 | 2 => shTopDrf_n3 | 3 => shTopDrf_n4 | 4 => shTopDrf_n5 | 5 => shTopDrf_n6 | _ + 6 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => shLoopDrf_n1 | 1 => shLoopDrf_n2 | 2 => shLoopDrf_n3 | 3 => shLoopDrf_n4 | 4 => shLoopDrf_n5 | 5 => shLoopDrf_n6 | _ + 6 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => chkDrf_n1 | 1 => chkDrf_n2 | 2 => chkDrf_n3 | 3 => chkDrf_n4 | 4 => chkDrf_n5 | 5 => chkDrf_n6 | _ + 6 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => chkSyncRules_n1 | 1 => chkSyncRules_n2 | 2 => chkSyncRules_n3 | 3 => chkSyncRules_n4 | 4 => chkSyncRules_n5 | 5 => chkSyncRules_n6 | _ + 6 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => specDrf_m1 | 1 => specDrf_m2 | 2 => specDrf_m3 | 3 => specDrf_m4 | 4 => specDrf_m5 | 5 => specDrf_m0 | _ + 6 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => shTopDrf_m1 | 1 => shTopDrf_m2 | 2 => shTopDrf_m3 | 3 => shTopDrf_m4 | 4 => shTopDrf_m5 | 5 => shTopDrf_m0 | _ + 6 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => shLoopDrf_m1 | 1 => shLoopDrf_m2 | 2 => shLoopDrf_m3 | 3 => shLoopDrf_m4 | 4 => shLoopDrf_m5 | 5 => shLoopDrf_m0 | _ + 6 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => chkDrf_m1 | 1 => chkDrf_m2 | 2 => chkDrf_m3 | 3 => chkDrf_m4 | 4 => chkDrf_m5 | 5 => chkDrf_m0 | _ + 6 => by omega)
    (fun ⟨i, hi⟩ => match i with | 0 => chkSyncRules_m1 | 1 => chkSyncRules_m2 | 2 => chkSyncRules_m3 | 3 => chkSyncRules_m4 | 4 => chkSyncRules_m5 | 5 => chkSyncRules_m0 | _ + 6 => by omega)
    i hi j hj hij a₁ a₂ ha₁ ha₂ hwr

private theorem global_writes_checked_fast :
    checkGlobalWritesUniformSpanBytesFast summary.structuralView = true := by native_decide

private theorem global_writes_checked :
    DrfSummary.checkGlobalWritesUniformSpanBytes summary.structuralView = true :=
  checkGlobalWritesUniformSpanBytes_of_fast global_writes_checked_fast

private theorem written_views_eq : (summary.globalWrites.map (·.elem.view)).eraseDups = [0] := by decide

private theorem hbuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ sz layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjointWithInputs (memSpec (𝕜 := 𝕜)).stateViews.outputs [0] layout.inputs layout.outputs = true := by
  intro sz layout hlay
  revert layout hlay
  try cases sz
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec]
  repeat split
  all_goals
    intro layout hlay
    try split at hlay
    all_goals cases hlay <;> ((repeat split); all_goals rfl)

/-- Inter-CTA & intra-CTA global `OneWriter` freedom across all `summary.globalWrites`. -/
theorem global_one_writer :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) (fun L _ _ => DlfSummary.TmaBytesFit tmapSpecs L) := by
  have hbuf : ∀ sz layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjointWithInputs (memSpec (𝕜 := ℝ)).stateViews.outputs
        (summary.globalWrites.map (·.elem.view)).eraseDups layout.inputs layout.outputs = true := by
    rw [written_views_eq]
    exact hbuf_poly (𝕜 := ℝ)
  exact globalOneWriter_of_uniformSpanBytes_writtenBuffers_pre hbuf global_writes_checked

/-- Master kernel-instantiated Data-Race-Freedom (`TrackedDRFUnder`) theorem. -/
theorem drf_holds :
    summary.TrackedDRFUnder (memSpec (𝕜 := ℝ)) params binding
      (fun L _ _ => DlfSummary.TmaBytesFit tmapSpecs L) :=
  summary.trackedDRFUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

#print axioms cta_sync_deadlock_free
#print axioms shared_drf
#print axioms global_one_writer
#print axioms drf_holds

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.DRF

import FA3.FlashAttnBwdSm90.e671f468a0.Internal.DRF.Summary
import FA3.FlashAttnBwdSm90.e671f468a0.Internal.DLF.Certificate
import FA3.FlashAttnBwdSm90.e671f468a0.Internal.DRF.Common
import Reconstruct.DlfDrf.TileModeDrf
import FA3.FlashAttnBwdSm90.e671f468a0.Internal.DRF.Case_inactive_neg
import FA3.FlashAttnBwdSm90.e671f468a0.Internal.DRF.Case_inactive_empty
import FA3.FlashAttnBwdSm90.e671f468a0.Internal.DRF.Case_n1
import FA3.FlashAttnBwdSm90.e671f468a0.Internal.DRF.Case_n2
import FA3.FlashAttnBwdSm90.e671f468a0.Internal.DRF.Case_n3
import FA3.FlashAttnBwdSm90.e671f468a0.Internal.DRF.Case_even
import FA3.FlashAttnBwdSm90.e671f468a0.Internal.DRF.Case_odd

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
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb1EEEEEEEEEvNT_6ParamsE

namespace FA_3.FlashAttnBwdSm90.«e671f468a0».DRF

theorem cta_sync_six_conditions :
    summary.sync.AllCtasConditionsHold (memSpec (𝕜 := ℝ)) params binding (fun L M₀ _ => (memSpec (𝕜 := ℝ)).pre L M₀) :=
  DlfSummary.allCtasConditionsHold_of_syncEq rfl rfl rfl rfl rfl rfl rfl FA_3.FlashAttnBwdSm90.«e671f468a0».DLF.dlf_six_conditions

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
      checkLoopDrfCase summary { xMax := 0, qMax := 1, sumMax := 0 } tmapVals [(lt7, .aff (Aff3.const 1)), (.app1 .pnot (lt7), .aff (Aff3.const 0)), (.app2 (.setp .le { basic := .s, width := .w32 }) (lt10) (lt15), .anyInt), (lt10, .anyInt), (lt15, .anyInt)] shTop_inactive_neg shLoop_inactive_neg 64 staticAddrs spec_inactive_neg &&
      checkLoopDrfCase summary { xMax := 0, qMax := 1, sumMax := 0 } tmapVals [(lt7, .aff (Aff3.const 0)), (.app1 .pnot (lt7), .aff (Aff3.const 1)), (.app2 (.setp .le { basic := .s, width := .w32 }) (lt10) (lt15), .aff (Aff3.const 1)), (lt10, .anyInt), (lt15, .anyInt)] shTop_inactive_empty shLoop_inactive_empty 64 staticAddrs spec_inactive_empty &&
      checkLoopDrfCase summary { xMax := 33554431, qMax := 1, nQ := 0, nC := 1, sumMax := 33554432 } tmapVals [(lt7, .aff (Aff3.const 0)), (.app1 .pnot (lt7), .aff (Aff3.const 1)), (lt15, .aff ⟨1, 0, 0, 0⟩), (lt10, .aff ⟨1, 0, 0, 1⟩)] shTop_n1 shLoop_n1 64 staticAddrs spec_n1 &&
      checkLoopDrfCase summary { xMax := 33554430, qMax := 1, nQ := 0, nC := 2, sumMax := 33554432 } tmapVals [(lt7, .aff (Aff3.const 0)), (.app1 .pnot (lt7), .aff (Aff3.const 1)), (lt15, .aff ⟨1, 0, 0, 0⟩), (lt10, .aff ⟨1, 0, 0, 2⟩)] shTop_n2 shLoop_n2 64 staticAddrs spec_n2 &&
      checkLoopDrfCase summary { xMax := 33554429, qMax := 1, nQ := 0, nC := 3, sumMax := 33554432 } tmapVals [(lt7, .aff (Aff3.const 0)), (.app1 .pnot (lt7), .aff (Aff3.const 1)), (lt15, .aff ⟨1, 0, 0, 0⟩), (lt10, .aff ⟨1, 0, 0, 3⟩)] shTop_n3 shLoop_n3 64 staticAddrs spec_n3 &&
      checkLoopDrfCase summary { xMax := 33554432, qMax := 16777215, nQ := 2, nC := 2, sumMax := 33554432 } tmapVals [(lt7, .aff (Aff3.const 0)), (.app1 .pnot (lt7), .aff (Aff3.const 1)), (lt15, .aff ⟨1, 0, 0, 0⟩), (lt10, .aff ⟨1, 2, 0, 2⟩)] shTop_even shLoop_even 64 staticAddrs spec_even &&
      checkLoopDrfCase summary { xMax := 33554432, qMax := 16777214, nQ := 2, nC := 3, sumMax := 33554432 } tmapVals [(lt7, .aff (Aff3.const 0)), (.app1 .pnot (lt7), .aff (Aff3.const 1)), (lt15, .aff ⟨1, 0, 0, 0⟩), (lt10, .aff ⟨1, 2, 0, 3⟩)] shTop_odd shLoop_odd 64 staticAddrs spec_odd) = true :=
  wsa_and (wsa_and (wsa_and (wsa_and (wsa_and (wsa_and (chkDrf_inactive_neg) chkDrf_inactive_empty) chkDrf_n1) chkDrf_n2) chkDrf_n3) chkDrf_even) chkDrf_odd

private def paramOffs : List (Nat × Width) := [(1720, PtxSem.Semantics.Width.w32), (1732, PtxSem.Semantics.Width.w32), (1744, PtxSem.Semantics.Width.w32), (1748, PtxSem.Semantics.Width.w32), (1752, PtxSem.Semantics.Width.w32), (1768, PtxSem.Semantics.Width.w32), (1736, PtxSem.Semantics.Width.w32), (1740, PtxSem.Semantics.Width.w32), (1756, PtxSem.Semantics.Width.w32), (1760, PtxSem.Semantics.Width.w32), (1764, PtxSem.Semantics.Width.w32), (1724, PtxSem.Semantics.Width.w32), (1728, PtxSem.Semantics.Width.w32), (0, PtxSem.Semantics.Width.w32), (1708, PtxSem.Semantics.Width.w32), (16, PtxSem.Semantics.Width.w32), (972, PtxSem.Semantics.Width.w32)]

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
  have h23 := eval_of_getElem?_holds hpre.2 (k := 23) rfl
  have h43 := eval_of_getElem?_holds hpre.2 (k := 43) rfl
  have h44 := eval_of_getElem?_holds hpre.2 (k := 44) rfl
  have hEvalHolds := fun {e1 e2 e3 e4}
      (h1 : ∃ v, Spec.Lowering.eval binding params L M₀ e1 = some v ∧ v ≠ .int 0)
      (h2 : ∃ v, Spec.Lowering.eval binding params L M₀ e2 = some v ∧ v ≠ .int 0)
      (h3 : ∃ v, Spec.Lowering.eval binding params L M₀ e3 = some v ∧ v ≠ .int 0)
      (h4 : ∃ v, Spec.Lowering.eval binding params L M₀ e4 = some v ∧ v ≠ .int 0) =>
    show ∀ e ∈ [e1, e2, e3, e4], ∃ v, Spec.Lowering.eval binding params L M₀ e = some v ∧ v ≠ .int 0 from by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
  have hParams : ∀ p ∈ paramOffs, ∃ z, MemRead.load L.param p.1 p.2 = some (.int z) :=
    paramsLoaded_of_holdsExprs (hEvalHolds h20 h23 h43 h44) (by decide +kernel)
  have ⟨zNegA, hzNegA⟩ := evalInt_of_isTotalExpr (cid := cid) (M₀ := M₀) (cuts := cuts) hL.1 hParams (lt6) (by decide +kernel)
  have hNeg := evalInt_setp_bit (cmp := .lt) (ty := { basic := .s, width := .w32 }) (b := SymTerm.const 0) (zb := 0) hzNegA rfl
  have ⟨zHiA, hzHiA, hHiA0, hHiA1⟩ := evalInt_of_isW32BoundedExpr (cid := cid) (M₀ := M₀) (cuts := cuts) hL.1 hL.2.2.2.2.2 (Nat.lt_trans hcid.1 hL.2.2.1) (Nat.lt_trans hcid.2.1 hL.2.2.2.1) (Nat.lt_trans hcid.2.2 hL.2.2.2.2.1) hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2.1 (by simp [memSpec, MemSpec.of]) (by simp [memSpec, MemSpec.of]) (by simp [memSpec, MemSpec.of]) hParams (lt9) (by decide +kernel)
  have hHi := evalInt_shr_s32_6_bounds hzHiA hHiA0 hHiA1
  have ⟨zLoA, hzLoA, hLoA0, hLoA1⟩ := evalInt_of_isW32BoundedExpr (cid := cid) (M₀ := M₀) (cuts := cuts) hL.1 hL.2.2.2.2.2 (Nat.lt_trans hcid.1 hL.2.2.1) (Nat.lt_trans hcid.2.1 hL.2.2.2.1) (Nat.lt_trans hcid.2.2 hL.2.2.2.2.1) hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2.1 (by simp [memSpec, MemSpec.of]) (by simp [memSpec, MemSpec.of]) (by simp [memSpec, MemSpec.of]) hParams (lt14) (by decide +kernel)
  have ⟨zLoSh, hzLoSh, _, _, hLoShLo, hLoShHi⟩ := evalInt_shr_s32_6_bounds hzLoA hLoA0 hLoA1
  have hLo := evalInt_max_s32_zero_bounds hzLoSh hLoShLo hLoShHi
  exact causalMaxShr_trackedSharedDRF_at htm hNeg hHi hLo hE hW chkAllDrf
    i hi j hj hij a₁ a₂ ha₁ ha₂ hwr

private def tileModeSpecs : List TileModeDrf.TileModeSpec := [
  { view := 1, coord := 1, tileShift := 7, modePred := lt17, tileBase := lt12, numParam := 1708, innerTerm := lt11, tidLo := 128, tidHi := 384, spanA := 4, bytesA := 8, spanB := 1, bytesB := 2 },
  { view := 2, coord := 1, tileShift := 7, modePred := lt17, tileBase := lt12, numParam := 1708, innerTerm := lt11, tidLo := 128, tidHi := 384, spanA := 4, bytesA := 8, spanB := 1, bytesB := 2 }
]

private theorem global_writes_checked :
    TileModeDrf.checkGlobalWritesTileModeDisjoint summary.structuralView tileModeSpecs = true := by decide +kernel

private theorem hbuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ (sz : (memSpec (𝕜 := 𝕜)).Sizes) layout,
      ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      TileModeDrf.outputsBuffersDisjointWithNoBufViews binding (tileModeSpecs.map TileModeDrf.TileModeSpec.view) layout.outputs = true := by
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
  exact TileModeDrf.globalOneWriter_of_tileModeDisjoint_distinctBuffers hlayout (hbuf_poly (𝕜 := ℝ)) global_writes_checked

/-- Master kernel-instantiated Data-Race-Freedom (`TrackedDRFUnder`) theorem. -/
theorem drf_holds :
    summary.TrackedDRFUnder (memSpec (𝕜 := ℝ)) params binding (fun L M₀ _ => (memSpec (𝕜 := ℝ)).pre L M₀) :=
  summary.trackedDRFUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

#print axioms cta_sync_deadlock_free
#print axioms shared_drf
#print axioms global_one_writer
#print axioms drf_holds

end FA_3.FlashAttnBwdSm90.«e671f468a0».DRF

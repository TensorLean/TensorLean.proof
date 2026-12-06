import FA4.FlashAttentionForwardSm90.sm90_19ccf74341.Internal.DRF.Summary
import FA4.FlashAttentionForwardSm90.sm90_19ccf74341.Internal.DLF.Certificate
import Reconstruct.DlfDrf.ProofTrack

/-! Standalone, `ProofCore`-only Data-Race-Freedom & DRF-SC proof for Hopper
`FlashAttentionForwardSm90` (sm90, `19ccf74341`), instantiating `summary`
(`sync`, `sharedAccesses`, `globalWrites`, `cutFacts`) and
`PTXGraph.spokernel_ptx_drf_sc_end_to_end` across all valid Hopper launches
satisfying `DLF.SafeTmaLaunch`
(zero `Check`, zero `HB`, zero `DRF`, zero SMT, zero `sorryAx`, zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf DlfSummary
open kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm.«19ccf74341».DRF

/-! ## 1. CTA Synchronization Deadlock-Freedom (via `DLF.dlf_all_ctas`) -/

section SyncEq

private theorem ht0 : DRF.t0 = DLF.t0 := rfl
private theorem ht1 : DRF.t1 = DLF.t1 := rfl
private theorem ht2 : DRF.t2 = DLF.t2 := rfl
private theorem ht3 : DRF.t3 = DLF.t3 := rfl
private theorem ht4 : DRF.t4 = DLF.t4 := rfl
private theorem ht5 : DRF.t5 = DLF.t5 := rfl
private theorem ht6 : DRF.t6 = DLF.t6 := rfl
private theorem ht7 : DRF.t7 = DLF.t7 := rfl
private theorem ht8 : DRF.t8 = DLF.t8 := rfl
private theorem ht9 : DRF.t9 = DLF.t9 := rfl
private theorem ht10 : DRF.t10 = DLF.t10 := rfl
private theorem ht11 : DRF.t11 = DLF.t11 := rfl
private theorem ht13 : DRF.t13 = DLF.t12 := by unfold DRF.t13 DRF.t12 DLF.t12; rw [ht10, ht11]
private theorem ht14 : DRF.t14 = DLF.t13 := by unfold DRF.t14 DLF.t13; rw [ht13]
private theorem ht15 : DRF.t15 = DLF.t14 := by unfold DRF.t15 DLF.t14; rw [ht14]
private theorem ht16 : DRF.t16 = DLF.t15 := rfl
private theorem ht17 : DRF.t17 = DLF.t16 := by unfold DRF.t17 DLF.t16; rw [ht16]
private theorem ht18 : DRF.t18 = DLF.t17 := by unfold DRF.t18 DLF.t17; rw [ht11]
private theorem ht19 : DRF.t19 = DLF.t18 := by unfold DRF.t19 DLF.t18; rw [ht17, ht18]
private theorem ht20 : DRF.t20 = DLF.t19 := by unfold DRF.t20 DLF.t19; rw [ht14]
private theorem ht21 : DRF.t21 = DLF.t20 := rfl
private theorem ht22 : DRF.t22 = DLF.t21 := by unfold DRF.t22 DLF.t21; rw [ht13]
private theorem ht23 : DRF.t23 = DLF.t22 := rfl
private theorem ht24 : DRF.t24 = DLF.t23 := by unfold DRF.t24 DLF.t23; rw [ht23]
private theorem ht25 : DRF.t25 = DLF.t24 := by unfold DRF.t25 DLF.t24; rw [ht23]
private theorem ht26 : DRF.t26 = DLF.t25 := rfl
private theorem ht27 : DRF.t27 = DLF.t26 := by unfold DRF.t27 DLF.t26; rw [ht7]
private theorem ht28 : DRF.t28 = DLF.t27 := by unfold DRF.t28 DLF.t27; rw [ht4, ht26, ht27]
private theorem ht29 : DRF.t29 = DLF.t28 := by unfold DRF.t29 DLF.t28; rw [ht21, ht28]
private theorem ht30 : DRF.t30 = DLF.t29 := by unfold DRF.t30 DLF.t29; rw [ht13]
private theorem ht31 : DRF.t31 = DLF.t30 := by unfold DRF.t31 DLF.t30; rw [ht30]
private theorem ht32 : DRF.t32 = DLF.t31 := by unfold DRF.t32 DLF.t31; rw [ht30]
private theorem ht33 : DRF.t33 = DLF.t32 := by unfold DRF.t33 DLF.t32; rw [ht28, ht29]
private theorem ht34 : DRF.t34 = DLF.t33 := by unfold DRF.t34 DLF.t33; rw [ht9]
private theorem ht35 : DRF.t35 = DLF.t34 := by unfold DRF.t35 DLF.t34; rw [ht34]
private theorem ht36 : DRF.t36 = DLF.t35 := by unfold DRF.t36 DLF.t35; rw [ht35]
private theorem ht37 : DRF.t37 = DLF.t36 := by unfold DRF.t37 DLF.t36; rw [ht35]
private theorem ht38 : DRF.t38 = DLF.t37 := by unfold DRF.t38 DLF.t37; rw [ht28, ht33]
private theorem ht39 : DRF.t39 = DLF.t38 := by unfold DRF.t39 DLF.t38; rw [ht34]
private theorem ht40 : DRF.t40 = DLF.t39 := by unfold DRF.t40 DLF.t39; rw [ht28, ht38]
private theorem ht41 : DRF.t41 = DLF.t40 := by unfold DRF.t41 DLF.t40; rw [ht34]
private theorem ht42 : DRF.t42 = DLF.t41 := by unfold DRF.t42 DLF.t41; rw [ht41]
private theorem ht43 : DRF.t43 = DLF.t42 := by unfold DRF.t43 DLF.t42; rw [ht41]
private theorem ht44 : DRF.t44 = DLF.t43 := by unfold DRF.t44 DLF.t43; rw [ht28, ht40]
private theorem ht45 : DRF.t45 = DLF.t44 := by unfold DRF.t45 DLF.t44; rw [ht7]
private theorem ht46 : DRF.t46 = DLF.t45 := by unfold DRF.t46 DLF.t45; rw [ht45]
private theorem ht47 : DRF.t47 = DLF.t46 := by unfold DRF.t47 DLF.t46; rw [ht46]
private theorem ht48 : DRF.t48 = DLF.t47 := by unfold DRF.t48 DLF.t47; rw [ht46, ht47]
private theorem ht49 : DRF.t49 = DLF.t48 := by unfold DRF.t49 DLF.t48; rw [ht3, ht48]
private theorem ht50 : DRF.t50 = DLF.t49 := by unfold DRF.t50 DLF.t49; rw [ht49]
private theorem ht51 : DRF.t51 = DLF.t50 := by unfold DRF.t51 DLF.t50; rw [ht50]
private theorem ht52 : DRF.t52 = DLF.t51 := by unfold DRF.t52 DLF.t51; rw [ht45]
private theorem ht53 : DRF.t53 = DLF.t52 := by unfold DRF.t53 DLF.t52; rw [ht47]
private theorem ht54 : DRF.t54 = DLF.t53 := by unfold DRF.t54 DLF.t53; rw [ht3, ht52, ht53]
private theorem ht55 : DRF.t55 = DLF.t54 := by unfold DRF.t55 DLF.t54; rw [ht50]
private theorem ht56 : DRF.t56 = DLF.t55 := by unfold DRF.t56 DLF.t55; rw [ht7]
private theorem ht57 : DRF.t57 = DLF.t56 := by unfold DRF.t57 DLF.t56; rw [ht7, ht56]
private theorem ht58 : DRF.t58 = DLF.t57 := by unfold DRF.t58 DLF.t57; rw [ht4, ht57]
private theorem ht59 : DRF.t59 = DLF.t58 := by unfold DRF.t59 DLF.t58; rw [ht58]
private theorem ht60 : DRF.t60 = DLF.t59 := by unfold DRF.t60 DLF.t59; rw [ht7]
private theorem ht61 : DRF.t61 = DLF.t60 := by unfold DRF.t61 DLF.t60; rw [ht7, ht60]
private theorem ht62 : DRF.t62 = DLF.t61 := by unfold DRF.t62 DLF.t61; rw [ht4, ht61]
private theorem ht63 : DRF.t63 = DLF.t62 := by unfold DRF.t63 DLF.t62; rw [ht4, ht60]
private theorem ht64 : DRF.t64 = DLF.t63 := by unfold DRF.t64 DLF.t63; rw [ht58]
private theorem ht65 : DRF.t65 = DLF.t64 := by unfold DRF.t65 DLF.t64; rw [ht58]
private theorem ht66 : DRF.t66 = DLF.t65 := by unfold DRF.t66 DLF.t65; rw [ht49]
private theorem ht67 : DRF.t67 = DLF.t66 := by unfold DRF.t67 DLF.t66; rw [ht66]
private theorem ht68 : DRF.t68 = DLF.t67 := by unfold DRF.t68 DLF.t67; rw [ht66, ht67]
private theorem ht69 : DRF.t69 = DLF.t68 := by unfold DRF.t69 DLF.t68; rw [ht68]
private theorem ht70 : DRF.t70 = DLF.t69 := by unfold DRF.t70 DLF.t69; rw [ht69]
private theorem ht71 : DRF.t71 = DLF.t70 := by unfold DRF.t71 DLF.t70; rw [ht54, ht67]
private theorem ht72 : DRF.t72 = DLF.t71 := by unfold DRF.t72 DLF.t71; rw [ht69]
private theorem ht73 : DRF.t73 = DLF.t72 := by unfold DRF.t73 DLF.t72; rw [ht68]
private theorem ht74 : DRF.t74 = DLF.t73 := by unfold DRF.t74 DLF.t73; rw [ht73]
private theorem ht75 : DRF.t75 = DLF.t74 := by unfold DRF.t75 DLF.t74; rw [ht73, ht74]
private theorem ht76 : DRF.t76 = DLF.t75 := by unfold DRF.t76 DLF.t75; rw [ht75]
private theorem ht77 : DRF.t77 = DLF.t76 := by unfold DRF.t77 DLF.t76; rw [ht71, ht74]
private theorem ht78 : DRF.t78 = DLF.t77 := by unfold DRF.t78 DLF.t77; rw [ht75]
private theorem ht79 : DRF.t79 = DLF.t78 := by unfold DRF.t79 DLF.t78; rw [ht2]
private theorem ht80 : DRF.t80 = DLF.t79 := by unfold DRF.t80 DLF.t79; rw [ht79]
private theorem ht81 : DRF.t81 = DLF.t80 := by unfold DRF.t81 DLF.t80; rw [ht16, ht18]
private theorem ht82 : DRF.t82 = DLF.t81 := rfl
private theorem ht83 : DRF.t83 = DLF.t82 := by unfold DRF.t83 DLF.t82; rw [ht82]
private theorem ht84 : DRF.t84 = DLF.t83 := by unfold DRF.t84 DLF.t83; rw [ht83]
private theorem ht85 : DRF.t85 = DLF.t84 := by unfold DRF.t85 DLF.t84; rw [ht84]
private theorem ht86 : DRF.t86 = DLF.t85 := by unfold DRF.t86 DLF.t85; rw [ht26, ht27, ht80]
private theorem ht87 : DRF.t87 = DLF.t86 := by unfold DRF.t87 DLF.t86; rw [ht85, ht86]
private theorem ht88 : DRF.t88 = DLF.t87 := by unfold DRF.t88 DLF.t87; rw [ht86, ht87]
private theorem ht89 : DRF.t89 = DLF.t88 := by unfold DRF.t89 DLF.t88; rw [ht86, ht88]
private theorem ht90 : DRF.t90 = DLF.t89 := by unfold DRF.t90 DLF.t89; rw [ht86, ht89]
private theorem ht91 : DRF.t91 = DLF.t90 := by unfold DRF.t91 DLF.t90; rw [ht86, ht90]
private theorem ht92 : DRF.t92 = DLF.t91 := by unfold DRF.t92 DLF.t91; rw [ht86, ht91]
private theorem ht93 : DRF.t93 = DLF.t92 := by unfold DRF.t93 DLF.t92; rw [ht86, ht92]
private theorem ht94 : DRF.t94 = DLF.t93 := by unfold DRF.t94 DLF.t93; rw [ht86, ht93]
private theorem ht95 : DRF.t95 = DLF.t94 := by unfold DRF.t95 DLF.t94; rw [ht86, ht94]
private theorem ht96 : DRF.t96 = DLF.t95 := by unfold DRF.t96 DLF.t95; rw [ht86, ht95]
private theorem ht97 : DRF.t97 = DLF.t96 := by unfold DRF.t97 DLF.t96; rw [ht86, ht96]
private theorem ht98 : DRF.t98 = DLF.t97 := by unfold DRF.t98 DLF.t97; rw [ht86, ht97]
private theorem ht99 : DRF.t99 = DLF.t98 := by unfold DRF.t99 DLF.t98; rw [ht86, ht98]
private theorem ht100 : DRF.t100 = DLF.t99 := by unfold DRF.t100 DLF.t99; rw [ht86, ht99]
private theorem ht101 : DRF.t101 = DLF.t100 := by unfold DRF.t101 DLF.t100; rw [ht86, ht100]
private theorem ht102 : DRF.t102 = DLF.t101 := by unfold DRF.t102 DLF.t101; rw [ht86, ht101]
private theorem ht103 : DRF.t103 = DLF.t102 := by unfold DRF.t103 DLF.t102; rw [ht86, ht102]
private theorem ht104 : DRF.t104 = DLF.t103 := by unfold DRF.t104 DLF.t103; rw [ht86, ht103]
private theorem ht105 : DRF.t105 = DLF.t104 := by unfold DRF.t105 DLF.t104; rw [ht13]
private theorem ht106 : DRF.t106 = DLF.t105 := by unfold DRF.t106 DLF.t105; rw [ht105]
private theorem ht107 : DRF.t107 = DLF.t106 := by unfold DRF.t107 DLF.t106; rw [ht105]
private theorem ht108 : DRF.t108 = DLF.t107 := rfl
private theorem ht109 : DRF.t109 = DLF.t108 := by unfold DRF.t109 DLF.t108; rw [ht86, ht108]
private theorem ht110 : DRF.t110 = DLF.t109 := by unfold DRF.t110 DLF.t109; rw [ht86, ht109]
private theorem ht111 : DRF.t111 = DLF.t110 := by unfold DRF.t111 DLF.t110; rw [ht86, ht110]
private theorem ht112 : DRF.t112 = DLF.t111 := by unfold DRF.t112 DLF.t111; rw [ht86, ht104]
private theorem ht113 : DRF.t113 = DLF.t112 := by unfold DRF.t113 DLF.t112; rw [ht34]
private theorem ht114 : DRF.t114 = DLF.t113 := by unfold DRF.t114 DLF.t113; rw [ht113]
private theorem ht115 : DRF.t115 = DLF.t114 := by unfold DRF.t115 DLF.t114; rw [ht113]
private theorem ht117 : DRF.t117 = DLF.t115 := by unfold DRF.t117 DRF.t116 DLF.t115; rw [ht48, ht79]
private theorem ht118 : DRF.t118 = DLF.t116 := by unfold DRF.t118 DLF.t116; rw [ht117]
private theorem ht119 : DRF.t119 = DLF.t117 := by unfold DRF.t119 DLF.t117; rw [ht52, ht53, ht79]
private theorem ht120 : DRF.t120 = DLF.t118 := by unfold DRF.t120 DLF.t118; rw [ht117]
private theorem ht121 : DRF.t121 = DLF.t119 := by unfold DRF.t121 DLF.t119; rw [ht7, ht57]
private theorem ht122 : DRF.t122 = DLF.t120 := by unfold DRF.t122 DLF.t120; rw [ht7, ht80, ht121]
private theorem ht123 : DRF.t123 = DLF.t121 := by unfold DRF.t123 DLF.t121; rw [ht122]
private theorem ht124 : DRF.t124 = DLF.t122 := by unfold DRF.t124 DLF.t122; rw [ht122]
private theorem ht125 : DRF.t125 = DLF.t123 := by unfold DRF.t125 DLF.t123; rw [ht122]
private theorem ht126 : DRF.t126 = DLF.t124 := by unfold DRF.t126 DLF.t124; rw [ht122]
private theorem ht127 : DRF.t127 = DLF.t125 := by unfold DRF.t127 DLF.t125; rw [ht122]
private theorem ht128 : DRF.t128 = DLF.t126 := by unfold DRF.t128 DLF.t126; rw [ht122]
private theorem ht129 : DRF.t129 = DLF.t127 := by unfold DRF.t129 DLF.t127; rw [ht122]
private theorem ht130 : DRF.t130 = DLF.t128 := by unfold DRF.t130 DLF.t128; rw [ht122]
private theorem ht131 : DRF.t131 = DLF.t129 := by unfold DRF.t131 DLF.t129; rw [ht122]
private theorem ht132 : DRF.t132 = DLF.t130 := by unfold DRF.t132 DLF.t130; rw [ht122]
private theorem ht133 : DRF.t133 = DLF.t131 := by unfold DRF.t133 DLF.t131; rw [ht61, ht80]
private theorem ht134 : DRF.t134 = DLF.t132 := by unfold DRF.t134 DLF.t132; rw [ht60, ht80]
private theorem ht135 : DRF.t135 = DLF.t133 := by unfold DRF.t135 DLF.t133; rw [ht56, ht80]
private theorem ht136 : DRF.t136 = DLF.t134 := by unfold DRF.t136 DLF.t134; rw [ht135]
private theorem ht137 : DRF.t137 = DLF.t135 := by unfold DRF.t137 DLF.t135; rw [ht135]
private theorem ht138 : DRF.t138 = DLF.t136 := by unfold DRF.t138 DLF.t136; rw [ht135]
private theorem ht139 : DRF.t139 = DLF.t137 := by unfold DRF.t139 DLF.t137; rw [ht135]
private theorem ht140 : DRF.t140 = DLF.t138 := rfl
private theorem ht141 : DRF.t141 = DLF.t139 := by unfold DRF.t141 DLF.t139; rw [ht7, ht80]
private theorem ht142 : DRF.t142 = DLF.t140 := by unfold DRF.t142 DLF.t140; rw [ht122]
private theorem ht143 : DRF.t143 = DLF.t141 := by unfold DRF.t143 DLF.t141; rw [ht135]

private theorem sync_eq : DRF.summary.sync = DLF.summary := by
  unfold DRF.summary DLF.summary
  dsimp only
  simp only [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht13, ht14, ht15, ht16, ht17, ht18, ht19, ht20, ht21, ht22, ht23, ht24, ht25, ht26, ht27, ht28, ht29, ht30, ht31, ht32, ht33, ht34, ht35, ht36, ht37, ht38, ht39, ht40, ht41, ht42, ht43, ht44, ht45, ht46, ht47, ht48, ht49, ht50, ht51, ht52, ht53, ht54, ht55, ht56, ht57, ht58, ht59, ht60, ht61, ht62, ht63, ht64, ht65, ht66, ht67, ht68, ht69, ht70, ht71, ht72, ht73, ht74, ht75, ht76, ht77, ht78, ht79, ht80, ht81, ht82, ht83, ht84, ht85, ht86, ht87, ht88, ht89, ht90, ht91, ht92, ht93, ht94, ht95, ht96, ht97, ht98, ht99, ht100, ht101, ht102, ht103, ht104, ht105, ht106, ht107, ht108, ht109, ht110, ht111, ht112, ht113, ht114, ht115, ht117, ht118, ht119, ht120, ht121, ht122, ht123, ht124, ht125, ht126, ht127, ht128, ht129, ht130, ht131, ht132, ht133, ht134, ht135, ht136, ht137, ht138, ht139, ht140, ht141, ht142, ht143]

end SyncEq

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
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
    CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_sm90.FlashAttentionForwardSm90_spec,
    Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer] at sz hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq
  rfl

/-- Inter-CTA & intra-CTA global `OneWriter` freedom across all `summary.globalWrites`. -/
theorem global_one_writer :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) DLF.SafeTmaLaunch := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout := by
    intro sz
    dsimp only [memSpec, MemSpec.of,
      CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_sm90.FlashAttentionForwardSm90_spec,
      Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer]
    exact ⟨_, rfl⟩
  exact summary.globalOneWriter_of_uniformSpanBytes_distinctBuffers hlayout (hbuf_poly (𝕜 := ℝ)) global_writes_checked

/-! ## 3. Term Evaluation, Thread Guards, Addresses, & `sO` Swizzle Injectivity -/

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
    | some v =>
      cases v with
      | int x => simp [hv] at h; subst h; rfl
      | num _ _ => simp [hv] at h
      | pair _ _ => simp [hv] at h

private theorem evalInt_app1 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {f : Fn1} {a : SymTerm}
    {za z : ℤ} (ha : evalInt env M₀ a = some za) (hf : Fn1.evalVal M₀ f (.int za) = some (.int z)) :
    evalInt env M₀ (.app1 f a) = some z := by
  unfold evalInt at ha ⊢
  cases h : SymTerm.evalVal env M₀ a with
  | none => rw [h] at ha; cases ha
  | some v =>
    cases v with
    | int x =>
      rw [h] at ha; simp only [Option.some.injEq] at ha; subst ha
      simp [SymTerm.evalVal, h, hf]
    | num _ _ => rw [h] at ha; cases ha
    | pair _ _ => rw [h] at ha; cases ha

private theorem evalInt_app2 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {f : Fn2} {a b : SymTerm}
    {za zb z : ℤ} (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hf : f.evalVal env M₀ (.int za) (.int zb) = some (.int z)) :
    evalInt env M₀ (.app2 f a b) = some z := by
  unfold evalInt at ha hb ⊢
  cases h1 : SymTerm.evalVal env M₀ a with
  | none => rw [h1] at ha; cases ha
  | some v1 =>
    cases v1 with
    | int x =>
      rw [h1] at ha; simp only [Option.some.injEq] at ha; subst ha
      cases h2 : SymTerm.evalVal env M₀ b with
      | none => rw [h2] at hb; cases hb
      | some v2 =>
        cases v2 with
        | int y =>
          rw [h2] at hb; simp only [Option.some.injEq] at hb; subst hb
          simp [SymTerm.evalVal, h1, h2, hf]
        | num _ _ => rw [h2] at hb; cases hb
        | pair _ _ => rw [h2] at hb; cases hb
    | num _ _ => rw [h1] at ha; cases ha
    | pair _ _ => rw [h1] at ha; cases ha

private theorem evalInt_selp {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c a b : SymTerm}
    {zc za zb : ℤ} (hc : evalInt env M₀ c = some zc)
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app3 .selp c a b) = some (if zc = 1 then za else zb) := by
  unfold evalInt at hc ha hb ⊢
  cases h1 : SymTerm.evalVal env M₀ c with
  | none => rw [h1] at hc; cases hc
  | some v1 =>
    cases v1 with
    | int x =>
      rw [h1] at hc; simp only [Option.some.injEq] at hc; subst hc
      cases h2 : SymTerm.evalVal env M₀ a with
      | none => rw [h2] at ha; cases ha
      | some v2 =>
        cases v2 with
        | int y =>
          rw [h2] at ha; simp only [Option.some.injEq] at ha; subst ha
          cases h3 : SymTerm.evalVal env M₀ b with
          | none => rw [h3] at hb; cases hb
          | some v3 =>
            cases v3 with
            | int w =>
              rw [h3] at hb; simp only [Option.some.injEq] at hb; subst hb
              by_cases hx1 : x = 1 <;> simp [SymTerm.evalVal, h1, h2, h3, hx1]
            | num _ _ => rw [h3] at hb; cases hb
            | pair _ _ => rw [h3] at hb; cases hb
        | num _ _ => rw [h2] at ha; cases ha
        | pair _ _ => rw [h2] at ha; cases ha
    | num _ _ => rw [h1] at hc; cases hc
    | pair _ _ => rw [h1] at hc; cases hc

private theorem evalInt_pnot {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm} {za : ℤ}
    (ha : evalInt env M₀ a = some za) :
    evalInt env M₀ (.app1 .pnot a) = some (1 - za) :=
  evalInt_app1 ha (by simp [Fn1.evalVal, Fn1.isData, Fn1.eval])

private theorem evalInt_cvt {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {s1 : Bool} {w1 : Width} {s2 : Bool} {w2 wr : Width}
    {a : SymTerm} {za z : ℤ} (ha : evalInt env M₀ a = some za)
    (h : (Fn1.cvt s1 w1 s2 w2 wr).eval za = some z) :
    evalInt env M₀ (.app1 (.cvt s1 w1 s2 w2 wr) a) = some z :=
  evalInt_app1 ha (by simp [Fn1.evalVal, Fn1.isData, h])

private theorem evalInt_lo {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {p : PackTy}
    {a : SymTerm} {za z : ℤ} (ha : evalInt env M₀ a = some za)
    (h : (Fn1.lo p).eval za = some z) :
    evalInt env M₀ (.app1 (.lo p) a) = some z :=
  evalInt_app1 ha (by simp [Fn1.evalVal, Fn1.isData, h])

private theorem evalInt_ibin {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {op : IBin} {ty : ITy}
    {a b : SymTerm} {za zb z : ℤ} (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (h : (Fn2.ibin op ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.ibin op ty) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, h])

private theorem evalInt_shr {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {ty : ITy}
    {a b : SymTerm} {za zb z : ℤ} (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (h : (Fn2.shr ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.shr ty) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, h])

private theorem evalInt_shl {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {ty : ITy}
    {a b : SymTerm} {za zb z : ℤ} (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (h : (Fn2.shl ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.shl ty) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, h])

private theorem evalInt_mulWide {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {ty : ITy}
    {a b : SymTerm} {za zb z : ℤ} (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (h : (Fn2.mulWide ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.mulWide ty) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, h])

private theorem evalInt_pack {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {p : PackTy}
    {a b : SymTerm} {za zb z : ℤ} (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (h : (Fn2.pack p).eval za zb = some z) :
    evalInt env M₀ (.app2 (.pack p) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, h])

private theorem evalInt_setp {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {c : Cmp} {ty : ITy} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (h : (Fn2.setp c ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.setp c ty) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, h])

private theorem evalInt_pbin {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {op : PBin} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (h : (Fn2.pbin op).eval za zb = some z) :
    evalInt env M₀ (.app2 (.pbin op) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, h])

private theorem evalInt_pbin_and {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    {za zb : ℤ} (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.pbin .and) a b) = some (if za = 1 ∧ zb = 1 then 1 else 0) :=
  evalInt_pbin ha hb (by simp [Fn2.eval])

private theorem evalInt_setp_eq {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {ty : ITy}
    {a b : SymTerm} {za zb : ℤ} (hns : ty.basic ≠ .s)
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.setp .eq ty) a b) = some (if za = zb then 1 else 0) :=
  evalInt_setp ha hb (by simp [Fn2.eval, Cmp.eval, hns])

private theorem evalInt_setp_ne {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {ty : ITy}
    {a b : SymTerm} {za zb : ℤ} (hns : ty.basic ≠ .s)
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.setp .ne ty) a b) = some (if za ≠ zb then 1 else 0) :=
  evalInt_setp ha hb (by simp [Fn2.eval, Cmp.eval, hns])

private theorem evalInt_setp_s {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : Cmp} {w : Width}
    {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (h1 : toSigned w za = za) (h2 : toSigned w zb = zb) :
    evalInt env M₀ (.app2 (.setp c ⟨.s, w⟩) a b) = some (if c.eval za zb then 1 else 0) :=
  evalInt_setp ha hb (by simp [Fn2.eval, h1, h2])

private theorem toSigned_w64_nonneg (z : ℤ) (h1 : 0 ≤ z) (h2 : z < 2 ^ 63) :
    toSigned Width.w64 z = z := by
  simp [toSigned, Width.bits]; split_ifs <;> omega

private theorem toSigned_w32_nonneg (z : ℤ) (h1 : 0 ≤ z) (h2 : z < 2 ^ 31) :
    toSigned Width.w32 z = z := by
  simp [toSigned, Width.bits]; split_ifs <;> omega

private theorem toSigned_w16_nonneg (z : ℤ) (h1 : 0 ≤ z) (h2 : z < 2 ^ 15) :
    toSigned Width.w16 z = z := by
  simp [toSigned, Width.bits]; split_ifs <;> omega

private theorem evalVal_app1 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} (f : Fn1) (a : SymTerm) :
    SymTerm.evalVal env M₀ (.app1 f a) = (SymTerm.evalVal env M₀ a).bind (Fn1.evalVal M₀ f) := rfl

private theorem evalInt_pnot_setp_inv {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {c : Cmp} {ty : ITy} {a b : SymTerm} {z : ℤ}
    (h : evalInt env M₀ (.app1 .pnot (.app2 (.setp c ty) a b)) = some z) :
    evalInt env M₀ (.app2 (.setp c ty) a b) = some (1 - z) := by
  unfold evalInt at h ⊢
  rw [evalVal_app1] at h
  cases hv : SymTerm.evalVal env M₀ (.app2 (.setp c ty) a b) with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    cases v with
    | int x =>
      have hx01 : x = 0 ∨ x = 1 := by
        simp only [SymTerm.evalVal] at hv
        cases h1 : SymTerm.evalVal env M₀ a <;> rw [h1] at hv <;> try cases hv
        cases h2 : SymTerm.evalVal env M₀ b <;> rw [h2] at hv <;> try cases hv
        simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData] at hv
        rename_i va vb
        cases va <;> cases vb <;> simp [Fn2.eval, Fn2.instr, Scratch.run] at hv
        · split_ifs at hv <;> omega
        all_goals (split at hv <;> simp at hv; try (split_ifs at hv <;> omega))
      simp only [Option.bind_some, Fn1.evalVal, Fn1.isData, Fn1.eval, Bool.false_eq_true, ↓reduceIte,
        Option.map_some, Option.some.injEq] at h ⊢
      rcases hx01 with rfl | rfl <;> simp at h <;> omega
    | num f r =>
      exfalso
      simp only [SymTerm.evalVal] at hv
      cases h1 : SymTerm.evalVal env M₀ a <;> rw [h1] at hv <;> try cases hv
      cases h2 : SymTerm.evalVal env M₀ b <;> rw [h2] at hv <;> try cases hv
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData] at hv
      rename_i va vb
      cases va <;> cases vb <;> simp [Fn2.eval, Fn2.instr, Scratch.run] at hv
      all_goals (split at hv <;> simp at hv)
    | pair lo hi =>
      exfalso
      simp only [SymTerm.evalVal] at hv
      cases h1 : SymTerm.evalVal env M₀ a <;> rw [h1] at hv <;> try cases hv
      cases h2 : SymTerm.evalVal env M₀ b <;> rw [h2] at hv <;> try cases hv
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData] at hv
      rename_i va vb
      cases va <;> cases vb <;> simp [Fn2.eval, Fn2.instr, Scratch.run] at hv
      all_goals (split at hv <;> simp at hv)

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
    {a b : SymTerm} {za zb : ℤ} (hb0 : zb ≠ 0)
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zbin .ediv .int) a b) = some (za / zb) :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds])

private theorem evalInt_zemod {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {za zb : ℤ} (hb0 : zb ≠ 0)
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zbin .emod .int) a b) = some (za % zb) :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds])

private theorem validIters_nil {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {iters : List (Nat × Nat)} (h : DrfSummary.ValidIters env M₀ [] iters) : iters = [] := by
  cases iters with
  | nil => rfl
  | cons _ _ => simp [DrfSummary.ValidIters] at h

private theorem validIters_single {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {trips : SymTerm} {iters : List (Nat × Nat)} {N : Nat}
    (h : DrfSummary.ValidIters env M₀ [(0, trips)] iters)
    (ht : ∀ k : Nat, evalInt (iterListEnv env [(0, k)]) M₀ trips = some (N : ℤ)) :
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
      obtain ⟨n', hn', hlt⟩ := hbound 0 trips k (by simp) (by simp)
      rw [ht k, Option.some.injEq] at hn'; subst hn'
      exact ⟨k, by omega, rfl⟩

/-! ### 3.2 Extra Outer & Loop Term Evaluators (Built on `DLF.OuterVals` & `DLF.LoopVals`) -/

private structure OuterExtra (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (n : Nat) : Prop where
  ho    : DLF.OuterVals env M₀ n
  ht4   : evalInt env M₀ t4 = some (if 2 ≤ n then 1 else 0)
  ht7   : evalInt env M₀ t7 = some ((n - 1 : Nat) : ℤ)
  ht49  : evalInt env M₀ t49 = some (((n - 1) % 2 : Nat) : ℤ)
  ht51  : evalInt env M₀ t51 = some (if (n - 1) % 2 = 0 then 1 else 0)
  ht55  : evalInt env M₀ t55 = some (if (n - 1) % 2 = 1 then 1 else 0)
  ht62  : evalInt env M₀ t62 = some ((n / 2 : Nat) : ℤ)
  ht63  : evalInt env M₀ t63 = some (((n - 1) / 2 : Nat) : ℤ)
  ht64  : evalInt env M₀ t64 = some ((6 * (n - 1) + 13 : Nat) : ℤ)
  ht65  : evalInt env M₀ t65 = some ((6 * (n - 1) + 14 : Nat) : ℤ)
  ht80  : evalInt env M₀ t80 = some (if 2 ≤ n then 1 else 0)
  ht116 : evalInt env M₀ t116 = some (((n - 1) % 2 : Nat) : ℤ)
  ht118 : evalInt env M₀ t118 = some (if (n - 1) % 2 = 0 then 1 else 0)
  ht120 : evalInt env M₀ t120 = some (if (n - 1) % 2 = 1 then 1 else 0)
  ht154 : evalInt env M₀ t154 = some ((32768 * ((n - 1) % 2) : Nat) : ℤ)
  ht156 : (n - 1) % 2 = 0 → evalInt env M₀ t156 = some ((((n - 1) / 2 : Nat) : ℤ) - 1)
  ht158 : (n - 1) % 2 = 1 → evalInt env M₀ t158 = some ((((n - 1) / 2 : Nat) : ℤ) - 1)
  ht209 : (n - 1) % 2 = 0 → evalInt env M₀ t209 = some (((n - 1) / 2 : Nat) : ℤ)
  ht211 : (n - 1) % 2 = 1 → evalInt env M₀ t211 = some (((n - 1) / 2 : Nat) : ℤ)

private theorem eval_outerExtra {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n : Nat}
    (ho : DLF.OuterVals env M₀ n) : OuterExtra env M₀ n := by
  have hn1 := ho.hn1
  have hn_hi := ho.hn_hi
  have e4 : evalInt env M₀ t4 = some (if 2 ≤ n then 1 else 0) := by rw [ht4]; exact ho.ht4
  have e7 : evalInt env M₀ t7 = some ((n - 1 : Nat) : ℤ) := by rw [ht7]; exact ho.ht7
  have e51 : evalInt env M₀ t51 = some (if (n - 1) % 2 = 0 then 1 else 0) := by rw [ht51]; exact ho.ht50
  have e54 : evalInt env M₀ t54 = some (if ((n - 1) % 4) / 2 = 0 then 1 else 0) := by rw [ht54]; exact ho.ht53
  have e55 : evalInt env M₀ t55 = some (if (n - 1) % 2 = 1 then 1 else 0) := by rw [ht55]; exact ho.ht54
  have e58 : evalInt env M₀ t58 = some ((6 * (n - 1) : Nat) : ℤ) := by rw [ht58]; exact ho.ht57
  have e62 : evalInt env M₀ t62 = some ((n / 2 : Nat) : ℤ) := by rw [ht62]; exact ho.ht61
  have e63 : evalInt env M₀ t63 = some (((n - 1) / 2 : Nat) : ℤ) := by rw [ht63]; exact ho.ht62
  have e80 : evalInt env M₀ t80 = some (if 2 ≤ n then 1 else 0) := by rw [ht80]; exact ho.ht79
  have e118 : evalInt env M₀ t118 = some (if (n - 1) % 2 = 0 then 1 else 0) := by rw [ht118]; exact ho.ht116
  have e119 : evalInt env M₀ t119 = some ((((n - 1) % 4) / 2 : Nat) : ℤ) := by rw [ht119]; exact ho.ht117
  have e120 : evalInt env M₀ t120 = some (if (n - 1) % 2 = 1 then 1 else 0) := by rw [ht120]; exact ho.ht118
  have e3 : evalInt env M₀ t3 = some (if 2 ≤ n then 0 else 1) := by
    have h3 := evalInt_pnot_setp_inv (by exact e4 : evalInt env M₀ (.app1 .pnot t3) = _)
    unfold t3; rw [h3]; congr 1; split_ifs <;> omega
  have e79 : evalInt env M₀ t79 = some (if 2 ≤ n then 0 else 1) := by
    have h79 := evalInt_pnot_setp_inv (by exact e80 : evalInt env M₀ (.app1 .pnot t79) = _)
    unfold t79; rw [h79]; congr 1; split_ifs <;> omega
  have e45 : evalInt env M₀ t45 = some (if 2 ≤ n then ((n - 2 : Nat) : ℤ) else 2 ^ 64 - 1) := by
    unfold t45
    exact evalInt_ibin e7 (evalInt_const _ _ _) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, Option.map_some, Option.some.injEq]
      split_ifs <;> omega)
  have e46 : evalInt env M₀ t46 = some (if 2 ≤ n then (((n - 2) % 2 + 1 : Nat) : ℤ) else 2) := by
    unfold t46
    have hr : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t45 (.const 2)) =
        some (if 2 ≤ n then (((n - 2) % 2 : Nat) : ℤ) else 1) :=
      evalInt_ibin e45 (evalInt_const _ _ _) (by
        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬((2 : ℤ) = 0) by decide,
          show ¬(Basic.u = Basic.s) by decide, false_and, or_false, show ¬(IBin.rem = IBin.div) by decide,
          ↓reduceIte, Option.map_some, Option.some.injEq]
        split_ifs
        · rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
        · decide)
    exact evalInt_ibin hr (evalInt_const _ _ _) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, Option.map_some, Option.some.injEq]
      split_ifs <;> omega)
  have e47 : evalInt env M₀ t47 = some (if 2 ≤ n then (if (n - 2) % 2 = 1 then 1 else 0) else 1) := by
    unfold t47
    rw [evalInt_setp_eq (by decide) e46 (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
  have e48 : evalInt env M₀ t48 = some (if 2 ≤ n then (((n - 1) % 2 : Nat) : ℤ) else 0) := by
    unfold t48
    have hs := evalInt_selp e47 (evalInt_const _ _ 0) e46
    rw [hs]; congr 1; split_ifs <;> omega
  have e49 : evalInt env M₀ t49 = some (((n - 1) % 2 : Nat) : ℤ) := by
    unfold t49
    have hs := evalInt_selp e3 (evalInt_const _ _ 0) e48
    rw [hs]; congr 1; split_ifs <;> omega
  have e116 : evalInt env M₀ t116 = some (((n - 1) % 2 : Nat) : ℤ) := by
    unfold t116
    have hs := evalInt_selp e79 (evalInt_const _ _ 0) e48
    rw [hs]; congr 1; split_ifs <;> omega
  have e64 : evalInt env M₀ t64 = some ((6 * (n - 1) + 13 : Nat) : ℤ) := by
    unfold t64; rw [evalInt_zadd e58 (evalInt_const _ _ 13)]; congr 1
  have e65 : evalInt env M₀ t65 = some ((6 * (n - 1) + 14 : Nat) : ℤ) := by
    unfold t65; rw [evalInt_zadd e58 (evalInt_const _ _ 14)]; congr 1
  have e154 : evalInt env M₀ t154 = some ((32768 * ((n - 1) % 2) : Nat) : ℤ) := by
    unfold t154
    exact evalInt_shl e49 (evalInt_const _ _ 15) (by
      simp only [Fn2.eval, Width.bits, Option.some.injEq]
      have : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
      rcases this with h | h <;> simp [h])
  have e60 : evalInt env M₀ t60 = some (((n - 1) / 2 : Nat) : ℤ) := by
    unfold t60; rw [evalInt_zediv (by decide) e7 (evalInt_const _ _ 2)]; congr 1
  have e61 : evalInt env M₀ t61 = some ((n / 2 : Nat) : ℤ) := by
    unfold t61
    have hm := evalInt_zemod (by decide) e7 (evalInt_const _ _ 2)
    have hc : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w64⟩) (.const 0)
        (.app2 (.zbin .emod .int) t7 (.const 2))) = some (if 0 < ((n - 1 : Nat) : ℤ) % 2 then 1 else 0) := by
      rw [evalInt_setp_s (evalInt_const env M₀ 0) hm (toSigned_w64_nonneg 0 (by omega) (by decide))
        (toSigned_w64_nonneg _ (by omega) (by omega))]
      simp [Cmp.eval]
    rw [evalInt_zadd e60 hc]; congr 1; split_ifs <;> omega
  have e155 : evalInt env M₀ t155 = some (if 2 ≤ n then (((n - 2) / 2 : Nat) : ℤ) - 1 else -1) := by
    unfold t155
    have hle : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 1) t7) =
        some (if (1 : ℤ) ≤ ((n - 1 : Nat) : ℤ) then 1 else 0) := by
      rw [evalInt_setp_s (evalInt_const env M₀ 1) e7 (toSigned_w64_nonneg 1 (by omega) (by decide))
        (toSigned_w64_nonneg _ (by omega) (by omega))]
      simp [Cmp.eval]
    have hsub := evalInt_zsub e7 (evalInt_const _ _ 1)
    have hdiv := evalInt_zediv (by decide) hsub (evalInt_const _ _ 2)
    have hsel := evalInt_selp hle hdiv (evalInt_const _ _ 0)
    have hsub2 := evalInt_zsub hsel (evalInt_const _ _ 1)
    have houter := evalInt_selp e4 hsub2 (evalInt_const _ _ (-1))
    rw [houter]; congr 1; split_ifs <;> omega
  have e156 : (n - 1) % 2 = 0 → evalInt env M₀ t156 = some ((((n - 1) / 2 : Nat) : ℤ) - 1) := by
    intro hpar
    unfold t156
    have ha := evalInt_zadd e155 e54
    have hm := evalInt_zemod (by decide) ha (evalInt_const _ _ 2)
    have hr := evalInt_zadd e155 hm
    rw [hr]; congr 1; split_ifs <;> omega
  have e157 : evalInt env M₀ t157 = some (if 3 ≤ n then (((n - 3) / 2 : Nat) : ℤ) - 1 else -1) := by
    unfold t157
    have hle : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 2) t7) =
        some (if (2 : ℤ) ≤ ((n - 1 : Nat) : ℤ) then 1 else 0) := by
      rw [evalInt_setp_s (evalInt_const env M₀ 2) e7 (toSigned_w64_nonneg 2 (by omega) (by decide))
        (toSigned_w64_nonneg _ (by omega) (by omega))]
      simp [Cmp.eval]
    have hsub := evalInt_zsub e7 (evalInt_const _ _ 2)
    have hdiv := evalInt_zediv (by decide) hsub (evalInt_const _ _ 2)
    have hsel := evalInt_selp hle hdiv (evalInt_const _ _ 0)
    have hsub2 := evalInt_zsub hsel (evalInt_const _ _ 1)
    have houter := evalInt_selp e4 hsub2 (evalInt_const _ _ (-1))
    rw [houter]; congr 1; split_ifs <;> omega
  have e158 : (n - 1) % 2 = 1 → evalInt env M₀ t158 = some ((((n - 1) / 2 : Nat) : ℤ) - 1) := by
    intro hpar
    unfold t158
    have ha := evalInt_zadd e157 e54
    have hm := evalInt_zemod (by decide) ha (evalInt_const _ _ 2)
    have hr := evalInt_zadd e157 hm
    rw [hr]; congr 1; split_ifs <;> omega
  have e208 : evalInt env M₀ t208 = some (if 2 ≤ n then ((n / 2 : Nat) : ℤ) - 1 else -1) := by
    unfold t208
    have hsub := evalInt_zsub e61 (evalInt_const _ _ 1)
    have hs := evalInt_selp e80 hsub (evalInt_const _ _ (-1))
    rw [hs]; congr 1; split_ifs <;> omega
  have e209 : (n - 1) % 2 = 0 → evalInt env M₀ t209 = some (((n - 1) / 2 : Nat) : ℤ) := by
    intro hpar
    unfold t209
    have ha := evalInt_zadd e208 e119
    have hm := evalInt_zemod (by decide) ha (evalInt_const _ _ 2)
    have hr := evalInt_zadd e208 hm
    rw [hr]; congr 1; split_ifs <;> omega
  have e210 : evalInt env M₀ t210 = some (if 2 ≤ n then (((n - 1) / 2 : Nat) : ℤ) - 1 else -1) := by
    unfold t210
    have hsub := evalInt_zsub e60 (evalInt_const _ _ 1)
    have hs := evalInt_selp e80 hsub (evalInt_const _ _ (-1))
    rw [hs]; congr 1; split_ifs <;> omega
  have e211 : (n - 1) % 2 = 1 → evalInt env M₀ t211 = some (((n - 1) / 2 : Nat) : ℤ) := by
    intro hpar
    unfold t211
    have ha := evalInt_zadd e210 e119
    have hm := evalInt_zemod (by decide) ha (evalInt_const _ _ 2)
    have hr := evalInt_zadd e210 hm
    rw [hr]; congr 1; split_ifs <;> omega
  exact ⟨ho, e4, e7, e49, e51, e55, e62, e63, e64, e65, e80, e116, e118, e120, e154, e156, e158, e209, e211⟩

private structure LoopExtra (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (n k : Nat) : Prop where
  ht9   : evalInt env M₀ t9 = some ((k % 2 : Nat) : ℤ)
  ht12  : evalInt env M₀ t12 = some (((k + 1) % 2 : Nat) : ℤ)
  ht15  : evalInt env M₀ t15 = some (if k % 2 = 1 then 1 else 0)
  ht20  : evalInt env M₀ t20 = some (if k % 2 = 0 then 1 else 0)
  ht23  : evalInt env M₀ t23 = some ((k / 2 : Nat) : ℤ)
  ht24  : evalInt env M₀ t24 = some ((k / 2 + 1 : Nat) : ℤ)
  ht25  : evalInt env M₀ t25 = some (((k + 1) / 2 : Nat) : ℤ)
  ht29  : evalInt env M₀ t29 = some ((6 * k + 13 : Nat) : ℤ)
  ht31  : evalInt env M₀ t31 = some (if k % 2 = 1 then 1 else 0)
  ht32  : evalInt env M₀ t32 = some (if k % 2 = 0 then 1 else 0)
  ht33  : evalInt env M₀ t33 = some ((6 * k + 14 : Nat) : ℤ)
  ht36  : evalInt env M₀ t36 = some (if k % 2 = 0 then 1 else 0)
  ht37  : evalInt env M₀ t37 = some (if k % 2 = 1 then 1 else 0)
  ht40  : evalInt env M₀ t40 = some ((6 * k + 16 : Nat) : ℤ)
  ht42  : evalInt env M₀ t42 = some (if k % 2 = 0 then 1 else 0)
  ht43  : evalInt env M₀ t43 = some (if k % 2 = 1 then 1 else 0)
  ht44  : evalInt env M₀ t44 = some ((6 * k + 17 : Nat) : ℤ)
  ht85  : evalInt env M₀ t85 = some ((20 * k + 10 : Nat) : ℤ)
  ht87  : evalInt env M₀ t87 = some ((20 * k + 11 : Nat) : ℤ)
  ht88  : evalInt env M₀ t88 = some ((20 * k + 12 : Nat) : ℤ)
  ht89  : evalInt env M₀ t89 = some ((20 * k + 13 : Nat) : ℤ)
  ht90  : evalInt env M₀ t90 = some ((20 * k + 14 : Nat) : ℤ)
  ht91  : evalInt env M₀ t91 = some ((20 * k + 15 : Nat) : ℤ)
  ht92  : evalInt env M₀ t92 = some ((20 * k + 16 : Nat) : ℤ)
  ht93  : evalInt env M₀ t93 = some ((20 * k + 17 : Nat) : ℤ)
  ht95  : evalInt env M₀ t95 = some ((20 * k + 19 : Nat) : ℤ)
  ht96  : evalInt env M₀ t96 = some ((20 * k + 20 : Nat) : ℤ)
  ht97  : evalInt env M₀ t97 = some ((20 * k + 21 : Nat) : ℤ)
  ht98  : evalInt env M₀ t98 = some ((20 * k + 22 : Nat) : ℤ)
  ht99  : evalInt env M₀ t99 = some ((20 * k + 23 : Nat) : ℤ)
  ht100 : evalInt env M₀ t100 = some ((20 * k + 24 : Nat) : ℤ)
  ht101 : evalInt env M₀ t101 = some ((20 * k + 25 : Nat) : ℤ)
  ht102 : evalInt env M₀ t102 = some ((20 * k + 26 : Nat) : ℤ)
  ht149 : evalInt env M₀ t149 = some ((32768 * ((k + 1) % 2) : Nat) : ℤ)
  ht150 : evalInt env M₀ t150 = some ((((k + 1) / 2 : Nat) : ℤ) - 1)
  ht151 : evalInt env M₀ t151 = some (((k / 2 : Nat) : ℤ) - 1)
  ht152 : evalInt env M₀ t152 = some ((32768 * (k % 2) : Nat) : ℤ)
  ht153 : k % 2 = 1 → evalInt env M₀ t153 = some (((k / 2 : Nat) : ℤ) - 1)

private theorem eval_loopExtra {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n k : Nat}
    (oe : OuterExtra env M₀ n) (hk_var : env (.iter 0) = some (.int (k : ℤ))) (hkn : k < n - 1) :
    LoopExtra env M₀ n k := by
  have hl := DLF.eval_loopVals oe.ho hk_var hkn
  have hn_hi := oe.ho.hn_hi
  have hk_hi : k < 16777216 := by omega
  have hn2 : 2 ≤ n := by omega
  have hvk : evalInt env M₀ (.var (.iter 0)) = some (k : ℤ) := evalInt_var_int hk_var
  have e9 : evalInt env M₀ t9 = some ((k % 2 : Nat) : ℤ) := by
    unfold t9
    have h1 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.var (.iter 0)) (.const 2)) = some ((k % 2 : Nat) : ℤ) :=
      evalInt_ibin hvk (evalInt_const _ _ 2) (by
        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬((2 : ℤ) = 0) by decide,
          show ¬(Basic.u = Basic.s) by decide, false_and, or_false, show ¬(IBin.rem = IBin.div) by decide,
          ↓reduceIte, Option.map_some, Option.some.injEq]
        rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega)
    exact evalInt_ibin h1 (evalInt_const _ _ 2) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬((2 : ℤ) = 0) by decide,
        show ¬(Basic.u = Basic.s) by decide, false_and, or_false, show ¬(IBin.rem = IBin.div) by decide,
        ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega)
  have e10 : evalInt env M₀ t10 = some ((k % 2 + 1 : Nat) : ℤ) := by
    unfold t10
    exact evalInt_ibin e9 (evalInt_const _ _ 1) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, Option.map_some, Option.some.injEq]
      split_ifs <;> omega)
  have e11 : evalInt env M₀ t11 = some (if k % 2 = 1 then 1 else 0) := by
    unfold t11
    rw [evalInt_setp_eq (by decide) e10 (evalInt_const _ _ 2)]; congr 1; split_ifs <;> omega
  have e12 : evalInt env M₀ t12 = some (((k + 1) % 2 : Nat) : ℤ) := by
    unfold t12
    rw [evalInt_selp e11 (evalInt_const _ _ 0) e10]; congr 1; split_ifs <;> omega
  have e15 : evalInt env M₀ t15 = some (if k % 2 = 1 then 1 else 0) := by rw [ht15]; exact hl.ht14
  have e20 : evalInt env M₀ t20 = some (if k % 2 = 0 then 1 else 0) := by rw [ht20]; exact hl.ht19
  have e23 : evalInt env M₀ t23 = some ((k / 2 : Nat) : ℤ) := by rw [ht23]; exact hl.ht22
  have e24 : evalInt env M₀ t24 = some ((k / 2 + 1 : Nat) : ℤ) := by rw [ht24]; exact hl.ht23
  have e25 : evalInt env M₀ t25 = some (((k + 1) / 2 : Nat) : ℤ) := by rw [ht25]; exact hl.ht24
  have e31 : evalInt env M₀ t31 = some (if k % 2 = 1 then 1 else 0) := by rw [ht31]; exact hl.ht30
  have e32 : evalInt env M₀ t32 = some (if k % 2 = 0 then 1 else 0) := by rw [ht32]; exact hl.ht31
  have e36 : evalInt env M₀ t36 = some (if k % 2 = 0 then 1 else 0) := by rw [ht36]; exact hl.ht35
  have e37 : evalInt env M₀ t37 = some (if k % 2 = 1 then 1 else 0) := by rw [ht37]; exact hl.ht36
  have e42 : evalInt env M₀ t42 = some (if k % 2 = 0 then 1 else 0) := by rw [ht42]; exact hl.ht41
  have e43 : evalInt env M₀ t43 = some (if k % 2 = 1 then 1 else 0) := by rw [ht43]; exact hl.ht42
  have e26 : evalInt env M₀ t26 = some 1 := by
    unfold t26
    rw [evalInt_setp_s (evalInt_const env M₀ 0) hvk (toSigned_w64_nonneg 0 (by omega) (by decide))
      (toSigned_w64_nonneg _ (by omega) (by omega))]
    simp [Cmp.eval]
  have e27 : evalInt env M₀ t27 = some 1 := by
    unfold t27
    rw [evalInt_setp_s hvk oe.ht7 (toSigned_w64_nonneg _ (by omega) (by omega))
      (toSigned_w64_nonneg _ (by omega) (by omega))]
    simp [Cmp.eval]; omega
  have e28 : evalInt env M₀ t28 = some 1 := by
    unfold t28
    have h41 : evalInt env M₀ t4 = some 1 := by rw [oe.ht4]; simp [hn2]
    have h1 := evalInt_pbin_and h41 e26
    rw [evalInt_pbin_and h1 e27]; simp
  have e86 : evalInt env M₀ t86 = some 1 := by
    unfold t86
    have h801 : evalInt env M₀ t80 = some 1 := by rw [oe.ht80]; simp [hn2]
    have h1 := evalInt_pbin_and h801 e26
    rw [evalInt_pbin_and h1 e27]; simp
  have e21 : evalInt env M₀ t21 = some ((6 * k + 12 : Nat) : ℤ) := by
    unfold t21
    have h1 := evalInt_zadd hvk (evalInt_const _ _ 12)
    have h2 := evalInt_zadd h1 hvk
    have h3 := evalInt_zadd h2 hvk
    have h4 := evalInt_zadd h3 hvk
    have h5 := evalInt_zadd h4 hvk
    have h6 := evalInt_zadd h5 hvk
    rw [h6]; congr 1; omega
  have e29 : evalInt env M₀ t29 = some ((6 * k + 13 : Nat) : ℤ) := by
    unfold t29; rw [evalInt_zadd e21 e28]; congr 1
  have e33 : evalInt env M₀ t33 = some ((6 * k + 14 : Nat) : ℤ) := by
    unfold t33; rw [evalInt_zadd e29 e28]; congr 1
  have e38 : evalInt env M₀ t38 = some ((6 * k + 15 : Nat) : ℤ) := by
    unfold t38; rw [evalInt_zadd e33 e28]; congr 1
  have e40 : evalInt env M₀ t40 = some ((6 * k + 16 : Nat) : ℤ) := by
    unfold t40; rw [evalInt_zadd e38 e28]; congr 1
  have e44 : evalInt env M₀ t44 = some ((6 * k + 17 : Nat) : ℤ) := by
    unfold t44; rw [evalInt_zadd e40 e28]; congr 1
  have e82 : evalInt env M₀ t82 = some ((6 * k + 10 : Nat) : ℤ) := by
    unfold t82
    have h1 := evalInt_zadd hvk (evalInt_const _ _ 10)
    have h2 := evalInt_zadd h1 hvk
    have h3 := evalInt_zadd h2 hvk
    have h4 := evalInt_zadd h3 hvk
    have h5 := evalInt_zadd h4 hvk
    have h6 := evalInt_zadd h5 hvk
    rw [h6]; congr 1; omega
  have e83 : evalInt env M₀ t83 = some ((12 * k + 10 : Nat) : ℤ) := by
    unfold t83
    have h1 := evalInt_zadd e82 hvk
    have h2 := evalInt_zadd h1 hvk
    have h3 := evalInt_zadd h2 hvk
    have h4 := evalInt_zadd h3 hvk
    have h5 := evalInt_zadd h4 hvk
    have h6 := evalInt_zadd h5 hvk
    rw [h6]; congr 1; omega
  have e84 : evalInt env M₀ t84 = some ((18 * k + 10 : Nat) : ℤ) := by
    unfold t84
    have h1 := evalInt_zadd e83 hvk
    have h2 := evalInt_zadd h1 hvk
    have h3 := evalInt_zadd h2 hvk
    have h4 := evalInt_zadd h3 hvk
    have h5 := evalInt_zadd h4 hvk
    have h6 := evalInt_zadd h5 hvk
    rw [h6]; congr 1; omega
  have e85 : evalInt env M₀ t85 = some ((20 * k + 10 : Nat) : ℤ) := by
    unfold t85; have h1 := evalInt_zadd e84 hvk; rw [evalInt_zadd h1 hvk]; congr 1; omega
  have e87 : evalInt env M₀ t87 = some ((20 * k + 11 : Nat) : ℤ) := by unfold t87; rw [evalInt_zadd e85 e86]; congr 1
  have e88 : evalInt env M₀ t88 = some ((20 * k + 12 : Nat) : ℤ) := by unfold t88; rw [evalInt_zadd e87 e86]; congr 1
  have e89 : evalInt env M₀ t89 = some ((20 * k + 13 : Nat) : ℤ) := by unfold t89; rw [evalInt_zadd e88 e86]; congr 1
  have e90 : evalInt env M₀ t90 = some ((20 * k + 14 : Nat) : ℤ) := by unfold t90; rw [evalInt_zadd e89 e86]; congr 1
  have e91 : evalInt env M₀ t91 = some ((20 * k + 15 : Nat) : ℤ) := by unfold t91; rw [evalInt_zadd e90 e86]; congr 1
  have e92 : evalInt env M₀ t92 = some ((20 * k + 16 : Nat) : ℤ) := by unfold t92; rw [evalInt_zadd e91 e86]; congr 1
  have e93 : evalInt env M₀ t93 = some ((20 * k + 17 : Nat) : ℤ) := by unfold t93; rw [evalInt_zadd e92 e86]; congr 1
  have e94 : evalInt env M₀ t94 = some ((20 * k + 18 : Nat) : ℤ) := by unfold t94; rw [evalInt_zadd e93 e86]; congr 1
  have e95 : evalInt env M₀ t95 = some ((20 * k + 19 : Nat) : ℤ) := by unfold t95; rw [evalInt_zadd e94 e86]; congr 1
  have e96 : evalInt env M₀ t96 = some ((20 * k + 20 : Nat) : ℤ) := by unfold t96; rw [evalInt_zadd e95 e86]; congr 1
  have e97 : evalInt env M₀ t97 = some ((20 * k + 21 : Nat) : ℤ) := by unfold t97; rw [evalInt_zadd e96 e86]; congr 1
  have e98 : evalInt env M₀ t98 = some ((20 * k + 22 : Nat) : ℤ) := by unfold t98; rw [evalInt_zadd e97 e86]; congr 1
  have e99 : evalInt env M₀ t99 = some ((20 * k + 23 : Nat) : ℤ) := by unfold t99; rw [evalInt_zadd e98 e86]; congr 1
  have e100 : evalInt env M₀ t100 = some ((20 * k + 24 : Nat) : ℤ) := by unfold t100; rw [evalInt_zadd e99 e86]; congr 1
  have e101 : evalInt env M₀ t101 = some ((20 * k + 25 : Nat) : ℤ) := by unfold t101; rw [evalInt_zadd e100 e86]; congr 1
  have e102 : evalInt env M₀ t102 = some ((20 * k + 26 : Nat) : ℤ) := by unfold t102; rw [evalInt_zadd e101 e86]; congr 1
  have e149 : evalInt env M₀ t149 = some ((32768 * ((k + 1) % 2) : Nat) : ℤ) := by
    unfold t149
    exact evalInt_shl e12 (evalInt_const _ _ 15) (by
      simp only [Fn2.eval, Width.bits, Option.some.injEq]
      have : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
      rcases this with h | h <;> simp [h])
  have e150 : evalInt env M₀ t150 = some ((((k + 1) / 2 : Nat) : ℤ) - 1) := by
    unfold t150; exact evalInt_zsub e25 (evalInt_const _ _ 1)
  have e151 : evalInt env M₀ t151 = some (((k / 2 : Nat) : ℤ) - 1) := by
    unfold t151; exact evalInt_zsub e23 (evalInt_const _ _ 1)
  have e152 : evalInt env M₀ t152 = some ((32768 * (k % 2) : Nat) : ℤ) := by
    unfold t152
    exact evalInt_shl e9 (evalInt_const _ _ 15) (by
      simp only [Fn2.eval, Width.bits, Option.some.injEq]
      have : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases this with h | h <;> simp [h])
  have e153 : k % 2 = 1 → evalInt env M₀ t153 = some (((k / 2 : Nat) : ℤ) - 1) := by
    intro hpar
    unfold t153
    have hle : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 1) (.var (.iter 0))) =
        some (if (1 : ℤ) ≤ (k : ℤ) then 1 else 0) := by
      rw [evalInt_setp_s (evalInt_const env M₀ 1) hvk (toSigned_w64_nonneg 1 (by omega) (by decide))
        (toSigned_w64_nonneg _ (by omega) (by omega))]
      simp [Cmp.eval]
    have hsub := evalInt_zsub hvk (evalInt_const _ _ 1)
    have hdiv := evalInt_zediv (by decide) hsub (evalInt_const _ _ 2)
    have hsel := evalInt_selp hle hdiv (evalInt_const _ _ 0)
    have hr := evalInt_zsub hsel (evalInt_const _ _ 1)
    rw [hr]; congr 1; split_ifs <;> omega
  exact ⟨e9, e12, e15, e20, e23, e24, e25, e29, e31, e32, e33, e36, e37, e40, e42, e43, e44,
    e85, e87, e88, e89, e90, e91, e92, e93, e95, e96, e97, e98, e99, e100, e101, e102,
    e149, e150, e151, e152, e153⟩

/-! ### 3.3 Thread-Guard Evaluators (`t147`, `t148`, `t167`, `t181`, `t321..t331`) -/

private structure TidVals (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (t : Nat) : Prop where
  ht144 : evalInt env M₀ t144 = some ((t / 32 : Nat) : ℤ)
  ht147 : evalInt env M₀ t147 = some (if t = 0 then 1 else 0)
  ht167 : evalInt env M₀ t167 = some (if t = 128 then 1 else 0)
  ht321 : evalInt env M₀ t321 = some (if 129 ≤ t ∧ t < 160 then 1 else 0)
  ht323 : evalInt env M₀ t323 = some (if 160 ≤ t ∧ t < 256 ∧ t % 32 = 0 then 1 else 0)
  ht325 : evalInt env M₀ t325 = some (if 160 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 then 1 else 0)
  ht328 : evalInt env M₀ t328 = some (if 256 ≤ t ∧ t < 384 ∧ t % 32 = 0 then 1 else 0)
  ht330 : evalInt env M₀ t330 = some (if 256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0 then 1 else 0)

private theorem eval_tidVals {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : Nat}
    (htid : env .tid = some (.int (t : ℤ))) (ht : t < 384) : TidVals env M₀ t := by
  have hvt : evalInt env M₀ (.var .tid) = some (t : ℤ) := evalInt_var_int htid
  have e144 : evalInt env M₀ t144 = some ((t / 32 : Nat) : ℤ) := by
    unfold t144
    exact evalInt_shr hvt (evalInt_const _ _ 5) (by
      simp only [Fn2.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
        show min (Int.toNat 5) 32 = 5 by decide, Option.some.injEq]; omega)
  have e145 : evalInt env M₀ t145 = some (if t / 32 ≠ 0 then 1 else 0) := by
    unfold t145
    rw [evalInt_setp_ne (by decide) e144 (evalInt_const _ _ 0)]; congr 1; split_ifs <;> omega
  have e146 : evalInt env M₀ t146 = some ((t % 32 : Nat) : ℤ) := by
    unfold t146
    exact evalInt_ibin hvt (evalInt_const _ _ 31) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
        Option.map_some, Option.some.injEq]
      have htmod : ((t : ℤ) % 2 ^ 32).toNat = t := by omega
      have h31 : ((31 : ℤ) % 2 ^ 32).toNat = 31 := by decide
      rw [htmod, h31, show t &&& 31 = t % 32 from Nat.and_two_pow_sub_one_eq_mod t 5]; omega)
  have e147 : evalInt env M₀ t147 = some (if t = 0 then 1 else 0) := by
    unfold t147
    have hn1 := evalInt_pnot e145
    have heq : evalInt env M₀ (.app2 (.setp .eq ⟨.u, .w32⟩) t146 (.const 0)) = some (if t % 32 = 0 then 1 else 0) := by
      rw [evalInt_setp_eq (by decide) e146 (evalInt_const _ _ 0)]; congr 1; split_ifs <;> omega
    have hn2 := evalInt_pnot (evalInt_pnot heq)
    rw [evalInt_pbin_and hn1 hn2]; congr 1; split_ifs <;> omega
  have e159 : evalInt env M₀ t159 = some (if 128 ≤ t then 1 else 0) := by
    unfold t159
    have hgt : evalInt env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) t144 (.const 3)) = some (if 3 < t / 32 then 1 else 0) := by
      rw [evalInt_setp_s e144 (evalInt_const _ _ 3) (toSigned_w32_nonneg _ (by omega) (by omega))
        (toSigned_w32_nonneg 3 (by omega) (by decide))]
      simp [Cmp.eval]; split_ifs <;> omega
    rw [evalInt_pbin_and e145 hgt]; congr 1; split_ifs <;> omega
  have e160 : evalInt env M₀ t160 = some (if t / 128 ≠ 1 then 1 else 0) := by
    unfold t160
    have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 7)) = some ((t / 128 : Nat) : ℤ) :=
      evalInt_shr hvt (evalInt_const _ _ 7) (by
        simp only [Fn2.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
          show min (Int.toNat 7) 32 = 7 by decide, Option.some.injEq]; omega)
    rw [evalInt_setp_ne (by decide) hs (evalInt_const _ _ 1)]; congr 1; split_ifs <;> omega
  have e161 : evalInt env M₀ t161 = some (if 128 ≤ t ∧ t < 256 then 1 else 0) := by
    unfold t161
    rw [evalInt_pbin_and e159 (evalInt_pnot e160)]; congr 1; split_ifs <;> omega
  have e162 : evalInt env M₀ t162 = some (if t % 32 ≠ 0 then 1 else 0) := by
    unfold t162
    rw [evalInt_setp_ne (by decide) e146 (evalInt_const _ _ 0)]; congr 1; split_ifs <;> omega
  have e163 : evalInt env M₀ t163 = some (if t % 32 = 0 then 1 else 0) := by
    unfold t163; rw [evalInt_pnot e162]; congr 1; split_ifs <;> omega
  have e164 : evalInt env M₀ t164 = some (if 128 ≤ t ∧ t < 256 ∧ t % 32 = 0 then 1 else 0) := by
    unfold t164
    rw [evalInt_pbin_and e161 e163]; congr 1; split_ifs <;> omega
  have e165 : evalInt env M₀ t165 = some (if t / 32 ≠ 4 then 1 else 0) := by
    unfold t165
    rw [evalInt_setp_ne (by decide) e144 (evalInt_const _ _ 4)]; congr 1; split_ifs <;> omega
  have e166 : evalInt env M₀ t166 = some (if t / 32 = 4 then 1 else 0) := by
    unfold t166; rw [evalInt_pnot e165]; congr 1; split_ifs <;> omega
  have e167 : evalInt env M₀ t167 = some (if t = 128 then 1 else 0) := by
    unfold t167
    rw [evalInt_pbin_and e164 e166]; congr 1; split_ifs <;> omega
  have e320 : evalInt env M₀ t320 = some (if 128 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 then 1 else 0) := by
    unfold t320
    rw [evalInt_pbin_and e161 e162]; congr 1; split_ifs <;> omega
  have e321 : evalInt env M₀ t321 = some (if 129 ≤ t ∧ t < 160 then 1 else 0) := by
    unfold t321
    rw [evalInt_pbin_and e320 e166]; congr 1; split_ifs <;> omega
  have e323 : evalInt env M₀ t323 = some (if 160 ≤ t ∧ t < 256 ∧ t % 32 = 0 then 1 else 0) := by
    unfold t323
    rw [evalInt_pbin_and e164 e165]; congr 1; split_ifs <;> omega
  have e325 : evalInt env M₀ t325 = some (if 160 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 then 1 else 0) := by
    unfold t325
    rw [evalInt_pbin_and e320 e165]; congr 1; split_ifs <;> omega
  have e327 : evalInt env M₀ t327 = some (if 256 ≤ t ∧ t < 384 then 1 else 0) := by
    unfold t327
    rw [evalInt_pbin_and e159 e160]; congr 1; split_ifs <;> omega
  have e328 : evalInt env M₀ t328 = some (if 256 ≤ t ∧ t < 384 ∧ t % 32 = 0 then 1 else 0) := by
    unfold t328
    rw [evalInt_pbin_and e327 e163]; congr 1; split_ifs <;> omega
  have e330 : evalInt env M₀ t330 = some (if 256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0 then 1 else 0) := by
    unfold t330
    rw [evalInt_pbin_and e327 e162]; congr 1; split_ifs <;> omega
  exact ⟨e144, e147, e167, e321, e323, e325, e328, e330⟩

/-! ### 3.4 WGMMA Descriptor Address Evaluators (`sQ`, `sK`, `sV`) & `sO` TMA Store (`t319`) -/

private theorem eval_t172 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : Nat}
    (tv : TidVals env M₀ t) (ht_lo : 128 ≤ t) (ht_hi : t < 384) :
    evalInt env M₀ t172 = some (if t < 256 then 4160 else 4672) := by
  have e168 : evalInt env M₀ t168 = some (((t / 32) * 32 : Nat) : ℤ) := by
    unfold t168
    exact evalInt_shl tv.ht144 (evalInt_const _ _ 5) (by
      simp only [Fn2.eval, Width.bits, show min (Int.toNat 5) 32 = 5 by decide, Option.some.injEq]; omega)
  have e169 : evalInt env M₀ t169 = some (((t / 32) * 32 - 128 : Nat) : ℤ) := by
    unfold t169
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t168 (.const 4294967168)) =
        some (((t / 32) * 32 - 128 : Nat) : ℤ) :=
      evalInt_ibin e168 (evalInt_const _ _ 4294967168) (by
        simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
        split_ifs <;> omega)
    exact evalInt_cvt ha (by
      simp only [Fn1.eval, toSigned, Width.bits, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      split_ifs <;> omega)
  have e170 : evalInt env M₀ t170 = some (if t < 256 then 0 else 1) := by
    unfold t170
    have hs1 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩) t169 (.const 15)) = some 0 :=
      evalInt_shr e169 (evalInt_const _ _ 15) (by
        simp only [Fn2.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, show min (Int.toNat 15) 16 = 15 by decide,
          Option.some.injEq]; split_ifs <;> omega)
    have hs2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) t169 (.const 15)) (.const 9)) = some 0 :=
      evalInt_shr hs1 (evalInt_const _ _ 9) (by decide)
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) t169
        (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) t169 (.const 15)) (.const 9))) =
        some (((t / 32) * 32 - 128 : Nat) : ℤ) :=
      evalInt_ibin e169 hs2 (by
        simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
        split_ifs <;> omega)
    have hs3 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩)
        (.app2 (.ibin .add ⟨.s, .w16⟩) t169
          (.app2 (.shr ⟨.u, .w16⟩) (.app2 (.shr ⟨.s, .w16⟩) t169 (.const 15)) (.const 9))) (.const 7)) =
        some (if t < 256 then 0 else 1) :=
      evalInt_shr ha (evalInt_const _ _ 7) (by
        simp only [Fn2.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, show min (Int.toNat 7) 16 = 7 by decide,
          Option.some.injEq]; split_ifs <;> omega)
    by_cases hwg : t < 256 <;> simp only [hwg, ↓reduceIte] at hs3 ⊢ <;> exact evalInt_cvt hs3 (by decide)
  have e171 : evalInt env M₀ t171 = some (if t < 256 then 0 else 8192) := by
    unfold t171
    by_cases hwg : t < 256
    · simp only [hwg, ↓reduceIte] at e170 ⊢
      have hs1 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t170 (.const 31)) = some 0 :=
        evalInt_shr e170 (evalInt_const _ _ 31) (by decide)
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t170 (.app2 (.shr ⟨.u, .w32⟩) t170 (.const 31))) = some 0 :=
        evalInt_ibin e170 hs1 (by decide)
      have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩)
          (.app2 (.ibin .add ⟨.s, .w32⟩) t170 (.app2 (.shr ⟨.u, .w32⟩) t170 (.const 31))) (.const 4294967294)) = some 0 :=
        evalInt_ibin ha (evalInt_const _ _ 4294967294) (by decide)
      have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t170
          (.app2 (.ibin .and ⟨.b, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩) t170 (.app2 (.shr ⟨.u, .w32⟩) t170 (.const 31))) (.const 4294967294))) = some 0 :=
        evalInt_ibin e170 hand (by decide)
      exact evalInt_shl hsub (evalInt_const _ _ 13) (by decide)
    · simp only [hwg, ↓reduceIte] at e170 ⊢
      have hs1 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t170 (.const 31)) = some 0 :=
        evalInt_shr e170 (evalInt_const _ _ 31) (by decide)
      have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t170 (.app2 (.shr ⟨.u, .w32⟩) t170 (.const 31))) = some 1 :=
        evalInt_ibin e170 hs1 (by decide)
      have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩)
          (.app2 (.ibin .add ⟨.s, .w32⟩) t170 (.app2 (.shr ⟨.u, .w32⟩) t170 (.const 31))) (.const 4294967294)) = some 0 :=
        evalInt_ibin ha (evalInt_const _ _ 4294967294) (by decide)
      have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t170
          (.app2 (.ibin .and ⟨.b, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩) t170 (.app2 (.shr ⟨.u, .w32⟩) t170 (.const 31))) (.const 4294967294))) = some 1 :=
        evalInt_ibin e170 hand (by decide)
      exact evalInt_shl hsub (evalInt_const _ _ 13) (by decide)
  unfold t172
  by_cases hwg : t < 256
  · simp only [hwg, ↓reduceIte] at e171 ⊢
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t171 (.const 66560)) = some 66560 :=
      evalInt_ibin e171 (evalInt_const _ _ 66560) (by decide)
    have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t171 (.const 66560)) (.const 4)) = some 4160 :=
      evalInt_shr ha (evalInt_const _ _ 4) (by decide)
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩)
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t171 (.const 66560)) (.const 4)) (.const 16320)) = some 4160 :=
      evalInt_ibin hs (evalInt_const _ _ 16320) (by decide)
    exact evalInt_cvt hand (by decide)
  · simp only [hwg, ↓reduceIte] at e171 ⊢
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t171 (.const 66560)) = some 74752 :=
      evalInt_ibin e171 (evalInt_const _ _ 66560) (by decide)
    have hs : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t171 (.const 66560)) (.const 4)) = some 4672 :=
      evalInt_shr ha (evalInt_const _ _ 4) (by decide)
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩)
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t171 (.const 66560)) (.const 4)) (.const 16320)) = some 4672 :=
      evalInt_ibin hs (evalInt_const _ _ 16320) (by decide)
    exact evalInt_cvt hand (by decide)

private theorem eval_wgmma_desc_or {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {x : SymTerm} {v c out : ℤ} (hx : evalInt env M₀ x = some v)
    (hcalc : ((Fn2.ibin .and ⟨.u, .w32⟩).eval
      (((Fn2.shl ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.u, .w32⟩).eval
          (((Fn1.lo .b64).eval
            (((Fn2.ibin .or ⟨.b, .w64⟩).eval v c).getD 0)).getD 0) 16383).getD 0) 4).getD 0)
      4294967168) = some out) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app2 (.shl ⟨.u, .w32⟩)
        (.app2 (.ibin .and ⟨.u, .w32⟩)
          (.app1 (.lo .b64) (.app2 (.ibin .or ⟨.b, .w64⟩) x (.const c)))
          (.const 16383))
        (.const 4))
      (.const 4294967168)) = some out := by
  have h1 : evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w64⟩) x (.const c)) =
      some (((Fn2.ibin .or ⟨.b, .w64⟩).eval v c).getD 0) :=
    evalInt_ibin hx (evalInt_const _ _ c) (by simp [Fn2.eval, IBin.eval])
  have h2 : evalInt env M₀ (.app1 (.lo .b64) (.app2 (.ibin .or ⟨.b, .w64⟩) x (.const c))) =
      some (((Fn1.lo .b64).eval (((Fn2.ibin .or ⟨.b, .w64⟩).eval v c).getD 0)).getD 0) :=
    evalInt_lo h1 (by simp [Fn1.eval])
  have h3 : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app1 (.lo .b64) (.app2 (.ibin .or ⟨.b, .w64⟩) x (.const c))) (.const 16383)) =
      some (((Fn2.ibin .and ⟨.u, .w32⟩).eval
        (((Fn1.lo .b64).eval (((Fn2.ibin .or ⟨.b, .w64⟩).eval v c).getD 0)).getD 0) 16383).getD 0) :=
    evalInt_ibin h2 (evalInt_const _ _ 16383) (by simp [Fn2.eval, IBin.eval])
  have h4 : evalInt env M₀ (.app2 (.shl ⟨.u, .w32⟩)
      (.app2 (.ibin .and ⟨.u, .w32⟩)
        (.app1 (.lo .b64) (.app2 (.ibin .or ⟨.b, .w64⟩) x (.const c))) (.const 16383)) (.const 4)) =
      some (((Fn2.shl ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.u, .w32⟩).eval
          (((Fn1.lo .b64).eval (((Fn2.ibin .or ⟨.b, .w64⟩).eval v c).getD 0)).getD 0) 16383).getD 0) 4).getD 0) :=
    evalInt_shl h3 (evalInt_const _ _ 4) (by simp [Fn2.eval])
  exact evalInt_ibin h4 (evalInt_const _ _ 4294967168) hcalc

private theorem eval_wgmma_desc_add {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {x : SymTerm} {v c out : ℤ} (hx : evalInt env M₀ x = some v)
    (hcalc : ((Fn2.ibin .and ⟨.u, .w32⟩).eval
      (((Fn2.shl ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.u, .w32⟩).eval
          (((Fn1.lo .b64).eval
            (((Fn2.ibin .add ⟨.s, .w64⟩).eval v c).getD 0)).getD 0) 16383).getD 0) 4).getD 0)
      4294967168) = some out) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app2 (.shl ⟨.u, .w32⟩)
        (.app2 (.ibin .and ⟨.u, .w32⟩)
          (.app1 (.lo .b64) (.app2 (.ibin .add ⟨.s, .w64⟩) x (.const c)))
          (.const 16383))
        (.const 4))
      (.const 4294967168)) = some out := by
  have h1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) x (.const c)) =
      some (((Fn2.ibin .add ⟨.s, .w64⟩).eval v c).getD 0) :=
    evalInt_ibin hx (evalInt_const _ _ c) (by simp [Fn2.eval, IBin.eval])
  have h2 : evalInt env M₀ (.app1 (.lo .b64) (.app2 (.ibin .add ⟨.s, .w64⟩) x (.const c))) =
      some (((Fn1.lo .b64).eval (((Fn2.ibin .add ⟨.s, .w64⟩).eval v c).getD 0)).getD 0) :=
    evalInt_lo h1 (by simp [Fn1.eval])
  have h3 : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app1 (.lo .b64) (.app2 (.ibin .add ⟨.s, .w64⟩) x (.const c))) (.const 16383)) =
      some (((Fn2.ibin .and ⟨.u, .w32⟩).eval
        (((Fn1.lo .b64).eval (((Fn2.ibin .add ⟨.s, .w64⟩).eval v c).getD 0)).getD 0) 16383).getD 0) :=
    evalInt_ibin h2 (evalInt_const _ _ 16383) (by simp [Fn2.eval, IBin.eval])
  have h4 : evalInt env M₀ (.app2 (.shl ⟨.u, .w32⟩)
      (.app2 (.ibin .and ⟨.u, .w32⟩)
        (.app1 (.lo .b64) (.app2 (.ibin .add ⟨.s, .w64⟩) x (.const c))) (.const 16383)) (.const 4)) =
      some (((Fn2.shl ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.u, .w32⟩).eval
          (((Fn1.lo .b64).eval (((Fn2.ibin .add ⟨.s, .w64⟩).eval v c).getD 0)).getD 0) 16383).getD 0) 4).getD 0) :=
    evalInt_shl h3 (evalInt_const _ _ 4) (by simp [Fn2.eval])
  exact evalInt_ibin h4 (evalInt_const _ _ 4294967168) hcalc

private theorem eval_wgmma_desc_base {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {x : SymTerm} {v out : ℤ} (hx : evalInt env M₀ x = some v)
    (hcalc : ((Fn2.ibin .and ⟨.u, .w32⟩).eval
      (((Fn2.shl ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.u, .w32⟩).eval
          (((Fn2.ibin .and ⟨.b, .w32⟩).eval v 4294967295).getD 0) 16383).getD 0) 4).getD 0)
      4294967168) = some out) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app2 (.shl ⟨.u, .w32⟩)
        (.app2 (.ibin .and ⟨.u, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const 4294967295))
          (.const 16383))
        (.const 4))
      (.const 4294967168)) = some out := by
  have h1 : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const 4294967295)) =
      some (((Fn2.ibin .and ⟨.b, .w32⟩).eval v 4294967295).getD 0) :=
    evalInt_ibin hx (evalInt_const _ _ 4294967295) (by simp [Fn2.eval, IBin.eval])
  have h2 : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const 4294967295)) (.const 16383)) =
      some (((Fn2.ibin .and ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.b, .w32⟩).eval v 4294967295).getD 0) 16383).getD 0) :=
    evalInt_ibin h1 (evalInt_const _ _ 16383) (by simp [Fn2.eval, IBin.eval])
  have h3 : evalInt env M₀ (.app2 (.shl ⟨.u, .w32⟩)
      (.app2 (.ibin .and ⟨.u, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const 4294967295)) (.const 16383)) (.const 4)) =
      some (((Fn2.shl ⟨.u, .w32⟩).eval
        (((Fn2.ibin .and ⟨.u, .w32⟩).eval
          (((Fn2.ibin .and ⟨.b, .w32⟩).eval v 4294967295).getD 0) 16383).getD 0) 4).getD 0) :=
    evalInt_shl h2 (evalInt_const _ _ 4) (by simp [Fn2.eval])
  exact evalInt_ibin h3 (evalInt_const _ _ 4294967168) hcalc

private def sQPrologueAddr (j : Nat) : SymTerm :=
  match j with
  | 0 => t173 | 1 => t174 | 2 => t175 | 3 => t176
  | 4 => t177 | 5 => t178 | 6 => t179 | _ => t180

private def sQLoopAddr (j : Nat) : SymTerm :=
  match j with
  | 0 => t173 | 1 => t185 | 2 => t188 | 3 => t190
  | 4 => t177 | 5 => t178 | 6 => t179 | _ => t180

private theorem eval_sQ_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t j : Nat}
    (tv : TidVals env M₀ t) (ht_lo : 128 ≤ t) (ht_hi : t < 384) (hj : j < 8) :
    (∀ addr, evalInt env M₀ (sQPrologueAddr j) = some addr → 66560 ≤ addr ∧ addr + 8192 ≤ 99328) ∧
    (∀ addr, evalInt env M₀ (sQLoopAddr j) = some addr → 66560 ≤ addr ∧ addr + 8192 ≤ 99328) := by
  have e172 := eval_t172 tv ht_lo ht_hi
  by_cases hwg : t < 256
  · simp only [hwg, ↓reduceIte] at e172
    constructor <;> (
      intro addr haddr
      interval_cases j <;> simp only [sQPrologueAddr, sQLoopAddr] at haddr
      all_goals try unfold t173 at haddr
      all_goals try unfold t174 at haddr
      all_goals try unfold t175 at haddr
      all_goals try unfold t176 at haddr
      all_goals try unfold t177 at haddr
      all_goals try unfold t178 at haddr
      all_goals try unfold t179 at haddr
      all_goals try unfold t180 at haddr
      all_goals try unfold t185 at haddr
      all_goals try unfold t188 at haddr
      all_goals try unfold t190 at haddr
      all_goals first
        | (rw [eval_wgmma_desc_or e172 (out := 66560) (by decide), Option.some.injEq] at haddr; omega)
        | (rw [eval_wgmma_desc_add e172 (out := 66560) (by decide), Option.some.injEq] at haddr; omega)
        | (rw [eval_wgmma_desc_add e172 (out := 82944) (by decide), Option.some.injEq] at haddr; omega))
  · simp only [hwg, ↓reduceIte] at e172
    constructor <;> (
      intro addr haddr
      interval_cases j <;> simp only [sQPrologueAddr, sQLoopAddr] at haddr
      all_goals try unfold t173 at haddr
      all_goals try unfold t174 at haddr
      all_goals try unfold t175 at haddr
      all_goals try unfold t176 at haddr
      all_goals try unfold t177 at haddr
      all_goals try unfold t178 at haddr
      all_goals try unfold t179 at haddr
      all_goals try unfold t180 at haddr
      all_goals try unfold t185 at haddr
      all_goals try unfold t188 at haddr
      all_goals try unfold t190 at haddr
      all_goals first
        | (rw [eval_wgmma_desc_or e172 (out := 74752) (by decide), Option.some.injEq] at haddr; omega)
        | (rw [eval_wgmma_desc_add e172 (out := 74752) (by decide), Option.some.injEq] at haddr; omega)
        | (rw [eval_wgmma_desc_add e172 (out := 91136) (by decide), Option.some.injEq] at haddr; omega))

private def sKLoopAddr (j : Nat) : SymTerm :=
  match j with
  | 0 => t184 | 1 => t187 | 2 => t189 | 3 => t191
  | 4 => t192 | 5 => t193 | 6 => t194 | _ => t195

private theorem eval_sK_loop_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n k j : Nat}
    (le : LoopExtra env M₀ n k) (hj : j < 8) :
    ∀ addr, evalInt env M₀ (sKLoopAddr j) = some addr →
      99328 + 32768 * (((k + 1) % 2 : Nat) : ℤ) ≤ addr ∧ addr + 16384 ≤ 132096 + 32768 * (((k + 1) % 2 : Nat) : ℤ) := by
  have hpar : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
  rcases hpar with hs | hs
  · have e12 : evalInt env M₀ t12 = some 0 := by rw [le.ht12, hs]; rfl
    have e183 : evalInt env M₀ t183 = some 71744 := by
      unfold t183
      have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t12 (.const 11)) = some 0 :=
        evalInt_shl e12 (evalInt_const _ _ 11) (by decide)
      exact evalInt_ibin hsh (evalInt_const _ _ 71744) (by decide)
    have e186 : evalInt env M₀ t186 = some 4611686293305366592 := by
      unfold t186; exact evalInt_pack e183 (evalInt_const _ _ 1073741888) (by decide)
    intro addr haddr
    interval_cases j <;> simp only [sKLoopAddr] at haddr
    all_goals try unfold t184 at haddr
    all_goals try unfold t187 at haddr
    all_goals try unfold t189 at haddr
    all_goals try unfold t191 at haddr
    all_goals try unfold t192 at haddr
    all_goals try unfold t193 at haddr
    all_goals try unfold t194 at haddr
    all_goals try unfold t195 at haddr
    all_goals first
      | (rw [eval_wgmma_desc_base e183 (out := 99328) (by decide), Option.some.injEq] at haddr; omega)
      | (rw [eval_wgmma_desc_add e186 (out := 99328) (by decide), Option.some.injEq] at haddr; omega)
      | (rw [eval_wgmma_desc_add e186 (out := 115712) (by decide), Option.some.injEq] at haddr; omega)
  · have e12 : evalInt env M₀ t12 = some 1 := by rw [le.ht12, hs]; rfl
    have e183 : evalInt env M₀ t183 = some 73792 := by
      unfold t183
      have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t12 (.const 11)) = some 2048 :=
        evalInt_shl e12 (evalInt_const _ _ 11) (by decide)
      exact evalInt_ibin hsh (evalInt_const _ _ 71744) (by decide)
    have e186 : evalInt env M₀ t186 = some 4611686293305368640 := by
      unfold t186; exact evalInt_pack e183 (evalInt_const _ _ 1073741888) (by decide)
    intro addr haddr
    interval_cases j <;> simp only [sKLoopAddr] at haddr
    all_goals try unfold t184 at haddr
    all_goals try unfold t187 at haddr
    all_goals try unfold t189 at haddr
    all_goals try unfold t191 at haddr
    all_goals try unfold t192 at haddr
    all_goals try unfold t193 at haddr
    all_goals try unfold t194 at haddr
    all_goals try unfold t195 at haddr
    all_goals first
      | (rw [eval_wgmma_desc_base e183 (out := 132096) (by decide), Option.some.injEq] at haddr; omega)
      | (rw [eval_wgmma_desc_add e186 (out := 132096) (by decide), Option.some.injEq] at haddr; omega)
      | (rw [eval_wgmma_desc_add e186 (out := 148480) (by decide), Option.some.injEq] at haddr; omega)

private def sVLoopAddr (j : Nat) : SymTerm :=
  match j with
  | 0 => t197 | 1 => t199 | 2 => t200 | 3 => t201
  | 4 => t202 | 5 => t203 | 6 => t204 | _ => t205

private def sVEpiAddr (j : Nat) : SymTerm :=
  match j with
  | 0 => t207 | 1 => t213 | 2 => t214 | 3 => t215
  | 4 => t216 | 5 => t217 | 6 => t218 | _ => t219

private theorem eval_sV_loop_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n k j : Nat}
    (le : LoopExtra env M₀ n k) (hj : j < 8) :
    ∀ addr, evalInt env M₀ (sVLoopAddr j) = some addr →
      1024 + 32768 * ((k % 2 : Nat) : ℤ) ≤ addr ∧ addr + 18432 ≤ 33792 + 32768 * ((k % 2 : Nat) : ℤ) := by
  have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hpar with hs | hs
  · have e9 : evalInt env M₀ t9 = some 0 := by rw [le.ht9, hs]; rfl
    have e196 : evalInt env M₀ t196 = some 67108928 := by
      unfold t196
      have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t9 (.const 11)) = some 0 :=
        evalInt_shl e9 (evalInt_const _ _ 11) (by decide)
      exact evalInt_ibin hsh (evalInt_const _ _ 67108928) (by decide)
    have e198 : evalInt env M₀ t198 = some 4611686293372403776 := by
      unfold t198; exact evalInt_pack e196 (evalInt_const _ _ 1073741888) (by decide)
    intro addr haddr
    interval_cases j <;> simp only [sVLoopAddr] at haddr
    · have he : evalInt env M₀ t197 = some 1024 := eval_wgmma_desc_base e196 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t199 = some 3072 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t200 = some 5120 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t201 = some 7168 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t202 = some 9216 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t203 = some 11264 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t204 = some 13312 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t205 = some 15360 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
  · have e9 : evalInt env M₀ t9 = some 1 := by rw [le.ht9, hs]; rfl
    have e196 : evalInt env M₀ t196 = some 67110976 := by
      unfold t196
      have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t9 (.const 11)) = some 2048 :=
        evalInt_shl e9 (evalInt_const _ _ 11) (by decide)
      exact evalInt_ibin hsh (evalInt_const _ _ 67108928) (by decide)
    have e198 : evalInt env M₀ t198 = some 4611686293372405824 := by
      unfold t198; exact evalInt_pack e196 (evalInt_const _ _ 1073741888) (by decide)
    intro addr haddr
    interval_cases j <;> simp only [sVLoopAddr] at haddr
    · have he : evalInt env M₀ t197 = some 33792 := eval_wgmma_desc_base e196 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t199 = some 35840 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t200 = some 37888 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t201 = some 39936 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t202 = some 41984 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t203 = some 44032 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t204 = some 46080 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t205 = some 48128 := eval_wgmma_desc_add e198 (by decide)
      rw [he, Option.some.injEq] at haddr; omega

private theorem eval_sV_epi_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n j : Nat}
    (oe : OuterExtra env M₀ n) (hj : j < 8) :
    ∀ addr, evalInt env M₀ (sVEpiAddr j) = some addr →
      1024 + 32768 * (((n - 1) % 2 : Nat) : ℤ) ≤ addr ∧ addr + 18432 ≤ 33792 + 32768 * (((n - 1) % 2 : Nat) : ℤ) := by
  have hpar : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
  rcases hpar with hs | hs
  · have e116 : evalInt env M₀ t116 = some 0 := by rw [oe.ht116, hs]; rfl
    have e206 : evalInt env M₀ t206 = some 67108928 := by
      unfold t206
      have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t116 (.const 11)) = some 0 :=
        evalInt_shl e116 (evalInt_const _ _ 11) (by decide)
      exact evalInt_ibin hsh (evalInt_const _ _ 67108928) (by decide)
    have e212 : evalInt env M₀ t212 = some 4611686293372403776 := by
      unfold t212; exact evalInt_pack e206 (evalInt_const _ _ 1073741888) (by decide)
    intro addr haddr
    interval_cases j <;> simp only [sVEpiAddr] at haddr
    · have he : evalInt env M₀ t207 = some 1024 := eval_wgmma_desc_base e206 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t213 = some 3072 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t214 = some 5120 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t215 = some 7168 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t216 = some 9216 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t217 = some 11264 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t218 = some 13312 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t219 = some 15360 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
  · have e116 : evalInt env M₀ t116 = some 1 := by rw [oe.ht116, hs]; rfl
    have e206 : evalInt env M₀ t206 = some 67110976 := by
      unfold t206
      have hsh : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t116 (.const 11)) = some 2048 :=
        evalInt_shl e116 (evalInt_const _ _ 11) (by decide)
      exact evalInt_ibin hsh (evalInt_const _ _ 67108928) (by decide)
    have e212 : evalInt env M₀ t212 = some 4611686293372405824 := by
      unfold t212; exact evalInt_pack e206 (evalInt_const _ _ 1073741888) (by decide)
    intro addr haddr
    interval_cases j <;> simp only [sVEpiAddr] at haddr
    · have he : evalInt env M₀ t207 = some 33792 := eval_wgmma_desc_base e206 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t213 = some 35840 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t214 = some 37888 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t215 = some 39936 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t216 = some 41984 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t217 = some 44032 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t218 = some 46080 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega
    · have he : evalInt env M₀ t219 = some 48128 := eval_wgmma_desc_add e212 (by decide)
      rw [he, Option.some.injEq] at haddr; omega

/-! ### 3.5 `sO` Swizzled Write Addresses (`t264..t318`) & Algebraic Injectivity -/

private def sORowBase (r : Nat) : Nat :=
  2048 * (r / 32) + 128 * (r % 16) + 16 * ((r / 16) % 2)

private def sOSwiz (x : Nat) : Nat :=
  (((x >>> 3) &&& 112) ^^^ x)

private def sOAddr (s t p : Nat) : Nat :=
  let w := (t - 128) / 32
  let row4 := (t % 32) / 4
  let lane4 := t % 4
  let pHi := p / 2
  let pLo := p % 2
  let row := 32 * w + 8 * pHi + row4
  sOSwiz (sORowBase row + 66560 + 32 * (s % 4)) + 16384 * (s / 4) + 4 * lane4 + 2 * pLo

private theorem sOSwiz_bit_above7 (x i : Nat) (hi : 7 ≤ i) :
    (sOSwiz x).testBit i = x.testBit i := by
  unfold sOSwiz
  rw [Nat.testBit_xor, Nat.testBit_and]
  have h112 : (112 : Nat).testBit i = false := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have : 112 < 2 ^ i := lt_of_lt_of_le (by decide : 112 < 2 ^ 7) (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.div_eq_of_lt this]; rfl
  simp [h112]

private theorem sOSwiz_bit_below4 (x i : Nat) (hi : i < 4) :
    (sOSwiz x).testBit i = x.testBit i := by
  unfold sOSwiz
  rw [Nat.testBit_xor, Nat.testBit_and]
  have h112 : (112 : Nat).testBit i = false := by interval_cases i <;> decide
  simp [h112]

private theorem sOSwiz_div128 (x : Nat) : sOSwiz x / 128 = x / 128 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  exact sOSwiz_bit_above7 x (i + 7) (by omega)

private theorem sOSwiz_mod16 (x : Nat) : sOSwiz x % 16 = x % 16 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 4
  · simp [hi, sOSwiz_bit_below4 x i hi]
  · simp [hi]

private theorem sOSwiz_invol (x : Nat) : sOSwiz (sOSwiz x) = x := by
  have hmask : ((sOSwiz x >>> 3) &&& 112) = ((x >>> 3) &&& 112) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hi : i < 7
    · by_cases hi4 : 4 ≤ i
      · rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, sOSwiz_bit_above7 x (3 + i) (by omega)]
      · have h112 : (112 : Nat).testBit i = false := by interval_cases i <;> decide
        simp [h112]
    · have h112 : (112 : Nat).testBit i = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 112 < 2 ^ i := lt_of_lt_of_le (by decide : 112 < 2 ^ 7) (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.div_eq_of_lt this]; rfl
      simp [h112]
  change (((sOSwiz x >>> 3) &&& 112) ^^^ sOSwiz x) = x
  rw [hmask]
  unfold sOSwiz
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_xor]

private theorem sOAddr_swiz_props (r sl : Nat) (hr : r < 256) (hsl : sl < 4) :
    let x := sORowBase r + 66560 + 32 * sl
    66560 ≤ sOSwiz x ∧ sOSwiz x + 16 ≤ 82944 ∧ sOSwiz x % 16 = 0 := by
  dsimp only [sORowBase]
  set x := 2048 * (r / 32) + 128 * (r % 16) + 16 * (r / 16 % 2) + 66560 + 32 * sl
  have hx_lo : 66560 ≤ x := by omega
  have hx_hi : x < 82944 := by omega
  have hx_m : x % 16 = 0 := by omega
  have hsd := sOSwiz_div128 x
  have hsm := sOSwiz_mod16 x
  omega

private theorem sORowBase_inj {r₁ r₂ sl₁ sl₂ : Nat}
    (hr₁ : r₁ < 256) (hr₂ : r₂ < 256) (hsl₁ : sl₁ < 4) (hsl₂ : sl₂ < 4)
    (heq : sORowBase r₁ + 66560 + 32 * sl₁ = sORowBase r₂ + 66560 + 32 * sl₂) :
    r₁ = r₂ ∧ sl₁ = sl₂ := by
  dsimp only [sORowBase] at heq
  have hd32 : r₁ / 32 = r₂ / 32 := by omega
  have hm16 : r₁ % 16 = r₂ % 16 := by omega
  have hd16 : (r₁ / 16) % 2 = (r₂ / 16) % 2 := by omega
  have hsl : sl₁ = sl₂ := by omega
  exact ⟨by omega, hsl⟩

private theorem sOAddr_props (s t p : Nat) (hs : s < 8) (ht_lo : 128 ≤ t) (ht_hi : t < 384) (hp : p < 8) :
    66560 ≤ sOAddr s t p ∧ sOAddr s t p + 2 ≤ 99328 ∧ sOAddr s t p % 2 = 0 := by
  dsimp only [sOAddr]
  have hrow : 32 * ((t - 128) / 32) + 8 * (p / 2) + t % 32 / 4 < 256 := by omega
  have hsw := sOAddr_swiz_props (32 * ((t - 128) / 32) + 8 * (p / 2) + t % 32 / 4) (s % 4) hrow (by omega)
  dsimp only at hsw
  set sw := sOSwiz (sORowBase (32 * ((t - 128) / 32) + 8 * (p / 2) + t % 32 / 4) + 66560 + 32 * (s % 4))
  have hs4 : s / 4 ≤ 1 := by omega
  have hl4 : t % 4 < 4 := by omega
  have hp2 : p % 2 < 2 := by omega
  omega

private theorem sOAddr_injective {s₁ t₁ p₁ s₂ t₂ p₂ : Nat}
    (hs₁ : s₁ < 8) (ht₁l : 128 ≤ t₁) (ht₁h : t₁ < 384) (hp₁ : p₁ < 8)
    (hs₂ : s₂ < 8) (ht₂l : 128 ≤ t₂) (ht₂h : t₂ < 384) (hp₂ : p₂ < 8)
    (heq : sOAddr s₁ t₁ p₁ = sOAddr s₂ t₂ p₂) :
    s₁ = s₂ ∧ t₁ = t₂ ∧ p₁ = p₂ := by
  dsimp only [sOAddr] at heq
  set r₁ := 32 * ((t₁ - 128) / 32) + 8 * (p₁ / 2) + t₁ % 32 / 4
  set r₂ := 32 * ((t₂ - 128) / 32) + 8 * (p₂ / 2) + t₂ % 32 / 4
  have hr₁ : r₁ < 256 := by omega
  have hr₂ : r₂ < 256 := by omega
  have hsw₁ := sOAddr_swiz_props r₁ (s₁ % 4) hr₁ (by omega)
  have hsw₂ := sOAddr_swiz_props r₂ (s₂ % 4) hr₂ (by omega)
  dsimp only at hsw₁ hsw₂
  set x₁ := sORowBase r₁ + 66560 + 32 * (s₁ % 4)
  set x₂ := sORowBase r₂ + 66560 + 32 * (s₂ % 4)
  set sw₁ := sOSwiz x₁
  set sw₂ := sOSwiz x₂
  set sh₁ := s₁ / 4; set sh₂ := s₂ / 4
  set l₁ := t₁ % 4; set l₂ := t₂ % 4
  set pl₁ := p₁ % 2; set pl₂ := p₂ % 2
  have hparts : l₁ = l₂ ∧ pl₁ = pl₂ ∧ sh₁ = sh₂ ∧ sw₁ = sw₂ := by
    have hsh₁ : sh₁ ≤ 1 := by omega
    have hsh₂ : sh₂ ≤ 1 := by omega
    have hl₁ : l₁ < 4 := by omega
    have hl₂ : l₂ < 4 := by omega
    have hpl₁ : pl₁ < 2 := by omega
    have hpl₂ : pl₂ < 2 := by omega
    clear hr₁ hr₂ hs₁ hs₂ ht₁l ht₁h ht₂l ht₂h hp₁ hp₂
    omega
  rcases hparts with ⟨hl_eq, hpl_eq, hsh_eq, hsw_eq⟩
  have hx_eq : x₁ = x₂ := by
    have := congrArg sOSwiz hsw_eq
    rwa [sOSwiz_invol, sOSwiz_invol] at this
  obtain ⟨hr_eq, hsl_eq⟩ := sORowBase_inj hr₁ hr₂ (by omega) (by omega) hx_eq
  have htp : (t₁ - 128) / 32 = (t₂ - 128) / 32 ∧ p₁ / 2 = p₂ / 2 ∧ t₁ % 32 / 4 = t₂ % 32 / 4 := by
    change 32 * ((t₁ - 128) / 32) + 8 * (p₁ / 2) + t₁ % 32 / 4 =
      32 * ((t₂ - 128) / 32) + 8 * (p₂ / 2) + t₂ % 32 / 4 at hr_eq
    clear hsw₁ hsw₂ hsw_eq hx_eq heq hsl_eq
    omega
  refine ⟨?_, ?_, ?_⟩
  · change s₁ / 4 = s₂ / 4 at hsh_eq; omega
  · change t₁ % 4 = t₂ % 4 at hl_eq
    clear hsw₁ hsw₂ hsw_eq hx_eq heq hr_eq hsl_eq hsh_eq hpl_eq hs₁ hs₂ hp₁ hp₂
    omega
  · change p₁ % 2 = p₂ % 2 at hpl_eq; omega

private theorem eval_sO_rowBase_generic {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {x : SymTerm} {r : Nat} (hx : evalInt env M₀ x = some (r : ℤ)) (hr : r < 256) :
    let e223 := SymTerm.app2 (.ibin .add ⟨.s, .w16⟩) x (.app2 (.shr ⟨.u, .w16⟩) x (.const 12))
    let e224 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.mulWide ⟨.s, .w16⟩)
        (.app2 (.shr ⟨.s, .w16⟩)
          (.app2 (.ibin .add ⟨.s, .w16⟩) x (.app2 (.shr ⟨.u, .w16⟩) x (.const 11)))
          (.const 5))
        (.const 1024))
      (.app2 (.mulWide ⟨.s, .w16⟩)
        (.app2 (.ibin .sub ⟨.s, .w16⟩) x (.app2 (.ibin .and ⟨.b, .w16⟩) e223 (.const 65520)))
        (.const 64))
    let e225 := SymTerm.app2 (.shr ⟨.u, .w16⟩) e223 (.const 4)
    let e226 := SymTerm.app1 (.cvt true .w8 true .w16 .w16)
      (.app2 (.ibin .sub ⟨.s, .w16⟩) e225
        (.app2 (.ibin .and ⟨.b, .w16⟩)
          (.app2 (.ibin .add ⟨.s, .w16⟩) e225 (.app2 (.shr ⟨.u, .w16⟩) e223 (.const 15)))
          (.const 254)))
    let e227 := SymTerm.app2 (.shl ⟨.b, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) e224 (.app2 (.mulWide ⟨.s, .w16⟩) e226 (.const 8)))
      (.const 1)
    evalInt env M₀ e227 = some ((sORowBase r : Nat) : ℤ) := by
  intro e223 e224 e225 e226 e227
  have he223 : evalInt env M₀ e223 = some (r : ℤ) := by
    have hsh : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) x (.const 12)) = some 0 :=
      evalInt_shr hx (evalInt_const _ _ 12) (by
        simp only [Fn2.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
          show min (Int.toNat 12) 16 = 12 by decide, Option.some.injEq]; omega)
    exact evalInt_ibin hx hsh (by
      simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
      split_ifs <;> omega)
  have hand1 : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) e223 (.const 65520)) = some (((r / 16) * 16 : Nat) : ℤ) := by
    refine evalInt_ibin he223 (evalInt_const _ _ 65520) ?_
    simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
      Option.map_some, Option.some.injEq]
    have hbit : r &&& 65520 = (r / 16) * 16 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 4
      · have h1 : (65520 : Nat).testBit i = false := by interval_cases i <;> decide
        have h2 : ((r / 16) * 16).testBit i = false := by
          rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.mul_comm, Nat.testBit_two_pow_mul]
          simp [show ¬(4 ≤ i) by omega]
        rw [h1, h2, Bool.and_false]
      · by_cases hi8 : i < 8
        · have h1 : (65520 : Nat).testBit i = true := by interval_cases i <;> decide
          rw [h1, Bool.and_true, show (16 : Nat) = 2 ^ 4 from rfl, Nat.mul_comm, Nat.testBit_two_pow_mul]
          simp only [show 4 ≤ i by omega, decide_true, Bool.true_and, Nat.testBit_div_two_pow, show i - 4 + 4 = i by omega]
        · have hlt : ∀ a b : Nat, a < 2 ^ b → a.testBit b = false := by
            intro a b hab; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hab]; rfl
          have h1 : r.testBit i = false := hlt r i (lt_of_lt_of_le (show r < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
          have h2 : ((r / 16) * 16).testBit i = false := hlt _ i (lt_of_lt_of_le (show (r / 16) * 16 < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [h1, h2, Bool.false_and]
    have hr16 : ((r : ℤ) % 2 ^ 16).toNat = r := by omega
    have hm16 : ((65520 : ℤ) % 2 ^ 16).toNat = 65520 := by decide
    rw [hr16, hm16, hbit]
    omega
  have he224 : evalInt env M₀ e224 = some (((r / 32) * 1024 + (r % 16) * 64 : Nat) : ℤ) := by
    have hsh11 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) x (.const 11)) = some 0 :=
      evalInt_shr hx (evalInt_const _ _ 11) (by
        simp only [Fn2.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
          show min (Int.toNat 11) 16 = 11 by decide, Option.some.injEq]; omega)
    have hadd1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) x (.app2 (.shr ⟨.u, .w16⟩) x (.const 11))) = some (r : ℤ) :=
      evalInt_ibin hx hsh11 (by
        simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
        split_ifs <;> omega)
    have hsh5 : evalInt env M₀ (.app2 (.shr ⟨.s, .w16⟩)
        (.app2 (.ibin .add ⟨.s, .w16⟩) x (.app2 (.shr ⟨.u, .w16⟩) x (.const 11))) (.const 5)) = some ((r / 32 : Nat) : ℤ) :=
      evalInt_shr hadd1 (evalInt_const _ _ 5) (by
        simp only [Fn2.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, show min (Int.toNat 5) 16 = 5 by decide,
          Option.some.injEq]; split_ifs <;> omega)
    have hmw1 : evalInt env M₀ (.app2 (.mulWide ⟨.s, .w16⟩)
        (.app2 (.shr ⟨.s, .w16⟩) (.app2 (.ibin .add ⟨.s, .w16⟩) x (.app2 (.shr ⟨.u, .w16⟩) x (.const 11))) (.const 5))
        (.const 1024)) = some (((r / 32) * 1024 : Nat) : ℤ) :=
      evalInt_mulWide hsh5 (evalInt_const _ _ 1024) (by
        simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, show ¬(Width.w16 = Width.w64) by decide,
          ↓reduceIte, Option.some.injEq]
        rw [toSigned_w16_nonneg _ (by omega) (by omega), toSigned_w16_nonneg _ (by omega) (by omega)]; omega)
    have hsub1 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) x (.app2 (.ibin .and ⟨.b, .w16⟩) e223 (.const 65520))) =
        some ((r % 16 : Nat) : ℤ) :=
      evalInt_ibin hx hand1 (by
        simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
        split_ifs <;> omega)
    have hmw2 : evalInt env M₀ (.app2 (.mulWide ⟨.s, .w16⟩)
        (.app2 (.ibin .sub ⟨.s, .w16⟩) x (.app2 (.ibin .and ⟨.b, .w16⟩) e223 (.const 65520))) (.const 64)) =
        some (((r % 16) * 64 : Nat) : ℤ) :=
      evalInt_mulWide hsub1 (evalInt_const _ _ 64) (by
        simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, show ¬(Width.w16 = Width.w64) by decide,
          ↓reduceIte, Option.some.injEq]
        rw [toSigned_w16_nonneg _ (by omega) (by omega), toSigned_w16_nonneg _ (by omega) (by omega)]; omega)
    exact evalInt_ibin hmw1 hmw2 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
      split_ifs <;> omega)
  have he225 : evalInt env M₀ e225 = some ((r / 16 : Nat) : ℤ) :=
    evalInt_shr he223 (evalInt_const _ _ 4) (by
      simp only [Fn2.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
        show min (Int.toNat 4) 16 = 4 by decide, Option.some.injEq]; omega)
  have he226 : evalInt env M₀ e226 = some (((r / 16) % 2 : Nat) : ℤ) := by
    have hsh15 : evalInt env M₀ (.app2 (.shr ⟨.u, .w16⟩) e223 (.const 15)) = some 0 :=
      evalInt_shr he223 (evalInt_const _ _ 15) (by
        simp only [Fn2.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
          show min (Int.toNat 15) 16 = 15 by decide, Option.some.injEq]; omega)
    have hadd2 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w16⟩) e225 (.app2 (.shr ⟨.u, .w16⟩) e223 (.const 15))) =
        some ((r / 16 : Nat) : ℤ) :=
      evalInt_ibin he225 hsh15 (by
        simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
        split_ifs <;> omega)
    have hand2 : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩)
        (.app2 (.ibin .add ⟨.s, .w16⟩) e225 (.app2 (.shr ⟨.u, .w16⟩) e223 (.const 15))) (.const 254)) =
        some ((((r / 16) / 2) * 2 : Nat) : ℤ) := by
      refine evalInt_ibin hadd2 (evalInt_const _ _ 254) ?_
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
        Option.map_some, Option.some.injEq]
      set q := r / 16
      have hq : q < 16 := by omega
      have hbit : q &&& 254 = (q / 2) * 2 := by interval_cases q <;> decide
      have hq16 : ((q : ℤ) % 2 ^ 16).toNat = q := by omega
      have h254 : ((254 : ℤ) % 2 ^ 16).toNat = 254 := by decide
      rw [hq16, h254, hbit]
      omega
    have hsub2 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) e225
        (.app2 (.ibin .and ⟨.b, .w16⟩)
          (.app2 (.ibin .add ⟨.s, .w16⟩) e225 (.app2 (.shr ⟨.u, .w16⟩) e223 (.const 15))) (.const 254))) =
        some (((r / 16) % 2 : Nat) : ℤ) :=
      evalInt_ibin he225 hand2 (by
        simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
        split_ifs <;> omega)
    exact evalInt_cvt hsub2 (by
      simp only [Fn1.eval, toSigned, Width.bits, ↓reduceIte, Option.some.injEq]; split_ifs <;> omega)
  have hmw3 : evalInt env M₀ (.app2 (.mulWide ⟨.s, .w16⟩) e226 (.const 8)) = some ((((r / 16) % 2) * 8 : Nat) : ℤ) :=
    evalInt_mulWide he226 (evalInt_const _ _ 8) (by
      simp only [Fn2.eval, ITy.read, Width.bits, Width.dbl, show ¬(Width.w16 = Width.w64) by decide,
        ↓reduceIte, Option.some.injEq]
      rw [toSigned_w16_nonneg _ (by omega) (by omega), toSigned_w16_nonneg _ (by omega) (by omega)]; omega)
  have hadd3 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) e224 (.app2 (.mulWide ⟨.s, .w16⟩) e226 (.const 8))) =
      some (((r / 32) * 1024 + (r % 16) * 64 + ((r / 16) % 2) * 8 : Nat) : ℤ) :=
    evalInt_ibin he224 hmw3 (by
      simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
      split_ifs <;> omega)
  exact evalInt_shl hadd3 (evalInt_const _ _ 1) (by
    simp only [Fn2.eval, Width.bits, show min (Int.toNat 1) 32 = 1 by decide, Option.some.injEq, sORowBase]; omega)

private theorem eval_sO_swiz_generic {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {rb : SymTerm} {v c : Nat} (hrb : evalInt env M₀ rb = some (v : ℤ))
    (hv : v < 16384) (hc : 66560 ≤ c ∧ c ≤ 66656) :
    let eadd := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) rb (.const (c : ℤ))
    let esw := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩)
      (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) eadd (.const 3)) (.const 112)) eadd
    evalInt env M₀ esw = some ((sOSwiz (v + c) : Nat) : ℤ) := by
  intro eadd esw
  have h1 : evalInt env M₀ eadd = some ((v + c : Nat) : ℤ) :=
    evalInt_ibin hrb (evalInt_const _ _ (c : ℤ)) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
      split_ifs <;> omega)
  have h2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) eadd (.const 3)) = some (((v + c) >>> 3 : Nat) : ℤ) :=
    evalInt_shr h1 (evalInt_const _ _ 3) (by
      simp only [Fn2.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
        show min (Int.toNat 3) 32 = 3 by decide, Option.some.injEq, Nat.shiftRight_eq_div_pow]; omega)
  have h3 : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) eadd (.const 3)) (.const 112)) =
      some ((((v + c) >>> 3) &&& 112 : Nat) : ℤ) :=
    evalInt_ibin h2 (evalInt_const _ _ 112) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
        Option.map_some, Option.some.injEq]
      have hsh_lt : (v + c) >>> 3 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
      have hsh_mod : ((((v + c) >>> 3 : Nat) : ℤ) % 2 ^ 32).toNat = (v + c) >>> 3 := by omega
      have h112_mod : ((112 : ℤ) % 2 ^ 32).toNat = 112 := by decide
      rw [hsh_mod, h112_mod]
      have : ((v + c) >>> 3) &&& 112 ≤ 112 := Nat.and_le_right
      omega)
  refine evalInt_ibin h3 h1 ?_
  simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have hle112 : ((v + c) >>> 3) &&& 112 ≤ 112 := Nat.and_le_right
  have hm1 : (((((v + c) >>> 3) &&& 112 : Nat) : ℤ) % 2 ^ 32).toNat = ((v + c) >>> 3) &&& 112 := by omega
  have hm2 : (((v + c : Nat) : ℤ) % 2 ^ 32).toNat = v + c := by omega
  rw [hm1, hm2]
  have hsd := sOSwiz_div128 (v + c)
  have : sOSwiz (v + c) < 2 ^ 32 := by omega
  simpa [sOSwiz] using Int.emod_eq_of_lt (Int.natCast_nonneg (sOSwiz (v + c))) (by omega)

private theorem eval_sO_selp8 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {p : Nat} (hp_var : env .accessPart = some (.int (p : ℤ))) (hp : p < 8)
    {b0 b1 b2 b3 : SymTerm} {v0 v1 v2 v3 l0 l1 : Nat}
    (hb0 : evalInt env M₀ b0 = some (v0 : ℤ))
    (hb1 : evalInt env M₀ b1 = some (v1 : ℤ))
    (hb2 : evalInt env M₀ b2 = some (v2 : ℤ))
    (hb3 : evalInt env M₀ b3 = some (v3 : ℤ))
    (hl0 : evalInt env M₀ t231 = some (l0 : ℤ))
    (hl1 : evalInt env M₀ t233 = some (l1 : ℤ))
    (hv : v0 < 100000 ∧ v1 < 100000 ∧ v2 < 100000 ∧ v3 < 100000 ∧ l0 < 16 ∧ l1 < 16) :
    let tail := SymTerm.app3 .selp t244 (.app2 (.ibin .add ⟨.u, .w32⟩) b2 t231)
      (.app3 .selp t253 (.app2 (.ibin .add ⟨.u, .w32⟩) b2 t233)
        (.app3 .selp t254 (.app2 (.ibin .add ⟨.u, .w32⟩) b3 t231)
          (.app2 (.ibin .add ⟨.u, .w32⟩) b3 t233)))
    let full := SymTerm.app3 .selp t220 (.app2 (.ibin .add ⟨.u, .w32⟩) b0 t231)
      (.app3 .selp t232 (.app2 (.ibin .add ⟨.u, .w32⟩) b0 t233)
        (.app3 .selp t234 (.app2 (.ibin .add ⟨.u, .w32⟩) b1 t231)
          (.app3 .selp t243 (.app2 (.ibin .add ⟨.u, .w32⟩) b1 t233) tail)))
    evalInt env M₀ full = some
      (((match p / 2 with | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3) + (if p % 2 = 0 then l0 else l1) : Nat) : ℤ) := by
  intro tail full
  have hvp : evalInt env M₀ (.var .accessPart) = some (p : ℤ) := evalInt_var_int hp_var
  have mkP : ∀ c : Nat, c < 8 → evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var .accessPart) (.const (c : ℤ))) =
      some (if p = c then 1 else 0) := fun c hc => by
    rw [evalInt_setp_s hvp (evalInt_const _ _ (c : ℤ)) (toSigned_w64_nonneg _ (by omega) (by omega))
      (toSigned_w64_nonneg _ (by omega) (by omega))]
    simp [Cmp.eval]
  have mkAdd : ∀ {b l : SymTerm} {vb vl : Nat},
      evalInt env M₀ b = some (vb : ℤ) → evalInt env M₀ l = some (vl : ℤ) → vb < 100000 → vl < 16 →
      evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) b l) = some ((vb + vl : Nat) : ℤ) :=
    fun hb hl hvb hvl => evalInt_ibin hb hl (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
        Option.map_some, Option.some.injEq]; omega)
  have e220 : evalInt env M₀ t220 = some (if p = 0 then 1 else 0) := mkP 0 (by omega)
  have e232 : evalInt env M₀ t232 = some (if p = 1 then 1 else 0) := mkP 1 (by omega)
  have e234 : evalInt env M₀ t234 = some (if p = 2 then 1 else 0) := mkP 2 (by omega)
  have e243 : evalInt env M₀ t243 = some (if p = 3 then 1 else 0) := mkP 3 (by omega)
  have e244 : evalInt env M₀ t244 = some (if p = 4 then 1 else 0) := mkP 4 (by omega)
  have e253 : evalInt env M₀ t253 = some (if p = 5 then 1 else 0) := mkP 5 (by omega)
  have e254 : evalInt env M₀ t254 = some (if p = 6 then 1 else 0) := mkP 6 (by omega)
  have ha00 := mkAdd hb0 hl0 hv.1 hv.2.2.2.2.1
  have ha01 := mkAdd hb0 hl1 hv.1 hv.2.2.2.2.2
  have ha10 := mkAdd hb1 hl0 hv.2.1 hv.2.2.2.2.1
  have ha11 := mkAdd hb1 hl1 hv.2.1 hv.2.2.2.2.2
  have ha20 := mkAdd hb2 hl0 hv.2.2.1 hv.2.2.2.2.1
  have ha21 := mkAdd hb2 hl1 hv.2.2.1 hv.2.2.2.2.2
  have ha30 := mkAdd hb3 hl0 hv.2.2.2.1 hv.2.2.2.2.1
  have ha31 := mkAdd hb3 hl1 hv.2.2.2.1 hv.2.2.2.2.2
  have hs6 := evalInt_selp e254 ha30 ha31
  have hs5 := evalInt_selp e253 ha21 hs6
  have hs4 := evalInt_selp e244 ha20 hs5
  have hs3 := evalInt_selp e243 ha11 hs4
  have hs2 := evalInt_selp e234 ha10 hs3
  have hs1 := evalInt_selp e232 ha01 hs2
  have hs0 := evalInt_selp e220 ha00 hs1
  rw [hs0]; congr 1; interval_cases p <;> simp

private theorem sOAddr_eq_lo (s t p : Nat) (hs : s < 4) (hp : p < 8) :
    let w := (t - 128) / 32
    let row4 := (t % 32) / 4
    let lane4 := t % 4
    (match p / 2 with
     | 0 => sOSwiz (sORowBase (32 * w + row4) + (66560 + 32 * s))
     | 1 => sOSwiz (sORowBase (32 * w + 8 + row4) + (66560 + 32 * s))
     | 2 => sOSwiz (sORowBase (32 * w + 16 + row4) + (66560 + 32 * s))
     | _ => sOSwiz (sORowBase (32 * w + 24 + row4) + (66560 + 32 * s))) +
      (if p % 2 = 0 then 4 * lane4 else 4 * lane4 + 2) = sOAddr s t p := by
  dsimp only [sOAddr]
  have hsdiv : s / 4 = 0 := Nat.div_eq_of_lt hs
  have hsmod : s % 4 = s := Nat.mod_eq_of_lt hs
  rw [hsdiv, hsmod]
  interval_cases p <;>
    (simp only [Nat.reduceDiv, Nat.reduceMod, Nat.mul_zero, Nat.mul_one, Nat.add_zero, ↓reduceIte,
      Nat.add_assoc]; try rfl)

private theorem sOAddr_eq_hi (s t p : Nat) (hs1 : 4 ≤ s) (hs2 : s < 8) (hp : p < 8) :
    let w := (t - 128) / 32
    let row4 := (t % 32) / 4
    let lane4 := t % 4
    (match p / 2 with
     | 0 => sOSwiz (sORowBase (32 * w + row4) + (66560 + 32 * (s - 4))) + 16384
     | 1 => sOSwiz (sORowBase (32 * w + 8 + row4) + (66560 + 32 * (s - 4))) + 16384
     | 2 => sOSwiz (sORowBase (32 * w + 16 + row4) + (66560 + 32 * (s - 4))) + 16384
     | _ => sOSwiz (sORowBase (32 * w + 24 + row4) + (66560 + 32 * (s - 4))) + 16384) +
      (if p % 2 = 0 then 4 * lane4 else 4 * lane4 + 2) = sOAddr s t p := by
  dsimp only [sOAddr]
  have hsdiv : s / 4 = 1 := by omega
  have hsmod : s % 4 = s - 4 := by omega
  rw [hsdiv, hsmod]
  interval_cases p <;>
    (simp only [Nat.reduceDiv, Nat.reduceMod, Nat.mul_zero, Nat.mul_one, Nat.add_zero, ↓reduceIte,
      Nat.add_assoc]; try rfl)

private def sOWriteAddr (s : Nat) : SymTerm :=
  match s with
  | 0 => t264 | 1 => t274 | 2 => t284 | 3 => t294
  | 4 => t300 | 5 => t306 | 6 => t312 | _ => t318

private theorem eval_sO_write_addr {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {s t p : Nat} (tv : TidVals env M₀ t)
    (htid : env .tid = some (.int (t : ℤ))) (hp_var : env .accessPart = some (.int (p : ℤ)))
    (hs : s < 8) (ht_lo : 128 ≤ t) (ht_hi : t < 384) (hp : p < 8) :
    evalInt env M₀ (sOWriteAddr s) = some ((sOAddr s t p : Nat) : ℤ) := by
  have hvt : evalInt env M₀ (.var .tid) = some (t : ℤ) := evalInt_var_int htid
  set w := (t - 128) / 32
  set row4 := (t % 32) / 4
  set lane4 := t % 4
  have e168 : evalInt env M₀ t168 = some (((t / 32) * 32 : Nat) : ℤ) := by
    unfold t168; exact evalInt_shl tv.ht144 (evalInt_const _ _ 5) (by
      simp only [Fn2.eval, Width.bits, show min (Int.toNat 5) 32 = 5 by decide, Option.some.injEq]; omega)
  have e221 : evalInt env M₀ t221 = some (row4 : ℤ) := by
    unfold t221
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩) (.var .tid) (.const 31)) = some ((t % 32 : Nat) : ℤ) :=
      evalInt_ibin hvt (evalInt_const _ _ 31) (by
        simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
          Option.map_some, Option.some.injEq]
        have hm1 : ((t : ℤ) % 2 ^ 32).toNat = t := by omega
        have hm2 : ((31 : ℤ) % 2 ^ 32).toNat = 31 := by decide
        have hm3 : t &&& 31 = t % 32 := Nat.and_two_pow_sub_one_eq_mod t 5
        rw [hm1, hm2, hm3]; omega)
    exact evalInt_shr hand (evalInt_const _ _ 2) (by
      simp only [Fn2.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
        show min (Int.toNat 2) 32 = 2 by decide, Option.some.injEq]; omega)
  have e230 : evalInt env M₀ t230 = some ((2 * lane4 : Nat) : ℤ) := by
    unfold t230
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.u, .w32⟩) (.var .tid) (.const 3)) = some (lane4 : ℤ) :=
      evalInt_ibin hvt (evalInt_const _ _ 3) (by
        simp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
          Option.map_some, Option.some.injEq]
        have hm1 : ((t : ℤ) % 2 ^ 32).toNat = t := by omega
        have hm2 : ((3 : ℤ) % 2 ^ 32).toNat = 3 := by decide
        have hm3 : t &&& 3 = t % 4 := Nat.and_two_pow_sub_one_eq_mod t 2
        rw [hm1, hm2, hm3]; omega)
    exact evalInt_shl hand (evalInt_const _ _ 1) (by
      simp only [Fn2.eval, Width.bits, show min (Int.toNat 1) 32 = 1 by decide, Option.some.injEq]; omega)
  have e231 : evalInt env M₀ t231 = some ((4 * lane4 : Nat) : ℤ) := by
    unfold t231; exact evalInt_shl e230 (evalInt_const _ _ 1) (by
      simp only [Fn2.eval, Width.bits, show min (Int.toNat 1) 32 = 1 by decide, Option.some.injEq]; omega)
  have e233 : evalInt env M₀ t233 = some ((4 * lane4 + 2 : Nat) : ℤ) := by
    unfold t233
    have ha : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) t230 (.const 1)) = some ((2 * lane4 + 1 : Nat) : ℤ) :=
      evalInt_ibin e230 (evalInt_const _ _ 1) (by
        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
          Option.map_some, Option.some.injEq]; omega)
    exact evalInt_shl ha (evalInt_const _ _ 1) (by
      simp only [Fn2.eval, Width.bits, show min (Int.toNat 1) 32 = 1 by decide, Option.some.injEq]; omega)
  have e222 : evalInt env M₀ t222 = some ((32 * w + row4 : Nat) : ℤ) := by
    unfold t222
    have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) t168 t221) = some (((t / 32) * 32 + row4 : Nat) : ℤ) :=
      evalInt_ibin e168 e221 (by
        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
          Option.map_some, Option.some.injEq]; omega)
    have ha2 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.u, .w32⟩) t168 t221) (.const 4294967168)) =
        some ((32 * w + row4 : Nat) : ℤ) :=
      evalInt_ibin ha1 (evalInt_const _ _ 4294967168) (by
        simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
        split_ifs <;> omega)
    exact evalInt_cvt ha2 (by simp only [Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]; omega)
  have mkRow : ∀ delta : Nat, delta ≤ 24 →
      evalInt env M₀ (.app1 (.cvt false .w32 false .w16 .w16)
        (.app2 (.ibin .add ⟨.s, .w32⟩)
          (.app2 (.ibin .add ⟨.u, .w32⟩)
            (.app2 (.ibin .add ⟨.u, .w32⟩) t168 (.const (delta : ℤ)))
            t221)
          (.const 4294967168))) = some ((32 * w + delta + row4 : Nat) : ℤ) := by
    intro delta hd
    have ha0 : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) t168 (.const (delta : ℤ))) =
        some (((t / 32) * 32 + delta : Nat) : ℤ) :=
      evalInt_ibin e168 (evalInt_const _ _ (delta : ℤ)) (by
        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
          Option.map_some, Option.some.injEq]; omega)
    have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w32⟩)
        (.app2 (.ibin .add ⟨.u, .w32⟩) t168 (.const (delta : ℤ))) t221) =
        some (((t / 32) * 32 + delta + row4 : Nat) : ℤ) :=
      evalInt_ibin ha0 e221 (by
        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte,
          Option.map_some, Option.some.injEq]; omega)
    have ha2 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.ibin .add ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.u, .w32⟩) t168 (.const (delta : ℤ))) t221)
        (.const 4294967168)) = some ((32 * w + delta + row4 : Nat) : ℤ) :=
      evalInt_ibin ha1 (evalInt_const _ _ 4294967168) (by
        simp only [Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
        split_ifs <;> omega)
    exact evalInt_cvt ha2 (by simp only [Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]; omega)
  have e235 : evalInt env M₀ t235 = some ((32 * w + 8 + row4 : Nat) : ℤ) := mkRow 8 (by omega)
  have e245 : evalInt env M₀ t245 = some ((32 * w + 16 + row4 : Nat) : ℤ) := mkRow 16 (by omega)
  have e255 : evalInt env M₀ t255 = some ((32 * w + 24 + row4 : Nat) : ℤ) := mkRow 24 (by omega)
  have e227 : evalInt env M₀ t227 = some ((sORowBase (32 * w + row4) : Nat) : ℤ) := by
    dsimp only [t227, t226, t225, t224, t223]; exact eval_sO_rowBase_generic e222 (by omega)
  have e240 : evalInt env M₀ t240 = some ((sORowBase (32 * w + 8 + row4) : Nat) : ℤ) := by
    dsimp only [t240, t239, t238, t237, t236]; exact eval_sO_rowBase_generic e235 (by omega)
  have e250 : evalInt env M₀ t250 = some ((sORowBase (32 * w + 16 + row4) : Nat) : ℤ) := by
    dsimp only [t250, t249, t248, t247, t246]; exact eval_sO_rowBase_generic e245 (by omega)
  have e260 : evalInt env M₀ t260 = some ((sORowBase (32 * w + 24 + row4) : Nat) : ℤ) := by
    dsimp only [t260, t259, t258, t257, t256]; exact eval_sO_rowBase_generic e255 (by omega)
  have hrb_lt : ∀ r, r < 256 → sORowBase r < 16384 := fun r hr => by unfold sORowBase; omega
  have hsw_lt : ∀ r c, r < 256 → 66560 ≤ c ∧ c ≤ 66656 → sOSwiz (sORowBase r + c) < 83200 := fun r c hr hc => by
    have h1 := hrb_lt r hr
    have h2 := sOSwiz_div128 (sORowBase r + c)
    omega
  have mkAdd16384 : ∀ {x : SymTerm} {v : Nat}, evalInt env M₀ x = some (v : ℤ) → v < 83200 →
      evalInt env M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) x (.const 16384)) = some ((v + 16384 : Nat) : ℤ) :=
    fun hx hv => evalInt_ibin hx (evalInt_const _ _ 16384) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
        Option.map_some, Option.some.injEq]; omega)
  have hr0 : 32 * w + row4 < 256 := by omega
  have hr1 : 32 * w + 8 + row4 < 256 := by omega
  have hr2 : 32 * w + 16 + row4 < 256 := by omega
  have hr3 : 32 * w + 24 + row4 < 256 := by omega
  have hrb0 := hrb_lt _ hr0; have hrb1 := hrb_lt _ hr1; have hrb2 := hrb_lt _ hr2; have hrb3 := hrb_lt _ hr3
  have hl0 : 4 * lane4 < 16 := by omega
  have hl1 : 4 * lane4 + 2 < 16 := by omega
  have hc0 : 66560 ≤ 66560 ∧ 66560 ≤ 66656 := by decide
  have hc32 : 66560 ≤ 66592 ∧ 66592 ≤ 66656 := by decide
  have hc64 : 66560 ≤ 66624 ∧ 66624 ≤ 66656 := by decide
  have hc96 : 66560 ≤ 66656 ∧ 66656 ≤ 66656 := by decide
  have mkBndLo : ∀ c, 66560 ≤ c ∧ c ≤ 66656 →
      sOSwiz (sORowBase (32 * w + row4) + c) < 100000 ∧
      sOSwiz (sORowBase (32 * w + 8 + row4) + c) < 100000 ∧
      sOSwiz (sORowBase (32 * w + 16 + row4) + c) < 100000 ∧
      sOSwiz (sORowBase (32 * w + 24 + row4) + c) < 100000 ∧ 4 * lane4 < 16 ∧ 4 * lane4 + 2 < 16 :=
    fun c hc => ⟨Nat.lt_trans (hsw_lt _ c hr0 hc) (by decide), Nat.lt_trans (hsw_lt _ c hr1 hc) (by decide),
      Nat.lt_trans (hsw_lt _ c hr2 hc) (by decide), Nat.lt_trans (hsw_lt _ c hr3 hc) (by decide), hl0, hl1⟩
  have mkBndHi : ∀ c, 66560 ≤ c ∧ c ≤ 66656 →
      sOSwiz (sORowBase (32 * w + row4) + c) + 16384 < 100000 ∧
      sOSwiz (sORowBase (32 * w + 8 + row4) + c) + 16384 < 100000 ∧
      sOSwiz (sORowBase (32 * w + 16 + row4) + c) + 16384 < 100000 ∧
      sOSwiz (sORowBase (32 * w + 24 + row4) + c) + 16384 < 100000 ∧ 4 * lane4 < 16 ∧ 4 * lane4 + 2 < 16 :=
    fun c hc => ⟨Nat.lt_trans (Nat.add_lt_add_right (hsw_lt _ c hr0 hc) 16384) (by decide),
      Nat.lt_trans (Nat.add_lt_add_right (hsw_lt _ c hr1 hc) 16384) (by decide),
      Nat.lt_trans (Nat.add_lt_add_right (hsw_lt _ c hr2 hc) 16384) (by decide),
      Nat.lt_trans (Nat.add_lt_add_right (hsw_lt _ c hr3 hc) 16384) (by decide), hl0, hl1⟩
  interval_cases s <;> simp only [sOWriteAddr]
  · have h0 : evalInt env M₀ t229 = some ((sOSwiz (sORowBase (32 * w + row4) + 66560) : Nat) : ℤ) := by
      dsimp only [t229, t228]; exact eval_sO_swiz_generic (c := 66560) e227 hrb0 hc0
    have h1 : evalInt env M₀ t242 = some ((sOSwiz (sORowBase (32 * w + 8 + row4) + 66560) : Nat) : ℤ) := by
      dsimp only [t242, t241]; exact eval_sO_swiz_generic (c := 66560) e240 hrb1 hc0
    have h2 : evalInt env M₀ t252 = some ((sOSwiz (sORowBase (32 * w + 16 + row4) + 66560) : Nat) : ℤ) := by
      dsimp only [t252, t251]; exact eval_sO_swiz_generic (c := 66560) e250 hrb2 hc0
    have h3 : evalInt env M₀ t262 = some ((sOSwiz (sORowBase (32 * w + 24 + row4) + 66560) : Nat) : ℤ) := by
      dsimp only [t262, t261]; exact eval_sO_swiz_generic (c := 66560) e260 hrb3 hc0
    have hr := eval_sO_selp8 hp_var hp h0 h1 h2 h3 e231 e233 (mkBndLo 66560 hc0)
    dsimp only [t264, t263]; rw [hr]; congr 1; exact congrArg Nat.cast (sOAddr_eq_lo 0 t p (by decide) hp)
  · have h0 : evalInt env M₀ t266 = some ((sOSwiz (sORowBase (32 * w + row4) + 66592) : Nat) : ℤ) := by
      dsimp only [t266, t265]; exact eval_sO_swiz_generic (c := 66592) e227 hrb0 hc32
    have h1 : evalInt env M₀ t268 = some ((sOSwiz (sORowBase (32 * w + 8 + row4) + 66592) : Nat) : ℤ) := by
      dsimp only [t268, t267]; exact eval_sO_swiz_generic (c := 66592) e240 hrb1 hc32
    have h2 : evalInt env M₀ t270 = some ((sOSwiz (sORowBase (32 * w + 16 + row4) + 66592) : Nat) : ℤ) := by
      dsimp only [t270, t269]; exact eval_sO_swiz_generic (c := 66592) e250 hrb2 hc32
    have h3 : evalInt env M₀ t272 = some ((sOSwiz (sORowBase (32 * w + 24 + row4) + 66592) : Nat) : ℤ) := by
      dsimp only [t272, t271]; exact eval_sO_swiz_generic (c := 66592) e260 hrb3 hc32
    have hr := eval_sO_selp8 hp_var hp h0 h1 h2 h3 e231 e233 (mkBndLo 66592 hc32)
    dsimp only [t274, t273]; rw [hr]; congr 1; exact congrArg Nat.cast (sOAddr_eq_lo 1 t p (by decide) hp)
  · have h0 : evalInt env M₀ t276 = some ((sOSwiz (sORowBase (32 * w + row4) + 66624) : Nat) : ℤ) := by
      dsimp only [t276, t275]; exact eval_sO_swiz_generic (c := 66624) e227 hrb0 hc64
    have h1 : evalInt env M₀ t278 = some ((sOSwiz (sORowBase (32 * w + 8 + row4) + 66624) : Nat) : ℤ) := by
      dsimp only [t278, t277]; exact eval_sO_swiz_generic (c := 66624) e240 hrb1 hc64
    have h2 : evalInt env M₀ t280 = some ((sOSwiz (sORowBase (32 * w + 16 + row4) + 66624) : Nat) : ℤ) := by
      dsimp only [t280, t279]; exact eval_sO_swiz_generic (c := 66624) e250 hrb2 hc64
    have h3 : evalInt env M₀ t282 = some ((sOSwiz (sORowBase (32 * w + 24 + row4) + 66624) : Nat) : ℤ) := by
      dsimp only [t282, t281]; exact eval_sO_swiz_generic (c := 66624) e260 hrb3 hc64
    have hr := eval_sO_selp8 hp_var hp h0 h1 h2 h3 e231 e233 (mkBndLo 66624 hc64)
    dsimp only [t284, t283]; rw [hr]; congr 1; exact congrArg Nat.cast (sOAddr_eq_lo 2 t p (by decide) hp)
  · have h0 : evalInt env M₀ t286 = some ((sOSwiz (sORowBase (32 * w + row4) + 66656) : Nat) : ℤ) := by
      dsimp only [t286, t285]; exact eval_sO_swiz_generic (c := 66656) e227 hrb0 hc96
    have h1 : evalInt env M₀ t288 = some ((sOSwiz (sORowBase (32 * w + 8 + row4) + 66656) : Nat) : ℤ) := by
      dsimp only [t288, t287]; exact eval_sO_swiz_generic (c := 66656) e240 hrb1 hc96
    have h2 : evalInt env M₀ t290 = some ((sOSwiz (sORowBase (32 * w + 16 + row4) + 66656) : Nat) : ℤ) := by
      dsimp only [t290, t289]; exact eval_sO_swiz_generic (c := 66656) e250 hrb2 hc96
    have h3 : evalInt env M₀ t292 = some ((sOSwiz (sORowBase (32 * w + 24 + row4) + 66656) : Nat) : ℤ) := by
      dsimp only [t292, t291]; exact eval_sO_swiz_generic (c := 66656) e260 hrb3 hc96
    have hr := eval_sO_selp8 hp_var hp h0 h1 h2 h3 e231 e233 (mkBndLo 66656 hc96)
    dsimp only [t294, t293]; rw [hr]; congr 1; exact congrArg Nat.cast (sOAddr_eq_lo 3 t p (by decide) hp)
  · have h0 : evalInt env M₀ t295 = some ((sOSwiz (sORowBase (32 * w + row4) + 66560) + 16384 : Nat) : ℤ) := by
      dsimp only [t295]; exact mkAdd16384 (by dsimp only [t229, t228]; exact eval_sO_swiz_generic (c := 66560) e227 hrb0 hc0) (hsw_lt _ 66560 hr0 hc0)
    have h1 : evalInt env M₀ t296 = some ((sOSwiz (sORowBase (32 * w + 8 + row4) + 66560) + 16384 : Nat) : ℤ) := by
      dsimp only [t296]; exact mkAdd16384 (by dsimp only [t242, t241]; exact eval_sO_swiz_generic (c := 66560) e240 hrb1 hc0) (hsw_lt _ 66560 hr1 hc0)
    have h2 : evalInt env M₀ t297 = some ((sOSwiz (sORowBase (32 * w + 16 + row4) + 66560) + 16384 : Nat) : ℤ) := by
      dsimp only [t297]; exact mkAdd16384 (by dsimp only [t252, t251]; exact eval_sO_swiz_generic (c := 66560) e250 hrb2 hc0) (hsw_lt _ 66560 hr2 hc0)
    have h3 : evalInt env M₀ t298 = some ((sOSwiz (sORowBase (32 * w + 24 + row4) + 66560) + 16384 : Nat) : ℤ) := by
      dsimp only [t298]; exact mkAdd16384 (by dsimp only [t262, t261]; exact eval_sO_swiz_generic (c := 66560) e260 hrb3 hc0) (hsw_lt _ 66560 hr3 hc0)
    have hr := eval_sO_selp8 hp_var hp h0 h1 h2 h3 e231 e233 (mkBndHi 66560 hc0)
    dsimp only [t300, t299]; rw [hr]; congr 1; exact congrArg Nat.cast (sOAddr_eq_hi 4 t p (by decide) (by decide) hp)
  · have h0 : evalInt env M₀ t301 = some ((sOSwiz (sORowBase (32 * w + row4) + 66592) + 16384 : Nat) : ℤ) := by
      dsimp only [t301]; exact mkAdd16384 (by dsimp only [t266, t265]; exact eval_sO_swiz_generic (c := 66592) e227 hrb0 hc32) (hsw_lt _ 66592 hr0 hc32)
    have h1 : evalInt env M₀ t302 = some ((sOSwiz (sORowBase (32 * w + 8 + row4) + 66592) + 16384 : Nat) : ℤ) := by
      dsimp only [t302]; exact mkAdd16384 (by dsimp only [t268, t267]; exact eval_sO_swiz_generic (c := 66592) e240 hrb1 hc32) (hsw_lt _ 66592 hr1 hc32)
    have h2 : evalInt env M₀ t303 = some ((sOSwiz (sORowBase (32 * w + 16 + row4) + 66592) + 16384 : Nat) : ℤ) := by
      dsimp only [t303]; exact mkAdd16384 (by dsimp only [t270, t269]; exact eval_sO_swiz_generic (c := 66592) e250 hrb2 hc32) (hsw_lt _ 66592 hr2 hc32)
    have h3 : evalInt env M₀ t304 = some ((sOSwiz (sORowBase (32 * w + 24 + row4) + 66592) + 16384 : Nat) : ℤ) := by
      dsimp only [t304]; exact mkAdd16384 (by dsimp only [t272, t271]; exact eval_sO_swiz_generic (c := 66592) e260 hrb3 hc32) (hsw_lt _ 66592 hr3 hc32)
    have hr := eval_sO_selp8 hp_var hp h0 h1 h2 h3 e231 e233 (mkBndHi 66592 hc32)
    dsimp only [t306, t305]; rw [hr]; congr 1; exact congrArg Nat.cast (sOAddr_eq_hi 5 t p (by decide) (by decide) hp)
  · have h0 : evalInt env M₀ t307 = some ((sOSwiz (sORowBase (32 * w + row4) + 66624) + 16384 : Nat) : ℤ) := by
      dsimp only [t307]; exact mkAdd16384 (by dsimp only [t276, t275]; exact eval_sO_swiz_generic (c := 66624) e227 hrb0 hc64) (hsw_lt _ 66624 hr0 hc64)
    have h1 : evalInt env M₀ t308 = some ((sOSwiz (sORowBase (32 * w + 8 + row4) + 66624) + 16384 : Nat) : ℤ) := by
      dsimp only [t308]; exact mkAdd16384 (by dsimp only [t278, t277]; exact eval_sO_swiz_generic (c := 66624) e240 hrb1 hc64) (hsw_lt _ 66624 hr1 hc64)
    have h2 : evalInt env M₀ t309 = some ((sOSwiz (sORowBase (32 * w + 16 + row4) + 66624) + 16384 : Nat) : ℤ) := by
      dsimp only [t309]; exact mkAdd16384 (by dsimp only [t280, t279]; exact eval_sO_swiz_generic (c := 66624) e250 hrb2 hc64) (hsw_lt _ 66624 hr2 hc64)
    have h3 : evalInt env M₀ t310 = some ((sOSwiz (sORowBase (32 * w + 24 + row4) + 66624) + 16384 : Nat) : ℤ) := by
      dsimp only [t310]; exact mkAdd16384 (by dsimp only [t282, t281]; exact eval_sO_swiz_generic (c := 66624) e260 hrb3 hc64) (hsw_lt _ 66624 hr3 hc64)
    have hr := eval_sO_selp8 hp_var hp h0 h1 h2 h3 e231 e233 (mkBndHi 66624 hc64)
    dsimp only [t312, t311]; rw [hr]; congr 1; exact congrArg Nat.cast (sOAddr_eq_hi 6 t p (by decide) (by decide) hp)
  · have h0 : evalInt env M₀ t313 = some ((sOSwiz (sORowBase (32 * w + row4) + 66656) + 16384 : Nat) : ℤ) := by
      dsimp only [t313]; exact mkAdd16384 (by dsimp only [t286, t285]; exact eval_sO_swiz_generic (c := 66656) e227 hrb0 hc96) (hsw_lt _ 66656 hr0 hc96)
    have h1 : evalInt env M₀ t314 = some ((sOSwiz (sORowBase (32 * w + 8 + row4) + 66656) + 16384 : Nat) : ℤ) := by
      dsimp only [t314]; exact mkAdd16384 (by dsimp only [t288, t287]; exact eval_sO_swiz_generic (c := 66656) e240 hrb1 hc96) (hsw_lt _ 66656 hr1 hc96)
    have h2 : evalInt env M₀ t315 = some ((sOSwiz (sORowBase (32 * w + 16 + row4) + 66656) + 16384 : Nat) : ℤ) := by
      dsimp only [t315]; exact mkAdd16384 (by dsimp only [t290, t289]; exact eval_sO_swiz_generic (c := 66656) e250 hrb2 hc96) (hsw_lt _ 66656 hr2 hc96)
    have h3 : evalInt env M₀ t316 = some ((sOSwiz (sORowBase (32 * w + 24 + row4) + 66656) + 16384 : Nat) : ℤ) := by
      dsimp only [t316]; exact mkAdd16384 (by dsimp only [t292, t291]; exact eval_sO_swiz_generic (c := 66656) e260 hrb3 hc96) (hsw_lt _ 66656 hr3 hc96)
    have hr := eval_sO_selp8 hp_var hp h0 h1 h2 h3 e231 e233 (mkBndHi 66656 hc96)
    dsimp only [t318, t317]; rw [hr]; congr 1; exact congrArg Nat.cast (sOAddr_eq_hi 7 t p (by decide) (by decide) hp)

/-! ## 4. `DLF.threadProg` Membership & `SyncModel` Helpers -/

private theorem mem_getElem? {α : Type} {xs : List α} {x : α} (h : x ∈ xs) :
    ∃ (i : Nat), xs[i]? = some x :=
  List.mem_iff_getElem?.mp h

private theorem prodProg_mem_mbar16_pro (n : Nat) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? = some (.contrib (mbarObjId 16) 1, 0, 1030) :=
  mem_getElem? (by simp [DLF.threadProg, DLF.prodProg, DLF.prodPrologue, DLF.optL])

private theorem prodProg_mem_mbar0_pro (n : Nat) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? = some (.contrib (mbarObjId 0) 1, 0, 1130) :=
  mem_getElem? (by simp [DLF.threadProg, DLF.prodProg, DLF.prodPrologue, DLF.optL])

private theorem prodProg_mem_mbarKF_loop {n k : Nat} (hk : k < n - 1) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.contrib (mbarObjId (if k % 2 = 0 then 24 else 16)) 1, (((k + 1) / 2 : Nat) : ℤ), DLF.lBase k + 30) := by
  refine mem_getElem? ?_
  simp only [DLF.threadProg, ↓reduceIte, DLF.prodProg, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨k, hk, by simp [DLF.prodIter, DLF.optL]⟩)

private theorem prodProg_mem_mbarKE_loop {n k : Nat} (hk : k < n - 1) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.waitParity (mbarObjId (if k % 2 = 0 then 40 else 32)) (if ((k + 1) % 4) / 2 = 0 then 1 else 0),
        (if k % 2 = 0 then (k / 2 : ℤ) - 1 else (k / 2 : ℤ)), DLF.lBase k + 10) := by
  refine mem_getElem? ?_
  simp only [DLF.threadProg, ↓reduceIte, DLF.prodProg, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨k, hk, by simp [DLF.prodIter]⟩)

private theorem prodProg_mem_w1_loopK {n k h : Nat} (hk : k < n - 1) (hh : h < 2) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.waitRound (warpObjId 0 1), ((6 * k + 13 + h : Nat) : ℤ), DLF.lBase k + (if h = 0 then 42 else 72)) := by
  refine mem_getElem? ?_
  simp only [DLF.threadProg, ↓reduceIte, DLF.prodProg, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inr ⟨k, hk, ?_⟩)
  interval_cases h
  · simp [DLF.prodIter, DLF.symPair, Nat.add_assoc]
  · simp [DLF.prodIter, DLF.symPair, Nat.add_assoc, show (6 * k + 13 + 1 : ℤ) = 6 * k + 14 by omega]

private theorem prodProg_mem_mbarVF_loop {n k : Nat} (hk : k < n - 1) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.contrib (mbarObjId (if k % 2 = 0 then 48 else 56)) 1, ((k / 2 : Nat) : ℤ), DLF.lBase k + 130) := by
  refine mem_getElem? ?_
  simp only [DLF.threadProg, ↓reduceIte, DLF.prodProg, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨k, hk, by simp [DLF.prodIter, DLF.optL]⟩)

private theorem prodProg_mem_mbarVE_loop {n k : Nat} (hk : k < n - 1) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.waitParity (mbarObjId (if k % 2 = 0 then 64 else 72)) (if (k % 4) / 2 = 0 then 1 else 0),
        ((k / 2 : Nat) : ℤ) - 1, DLF.lBase k + 110) := by
  refine mem_getElem? ?_
  simp only [DLF.threadProg, ↓reduceIte, DLF.prodProg, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨k, hk, by simp [DLF.prodIter]⟩)

private theorem prodProg_mem_w1_loopV {n k h : Nat} (hk : k < n - 1) (hh : h < 2) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.waitRound (warpObjId 0 1), ((6 * k + 16 + h : Nat) : ℤ), DLF.lBase k + (if h = 0 then 142 else 172)) := by
  refine mem_getElem? ?_
  simp only [DLF.threadProg, ↓reduceIte, DLF.prodProg, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inr ⟨k, hk, ?_⟩)
  interval_cases h
  · simp [DLF.prodIter, DLF.symPair, Nat.add_assoc]
  · simp [DLF.prodIter, DLF.symPair, Nat.add_assoc, show (6 * k + 16 + 1 : ℤ) = 6 * k + 17 by omega]

private theorem prodProg_mem_mbarVF_epi {n : Nat} (hn1 : 1 ≤ n) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.contrib (mbarObjId (if (n - 1) % 2 = 0 then 48 else 56)) 1, (((n - 1) / 2 : Nat) : ℤ), DLF.eBase n + 30) :=
  mem_getElem? (by
    have hdiv : (((n - 1) / 2 : Nat) : ℤ) = ((n : ℤ) - 1) / 2 := by omega
    simp [DLF.threadProg, DLF.prodProg, DLF.prodEpilogue, DLF.optL, hdiv])

private theorem prodProg_mem_mbarVE_epi {n : Nat} (hn1 : 1 ≤ n) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.waitParity (mbarObjId (if (n - 1) % 2 = 0 then 64 else 72)) (if ((n - 1) % 4) / 2 = 0 then 1 else 0),
        (((n - 1) / 2 : Nat) : ℤ) - 1, DLF.eBase n + 10) :=
  mem_getElem? (by
    have hdiv : (((n - 1) / 2 : Nat) : ℤ) = ((n : ℤ) - 1) / 2 := by omega
    simp [DLF.threadProg, DLF.prodProg, DLF.prodEpilogue, hdiv])

private theorem prodProg_mem_w1_epiV {n h : Nat} (hh : h < 2) :
    ∃ (i : Nat), (DLF.threadProg n 0)[i]? =
      some (.waitRound (warpObjId 0 1), ((6 * (n - 1) + 13 + h : Nat) : ℤ), DLF.eBase n + (if h = 0 then 42 else 72)) := by
  refine mem_getElem? ?_
  interval_cases h
  · simp [DLF.threadProg, DLF.prodProg, DLF.prodEpilogue, DLF.symPair, Nat.add_assoc]
  · simp [DLF.threadProg, DLF.prodProg, DLF.prodEpilogue, DLF.symPair, Nat.add_assoc,
      show (6 * ((n - 1 : Nat) : ℤ) + 13 + 1 : ℤ) = 6 * ((n - 1 : Nat) : ℤ) + 14 by omega]

private theorem threadProg_cons_eq {n t : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) :
    DLF.threadProg n t = DLF.consProg (t / 32) (if t < 256 then 1 else 2) (t % 32 == 0) (t < 160) n := by
  unfold DLF.threadProg
  have h1 : ¬(t = 0) := by omega
  have h2 : ¬(t < 32) := by omega
  have h3 : ¬(t < 128) := by omega
  simp [h1, h2, h3, ht2]

private theorem consProg_mem_mbar0 {n t : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitParity (mbarObjId 0) 0, 0, 1210) := by
  rw [threadProg_cons_eq ht1 ht2]
  exact mem_getElem? (by simp [DLF.consProg, DLF.consPrologue])

private theorem consProg_mem_mbar16_pro {n t : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitParity (mbarObjId 16) 0, 0, 1220) := by
  rw [threadProg_cons_eq ht1 ht2]
  exact mem_getElem? (by simp [DLF.consProg, DLF.consPrologue])

private theorem consProg_mem_w2_pro {n t j : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hj : j < 8) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (warpObjId (t / 32) 2) 1, (j : ℤ), 1238 + 20 * j)) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (warpObjId (t / 32) 2), (j : ℤ), 1242 + 20 * j)) := by
  rw [threadProg_cons_eq ht1 ht2]
  constructor
  · refine mem_getElem? ?_
    simp only [DLF.consProg, DLF.consPrologue, List.mem_append, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    refine Or.inl (Or.inl ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), ?_⟩)
    simp only [DLF.wgBatch8, List.mem_flatMap, List.mem_range]
    exact ⟨j, hj, by simp [DLF.symPair]; omega⟩
  · refine mem_getElem? ?_
    simp only [DLF.consProg, DLF.consPrologue, List.mem_append, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    refine Or.inl (Or.inl ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), ?_⟩)
    simp only [DLF.wgBatch8, List.mem_flatMap, List.mem_range]
    exact ⟨j, hj, by simp [DLF.symPair]; omega⟩

private theorem consProg_mem_mbar32_pro {n t : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hlead : t % 32 = 0) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (mbarObjId 32) 1, 0, 1450) := by
  rw [threadProg_cons_eq ht1 ht2]
  exact mem_getElem? (by simp [DLF.consProg, DLF.consPrologue, DLF.optL, hlead])

private theorem consProg_mem_mbarKF_loop {n t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < n - 1) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.waitParity (mbarObjId (if k % 2 = 0 then 24 else 16)) (((k + 1) % 4) / 2),
        (((k + 1) / 2 : Nat) : ℤ), DLF.lBase k + DLF.wgOff (if t < 256 then 1 else 2) + 10) := by
  rw [threadProg_cons_eq ht1 ht2]
  refine mem_getElem? ?_
  simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨k, hk, by simp [DLF.consIter]⟩)

private theorem consProg_mem_w2_loopK {n t k j : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < n - 1) (hj : j < 8) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.contrib (warpObjId (t / 32) 2) 1, ((20 * k + 10 + j : Nat) : ℤ),
        DLF.lBase k + DLF.wgOff (if t < 256 then 1 else 2) + 48 + 20 * j)) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.waitRound (warpObjId (t / 32) 2), ((20 * k + 10 + j : Nat) : ℤ),
        DLF.lBase k + DLF.wgOff (if t < 256 then 1 else 2) + 52 + 20 * j)) := by
  rw [threadProg_cons_eq ht1 ht2]
  constructor
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨k, hk, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    simp only [DLF.wgBatch8, List.mem_flatMap, List.mem_range]
    exact ⟨j, hj, by simp [DLF.symPair]; omega⟩
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨k, hk, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    simp only [DLF.wgBatch8, List.mem_flatMap, List.mem_range]
    exact ⟨j, hj, by simp [DLF.symPair]; omega⟩

private theorem consProg_mem_mbarKE_loop {n t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384)
    (hlead : t % 32 = 0) (hk : k < n - 1) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.contrib (mbarObjId (if k % 2 = 0 then 40 else 32)) 1,
        (((k + 1) / 2 : Nat) : ℤ), DLF.lBase k + DLF.wgOff (if t < 256 then 1 else 2) + 490) := by
  rw [threadProg_cons_eq ht1 ht2]
  refine mem_getElem? ?_
  simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨k, hk, by simp [DLF.consIter, DLF.optL, hlead]⟩)

private theorem consProg_mem_mbarVF_loop {n t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < n - 1) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.waitParity (mbarObjId (if k % 2 = 0 then 48 else 56)) ((k % 4) / 2),
        ((k / 2 : Nat) : ℤ), DLF.lBase k + DLF.wgOff (if t < 256 then 1 else 2) + 240) := by
  rw [threadProg_cons_eq ht1 ht2]
  refine mem_getElem? ?_
  simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨k, hk, by simp [DLF.consIter]⟩)

private theorem consProg_mem_w2_loopV {n t k j : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < n - 1) (hj : j < 8) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.contrib (warpObjId (t / 32) 2) 1, ((20 * k + 19 + j : Nat) : ℤ),
        DLF.lBase k + DLF.wgOff (if t < 256 then 1 else 2) + 258 + 20 * j)) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.waitRound (warpObjId (t / 32) 2), ((20 * k + 19 + j : Nat) : ℤ),
        DLF.lBase k + DLF.wgOff (if t < 256 then 1 else 2) + 262 + 20 * j)) := by
  rw [threadProg_cons_eq ht1 ht2]
  constructor
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨k, hk, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ?_⟩
    simp only [DLF.wgBatch8, List.mem_flatMap, List.mem_range]
    exact ⟨j, hj, by simp [DLF.symPair]; omega⟩
  · refine mem_getElem? ?_
    simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨k, hk, ?_⟩)
    simp only [DLF.consIter, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ?_⟩
    simp only [DLF.wgBatch8, List.mem_flatMap, List.mem_range]
    exact ⟨j, hj, by simp [DLF.symPair]; omega⟩

private theorem consProg_mem_mbarVE_loop {n t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384)
    (hlead : t % 32 = 0) (hk : k < n - 1) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.contrib (mbarObjId (if k % 2 = 0 then 64 else 72)) 1,
        ((k / 2 : Nat) : ℤ), DLF.lBase k + DLF.wgOff (if t < 256 then 1 else 2) + 640) := by
  rw [threadProg_cons_eq ht1 ht2]
  refine mem_getElem? ?_
  simp only [DLF.consProg, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨k, hk, by simp [DLF.consIter, DLF.optL, hlead]⟩)

private theorem consProg_mem_mbarVF_epi {n t : Nat} (hn1 : 1 ≤ n) (ht1 : 128 ≤ t) (ht2 : t < 384) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? =
      some (.waitParity (mbarObjId (if (n - 1) % 2 = 0 then 48 else 56)) (((n - 1) % 4) / 2),
        (((n - 1) / 2 : Nat) : ℤ), DLF.eBase n + 230) := by
  rw [threadProg_cons_eq ht1 ht2]
  have hdiv : (((n - 1) / 2 : Nat) : ℤ) = ((n : ℤ) - 1) / 2 := by omega
  exact mem_getElem? (by simp [DLF.consProg, DLF.consEpilogue, hdiv])

private theorem consProg_mem_bar1_r0 {n t : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) :
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (barObjId 1) 1, 0, DLF.eBase n + 598)) ∧
    (∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (barObjId 1), 0, DLF.eBase n + 602)) := by
  rw [threadProg_cons_eq ht1 ht2]
  constructor
  · exact mem_getElem? (by simp [DLF.consProg, DLF.consEpilogue, DLF.symPair, Nat.add_assoc])
  · exact mem_getElem? (by simp [DLF.consProg, DLF.consEpilogue, DLF.symPair, Nat.add_assoc])

private theorem consProg_mem_bar1_r1_contrib {n t : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.contrib (barObjId 1) 1, 1, DLF.eBase n + 620) := by
  rw [threadProg_cons_eq ht1 ht2]
  exact mem_getElem? (by simp [DLF.consProg, DLF.consEpilogue])

private theorem consProg_mem_bar1_r1_wait {n t : Nat} (ht1 : 128 ≤ t) (ht2 : t < 160) :
    ∃ (i : Nat), (DLF.threadProg n t)[i]? = some (.waitRound (barObjId 1), 1, DLF.eBase n + 642) := by
  rw [threadProg_cons_eq ht1 (by omega)]
  exact mem_getElem? (by simp [DLF.consProg, DLF.consEpilogue, DLF.optL, DLF.symPair, decide_eq_true ht2, Nat.add_assoc])

/-! ## 5. Syntactic Specification & Classification of All 348 `sharedAccesses` -/

private def sKLoopW2End (j : Nat) : SymTerm :=
  match j with
  | 0 => t85 | 1 => t87 | 2 => t88 | 3 => t89
  | 4 => t90 | 5 => t91 | 6 => t92 | _ => t93

private def sVLoopW2End (j : Nat) : SymTerm :=
  match j with
  | 0 => t95 | 1 => t96 | 2 => t97 | 3 => t98
  | 4 => t99 | 5 => t100 | 6 => t101 | _ => t102

private def consGroupInfo (i : Nat) : Nat × Nat × SymTerm × SymTerm :=
  if i < 67 then (10, i - 10, t167, t181)
  else if i < 124 then (67, i - 67, t321, t322)
  else if i < 180 then (124, i - 124, t323, t324)
  else if i < 236 then (180, i - 180, t325, t326)
  else if i < 292 then (236, i - 236, t328, t329)
  else (292, i - 292, t330, t331)

private def consGroupSpec (off : Nat) (gStr gLoop : SymTerm) (a : SharedAccessSummary) : Prop :=
  if off < 16 then
    if off % 2 = 0 then
      a.write = false ∧ a.async = true ∧ a.bytes = 8192 ∧ a.parts = 1 ∧
      a.guard = gStr ∧ a.addr = sQPrologueAddr (off / 2) ∧ a.iters = [] ∧
      { obj := 0, isContrib := false, num := .const 0 } ∈ a.epoch.syncStarts ∧
      { obj := 6, isContrib := true, num := .const 0 } ∈ a.epoch.syncEnds
    else
      a.write = false ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
      a.guard = gStr ∧ a.addr = (if off / 2 < 4 then .const 99328 else .const 115712) ∧ a.iters = [] ∧
      { obj := 80, isContrib := false, num := .const 0 } ∈ a.epoch.syncStarts ∧
      { obj := 2, isContrib := true, num := .const ((off / 2 : Nat) : ℤ), perWarp := true } ∈ a.epoch.syncEnds
  else if off < 32 then
    if off % 2 = 0 then
      a.write = false ∧ a.async = true ∧ a.bytes = 8192 ∧ a.parts = 1 ∧
      a.guard = gLoop ∧ a.addr = sQLoopAddr ((off - 16) / 2) ∧ a.iters = [(0, t7)] ∧
      { obj := 0, isContrib := false, num := .const 0 } ∈ a.epoch.syncStarts ∧
      { obj := 6, isContrib := true, num := .const 0 } ∈ a.epoch.syncEnds
    else
      a.write = false ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
      a.guard = gLoop ∧ a.addr = sKLoopAddr ((off - 16) / 2) ∧ a.iters = [(0, t7)] ∧
      { obj := 80, isContrib := false, num := t25, cond := t31 } ∈ a.epoch.syncStarts ∧
      { obj := 120, isContrib := false, num := t23, cond := t32 } ∈ a.epoch.syncStarts ∧
      { obj := 2, isContrib := true, num := sKLoopW2End ((off - 16) / 2), perWarp := true } ∈ a.epoch.syncEnds
  else if off < 40 then
    a.write = false ∧ a.async = true ∧ a.bytes = 18432 ∧ a.parts = 1 ∧
    a.guard = gLoop ∧ a.addr = sVLoopAddr (off - 32) ∧ a.iters = [(0, t7)] ∧
    { obj := 240, isContrib := false, num := t23, cond := t42 } ∈ a.epoch.syncStarts ∧
    { obj := 280, isContrib := false, num := t150, cond := t43 } ∈ a.epoch.syncStarts ∧
    { obj := 2, isContrib := true, num := sVLoopW2End (off - 32), perWarp := true } ∈ a.epoch.syncEnds
  else if off < 48 then
    a.write = false ∧ a.async = true ∧ a.bytes = 18432 ∧ a.parts = 1 ∧
    a.guard = gStr ∧ a.addr = sVEpiAddr (off - 40) ∧ a.iters = [] ∧
    { obj := 240, isContrib := false, num := t209, cond := t118 } ∈ a.epoch.syncStarts ∧
    { obj := 280, isContrib := false, num := t211, cond := t120 } ∈ a.epoch.syncStarts
  else if off < 56 then
    a.write = true ∧ a.async = false ∧ a.bytes = 2 ∧ a.parts = 8 ∧
    a.guard = gStr ∧ a.addr = sOWriteAddr (off - 48) ∧ a.iters = [] ∧
    { obj := 0, isContrib := false, num := .const 0 } ∈ a.epoch.syncStarts ∧
    { obj := 6, isContrib := false, num := .const 0 } ∈ a.epoch.syncStarts ∧
    { obj := 6, isContrib := true, num := .const 1, proxyFenced := true } ∈ a.epoch.syncEnds
  else
    a.write = false ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 2 ∧
    a.guard = gStr ∧ a.addr = t319 ∧ a.iters = [] ∧
    { obj := 0, isContrib := false, num := .const 0 } ∈ a.epoch.syncStarts ∧
    { obj := 6, isContrib := false, num := .const 1 } ∈ a.epoch.syncStarts

private def AccessSpec (i : Nat) (a : SharedAccessSummary) : Prop :=
  match i with
  | 0 =>
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t147 ∧ a.addr = .const 99328 ∧ a.iters = [] ∧
    { obj := 80, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 1 =>
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t147 ∧ a.addr = .const 115712 ∧ a.iters = [] ∧
    { obj := 80, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 2 =>
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t147 ∧ a.addr = .const 66560 ∧ a.iters = [] ∧
    { obj := 0, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 3 =>
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t147 ∧ a.addr = .const 82944 ∧ a.iters = [] ∧
    { obj := 0, isContrib := true, num := .const 0, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 4 =>
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t148 ∧ a.addr = .app2 (.ibin .add ⟨.b, .w32⟩) t149 (.const 99328) ∧ a.iters = [(0, t7)] ∧
    { obj := 160, isContrib := false, num := t150, cond := t15 } ∈ a.epoch.syncStarts ∧
    { obj := 200, isContrib := false, num := t151, cond := t20 } ∈ a.epoch.syncStarts ∧
    { obj := 1, isContrib := false, num := t29, perWarp := true } ∈ a.epoch.syncStarts ∧
    { obj := 80, isContrib := true, num := t24, cond := t31, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 120, isContrib := true, num := t25, cond := t32, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 5 =>
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t148 ∧ a.addr = .app2 (.ibin .add ⟨.b, .w32⟩) t149 (.const 115712) ∧ a.iters = [(0, t7)] ∧
    { obj := 160, isContrib := false, num := t150, cond := t15 } ∈ a.epoch.syncStarts ∧
    { obj := 200, isContrib := false, num := t151, cond := t20 } ∈ a.epoch.syncStarts ∧
    { obj := 1, isContrib := false, num := t33, perWarp := true } ∈ a.epoch.syncStarts ∧
    { obj := 80, isContrib := true, num := t24, cond := t31, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 120, isContrib := true, num := t25, cond := t32, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 6 =>
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t148 ∧ a.addr = .app2 (.ibin .add ⟨.b, .w32⟩) t152 (.const 1024) ∧ a.iters = [(0, t7)] ∧
    { obj := 320, isContrib := false, num := t151, cond := t36 } ∈ a.epoch.syncStarts ∧
    { obj := 360, isContrib := false, num := t153, cond := t37 } ∈ a.epoch.syncStarts ∧
    { obj := 1, isContrib := false, num := t40, perWarp := true } ∈ a.epoch.syncStarts ∧
    { obj := 240, isContrib := true, num := t25, cond := t42, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 280, isContrib := true, num := t23, cond := t43, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 7 =>
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t148 ∧ a.addr = .app2 (.ibin .add ⟨.b, .w32⟩) t152 (.const 17408) ∧ a.iters = [(0, t7)] ∧
    { obj := 320, isContrib := false, num := t151, cond := t36 } ∈ a.epoch.syncStarts ∧
    { obj := 360, isContrib := false, num := t153, cond := t37 } ∈ a.epoch.syncStarts ∧
    { obj := 1, isContrib := false, num := t44, perWarp := true } ∈ a.epoch.syncStarts ∧
    { obj := 240, isContrib := true, num := t25, cond := t42, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 280, isContrib := true, num := t23, cond := t43, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 8 =>
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t147 ∧ a.addr = .app2 (.ibin .add ⟨.b, .w32⟩) t154 (.const 1024) ∧ a.iters = [] ∧
    { obj := 320, isContrib := false, num := t156, cond := t51 } ∈ a.epoch.syncStarts ∧
    { obj := 360, isContrib := false, num := t158, cond := t55 } ∈ a.epoch.syncStarts ∧
    { obj := 1, isContrib := false, num := t64, perWarp := true } ∈ a.epoch.syncStarts ∧
    { obj := 240, isContrib := true, num := t62, cond := t51, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 280, isContrib := true, num := t63, cond := t55, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | 9 =>
    a.write = true ∧ a.async = true ∧ a.bytes = 16384 ∧ a.parts = 1 ∧
    a.guard = t147 ∧ a.addr = .app2 (.ibin .add ⟨.b, .w32⟩) t154 (.const 17408) ∧ a.iters = [] ∧
    { obj := 320, isContrib := false, num := t156, cond := t51 } ∈ a.epoch.syncStarts ∧
    { obj := 360, isContrib := false, num := t158, cond := t55 } ∈ a.epoch.syncStarts ∧
    { obj := 1, isContrib := false, num := t65, perWarp := true } ∈ a.epoch.syncStarts ∧
    { obj := 240, isContrib := true, num := t62, cond := t51, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds ∧
    { obj := 280, isContrib := true, num := t63, cond := t55, anyThread := true, proxyFenced := true } ∈ a.epoch.syncEnds
  | _ =>
    let info := consGroupInfo i
    consGroupSpec info.2.1 info.2.2.1 info.2.2.2 a

private def AllSharedSpecN : Nat → Nat → List SharedAccessSummary → Prop
  | _, 0, _ => True
  | k, m + 1, a :: xs => AccessSpec k a ∧ AllSharedSpecN (k + 1) m xs
  | _, _ + 1, [] => False

private theorem accessSpec_of_allSharedSpecN {k m : Nat} {xs : List SharedAccessSummary}
    (h : AllSharedSpecN k m xs) {j : Nat} (hj : j < m) {a : SharedAccessSummary}
    (hget : xs[j]? = some a) : AccessSpec (k + j) a := by
  induction m generalizing k xs j with
  | zero => omega
  | succ m ih =>
    cases xs with
    | nil => cases h
    | cons x tl =>
      cases j with
      | zero => simp at hget; subst hget; simpa using h.1
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hget
        have := ih h.2 (by omega) hget
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem spec_grp0 : AllSharedSpecN 0 10 (summary.sharedAccesses.drop 0) := by
  dsimp only [summary, List.drop, AllSharedSpecN, AccessSpec, consGroupSpec, consGroupInfo,
    sQPrologueAddr, sQLoopAddr, sKLoopAddr, sKLoopW2End, sVLoopAddr, sVLoopW2End, sVEpiAddr, sOWriteAddr]
  exact
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_grp3 : AllSharedSpecN 10 57 (summary.sharedAccesses.drop 10) := by
  dsimp only [summary, List.drop, AllSharedSpecN, AccessSpec, consGroupSpec, consGroupInfo,
    sQPrologueAddr, sQLoopAddr, sKLoopAddr, sKLoopW2End, sVLoopAddr, sVLoopW2End, sVEpiAddr, sOWriteAddr]
  exact
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_grp4 : AllSharedSpecN 67 57 (summary.sharedAccesses.drop 67) := by
  dsimp only [summary, List.drop, AllSharedSpecN, AccessSpec, consGroupSpec, consGroupInfo,
    sQPrologueAddr, sQLoopAddr, sKLoopAddr, sKLoopW2End, sVLoopAddr, sVLoopW2End, sVEpiAddr, sOWriteAddr]
  exact
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_grp5 : AllSharedSpecN 124 56 (summary.sharedAccesses.drop 124) := by
  dsimp only [summary, List.drop, AllSharedSpecN, AccessSpec, consGroupSpec, consGroupInfo,
    sQPrologueAddr, sQLoopAddr, sKLoopAddr, sKLoopW2End, sVLoopAddr, sVLoopW2End, sVEpiAddr, sOWriteAddr]
  exact
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_grp6 : AllSharedSpecN 180 56 (summary.sharedAccesses.drop 180) := by
  dsimp only [summary, List.drop, AllSharedSpecN, AccessSpec, consGroupSpec, consGroupInfo,
    sQPrologueAddr, sQLoopAddr, sKLoopAddr, sKLoopW2End, sVLoopAddr, sVLoopW2End, sVEpiAddr, sOWriteAddr]
  exact
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_grp7 : AllSharedSpecN 236 56 (summary.sharedAccesses.drop 236) := by
  dsimp only [summary, List.drop, AllSharedSpecN, AccessSpec, consGroupSpec, consGroupInfo,
    sQPrologueAddr, sQLoopAddr, sKLoopAddr, sKLoopW2End, sVLoopAddr, sVLoopW2End, sVEpiAddr, sOWriteAddr]
  exact
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem spec_grp8 : AllSharedSpecN 292 56 (summary.sharedAccesses.drop 292) := by
  dsimp only [summary, List.drop, AllSharedSpecN, AccessSpec, consGroupSpec, consGroupInfo,
    sQPrologueAddr, sQLoopAddr, sKLoopAddr, sKLoopW2End, sVLoopAddr, sVLoopW2End, sVEpiAddr, sOWriteAddr]
  exact
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), List.Mem.head _⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem sharedAccesses_len : summary.sharedAccesses.length = 348 := by
  dsimp only [summary]; rfl

private theorem accessSpec_of_getElem? {i : Nat} {a : SharedAccessSummary}
    (h : summary.sharedAccesses[i]? = some a) : i < 348 ∧ AccessSpec i a := by
  have hi : i < 348 := by
    have := (List.getElem?_eq_some_iff.mp h).1
    rw [sharedAccesses_len] at this; exact this
  refine ⟨hi, ?_⟩
  have hdrop : ∀ start : Nat, start ≤ i → (summary.sharedAccesses.drop start)[i - start]? = some a := by
    intro start hle; rw [List.getElem?_drop, show start + (i - start) = i by omega]; exact h
  by_cases h0 : i < 10
  · simpa using accessSpec_of_allSharedSpecN spec_grp0 h0 (hdrop 0 (by omega))
  · by_cases h1 : i < 67
    · simpa [show 10 + (i - 10) = i by omega] using accessSpec_of_allSharedSpecN spec_grp3 (by omega) (hdrop 10 (by omega))
    · by_cases h2 : i < 124
      · simpa [show 67 + (i - 67) = i by omega] using accessSpec_of_allSharedSpecN spec_grp4 (by omega) (hdrop 67 (by omega))
      · by_cases h3 : i < 180
        · simpa [show 124 + (i - 124) = i by omega] using accessSpec_of_allSharedSpecN spec_grp5 (by omega) (hdrop 124 (by omega))
        · by_cases h4 : i < 236
          · simpa [show 180 + (i - 180) = i by omega] using accessSpec_of_allSharedSpecN spec_grp6 (by omega) (hdrop 180 (by omega))
          · by_cases h5 : i < 292
            · simpa [show 236 + (i - 236) = i by omega] using accessSpec_of_allSharedSpecN spec_grp7 (by omega) (hdrop 236 (by omega))
            · simpa [show 292 + (i - 292) = i by omega] using accessSpec_of_allSharedSpecN spec_grp8 (by omega) (hdrop 292 (by omega))

/-! ## 6. Unified Region Classification (`ClassifyOcc`) & Intra-CTA `SharedDataRaceFree` -/

private theorem disjointMod_of_bounds {a₁ b₁ a₂ b₂ : ℤ}
    (h1l : 0 ≤ a₁) (h1r : a₁ + b₁ < 4294967296) (hb1 : 0 < b₁)
    (h2l : 0 ≤ a₂) (h2r : a₂ + b₂ < 4294967296) (hb2 : 0 < b₂)
    (hsep : a₁ + b₁ ≤ a₂ ∨ a₂ + b₂ ≤ a₁) :
    DisjointMod 4294967296 a₁ b₁ a₂ b₂ :=
  disjointMod_of_nonoverlap h1l hb1 (by omega) h2l hb2 (by omega) hsep

private def consGroupBase (t : Nat) : Nat :=
  if t = 128 then 10
  else if t < 160 then 67
  else if t < 256 then (if t % 32 = 0 then 124 else 180)
  else (if t % 32 = 0 then 236 else 292)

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
    (hths : ∀ t : Fin (DLF.summary.numSyncThreads L cid M₀ cuts),
      (DLF.summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = DLF.stripRank (DLF.threadProg n t.1))
    {e : SyncEv (DLF.summary.numSyncThreads L cid M₀ cuts)} {o : Nat}
    (hw : (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some o) (hnc : o % 5 ≠ 2) :
    e.1.1 < 384 := by
  rcases e with ⟨t, idx⟩
  by_contra hge
  dsimp only at hge
  have hact : (DLF.summary.syncModel L cid M₀ cuts).act t idx =
      ((DLF.threadProg n t.1)[idx]?.map (·.1)) := by
    simp only [DlfSummary.syncModel, SyncModel.act, hths t, DLF.stripRank, List.getElem?_map]
    cases (DLF.threadProg n t.1)[idx]? <;> rfl
  have htp : DLF.threadProg n t.1 = DLF.copyProg n (t.1 - 384) := by
    unfold DLF.threadProg
    simp only [show t.1 ≠ 0 by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega,
      show ¬(t.1 < 384) by omega, ↓reduceIte]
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
    (hths : ∀ t : Fin (DLF.summary.numSyncThreads L cid M₀ cuts),
      (DLF.summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = DLF.stripRank (DLF.threadProg n t.1))
    (hNCW : (DLF.summary.syncModel L cid M₀ cuts).NoCircularWait (DLF.summary.syncPlan L cid M₀ cuts))
    {t : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)} {i j : Nat} {p₁ p₂ : DLF.RankedAct}
    (hi : (DLF.threadProg n t.1)[i]? = some p₁) (hj : (DLF.threadProg n t.1)[j]? = some p₂)
    (hb : (DLF.summary.syncModel L cid M₀ cuts).Before (DLF.summary.syncPlan L cid M₀ cuts) (t, i) (t, j)) :
    (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
      (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (t, i) (t, j) := by
  have hlen : ((DLF.summary.syncModel L cid M₀ cuts).prog t).length = (DLF.threadProg n t.1).length := by
    simp [DlfSummary.syncModel, hths t, DLF.stripRank]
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
    (hths : ∀ t : Fin (DLF.summary.numSyncThreads L cid M₀ cuts),
      (DLF.summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = DLF.stripRank (DLF.threadProg n t.1))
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

/-- Semantic classification of an active occurrence `(i, a, t, p, iters)` against `DLF.summary`. -/
private inductive ClassifyOcc (L : Launch ℝ) (M₀ : Mem ℝ) (cuts : CutVal) (cid : Dim3) (n : Nat)
    (i : Nat) (a : SharedAccessSummary) (t p : Nat) (iters : List (Nat × Nat)) : Prop where
  | sVWrite (stage h step : Nat)
      (hst : stage < 2) (hh : h < 2) (hstep : step < n) (hpar : step % 2 = stage)
      (ht : t = 0) (hp : p = 0) (hi : i = if step < n - 1 then 6 + h else 8 + h)
      (hwr : a.write = true) (has : a.async = true) (hB : a.bytes = 16384)
      (hit : iters = if step < n - 1 then [(0, step)] else [])
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        addr = 1024 + 32768 * (stage : ℤ) + 16384 * (h : ℤ))
      (hEnd : ∃ an ∈ a.epoch.syncEnds, an.proxyFenced = true ∧
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat),
          t0.1 = 0 ∧
          (DLF.threadProg n 0)[idx]? = some (.contrib (mbarObjId (if stage = 0 then 48 else 56)) 1,
            ((step / 2 : Nat) : ℤ), if step < n - 1 then DLF.lBase step + 130 else DLF.eBase n + 30) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an (t0, idx))
      (hStartM : ∃ an ∈ a.epoch.syncStarts,
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat),
          t0.1 = 0 ∧
          (DLF.summary.syncModel L cid M₀ cuts).waitObj? (t0, idx) = some (mbarObjId (if stage = 0 then 64 else 72)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num (t0, idx) = ((step / 2 : Nat) : ℤ) - 1 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an (t0, idx))
      (hStartW : ∃ an ∈ a.epoch.syncStarts,
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx rk : Nat),
          t0.1 = 0 ∧
          rk = (if step < n - 1 then DLF.lBase step + (if h = 0 then 142 else 172) else DLF.eBase n + (if h = 0 then 42 else 72)) ∧
          (DLF.threadProg n 0)[idx]? = some (.waitRound (warpObjId 0 1),
            ((if step < n - 1 then 6 * step + 16 + h else 6 * (n - 1) + 13 + h : Nat) : ℤ), rk) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an (t0, idx))
  | sVRead (stage step : Nat)
      (hst : stage < 2) (hstep : step < n) (hpar : step % 2 = stage)
      (hwr : a.write = false) (has : a.async = true) (hB : a.bytes = 18432)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        1024 + 32768 * (stage : ℤ) ≤ addr ∧ addr + 18432 ≤ 33792 + 32768 * (stage : ℤ))
      (hStart : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (mbarObjId (if stage = 0 then 48 else 56)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = ((step / 2 : Nat) : ℤ) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEnd : step < n - 1 → ∃ an ∈ a.epoch.syncEnds, ∃ e₁ eM,
        DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
          cuts L cid M₀ t iters an e₁ ∧
        (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
        (DLF.summary.syncModel L cid M₀ cuts).contribObj? eM = some (mbarObjId (if stage = 0 then 64 else 72)) ∧
        (DLF.summary.syncPlan L cid M₀ cuts).num eM = ((step / 2 : Nat) : ℤ))
  | sKWrite (stage h step : Nat)
      (hst : stage < 2) (hh : h < 2) (hstep : step < n) (hpar : step % 2 = stage)
      (ht : t = 0) (hp : p = 0) (hi : i = if step = 0 then h else 4 + h)
      (hwr : a.write = true) (has : a.async = true) (hB : a.bytes = 16384)
      (hit : iters = if step = 0 then [] else [(0, step - 1)])
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        addr = 99328 + 32768 * (stage : ℤ) + 16384 * (h : ℤ))
      (hEnd : ∃ an ∈ a.epoch.syncEnds, an.proxyFenced = true ∧
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat),
          t0.1 = 0 ∧
          (DLF.threadProg n 0)[idx]? = some (.contrib (mbarObjId (if stage = 0 then 16 else 24)) 1,
            ((step / 2 : Nat) : ℤ), if step = 0 then 1030 else DLF.lBase (step - 1) + 30) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an (t0, idx))
      (hStartM : 1 ≤ step → ∃ an ∈ a.epoch.syncStarts,
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat),
          t0.1 = 0 ∧
          (DLF.summary.syncModel L cid M₀ cuts).waitObj? (t0, idx) = some (mbarObjId (if stage = 0 then 32 else 40)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num (t0, idx) = ((step / 2 : Nat) : ℤ) - 1 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an (t0, idx))
      (hStartW : 1 ≤ step → ∃ an ∈ a.epoch.syncStarts,
        ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx rk : Nat),
          t0.1 = 0 ∧
          rk = DLF.lBase (step - 1) + (if h = 0 then 42 else 72) ∧
          (DLF.threadProg n 0)[idx]? = some (.waitRound (warpObjId 0 1),
            ((6 * (step - 1) + 13 + h : Nat) : ℤ), rk) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an (t0, idx))
  | sKRead (stage step : Nat)
      (hst : stage < 2) (hstep : step < n) (hpar : step % 2 = stage)
      (hwr : a.write = false) (has : a.async = true) (hB : a.bytes = 16384)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        99328 + 32768 * (stage : ℤ) ≤ addr ∧ addr + 16384 ≤ 132096 + 32768 * (stage : ℤ))
      (hStart : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (mbarObjId (if stage = 0 then 16 else 24)) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = ((step / 2 : Nat) : ℤ) ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEnd : ∃ an ∈ a.epoch.syncEnds, ∃ e₁ eM,
        DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
          cuts L cid M₀ t iters an e₁ ∧
        (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
        (DLF.summary.syncModel L cid M₀ cuts).contribObj? eM = some (mbarObjId (if stage = 0 then 32 else 40)) ∧
        (DLF.summary.syncPlan L cid M₀ cuts).num eM = ((step / 2 : Nat) : ℤ))
  | sQWrite (h : Nat)
      (hh : h < 2) (ht : t = 0) (hp : p = 0) (hit : iters = []) (hi : i = 2 + h)
      (hwr : a.write = true) (has : a.async = true) (hB : a.bytes = 16384)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        addr = 66560 + 16384 * (h : ℤ))
      (hEnd : ∃ an ∈ a.epoch.syncEnds, an.proxyFenced = true ∧
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).contribObj? e = some (mbarObjId 0) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = 0 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
  | sQRead
      (hwr : a.write = false) (has : a.async = true) (hB : a.bytes = 8192)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        66560 ≤ addr ∧ addr + 8192 ≤ 99328)
      (hStart0 : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (mbarObjId 0) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = 0 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEndB1 : ∃ an ∈ a.epoch.syncEnds,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).contribObj? e = some (barObjId 1) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = 0 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
  | sOWrite (s : Nat)
      (hs : s < 8) (ht_lo : 128 ≤ t) (ht_hi : t < 384) (hp : p < 8) (hit : iters = [])
      (hi : i = consGroupBase t + 48 + s)
      (hwr : a.write = true) (has : a.async = false) (hB : a.bytes = 2)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        addr = (sOAddr s t p : ℤ))
      (hStart0 : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (mbarObjId 0) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = 0 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hStartB1 : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (barObjId 1) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = 0 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hEndB1 : ∃ an ∈ a.epoch.syncEnds, an.proxyFenced = true ∧
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).contribObj? e = some (barObjId 1) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = 1 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
  | sORead
      (hwr : a.write = false) (has : a.async = true) (hB : a.bytes = 16384)
      (haddr : ∀ addr, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some addr →
        66560 ≤ addr ∧ addr + 16384 ≤ 99328)
      (hStart0 : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (mbarObjId 0) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = 0 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)
      (hStartB1 : ∃ an ∈ a.epoch.syncStarts,
        ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (barObjId 1) ∧
          (DLF.summary.syncPlan L cid M₀ cuts).num e = 1 ∧
          DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
            cuts L cid M₀ t iters an e)

private theorem classify_occ {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {z16 : ℤ}
    (hz_lo : 1 ≤ z16) (hz_hi : z16 < 2 ^ 31)
    (hp16 : ∀ t, cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int z16))
    (htid : ∀ t, cutThreadEnv cuts L cid t .tid = some (.int (t : ℤ)))
    (hsz : (DLF.summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + DLF.numCopies ((z16 + 127) / 128).toNat)
    (hths : ∀ t : Fin (DLF.summary.numSyncThreads L cid M₀ cuts),
      (DLF.summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = DLF.stripRank (DLF.threadProg ((z16 + 127) / 128).toNat t.1))
    (hNCW : (DLF.summary.syncModel L cid M₀ cuts).NoCircularWait (DLF.summary.syncPlan L cid M₀ cuts))
    {i : Nat} {a : SharedAccessSummary} (hget : summary.sharedAccesses[i]? = some a)
    {t p : Nat} {iters : List (Nat × Nat)}
    (hocc : summary.ActiveSharedOcc L cid M₀ cuts a t p iters) :
    ClassifyOcc L M₀ cuts cid ((z16 + 127) / 128).toNat i a t p iters := by
  set n := ((z16 + 127) / 128).toNat
  set M := DLF.summary.syncModel L cid M₀ cuts
  set P := DLF.summary.syncPlan L cid M₀ cuts
  let mkFin : ∀ u < 384, Fin (DLF.summary.numSyncThreads L cid M₀ cuts) := fun u hu =>
    ⟨u, by simp only [DlfSummary.numSyncThreads, hsz]; omega⟩
  obtain ⟨hi348, hspec⟩ := accessSpec_of_getElem? hget
  obtain ⟨ht384, hp_lt, hvit, hguard⟩ := hocc
  have hp16_acc : accessValEnv cuts L cid t p iters (.param 16 .w32) = some (.int z16) := by
    simp [accessValEnv, hp16]
  have hp16_sync : iterListEnv (cutThreadEnv cuts L cid t) iters (.param 16 .w32) = some (.int z16) := by
    simp [iterListEnv, hp16]
  have htid_acc : accessValEnv cuts L cid t p iters .tid = some (.int (t : ℤ)) := by
    simp [accessValEnv, htid]
  have hpart_acc : accessValEnv cuts L cid t p iters .accessPart = some (.int (p : ℤ)) := by
    simp [accessValEnv]
  have oeA : OuterExtra (accessValEnv cuts L cid t p iters) M₀ n :=
    eval_outerExtra (DLF.eval_outerVals hp16_acc hz_lo hz_hi)
  have oeS : OuterExtra (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ n :=
    eval_outerExtra (DLF.eval_outerVals hp16_sync hz_lo hz_hi)
  have tvA : TidVals (accessValEnv cuts L cid t p iters) M₀ t := eval_tidVals htid_acc ht384
  have hn1 : 1 ≤ n := oeA.ho.hn1
  by_cases hi10 : i < 10
  · interval_cases i <;> dsimp only [AccessSpec] at hspec
    · -- id = 0: sK[0] prologue write h=0
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have hp0 : p = 0 := by omega
      rw [hgd, holdsIn_iff_evalInt_one, tvA.ht147, Option.some.injEq] at hguard
      have ht0 : t = 0 := by split_ifs at hguard <;> omega
      subst ht0 hp0
      refine ClassifyOcc.sKWrite 0 0 0 (by omega) (by omega) (by omega) rfl rfl rfl rfl hwr has hB rfl
        (fun addr ha => by rw [haddr] at ha; simp [evalInt_const] at ha; omega) ?_ (fun h => by omega) (fun h => by omega)
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbar16_pro n
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ⟨_, hE, rfl, mkFin 0 (by omega), idx, rfl, hidx,
        ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
         by simp [evalInt_const, hnum]⟩⟩
    · -- id = 1: sK[0] prologue write h=1
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have hp0 : p = 0 := by omega
      rw [hgd, holdsIn_iff_evalInt_one, tvA.ht147, Option.some.injEq] at hguard
      have ht0 : t = 0 := by split_ifs at hguard <;> omega
      subst ht0 hp0
      refine ClassifyOcc.sKWrite 0 1 0 (by omega) (by omega) (by omega) rfl rfl rfl rfl hwr has hB rfl
        (fun addr ha => by rw [haddr] at ha; simp [evalInt_const] at ha; omega) ?_ (fun h => by omega) (fun h => by omega)
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbar16_pro n
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ⟨_, hE, rfl, mkFin 0 (by omega), idx, rfl, hidx,
        ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
         by simp [evalInt_const, hnum]⟩⟩
    · -- id = 2: sQ write h=0
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have hp0 : p = 0 := by omega
      rw [hgd, holdsIn_iff_evalInt_one, tvA.ht147, Option.some.injEq] at hguard
      have ht0 : t = 0 := by split_ifs at hguard <;> omega
      subst ht0 hp0
      refine ClassifyOcc.sQWrite 0 (by omega) rfl rfl rfl rfl hwr has hB
        (fun addr ha => by rw [haddr] at ha; simp [evalInt_const] at ha; omega) ?_
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbar0_pro n
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ⟨_, hE, rfl, (mkFin 0 (by omega), idx), hc, hnum,
        ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
         by simp [evalInt_const, hnum]⟩⟩
    · -- id = 3: sQ write h=1
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hE⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have hp0 : p = 0 := by omega
      rw [hgd, holdsIn_iff_evalInt_one, tvA.ht147, Option.some.injEq] at hguard
      have ht0 : t = 0 := by split_ifs at hguard <;> omega
      subst ht0 hp0
      refine ClassifyOcc.sQWrite 1 (by omega) rfl rfl rfl rfl hwr has hB
        (fun addr ha => by rw [haddr] at ha; simp [evalInt_const] at ha; omega) ?_
      obtain ⟨idx, hidx⟩ := prodProg_mem_mbar0_pro n
      obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
      exact ⟨_, hE, rfl, (mkFin 0 (by omega), idx), hc, hnum,
        ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inl rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
         by simp [evalInt_const, hnum]⟩⟩
    · -- id = 4: sK loop write h=0
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hSW, hE1, hE2⟩ := hspec
      have hp0 : p = 0 := by omega
      obtain ⟨k, hkn, hit_eq⟩ := validIters_single (hit ▸ hvit) (fun k =>
        (eval_outerExtra (DLF.eval_outerVals (by simp [iterListEnv, hp16] : iterListEnv (cutThreadEnv cuts L cid t) [(0, k)] (.param 16 .w32) = some (.int z16)) hz_lo hz_hi)).ht7)
      subst hit_eq hp0
      have ht0 : t = 0 := by
        rw [hgd, holdsIn_iff_evalInt_one] at hguard
        unfold t148 at hguard
        have h148 : evalInt (accessValEnv cuts L cid t 0 [(0, k)]) M₀ (.app2 (.pbin .and) t4 t147) =
            some (if ((if 2 ≤ n then (1 : ℤ) else 0) == 1 && (if t = 0 then (1 : ℤ) else 0) == 1) then 1 else 0) :=
          evalInt_pbin oeA.ht4 tvA.ht147 (by simp only [Fn2.eval, Option.some.injEq])
        rw [h148, Option.some.injEq] at hguard
        by_cases ht : t = 0
        · exact ht
        · simp [ht] at hguard
      subst ht0
      have leA := eval_loopExtra oeA (by simp [accessValEnv]) hkn
      have leS := eval_loopExtra oeS (by simp [iterListEnv]) hkn
      refine ClassifyOcc.sKWrite ((k + 1) % 2) 0 (k + 1) (by omega) (by omega) (by omega) rfl rfl rfl (by simp) hwr has hB (by simp)
        (fun addr ha => by
          rw [haddr] at ha
          have he : evalInt (accessValEnv cuts L cid 0 0 [(0, k)]) M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t149 (.const 99328)) =
              some (99328 + 32768 * (((k + 1) % 2 : Nat) : ℤ)) :=
            evalInt_ibin leA.ht149 (evalInt_const _ _ 99328) (by
              simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
                Option.map_some, Option.some.injEq]; omega)
          rw [he, Option.some.injEq] at ha; omega)
        ?_ ?_ ?_
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarKF_loop hkn
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 0
        · have hst : (k + 1) % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE2, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht32, hkpar]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [leS.ht25, hnum]⟩⟩
        · have hk1 : k % 2 = 1 := by omega
          have hst : (k + 1) % 2 = 0 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE1, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht31, hk1]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [leS.ht24, hnum]; congr 1; omega⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_mbarKE_loop hkn
        obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 0
        · have hst : (k + 1) % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS2, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht20, hkpar]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [leS.ht151, hnum] <;> exact congrArg some (by omega)⟩⟩
        · have hk1 : k % 2 = 1 := by omega
          have hst : (k + 1) % 2 = 0 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS1, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht15, hk1]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [leS.ht150, hnum]; congr 1; omega⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_w1_loopK (h := 0) hkn (by omega)
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        refine ⟨_, hSW, mkFin 0 (by omega), idx, DLF.lBase k + 42, rfl, rfl, by simpa using hidx,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hw,
           by rw [leS.ht29, hnum]⟩⟩
    · -- id = 5: sK loop write h=1
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hSW, hE1, hE2⟩ := hspec
      have hp0 : p = 0 := by omega
      obtain ⟨k, hkn, hit_eq⟩ := validIters_single (hit ▸ hvit) (fun k =>
        (eval_outerExtra (DLF.eval_outerVals (by simp [iterListEnv, hp16] : iterListEnv (cutThreadEnv cuts L cid t) [(0, k)] (.param 16 .w32) = some (.int z16)) hz_lo hz_hi)).ht7)
      subst hit_eq hp0
      have ht0 : t = 0 := by
        rw [hgd, holdsIn_iff_evalInt_one] at hguard
        unfold t148 at hguard
        have h148 : evalInt (accessValEnv cuts L cid t 0 [(0, k)]) M₀ (.app2 (.pbin .and) t4 t147) =
            some (if ((if 2 ≤ n then (1 : ℤ) else 0) == 1 && (if t = 0 then (1 : ℤ) else 0) == 1) then 1 else 0) :=
          evalInt_pbin oeA.ht4 tvA.ht147 (by simp only [Fn2.eval, Option.some.injEq])
        rw [h148, Option.some.injEq] at hguard
        by_cases ht : t = 0
        · exact ht
        · simp [ht] at hguard
      subst ht0
      have leA := eval_loopExtra oeA (by simp [accessValEnv]) hkn
      have leS := eval_loopExtra oeS (by simp [iterListEnv]) hkn
      refine ClassifyOcc.sKWrite ((k + 1) % 2) 1 (k + 1) (by omega) (by omega) (by omega) rfl rfl rfl (by simp) hwr has hB (by simp)
        (fun addr ha => by
          rw [haddr] at ha
          have he : evalInt (accessValEnv cuts L cid 0 0 [(0, k)]) M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t149 (.const 115712)) =
              some (115712 + 32768 * (((k + 1) % 2 : Nat) : ℤ)) :=
            evalInt_ibin leA.ht149 (evalInt_const _ _ 115712) (by
              simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
                Option.map_some, Option.some.injEq]; omega)
          rw [he, Option.some.injEq] at ha; omega)
        ?_ ?_ ?_
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarKF_loop hkn
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 0
        · have hst : (k + 1) % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE2, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht32, hkpar]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [leS.ht25, hnum]⟩⟩
        · have hk1 : k % 2 = 1 := by omega
          have hst : (k + 1) % 2 = 0 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE1, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht31, hk1]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [leS.ht24, hnum]; congr 1; omega⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_mbarKE_loop hkn
        obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 0
        · have hst : (k + 1) % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS2, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht20, hkpar]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [leS.ht151, hnum] <;> exact congrArg some (by omega)⟩⟩
        · have hk1 : k % 2 = 1 := by omega
          have hst : (k + 1) % 2 = 0 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS1, mkFin 0 (by omega), idx, rfl, by simpa [hst] using hw, by rw [hnum]; omega,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht15, hk1]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [leS.ht150, hnum]; congr 1; omega⟩⟩
      · intro _
        obtain ⟨idx, hidx⟩ := prodProg_mem_w1_loopK (h := 1) hkn (by omega)
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        refine ⟨_, hSW, mkFin 0 (by omega), idx, DLF.lBase k + 72, rfl, rfl, by simpa using hidx,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hw,
           by rw [leS.ht33, hnum]⟩⟩
    · -- id = 6: sV loop write h=0
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hSW, hE1, hE2⟩ := hspec
      have hp0 : p = 0 := by omega
      obtain ⟨k, hkn, hit_eq⟩ := validIters_single (hit ▸ hvit) (fun k =>
        (eval_outerExtra (DLF.eval_outerVals (by simp [iterListEnv, hp16] : iterListEnv (cutThreadEnv cuts L cid t) [(0, k)] (.param 16 .w32) = some (.int z16)) hz_lo hz_hi)).ht7)
      subst hit_eq hp0
      have hkn' : k < n - 1 := hkn
      have ht0 : t = 0 := by
        rw [hgd, holdsIn_iff_evalInt_one] at hguard
        unfold t148 at hguard
        have h148 : evalInt (accessValEnv cuts L cid t 0 [(0, k)]) M₀ (.app2 (.pbin .and) t4 t147) =
            some (if ((if 2 ≤ n then (1 : ℤ) else 0) == 1 && (if t = 0 then (1 : ℤ) else 0) == 1) then 1 else 0) :=
          evalInt_pbin oeA.ht4 tvA.ht147 (by simp only [Fn2.eval, Option.some.injEq])
        rw [h148, Option.some.injEq] at hguard
        by_cases ht : t = 0
        · exact ht
        · simp [ht] at hguard
      subst ht0
      have leA := eval_loopExtra oeA (by simp [accessValEnv]) hkn
      have leS := eval_loopExtra oeS (by simp [iterListEnv]) hkn
      refine ClassifyOcc.sVWrite (k % 2) 0 k (by omega) (by omega) (by omega) rfl rfl rfl (by simp only [hkn', ↓reduceIte]) hwr has hB (by simp only [hkn', ↓reduceIte])
        (fun addr ha => by
          rw [haddr] at ha
          have he : evalInt (accessValEnv cuts L cid 0 0 [(0, k)]) M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t152 (.const 1024)) =
              some (1024 + 32768 * ((k % 2 : Nat) : ℤ)) :=
            evalInt_ibin leA.ht152 (evalInt_const _ _ 1024) (by
              simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
                Option.map_some, Option.some.injEq]; omega)
          rw [he, Option.some.injEq] at ha; omega)
        ?_ ?_ ?_
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarVF_loop hkn'
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 0
        · simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE1, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hkpar, hkn'] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht42, hkpar]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [leS.ht25, hnum]; congr 1; omega⟩⟩
        · have hk1 : k % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE2, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hk1, hkn'] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht43, hk1]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [leS.ht23, hnum]⟩⟩
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarVE_loop hkn'
        obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 0
        · simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS1, mkFin 0 (by omega), idx, rfl, by simpa [hkpar] using hw, hnum,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht36, hkpar]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [leS.ht151, hnum] <;> exact congrArg some (by omega)⟩⟩
        · have hk1 : k % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS2, mkFin 0 (by omega), idx, rfl, by simpa [hk1] using hw, hnum,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht37, hk1]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [leS.ht153 hk1, hnum]⟩⟩
      · obtain ⟨idx, hidx⟩ := prodProg_mem_w1_loopV (h := 0) hkn' (by omega)
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        refine ⟨_, hSW, mkFin 0 (by omega), idx, DLF.lBase k + 142, rfl, by simp [hkn'], by simpa [hkn'] using hidx,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hw,
           by rw [leS.ht40, hnum]⟩⟩
    · -- id = 7: sV loop write h=1
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hSW, hE1, hE2⟩ := hspec
      have hp0 : p = 0 := by omega
      obtain ⟨k, hkn, hit_eq⟩ := validIters_single (hit ▸ hvit) (fun k =>
        (eval_outerExtra (DLF.eval_outerVals (by simp [iterListEnv, hp16] : iterListEnv (cutThreadEnv cuts L cid t) [(0, k)] (.param 16 .w32) = some (.int z16)) hz_lo hz_hi)).ht7)
      subst hit_eq hp0
      have hkn' : k < n - 1 := hkn
      have ht0 : t = 0 := by
        rw [hgd, holdsIn_iff_evalInt_one] at hguard
        unfold t148 at hguard
        have h148 : evalInt (accessValEnv cuts L cid t 0 [(0, k)]) M₀ (.app2 (.pbin .and) t4 t147) =
            some (if ((if 2 ≤ n then (1 : ℤ) else 0) == 1 && (if t = 0 then (1 : ℤ) else 0) == 1) then 1 else 0) :=
          evalInt_pbin oeA.ht4 tvA.ht147 (by simp only [Fn2.eval, Option.some.injEq])
        rw [h148, Option.some.injEq] at hguard
        by_cases ht : t = 0
        · exact ht
        · simp [ht] at hguard
      subst ht0
      have leA := eval_loopExtra oeA (by simp [accessValEnv]) hkn
      have leS := eval_loopExtra oeS (by simp [iterListEnv]) hkn
      refine ClassifyOcc.sVWrite (k % 2) 1 k (by omega) (by omega) (by omega) rfl rfl rfl (by simp only [hkn', ↓reduceIte]) hwr has hB (by simp only [hkn', ↓reduceIte])
        (fun addr ha => by
          rw [haddr] at ha
          have he : evalInt (accessValEnv cuts L cid 0 0 [(0, k)]) M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t152 (.const 17408)) =
              some (17408 + 32768 * ((k % 2 : Nat) : ℤ)) :=
            evalInt_ibin leA.ht152 (evalInt_const _ _ 17408) (by
              simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
                Option.map_some, Option.some.injEq]; omega)
          rw [he, Option.some.injEq] at ha; omega)
        ?_ ?_ ?_
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarVF_loop hkn'
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 0
        · simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE1, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hkpar, hkn'] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht42, hkpar]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [leS.ht25, hnum]; congr 1; omega⟩⟩
        · have hk1 : k % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE2, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hk1, hkn'] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht43, hk1]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [leS.ht23, hnum]⟩⟩
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarVE_loop hkn'
        obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hkpar : k % 2 = 0
        · simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS1, mkFin 0 (by omega), idx, rfl, by simpa [hkpar] using hw, hnum,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht36, hkpar]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [leS.ht151, hnum] <;> exact congrArg some (by omega)⟩⟩
        · have hk1 : k % 2 = 1 := by omega
          simp only [hkpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS2, mkFin 0 (by omega), idx, rfl, by simpa [hk1] using hw, hnum,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht37, hk1]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [leS.ht153 hk1, hnum]⟩⟩
      · obtain ⟨idx, hidx⟩ := prodProg_mem_w1_loopV (h := 1) hkn' (by omega)
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        refine ⟨_, hSW, mkFin 0 (by omega), idx, DLF.lBase k + 172, rfl, by simp [hkn'], by simpa [hkn'] using hidx,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hw,
           by rw [leS.ht44, hnum]⟩⟩
    · -- id = 8: sV epilogue write h=0
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hSW, hE1, hE2⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have hp0 : p = 0 := by omega
      rw [hgd, holdsIn_iff_evalInt_one, tvA.ht147, Option.some.injEq] at hguard
      have ht0 : t = 0 := by split_ifs at hguard <;> omega
      subst ht0 hp0
      refine ClassifyOcc.sVWrite ((n - 1) % 2) 0 (n - 1) (by omega) (by omega) (by omega) rfl rfl rfl (by simp) hwr has hB (by simp)
        (fun addr ha => by
          rw [haddr] at ha
          have he : evalInt (accessValEnv cuts L cid 0 0 []) M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t154 (.const 1024)) =
              some (1024 + 32768 * (((n - 1) % 2 : Nat) : ℤ)) :=
            evalInt_ibin oeA.ht154 (evalInt_const _ _ 1024) (by
              simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
                Option.map_some, Option.some.injEq]; omega)
          rw [he, Option.some.injEq] at ha; omega)
        ?_ ?_ ?_
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarVF_epi hn1
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hpar : (n - 1) % 2 = 0
        · simp only [hpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE1, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hpar] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [oeS.ht51, hpar]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [oeS.ht62, hnum]; congr 1; omega⟩⟩
        · have hpar1 : (n - 1) % 2 = 1 := by omega
          simp only [hpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE2, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hpar1] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [oeS.ht55, hpar1]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [oeS.ht63, hnum]⟩⟩
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarVE_epi hn1
        obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hpar : (n - 1) % 2 = 0
        · simp only [hpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS1, mkFin 0 (by omega), idx, rfl, by simpa [hpar] using hw, hnum,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [oeS.ht51, hpar]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [oeS.ht156 hpar, hnum]⟩⟩
        · have hpar1 : (n - 1) % 2 = 1 := by omega
          simp only [hpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS2, mkFin 0 (by omega), idx, rfl, by simpa [hpar1] using hw, hnum,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [oeS.ht55, hpar1]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [oeS.ht158 hpar1, hnum]⟩⟩
      · obtain ⟨idx, hidx⟩ := prodProg_mem_w1_epiV (n := n) (h := 0) (by omega)
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        refine ⟨_, hSW, mkFin 0 (by omega), idx, DLF.eBase n + 42, rfl, by simp, by simpa using hidx,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hw,
           by rw [oeS.ht64, hnum]⟩⟩
    · -- id = 9: sV epilogue write h=1
      obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hSW, hE1, hE2⟩ := hspec
      have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
      have hp0 : p = 0 := by omega
      rw [hgd, holdsIn_iff_evalInt_one, tvA.ht147, Option.some.injEq] at hguard
      have ht0 : t = 0 := by split_ifs at hguard <;> omega
      subst ht0 hp0
      refine ClassifyOcc.sVWrite ((n - 1) % 2) 1 (n - 1) (by omega) (by omega) (by omega) rfl rfl rfl (by simp) hwr has hB (by simp)
        (fun addr ha => by
          rw [haddr] at ha
          have he : evalInt (accessValEnv cuts L cid 0 0 []) M₀ (.app2 (.ibin .add ⟨.b, .w32⟩) t154 (.const 17408)) =
              some (17408 + 32768 * (((n - 1) % 2 : Nat) : ℤ)) :=
            evalInt_ibin oeA.ht154 (evalInt_const _ _ 17408) (by
              simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
                Option.map_some, Option.some.injEq]; omega)
          rw [he, Option.some.injEq] at ha; omega)
        ?_ ?_ ?_
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarVF_epi hn1
        obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hpar : (n - 1) % 2 = 0
        · simp only [hpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE1, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hpar] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [oeS.ht51, hpar]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [oeS.ht62, hnum]; congr 1; omega⟩⟩
        · have hpar1 : (n - 1) % 2 = 1 := by omega
          simp only [hpar, ↓reduceIte] at hidx hc hnum
          refine ⟨_, hE2, rfl, mkFin 0 (by omega), idx, rfl, by simpa [hpar1] using hidx,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [oeS.ht55, hpar1]; rfl), Or.inl rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hc,
             by rw [oeS.ht63, hnum]⟩⟩
      · obtain ⟨idx, hidx⟩ := prodProg_mem_mbarVE_epi hn1
        obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        by_cases hpar : (n - 1) % 2 = 0
        · simp only [hpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS1, mkFin 0 (by omega), idx, rfl, by simpa [hpar] using hw, hnum,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [oeS.ht51, hpar]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [oeS.ht156 hpar, hnum]⟩⟩
        · have hpar1 : (n - 1) % 2 = 1 := by omega
          simp only [hpar, ↓reduceIte] at hw hnum
          refine ⟨_, hS2, mkFin 0 (by omega), idx, rfl, by simpa [hpar1] using hw, hnum,
            ⟨holdsIn_iff_evalInt_one.mpr (by rw [oeS.ht55, hpar1]; rfl), Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by rw [oeS.ht158 hpar1, hnum]⟩⟩
      · obtain ⟨idx, hidx⟩ := prodProg_mem_w1_epiV (n := n) (h := 1) (by omega)
        obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin 0 (by omega)) hidx
        refine ⟨_, hSW, mkFin 0 (by omega), idx, DLF.eBase n + 72, rfl, by simp, by simpa using hidx,
          ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
           by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hw,
           by rw [oeS.ht65, hnum]⟩⟩
  · -- Consumer entries 10..347
    have hspec_c : consGroupSpec (consGroupInfo i).2.1 (consGroupInfo i).2.2.1 (consGroupInfo i).2.2.2 a := by
      cases i with
      | zero => omega
      | succ i1 => cases i1 with | zero => omega | succ i2 => cases i2 with | zero => omega | succ i3 => cases i3 with | zero => omega | succ i4 => cases i4 with | zero => omega | succ i5 => cases i5 with | zero => omega | succ i6 => cases i6 with | zero => omega | succ i7 => cases i7 with | zero => omega | succ i8 => cases i8 with | zero => omega | succ i9 => cases i9 with | zero => omega | succ _ => exact hspec
    set base := (consGroupInfo i).1
    set off := (consGroupInfo i).2.1
    set gStr := (consGroupInfo i).2.2.1
    set gLoop := (consGroupInfo i).2.2.2
    have hinfo_props :
        i = base + off ∧ off < 57 ∧ (off = 56 → i < 124) ∧
        (HoldsIn (accessValEnv cuts L cid t p iters) M₀ gStr →
          128 ≤ t ∧ t < 384 ∧ consGroupBase t = base ∧ (i < 124 → t < 160)) ∧
        (HoldsIn (accessValEnv cuts L cid t p iters) M₀ gLoop →
          128 ≤ t ∧ t < 384 ∧ consGroupBase t = base ∧ (i < 124 → t < 160)) := by
      have extract_loop : ∀ g : SymTerm,
          (HoldsIn (accessValEnv cuts L cid t p iters) M₀ g → 128 ≤ t ∧ t < 384 ∧ consGroupBase t = base ∧ (i < 124 → t < 160)) →
          ∀ P : Prop, [Decidable P] → evalInt (accessValEnv cuts L cid t p iters) M₀ g = some (if P then 1 else 0) →
          HoldsIn (accessValEnv cuts L cid t p iters) M₀ (.app2 (.pbin .and) t80 g) →
          128 ≤ t ∧ t < 384 ∧ consGroupBase t = base ∧ (i < 124 → t < 160) := by
        intro g hg P _ heg hl
        rw [holdsIn_iff_evalInt_one] at hl
        have hp : evalInt (accessValEnv cuts L cid t p iters) M₀ (.app2 (.pbin .and) t80 g) =
            some (if ((if 2 ≤ n then (1 : ℤ) else 0) == 1 && (if P then (1 : ℤ) else 0) == 1) then 1 else 0) :=
          evalInt_pbin oeA.ht80 heg (by simp only [Fn2.eval, Option.some.injEq])
        rw [hp, Option.some.injEq] at hl
        by_cases hP : P
        · exact hg (holdsIn_iff_evalInt_one.mpr (by rw [heg, if_pos hP]))
        · simp [hP] at hl
      by_cases h1 : i < 67
      · have hb : base = 10 := by simp [base, consGroupInfo, h1]
        have ho : off = i - 10 := by simp [off, consGroupInfo, h1]
        have hgs : gStr = t167 := by simp [gStr, consGroupInfo, h1]
        have hgl : gLoop = t181 := by simp [gLoop, consGroupInfo, h1]
        have hstr : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t167 →
            128 ≤ t ∧ t < 384 ∧ consGroupBase t = base ∧ (i < 124 → t < 160) := by
          intro h; rw [holdsIn_iff_evalInt_one, tvA.ht167, Option.some.injEq] at h
          have ht128 : t = 128 := by split_ifs at h <;> omega
          subst ht128; exact ⟨by omega, by omega, by rw [hb]; rfl, fun _ => by omega⟩
        exact ⟨by omega, by omega, fun _ => by omega, by rw [hgs]; exact hstr,
          by rw [hgl]; exact extract_loop t167 hstr (t = 128) tvA.ht167⟩
      · by_cases h2 : i < 124
        · have hb : base = 67 := by simp [base, consGroupInfo, h1, h2]
          have ho : off = i - 67 := by simp [off, consGroupInfo, h1, h2]
          have hgs : gStr = t321 := by simp [gStr, consGroupInfo, h1, h2]
          have hgl : gLoop = t322 := by simp [gLoop, consGroupInfo, h1, h2]
          have hstr : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t321 →
              128 ≤ t ∧ t < 384 ∧ consGroupBase t = base ∧ (i < 124 → t < 160) := by
            intro h; rw [holdsIn_iff_evalInt_one, tvA.ht321, Option.some.injEq] at h
            have htr : 129 ≤ t ∧ t < 160 := by split_ifs at h <;> omega
            exact ⟨by omega, by omega, by rw [hb]; unfold consGroupBase; split_ifs <;> omega, fun _ => htr.2⟩
          exact ⟨by omega, by omega, fun _ => by omega, by rw [hgs]; exact hstr,
            by rw [hgl]; exact extract_loop t321 hstr (129 ≤ t ∧ t < 160) tvA.ht321⟩
        · by_cases h3 : i < 180
          · have hb : base = 124 := by simp [base, consGroupInfo, h1, h2, h3]
            have ho : off = i - 124 := by simp [off, consGroupInfo, h1, h2, h3]
            have hgs : gStr = t323 := by simp [gStr, consGroupInfo, h1, h2, h3]
            have hgl : gLoop = t324 := by simp [gLoop, consGroupInfo, h1, h2, h3]
            have hstr : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t323 →
                128 ≤ t ∧ t < 384 ∧ consGroupBase t = base ∧ (i < 124 → t < 160) := by
              intro h; rw [holdsIn_iff_evalInt_one, tvA.ht323, Option.some.injEq] at h
              have htr : 160 ≤ t ∧ t < 256 ∧ t % 32 = 0 := by split_ifs at h <;> omega
              exact ⟨by omega, by omega, by rw [hb]; unfold consGroupBase; split_ifs <;> omega, fun hlt => by omega⟩
            exact ⟨by omega, by omega, fun _ => by omega, by rw [hgs]; exact hstr,
              by rw [hgl]; exact extract_loop t323 hstr (160 ≤ t ∧ t < 256 ∧ t % 32 = 0) tvA.ht323⟩
          · by_cases h4 : i < 236
            · have hb : base = 180 := by simp [base, consGroupInfo, h1, h2, h3, h4]
              have ho : off = i - 180 := by simp [off, consGroupInfo, h1, h2, h3, h4]
              have hgs : gStr = t325 := by simp [gStr, consGroupInfo, h1, h2, h3, h4]
              have hgl : gLoop = t326 := by simp [gLoop, consGroupInfo, h1, h2, h3, h4]
              have hstr : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t325 →
                  128 ≤ t ∧ t < 384 ∧ consGroupBase t = base ∧ (i < 124 → t < 160) := by
                intro h; rw [holdsIn_iff_evalInt_one, tvA.ht325, Option.some.injEq] at h
                have htr : 160 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0 := by split_ifs at h <;> omega
                exact ⟨by omega, by omega, by rw [hb]; unfold consGroupBase; split_ifs <;> omega, fun hlt => by omega⟩
              exact ⟨by omega, by omega, fun _ => by omega, by rw [hgs]; exact hstr,
                by rw [hgl]; exact extract_loop t325 hstr (160 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0) tvA.ht325⟩
            · by_cases h5 : i < 292
              · have hb : base = 236 := by simp [base, consGroupInfo, h1, h2, h3, h4, h5]
                have ho : off = i - 236 := by simp [off, consGroupInfo, h1, h2, h3, h4, h5]
                have hgs : gStr = t328 := by simp [gStr, consGroupInfo, h1, h2, h3, h4, h5]
                have hgl : gLoop = t329 := by simp [gLoop, consGroupInfo, h1, h2, h3, h4, h5]
                have hstr : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t328 →
                    128 ≤ t ∧ t < 384 ∧ consGroupBase t = base ∧ (i < 124 → t < 160) := by
                  intro h; rw [holdsIn_iff_evalInt_one, tvA.ht328, Option.some.injEq] at h
                  have htr : 256 ≤ t ∧ t < 384 ∧ t % 32 = 0 := by split_ifs at h <;> omega
                  exact ⟨by omega, by omega, by rw [hb]; unfold consGroupBase; split_ifs <;> omega, fun hlt => by omega⟩
                exact ⟨by omega, by omega, fun _ => by omega, by rw [hgs]; exact hstr,
                  by rw [hgl]; exact extract_loop t328 hstr (256 ≤ t ∧ t < 384 ∧ t % 32 = 0) tvA.ht328⟩
              · have hb : base = 292 := by simp [base, consGroupInfo, h1, h2, h3, h4, h5]
                have ho : off = i - 292 := by simp [off, consGroupInfo, h1, h2, h3, h4, h5]
                have hgs : gStr = t330 := by simp [gStr, consGroupInfo, h1, h2, h3, h4, h5]
                have hgl : gLoop = t331 := by simp [gLoop, consGroupInfo, h1, h2, h3, h4, h5]
                have hstr : HoldsIn (accessValEnv cuts L cid t p iters) M₀ t330 →
                    128 ≤ t ∧ t < 384 ∧ consGroupBase t = base ∧ (i < 124 → t < 160) := by
                  intro h; rw [holdsIn_iff_evalInt_one, tvA.ht330, Option.some.injEq] at h
                  have htr : 256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0 := by split_ifs at h <;> omega
                  exact ⟨by omega, by omega, by rw [hb]; unfold consGroupBase; split_ifs <;> omega, fun hlt => by omega⟩
                exact ⟨by omega, by omega, fun _ => by omega, by rw [hgs]; exact hstr,
                  by rw [hgl]; exact extract_loop t330 hstr (256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0) tvA.ht330⟩
    obtain ⟨hi_eq, hoff57, hoff56_lt, hgStr_ok, hgLoop_ok⟩ := hinfo_props
    unfold consGroupSpec at hspec_c
    by_cases h16 : off < 16
    · simp only [h16, ↓reduceIte] at hspec_c
      by_cases hmod16 : off % 2 = 0
      · simp only [hmod16, ↓reduceIte] at hspec_c
        -- sQ prologue read
        obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS0, hEB1⟩ := hspec_c
        obtain ⟨ht1, ht2, _, _⟩ := hgStr_ok (hgd ▸ hguard)
        refine ClassifyOcc.sQRead hwr has hB (fun addr ha => by rw [haddr] at ha; exact (eval_sQ_range tvA ht1 ht2 (by omega)).1 addr ha) ?_ ?_
        · obtain ⟨idx, hidx⟩ := consProg_mem_mbar0 (n := n) ht1 ht2
          obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
          exact ⟨_, hS0, (mkFin t ht2, idx), hw, hnum,
            ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by simp [evalInt_const, hnum]⟩⟩
        · obtain ⟨idx, hidx⟩ := (consProg_mem_bar1_r0 (n := n) ht1 ht2).1
          obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx
          exact ⟨_, hEB1, (mkFin t ht2, idx), hc, hnum,
            ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc,
             by simp [evalInt_const, hnum]⟩⟩
      · simp only [hmod16, ↓reduceIte] at hspec_c
        -- sK[0] prologue read
        obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS16, hEW2⟩ := hspec_c
        obtain ⟨ht1, ht2, _, _⟩ := hgStr_ok (hgd ▸ hguard)
        set j := off / 2
        have hj8 : j < 8 := by omega
        refine ClassifyOcc.sKRead 0 0 (by omega) (by omega) rfl hwr has hB (fun addr ha => by
          rw [haddr] at ha; split_ifs at ha <;> (simp [evalInt_const] at ha; omega)) ?_ ?_
        · obtain ⟨idx, hidx⟩ := consProg_mem_mbar16_pro (n := n) ht1 ht2
          obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
          exact ⟨_, hS16, (mkFin t ht2, idx), hw, hnum,
            ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
             by simp [evalInt_const, hnum]⟩⟩
        · set tl := 32 * (t / 32)
          have htl1 : 128 ≤ tl := by omega
          have htl2 : tl < 384 := by omega
          have htl_w : tl / 32 = t / 32 := by omega
          have htl_lead : tl % 32 = 0 := by omega
          obtain ⟨idx1, hidx1⟩ := (consProg_mem_w2_pro (n := n) ht1 ht2 hj8).1
          obtain ⟨hc1, _, hnum1⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx1
          obtain ⟨idxW, hidxW⟩ := (consProg_mem_w2_pro (n := n) htl1 htl2 hj8).2
          obtain ⟨hwW, hnumW⟩ := DLF.waitRound_of_getElem? hths (t := mkFin tl htl2) hidxW
          obtain ⟨idxM, hidxM⟩ := consProg_mem_mbar32_pro (n := n) htl1 htl2 htl_lead
          obtain ⟨hcM, _, hnumM⟩ := DLF.contrib_of_getElem? hths (t := mkFin tl htl2) hidxM
          have h1W : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin t ht2, idx1) (mkFin tl htl2, idxW) :=
            SyncModel.BeforeWhen.of_edge (.phase hc1 (by simpa [htl_w] using hwW) (by rw [hnum1, hnumW])
              ⟨fun _ => htl2, fun _ o ho => by rw [hc1, Option.some.injEq] at ho; subst ho; simp [warpObjId], fun _ _ => allMbarRel_dlf⟩)
          have hWM : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin tl htl2, idxW) (mkFin tl htl2, idxM) :=
            beforeWhen_of_sameThread_before hths hNCW hidxW hidxM
              (DLF.before_of_rank_lt hn1 hths (t := mkFin tl htl2) hidxW hidxM (by dsimp only; omega))
          exact ⟨_, hEW2, (mkFin t ht2, idx1), (mkFin tl htl2, idxM),
            ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
             by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hc1,
             by simp [evalInt_const, hnum1]⟩,
            h1W.trans hWM, hcM, hnumM⟩
    · simp only [h16, ↓reduceIte] at hspec_c
      by_cases h32 : off < 32
      · simp only [h32, ↓reduceIte] at hspec_c
        by_cases hmod32 : off % 2 = 0
        · simp only [hmod32, ↓reduceIte] at hspec_c
          -- sQ loop read
          obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS0, hEB1⟩ := hspec_c
          obtain ⟨ht1, ht2, _, _⟩ := hgLoop_ok (hgd ▸ hguard)
          refine ClassifyOcc.sQRead hwr has hB (fun addr ha => by rw [haddr] at ha; exact (eval_sQ_range tvA ht1 ht2 (by omega)).2 addr ha) ?_ ?_
          · obtain ⟨idx, hidx⟩ := consProg_mem_mbar0 (n := n) ht1 ht2
            obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
            exact ⟨_, hS0, (mkFin t ht2, idx), hw, hnum,
              ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
               by simp [evalInt_const, hnum]⟩⟩
          · obtain ⟨idx, hidx⟩ := (consProg_mem_bar1_r0 (n := n) ht1 ht2).1
            obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx
            exact ⟨_, hEB1, (mkFin t ht2, idx), hc, hnum,
              ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc,
               by simp [evalInt_const, hnum]⟩⟩
        · simp only [hmod32, ↓reduceIte] at hspec_c
          -- sK loop read
          obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hEW2⟩ := hspec_c
          obtain ⟨ht1, ht2, _, _⟩ := hgLoop_ok (hgd ▸ hguard)
          obtain ⟨k, hkn, hit_eq⟩ := validIters_single (hit ▸ hvit) (fun k =>
            (eval_outerExtra (DLF.eval_outerVals (by simp [iterListEnv, hp16] : iterListEnv (cutThreadEnv cuts L cid t) [(0, k)] (.param 16 .w32) = some (.int z16)) hz_lo hz_hi)).ht7)
          subst hit_eq
          have leA := eval_loopExtra oeA (by simp [accessValEnv]) hkn
          have leS := eval_loopExtra oeS (by simp [iterListEnv]) hkn
          set j := (off - 16) / 2
          have hj8 : j < 8 := by omega
          refine ClassifyOcc.sKRead ((k + 1) % 2) (k + 1) (by omega) (by omega) rfl hwr has hB
            (fun addr ha => by rw [haddr] at ha; exact eval_sK_loop_range leA hj8 addr ha) ?_ ?_
          · obtain ⟨idx, hidx⟩ := consProg_mem_mbarKF_loop (n := n) ht1 ht2 hkn
            obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
            by_cases hkpar : k % 2 = 0
            · have hst : (k + 1) % 2 = 1 := by omega
              simp only [hkpar, ↓reduceIte] at hw hnum
              exact ⟨_, hS2, (mkFin t ht2, idx), by simpa [hst] using hw, hnum,
                ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht32, hkpar]; rfl), Or.inr rfl,
                 by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                 by rw [leS.ht23, hnum]; congr 1; omega⟩⟩
            · have hk1 : k % 2 = 1 := by omega
              have hst : (k + 1) % 2 = 0 := by omega
              simp only [hkpar, ↓reduceIte] at hw hnum
              exact ⟨_, hS1, (mkFin t ht2, idx), by simpa [hst] using hw, hnum,
                ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht31, hk1]; rfl), Or.inr rfl,
                 by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                 by rw [leS.ht25, hnum]⟩⟩
          · set tl := 32 * (t / 32)
            have htl1 : 128 ≤ tl := by omega
            have htl2 : tl < 384 := by omega
            have htl_w : tl / 32 = t / 32 := by omega
            have htl_lead : tl % 32 = 0 := by omega
            obtain ⟨idx1, hidx1⟩ := (consProg_mem_w2_loopK (n := n) ht1 ht2 hkn hj8).1
            obtain ⟨hc1, _, hnum1⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx1
            obtain ⟨idxW, hidxW⟩ := (consProg_mem_w2_loopK (n := n) htl1 htl2 hkn hj8).2
            obtain ⟨hwW, hnumW⟩ := DLF.waitRound_of_getElem? hths (t := mkFin tl htl2) hidxW
            obtain ⟨idxM, hidxM⟩ := consProg_mem_mbarKE_loop (n := n) htl1 htl2 htl_lead hkn
            obtain ⟨hcM, _, hnumM⟩ := DLF.contrib_of_getElem? hths (t := mkFin tl htl2) hidxM
            have h1W : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin t ht2, idx1) (mkFin tl htl2, idxW) :=
              SyncModel.BeforeWhen.of_edge (.phase hc1 (by simpa [htl_w] using hwW) (by rw [hnum1, hnumW])
                ⟨fun _ => htl2, fun _ o ho => by rw [hc1, Option.some.injEq] at ho; subst ho; simp [warpObjId], fun _ _ => allMbarRel_dlf⟩)
            have hWM : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin tl htl2, idxW) (mkFin tl htl2, idxM) :=
              beforeWhen_of_sameThread_before hths hNCW hidxW hidxM
                (DLF.before_of_rank_lt hn1 hths (t := mkFin tl htl2) hidxW hidxM (by dsimp only; omega))
            have hnum_eval : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ (sKLoopW2End j) =
                some ((20 * k + 10 + j : Nat) : ℤ) := by
              interval_cases j <;> simp only [sKLoopW2End]
              · exact leS.ht85
              · exact leS.ht87
              · exact leS.ht88
              · exact leS.ht89
              · exact leS.ht90
              · exact leS.ht91
              · exact leS.ht92
              · exact leS.ht93
            have hobjM : M.contribObj? (mkFin tl htl2, idxM) = some (mbarObjId (if (k + 1) % 2 = 0 then 32 else 40)) := by
              by_cases hkpar : k % 2 = 0
              · have hst : (k + 1) % 2 = 1 := by omega
                simpa [hkpar, hst] using hcM
              · have hst : (k + 1) % 2 = 0 := by omega
                simpa [hkpar, hst] using hcM
            exact ⟨_, hEW2, (mkFin t ht2, idx1), (mkFin tl htl2, idxM),
              ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
               by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hc1,
               by rw [hnum_eval, hnum1]⟩,
              h1W.trans hWM, hobjM, hnumM⟩
      · simp only [h32, ↓reduceIte] at hspec_c
        by_cases h40 : off < 40
        · simp only [h40, ↓reduceIte] at hspec_c
          -- sV loop read
          obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2, hEW2⟩ := hspec_c
          obtain ⟨ht1, ht2, _, _⟩ := hgLoop_ok (hgd ▸ hguard)
          obtain ⟨k, hkn, hit_eq⟩ := validIters_single (hit ▸ hvit) (fun k =>
            (eval_outerExtra (DLF.eval_outerVals (by simp [iterListEnv, hp16] : iterListEnv (cutThreadEnv cuts L cid t) [(0, k)] (.param 16 .w32) = some (.int z16)) hz_lo hz_hi)).ht7)
          subst hit_eq
          have leA := eval_loopExtra oeA (by simp [accessValEnv]) hkn
          have leS := eval_loopExtra oeS (by simp [iterListEnv]) hkn
          set j := off - 32
          have hj8 : j < 8 := by omega
          refine ClassifyOcc.sVRead (k % 2) k (by omega) (by omega) rfl hwr has hB
            (fun addr ha => by rw [haddr] at ha; exact eval_sV_loop_range leA hj8 addr ha) ?_ ?_
          · obtain ⟨idx, hidx⟩ := consProg_mem_mbarVF_loop (n := n) ht1 ht2 hkn
            obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
            by_cases hkpar : k % 2 = 0
            · simp only [hkpar, ↓reduceIte] at hw hnum
              exact ⟨_, hS1, (mkFin t ht2, idx), by simpa [hkpar] using hw, hnum,
                ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht42, hkpar]; rfl), Or.inr rfl,
                 by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                 by rw [leS.ht23, hnum]⟩⟩
            · have hk1 : k % 2 = 1 := by omega
              simp only [hkpar, ↓reduceIte] at hw hnum
              exact ⟨_, hS2, (mkFin t ht2, idx), by simpa [hk1] using hw, hnum,
                ⟨holdsIn_iff_evalInt_one.mpr (by rw [leS.ht43, hk1]; rfl), Or.inr rfl,
                 by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                 by rw [leS.ht150, hnum]; congr 1; omega⟩⟩
          · intro _
            set tl := 32 * (t / 32)
            have htl1 : 128 ≤ tl := by omega
            have htl2 : tl < 384 := by omega
            have htl_w : tl / 32 = t / 32 := by omega
            have htl_lead : tl % 32 = 0 := by omega
            obtain ⟨idx1, hidx1⟩ := (consProg_mem_w2_loopV (n := n) ht1 ht2 hkn hj8).1
            obtain ⟨hc1, _, hnum1⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx1
            obtain ⟨idxW, hidxW⟩ := (consProg_mem_w2_loopV (n := n) htl1 htl2 hkn hj8).2
            obtain ⟨hwW, hnumW⟩ := DLF.waitRound_of_getElem? hths (t := mkFin tl htl2) hidxW
            obtain ⟨idxM, hidxM⟩ := consProg_mem_mbarVE_loop (n := n) htl1 htl2 htl_lead hkn
            obtain ⟨hcM, _, hnumM⟩ := DLF.contrib_of_getElem? hths (t := mkFin tl htl2) hidxM
            have h1W : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin t ht2, idx1) (mkFin tl htl2, idxW) :=
              SyncModel.BeforeWhen.of_edge (.phase hc1 (by simpa [htl_w] using hwW) (by rw [hnum1, hnumW])
                ⟨fun _ => htl2, fun _ o ho => by rw [hc1, Option.some.injEq] at ho; subst ho; simp [warpObjId], fun _ _ => allMbarRel_dlf⟩)
            have hWM : M.BeforeWhen P (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) (mkFin tl htl2, idxW) (mkFin tl htl2, idxM) :=
              beforeWhen_of_sameThread_before hths hNCW hidxW hidxM
                (DLF.before_of_rank_lt hn1 hths (t := mkFin tl htl2) hidxW hidxM (by dsimp only; omega))
            have hnum_eval : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ (sVLoopW2End j) =
                some ((20 * k + 19 + j : Nat) : ℤ) := by
              interval_cases j <;> simp only [sVLoopW2End]
              · exact leS.ht95
              · exact leS.ht96
              · exact leS.ht97
              · exact leS.ht98
              · exact leS.ht99
              · exact leS.ht100
              · exact leS.ht101
              · exact leS.ht102
            exact ⟨_, hEW2, (mkFin t ht2, idx1), (mkFin tl htl2, idxM),
              ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl,
               by simpa [SyncAnchorSummary.resolvedObj, warpObjId] using hc1,
               by rw [hnum_eval, hnum1]⟩,
              h1W.trans hWM, hcM, hnumM⟩
        · simp only [h40, ↓reduceIte] at hspec_c
          by_cases h48 : off < 48
          · simp only [h48, ↓reduceIte] at hspec_c
            -- sV epilogue read
            obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS1, hS2⟩ := hspec_c
            obtain ⟨ht1, ht2, _, _⟩ := hgStr_ok (hgd ▸ hguard)
            set j := off - 40
            have hj8 : j < 8 := by omega
            refine ClassifyOcc.sVRead ((n - 1) % 2) (n - 1) (by omega) (by omega) rfl hwr has hB
              (fun addr ha => by rw [haddr] at ha; exact eval_sV_epi_range oeA hj8 addr ha) ?_ (fun h => by omega)
            obtain ⟨idx, hidx⟩ := consProg_mem_mbarVF_epi hn1 ht1 ht2
            obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
            by_cases hpar : (n - 1) % 2 = 0
            · simp only [hpar, ↓reduceIte] at hw hnum
              exact ⟨_, hS1, (mkFin t ht2, idx), by simpa [hpar] using hw, hnum,
                ⟨holdsIn_iff_evalInt_one.mpr (by rw [oeS.ht118, hpar]; rfl), Or.inr rfl,
                 by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                 by rw [oeS.ht209 hpar, hnum]⟩⟩
            · have hpar1 : (n - 1) % 2 = 1 := by omega
              simp only [hpar, ↓reduceIte] at hw hnum
              exact ⟨_, hS2, (mkFin t ht2, idx), by simpa [hpar1] using hw, hnum,
                ⟨holdsIn_iff_evalInt_one.mpr (by rw [oeS.ht120, hpar1]; rfl), Or.inr rfl,
                 by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                 by rw [oeS.ht211 hpar1, hnum]⟩⟩
          · simp only [h48, ↓reduceIte] at hspec_c
            by_cases h56 : off < 56
            · simp only [h56, ↓reduceIte] at hspec_c
              -- sO write
              obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS0, hSB1, hEB1⟩ := hspec_c
              obtain ⟨ht1, ht2, hbase_eq, _⟩ := hgStr_ok (hgd ▸ hguard)
              have hit_eq := validIters_nil (hit ▸ hvit); subst hit_eq
              set s := off - 48
              have hs8 : s < 8 := by omega
              have hp8 : p < 8 := by omega
              refine ClassifyOcc.sOWrite s hs8 ht1 ht2 hp8 rfl (by omega) hwr has hB
                (fun addr ha => by
                  rw [haddr, eval_sO_write_addr tvA htid_acc hpart_acc hs8 ht1 ht2 hp8, Option.some.injEq] at ha
                  exact ha.symm)
                ?_ ?_ ?_
              · obtain ⟨idx, hidx⟩ := consProg_mem_mbar0 (n := n) ht1 ht2
                obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
                exact ⟨_, hS0, (mkFin t ht2, idx), hw, hnum,
                  ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                   by simp [evalInt_const, hnum]⟩⟩
              · obtain ⟨idx, hidx⟩ := (consProg_mem_bar1_r0 (n := n) ht1 ht2).2
                obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin t ht2) hidx
                exact ⟨_, hSB1, (mkFin t ht2, idx), hw, hnum,
                  ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hw,
                   by simp [evalInt_const, hnum]⟩⟩
              · obtain ⟨idx, hidx⟩ := consProg_mem_bar1_r1_contrib (n := n) ht1 ht2
                obtain ⟨hc, _, hnum⟩ := DLF.contrib_of_getElem? hths (t := mkFin t ht2) hidx
                exact ⟨_, hEB1, rfl, (mkFin t ht2, idx), hc, hnum,
                  ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hc,
                   by simp [evalInt_const, hnum]⟩⟩
            · simp only [h56, ↓reduceIte] at hspec_c
              -- sO TMA store read (grp 3 & 4 only, 128 ≤ t < 160)
              obtain ⟨hwr, has, hB, hP, hgd, haddr, hit, hS0, hSB1⟩ := hspec_c
              obtain ⟨ht1, ht2, _, ht160_fn⟩ := hgStr_ok (hgd ▸ hguard)
              have hoff56 : off = 56 := by omega
              have ht160 : t < 160 := ht160_fn (hoff56_lt hoff56)
              have hp2 : p < 2 := by omega
              refine ClassifyOcc.sORead hwr has hB (fun addr ha => by
                rw [haddr] at ha
                unfold t319 at ha
                have e220 : evalInt (accessValEnv cuts L cid t p iters) M₀ t220 = some (if p = 0 then 1 else 0) := by
                  unfold t220
                  interval_cases p <;>
                    exact evalInt_setp (evalInt_var_int hpart_acc) (evalInt_const _ _ 0) (by decide)
                rw [evalInt_selp e220 (evalInt_const _ _ 66560) (evalInt_const _ _ 82944), Option.some.injEq] at ha
                split_ifs at ha <;> omega) ?_ ?_
              · obtain ⟨idx, hidx⟩ := consProg_mem_mbar0 (n := n) ht1 ht2
                obtain ⟨_, hw, hnum⟩ := DLF.waitParity_of_getElem? hths (t := mkFin t ht2) hidx
                exact ⟨_, hS0, (mkFin t ht2, idx), hw, hnum,
                  ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, mbarObjId] using hw,
                   by simp [evalInt_const, hnum]⟩⟩
              · obtain ⟨idx, hidx⟩ := consProg_mem_bar1_r1_wait (n := n) ht1 ht160
                obtain ⟨hw, hnum⟩ := DLF.waitRound_of_getElem? hths (t := mkFin t ht2) hidx
                exact ⟨_, hSB1, (mkFin t ht2, idx), hw, hnum,
                  ⟨holdsIn_iff_evalInt_one.mpr rfl, Or.inr rfl, by simpa [SyncAnchorSummary.resolvedObj, barObjId] using hw,
                   by simp [evalInt_const, hnum]⟩⟩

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

/-- Intra-CTA shared-memory Data-Race-Freedom across all 348 × 348 pairs of `summary.sharedAccesses`. -/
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
      obtain ⟨z16, hload16, hz_lo, hz_hi⟩ := DLF.extract_param16 hL_dlf hpre
      have hp16 : ∀ t, cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int z16) := fun t => by
        simp [cutThreadEnv, withCutVal, threadEnv, hload16]
      have htid : ∀ t, cutThreadEnv cuts L cid t .tid = some (.int (t : ℤ)) := fun t => by
        simp [cutThreadEnv, withCutVal, threadEnv]
      set n := ((z16 + 127) / 128).toNat
      have hn1 : 1 ≤ n := by omega
      obtain ⟨hsz, hths⟩ := DLF.ths_spec hSafe hp16 hz_lo hz_hi
      obtain ⟨hE, _, _, _, hNCW, hW⟩ := DLF.dlf_six_conditions L M₀ sz s inp cuts cid hSafe hL_dlf hM hSpec hpre hcuts_dlf hcid
      have hc₁ := classify_occ hz_lo hz_hi hp16 htid hsz hths hNCW ha₁ hocc₁
      have hc₂ := classify_occ hz_lo hz_hi hp16 htid hsz hths hNCW ha₂ hocc₂
      -- Reusable symmetric helpers for the 5 intra-region ordered interactions
      have h_sV_WW : ∀ {x y : SharedAccessSummary} {tx ty : Nat} {ix iy : List (Nat × Nat)}
          {st s₁ h₂ s₂ : Nat},
          st < 2 → s₁ < s₂ → s₂ < n →
          (∃ an ∈ x.epoch.syncEnds, an.proxyFenced = true ∧
            ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat), t0.1 = 0 ∧
              (DLF.threadProg n 0)[idx]? = some (.contrib (mbarObjId (if st = 0 then 48 else 56)) 1,
                ((s₁ / 2 : Nat) : ℤ), if s₁ < n - 1 then DLF.lBase s₁ + 130 else DLF.eBase n + 30) ∧
              DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
                cuts L cid M₀ tx ix an (t0, idx)) →
          (∃ an ∈ y.epoch.syncStarts,
            ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx rk : Nat), t0.1 = 0 ∧
              rk = (if s₂ < n - 1 then DLF.lBase s₂ + (if h₂ = 0 then 142 else 172) else DLF.eBase n + (if h₂ = 0 then 42 else 72)) ∧
              (DLF.threadProg n 0)[idx]? = some (.waitRound (warpObjId 0 1),
                ((if s₂ < n - 1 then 6 * s₂ + 16 + h₂ else 6 * (n - 1) + 13 + h₂ : Nat) : ℤ), rk) ∧
              DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
                cuts L cid M₀ ty iy an (t0, idx)) →
          summary.SyncModelOrdered cuts L cid M₀ x tx ix y ty iy := by
        intro x y tx ty ix iy st s₁ h₂ s₂ _ hlt hs2 hEnd hSW
        obtain ⟨an₁, han₁, hpf₁, t0₁, idx₁, ht0₁, hget₁, hm₁⟩ := hEnd
        obtain ⟨an₂, han₂, t0₂, idx₂, rk₂, ht0₂, hrk₂, hget₂, hm₂⟩ := hSW
        have ht0_eq : t0₁ = t0₂ := Fin.ext (by omega); subst ht0_eq
        have hbef := beforeWhen_of_sameThread_before hths hNCW (by rw [ht0₁]; exact hget₁) (by rw [ht0₁]; exact hget₂)
          (DLF.before_of_rank_lt hn1 hths (t := t0₁)
            (by rw [ht0₁]; exact hget₁) (by rw [ht0₁]; exact hget₂)
            (by dsimp only; rw [hrk₂]; unfold DLF.lBase DLF.eBase; split_ifs <;> omega))
        exact syncModelOrdered_of_dlf han₁ han₂ (Or.inr (Or.inr hpf₁)) hm₁ hm₂ hbef
      have h_sV_WR : ∀ {x y : SharedAccessSummary} {tx ty : Nat} {ix iy : List (Nat × Nat)}
          {st s₁ s₂ : Nat},
          s₁ % 2 = st → s₂ % 2 = st → s₁ < n → s₂ < n → y.async = true →
          (∃ an ∈ x.epoch.syncEnds, an.proxyFenced = true ∧
            ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat), t0.1 = 0 ∧
              (DLF.threadProg n 0)[idx]? = some (.contrib (mbarObjId (if st = 0 then 48 else 56)) 1,
                ((s₁ / 2 : Nat) : ℤ), if s₁ < n - 1 then DLF.lBase s₁ + 130 else DLF.eBase n + 30) ∧
              DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
                cuts L cid M₀ tx ix an (t0, idx)) →
          (∃ an ∈ x.epoch.syncStarts,
            ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat), t0.1 = 0 ∧
              (DLF.summary.syncModel L cid M₀ cuts).waitObj? (t0, idx) = some (mbarObjId (if st = 0 then 64 else 72)) ∧
              (DLF.summary.syncPlan L cid M₀ cuts).num (t0, idx) = ((s₁ / 2 : Nat) : ℤ) - 1 ∧
              DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
                cuts L cid M₀ tx ix an (t0, idx)) →
          (∃ an ∈ y.epoch.syncStarts,
            ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (mbarObjId (if st = 0 then 48 else 56)) ∧
              (DLF.summary.syncPlan L cid M₀ cuts).num e = ((s₂ / 2 : Nat) : ℤ) ∧
              DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
                cuts L cid M₀ ty iy an e) →
          (s₂ < n - 1 → ∃ an ∈ y.epoch.syncEnds, ∃ e₁ eM,
            DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
              cuts L cid M₀ ty iy an e₁ ∧
            (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
            (DLF.summary.syncModel L cid M₀ cuts).contribObj? eM = some (mbarObjId (if st = 0 then 64 else 72)) ∧
            (DLF.summary.syncPlan L cid M₀ cuts).num eM = ((s₂ / 2 : Nat) : ℤ)) →
          summary.SharedOrderedInCta cuts L cid M₀ x tx ix y ty iy := by
        intro x y tx ty ix iy st s₁ s₂ hp1 hp2 hs1 hs2 hay hEndx hSMx hSy hEndy
        by_cases hle : s₁ ≤ s₂
        · obtain ⟨an₁, han₁, hpf₁, t0, idx₁, ht0, hget₁, hm₁⟩ := hEndx
          obtain ⟨an₂, han₂, e₂, hw₂, hnum₂, hm₂⟩ := hSy
          obtain ⟨hc₁, _, hnum₁⟩ := DLF.contrib_of_getElem? hths (t := t0) (by rw [ht0]; exact hget₁)
          have hbef := beforeWhen_of_contrib_le_mbar hths hE hW (by split_ifs <;> simp [mbarObjId]) hc₁ hw₂ (by rw [hnum₁, hnum₂]; omega)
          exact Or.inr (Or.inl (syncModelOrdered_of_dlf han₁ han₂ (Or.inr (Or.inr hpf₁)) hm₁ hm₂ hbef))
        · obtain ⟨an₂, han₂, e₂, eM, hm₂, hbef₁, hcM, hnumM⟩ := hEndy (by omega)
          obtain ⟨an₁, han₁, t0, idx₁, ht0, hw₁, hnum₁, hm₁⟩ := hSMx
          have hbef₂ := beforeWhen_of_contrib_le_mbar hths hE hW (by split_ifs <;> simp [mbarObjId]) hcM hw₁ (by rw [hnumM, hnum₁]; omega)
          exact Or.inr (Or.inr (syncModelOrdered_of_dlf han₂ han₁ (Or.inr (Or.inl hay)) hm₂ hm₁ (hbef₁.trans hbef₂)))
      have h_sK_WW : ∀ {x y : SharedAccessSummary} {tx ty : Nat} {ix iy : List (Nat × Nat)}
          {st s₁ h₂ s₂ : Nat},
          st < 2 → s₁ < s₂ → s₂ < n →
          (∃ an ∈ x.epoch.syncEnds, an.proxyFenced = true ∧
            ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat), t0.1 = 0 ∧
              (DLF.threadProg n 0)[idx]? = some (.contrib (mbarObjId (if st = 0 then 16 else 24)) 1,
                ((s₁ / 2 : Nat) : ℤ), if s₁ = 0 then 1030 else DLF.lBase (s₁ - 1) + 30) ∧
              DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
                cuts L cid M₀ tx ix an (t0, idx)) →
          (1 ≤ s₂ → ∃ an ∈ y.epoch.syncStarts,
            ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx rk : Nat), t0.1 = 0 ∧
              rk = DLF.lBase (s₂ - 1) + (if h₂ = 0 then 42 else 72) ∧
              (DLF.threadProg n 0)[idx]? = some (.waitRound (warpObjId 0 1),
                ((6 * (s₂ - 1) + 13 + h₂ : Nat) : ℤ), rk) ∧
              DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
                cuts L cid M₀ ty iy an (t0, idx)) →
          summary.SyncModelOrdered cuts L cid M₀ x tx ix y ty iy := by
        intro x y tx ty ix iy st s₁ h₂ s₂ _ hlt hs2 hEnd hSW
        obtain ⟨an₁, han₁, hpf₁, t0₁, idx₁, ht0₁, hget₁, hm₁⟩ := hEnd
        obtain ⟨an₂, han₂, t0₂, idx₂, rk₂, ht0₂, hrk₂, hget₂, hm₂⟩ := hSW (by omega)
        have ht0_eq : t0₁ = t0₂ := Fin.ext (by omega); subst ht0_eq
        have hbef := beforeWhen_of_sameThread_before hths hNCW (by rw [ht0₁]; exact hget₁) (by rw [ht0₁]; exact hget₂)
          (DLF.before_of_rank_lt hn1 hths (t := t0₁)
            (by rw [ht0₁]; exact hget₁) (by rw [ht0₁]; exact hget₂)
            (by dsimp only; rw [hrk₂]; unfold DLF.lBase; split_ifs <;> omega))
        exact syncModelOrdered_of_dlf han₁ han₂ (Or.inr (Or.inr hpf₁)) hm₁ hm₂ hbef
      have h_sK_WR : ∀ {x y : SharedAccessSummary} {tx ty : Nat} {ix iy : List (Nat × Nat)}
          {st s₁ s₂ : Nat},
          s₁ % 2 = st → s₂ % 2 = st → s₁ < n → s₂ < n → y.async = true →
          (∃ an ∈ x.epoch.syncEnds, an.proxyFenced = true ∧
            ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat), t0.1 = 0 ∧
              (DLF.threadProg n 0)[idx]? = some (.contrib (mbarObjId (if st = 0 then 16 else 24)) 1,
                ((s₁ / 2 : Nat) : ℤ), if s₁ = 0 then 1030 else DLF.lBase (s₁ - 1) + 30) ∧
              DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
                cuts L cid M₀ tx ix an (t0, idx)) →
          (1 ≤ s₁ → ∃ an ∈ x.epoch.syncStarts,
            ∃ (t0 : Fin (DLF.summary.numSyncThreads L cid M₀ cuts)) (idx : Nat), t0.1 = 0 ∧
              (DLF.summary.syncModel L cid M₀ cuts).waitObj? (t0, idx) = some (mbarObjId (if st = 0 then 32 else 40)) ∧
              (DLF.summary.syncPlan L cid M₀ cuts).num (t0, idx) = ((s₁ / 2 : Nat) : ℤ) - 1 ∧
              DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
                cuts L cid M₀ tx ix an (t0, idx)) →
          (∃ an ∈ y.epoch.syncStarts,
            ∃ e, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e = some (mbarObjId (if st = 0 then 16 else 24)) ∧
              (DLF.summary.syncPlan L cid M₀ cuts).num e = ((s₂ / 2 : Nat) : ℤ) ∧
              DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
                cuts L cid M₀ ty iy an e) →
          (∃ an ∈ y.epoch.syncEnds, ∃ e₁ eM,
            DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
              cuts L cid M₀ ty iy an e₁ ∧
            (DLF.summary.syncModel L cid M₀ cuts).BeforeWhen (DLF.summary.syncPlan L cid M₀ cuts)
          (DrfSummary.memPhaseAllowRaw DLF.summary L cid M₀ cuts) e₁ eM ∧
            (DLF.summary.syncModel L cid M₀ cuts).contribObj? eM = some (mbarObjId (if st = 0 then 32 else 40)) ∧
            (DLF.summary.syncPlan L cid M₀ cuts).num eM = ((s₂ / 2 : Nat) : ℤ)) →
          summary.SharedOrderedInCta cuts L cid M₀ x tx ix y ty iy := by
        intro x y tx ty ix iy st s₁ s₂ hp1 hp2 hs1 hs2 hay hEndx hSMx hSy hEndy
        by_cases hle : s₁ ≤ s₂
        · obtain ⟨an₁, han₁, hpf₁, t0, idx₁, ht0, hget₁, hm₁⟩ := hEndx
          obtain ⟨an₂, han₂, e₂, hw₂, hnum₂, hm₂⟩ := hSy
          obtain ⟨hc₁, _, hnum₁⟩ := DLF.contrib_of_getElem? hths (t := t0) (by rw [ht0]; exact hget₁)
          have hbef := beforeWhen_of_contrib_le_mbar hths hE hW (by split_ifs <;> simp [mbarObjId]) hc₁ hw₂ (by rw [hnum₁, hnum₂]; omega)
          exact Or.inr (Or.inl (syncModelOrdered_of_dlf han₁ han₂ (Or.inr (Or.inr hpf₁)) hm₁ hm₂ hbef))
        · obtain ⟨an₂, han₂, e₂, eM, hm₂, hbef₁, hcM, hnumM⟩ := hEndy
          obtain ⟨an₁, han₁, t0, idx₁, ht0, hw₁, hnum₁, hm₁⟩ := hSMx (by omega)
          have hbef₂ := beforeWhen_of_contrib_le_mbar hths hE hW (by split_ifs <;> simp [mbarObjId]) hcM hw₁ (by rw [hnumM, hnum₁]; omega)
          exact Or.inr (Or.inr (syncModelOrdered_of_dlf han₂ han₁ (Or.inr (Or.inl hay)) hm₂ hm₁ (hbef₁.trans hbef₂)))
      have h_one_hop : ∀ {x y : SharedAccessSummary} {tx ty : Nat} {ix iy : List (Nat × Nat)}
          {o : Nat} {r : ℤ}, o % 5 ≠ 2 ∧ o % 5 ≠ 3 →
          (∃ an₁ ∈ x.epoch.syncEnds, ∃ an₂ ∈ y.epoch.syncStarts,
            (x.async = y.async ∨ x.async = true ∨ an₁.proxyFenced = true) ∧
            (∃ e₁, (DLF.summary.syncModel L cid M₀ cuts).contribObj? e₁ = some o ∧
              (DLF.summary.syncPlan L cid M₀ cuts).num e₁ = r ∧
              DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
                cuts L cid M₀ tx ix an₁ e₁) ∧
            (∃ e₂, (DLF.summary.syncModel L cid M₀ cuts).waitObj? e₂ = some o ∧
              (DLF.summary.syncPlan L cid M₀ cuts).num e₂ = r ∧
              DrfSummary.AnchorEventMatches (DLF.summary.syncModel L cid M₀ cuts) (DLF.summary.syncPlan L cid M₀ cuts)
                cuts L cid M₀ ty iy an₂ e₂)) →
          summary.SyncModelOrdered cuts L cid M₀ x tx ix y ty iy := by
        intro x y tx ty ix iy o r hnc ⟨an₁, han₁, an₂, han₂, hpx, ⟨e₁, hc₁, hn₁, hm₁⟩, ⟨e₂, hw₂, hn₂, hm₂⟩⟩
        have hcta2 := cta_of_waitObj_noncopy hths hw₂ hnc.1
        exact syncModelOrdered_of_dlf han₁ han₂ hpx hm₁ hm₂
          (SyncModel.BeforeWhen.of_edge (.phase hc₁ hw₂ (by rw [hn₁, hn₂])
            ⟨fun _ => hcta2, fun _ o' ho' => by rw [hc₁, Option.some.injEq] at ho'; subst ho'; exact hnc, fun _ _ => allMbarRel_dlf⟩))
      -- Exhaustive 8×8 dispatch (cleanly grouped by region; all cross-region & read-read cases close immediately!)
      cases hc₁ <;> cases hc₂
      -- Every read-read pair violates `hwr` (O(1) via `assumption`, zero `simp_all`)
      all_goals try (
        have hw1f : a₁.write = false := by assumption
        have hw2f : a₂.write = false := by assumption
        rcases hwr with h | h <;> simp only [hw1f, hw2f] at h <;> cases h)
      -- Handle each remaining case explicitly:
      -- 1. sVWrite × sVWrite
      · rename_i st₁ h₁ s₁ hst₁ hh₁ hs₁ hp₁ ht₁ hp1 hi₁ hw₁ ha₁ hB₁ hit₁ had₁ hE₁ hSM₁ hSW₁
                 st₂ h₂ s₂ hst₂ hh₂ hs₂ hp₂ ht₂ hp2 hi₂ hw₂ ha₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂
        by_cases hst : st₁ = st₂
        · subst hst
          rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
          · exact Or.inl (Or.inr (Or.inl (h_sV_WW hst₁ hlt hs₂ hE₁ hSW₂)))
          · subst heq
            by_cases hheq : h₁ = h₂
            · subst hheq; exact absurd (by simp [hi₁, hi₂, ht₁, ht₂, hp1, hp2, hit₁, hit₂]) hne
            · exact Or.inr fun a b ha hb => by
                have := had₁ a ha; have := had₂ b hb
                exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          · exact Or.inl (Or.inr (Or.inr (h_sV_WW hst₁ hgt hs₁ hE₂ hSW₁)))
        · exact Or.inr fun a b ha hb => by
            have := had₁ a ha; have := had₂ b hb
            exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 2. sVWrite × sVRead
      · rename_i st₁ h₁ s₁ hst₁ hh₁ hs₁ hp₁ ht₁ hp1 hi₁ hw₁ ha₁ hB₁ hit₁ had₁ hE₁ hSM₁ hSW₁
                 st₂ s₂ hst₂ hs₂ hp₂ hw₂ ha₂ hB₂ had₂ hS₂ hE₂
        by_cases hst : st₁ = st₂
        · subst hst; exact Or.inl (h_sV_WR hp₁ hp₂ hs₁ hs₂ ha₂ hE₁ hSM₁ hS₂ hE₂)
        · exact Or.inr fun a b ha hb => by
            have := had₁ a ha; have := had₂ b hb
            exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 3..8: sVWrite × (sKWrite, sKRead, sQWrite, sQRead, sOWrite, sORead) — all disjoint!
      · rename_i st₁ h₁ _ hst₁ hh₁ _ _ _ _ _ _ _ hB₁ _ had₁ _ _ _
                 st₂ h₂ _ hst₂ hh₂ _ _ _ _ _ _ _ hB₂ _ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i st₁ h₁ _ hst₁ hh₁ _ _ _ _ _ _ _ hB₁ _ had₁ _ _ _
                 st₂ _ hst₂ _ _ _ _ hB₂ had₂ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i st₁ h₁ _ hst₁ hh₁ _ _ _ _ _ _ _ hB₁ _ had₁ _ _ _
                 h₂ hh₂ _ _ _ _ _ _ hB₂ had₂ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i st₁ h₁ _ hst₁ hh₁ _ _ _ _ _ _ _ hB₁ _ had₁ _ _ _
                 _ _ hB₂ had₂ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i st₁ h₁ s₁ hst₁ hh₁ hs₁ hp₁ ht₁ hp1 hi₁ hw₁ ha₁ hB₁ hit₁ had₁ _ _ _
                 s₂ hs₂ ht₂l ht₂h hp₂ hit₂ hi₂ hw₂ ha₂ hB₂ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb; have := sOAddr_props s₂ t₂ p₂ hs₂ ht₂l ht₂h hp₂
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i st₁ h₁ _ hst₁ hh₁ _ _ _ _ _ _ _ hB₁ _ had₁ _ _ _
                 _ _ hB₂ had₂ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 9. sVRead × sVWrite
      · rename_i st₁ s₁ hst₁ hs₁ hp₁ hw₁ ha₁ hB₁ had₁ hS₁ hE₁
                 st₂ h₂ s₂ hst₂ hh₂ hs₂ hp₂ ht₂ hp2 hi₂ hw₂ ha₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂
        by_cases hst : st₁ = st₂
        · subst hst; exact Or.inl (h_sV_WR hp₂ hp₁ hs₂ hs₁ ha₁ hE₂ hSM₂ hS₁ hE₁).symm
        · exact Or.inr fun a b ha hb => by
            have := had₁ a ha; have := had₂ b hb
            exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 10..12: sVRead × (sKWrite, sQWrite, sOWrite) — disjoint!
      · rename_i st₁ _ hst₁ _ _ _ _ hB₁ had₁ _ _
                 st₂ h₂ _ hst₂ hh₂ _ _ _ _ _ _ _ hB₂ _ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i st₁ _ hst₁ _ _ _ _ hB₁ had₁ _ _
                 h₂ hh₂ _ _ _ _ _ _ hB₂ had₂ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i st₁ s₁ hst₁ hs₁ hp₁ hw₁ ha₁ hB₁ had₁ _ _
                 s₂ hs₂ ht₂l ht₂h hp₂ hit₂ hi₂ hw₂ ha₂ hB₂ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb; have := sOAddr_props s₂ t₂ p₂ hs₂ ht₂l ht₂h hp₂
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 13..14: sKWrite × (sVWrite, sVRead) — disjoint!
      · rename_i st₁ h₁ _ hst₁ hh₁ _ _ _ _ _ _ _ hB₁ _ had₁ _ _ _
                 st₂ h₂ _ hst₂ hh₂ _ _ _ _ _ _ _ hB₂ _ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i st₁ h₁ _ hst₁ hh₁ _ _ _ _ _ _ _ hB₁ _ had₁ _ _ _
                 st₂ _ hst₂ _ _ _ _ hB₂ had₂ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 15. sKWrite × sKWrite
      · rename_i st₁ h₁ s₁ hst₁ hh₁ hs₁ hp₁ ht₁ hp1 hi₁ hw₁ ha₁ hB₁ hit₁ had₁ hE₁ hSM₁ hSW₁
                 st₂ h₂ s₂ hst₂ hh₂ hs₂ hp₂ ht₂ hp2 hi₂ hw₂ ha₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂
        by_cases hst : st₁ = st₂
        · subst hst
          rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
          · exact Or.inl (Or.inr (Or.inl (h_sK_WW hst₁ hlt hs₂ hE₁ hSW₂)))
          · subst heq
            by_cases hheq : h₁ = h₂
            · subst hheq; exact absurd (by simp [hi₁, hi₂, ht₁, ht₂, hp1, hp2, hit₁, hit₂]) hne
            · exact Or.inr fun a b ha hb => by
                have := had₁ a ha; have := had₂ b hb
                exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          · exact Or.inl (Or.inr (Or.inr (h_sK_WW hst₁ hgt hs₁ hE₂ hSW₁)))
        · exact Or.inr fun a b ha hb => by
            have := had₁ a ha; have := had₂ b hb
            exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 16. sKWrite × sKRead
      · rename_i st₁ h₁ s₁ hst₁ hh₁ hs₁ hp₁ ht₁ hp1 hi₁ hw₁ ha₁ hB₁ hit₁ had₁ hE₁ hSM₁ hSW₁
                 st₂ s₂ hst₂ hs₂ hp₂ hw₂ ha₂ hB₂ had₂ hS₂ hE₂
        by_cases hst : st₁ = st₂
        · subst hst; exact Or.inl (h_sK_WR hp₁ hp₂ hs₁ hs₂ ha₂ hE₁ hSM₁ hS₂ hE₂)
        · exact Or.inr fun a b ha hb => by
            have := had₁ a ha; have := had₂ b hb
            exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 17..20: sKWrite × (sQWrite, sQRead, sOWrite, sORead) — disjoint!
      · rename_i st₁ h₁ _ hst₁ hh₁ _ _ _ _ _ _ _ hB₁ _ had₁ _ _ _
                 h₂ hh₂ _ _ _ _ _ _ hB₂ had₂ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i st₁ h₁ _ hst₁ hh₁ _ _ _ _ _ _ _ hB₁ _ had₁ _ _ _
                 _ _ hB₂ had₂ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i st₁ h₁ s₁ hst₁ hh₁ hs₁ hp₁ ht₁ hp1 hi₁ hw₁ ha₁ hB₁ hit₁ had₁ _ _ _
                 s₂ hs₂ ht₂l ht₂h hp₂ hit₂ hi₂ hw₂ ha₂ hB₂ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb; have := sOAddr_props s₂ t₂ p₂ hs₂ ht₂l ht₂h hp₂
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i st₁ h₁ _ hst₁ hh₁ _ _ _ _ _ _ _ hB₁ _ had₁ _ _ _
                 _ _ hB₂ had₂ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 21. sKRead × sVWrite — disjoint!
      · rename_i st₁ _ hst₁ _ _ _ _ hB₁ had₁ _ _
                 st₂ h₂ _ hst₂ hh₂ _ _ _ _ _ _ _ hB₂ _ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 22. sKRead × sKWrite
      · rename_i st₁ s₁ hst₁ hs₁ hp₁ hw₁ ha₁ hB₁ had₁ hS₁ hE₁
                 st₂ h₂ s₂ hst₂ hh₂ hs₂ hp₂ ht₂ hp2 hi₂ hw₂ ha₂ hB₂ hit₂ had₂ hE₂ hSM₂ hSW₂
        by_cases hst : st₁ = st₂
        · subst hst; exact Or.inl (h_sK_WR hp₂ hp₁ hs₂ hs₁ ha₁ hE₂ hSM₂ hS₁ hE₁).symm
        · exact Or.inr fun a b ha hb => by
            have := had₁ a ha; have := had₂ b hb
            exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 23..24: sKRead × (sQWrite, sOWrite) — disjoint!
      · rename_i st₁ _ hst₁ _ _ _ _ hB₁ had₁ _ _
                 h₂ hh₂ _ _ _ _ _ _ hB₂ had₂ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i st₁ s₁ hst₁ hs₁ hp₁ hw₁ ha₁ hB₁ had₁ _ _
                 s₂ hs₂ ht₂l ht₂h hp₂ hit₂ hi₂ hw₂ ha₂ hB₂ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb; have := sOAddr_props s₂ t₂ p₂ hs₂ ht₂l ht₂h hp₂
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 25..28: sQWrite × (sVWrite, sVRead, sKWrite, sKRead) — disjoint!
      · rename_i h₁ hh₁ _ _ _ _ _ _ hB₁ had₁ _
                 st₂ h₂ _ hst₂ hh₂ _ _ _ _ _ _ _ hB₂ _ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i h₁ hh₁ _ _ _ _ _ _ hB₁ had₁ _
                 st₂ _ hst₂ _ _ _ _ hB₂ had₂ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i h₁ hh₁ _ _ _ _ _ _ hB₁ had₁ _
                 st₂ h₂ _ hst₂ hh₂ _ _ _ _ _ _ _ hB₂ _ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i h₁ hh₁ _ _ _ _ _ _ hB₁ had₁ _
                 st₂ _ hst₂ _ _ _ _ hB₂ had₂ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 29. sQWrite × sQWrite
      · rename_i h₁ hh₁ ht₁ hp1 hit₁ hi₁ hw₁ ha₁ hB₁ had₁ _
                 h₂ hh₂ ht₂ hp2 hit₂ hi₂ hw₂ ha₂ hB₂ had₂ _
        by_cases hheq : h₁ = h₂
        · subst hheq; exact absurd (by simp [hi₁, hi₂, ht₁, ht₂, hp1, hp2, hit₁, hit₂]) hne
        · exact Or.inr fun a b ha hb => by
            have := had₁ a ha; have := had₂ b hb
            exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 30. sQWrite × sQRead
      · rename_i h₁ hh₁ ht₁ hp1 hit₁ hi₁ hw₁ ha₁ hB₁ had₁ hE₁
                 hw₂ ha₂ hB₂ had₂ hS0₂ _
        obtain ⟨an₁, han₁, hpf₁, e₁, hc₁, hn₁, hm₁⟩ := hE₁
        obtain ⟨an₂, han₂, e₂, hw₂', hn₂, hm₂⟩ := hS0₂
        exact Or.inl (Or.inr (Or.inl (h_one_hop (by decide) ⟨an₁, han₁, an₂, han₂, Or.inr (Or.inr hpf₁), ⟨e₁, hc₁, hn₁, hm₁⟩, ⟨e₂, hw₂', hn₂, hm₂⟩⟩)))
      -- 31. sQWrite × sOWrite
      · rename_i h₁ hh₁ ht₁ hp1 hit₁ hi₁ hw₁ ha₁ hB₁ had₁ hE₁
                 s₂ hs₂ ht₂l ht₂h hp₂ hit₂ hi₂ hw₂ ha₂ hB₂ had₂ hS0₂ _ _
        obtain ⟨an₁, han₁, hpf₁, e₁, hc₁, hn₁, hm₁⟩ := hE₁
        obtain ⟨an₂, han₂, e₂, hw₂', hn₂, hm₂⟩ := hS0₂
        exact Or.inl (Or.inr (Or.inl (h_one_hop (by decide) ⟨an₁, han₁, an₂, han₂, Or.inr (Or.inr hpf₁), ⟨e₁, hc₁, hn₁, hm₁⟩, ⟨e₂, hw₂', hn₂, hm₂⟩⟩)))
      -- 32. sQWrite × sORead
      · rename_i h₁ hh₁ ht₁ hp1 hit₁ hi₁ hw₁ ha₁ hB₁ had₁ hE₁
                 hw₂ ha₂ hB₂ had₂ hS0₂ _
        obtain ⟨an₁, han₁, hpf₁, e₁, hc₁, hn₁, hm₁⟩ := hE₁
        obtain ⟨an₂, han₂, e₂, hw₂', hn₂, hm₂⟩ := hS0₂
        exact Or.inl (Or.inr (Or.inl (h_one_hop (by decide) ⟨an₁, han₁, an₂, han₂, Or.inr (Or.inr hpf₁), ⟨e₁, hc₁, hn₁, hm₁⟩, ⟨e₂, hw₂', hn₂, hm₂⟩⟩)))
      -- 33..34: sQRead × (sVWrite, sKWrite) — disjoint!
      · rename_i _ _ hB₁ had₁ _ _
                 st₂ h₂ _ hst₂ hh₂ _ _ _ _ _ _ _ hB₂ _ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i _ _ hB₁ had₁ _ _
                 st₂ h₂ _ hst₂ hh₂ _ _ _ _ _ _ _ hB₂ _ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 35. sQRead × sQWrite
      · rename_i hw₁ ha₁ hB₁ had₁ hS0₁ _
                 h₂ hh₂ ht₂ hp2 hit₂ hi₂ hw₂ ha₂ hB₂ had₂ hE₂
        obtain ⟨an₂, han₂, hpf₂, e₂, hc₂, hn₂, hm₂⟩ := hE₂
        obtain ⟨an₁, han₁, e₁, hw₁', hn₁, hm₁⟩ := hS0₁
        exact Or.inl (Or.inr (Or.inr (h_one_hop (by decide) ⟨an₂, han₂, an₁, han₁, Or.inr (Or.inr hpf₂), ⟨e₂, hc₂, hn₂, hm₂⟩, ⟨e₁, hw₁', hn₁, hm₁⟩⟩)))
      -- 36. sQRead × sOWrite
      · rename_i hw₁ ha₁ hB₁ had₁ _ hEB1₁
                 s₂ hs₂ ht₂l ht₂h hp₂ hit₂ hi₂ hw₂ ha₂ hB₂ had₂ _ hSB1₂ _
        obtain ⟨an₁, han₁, e₁, hc₁, hn₁, hm₁⟩ := hEB1₁
        obtain ⟨an₂, han₂, e₂, hw₂', hn₂, hm₂⟩ := hSB1₂
        exact Or.inl (Or.inr (Or.inl (h_one_hop (by decide) ⟨an₁, han₁, an₂, han₂, Or.inr (Or.inl ha₁), ⟨e₁, hc₁, hn₁, hm₁⟩, ⟨e₂, hw₂', hn₂, hm₂⟩⟩)))
      -- 37..40: sOWrite × (sVWrite, sVRead, sKWrite, sKRead) — disjoint!
      · rename_i s₁ hs₁ ht₁l ht₁h hp₁ hit₁ hi₁ hw₁ ha₁ hB₁ had₁ _ _ _
                 st₂ h₂ step₂ hst₂ hh₂ _ _ _ _ _ _ _ hB₂ _ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb; have := sOAddr_props s₁ t₁ p₁ hs₁ ht₁l ht₁h hp₁
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i s₁ hs₁ ht₁l ht₁h hp₁ hit₁ hi₁ hw₁ ha₁ hB₁ had₁ _ _ _
                 st₂ step₂ hst₂ _ _ _ _ hB₂ had₂ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb; have := sOAddr_props s₁ t₁ p₁ hs₁ ht₁l ht₁h hp₁
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i s₁ hs₁ ht₁l ht₁h hp₁ hit₁ hi₁ hw₁ ha₁ hB₁ had₁ _ _ _
                 st₂ h₂ step₂ hst₂ hh₂ _ _ _ _ _ _ _ hB₂ _ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb; have := sOAddr_props s₁ t₁ p₁ hs₁ ht₁l ht₁h hp₁
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i s₁ hs₁ ht₁l ht₁h hp₁ hit₁ hi₁ hw₁ ha₁ hB₁ had₁ _ _ _
                 st₂ step₂ hst₂ _ _ _ _ hB₂ had₂ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb; have := sOAddr_props s₁ t₁ p₁ hs₁ ht₁l ht₁h hp₁
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 41. sOWrite × sQWrite
      · rename_i s₁ hs₁ ht₁l ht₁h hp₁ hit₁ hi₁ hw₁ ha₁ hB₁ had₁ hS0₁ _ _
                 h₂ hh₂ ht₂ hp2 hit₂ hi₂ hw₂ ha₂ hB₂ had₂ hE₂
        obtain ⟨an₂, han₂, hpf₂, e₂, hc₂, hn₂, hm₂⟩ := hE₂
        obtain ⟨an₁, han₁, e₁, hw₁', hn₁, hm₁⟩ := hS0₁
        exact Or.inl (Or.inr (Or.inr (h_one_hop (by decide) ⟨an₂, han₂, an₁, han₁, Or.inr (Or.inr hpf₂), ⟨e₂, hc₂, hn₂, hm₂⟩, ⟨e₁, hw₁', hn₁, hm₁⟩⟩)))
      -- 42. sOWrite × sQRead
      · rename_i s₁ hs₁ ht₁l ht₁h hp₁ hit₁ hi₁ hw₁ ha₁ hB₁ had₁ _ hSB1₁ _
                 hw₂ ha₂ hB₂ had₂ _ hEB1₂
        obtain ⟨an₂, han₂, e₂, hc₂, hn₂, hm₂⟩ := hEB1₂
        obtain ⟨an₁, han₁, e₁, hw₁', hn₁, hm₁⟩ := hSB1₁
        exact Or.inl (Or.inr (Or.inr (h_one_hop (by decide) ⟨an₂, han₂, an₁, han₁, Or.inr (Or.inl ha₂), ⟨e₂, hc₂, hn₂, hm₂⟩, ⟨e₁, hw₁', hn₁, hm₁⟩⟩)))
      -- 43. sOWrite × sOWrite — strictly injective even 2-byte addresses!
      · rename_i s₁ hs₁ ht₁l ht₁h hp₁ hit₁ hi₁ hw₁ ha₁ hB₁ had₁ _ _ _
                 s₂ hs₂ ht₂l ht₂h hp₂ hit₂ hi₂ hw₂ ha₂ hB₂ had₂ _ _ _
        have haddr_ne : sOAddr s₁ t₁ p₁ ≠ sOAddr s₂ t₂ p₂ := by
          intro heq
          obtain ⟨hs_eq, ht_eq, hp_eq⟩ := sOAddr_injective hs₁ ht₁l ht₁h hp₁ hs₂ ht₂l ht₂h hp₂ heq
          exact hne (by simp [hi₁, hi₂, hs_eq, ht_eq, hp_eq, hit₁, hit₂])
        have hpr₁ := sOAddr_props s₁ t₁ p₁ hs₁ ht₁l ht₁h hp₁
        have hpr₂ := sOAddr_props s₂ t₂ p₂ hs₂ ht₂l ht₂h hp₂
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 44. sOWrite × sORead
      · rename_i s₁ hs₁ ht₁l ht₁h hp₁ hit₁ hi₁ hw₁ ha₁ hB₁ had₁ _ _ hEB1₁
                 hw₂ ha₂ hB₂ had₂ _ hSB1₂
        obtain ⟨an₁, han₁, hpf₁, e₁, hc₁, hn₁, hm₁⟩ := hEB1₁
        obtain ⟨an₂, han₂, e₂, hw₂', hn₂, hm₂⟩ := hSB1₂
        exact Or.inl (Or.inr (Or.inl (h_one_hop (by decide) ⟨an₁, han₁, an₂, han₂, Or.inr (Or.inr hpf₁), ⟨e₁, hc₁, hn₁, hm₁⟩, ⟨e₂, hw₂', hn₂, hm₂⟩⟩)))
      -- 45..46: sORead × (sVWrite, sKWrite) — disjoint!
      · rename_i _ _ hB₁ had₁ _ _
                 st₂ h₂ _ hst₂ hh₂ _ _ _ _ _ _ _ hB₂ _ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rename_i _ _ hB₁ had₁ _ _
                 st₂ h₂ _ hst₂ hh₂ _ _ _ _ _ _ _ hB₂ _ had₂ _ _ _
        exact Or.inr fun a b ha hb => by
          have := had₁ a ha; have := had₂ b hb
          exact Or.inl (disjointMod_of_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      -- 47. sORead × sQWrite
      · rename_i hw₁ ha₁ hB₁ had₁ hS0₁ _
                 h₂ hh₂ ht₂ hp2 hit₂ hi₂ hw₂ ha₂ hB₂ had₂ hE₂
        obtain ⟨an₂, han₂, hpf₂, e₂, hc₂, hn₂, hm₂⟩ := hE₂
        obtain ⟨an₁, han₁, e₁, hw₁', hn₁, hm₁⟩ := hS0₁
        exact Or.inl (Or.inr (Or.inr (h_one_hop (by decide) ⟨an₂, han₂, an₁, han₁, Or.inr (Or.inr hpf₂), ⟨e₂, hc₂, hn₂, hm₂⟩, ⟨e₁, hw₁', hn₁, hm₁⟩⟩)))
      -- 48. sORead × sOWrite
      · rename_i hw₁ ha₁ hB₁ had₁ _ hSB1₁
                 s₂ hs₂ ht₂l ht₂h hp₂ hit₂ hi₂ hw₂ ha₂ hB₂ had₂ _ _ hEB1₂
        obtain ⟨an₂, han₂, hpf₂, e₂, hc₂, hn₂, hm₂⟩ := hEB1₂
        obtain ⟨an₁, han₁, e₁, hw₁', hn₁, hm₁⟩ := hSB1₁
        exact Or.inl (Or.inr (Or.inr (h_one_hop (by decide) ⟨an₂, han₂, an₁, han₁, Or.inr (Or.inr hpf₂), ⟨e₂, hc₂, hn₂, hm₂⟩, ⟨e₁, hw₁', hn₁, hm₁⟩⟩)))

end SharedDrf

/-! ## 7. Master Concrete Kernel Data-Race-Freedom & DRF-SC Theorem -/

/-- Concrete kernel-instantiated Data-Race-Freedom & DRF-SC theorem for Hopper
`FlashAttentionForwardSm90` (`19ccf74341`): proves CTA synchronization deadlock-freedom,
intra-CTA shared-memory data-race-freedom (all 348 × 348 access pairs across `sQ`, `sK`, `sV`, `sO`),
inter-CTA & intra-CTA global `OneWriter` freedom (`mO`, `mLSE`), and end-to-end PTX weak-memory
DRF-SC (`IsSCTrace` + unique last-write read resolution) across all valid launches satisfying
`DLF.SafeTmaLaunch`. -/
theorem drf_holds :
    summary.DataRaceFreeUnder (memSpec (𝕜 := ℝ)) params binding DLF.SafeTmaLaunch :=
  summary.dataRaceFreeUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

#print axioms cta_sync_deadlock_free
#print axioms global_one_writer
#print axioms shared_drf
#print axioms drf_holds

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm.«19ccf74341».DRF

import FA4.FlashAttentionBackwardSm90.c5dd280e2d.Internal.DLF.Summary
import Spec.Lowering.LoweredSimp

/-! Standalone, `ProofCore`-only Deadlock-Freedom & Termination proof for FA-4
`FlashAttentionBackwardSm90` (sm90, `c5dd280e2d`), instantiating its concrete
`summary.syncModel` and `summary.syncPlan` across all valid Hopper launches
(zero `Check`, zero `HB`, zero SMT, zero `sorryAx`, zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 400000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf DlfSummary
open kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_sm.c5dd280e2d.DLF

/-- Host-built TMA descriptors matching the kernel's compiled box and element widths:
`mQ` (`param 128`, `64×80 bf16 = 10240 B`), `mK` (`param 256`, `64×128 bf16 = 16384 B`),
`mV` (`param 384`, `64×128 bf16 = 16384 B`), `mdO` (`param 512`, `64×80 bf16 = 10240 B`). -/
def SafeTmaLaunch (L : Launch ℝ) (_M₀ : Mem ℝ) (_sz : (memSpec (𝕜 := ℝ)).Sizes) : Prop :=
  (∃ m, L.tmaps 128 = some m ∧ m.box.foldl (· * ·) 1 * m.elem.bytes = 10240) ∧
  (∃ m, L.tmaps 256 = some m ∧ m.box.foldl (· * ·) 1 * m.elem.bytes = 16384) ∧
  (∃ m, L.tmaps 384 = some m ∧ m.box.foldl (· * ·) 1 * m.elem.bytes = 16384) ∧
  (∃ m, L.tmaps 512 = some m ∧ m.box.foldl (· * ·) 1 * m.elem.bytes = 10240)

/-! ## 1. Arithmetic & Term Evaluation Helpers -/

section Helpers

def t0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.const 1717986919)
def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t0) (SymTerm.const 5)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t0) (SymTerm.const 31))
def t2 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.const 4294967295)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 0 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 80)))) (SymTerm.const 1) (SymTerm.const 0)
def t3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t1) (t2)
def t4 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t3) (SymTerm.const 2))
def t5 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.iun (IUn.neg) { basic := Basic.s, width := Width.w32 }) (t3)) (SymTerm.const 1))
def t6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 18446744073709551615) (t5)
def t7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.const 1)
def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)
def t10 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.const 1) (t9)) (SymTerm.const 2)) (SymTerm.const 3)
def t11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 16)
def t12 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.const 16)
def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)
def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.const 1) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.const 1) (t13)) (SymTerm.const 4)) (SymTerm.const 2)) (SymTerm.const 1))
def t15 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t11) (SymTerm.const 24)
def t18 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t10) (SymTerm.const 0)
def t19 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)
def t20 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t19) (SymTerm.const 1)
def t21 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t10) (SymTerm.const 8)
def t22 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t19) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 2)))
def t28 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 48)
def t29 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t28) (SymTerm.const 48)
def t30 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t28) (SymTerm.const 56)
def t32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t10) (SymTerm.const 32)
def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 32)
def t35 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t34) (SymTerm.const 32)
def t36 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t34) (SymTerm.const 40)
def t39 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t3) (SymTerm.const 1))
def t40 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t3)
def t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t40) (SymTerm.const 1)
def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t41) (SymTerm.const 1)
def t46 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t9) (SymTerm.const 2)) (SymTerm.const 3)
def t47 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t46) (SymTerm.const 0)
def t48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t13) (SymTerm.const 4)) (SymTerm.const 2)) (SymTerm.const 1)
def t49 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t46) (SymTerm.const 8)
def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t46) (SymTerm.const 32)
def t66 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t65) (SymTerm.const 32)
def t67 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t65) (SymTerm.const 40)
def t95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t46) (SymTerm.const 48)
def t96 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t95) (SymTerm.const 48)
def t97 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t95) (SymTerm.const 56)
def t106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t46) (SymTerm.const 16)
def t107 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t106) (SymTerm.const 16)
def t108 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t106) (SymTerm.const 24)
def t109 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t42) (SymTerm.const 2)
def t110 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t109) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t42) (SymTerm.const 2)))) (SymTerm.const 0)
def t111 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (t7) (SymTerm.const 2)
def t112 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app3 (Fn3.selp) (t4) (t111) (SymTerm.const 0)) (SymTerm.const 1)
def t113 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t109) (SymTerm.const 0)
def t114 : SymTerm := SymTerm.app3 (Fn3.selp) (t4) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t111) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.emod) (ZTy.int)) (t7) (SymTerm.const 2)))) (SymTerm.const 0)
def t115 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (t42) (SymTerm.const 0)
def t116 : SymTerm := SymTerm.app3 (Fn3.selp) (t4) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t7) (t7)) (t7)) (t7)) (t7)) (t7)) (t7)) (t7)) (SymTerm.const 0)
def t117 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t42) (t42)
def t118 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t117) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)
def t119 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t118) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)
def t120 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t119) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)
def t121 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t120) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)
def t122 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t121) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)) (t42)
def t123 : SymTerm := SymTerm.app3 (Fn3.selp) (t39) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t122) (t42)) (t42)) (SymTerm.const 0)

private theorem evalInt_const (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (z : ℤ) :
    evalInt env M₀ (.const z) = some z := rfl

private theorem evalInt_var_int {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : Var} {z : ℤ}
    (h : env v = some (.int z)) : evalInt env M₀ (.var v) = some z := by
  simp [evalInt, SymTerm.evalVal, h]

private theorem evalInt_app1 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {f : Fn1} {a : SymTerm} {za z : ℤ}
    (ha : evalInt env M₀ a = some za)
    (hf : Fn1.evalVal M₀ f (.int za) = some (.int z)) :
    evalInt env M₀ (.app1 f a) = some z := by
  unfold evalInt at ha ⊢
  cases hva : a.evalVal env M₀ with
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
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hf : Fn2.evalVal env M₀ f (.int za) (.int zb) = some (.int z)) :
    evalInt env M₀ (.app2 f a b) = some z := by
  unfold evalInt at ha hb ⊢
  cases hva : a.evalVal env M₀ with
  | none => rw [hva] at ha; cases ha
  | some va =>
    cases va with
    | int xa =>
      rw [hva] at ha; simp only [Option.some.injEq] at ha; subst ha
      cases hvb : b.evalVal env M₀ with
      | none => rw [hvb] at hb; cases hb
      | some vb =>
        cases vb with
        | int xb =>
          rw [hvb] at hb; simp only [Option.some.injEq] at hb; subst hb
          simp [SymTerm.evalVal, hva, hvb, hf]
        | num _ _ => rw [hvb] at hb; cases hb
        | pair _ _ => rw [hvb] at hb; cases hb
    | num _ _ => rw [hva] at ha; cases ha
    | pair _ _ => rw [hva] at ha; cases ha

private theorem evalInt_selp {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {c a b : SymTerm} {zc za zb : ℤ}
    (hc : evalInt env M₀ c = some zc)
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app3 .selp c a b) = some (if zc = 1 then za else zb) := by
  unfold evalInt at hc ha hb ⊢
  cases hvc : c.evalVal env M₀ with
  | none => rw [hvc] at hc; cases hc
  | some vc =>
    cases vc with
    | int xc =>
      rw [hvc] at hc; simp only [Option.some.injEq] at hc; subst hc
      cases hva : a.evalVal env M₀ with
      | none => rw [hva] at ha; cases ha
      | some va =>
        cases va with
        | int xa =>
          rw [hva] at ha; simp only [Option.some.injEq] at ha; subst ha
          cases hvb : b.evalVal env M₀ with
          | none => rw [hvb] at hb; cases hb
          | some vb =>
            cases vb with
            | int xb =>
              rw [hvb] at hb; simp only [Option.some.injEq] at hb; subst hb
              by_cases h1 : xc = 1 <;> simp [SymTerm.evalVal, hvc, hva, hvb, h1]
            | num _ _ => rw [hvb] at hb; cases hb
            | pair _ _ => rw [hvb] at hb; cases hb
        | num _ _ => rw [hva] at ha; cases ha
        | pair _ _ => rw [hva] at ha; cases ha
    | num _ _ => rw [hvc] at hc; cases hc
    | pair _ _ => rw [hvc] at hc; cases hc

private theorem evalInt_zadd {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zbin .add .int) a b) = some (za + zb) :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds])

private theorem evalInt_zediv {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zbin .ediv .int) a b) = some (za / zb) :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds])

private theorem evalInt_zemod {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zbin .emod .int) a b) = some (za % zb) :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds])

private theorem evalInt_pnot {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm} {za : ℤ}
    (ha : evalInt env M₀ a = some za) :
    evalInt env M₀ (.app1 .pnot a) = some (1 - za) :=
  evalInt_app1 ha (by simp [Fn1.evalVal, Fn1.isData, Fn1.eval])

private theorem evalInt_iun {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {op : IUn} {ty : ITy} {a : SymTerm} {za z : ℤ}
    (ha : evalInt env M₀ a = some za) (h : (Fn1.iun op ty).eval za = some z) :
    evalInt env M₀ (.app1 (.iun op ty) a) = some z :=
  evalInt_app1 ha (by simp [Fn1.evalVal, Fn1.isData, h])

private theorem evalInt_cvt {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {sa : Bool} {wa : Width} {sb : Bool} {wb wr : Width} {a : SymTerm} {za z : ℤ}
    (ha : evalInt env M₀ a = some za) (h : (Fn1.cvt sa wa sb wb wr).eval za = some z) :
    evalInt env M₀ (.app1 (.cvt sa wa sb wb wr) a) = some z :=
  evalInt_app1 ha (by simp [Fn1.evalVal, Fn1.isData, h])

private theorem evalInt_ibin {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {op : IBin} {ty : ITy} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (h : (Fn2.ibin op ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.ibin op ty) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, h])

private theorem evalInt_shl {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {ty : ITy} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (h : (Fn2.shl ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.shl ty) a b) = some z :=
  evalInt_app2 ha hb (by simp [Fn2.evalVal, Fn2.isData, h])

private theorem evalInt_shr {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {ty : ITy} {a b : SymTerm} {za zb z : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (h : (Fn2.shr ty).eval za zb = some z) :
    evalInt env M₀ (.app2 (.shr ty) a b) = some z :=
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

private theorem s32_read_range (z : ℤ) (hlo : 0 ≤ z) (hhi : z < 2 ^ 32) :
    -(2 ^ 31 : ℤ) ≤ ({ basic := Basic.s, width := Width.w32 } : ITy).read z ∧
    ({ basic := Basic.s, width := Width.w32 } : ITy).read z < 2 ^ 31 := by
  simp only [ITy.read, toSigned, Width.bits]
  split_ifs <;> omega

private theorem s32_read_mod_eq (q : ℤ) (hlo : -(2 ^ 31 : ℤ) ≤ q) (hhi : q < 2 ^ 31) :
    ({ basic := Basic.s, width := Width.w32 } : ITy).read (q % 2 ^ 32) = q := by
  simp only [ITy.read, toSigned, Width.bits]
  by_cases hnn : 0 ≤ q
  · rw [Int.emod_eq_of_lt hnn (by omega)]; split_ifs <;> omega
  · have hneg : q % 2 ^ 32 = q + 2 ^ 32 := by omega
    rw [hneg]; split_ifs <;> omega

private theorem s64_read_mod_eq (q : ℤ) (hlo : -(2 ^ 63 : ℤ) ≤ q) (hhi : q < 2 ^ 63) :
    ({ basic := Basic.s, width := Width.w64 } : ITy).read (q % 2 ^ 64) = q := by
  simp only [ITy.read, toSigned, Width.bits]
  by_cases hnn : 0 ≤ q
  · rw [Int.emod_eq_of_lt hnn (by omega)]; split_ifs <;> omega
  · have hneg : q % 2 ^ 64 = q + 2 ^ 64 := by omega
    rw [hneg]; split_ifs <;> omega

theorem eval_t3_bounded {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {z0 : ℤ}
    (hp0 : env (.param 0 .w32) = some (.int z0)) (hz0_lo : 0 ≤ z0) (hz0_hi : z0 < 2 ^ 32) :
    ∃ z3 : ℤ, evalInt env M₀ t3 = some z3 ∧ 0 ≤ z3 ∧ z3 < 2 ^ 32 ∧
      -(26843546 : ℤ) ≤ ({ basic := Basic.s, width := Width.w32 } : ITy).read z3 ∧
      ({ basic := Basic.s, width := Width.w32 } : ITy).read z3 ≤ 26843547 := by
  have hv0 : evalInt env M₀ (.var (.param 0 .w32)) = some z0 := evalInt_var_int hp0
  set r0 := ({ basic := Basic.s, width := Width.w32 } : ITy).read z0
  have hr0 := s32_read_range z0 hz0_lo hz0_hi
  have ht0 : ∃ z, evalInt env M₀ t0 = some z ∧ 0 ≤ z ∧ z < 2 ^ 32 ∧
      -(858993460 : ℤ) ≤ ({ basic := Basic.s, width := Width.w32 } : ITy).read z ∧
      ({ basic := Basic.s, width := Width.w32 } : ITy).read z ≤ 858993459 := by
    refine ⟨((r0 * 1717986919) / 2 ^ 32) % 2 ^ 32, ?_,
      Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide), ?_⟩
    · refine evalInt_ibin hv0 (evalInt_const _ _ _) ?_
      have h17 : ({ basic := Basic.s, width := Width.w32 } : ITy).read 1717986919 = 1717986919 := by decide
      simp [Fn2.eval, IBin.eval, Width.bits, r0, h17]
    · set q := (r0 * 1717986919) / 2 ^ 32
      have hq : -(858993460 : ℤ) ≤ q ∧ q ≤ 858993459 := by omega
      rw [s32_read_mod_eq q (by omega) (by omega)]
      exact hq
  obtain ⟨z_t0, h_t0, hz0_0, hz0_1, h0_lo, h0_hi⟩ := ht0
  have ht1 : ∃ z, evalInt env M₀ t1 = some z ∧ 0 ≤ z ∧ z < 2 ^ 32 ∧
      -(26843546 : ℤ) ≤ ({ basic := Basic.s, width := Width.w32 } : ITy).read z ∧
      ({ basic := Basic.s, width := Width.w32 } : ITy).read z ≤ 26843546 := by
    set a := ({ basic := Basic.s, width := Width.w32 } : ITy).read z_t0 / 2 ^ 5
    set b := z_t0 / 2 ^ 31
    have hsh1 : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) t0 (.const 5)) = some (a % 2 ^ 32) :=
      evalInt_shr h_t0 (evalInt_const _ _ _) (by simp [Fn2.eval, Width.bits, a])
    have hsh2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t0 (.const 31)) = some (b % 2 ^ 32) :=
      evalInt_shr h_t0 (evalInt_const _ _ _) (by simp [Fn2.eval, ITy.read, Width.bits, b])
    have ha : -(26843546 : ℤ) ≤ a ∧ a ≤ 26843545 := by omega
    have hb : 0 ≤ b ∧ b ≤ 1 := by omega
    refine ⟨(a + b) % 2 ^ 32, ?_,
      Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide), ?_⟩
    · refine evalInt_ibin hsh1 hsh2 ?_
      have h1 : ({ basic := Basic.s, width := Width.w32 } : ITy).read (a % 2 ^ 32) = a :=
        s32_read_mod_eq a (by omega) (by omega)
      have h2 : ({ basic := Basic.s, width := Width.w32 } : ITy).read (b % 2 ^ 32) = b :=
        s32_read_mod_eq b (by omega) (by omega)
      simp only [Fn2.eval, IBin.eval, Width.bits]
      rw [show (2 ^ 32 : ℤ) = 4294967296 from by decide] at h1 h2
      simp [h1, h2]
    · rw [s32_read_mod_eq (a + b) (by omega) (by omega)]
      omega
  obtain ⟨z_t1, h_t1, _, _, h1_lo, h1_hi⟩ := ht1
  have ht2 : ∃ z, evalInt env M₀ t2 = some z ∧ (z = 0 ∨ z = 1) := by
    have hgt : ∃ g, evalInt env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 4294967295)) = some g :=
      ⟨_, evalInt_setp hv0 (evalInt_const _ _ _) (by rfl)⟩
    have hmul : ∃ m, evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t1 (.const 80)) = some m :=
      ⟨_, evalInt_ibin h_t1 (evalInt_const _ _ _) (by rfl)⟩
    obtain ⟨g, hg⟩ := hgt
    obtain ⟨m, hm⟩ := hmul
    have hne : ∃ e, evalInt env M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.param 0 .w32))
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t1 (.const 80))) = some e :=
      ⟨_, evalInt_setp hv0 hm (by rfl)⟩
    obtain ⟨e, he⟩ := hne
    have hand : ∃ p, evalInt env M₀ (.app2 (.pbin .and)
        (.app2 (.setp .gt ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 4294967295))
        (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.param 0 .w32))
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t1 (.const 80)))) = some p :=
      ⟨_, evalInt_pbin hg he (by rfl)⟩
    obtain ⟨p, hp⟩ := hand
    refine ⟨_, evalInt_selp hp (evalInt_const _ _ 1) (evalInt_const _ _ 0), ?_⟩
    split_ifs <;> simp
  obtain ⟨z_t2, h_t2, h2_01⟩ := ht2
  set s1 := ({ basic := Basic.s, width := Width.w32 } : ITy).read z_t1
  have h2_read : ({ basic := Basic.s, width := Width.w32 } : ITy).read z_t2 = z_t2 := by
    rcases h2_01 with rfl | rfl <;> decide
  refine ⟨(s1 + z_t2) % 2 ^ 32, ?_,
    Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide), ?_⟩
  · exact evalInt_ibin h_t1 h_t2 (by simp [Fn2.eval, IBin.eval, Width.bits, s1, h2_read])
  · rw [s32_read_mod_eq (s1 + z_t2) (by rcases h2_01 with rfl | rfl <;> omega)
      (by rcases h2_01 with rfl | rfl <;> omega)]
    rcases h2_01 with rfl | rfl <;> omega

theorem eval_trip_terms {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {z3 : ℤ}
    (ht3 : evalInt env M₀ t3 = some z3) (hz3_lo : 0 ≤ z3) (hz3_hi : z3 < 2 ^ 32)
    (hlo : -(26843546 : ℤ) ≤ ({ basic := Basic.s, width := Width.w32 } : ITy).read z3)
    (hhi : ({ basic := Basic.s, width := Width.w32 } : ITy).read z3 ≤ 26843547) :
    let M : ℤ := ({ basic := Basic.s, width := Width.w32 } : ITy).read z3
    let n : Nat := if M < 1 then 0 else M.toNat
    evalInt env M₀ t39 = some (if 1 ≤ n then 1 else 0) ∧
    evalInt env M₀ t4 = some (if 2 ≤ n then 1 else 0) ∧
    (1 ≤ n → evalInt env M₀ t42 = some (n : ℤ)) ∧
    (2 ≤ n → evalInt env M₀ t7 = some ((n - 1 : Nat) : ℤ)) ∧
    evalInt env M₀ t110 = some (((n + 1) / 2 : Nat) : ℤ) ∧
    evalInt env M₀ t112 = some ((max 1 ((n + 1) / 2) : Nat) : ℤ) ∧
    evalInt env M₀ t113 = some ((n / 2 : Nat) : ℤ) ∧
    evalInt env M₀ t114 = some ((n / 2 : Nat) : ℤ) ∧
    evalInt env M₀ t115 = some (n : ℤ) ∧
    evalInt env M₀ (.app2 (.zbin .add .int) t116 (.const 16)) = some ((16 + 8 * (n - 1) : Nat) : ℤ) ∧
    evalInt env M₀ (.app3 .selp t39 t117 (.const 0)) = some ((2 * n : Nat) : ℤ) ∧
    evalInt env M₀ t123 = some ((44 * n : Nat) : ℤ) := by
  intro M n
  have hn_le : n ≤ 26843547 := by dsimp [n, M]; split_ifs <;> omega
  have hM_mod : z3 % 2 ^ 32 = M % 2 ^ 32 := by
    dsimp [M, ITy.read, toSigned, Width.bits]
    split_ifs <;> omega
  have ht39 : evalInt env M₀ t39 = some (if 1 ≤ n then 1 else 0) := by
    have hlt : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) t3 (.const 1)) =
        some (if M < 1 then 1 else 0) :=
      evalInt_setp ht3 (evalInt_const _ _ _) (by
        simp [Fn2.eval, Cmp.eval, M]; rfl)
    dsimp only [t39]; rw [evalInt_pnot hlt, Option.some.injEq]
    dsimp [n]
    by_cases h : M < 1
    · simp [h]
    · simp [h]; omega
  have ht4 : evalInt env M₀ t4 = some (if 2 ≤ n then 1 else 0) := by
    have hlt : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) t3 (.const 2)) =
        some (if M < 2 then 1 else 0) :=
      evalInt_setp ht3 (evalInt_const _ _ _) (by
        have h2 : toSigned .w32 2 = 2 := by decide
        simp only [Fn2.eval, Cmp.eval, ITy.read, M, h2, Option.some.injEq]
        by_cases h : toSigned .w32 z3 < 2 <;> simp [h])
    dsimp only [t4]; rw [evalInt_pnot hlt, Option.some.injEq]
    dsimp [n]
    by_cases h1 : M < 1
    · simp [h1, show M < 2 by omega]
    · by_cases h2 : M < 2
      · simp [h1, h2, show ¬(2 ≤ M.toNat) by omega]
      · simp [h1, h2, show 2 ≤ M.toNat by omega]
  have ht40 : evalInt env M₀ t40 = some z3 :=
    evalInt_cvt ht3 (by
      simp only [Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]
      rw [Int.emod_eq_of_lt hz3_lo hz3_hi,
        Int.emod_eq_of_lt hz3_lo (by omega : z3 < 2 ^ 64),
        Int.emod_eq_of_lt hz3_lo (by omega : z3 < 2 ^ 64)])
  have ht42_gen : ∃ z42, evalInt env M₀ t42 = some z42 ∧ (1 ≤ n → z42 = (n : ℤ)) := by
    have h41 : ∃ z41, evalInt env M₀ t41 = some z41 ∧
        (1 ≤ n → z41 = ((n - 1 : Nat) : ℤ)) := by
      refine ⟨_, evalInt_ibin ht40 (evalInt_const _ _ _) (by rfl), fun hn1 => ?_⟩
      have hM_eq : M = (n : ℤ) := by dsimp [n] at hn1 ⊢; split_ifs at hn1 ⊢ <;> omega
      have hz3_eq : z3 = (n : ℤ) := by
        have h1 : z3 % 2 ^ 32 = z3 := Int.emod_eq_of_lt hz3_lo hz3_hi
        have h2 : (n : ℤ) % 2 ^ 32 = (n : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [← h1, hM_mod, hM_eq, h2]
      rw [hz3_eq]
      have hrn : ({ basic := Basic.s, width := Width.w64 } : ITy).read (n : ℤ) = (n : ℤ) := by
        simp only [ITy.read, toSigned, Width.bits]; split_ifs <;> omega
      have hr1 : ({ basic := Basic.s, width := Width.w64 } : ITy).read 1 = 1 := by decide
      rw [hrn, hr1]; simp only [Width.bits]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    obtain ⟨z41, ht41, hz41⟩ := h41
    refine ⟨_, evalInt_ibin ht41 (evalInt_const _ _ _) (by rfl), fun hn1 => ?_⟩
    rw [hz41 hn1]
    have hrn : ({ basic := Basic.s, width := Width.w64 } : ITy).read ((n - 1 : Nat) : ℤ) = ((n - 1 : Nat) : ℤ) := by
      simp only [ITy.read, toSigned, Width.bits]; split_ifs <;> omega
    have hr1 : ({ basic := Basic.s, width := Width.w64 } : ITy).read 1 = 1 := by decide
    rw [hrn, hr1]; simp only [Width.bits]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  obtain ⟨z42, ht42, hz42_eq⟩ := ht42_gen
  have ht7_gen : ∃ z7, evalInt env M₀ t7 = some z7 ∧ (2 ≤ n → z7 = ((n - 1 : Nat) : ℤ)) := by
    have hneg : evalInt env M₀ (.app1 (.iun .neg ⟨.s, .w32⟩) t3) = some ((-M) % 2 ^ 32) :=
      evalInt_iun ht3 (by
        simp only [Fn1.eval, Width.bits, Option.some.injEq]
        dsimp [M, ITy.read, toSigned, Width.bits]
        split_ifs <;> omega)
    have hadd1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app1 (.iun .neg ⟨.s, .w32⟩) t3) (.const 1)) =
        some ((1 - M) % 2 ^ 32) := by
      refine evalInt_ibin hneg (evalInt_const _ _ _) ?_
      have hrm : ({ basic := Basic.s, width := Width.w32 } : ITy).read ((-M) % 2 ^ 32) = -M :=
        s32_read_mod_eq (-M) (by omega) (by omega)
      have hr1 : ({ basic := Basic.s, width := Width.w32 } : ITy).read 1 = 1 := by decide
      simp only [Fn2.eval, IBin.eval, Width.bits]
      rw [hrm, hr1]; simp only [Option.map_some, Option.some.injEq]; ring_nf
    have ht5 : evalInt env M₀ t5 = some ((1 - M) % 2 ^ 64) := by
      refine evalInt_cvt hadd1 ?_
      have hrm : toSigned .w32 ((1 - M) % 2 ^ 32) = 1 - M := by
        have := s32_read_mod_eq (1 - M) (by omega) (by omega)
        simpa [ITy.read] using this
      simp only [Fn1.eval, Width.bits, Int.emod_emod]
      rw [show (2 ^ 32 : ℤ) = 4294967296 from by decide] at hrm
      simp [hrm]
    have ht6 : evalInt env M₀ t6 = some ((M - 2) % 2 ^ 64) := by
      refine evalInt_ibin (evalInt_const _ _ _) ht5 ?_
      have hrf : ({ basic := Basic.s, width := Width.w64 } : ITy).read 18446744073709551615 = -1 := by decide
      have hrt5 : ({ basic := Basic.s, width := Width.w64 } : ITy).read ((1 - M) % 2 ^ 64) = 1 - M :=
        s64_read_mod_eq (1 - M) (by omega) (by omega)
      simp only [Fn2.eval, IBin.eval, Width.bits]
      rw [hrf, hrt5]; simp only [Option.map_some, Option.some.injEq]; ring_nf
    have ht7 : evalInt env M₀ t7 = some ((M - 1) % 2 ^ 64) := by
      refine evalInt_ibin ht6 (evalInt_const _ _ _) ?_
      have hr1 : ({ basic := Basic.s, width := Width.w64 } : ITy).read 1 = 1 := by decide
      have hrt6 : ({ basic := Basic.s, width := Width.w64 } : ITy).read ((M - 2) % 2 ^ 64) = M - 2 :=
        s64_read_mod_eq (M - 2) (by omega) (by omega)
      simp only [Fn2.eval, IBin.eval, Width.bits]
      rw [hr1, hrt6]; simp only [Option.map_some, Option.some.injEq]; ring_nf
    refine ⟨_, ht7, fun hn2 => ?_⟩
    have hM_eq : M = (n : ℤ) := by dsimp [n] at hn2 ⊢; split_ifs at hn2 ⊢ <;> omega
    rw [hM_eq, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  obtain ⟨z7, ht7, hz7_eq⟩ := ht7_gen
  have ht109 : evalInt env M₀ t109 = some (z42 / 2) := evalInt_zediv ht42 (evalInt_const _ _ _)
  have ht111 : evalInt env M₀ t111 = some (z7 / 2) := evalInt_zediv ht7 (evalInt_const _ _ _)
  have ht110 : evalInt env M₀ t110 = some (((n + 1) / 2 : Nat) : ℤ) := by
    have hrem : evalInt env M₀ (.app2 (.zbin .emod .int) t42 (.const 2)) = some (z42 % 2) :=
      evalInt_zemod ht42 (evalInt_const _ _ _)
    have hlt : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w64⟩) (.const 0)
        (.app2 (.zbin .emod .int) t42 (.const 2))) =
        some (if 0 < ({ basic := Basic.s, width := Width.w64 } : ITy).read (z42 % 2) then 1 else 0) :=
      evalInt_setp (evalInt_const _ _ _) hrem (by simp [Fn2.eval, Cmp.eval]; rfl)
    have hadd := evalInt_zadd ht109 hlt
    have hsel := evalInt_selp ht39 hadd (evalInt_const _ _ 0)
    dsimp only [t110]; rw [hsel, Option.some.injEq]
    by_cases hn1 : 1 ≤ n
    · simp only [hn1, ↓reduceIte, hz42_eq hn1]
      have hr01 : ({ basic := Basic.s, width := Width.w64 } : ITy).read ((n : ℤ) % 2) = (n : ℤ) % 2 := by
        simp only [ITy.read, toSigned, Width.bits]
        have h0 : 0 ≤ (n : ℤ) % 2 := Int.emod_nonneg _ (by decide)
        have h1 : (n : ℤ) % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
        split_ifs <;> omega
      rw [hr01]; split_ifs <;> omega
    · have hn0 : n = 0 := by omega
      simp [hn0]
  have ht112 : evalInt env M₀ t112 = some ((max 1 ((n + 1) / 2) : Nat) : ℤ) := by
    have hsel := evalInt_selp ht4 ht111 (evalInt_const _ _ 0)
    have hadd := evalInt_zadd hsel (evalInt_const _ _ 1)
    dsimp only [t112]; rw [hadd, Option.some.injEq]
    by_cases hn2 : 2 ≤ n
    · simp only [hn2, ↓reduceIte, hz7_eq hn2]; omega
    · simp only [hn2, ↓reduceIte]
      have : n = 0 ∨ n = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
  have ht113 : evalInt env M₀ t113 = some ((n / 2 : Nat) : ℤ) := by
    have hsel := evalInt_selp ht39 ht109 (evalInt_const _ _ 0)
    dsimp only [t113]; rw [hsel, Option.some.injEq]
    by_cases hn1 : 1 ≤ n
    · simp only [hn1, ↓reduceIte, hz42_eq hn1]; omega
    · have hn0 : n = 0 := by omega
      simp [hn0]
  have ht114 : evalInt env M₀ t114 = some ((n / 2 : Nat) : ℤ) := by
    have hrem : evalInt env M₀ (.app2 (.zbin .emod .int) t7 (.const 2)) = some (z7 % 2) :=
      evalInt_zemod ht7 (evalInt_const _ _ _)
    have hlt : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w64⟩) (.const 0)
        (.app2 (.zbin .emod .int) t7 (.const 2))) =
        some (if 0 < ({ basic := Basic.s, width := Width.w64 } : ITy).read (z7 % 2) then 1 else 0) :=
      evalInt_setp (evalInt_const _ _ _) hrem (by simp [Fn2.eval, Cmp.eval]; rfl)
    have hadd := evalInt_zadd ht111 hlt
    have hsel := evalInt_selp ht4 hadd (evalInt_const _ _ 0)
    dsimp only [t114]; rw [hsel, Option.some.injEq]
    by_cases hn2 : 2 ≤ n
    · simp only [hn2, ↓reduceIte, hz7_eq hn2]
      have hr01 : ({ basic := Basic.s, width := Width.w64 } : ITy).read (((n - 1 : Nat) : ℤ) % 2) =
          ((n - 1 : Nat) : ℤ) % 2 := by
        simp only [ITy.read, toSigned, Width.bits]
        have h0 : 0 ≤ ((n - 1 : Nat) : ℤ) % 2 := Int.emod_nonneg _ (by decide)
        have h1 : ((n - 1 : Nat) : ℤ) % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
        split_ifs <;> omega
      rw [hr01]; split_ifs <;> omega
    · simp only [hn2, ↓reduceIte]
      have : n = 0 ∨ n = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
  have ht115 : evalInt env M₀ t115 = some (n : ℤ) := by
    have hsel := evalInt_selp ht39 ht42 (evalInt_const _ _ 0)
    dsimp only [t115]; rw [hsel, Option.some.injEq]
    by_cases hn1 : 1 ≤ n
    · simp only [hn1, ↓reduceIte, hz42_eq hn1]
    · have hn0 : n = 0 := by omega
      simp [hn0]
  have ht116 : evalInt env M₀ (.app2 (.zbin .add .int) t116 (.const 16)) = some ((16 + 8 * (n - 1) : Nat) : ℤ) := by
    have h8 : evalInt env M₀ (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.app2 (.zbin .add .int)
        (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.app2 (.zbin .add .int)
        t7 t7) t7) t7) t7) t7) t7) t7) = some (z7 + z7 + z7 + z7 + z7 + z7 + z7 + z7) :=
      evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd ht7 ht7) ht7) ht7) ht7) ht7) ht7) ht7
    have hsel := evalInt_selp ht4 h8 (evalInt_const _ _ 0)
    have hadd := evalInt_zadd hsel (evalInt_const _ _ 16)
    dsimp only [t116]; rw [hadd, Option.some.injEq]
    by_cases hn2 : 2 ≤ n
    · simp only [hn2, ↓reduceIte, hz7_eq hn2]; omega
    · simp only [hn2, ↓reduceIte]
      have : n = 0 ∨ n = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
  have ht117 : evalInt env M₀ t117 = some (z42 + z42) := evalInt_zadd ht42 ht42
  have h2n : evalInt env M₀ (.app3 .selp t39 t117 (.const 0)) = some ((2 * n : Nat) : ℤ) := by
    have hsel := evalInt_selp ht39 ht117 (evalInt_const _ _ 0)
    rw [hsel, Option.some.injEq]
    by_cases hn1 : 1 ≤ n
    · simp only [hn1, ↓reduceIte, hz42_eq hn1]; omega
    · have hn0 : n = 0 := by omega
      simp [hn0]
  have ht123 : evalInt env M₀ t123 = some ((44 * n : Nat) : ℤ) := by
    have add8 : ∀ (x : SymTerm) (zx : ℤ), evalInt env M₀ x = some zx →
        evalInt env M₀ (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.app2 (.zbin .add .int)
          (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.app2 (.zbin .add .int)
          (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) x t42) t42) t42) t42) t42) t42) t42) t42) =
        some (zx + 8 * z42) := by
      intro x zx hx
      have h := evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd hx ht42) ht42) ht42) ht42) ht42) ht42) ht42) ht42
      rw [h]; congr 1; ring
    have h118 : evalInt env M₀ t118 = some (2 * z42 + 8 * z42) := add8 t117 (2 * z42) (by rw [ht117]; congr 1; ring)
    have h119 : evalInt env M₀ t119 = some (10 * z42 + 8 * z42) := add8 t118 (10 * z42) (by rw [h118]; congr 1; ring)
    have h120 : evalInt env M₀ t120 = some (18 * z42 + 8 * z42) := add8 t119 (18 * z42) (by rw [h119]; congr 1; ring)
    have h121 : evalInt env M₀ t121 = some (26 * z42 + 8 * z42) := add8 t120 (26 * z42) (by rw [h120]; congr 1; ring)
    have h122 : evalInt env M₀ t122 = some (34 * z42 + 8 * z42) := add8 t121 (34 * z42) (by rw [h121]; congr 1; ring)
    have h44 : evalInt env M₀ (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) t122 t42) t42) =
        some (44 * z42) := by
      have h := evalInt_zadd (evalInt_zadd h122 ht42) ht42
      rw [h]; congr 1; ring
    have hsel := evalInt_selp ht39 h44 (evalInt_const _ _ 0)
    dsimp only [t123]; rw [hsel, Option.some.injEq]
    by_cases hn1 : 1 ≤ n
    · simp only [hn1, ↓reduceIte, hz42_eq hn1]; push_cast; ring
    · have hn0 : n = 0 := by omega
      simp [hn0]
  exact ⟨ht39, ht4, fun h => by rw [ht42, hz42_eq h], fun h => by rw [ht7, hz7_eq h],
    ht110, ht112, ht113, ht114, ht115, ht116, h2n, ht123⟩

theorem eval_iter_terms {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {k : Nat}
    (hk : k < 2 ^ 31) :
    let e := iterListEnv env [(0, k)]
    evalInt e M₀ t12 = some (if k % 2 = 1 then 1 else 0) ∧
    evalInt e M₀ t15 = some (if k % 2 = 0 then 1 else 0) ∧
    evalInt e M₀ t14 = some (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0) ∧
    evalInt e M₀ t18 = some (if k % 2 = 1 then 1 else 0) ∧
    evalInt e M₀ t21 = some (if k % 2 = 0 then 1 else 0) ∧
    evalInt e M₀ t20 = some ((k / 2 + 1 : Nat) : ℤ) ∧
    evalInt e M₀ t22 = some (((k + 1) / 2 : Nat) : ℤ) ∧
    evalInt e M₀ t19 = some ((k / 2 : Nat) : ℤ) ∧
    evalInt e M₀ t29 = some (if k % 2 = 1 then 1 else 0) ∧
    evalInt e M₀ t30 = some (if k % 2 = 0 then 1 else 0) ∧
    evalInt e M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t32 (.const 32)) = some (if k % 2 = 1 then 1 else 0) ∧
    evalInt e M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t32 (.const 40)) = some (if k % 2 = 0 then 1 else 0) ∧
    evalInt e M₀ t35 = some (if k % 2 = 1 then 1 else 0) ∧
    evalInt e M₀ t36 = some (if k % 2 = 0 then 1 else 0) ∧
    evalInt e M₀ t47 = some (if k % 2 = 0 then 1 else 0) ∧
    evalInt e M₀ t49 = some (if k % 2 = 1 then 1 else 0) ∧
    evalInt e M₀ t48 = some (((k % 4) / 2 : Nat) : ℤ) ∧
    evalInt e M₀ t66 = some (if k % 2 = 0 then 1 else 0) ∧
    evalInt e M₀ t67 = some (if k % 2 = 1 then 1 else 0) ∧
    evalInt e M₀ t96 = some (if k % 2 = 0 then 1 else 0) ∧
    evalInt e M₀ t97 = some (if k % 2 = 1 then 1 else 0) ∧
    evalInt e M₀ t107 = some (if k % 2 = 0 then 1 else 0) ∧
    evalInt e M₀ t108 = some (if k % 2 = 1 then 1 else 0) := by
  intro e
  have hvk : evalInt e M₀ (.var (.iter 0)) = some (k : ℤ) := by
    simp [evalInt, SymTerm.evalVal, e, iterListEnv]
  have hk32 : (k : ℤ) % 2 ^ 32 = (k : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  have ht9 : evalInt e M₀ t9 = some ((k % 2 : Nat) : ℤ) :=
    evalInt_ibin hvk (evalInt_const _ _ _) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte,
        false_and, or_false, show (2 : ℤ) ≠ 0 by decide, Option.map_some, Option.some.injEq]
      have : ((k : ℤ).tmod 2) = ((k % 2 : Nat) : ℤ) := by
        rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact_mod_cast rfl
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht13 : evalInt e M₀ t13 = some ((k % 4 : Nat) : ℤ) :=
    evalInt_ibin hvk (evalInt_const _ _ _) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte,
        false_and, or_false, show (4 : ℤ) ≠ 0 by decide, Option.map_some, Option.some.injEq]
      have : ((k : ℤ).tmod 4) = ((k % 4 : Nat) : ℤ) := by
        rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact_mod_cast rfl
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)])
  have hmod2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hmod4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have ht10 : evalInt e M₀ t10 = some (if k % 2 = 0 then 8 else 0) := by
    have hadd : evalInt e M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) (.const 1) t9) = some (((1 + k % 2 : Nat) : ℤ)) :=
      evalInt_ibin (evalInt_const _ _ _) ht9 (by
        rcases hmod2 with h | h <;> simp [h] <;> decide)
    have hrem : evalInt e M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.u, .w32⟩) (.const 1) t9) (.const 2)) =
        some (if k % 2 = 0 then 1 else 0) :=
      evalInt_ibin hadd (evalInt_const _ _ _) (by
        rcases hmod2 with h | h <;> simp [h] <;> decide)
    exact evalInt_shl hrem (evalInt_const _ _ _) (by
      rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht14 : evalInt e M₀ t14 = some (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0) := by
    have hadd : evalInt e M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) (.const 1) t13) = some (((1 + k % 4 : Nat) : ℤ)) :=
      evalInt_ibin (evalInt_const _ _ _) ht13 (by
        rcases hmod4 with h | h | h | h <;> simp [h] <;> decide)
    have hrem : evalInt e M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩)
        (.app2 (.ibin .add ⟨.u, .w32⟩) (.const 1) t13) (.const 4)) =
        some ((((1 + k % 4) % 4 : Nat) : ℤ)) :=
      evalInt_ibin hadd (evalInt_const _ _ _) (by
        rcases hmod4 with h | h | h | h <;> simp [h] <;> decide)
    have hdiv : evalInt e M₀ (.app2 (.ibin .div ⟨.u, .w32⟩)
        (.app2 (.ibin .rem ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.u, .w32⟩) (.const 1) t13) (.const 4)) (.const 2)) =
        some (((((1 + k % 4) % 4) / 2 : Nat) : ℤ)) :=
      evalInt_ibin hrem (evalInt_const _ _ _) (by
        rcases hmod4 with h | h | h | h <;> simp [h] <;> decide)
    have hand : evalInt e M₀ (.app2 (.ibin .and ⟨.b, .w32⟩)
        (.app2 (.ibin .div ⟨.u, .w32⟩) (.app2 (.ibin .rem ⟨.u, .w32⟩)
          (.app2 (.ibin .add ⟨.u, .w32⟩) (.const 1) t13) (.const 4)) (.const 2)) (.const 1)) =
        some (((((1 + k % 4) % 4) / 2 : Nat) : ℤ)) :=
      evalInt_ibin hdiv (evalInt_const _ _ _) (by
        rcases hmod4 with h | h | h | h <;> simp [h] <;> decide)
    exact evalInt_ibin (evalInt_const _ _ _) hand (by
      rcases hmod4 with h | h | h | h <;> simp [h] <;> decide)
  have ht11 : evalInt e M₀ t11 = some (if k % 2 = 0 then 24 else 16) :=
    evalInt_ibin ht10 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht12 : evalInt e M₀ t12 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht11 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht15 : evalInt e M₀ t15 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht11 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht18 : evalInt e M₀ t18 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht10 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht21 : evalInt e M₀ t21 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht10 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht19 : evalInt e M₀ t19 = some ((k / 2 : Nat) : ℤ) := by
    dsimp only [t19]; rw [evalInt_zediv hvk (evalInt_const _ _ 2)]; rfl
  have ht20 : evalInt e M₀ t20 = some ((k / 2 + 1 : Nat) : ℤ) := by
    dsimp only [t20]; rw [evalInt_zadd ht19 (evalInt_const _ _ 1)]; congr 1
  have ht22 : evalInt e M₀ t22 = some (((k + 1) / 2 : Nat) : ℤ) := by
    have hrem : evalInt e M₀ (.app2 (.zbin .emod .int) (.var (.iter 0)) (.const 2)) = some ((k % 2 : Nat) : ℤ) := by
      rw [evalInt_zemod hvk (evalInt_const _ _ 2)]; rfl
    have hlt : evalInt e M₀ (.app2 (.setp .lt ⟨.s, .w64⟩) (.const 0)
        (.app2 (.zbin .emod .int) (.var (.iter 0)) (.const 2))) = some (if k % 2 = 1 then 1 else 0) :=
      evalInt_setp (evalInt_const _ _ _) hrem (by rcases hmod2 with h | h <;> simp [h] <;> decide)
    have hadd := evalInt_zadd ht19 hlt
    change evalInt e M₀ (.app2 (.zbin .add .int) t19 _) = _
    rw [hadd, Option.some.injEq]
    rcases hmod2 with h | h <;> simp [h] <;> omega
  have ht28 : evalInt e M₀ t28 = some (if k % 2 = 0 then 56 else 48) :=
    evalInt_ibin ht10 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht29 : evalInt e M₀ t29 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht28 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht30 : evalInt e M₀ t30 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht28 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht32 : evalInt e M₀ t32 = some (if k % 2 = 0 then 40 else 32) :=
    evalInt_ibin ht10 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht32_32 : evalInt e M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t32 (.const 32)) = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht32 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht32_40 : evalInt e M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t32 (.const 40)) = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht32 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht34 : evalInt e M₀ t34 = some (if k % 2 = 0 then 40 else 32) :=
    evalInt_ibin ht10 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht35 : evalInt e M₀ t35 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht34 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht36 : evalInt e M₀ t36 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht34 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht46 : evalInt e M₀ t46 = some (if k % 2 = 0 then 0 else 8) := by
    have hrem : evalInt e M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t9 (.const 2)) = some (if k % 2 = 0 then 0 else 1) :=
      evalInt_ibin ht9 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
    exact evalInt_shl hrem (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht47 : evalInt e M₀ t47 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht46 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht49 : evalInt e M₀ t49 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht46 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht48 : evalInt e M₀ t48 = some (((k % 4) / 2 : Nat) : ℤ) := by
    have hrem : evalInt e M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t13 (.const 4)) = some ((k % 4 : Nat) : ℤ) :=
      evalInt_ibin ht13 (evalInt_const _ _ _) (by rcases hmod4 with h | h | h | h <;> simp [h] <;> decide)
    have hdiv : evalInt e M₀ (.app2 (.ibin .div ⟨.u, .w32⟩)
        (.app2 (.ibin .rem ⟨.u, .w32⟩) t13 (.const 4)) (.const 2)) = some (((k % 4) / 2 : Nat) : ℤ) :=
      evalInt_ibin hrem (evalInt_const _ _ _) (by rcases hmod4 with h | h | h | h <;> simp [h] <;> decide)
    exact evalInt_ibin hdiv (evalInt_const _ _ _) (by rcases hmod4 with h | h | h | h <;> simp [h] <;> decide)
  have ht65 : evalInt e M₀ t65 = some (if k % 2 = 0 then 32 else 40) :=
    evalInt_ibin ht46 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht66 : evalInt e M₀ t66 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht65 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht67 : evalInt e M₀ t67 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht65 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht95 : evalInt e M₀ t95 = some (if k % 2 = 0 then 48 else 56) :=
    evalInt_ibin ht46 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht96 : evalInt e M₀ t96 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht95 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht97 : evalInt e M₀ t97 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht95 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht106 : evalInt e M₀ t106 = some (if k % 2 = 0 then 16 else 24) :=
    evalInt_ibin ht46 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht107 : evalInt e M₀ t107 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht106 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  have ht108 : evalInt e M₀ t108 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht106 (evalInt_const _ _ _) (by rcases hmod2 with h | h <;> simp [h] <;> decide)
  exact ⟨ht12, ht15, ht14, ht18, ht21, ht20, ht22, ht19, ht29, ht30,
    ht32_32, ht32_40, ht35, ht36, ht47, ht49, ht48, ht66, ht67, ht96, ht97, ht107, ht108⟩

/-! ## 2. Canonical Closed-Form Programs, `evalItemsDyn` Evaluation & Acyclicity Ranks -/

abbrev RankedAct := SyncAct × ℤ × Nat

def stripRank (xs : List RankedAct) : List (SyncAct × ℤ) :=
  xs.map fun p => (p.1, p.2.1)

private theorem stripRank_nil : stripRank [] = [] := rfl
private theorem stripRank_cons (p : RankedAct) (xs : List RankedAct) :
    stripRank (p :: xs) = (p.1, p.2.1) :: stripRank xs := rfl
private theorem stripRank_append (xs ys : List RankedAct) :
    stripRank (xs ++ ys) = stripRank xs ++ stripRank ys := by
  simp [stripRank]
private theorem stripRank_flatMap {α : Type} (l : List α) (f : α → List RankedAct) :
    stripRank (l.flatMap f) = l.flatMap (fun x => stripRank (f x)) := by
  simp [stripRank, List.map_flatMap]

/-- Chronological base rank for Q-block `q` (stride 2000). -/
def qBase (q : Nat) : Nat := 2000 * (q + 1)

/-- Consumer slot rank inside Q-block `q` (stride 4). -/
def cSlot (q slot : Nat) : Nat := qBase q + 500 + 4 * slot

def symPair (o : Nat) (r : ℤ) (mid : Nat) : List RankedAct :=
  [(.contrib o 1, r, mid - 2), (.waitRound o, r, mid + 2)]

def commonPrefix (w : Nat) : List RankedAct :=
  symPair (warpObjId w 0) 0 100 ++
  symPair (warpObjId w 0) 1 120 ++
  symPair (warpObjId w 0) 2 140

def optL {α : Type} (b : Bool) (xs : List α) : List α :=
  if b then xs else []

def prodPrologue (isLead : Bool) : List RankedAct :=
  List.flatten [
    commonPrefix 0,
    symPair (warpObjId 0 1) 0 200,
    symPair (warpObjId 0 1) 1 220,
    symPair (warpObjId 0 1) 2 240,
    symPair (warpObjId 0 1) 3 260,
    symPair (barObjId 0) 0 500,
    [(.waitParity (mbarObjId 16) 1, -1, qBase 0 + 10)],
    symPair (warpObjId 0 1) 4 (qBase 0 + 20),
    optL isLead [(.contrib (mbarObjId 0) 1, 0, qBase 0 + 30)],
    symPair (warpObjId 0 1) 5 (qBase 0 + 40),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 0)) 1, 0, qBase 0 + 50)],
    symPair (warpObjId 0 1) 6 (qBase 0 + 60),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 1)) 1, 0, qBase 0 + 70)],
    symPair (warpObjId 0 1) 7 (qBase 0 + 80),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 2)) 1, 0, qBase 0 + 90)],
    symPair (warpObjId 0 1) 8 (qBase 0 + 100),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 3)) 1, 0, qBase 0 + 110)],
    symPair (warpObjId 0 1) 9 (qBase 0 + 120),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 4)) 1, 0, qBase 0 + 130)],
    [(.waitParity (mbarObjId 48) 1, -1, qBase 0 + 210)],
    symPair (warpObjId 0 1) 10 (qBase 0 + 220),
    optL isLead [(.contrib (mbarObjId 32) 1, 0, qBase 0 + 230)],
    symPair (warpObjId 0 1) 11 (qBase 0 + 240),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 5)) 1, 0, qBase 0 + 250)],
    symPair (warpObjId 0 1) 12 (qBase 0 + 260),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 6)) 1, 0, qBase 0 + 270)],
    symPair (warpObjId 0 1) 13 (qBase 0 + 280),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 7)) 1, 0, qBase 0 + 290)],
    symPair (warpObjId 0 1) 14 (qBase 0 + 300),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 8)) 1, 0, qBase 0 + 310)],
    symPair (warpObjId 0 1) 15 (qBase 0 + 320),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 9)) 1, 0, qBase 0 + 330)]
  ]

def prodIter (isLead : Bool) (k : Nat) : List RankedAct :=
  let q := k + 1
  let p : Nat := if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0
  let ph : ℤ := if k % 2 = 1 then (k / 2 : ℤ) else ((k / 2 : ℤ) - 1)
  let bEmptyQ := if k % 2 = 1 then 16 else 24
  let bFullQ := if k % 2 = 1 then 0 else 8
  let bEmptyO := if k % 2 = 1 then 48 else 56
  let bFullO := if k % 2 = 1 then 32 else 40
  let rFull : ℤ := if k % 2 = 1 then ((k / 2 + 1 : Nat) : ℤ) else ((k / 2 : Nat) : ℤ)
  List.flatten [
    [(.waitParity (mbarObjId bEmptyQ) p, ph, qBase q + 10)],
    symPair (warpObjId 0 1) (16 + 8 * k + 0 : Nat) (qBase q + 20),
    optL isLead [(.contrib (mbarObjId bFullQ) 1, rFull, qBase q + 30)],
    symPair (warpObjId 0 1) (16 + 8 * k + 1 : Nat) (qBase q + 40),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + 0))) 1, 0, qBase q + 50)],
    symPair (warpObjId 0 1) (16 + 8 * k + 2 : Nat) (qBase q + 60),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + 1))) 1, 0, qBase q + 70)],
    symPair (warpObjId 0 1) (16 + 8 * k + 3 : Nat) (qBase q + 80),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + 2))) 1, 0, qBase q + 90)],
    [(.waitParity (mbarObjId bEmptyO) p, ph, qBase q + 210)],
    symPair (warpObjId 0 1) (16 + 8 * k + 4 : Nat) (qBase q + 220),
    optL isLead [(.contrib (mbarObjId bFullO) 1, rFull, qBase q + 230)],
    symPair (warpObjId 0 1) (16 + 8 * k + 5 : Nat) (qBase q + 240),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + 3))) 1, 0, qBase q + 250)],
    symPair (warpObjId 0 1) (16 + 8 * k + 6 : Nat) (qBase q + 260),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + 4))) 1, 0, qBase q + 270)],
    symPair (warpObjId 0 1) (16 + 8 * k + 7 : Nat) (qBase q + 280),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + 5))) 1, 0, qBase q + 290)]
  ]

def prodProg (isLead : Bool) (n : Nat) : List RankedAct :=
  prodPrologue isLead ++ if 2 ≤ n then (List.range (n - 1)).flatMap (prodIter isLead) else []

def g2Iter (q : Nat) : List RankedAct :=
  [(.contrib (barObjId 9) 1, (q : ℤ), qBase q + 410),
   (.contrib (barObjId 10) 1, (q : ℤ), qBase q + 420)] ++
  symPair (barObjId 6) (q : ℤ) (qBase q + 1500) ++
  symPair (warpObjId 1 1) ((2 * q : Nat) : ℤ) (qBase q + 1520) ++
  symPair (barObjId 7) (q : ℤ) (qBase q + 1600) ++
  symPair (warpObjId 1 1) ((2 * q + 1 : Nat) : ℤ) (qBase q + 1620)

def g2Prog (n : Nat) : List RankedAct :=
  commonPrefix 1 ++ symPair (barObjId 0) 0 500 ++ (List.range n).flatMap g2Iter

def g3Prog (w : Nat) : List RankedAct :=
  commonPrefix w ++ symPair (barObjId 0) 0 500

def wgBatchActs (w wg q slot0 wOff gOff m : Nat) : List RankedAct :=
  (List.range m).flatMap (fun u =>
    symPair (warpObjId w 2) ((wOff + u : Nat) : ℤ) (cSlot q (slot0 + 3 * u) + 2) ++
    [(.contrib (wgObjId wg (gOff + u)) 1, 0, cSlot q (slot0 + 3 * u + 2))]) ++
  symPair (warpObjId w 2) ((wOff + m : Nat) : ℤ) (cSlot q (slot0 + 3 * m) + 2)

def consIter (w wg : Nat) (isLead : Bool) (q : Nat) : List RankedAct :=
  let bFullQ := if q % 2 = 0 then 0 else 8
  let bFullO := if q % 2 = 0 then 32 else 40
  let bEmptyO := if q % 2 = 0 then 48 else 56
  let bEmptyQ := if q % 2 = 0 then 16 else 24
  let par := (q % 4) / 2
  let r := ((q / 2 : Nat) : ℤ)
  let barW := if wg = 1 then 9 else 10
  let barA := if wg = 1 then 6 else 7
  List.flatten [
    [(.waitParity (mbarObjId bFullQ) par, r, cSlot q 0)],
    wgBatchActs w wg q 1 (44 * q) (34 * q) 8,
    [(.waitParity (mbarObjId bFullO) par, r, cSlot q 27)],
    wgBatchActs w wg q 28 (44 * q + 9) (34 * q + 8) 8,
    [(.waitParity (wgObjId wg (34 * q + 7)) 0, 0, cSlot q 54)],
    symPair (warpObjId w 2) ((44 * q + 18 : Nat) : ℤ) (cSlot q 55 + 2),
    [(.waitParity (wgObjId wg (34 * q + 15)) 0, 0, cSlot q 57)],
    symPair (warpObjId w 2) ((44 * q + 19 : Nat) : ℤ) (cSlot q 58 + 2),
    wgBatchActs w wg q 60 (44 * q + 20) (34 * q + 16) 5,
    symPair (barObjId 5) (q : ℤ) (cSlot q 77 + 2),
    wgBatchActs w wg q 79 (44 * q + 26) (34 * q + 21) 8,
    [(.waitParity (wgObjId wg (34 * q + 20)) 0, 0, cSlot q 105)],
    symPair (warpObjId w 2) ((44 * q + 35 : Nat) : ℤ) (cSlot q 106 + 2),
    optL isLead [(.contrib (mbarObjId bEmptyO) 1, r, cSlot q 108)],
    wgBatchActs w wg q 109 (44 * q + 36) (34 * q + 29) 5,
    [(.waitParity (wgObjId wg (34 * q + 28)) 0, 0, cSlot q 126)],
    symPair (warpObjId w 2) ((44 * q + 42 : Nat) : ℤ) (cSlot q 127 + 2),
    symPair (barObjId barW) (q : ℤ) (cSlot q 129 + 2),
    [(.contrib (barObjId barA) 1, (q : ℤ), cSlot q 131),
     (.waitParity (wgObjId wg (34 * q + 33)) 0, 0, cSlot q 132)],
    symPair (warpObjId w 2) ((44 * q + 43 : Nat) : ℤ) (cSlot q 133 + 2),
    optL isLead [(.contrib (mbarObjId bEmptyQ) 1, r, cSlot q 135)]
  ]

def consEpilogue (n : Nat) : List RankedAct :=
  symPair (barObjId 1) 0 (2000 * (n + 2) + 10) ++
  symPair (barObjId 1) 1 (2000 * (n + 2) + 30) ++
  symPair (barObjId 1) 2 (2000 * (n + 2) + 50) ++
  symPair (barObjId 1) 3 (2000 * (n + 2) + 70)

def consProg (w wg : Nat) (isLead : Bool) (n : Nat) : List RankedAct :=
  commonPrefix w ++
  symPair (barObjId 0) 0 500 ++
  symPair (warpObjId w 0) 3 600 ++
  (List.range n).flatMap (consIter w wg isLead) ++
  consEpilogue n

def copyProg (c : Nat) : List RankedAct :=
  if c < 5 then
    let bytes := if c < 2 then 16384 else if c < 4 then 10240 else 320
    [(.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, qBase 0 + 50 + 20 * c + 4),
     (.contrib (mbarObjId 0) bytes, 0, qBase 0 + 170 + c)]
  else if c < 10 then
    let j := c - 5
    let bytes := if j < 2 then 16384 else if j < 4 then 10240 else 320
    [(.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, qBase 0 + 250 + 20 * j + 4),
     (.contrib (mbarObjId 32) bytes, 0, qBase 0 + 370 + j)]
  else
    let k := (c - 10) / 6
    let j := (c - 10) % 6
    let q := k + 1
    let rFull : ℤ := if k % 2 = 1 then ((k / 2 + 1 : Nat) : ℤ) else ((k / 2 : Nat) : ℤ)
    if j < 3 then
      let bFullQ := if k % 2 = 1 then 0 else 8
      let bytes := if j < 2 then 10240 else 320
      [(.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, qBase q + 50 + 20 * j + 4),
       (.contrib (mbarObjId bFullQ) bytes, rFull, qBase q + 170 + j)]
    else
      let j' := j - 3
      let bFullO := if k % 2 = 1 then 32 else 40
      let bytes := if j' < 2 then 10240 else 320
      [(.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, qBase q + 250 + 20 * j' + 4),
       (.contrib (mbarObjId bFullO) bytes, rFull, qBase q + 370 + j')]

def numCopies (n : Nat) : Nat := 10 + 6 * (n - 1)

def threadProg (n t : Nat) : List RankedAct :=
  if t = 0 then prodProg true n
  else if t < 32 then prodProg false n
  else if t < 64 then g2Prog n
  else if t < 128 then g3Prog (t / 32)
  else if t < 256 then consProg (t / 32) 1 (t % 32 == 0) n
  else if t < 384 then consProg (t / 32) 2 (t % 32 == 0) n
  else copyProg (t - 384)

/-- Object-phase midpoint rank for `SyncModel.noCircularWait_of_objRank`. -/
private def objRank (n : Nat) (o : Nat) (r : ℤ) : Nat :=
  if o == barObjId 0 then 500
  else if o == barObjId 1 then 2000 * (n + 2) + 20 * r.toNat + 10
  else if o == barObjId 5 then cSlot r.toNat 77 + 2
  else if o == barObjId 9 then cSlot r.toNat 129 + 2
  else if o == barObjId 10 then cSlot r.toNat 129 + 2
  else if o == barObjId 6 then qBase r.toNat + 1500
  else if o == barObjId 7 then qBase r.toNat + 1600
  else if o == mbarObjId 0 then qBase (2 * r.toNat) + 190
  else if o == mbarObjId 8 then qBase (2 * r.toNat + 1) + 190
  else if o == mbarObjId 32 then qBase (2 * r.toNat) + 390
  else if o == mbarObjId 40 then qBase (2 * r.toNat + 1) + 390
  else if o == mbarObjId 16 then if r < 0 then 0 else cSlot (2 * r.toNat) 135 + 2
  else if o == mbarObjId 24 then if r < 0 then 0 else cSlot (2 * r.toNat + 1) 135 + 2
  else if o == mbarObjId 48 then if r < 0 then 0 else cSlot (2 * r.toNat) 108 + 2
  else if o == mbarObjId 56 then if r < 0 then 0 else cSlot (2 * r.toNat + 1) 108 + 2
  else if o % 5 == 2 then
    let c := (o / 5).unpair.2
    if c < 5 then qBase 0 + 50 + 20 * c + 2
    else if c < 10 then qBase 0 + 250 + 20 * (c - 5) + 2
    else
      let k := (c - 10) / 6
      let j := (c - 10) % 6
      if j < 3 then qBase (k + 1) + 50 + 20 * j + 2
      else qBase (k + 1) + 250 + 20 * (j - 3) + 2
  else if o % 5 == 3 then
    let idx := (o / 5).unpair.2
    let q := idx / 34
    let u := idx % 34
    let slot :=
      if u < 8 then 1 + 3 * u + 2
      else if u < 16 then 28 + 3 * (u - 8) + 2
      else if u < 21 then 60 + 3 * (u - 16) + 2
      else if u < 29 then 79 + 3 * (u - 21) + 2
      else 109 + 3 * (u - 29) + 2
    cSlot q slot + 2
  else if o % 5 == 4 then
    let q' := o / 5
    let w := q' / 2 ^ 24
    let idx := q' % 2 ^ 24
    if idx == 0 then
      if r < 3 then 100 + 20 * r.toNat else 600
    else if idx == 1 then
      if w == 0 then
        let rn := r.toNat
        if rn < 4 then 200 + 20 * rn
        else if rn < 10 then qBase 0 + 20 + 20 * (rn - 4)
        else if rn < 16 then qBase 0 + 220 + 20 * (rn - 10)
        else
          let k := (rn - 16) / 8
          let u := (rn - 16) % 8
          if u < 4 then qBase (k + 1) + 20 + 20 * u
          else qBase (k + 1) + 220 + 20 * (u - 4)
      else
        let q := r.toNat / 2
        if r.toNat % 2 == 0 then qBase q + 1520 else qBase q + 1620
    else
      let q := r.toNat / 44
      let u := r.toNat % 44
      let slot :=
        if u < 8 then 1 + 3 * u
        else if u == 8 then 25
        else if u < 17 then 28 + 3 * (u - 9)
        else if u == 17 then 52
        else if u == 18 then 55
        else if u == 19 then 58
        else if u < 25 then 60 + 3 * (u - 20)
        else if u == 25 then 75
        else if u < 34 then 79 + 3 * (u - 26)
        else if u == 34 then 103
        else if u == 35 then 106
        else if u < 41 then 109 + 3 * (u - 36)
        else if u == 41 then 124
        else if u == 42 then 127
        else 133
      cSlot q slot + 2
  else 0

/-! ### `evalItemsDyn` Step & Loop Lemmas -/

private theorem lookup_updateAssoc_local {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (k k' : α) (v : β) (xs : List (α × β)) :
    (updateAssoc k v xs).lookup k' = if k' = k then some v else xs.lookup k' := by
  unfold updateAssoc
  by_cases h : k' = k
  · subst h; simp
  · have hbf : (k' == k) = false := beq_eq_false_iff_ne.mpr h
    simp only [List.lookup_cons, hbf, h, ↓reduceIte]
    induction xs with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨a, b⟩
      by_cases ha : a = k
      · subst ha; simp [List.lookup_cons, hbf, ih]
      · have hab : (!(a == k)) = true := by simp [beq_eq_false_iff_ne.mpr ha]
        simp [hab, List.lookup_cons, ih]

private theorem foldl_range_spec {α β : Type} {Inv : Nat → DynEvalState → Prop}
    {f : Nat → DynEvalState → List α × List β × DynEvalState}
    {act : Nat → List α} {cop : Nat → List β}
    {m : Nat} {st₀ : DynEvalState}
    (h0 : Inv 0 st₀)
    (hstep : ∀ k < m, ∀ st, Inv k st →
      ∃ st', f k st = (act k, cop k, st') ∧ Inv (k + 1) st') :
    ∃ st', (List.range m).foldl (init := ([], [], st₀)) (fun (aAcc, cAcc, stAcc) k =>
        let (bA, bC, stNext) := f k stAcc
        (aAcc ++ bA, cAcc ++ bC, stNext)) =
      ((List.range m).flatMap act, (List.range m).flatMap cop, st') ∧ Inv m st' := by
  induction m with
  | zero => exact ⟨st₀, rfl, h0⟩
  | succ m' ih =>
    obtain ⟨st1, hfold1, hinv1⟩ := ih (fun k hk st hst => hstep k (Nat.lt_succ_of_lt hk) st hst)
    obtain ⟨st2, hf2, hinv2⟩ := hstep m' (Nat.lt_succ_self m') st1 hinv1
    refine ⟨st2, ?_, hinv2⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold1]
    dsimp only
    rw [hf2]
    simp [List.flatMap_append]

private theorem find?_eight {α : Type} (p : α → Bool) (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    [a0, a1, a2, a3, a4, a5, a6, a7].find? p =
      if p a0 then some a0
      else if p a1 then some a1
      else if p a2 then some a2
      else if p a3 then some a3
      else if p a4 then some a4
      else if p a5 then some a5
      else if p a6 then some a6
      else if p a7 then some a7
      else none := by
  simp only [List.find?_cons, List.find?_nil]
  cases p a0 <;> cases p a1 <;> cases p a2 <;> cases p a3 <;>
    cases p a4 <;> cases p a5 <;> cases p a6 <;> cases p a7 <;> rfl

private def grpThreadsList : List (List Nat) :=
  [ [0],
    (List.range 31).map (· + 1),
    (List.range 32).map (· + 32),
    (List.range 64).map (· + 64),
    [128, 160, 192, 224],
    ((List.range 128).map (· + 128)).filter (· % 32 != 0),
    [256, 288, 320, 352],
    ((List.range 128).map (· + 256)).filter (· % 32 != 0) ]

private theorem summary_groups_len : summary.groups.length = 8 := rfl

private theorem grpThreadsList_len : grpThreadsList.length = 8 := rfl

private theorem grpThreads_eq (i : Fin 8) :
    (summary.groups[i.1]'(by rw [summary_groups_len]; exact i.2)).threads =
      grpThreadsList[i.1]'(by rw [grpThreadsList_len]; exact i.2) := by
  fin_cases i <;> rfl

private theorem summary_groups_eq :
    summary.groups =
      [summary.groups[0], summary.groups[1], summary.groups[2], summary.groups[3],
       summary.groups[4], summary.groups[5], summary.groups[6], summary.groups[7]] := by
  apply List.ext_getElem
  · rfl
  · intro i hi _
    have hi8 : i < 8 := by rw [summary_groups_len] at hi; exact hi
    match i, hi8 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem contains_range_add (m a t : Nat) :
    ((List.range m).map (· + a)).contains t = decide (a ≤ t ∧ t < a + m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_eq_mem, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨t - a, by omega, by omega⟩

private theorem contains_range_add_filter (m a t : Nat) :
    (((List.range m).map (· + a)).filter (· % 32 != 0)).contains t =
      decide (a ≤ t ∧ t < a + m ∧ t % 32 ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_eq_mem, List.mem_filter, List.mem_map, List.mem_range,
    bne_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hmod⟩; omega
  · intro ⟨h1, h2, hmod⟩; exact ⟨⟨t - a, by omega, by omega⟩, hmod⟩

private theorem find_group_idx (t : Nat) (ht : t < 384) :
    summary.groups.find? (fun g => g.threads.contains t) =
      if t = 0 then summary.groups[0]?
      else if t < 32 then summary.groups[1]?
      else if t < 64 then summary.groups[2]?
      else if t < 128 then summary.groups[3]?
      else if t < 256 then
        if t % 32 = 0 then summary.groups[4]? else summary.groups[5]?
      else
        if t % 32 = 0 then summary.groups[6]? else summary.groups[7]? := by
  conv_lhs => rw [summary_groups_eq, find?_eight]
  have hc : ∀ i : Fin 8, (summary.groups[i.1]'(by rw [summary_groups_len]; exact i.2)).threads.contains t =
      (grpThreadsList[i.1]'(by rw [grpThreadsList_len]; exact i.2)).contains t := fun i => by rw [grpThreads_eq i]
  simp only [hc ⟨0, by decide⟩, hc ⟨1, by decide⟩, hc ⟨2, by decide⟩, hc ⟨3, by decide⟩,
    hc ⟨4, by decide⟩, hc ⟨5, by decide⟩, hc ⟨6, by decide⟩, hc ⟨7, by decide⟩]
  have h0 : (grpThreadsList[0]'(by rw [grpThreadsList_len]; decide)).contains t = decide (t = 0) := by
    apply Bool.eq_iff_iff.mpr; simp [grpThreadsList]
  have h1 : (grpThreadsList[1]'(by rw [grpThreadsList_len]; decide)).contains t = decide (1 ≤ t ∧ t < 32) :=
    contains_range_add 31 1 t
  have h2 : (grpThreadsList[2]'(by rw [grpThreadsList_len]; decide)).contains t = decide (32 ≤ t ∧ t < 64) :=
    contains_range_add 32 32 t
  have h3 : (grpThreadsList[3]'(by rw [grpThreadsList_len]; decide)).contains t = decide (64 ≤ t ∧ t < 128) :=
    contains_range_add 64 64 t
  have h4 : (grpThreadsList[4]'(by rw [grpThreadsList_len]; decide)).contains t = decide (128 ≤ t ∧ t < 256 ∧ t % 32 = 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [grpThreadsList, List.getElem_cons_succ, List.getElem_cons_zero,
      List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]; omega
  have h5 : (grpThreadsList[5]'(by rw [grpThreadsList_len]; decide)).contains t = decide (128 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0) :=
    contains_range_add_filter 128 128 t
  have h6 : (grpThreadsList[6]'(by rw [grpThreadsList_len]; decide)).contains t = decide (256 ≤ t ∧ t < 384 ∧ t % 32 = 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [grpThreadsList, List.getElem_cons_succ, List.getElem_cons_zero,
      List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]; omega
  have h7 : (grpThreadsList[7]'(by rw [grpThreadsList_len]; decide)).contains t = decide (256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0) :=
    contains_range_add_filter 128 256 t
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  by_cases c0 : t = 0
  · simp [c0]
  · by_cases c1 : t < 32
    · simp [c0, c1, show 1 ≤ t by omega]
    · by_cases c2 : t < 64
      · simp [c0, c1, c2, show 32 ≤ t by omega]
      · by_cases c3 : t < 128
        · simp [c0, c1, c2, c3, show 64 ≤ t by omega]
        · by_cases c4 : t < 256
          · by_cases cm : t % 32 = 0
            · simp [c0, c1, c2, c3, c4, cm, show 128 ≤ t by omega]
            · simp [c0, c1, c2, c3, c4, cm, show 128 ≤ t by omega]
          · by_cases cm : t % 32 = 0
            · simp [c0, c1, c2, c3, c4, cm, ht, show 256 ≤ t by omega]
            · simp [c0, c1, c2, c3, c4, cm, ht, show 256 ≤ t by omega]

/-! ### Stripped `SimpleOp` / `SimpleItem` Evaluator (non-WF structural recursion, O(1) kernel matching) -/

private inductive SimpleOp where
  | warp (idx : Nat)
  | barSync (id : Nat) (num : SymTerm)
  | barArrive (id : Nat) (num : SymTerm)
  | mbarWait (b : Nat) (guard par : SymTerm)
  | mbarArrive (b : Nat) (guard num : SymTerm)
  | tmaLoad (b : Nat) (guard bt num : SymTerm)
  | wgIssue (wg : Nat)
  | wgCommit (wg : Nat)
  | wgWait (wg keep : Nat)
  | other

private inductive SimpleItem where
  | op (o : SimpleOp)
  | loop0 (guard trips : SymTerm) (body : List SimpleOp)
  | other

private def isConst1 : SymTerm → Bool
  | .const 1 => true
  | _ => false

private def toSimpleOp : SyncItemSummary → SimpleOp
  | .op _ _ guard (.warpSyncNum idx _) _ => if isConst1 guard then .warp idx else .other
  | .op _ _ guard (.barSyncNum id _) num => if isConst1 guard then .barSync id num else .other
  | .op _ _ guard (.barArrive id _) num => if isConst1 guard then .barArrive id num else .other
  | .op _ _ guard (.mbarWaitParity b par) _ => .mbarWait b guard par
  | .op _ _ guard (.mbarArrive b c _ _) num => if isConst1 c then .mbarArrive b guard num else .other
  | .op _ _ guard (.tmaLoad b bt) num => .tmaLoad b guard bt num
  | .op _ _ guard (.wgIssue wg) _ => if isConst1 guard then .wgIssue wg else .other
  | .op _ _ guard (.wgCommit wg) _ => if isConst1 guard then .wgCommit wg else .other
  | .op _ _ guard (.wgWait wg keep) _ => if isConst1 guard then .wgWait wg keep else .other
  | _ => .other

private def toSimple : SyncItemSummary → SimpleItem
  | .loop 0 _ _ guard trips _ body => .loop0 guard trips (body.map toSimpleOp)
  | item => .op (toSimpleOp item)

private def simpleOpOk : SimpleOp → Bool
  | .other => false
  | _ => true

private def simpleItemOk : SimpleItem → Bool
  | .op o => simpleOpOk o
  | .loop0 _ _ body => body.all simpleOpOk
  | .other => false

private noncomputable def evalSimpleOp (tid : Nat) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (iters : List (Nat × Nat)) (st : DynEvalState) (o : SimpleOp) :
    List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) × DynEvalState :=
  let envI := iterListEnv env iters
  match o with
  | .warp idx =>
    let oId := warpObjId (tid / 32) idx
    let r := (st.symCnts.lookup oId).getD 0
    ([(.contrib oId 1, (r : ℤ)), (.waitRound oId, (r : ℤ))], [],
     { st with symCnts := updateAssoc oId (r + 1) st.symCnts })
  | .barSync id num =>
    let oId := barObjId id
    let nVal := (evalInt envI M₀ num).getD 0
    ([(.contrib oId 1, nVal), (.waitRound oId, nVal)], [], st)
  | .barArrive id num =>
    let nVal := (evalInt envI M₀ num).getD 0
    ([(.contrib (barObjId id) 1, nVal)], [], st)
  | .mbarWait b guard par =>
    if evalInt envI M₀ guard != some 1 then ([], [], st)
    else
      let p := (((evalInt envI M₀ par).getD 0) % 2).toNat
      let prev := (st.mbarWaitLast.lookup b).getD (-1)
      let ph : ℤ := if (p : ℤ) == prev % 2 then prev else prev + 1
      ([(.waitParity (mbarObjId b) p, ph)], [],
       { st with mbarWaitLast := updateAssoc b ph st.mbarWaitLast })
  | .mbarArrive b guard num =>
    if evalInt envI M₀ guard != some 1 then ([], [], st)
    else
      let nVal := (evalInt envI M₀ num).getD 0
      ([(.contrib (mbarObjId b) 1, nVal)], [], st)
  | .tmaLoad b guard bt num =>
    if evalInt envI M₀ guard != some 1 then ([], [], st)
    else
      let cidObj := copyObjId (Nat.pair tid st.copySeq)
      let bytes := max 1 ((evalInt envI M₀ bt).getD 1).toNat
      let nVal := (evalInt envI M₀ num).getD 0
      ([(.contrib cidObj 1, 0)],
       [[(.waitParity cidObj 0, 0), (.contrib (mbarObjId b) bytes, nVal)]],
       { st with copySeq := st.copySeq + 1 })
  | .wgIssue wg =>
    let r := (st.wgIssued.lookup wg).getD 0
    ([(.contrib (wgObjId wg r) 1, 0)], [],
     { st with wgIssued := updateAssoc wg (r + 1) st.wgIssued })
  | .wgCommit wg =>
    let r := (st.wgIssued.lookup wg).getD 0
    let cs := (st.wgCommits.lookup wg).getD []
    ([], [], { st with wgCommits := updateAssoc wg (r :: cs) st.wgCommits })
  | .wgWait wg keep =>
    let cs := (st.wgCommits.lookup wg).getD []
    match cs[keep]? with
    | some m =>
      if m > 0 then ([(.waitParity (wgObjId wg (m - 1)) 0, 0)], [], st) else ([], [], st)
    | none => ([], [], st)
  | .other => ([], [], st)

private noncomputable def evalSimpleOps (tid : Nat) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (iters : List (Nat × Nat)) : DynEvalState → List SimpleOp →
    List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) × DynEvalState
  | st, [] => ([], [], st)
  | st, o :: rest =>
    let (curA, curC, st1) := evalSimpleOp tid env M₀ iters st o
    let (rA, rC, st2) := evalSimpleOps tid env M₀ iters st1 rest
    (curA ++ rA, curC ++ rC, st2)

private noncomputable def evalSimpleOne (tid : Nat) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (iters : List (Nat × Nat)) (st : DynEvalState) (item : SimpleItem) :
    List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) × DynEvalState :=
  match item with
  | .op o => evalSimpleOp tid env M₀ iters st o
  | .loop0 guard trips body =>
    let envI := iterListEnv env iters
    if evalInt envI M₀ guard != some 1 then ([], [], st)
    else
      let nTrips := ((evalInt envI M₀ trips).getD 0).toNat
      (List.range nTrips).foldl (init := ([], [], st)) fun (aAcc, cAcc, stAcc) k =>
        let (bA, bC, stNext) := evalSimpleOps tid env M₀ ((0, k) :: iters) stAcc body
        (aAcc ++ bA, cAcc ++ bC, stNext)
  | .other => ([], [], st)

private noncomputable def evalSimple (tid : Nat) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (iters : List (Nat × Nat)) : DynEvalState → List SimpleItem →
    List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) × DynEvalState
  | st, [] => ([], [], st)
  | st, item :: rest =>
    let (curA, curC, st1) := evalSimpleOne tid env M₀ iters st item
    let (rA, rC, st2) := evalSimple tid env M₀ iters st1 rest
    (curA ++ rA, curC ++ rC, st2)

private theorem isConst1_eq {t : SymTerm} (h : isConst1 t = true) : t = .const 1 := by
  cases t with
  | const z =>
    unfold isConst1 at h
    split at h
    · assumption
    · cases h
  | _ => cases h

private theorem evalItemsDyn_cons_op {tid : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {iters : List (Nat × Nat)} {st : DynEvalState} {item : SyncItemSummary} {rest : List SyncItemSummary}
    (hok : simpleOpOk (toSimpleOp item) = true) :
    evalItemsDyn tid env M₀ iters st (item :: rest) =
      let (curA, curC, st1) := evalSimpleOp tid env M₀ iters st (toSimpleOp item)
      let (rA, rC, st2) := evalItemsDyn tid env M₀ iters st1 rest
      (curA ++ rA, curC ++ rC, st2) := by
  cases item with
  | loop _ _ _ _ _ _ _ => simp [toSimpleOp, simpleOpOk] at hok
  | op s p guard op num =>
    rw [evalItemsDyn]
    have hstep :
        (let envI := iterListEnv env iters
         if evalInt envI M₀ guard != some 1 then ([], [], st)
         else
           let nVal := (evalInt envI M₀ num).getD 0
           match op with
           | .barSync id _ =>
             let o := barObjId id; let r := (st.symCnts.lookup o).getD 0
             ([(.contrib o 1, (r : ℤ)), (.waitRound o, (r : ℤ))], [],
              { st with symCnts := updateAssoc o (r + 1) st.symCnts })
           | .barSyncNum id _ =>
             let o := barObjId id
             ([(.contrib o 1, nVal), (.waitRound o, nVal)], [], st)
           | .barArrive id _ =>
             ([(.contrib (barObjId id) 1, nVal)], [], st)
           | .mbarArrive b c _ _ =>
             let amt := ((evalInt envI M₀ c).getD 1).toNat
             ([(.contrib (mbarObjId b) (max 1 amt), nVal)], [], st)
           | .mbarExpectTx _ _ => ([], [], st)
           | .mbarWaitParity b par =>
             let p := (((evalInt envI M₀ par).getD 0) % 2).toNat
             let prev := (st.mbarWaitLast.lookup b).getD (-1)
             let ph : ℤ := if (p : ℤ) == prev % 2 then prev else prev + 1
             ([(.waitParity (mbarObjId b) p, ph)], [],
              { st with mbarWaitLast := updateAssoc b ph st.mbarWaitLast })
           | .tmaLoad b bytesTerm =>
             let cidObj := copyObjId (Nat.pair tid st.copySeq)
             let bytes := max 1 ((evalInt envI M₀ bytesTerm).getD 1).toNat
             ([(.contrib cidObj 1, 0)],
              [[(.waitParity cidObj 0, 0), (.contrib (mbarObjId b) bytes, nVal)]],
              { st with copySeq := st.copySeq + 1 })
           | .wgIssue w =>
             let r := (st.wgIssued.lookup w).getD 0
             ([(.contrib (wgObjId w r) 1, 0)], [],
              { st with wgIssued := updateAssoc w (r + 1) st.wgIssued })
           | .wgCommit w =>
             let r := (st.wgIssued.lookup w).getD 0
             let cs := (st.wgCommits.lookup w).getD []
             ([], [], { st with wgCommits := updateAssoc w (r :: cs) st.wgCommits })
           | .wgWait w keep =>
             let cs := (st.wgCommits.lookup w).getD []
             match cs[keep]? with
             | some m => if m > 0 then ([(.waitParity (wgObjId w (m - 1)) 0, 0)], [], st) else ([], [], st)
             | none => ([], [], st)
           | .warpSyncNum objIdx _ =>
             let o := warpObjId (tid / 32) objIdx; let r := (st.symCnts.lookup o).getD 0
             ([(.contrib o 1, (r : ℤ)), (.waitRound o, (r : ℤ))], [],
              { st with symCnts := updateAssoc o (r + 1) st.symCnts })
           | .warpCollective _ _ | .barSyncAt .. | .cpIssue .. | .cpWait .. | .tmaLoadAt ..
           | .mbarArriveDyn .. | .mbarWaitParityDyn .. | .tmaLoadDyn .. => ([], [], st)) =
        evalSimpleOp tid env M₀ iters st (toSimpleOp (.op s p guard op num)) := by
      cases op with
      | warpSyncNum idx mask =>
        simp only [toSimpleOp] at hok ⊢; split at hok
        · next hg => have := isConst1_eq hg; subst this; simp [isConst1, evalSimpleOp, evalInt_const]
        · cases hok
      | barSyncNum id cnt =>
        simp only [toSimpleOp] at hok ⊢; split at hok
        · next hg => have := isConst1_eq hg; subst this; simp [isConst1, evalSimpleOp, evalInt_const]
        · cases hok
      | barArrive id cnt =>
        simp only [toSimpleOp] at hok ⊢; split at hok
        · next hg => have := isConst1_eq hg; subst this; simp [isConst1, evalSimpleOp, evalInt_const]
        · cases hok
      | mbarWaitParity b par => rfl
      | mbarArrive b c tx _ =>
        simp only [toSimpleOp] at hok ⊢; split at hok
        · next hc =>
          have := isConst1_eq hc; subst this
          simp only [isConst1, ↓reduceIte, evalSimpleOp, evalInt_const]
          split_ifs <;> simp
        · cases hok
      | tmaLoad b bt => rfl
      | wgIssue wg =>
        simp only [toSimpleOp] at hok ⊢; split at hok
        · next hg => have := isConst1_eq hg; subst this; simp [isConst1, evalSimpleOp, evalInt_const]
        · cases hok
      | wgCommit wg =>
        simp only [toSimpleOp] at hok ⊢; split at hok
        · next hg => have := isConst1_eq hg; subst this; simp [isConst1, evalSimpleOp, evalInt_const]
        · cases hok
      | wgWait wg keep =>
        simp only [toSimpleOp] at hok ⊢; split at hok
        · next hg => have := isConst1_eq hg; subst this; simp [isConst1, evalSimpleOp, evalInt_const]
        · cases hok
      | barSync _ _ | mbarExpectTx _ _ | warpCollective _ _
      | barSyncAt _ _ | cpIssue _ _ | cpWait _ | tmaLoadAt _ _ _
      | mbarArriveDyn _ _ _ _ | mbarWaitParityDyn _ _ | tmaLoadDyn _ _ _ =>
        simp [toSimpleOp, simpleOpOk] at hok
    exact congrArg (fun cur =>
      let (rA, rC, st2) := evalItemsDyn tid env M₀ iters cur.2.2 rest
      (cur.1 ++ rA, cur.2.1 ++ rC, st2)) hstep

private theorem evalItemsDyn_eq_evalSimpleOps (tid : Nat) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (iters : List (Nat × Nat)) :
    ∀ (items : List SyncItemSummary) (st : DynEvalState),
      (items.map toSimpleOp).all simpleOpOk = true →
      evalItemsDyn tid env M₀ iters st items = evalSimpleOps tid env M₀ iters st (items.map toSimpleOp)
  | [], st, _ => by rw [evalItemsDyn]; rfl
  | item :: rest, st, hok => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hok
    rw [evalItemsDyn_cons_op hok.1]
    simp only [List.map_cons, evalSimpleOps]
    rcases evalSimpleOp tid env M₀ iters st (toSimpleOp item) with ⟨curA, curC, st1⟩
    dsimp only
    rw [evalItemsDyn_eq_evalSimpleOps tid env M₀ iters rest st1 hok.2]

private theorem evalItemsDyn_eq_evalSimple (tid : Nat) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (iters : List (Nat × Nat)) :
    ∀ (items : List SyncItemSummary) (st : DynEvalState),
      (items.map toSimple).all simpleItemOk = true →
      evalItemsDyn tid env M₀ iters st items = evalSimple tid env M₀ iters st (items.map toSimple)
  | [], st, _ => by rw [evalItemsDyn]; rfl
  | item :: rest, st, hok => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨h1, hrest⟩ := hok
    cases item with
    | op s p guard op num =>
      simp only [toSimple, simpleItemOk] at h1
      rw [evalItemsDyn_cons_op h1]
      simp only [List.map_cons, toSimple, evalSimple, evalSimpleOne]
      rcases evalSimpleOp tid env M₀ iters st (toSimpleOp (.op s p guard op num)) with ⟨curA, curC, st1⟩
      dsimp only
      rw [evalItemsDyn_eq_evalSimple tid env M₀ iters rest st1 hrest]
    | loop d s p guard trips dom body =>
      cases d with
      | succ _ => simp [toSimple, toSimpleOp, simpleItemOk, simpleOpOk] at h1
      | zero =>
        simp only [toSimple, simpleItemOk] at h1
        rw [evalItemsDyn]
        have hstep :
            (let envI := iterListEnv env iters
             if evalInt envI M₀ guard != some 1 then ([], [], st)
             else
               let nTrips := ((evalInt envI M₀ trips).getD 0).toNat
               (List.range nTrips).foldl (init := ([], [], st)) fun (aAcc, cAcc, stAcc) k =>
                 let (bA, bC, stNext) := evalItemsDyn tid env M₀ ((0, k) :: iters) stAcc body
                 (aAcc ++ bA, cAcc ++ bC, stNext)) =
            evalSimpleOne tid env M₀ iters st (.loop0 guard trips (body.map toSimpleOp)) := by
          dsimp only [evalSimpleOne]
          split_ifs
          · rfl
          · have hfold_eq : ∀ (ks : List Nat) (acc : List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) × DynEvalState),
                ks.foldl (init := acc) (fun (aAcc, cAcc, stAcc) k =>
                  let (bA, bC, stNext) := evalItemsDyn tid env M₀ ((0, k) :: iters) stAcc body
                  (aAcc ++ bA, cAcc ++ bC, stNext)) =
                ks.foldl (init := acc) (fun (aAcc, cAcc, stAcc) k =>
                  let (bA, bC, stNext) := evalSimpleOps tid env M₀ ((0, k) :: iters) stAcc (body.map toSimpleOp)
                  (aAcc ++ bA, cAcc ++ bC, stNext)) := by
              intro ks
              induction ks with
              | nil => intro acc; rfl
              | cons k ks' ih =>
                intro acc
                simp only [List.foldl_cons]
                rw [evalItemsDyn_eq_evalSimpleOps tid env M₀ ((0, k) :: iters) body acc.2.2 h1]
                exact ih _
            exact hfold_eq _ _
        have h1' := congrArg (fun cur =>
          let (rA, rC, st2) := evalItemsDyn tid env M₀ iters cur.2.2 rest
          (cur.1 ++ rA, cur.2.1 ++ rC, st2)) hstep
        refine h1'.trans ?_
        simp only [List.map_cons, toSimple, evalSimple]
        rcases evalSimpleOne tid env M₀ iters st (.loop0 guard trips (body.map toSimpleOp)) with ⟨curA, curC, st1⟩
        dsimp only
        rw [evalItemsDyn_eq_evalSimple tid env M₀ iters rest st1 hrest]

private theorem evalSimpleOps_append {tid : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {iters : List (Nat × Nat)} {st : DynEvalState} {xs ys : List SimpleOp} :
    let r1 := evalSimpleOps tid env M₀ iters st xs
    let r2 := evalSimpleOps tid env M₀ iters r1.2.2 ys
    evalSimpleOps tid env M₀ iters st (xs ++ ys) = (r1.1 ++ r2.1, r1.2.1 ++ r2.2.1, r2.2.2) := by
  induction xs generalizing st with
  | nil => rfl
  | cons o xs' ih =>
    simp only [List.cons_append, evalSimpleOps]
    rcases evalSimpleOp tid env M₀ iters st o with ⟨curA, curC, st1⟩
    dsimp only
    rw [ih (st := st1)]
    simp only [List.append_assoc]

private theorem evalSimpleOps_append_eq {tid : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {iters : List (Nat × Nat)} {st st1 st2 : DynEvalState} {xs ys : List SimpleOp}
    {a1 a2 : List (SyncAct × ℤ)} {c1 c2 : List (List (SyncAct × ℤ))}
    (h1 : evalSimpleOps tid env M₀ iters st xs = (a1, c1, st1))
    (h2 : evalSimpleOps tid env M₀ iters st1 ys = (a2, c2, st2)) :
    evalSimpleOps tid env M₀ iters st (xs ++ ys) = (a1 ++ a2, c1 ++ c2, st2) := by
  have ha := evalSimpleOps_append (tid := tid) (env := env) (M₀ := M₀) (iters := iters) (st := st) (xs := xs) (ys := ys)
  rw [h1] at ha; dsimp only at ha; rw [h2] at ha; exact ha

private theorem evalSimple_append {tid : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {iters : List (Nat × Nat)} {st : DynEvalState} {xs ys : List SimpleItem} :
    let r1 := evalSimple tid env M₀ iters st xs
    let r2 := evalSimple tid env M₀ iters r1.2.2 ys
    evalSimple tid env M₀ iters st (xs ++ ys) = (r1.1 ++ r2.1, r1.2.1 ++ r2.2.1, r2.2.2) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs' ih =>
    simp only [List.cons_append, evalSimple]
    rcases evalSimpleOne tid env M₀ iters st x with ⟨curA, curC, st1⟩
    dsimp only
    rw [ih (st := st1)]
    simp only [List.append_assoc]

private theorem evalSimple_append_eq {tid : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {iters : List (Nat × Nat)} {st st1 st2 : DynEvalState} {xs ys : List SimpleItem}
    {a1 a2 : List (SyncAct × ℤ)} {c1 c2 : List (List (SyncAct × ℤ))}
    (h1 : evalSimple tid env M₀ iters st xs = (a1, c1, st1))
    (h2 : evalSimple tid env M₀ iters st1 ys = (a2, c2, st2)) :
    evalSimple tid env M₀ iters st (xs ++ ys) = (a1 ++ a2, c1 ++ c2, st2) := by
  have ha := evalSimple_append (tid := tid) (env := env) (M₀ := M₀) (iters := iters) (st := st) (xs := xs) (ys := ys)
  rw [h1] at ha; dsimp only at ha; rw [h2] at ha; exact ha

private theorem evalSimple_map_op {tid : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {iters : List (Nat × Nat)} {st : DynEvalState} {xs : List SimpleOp} :
    evalSimple tid env M₀ iters st (xs.map SimpleItem.op) = evalSimpleOps tid env M₀ iters st xs := by
  induction xs generalizing st with
  | nil => rfl
  | cons o xs' ih =>
    simp only [List.map_cons, evalSimple, evalSimpleOne, evalSimpleOps]
    rcases evalSimpleOp tid env M₀ iters st o with ⟨curA, curC, st1⟩
    dsimp only
    rw [ih (st := st1)]

private def prependRes (a : List (SyncAct × ℤ)) (c : List (List (SyncAct × ℤ)))
    (r : List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) × DynEvalState) :
    List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) × DynEvalState :=
  (a ++ r.1, c ++ r.2.1, r.2.2)

@[simp] private theorem prependRes_mk (a c a' c' st) :
    prependRes a c (a', c', st) = (a ++ a', c ++ c', st) := rfl

@[simp] private theorem prependRes_comp (a1 c1 a2 c2 r) :
    prependRes a1 c1 (prependRes a2 c2 r) = prependRes (a1 ++ a2) (c1 ++ c2) r := by
  rcases r with ⟨rA, rC, st⟩; simp [prependRes, List.append_assoc]

private theorem evalSimpleOps_cons_warp {tid idx r : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {iters : List (Nat × Nat)} {st : DynEvalState} {rest : List SimpleOp}
    (hr : (st.symCnts.lookup (warpObjId (tid / 32) idx)).getD 0 = r) :
    evalSimpleOps tid env M₀ iters st (.warp idx :: rest) =
      prependRes [(.contrib (warpObjId (tid / 32) idx) 1, (r : ℤ)),
                  (.waitRound (warpObjId (tid / 32) idx), (r : ℤ))] []
        (evalSimpleOps tid env M₀ iters
          { st with symCnts := updateAssoc (warpObjId (tid / 32) idx) (r + 1) st.symCnts } rest) := by
  simp only [evalSimpleOps, evalSimpleOp, prependRes, hr]

private theorem evalSimpleOps_cons_barSync {tid id : Nat} {num : SymTerm} {nVal : ℤ}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)} {st : DynEvalState} {rest : List SimpleOp}
    (hn : evalInt (iterListEnv env iters) M₀ num = some nVal) :
    evalSimpleOps tid env M₀ iters st (.barSync id num :: rest) =
      prependRes [(.contrib (barObjId id) 1, nVal), (.waitRound (barObjId id), nVal)] []
        (evalSimpleOps tid env M₀ iters st rest) := by
  simp only [evalSimpleOps, evalSimpleOp, prependRes, hn, Option.getD_some]

private theorem evalSimpleOps_cons_barArrive {tid id : Nat} {num : SymTerm} {nVal : ℤ}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)} {st : DynEvalState} {rest : List SimpleOp}
    (hn : evalInt (iterListEnv env iters) M₀ num = some nVal) :
    evalSimpleOps tid env M₀ iters st (.barArrive id num :: rest) =
      prependRes [(.contrib (barObjId id) 1, nVal)] []
        (evalSimpleOps tid env M₀ iters st rest) := by
  simp only [evalSimpleOps, evalSimpleOp, prependRes, hn, Option.getD_some]

private theorem evalSimpleOps_cons_mbarWait_skip {tid b : Nat} {guard par : SymTerm}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)} {st : DynEvalState} {rest : List SimpleOp}
    (hg : evalInt (iterListEnv env iters) M₀ guard = some 0) :
    evalSimpleOps tid env M₀ iters st (.mbarWait b guard par :: rest) =
      evalSimpleOps tid env M₀ iters st rest := by
  simp only [evalSimpleOps, evalSimpleOp, hg]; rfl

private theorem evalSimpleOps_cons_mbarWait_hit {tid b p : Nat} {guard par : SymTerm} {prev ph : ℤ}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)} {st : DynEvalState} {rest : List SimpleOp}
    (hg : evalInt (iterListEnv env iters) M₀ guard = some 1)
    (hp : evalInt (iterListEnv env iters) M₀ par = some (p : ℤ)) (hp2 : p < 2)
    (hprev : (st.mbarWaitLast.lookup b).getD (-1) = prev)
    (hph : (if (p : ℤ) == prev % 2 then prev else prev + 1) = ph) :
    evalSimpleOps tid env M₀ iters st (.mbarWait b guard par :: rest) =
      prependRes [(.waitParity (mbarObjId b) p, ph)] []
        (evalSimpleOps tid env M₀ iters
          { st with mbarWaitLast := updateAssoc b ph st.mbarWaitLast } rest) := by
  have hmod : (((p : ℤ) % 2).toNat) = p := by omega
  have hph' : (if (p : ℤ) = prev % 2 then prev else prev + 1) = ph := by simpa using hph
  simp only [evalSimpleOps, evalSimpleOp, prependRes, hg, hp, Option.getD_some, hmod, hprev,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hph']

private theorem evalSimpleOps_cons_mbarArrive_skip {tid b : Nat} {guard num : SymTerm}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)} {st : DynEvalState} {rest : List SimpleOp}
    (hg : evalInt (iterListEnv env iters) M₀ guard = some 0) :
    evalSimpleOps tid env M₀ iters st (.mbarArrive b guard num :: rest) =
      evalSimpleOps tid env M₀ iters st rest := by
  simp only [evalSimpleOps, evalSimpleOp, hg]; rfl

private theorem evalSimpleOps_cons_mbarArrive_hit {tid b : Nat} {guard num : SymTerm} {nVal : ℤ}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)} {st : DynEvalState} {rest : List SimpleOp}
    (hg : evalInt (iterListEnv env iters) M₀ guard = some 1)
    (hn : evalInt (iterListEnv env iters) M₀ num = some nVal) :
    evalSimpleOps tid env M₀ iters st (.mbarArrive b guard num :: rest) =
      prependRes [(.contrib (mbarObjId b) 1, nVal)] []
        (evalSimpleOps tid env M₀ iters st rest) := by
  simp only [evalSimpleOps, evalSimpleOp, prependRes, hg, hn, Option.getD_some,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

private theorem evalSimpleOps_cons_tmaLoad_skip {tid b : Nat} {guard bt num : SymTerm}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)} {st : DynEvalState} {rest : List SimpleOp}
    (hg : evalInt (iterListEnv env iters) M₀ guard = some 0) :
    evalSimpleOps tid env M₀ iters st (.tmaLoad b guard bt num :: rest) =
      evalSimpleOps tid env M₀ iters st rest := by
  simp only [evalSimpleOps, evalSimpleOp, hg]; rfl

private theorem evalSimpleOps_cons_tmaLoad_hit {tid b bytes : Nat} {guard bt num : SymTerm} {nVal : ℤ}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)} {st : DynEvalState} {rest : List SimpleOp}
    (hg : evalInt (iterListEnv env iters) M₀ guard = some 1)
    (hb : evalInt (iterListEnv env iters) M₀ bt = some (bytes : ℤ)) (hbp : 1 ≤ bytes)
    (hn : evalInt (iterListEnv env iters) M₀ num = some nVal) :
    evalSimpleOps tid env M₀ iters st (.tmaLoad b guard bt num :: rest) =
      prependRes [(.contrib (copyObjId (Nat.pair tid st.copySeq)) 1, 0)]
        [[(.waitParity (copyObjId (Nat.pair tid st.copySeq)) 0, 0),
          (.contrib (mbarObjId b) bytes, nVal)]]
        (evalSimpleOps tid env M₀ iters { st with copySeq := st.copySeq + 1 } rest) := by
  have hmax : max 1 bytes = bytes := Nat.max_eq_right hbp
  simp only [evalSimpleOps, evalSimpleOp, prependRes, hg, hb, hn, Option.getD_some, Int.toNat_natCast, hmax,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

private theorem evalSimpleOps_cons_wgIssue {tid wg r : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {iters : List (Nat × Nat)} {st : DynEvalState} {rest : List SimpleOp}
    (hr : (st.wgIssued.lookup wg).getD 0 = r) :
    evalSimpleOps tid env M₀ iters st (.wgIssue wg :: rest) =
      prependRes [(.contrib (wgObjId wg r) 1, 0)] []
        (evalSimpleOps tid env M₀ iters
          { st with wgIssued := updateAssoc wg (r + 1) st.wgIssued } rest) := by
  simp only [evalSimpleOps, evalSimpleOp, prependRes, hr]

private theorem evalSimpleOps_cons_wgCommit {tid wg r : Nat} {cs : List Nat}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)} {st : DynEvalState} {rest : List SimpleOp}
    (hr : (st.wgIssued.lookup wg).getD 0 = r)
    (hcs : (st.wgCommits.lookup wg).getD [] = cs) :
    evalSimpleOps tid env M₀ iters st (.wgCommit wg :: rest) =
      evalSimpleOps tid env M₀ iters { st with wgCommits := updateAssoc wg (r :: cs) st.wgCommits } rest := by
  simp only [evalSimpleOps, evalSimpleOp, hr, hcs, List.nil_append]

private theorem evalSimpleOps_cons_wgWait {tid wg keep m : Nat} {cs : List Nat}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)} {st : DynEvalState} {rest : List SimpleOp}
    (hcs : (st.wgCommits.lookup wg).getD [] = cs) (hget : cs[keep]? = some (m + 1)) :
    evalSimpleOps tid env M₀ iters st (.wgWait wg keep :: rest) =
      prependRes [(.waitParity (wgObjId wg m) 0, 0)] []
        (evalSimpleOps tid env M₀ iters st rest) := by
  simp only [evalSimpleOps, evalSimpleOp, prependRes, hcs, hget, Nat.add_sub_cancel, gt_iff_lt,
    Nat.succ_pos, ↓reduceIte]

private theorem iterListEnv_nil (env : Var → Option (Val ℝ)) : iterListEnv env [] = env := by
  funext v; cases v <;> rfl

private theorem evalSimple_loop0_false {tid : Nat} {guard trips : SymTerm} {body : List SimpleOp}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {st : DynEvalState}
    (hg : evalInt env M₀ guard = some 0) :
    evalSimple tid env M₀ [] st [.loop0 guard trips body] = ([], [], st) := by
  simp [evalSimple, evalSimpleOne, iterListEnv_nil, hg]

private theorem evalSimple_loop0_true {tid m : Nat} {guard trips : SymTerm} {body : List SimpleOp}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {st : DynEvalState}
    (hg : evalInt env M₀ guard = some 1)
    (htr : evalInt env M₀ trips = some (m : ℤ)) :
    evalSimple tid env M₀ [] st [.loop0 guard trips body] =
      (List.range m).foldl (init := ([], [], st)) fun (aAcc, cAcc, stAcc) k =>
        let (bA, bC, stNext) := evalSimpleOps tid env M₀ [(0, k)] stAcc body
        (aAcc ++ bA, cAcc ++ bC, stNext) := by
  simp [evalSimple, evalSimpleOne, iterListEnv_nil, hg, htr]

private theorem evalInt_tmapBytes {L : Launch ℝ} {cuts : CutVal} {cid : Dim3} {t : Nat}
    {iters : List (Nat × Nat)} {M₀ : Mem ℝ} {a bytes : Nat}
    (h : ∃ m, L.tmaps a = some m ∧ m.box.foldl (· * ·) 1 * m.elem.bytes = bytes) :
    evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ (.var (.tmapBytes a)) = some (bytes : ℤ) := by
  obtain ⟨m, hm, hbytes⟩ := h
  have hiter : iterListEnv (cutThreadEnv cuts L cid t) iters (.tmapBytes a) =
      cutThreadEnv cuts L cid t (.tmapBytes a) := by
    induction iters with
    | nil => rfl
    | cons _ _ ih => exact ih
  simp only [evalInt, SymTerm.evalVal, hiter, cutThreadEnv, withCutVal, threadEnv, hm, Option.map_some, hbytes]

private theorem evalInt_iter0 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} (k : Nat) :
    evalInt (iterListEnv env [(0, k)]) M₀ (.var (.iter 0)) = some (k : ℤ) := by
  simp [evalInt, SymTerm.evalVal, iterListEnv]

/-! ### Canonical `SimpleOp` / `SimpleItem` Templates & Compositional Evaluation -/

private def commonPrefixS : List SimpleOp := [.warp 0, .warp 0, .warp 0]

private def wgBatchS (wg m : Nat) : List SimpleOp :=
  (List.range m).flatMap (fun _ => [.warp 2, .wgIssue wg]) ++ [.warp 2, .wgCommit wg]

private def consBodyS (wg : Nat) (isLead : Bool) : List SimpleOp :=
  let barW := if wg = 1 then 9 else 10
  let barA := if wg = 1 then 6 else 7
  List.flatten [
    [.mbarWait 0 t47 t48, .mbarWait 8 t49 t48],
    wgBatchS wg 8,
    [.mbarWait 32 t66 t48, .mbarWait 40 t67 t48],
    wgBatchS wg 8,
    [.wgWait wg 1, .warp 2, .wgWait wg 0, .warp 2],
    wgBatchS wg 5,
    [.barSync 5 (.var (.iter 0))],
    wgBatchS wg 8,
    [.wgWait wg 1, .warp 2],
    optL isLead [.mbarArrive 48 t96 t22, .mbarArrive 56 t97 t19],
    wgBatchS wg 5,
    [.wgWait wg 1, .warp 2, .barSync barW (.var (.iter 0)), .barArrive barA (.var (.iter 0)),
     .wgWait wg 0, .warp 2],
    optL isLead [.mbarArrive 16 t107 t22, .mbarArrive 24 t108 t19]
  ]

private def consEpilogueS : List SimpleOp :=
  [.barSync 1 (.const 0), .barSync 1 (.const 1), .barSync 1 (.const 2), .barSync 1 (.const 3)]

private def consGroupS (wg : Nat) (isLead : Bool) : List SimpleItem :=
  (commonPrefixS ++ [SimpleOp.barSync 0 (.const 0), SimpleOp.warp 0]).map SimpleItem.op ++
  [.loop0 t39 t42 (consBodyS wg isLead)] ++ consEpilogueS.map SimpleItem.op

private def g3Simple : List SimpleItem :=
  (commonPrefixS ++ [SimpleOp.barSync 0 (.const 0)]).map SimpleItem.op

private def g2BodyS : List SimpleOp :=
  [.barArrive 9 (.var (.iter 0)), .barArrive 10 (.var (.iter 0)),
   .barSync 6 (.var (.iter 0)), .warp 1, .barSync 7 (.var (.iter 0)), .warp 1]

private def g2Simple : List SimpleItem :=
  (commonPrefixS ++ [SimpleOp.barSync 0 (.const 0)]).map SimpleItem.op ++ [.loop0 t39 t42 g2BodyS]

private def prodPrologueS (isLead : Bool) : List SimpleOp :=
  commonPrefixS ++
  if isLead then
    [.warp 1, .warp 1, .warp 1, .warp 1, .barSync 0 (.const 0),
     .mbarWait 16 (.const 1) (.const 1), .warp 1, .mbarArrive 0 (.const 1) (.const 0),
     .warp 1, .tmaLoad 0 (.const 1) (.var (.tmapBytes 256)) (.const 0),
     .warp 1, .tmaLoad 0 (.const 1) (.var (.tmapBytes 256)) (.const 0),
     .warp 1, .tmaLoad 0 (.const 1) (.var (.tmapBytes 128)) (.const 0),
     .warp 1, .tmaLoad 0 (.const 1) (.var (.tmapBytes 128)) (.const 0),
     .warp 1, .tmaLoad 0 (.const 1) (.const 320) (.const 0),
     .mbarWait 48 (.const 1) (.const 1), .warp 1, .mbarArrive 32 (.const 1) (.const 0),
     .warp 1, .tmaLoad 32 (.const 1) (.var (.tmapBytes 384)) (.const 0),
     .warp 1, .tmaLoad 32 (.const 1) (.var (.tmapBytes 384)) (.const 0),
     .warp 1, .tmaLoad 32 (.const 1) (.var (.tmapBytes 512)) (.const 0),
     .warp 1, .tmaLoad 32 (.const 1) (.var (.tmapBytes 512)) (.const 0),
     .warp 1, .tmaLoad 32 (.const 1) (.const 320) (.const 0)]
  else
    [.warp 1, .warp 1, .warp 1, .warp 1, .barSync 0 (.const 0),
     .mbarWait 16 (.const 1) (.const 1),
     .warp 1, .warp 1, .warp 1, .warp 1, .warp 1, .warp 1,
     .mbarWait 48 (.const 1) (.const 1),
     .warp 1, .warp 1, .warp 1, .warp 1, .warp 1, .warp 1]

private def prodBodyQRestS (isLead : Bool) : List SimpleOp :=
  if isLead then
    [.warp 1, .mbarArrive 0 t18 t20, .mbarArrive 8 t21 t22,
     .warp 1, .tmaLoad 0 t18 (.var (.tmapBytes 128)) t20, .tmaLoad 8 t21 (.var (.tmapBytes 128)) t22,
     .warp 1, .tmaLoad 0 t18 (.var (.tmapBytes 128)) t20, .tmaLoad 8 t21 (.var (.tmapBytes 128)) t22,
     .warp 1, .tmaLoad 0 t18 (.const 320) t20, .tmaLoad 8 t21 (.const 320) t22]
  else
    [.warp 1, .warp 1, .warp 1, .warp 1]

private def prodBodyORestS (isLead : Bool) : List SimpleOp :=
  if isLead then
    [.warp 1,
     .mbarArrive 32 (.app2 (.setp .eq ⟨.s, .w64⟩) t32 (.const 32)) t20,
     .mbarArrive 40 (.app2 (.setp .eq ⟨.s, .w64⟩) t32 (.const 40)) t22,
     .warp 1, .tmaLoad 32 t35 (.var (.tmapBytes 512)) t20, .tmaLoad 40 t36 (.var (.tmapBytes 512)) t22,
     .warp 1, .tmaLoad 32 t35 (.var (.tmapBytes 512)) t20, .tmaLoad 40 t36 (.var (.tmapBytes 512)) t22,
     .warp 1, .tmaLoad 32 t35 (.const 320) t20, .tmaLoad 40 t36 (.const 320) t22]
  else
    [.warp 1, .warp 1, .warp 1, .warp 1]

private def prodBodyS (isLead : Bool) : List SimpleOp :=
  ([.mbarWait 16 t12 t14, .mbarWait 24 t15 t14] ++ prodBodyQRestS isLead) ++
  ([.mbarWait 48 t29 t14, .mbarWait 56 t30 t14] ++ prodBodyORestS isLead)

private def prodGroupS (isLead : Bool) : List SimpleItem :=
  (prodPrologueS isLead).map SimpleItem.op ++ [.loop0 t4 t7 (prodBodyS isLead)]

private theorem g0_simple_eq : ((summary.groups[0]'(by rw [summary_groups_len]; decide)).items.map toSimple) = prodGroupS true := rfl
private theorem g1_simple_eq : ((summary.groups[1]'(by rw [summary_groups_len]; decide)).items.map toSimple) = prodGroupS false := rfl
private theorem g2_simple_eq : ((summary.groups[2]'(by rw [summary_groups_len]; decide)).items.map toSimple) = g2Simple := rfl
private theorem g3_simple_eq : ((summary.groups[3]'(by rw [summary_groups_len]; decide)).items.map toSimple) = g3Simple := rfl
private theorem g4_simple_eq : ((summary.groups[4]'(by rw [summary_groups_len]; decide)).items.map toSimple) = consGroupS 1 true := rfl
private theorem g5_simple_eq : ((summary.groups[5]'(by rw [summary_groups_len]; decide)).items.map toSimple) = consGroupS 1 false := rfl
private theorem g6_simple_eq : ((summary.groups[6]'(by rw [summary_groups_len]; decide)).items.map toSimple) = consGroupS 2 true := rfl
private theorem g7_simple_eq : ((summary.groups[7]'(by rw [summary_groups_len]; decide)).items.map toSimple) = consGroupS 2 false := rfl

private theorem g_simpleOk (i : Fin 8) :
    ((summary.groups[i.1]'(by rw [summary_groups_len]; exact i.2)).items.map toSimple).all simpleItemOk = true := by
  fin_cases i
  · rw [g0_simple_eq]; rfl
  · rw [g1_simple_eq]; rfl
  · rw [g2_simple_eq]; rfl
  · rw [g3_simple_eq]; rfl
  · rw [g4_simple_eq]; rfl
  · rw [g5_simple_eq]; rfl
  · rw [g6_simple_eq]; rfl
  · rw [g7_simple_eq]; rfl

private theorem evalSimpleOps_commonPrefix {tid : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} :
    ∃ st1,
      evalSimpleOps tid env M₀ [] {} commonPrefixS = (stripRank (commonPrefix (tid / 32)), [], st1) ∧
      (st1.symCnts.lookup (warpObjId (tid / 32) 0)).getD 0 = 3 ∧
      (∀ o, o ≠ warpObjId (tid / 32) 0 → (st1.symCnts.lookup o).getD 0 = 0) ∧
      st1.copySeq = 0 ∧ st1.wgIssued = [] ∧ st1.wgCommits = [] ∧ st1.mbarWaitLast = [] := by
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [commonPrefixS]
    rw [evalSimpleOps_cons_warp (r := 0)]; swap; · rfl
    rw [evalSimpleOps_cons_warp (r := 1)]; swap; · rw [lookup_updateAssoc_local]; simp
    rw [evalSimpleOps_cons_warp (r := 2)]; swap; · rw [lookup_updateAssoc_local]; simp
    simp [evalSimpleOps, commonPrefix, symPair, stripRank]; rfl
  · rw [lookup_updateAssoc_local]; simp
  · intro o ho; rw [lookup_updateAssoc_local, lookup_updateAssoc_local, lookup_updateAssoc_local]; simp [ho]
  · rfl
  · rfl
  · rfl
  · rfl

private theorem evalSimpleOps_wgBatch {tid wg q slot0 wOff gOff m : Nat} {env : Var → Option (Val ℝ)}
    {M₀ : Mem ℝ} {iters : List (Nat × Nat)} {st : DynEvalState} {cs : List Nat}
    (hw : (st.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = wOff)
    (hg : (st.wgIssued.lookup wg).getD 0 = gOff)
    (hcs : (st.wgCommits.lookup wg).getD [] = cs) :
    ∃ st1,
      evalSimpleOps tid env M₀ iters st (wgBatchS wg m) =
        (stripRank (wgBatchActs (tid / 32) wg q slot0 wOff gOff m), [], st1) ∧
      (st1.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = wOff + m + 1 ∧
      (st1.wgIssued.lookup wg).getD 0 = gOff + m ∧
      (st1.wgCommits.lookup wg).getD [] = (gOff + m) :: cs ∧
      st1.mbarWaitLast = st.mbarWaitLast := by
  have hloop : ∀ k, ∃ stk,
      evalSimpleOps tid env M₀ iters st ((List.range k).flatMap (fun _ => [.warp 2, .wgIssue wg])) =
        (stripRank ((List.range k).flatMap (fun u =>
          symPair (warpObjId (tid / 32) 2) ((wOff + u : Nat) : ℤ) (cSlot q (slot0 + 3 * u) + 2) ++
          [(.contrib (wgObjId wg (gOff + u)) 1, 0, cSlot q (slot0 + 3 * u + 2))])), [], stk) ∧
      (stk.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = wOff + k ∧
      (stk.wgIssued.lookup wg).getD 0 = gOff + k ∧
      (stk.wgCommits.lookup wg).getD [] = cs ∧
      stk.mbarWaitLast = st.mbarWaitLast := by
    intro k
    induction k with
    | zero => exact ⟨st, rfl, hw, hg, hcs, rfl⟩
    | succ k' ih =>
      obtain ⟨stk, hevk, hwk, hgk, hcsk, hmbk⟩ := ih
      have hpair : ∃ stNext,
          evalSimpleOps tid env M₀ iters stk [.warp 2, .wgIssue wg] =
            ([(.contrib (warpObjId (tid / 32) 2) 1, ((wOff + k' : Nat) : ℤ)),
              (.waitRound (warpObjId (tid / 32) 2), ((wOff + k' : Nat) : ℤ)),
              (.contrib (wgObjId wg (gOff + k')) 1, 0)], [], stNext) ∧
          (stNext.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = wOff + (k' + 1) ∧
          (stNext.wgIssued.lookup wg).getD 0 = gOff + (k' + 1) ∧
          (stNext.wgCommits.lookup wg).getD [] = cs ∧
          stNext.mbarWaitLast = st.mbarWaitLast := by
        apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [evalSimpleOps_cons_warp (r := wOff + k')]; swap; · exact hwk
          rw [evalSimpleOps_cons_wgIssue (r := gOff + k')]; swap; · exact hgk
          simp [evalSimpleOps]; rfl
        · rw [lookup_updateAssoc_local]; simp; omega
        · rw [lookup_updateAssoc_local]; simp; omega
        · exact hcsk
        · exact hmbk
      obtain ⟨stNext, hevp, g1, g2, g3, g4⟩ := hpair
      refine ⟨stNext, ?_, g1, g2, g3, g4⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [evalSimpleOps_append_eq hevk hevp]
      simp [List.flatMap_append, symPair, stripRank]
  obtain ⟨stm, hevm, hwm, hgm, hcsm, hmbm⟩ := hloop m
  have hend : ∃ st1,
      evalSimpleOps tid env M₀ iters stm [.warp 2, .wgCommit wg] =
        ([(.contrib (warpObjId (tid / 32) 2) 1, ((wOff + m : Nat) : ℤ)),
          (.waitRound (warpObjId (tid / 32) 2), ((wOff + m : Nat) : ℤ))], [], st1) ∧
      (st1.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = wOff + m + 1 ∧
      (st1.wgIssued.lookup wg).getD 0 = gOff + m ∧
      (st1.wgCommits.lookup wg).getD [] = (gOff + m) :: cs ∧
      st1.mbarWaitLast = st.mbarWaitLast := by
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [evalSimpleOps_cons_warp (r := wOff + m)]; swap; · exact hwm
      rw [evalSimpleOps_cons_wgCommit (r := gOff + m) (cs := cs)]; swap; · exact hgm
      swap; · exact hcsm
      simp [evalSimpleOps]; rfl
    · rw [lookup_updateAssoc_local]; simp
    · exact hgm
    · rw [lookup_updateAssoc_local]; simp
    · exact hmbm
  obtain ⟨st1, heve, g1, g2, g3, g4⟩ := hend
  refine ⟨st1, ?_, g1, g2, g3, g4⟩
  simpa [wgBatchS, wgBatchActs, stripRank_append, symPair, stripRank] using evalSimpleOps_append_eq hevm heve

private theorem evalSimpleOps_consEpilogue {tid n : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {st : DynEvalState} :
    evalSimpleOps tid env M₀ [] st consEpilogueS = (stripRank (consEpilogue n), [], st) := by
  dsimp only [consEpilogueS]
  rw [evalSimpleOps_cons_barSync (nVal := 0)]; swap; · exact evalInt_const _ _ 0
  rw [evalSimpleOps_cons_barSync (nVal := 1)]; swap; · exact evalInt_const _ _ 1
  rw [evalSimpleOps_cons_barSync (nVal := 2)]; swap; · exact evalInt_const _ _ 2
  rw [evalSimpleOps_cons_barSync (nVal := 3)]; swap; · exact evalInt_const _ _ 3
  simp [evalSimpleOps, consEpilogue, symPair, stripRank]

private theorem prod_mbar_step_even {k : Nat} (hk : k % 2 = 0) :
    let p : Nat := if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0
    let prev : ℤ := (((k - 1) / 2 : Nat) : ℤ) - 1
    (if (p : ℤ) == prev % 2 then prev else prev + 1) = ((k / 2 : Nat) : ℤ) - 1 := by
  dsimp only
  have hmod4 : k % 4 = 0 ∨ k % 4 = 2 := by omega
  rcases hmod4 with h4 | h4
  · by_cases hk0 : k = 0
    · subst hk0; decide
    · have hp : (if ((1 + k % 4) % 4) / 2 = 0 then (1 : Nat) else 0) = 1 := by rw [h4]; decide
      have hpr : ((((k - 1) / 2 : Nat) : ℤ) - 1) % 2 = 0 := by omega
      rw [hp, hpr]; simp; omega
  · have hp : (if ((1 + k % 4) % 4) / 2 = 0 then (1 : Nat) else 0) = 0 := by rw [h4]; decide
    have hpr : ((((k - 1) / 2 : Nat) : ℤ) - 1) % 2 = 1 := by omega
    rw [hp, hpr]; simp; omega

private theorem prod_mbar_step_odd {k : Nat} (hk : k % 2 = 1) :
    let p : Nat := if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0
    let prev : ℤ := ((k / 2 : Nat) : ℤ) - 1
    (if (p : ℤ) == prev % 2 then prev else prev + 1) = ((k / 2 : Nat) : ℤ) := by
  dsimp only
  have hmod4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
  rcases hmod4 with h4 | h4
  · have hp : (if ((1 + k % 4) % 4) / 2 = 0 then (1 : Nat) else 0) = 0 := by rw [h4]; decide
    have hpr : (((k / 2 : Nat) : ℤ) - 1) % 2 = 1 := by omega
    rw [hp, hpr]; simp
  · have hp : (if ((1 + k % 4) % 4) / 2 = 0 then (1 : Nat) else 0) = 1 := by rw [h4]; decide
    have hpr : (((k / 2 : Nat) : ℤ) - 1) % 2 = 0 := by omega
    rw [hp, hpr]; simp

private theorem cons_mbar_step_even {q : Nat} (hq : q % 2 = 0) :
    let p : Nat := (q % 4) / 2
    let prev : ℤ := (((q + 1) / 2 : Nat) : ℤ) - 1
    (if (p : ℤ) == prev % 2 then prev else prev + 1) = ((q / 2 : Nat) : ℤ) := by
  dsimp only
  have hmod4 : q % 4 = 0 ∨ q % 4 = 2 := by omega
  rcases hmod4 with h4 | h4
  · have hp : (q % 4) / 2 = 0 := by rw [h4]
    have hpr : ((((q + 1) / 2 : Nat) : ℤ) - 1) % 2 = 1 := by omega
    rw [hp, hpr]; simp; omega
  · have hp : (q % 4) / 2 = 1 := by rw [h4]
    have hpr : ((((q + 1) / 2 : Nat) : ℤ) - 1) % 2 = 0 := by omega
    rw [hp, hpr]; simp; omega

private theorem cons_mbar_step_odd {q : Nat} (hq : q % 2 = 1) :
    let p : Nat := (q % 4) / 2
    let prev : ℤ := ((q / 2 : Nat) : ℤ) - 1
    (if (p : ℤ) == prev % 2 then prev else prev + 1) = ((q / 2 : Nat) : ℤ) := by
  dsimp only
  have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hmod4 with h4 | h4
  · have hp : (q % 4) / 2 = 0 := by rw [h4]
    have hpr : (((q / 2 : Nat) : ℤ) - 1) % 2 = 1 := by omega
    rw [hp, hpr]; simp
  · have hp : (q % 4) / 2 = 1 := by rw [h4]
    have hpr : (((q / 2 : Nat) : ℤ) - 1) % 2 = 0 := by omega
    rw [hp, hpr]; simp

private theorem evalSimpleOps_consBody {tid wg q : Nat} {isLead : Bool}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {st : DynEvalState}
    (hq : q < 2 ^ 31)
    (hsw : (st.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = 44 * q)
    (hwg : (st.wgIssued.lookup wg).getD 0 = 34 * q)
    (hm0 : (st.mbarWaitLast.lookup 0).getD (-1) = (((q + 1) / 2 : Nat) : ℤ) - 1)
    (hm32 : (st.mbarWaitLast.lookup 32).getD (-1) = (((q + 1) / 2 : Nat) : ℤ) - 1)
    (hm8 : (st.mbarWaitLast.lookup 8).getD (-1) = ((q / 2 : Nat) : ℤ) - 1)
    (hm40 : (st.mbarWaitLast.lookup 40).getD (-1) = ((q / 2 : Nat) : ℤ) - 1) :
    ∃ st', evalSimpleOps tid env M₀ [(0, q)] st (consBodyS wg isLead) =
      (stripRank (consIter (tid / 32) wg isLead q), [], st') ∧
      (st'.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = 44 * (q + 1) ∧
      (st'.wgIssued.lookup wg).getD 0 = 34 * (q + 1) ∧
      (st'.mbarWaitLast.lookup 0).getD (-1) = (((q + 2) / 2 : Nat) : ℤ) - 1 ∧
      (st'.mbarWaitLast.lookup 32).getD (-1) = (((q + 2) / 2 : Nat) : ℤ) - 1 ∧
      (st'.mbarWaitLast.lookup 8).getD (-1) = (((q + 1) / 2 : Nat) : ℤ) - 1 ∧
      (st'.mbarWaitLast.lookup 40).getD (-1) = (((q + 1) / 2 : Nat) : ℤ) - 1 := by
  have hts := eval_iter_terms (env := env) (M₀ := M₀) (k := q) hq
  obtain ⟨_, _, _, _, _, _, ht22, ht19, _, _, _, _, _, _,
    ht47, ht49, ht48, ht66, ht67, ht96, ht97, ht107, ht108⟩ := hts
  have hp2 : (q % 4) / 2 < 2 := by omega
  let bFullQ := if q % 2 = 0 then 0 else 8
  let bFullO := if q % 2 = 0 then 32 else 40
  let bEmptyO := if q % 2 = 0 then 48 else 56
  let bEmptyQ := if q % 2 = 0 then 16 else 24
  have hwaitQ : ∃ stA,
      evalSimpleOps tid env M₀ [(0, q)] st [.mbarWait 0 t47 t48, .mbarWait 8 t49 t48] =
        ([(.waitParity (mbarObjId bFullQ) ((q % 4) / 2), ((q / 2 : Nat) : ℤ))], [], stA) ∧
      stA.symCnts = st.symCnts ∧ stA.wgIssued = st.wgIssued ∧ stA.wgCommits = st.wgCommits ∧
      (stA.mbarWaitLast.lookup 0).getD (-1) = (((q + 2) / 2 : Nat) : ℤ) - 1 ∧
      (stA.mbarWaitLast.lookup 8).getD (-1) = (((q + 1) / 2 : Nat) : ℤ) - 1 ∧
      (stA.mbarWaitLast.lookup 32).getD (-1) = (((q + 1) / 2 : Nat) : ℤ) - 1 ∧
      (stA.mbarWaitLast.lookup 40).getD (-1) = ((q / 2 : Nat) : ℤ) - 1 := by
    by_cases hqe : q % 2 = 0
    · apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [evalSimpleOps_cons_mbarWait_hit (by simpa [hqe] using ht47) ht48 hp2 hm0 (cons_mbar_step_even hqe)]
        rw [evalSimpleOps_cons_mbarWait_skip (by simpa [hqe] using ht49)]
        simp [evalSimpleOps, bFullQ, hqe]; rfl
      · rfl
      · rfl
      · rfl
      · rw [lookup_updateAssoc_local]; simp
      · rw [lookup_updateAssoc_local]; simp [hm8]; omega
      · rw [lookup_updateAssoc_local]; simp [hm32]
      · rw [lookup_updateAssoc_local]; simp [hm40]
    · have hqo : q % 2 = 1 := by omega
      apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [evalSimpleOps_cons_mbarWait_skip (by simpa [hqo] using ht47)]
        rw [evalSimpleOps_cons_mbarWait_hit (by simpa [hqo] using ht49) ht48 hp2 hm8 (cons_mbar_step_odd hqo)]
        simp [evalSimpleOps, bFullQ, hqo]; rfl
      · rfl
      · rfl
      · rfl
      · rw [lookup_updateAssoc_local]; simp [hm0]; omega
      · rw [lookup_updateAssoc_local]; simp; omega
      · rw [lookup_updateAssoc_local]; simp [hm32]
      · rw [lookup_updateAssoc_local]; simp [hm40]
  obtain ⟨stA, hevA, hAsym, hAwg, hAcs, hAm0, hAm8, hAm32, hAm40⟩ := hwaitQ
  obtain ⟨stB, hevB, hBsw, hBwg, hBcs, hBmb⟩ :=
    evalSimpleOps_wgBatch (tid := tid) (wg := wg) (q := q) (slot0 := 1) (wOff := 44 * q) (gOff := 34 * q) (m := 8)
      (by rw [hAsym]; exact hsw) (by rw [hAwg]; exact hwg) rfl
  have hwaitO : ∃ stC,
      evalSimpleOps tid env M₀ [(0, q)] stB [.mbarWait 32 t66 t48, .mbarWait 40 t67 t48] =
        ([(.waitParity (mbarObjId bFullO) ((q % 4) / 2), ((q / 2 : Nat) : ℤ))], [], stC) ∧
      stC.symCnts = stB.symCnts ∧ stC.wgIssued = stB.wgIssued ∧ stC.wgCommits = stB.wgCommits ∧
      (stC.mbarWaitLast.lookup 0).getD (-1) = (((q + 2) / 2 : Nat) : ℤ) - 1 ∧
      (stC.mbarWaitLast.lookup 8).getD (-1) = (((q + 1) / 2 : Nat) : ℤ) - 1 ∧
      (stC.mbarWaitLast.lookup 32).getD (-1) = (((q + 2) / 2 : Nat) : ℤ) - 1 ∧
      (stC.mbarWaitLast.lookup 40).getD (-1) = (((q + 1) / 2 : Nat) : ℤ) - 1 := by
    by_cases hqe : q % 2 = 0
    · apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [evalSimpleOps_cons_mbarWait_hit (by simpa [hqe] using ht66) ht48 hp2 (by rw [hBmb]; exact hAm32) (cons_mbar_step_even hqe)]
        rw [evalSimpleOps_cons_mbarWait_skip (by simpa [hqe] using ht67)]
        simp [evalSimpleOps, bFullO, hqe]; rfl
      · rfl
      · rfl
      · rfl
      · rw [lookup_updateAssoc_local]; simp [hBmb, hAm0]
      · rw [lookup_updateAssoc_local]; simp [hBmb, hAm8]
      · rw [lookup_updateAssoc_local]; simp
      · rw [lookup_updateAssoc_local]; simp [hBmb, hAm40]; omega
    · have hqo : q % 2 = 1 := by omega
      apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [evalSimpleOps_cons_mbarWait_skip (by simpa [hqo] using ht66)]
        rw [evalSimpleOps_cons_mbarWait_hit (by simpa [hqo] using ht67) ht48 hp2 (by rw [hBmb]; exact hAm40) (cons_mbar_step_odd hqo)]
        simp [evalSimpleOps, bFullO, hqo]; rfl
      · rfl
      · rfl
      · rfl
      · rw [lookup_updateAssoc_local]; simp [hBmb, hAm0]
      · rw [lookup_updateAssoc_local]; simp [hBmb, hAm8]
      · rw [lookup_updateAssoc_local]; simp [hBmb, hAm32]; omega
      · rw [lookup_updateAssoc_local]; simp; omega
  obtain ⟨stC, hevC, hCsym, hCwg, hCcs, hCm0, hCm8, hCm32, hCm40⟩ := hwaitO
  obtain ⟨stD, hevD, hDsw, hDwg, hDcs, hDmb⟩ :=
    evalSimpleOps_wgBatch (tid := tid) (wg := wg) (q := q) (slot0 := 28) (wOff := 44 * q + 9) (gOff := 34 * q + 8) (m := 8)
      (by rw [hCsym]; exact hBsw) (by rw [hCwg]; exact hBwg) (by rw [hCcs, hBcs])
  have hmid1 : ∃ stE,
      evalSimpleOps tid env M₀ [(0, q)] stD [.wgWait wg 1, .warp 2, .wgWait wg 0, .warp 2] =
        ([(.waitParity (wgObjId wg (34 * q + 7)) 0, 0),
          (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 18 : Nat) : ℤ)),
          (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 18 : Nat) : ℤ)),
          (.waitParity (wgObjId wg (34 * q + 15)) 0, 0),
          (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 19 : Nat) : ℤ)),
          (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 19 : Nat) : ℤ))], [], stE) ∧
      (stE.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = 44 * q + 20 ∧
      (stE.wgIssued.lookup wg).getD 0 = 34 * q + 16 ∧
      (stE.wgCommits.lookup wg).getD [] = (34 * q + 16) :: (34 * q + 8) :: (st.wgCommits.lookup wg).getD [] ∧
      stE.mbarWaitLast = stC.mbarWaitLast := by
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [evalSimpleOps_cons_wgWait hDcs (m := 34 * q + 7) (by simp)]
      rw [evalSimpleOps_cons_warp (r := 44 * q + 18)]; swap; · omega
      rw [evalSimpleOps_cons_wgWait (m := 34 * q + 15) (cs := (34 * q + 16) :: (34 * q + 8) :: (st.wgCommits.lookup wg).getD [])]
      swap; · simpa [hAcs, Nat.add_assoc] using hDcs
      swap; · simp
      rw [evalSimpleOps_cons_warp (r := 44 * q + 19)]; swap; · rw [lookup_updateAssoc_local]; simp
      simp [evalSimpleOps]; rfl
    · rw [lookup_updateAssoc_local]; simp
    · omega
    · simpa [hAcs, Nat.add_assoc] using hDcs
    · exact hDmb
  obtain ⟨stE, hevE, hEsw, hEwg, hEcs, hEmb⟩ := hmid1
  obtain ⟨stF, hevF, hFsw, hFwg, hFcs, hFmb⟩ :=
    evalSimpleOps_wgBatch (tid := tid) (wg := wg) (q := q) (slot0 := 60) (wOff := 44 * q + 20) (gOff := 34 * q + 16) (m := 5)
      hEsw hEwg hEcs
  have hevBar5 : evalSimpleOps tid env M₀ [(0, q)] stF [.barSync 5 (.var (.iter 0))] =
      ([(.contrib (barObjId 5) 1, (q : ℤ)), (.waitRound (barObjId 5), (q : ℤ))], [], stF) := by
    rw [evalSimpleOps_cons_barSync (evalInt_iter0 (env := env) (M₀ := M₀) q)]; simp [evalSimpleOps]
  obtain ⟨stG, hevG, hGsw, hGwg, hGcs, hGmb⟩ :=
    evalSimpleOps_wgBatch (tid := tid) (wg := wg) (q := q) (slot0 := 79) (wOff := 44 * q + 26) (gOff := 34 * q + 21) (m := 8)
      (by omega) (by omega) hFcs
  have hmid2 : ∃ stH,
      evalSimpleOps tid env M₀ [(0, q)] stG
        ([.wgWait wg 1, .warp 2] ++ (if isLead then [.mbarArrive 48 t96 t22, .mbarArrive 56 t97 t19] else [])) =
        ([(.waitParity (wgObjId wg (34 * q + 20)) 0, 0),
          (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 35 : Nat) : ℤ)),
          (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 35 : Nat) : ℤ))] ++
         (if isLead then [(.contrib (mbarObjId bEmptyO) 1, ((q / 2 : Nat) : ℤ))] else []), [], stH) ∧
      (stH.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = 44 * q + 36 ∧
      (stH.wgIssued.lookup wg).getD 0 = 34 * q + 29 ∧
      (stH.wgCommits.lookup wg).getD [] = (34 * q + 29) :: (34 * q + 21) :: (34 * q + 16) :: (34 * q + 8) :: (st.wgCommits.lookup wg).getD [] ∧
      stH.mbarWaitLast = stC.mbarWaitLast := by
    have h12 : ∃ st12,
        evalSimpleOps tid env M₀ [(0, q)] stG [.wgWait wg 1, .warp 2] =
          ([(.waitParity (wgObjId wg (34 * q + 20)) 0, 0),
            (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 35 : Nat) : ℤ)),
            (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 35 : Nat) : ℤ))], [], st12) ∧
        (st12.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = 44 * q + 36 ∧
        (st12.wgIssued.lookup wg).getD 0 = 34 * q + 29 ∧
        (st12.wgCommits.lookup wg).getD [] = (34 * q + 29) :: (34 * q + 21) :: (34 * q + 16) :: (34 * q + 8) :: (st.wgCommits.lookup wg).getD [] ∧
        st12.mbarWaitLast = stC.mbarWaitLast := by
      apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [evalSimpleOps_cons_wgWait hGcs (m := 34 * q + 20) (by simp)]
        rw [evalSimpleOps_cons_warp (r := 44 * q + 35)]; swap; · omega
        simp [evalSimpleOps]; rfl
      · rw [lookup_updateAssoc_local]; simp
      · omega
      · simpa [Nat.add_assoc] using hGcs
      · rw [hGmb, hFmb, hEmb]
    obtain ⟨st12, hev12, g1, g2, g3, g4⟩ := h12
    have h3 : evalSimpleOps tid env M₀ [(0, q)] st12 (if isLead then [.mbarArrive 48 t96 t22, .mbarArrive 56 t97 t19] else []) =
        (if isLead then [(.contrib (mbarObjId bEmptyO) 1, ((q / 2 : Nat) : ℤ))] else [], [], st12) := by
      cases isLead
      · rfl
      · by_cases hqe : q % 2 = 0
        · simp only [↓reduceIte]
          rw [evalSimpleOps_cons_mbarArrive_hit (nVal := ((q / 2 : Nat) : ℤ)) (by simpa [hqe] using ht96) (by rw [ht22]; congr 2; omega)]
          rw [evalSimpleOps_cons_mbarArrive_skip (by simpa [hqe] using ht97)]
          simp [evalSimpleOps, bEmptyO, hqe]
        · have hqo : q % 2 = 1 := by omega
          simp only [↓reduceIte]
          rw [evalSimpleOps_cons_mbarArrive_skip (by simpa [hqo] using ht96)]
          rw [evalSimpleOps_cons_mbarArrive_hit (by simpa [hqo] using ht97) ht19]
          simp [evalSimpleOps, bEmptyO, hqo]
    exact ⟨st12, by simpa using evalSimpleOps_append_eq hev12 h3, g1, g2, g3, g4⟩
  obtain ⟨stH, hevH, hHsw, hHwg, hHcs, hHmb⟩ := hmid2
  obtain ⟨stI, hevI, hIsw, hIwg, hIcs, hImb⟩ :=
    evalSimpleOps_wgBatch (tid := tid) (wg := wg) (q := q) (slot0 := 109) (wOff := 44 * q + 36) (gOff := 34 * q + 29) (m := 5)
      hHsw hHwg hHcs
  have hend : ∃ stJ,
      evalSimpleOps tid env M₀ [(0, q)] stI
        ([.wgWait wg 1, .warp 2, .barSync (if wg = 1 then 9 else 10) (.var (.iter 0)),
          .barArrive (if wg = 1 then 6 else 7) (.var (.iter 0)), .wgWait wg 0, .warp 2] ++
         (if isLead then [.mbarArrive 16 t107 t22, .mbarArrive 24 t108 t19] else [])) =
        ([(.waitParity (wgObjId wg (34 * q + 28)) 0, 0),
          (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 42 : Nat) : ℤ)),
          (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 42 : Nat) : ℤ)),
          (.contrib (barObjId (if wg = 1 then 9 else 10)) 1, (q : ℤ)),
          (.waitRound (barObjId (if wg = 1 then 9 else 10)), (q : ℤ)),
          (.contrib (barObjId (if wg = 1 then 6 else 7)) 1, (q : ℤ)),
          (.waitParity (wgObjId wg (34 * q + 33)) 0, 0),
          (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 43 : Nat) : ℤ)),
          (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 43 : Nat) : ℤ))] ++
         (if isLead then [(.contrib (mbarObjId bEmptyQ) 1, ((q / 2 : Nat) : ℤ))] else []), [], stJ) ∧
      (stJ.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = 44 * (q + 1) ∧
      (stJ.wgIssued.lookup wg).getD 0 = 34 * (q + 1) ∧
      stJ.mbarWaitLast = stC.mbarWaitLast := by
    have h16 : ∃ st16,
        evalSimpleOps tid env M₀ [(0, q)] stI
          [.wgWait wg 1, .warp 2, .barSync (if wg = 1 then 9 else 10) (.var (.iter 0)),
           .barArrive (if wg = 1 then 6 else 7) (.var (.iter 0)), .wgWait wg 0, .warp 2] =
          ([(.waitParity (wgObjId wg (34 * q + 28)) 0, 0),
            (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 42 : Nat) : ℤ)),
            (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 42 : Nat) : ℤ)),
            (.contrib (barObjId (if wg = 1 then 9 else 10)) 1, (q : ℤ)),
            (.waitRound (barObjId (if wg = 1 then 9 else 10)), (q : ℤ)),
            (.contrib (barObjId (if wg = 1 then 6 else 7)) 1, (q : ℤ)),
            (.waitParity (wgObjId wg (34 * q + 33)) 0, 0),
            (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 43 : Nat) : ℤ)),
            (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 43 : Nat) : ℤ))], [], st16) ∧
        (st16.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = 44 * (q + 1) ∧
        (st16.wgIssued.lookup wg).getD 0 = 34 * (q + 1) ∧
        st16.mbarWaitLast = stC.mbarWaitLast := by
      apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
      · rw [evalSimpleOps_cons_wgWait hIcs (m := 34 * q + 28) (by simp)]
        rw [evalSimpleOps_cons_warp (r := 44 * q + 42)]; swap; · omega
        rw [evalSimpleOps_cons_barSync (evalInt_iter0 (env := env) (M₀ := M₀) q)]
        rw [evalSimpleOps_cons_barArrive (evalInt_iter0 (env := env) (M₀ := M₀) q)]
        rw [evalSimpleOps_cons_wgWait (m := 34 * q + 33) (cs := (34 * q + 29 + 5) :: (34 * q + 29) :: (34 * q + 21) :: (34 * q + 16) :: (34 * q + 8) :: (st.wgCommits.lookup wg).getD [])]
        swap; · exact hIcs
        swap; · simp
        rw [evalSimpleOps_cons_warp (r := 44 * q + 43)]; swap; · rw [lookup_updateAssoc_local]; simp
        simp [evalSimpleOps]; rfl
      · rw [lookup_updateAssoc_local]; simp; omega
      · omega
      · rw [hImb, hHmb]
    obtain ⟨st16, hev16, g1, g2, g3⟩ := h16
    have h7 : evalSimpleOps tid env M₀ [(0, q)] st16 (if isLead then [.mbarArrive 16 t107 t22, .mbarArrive 24 t108 t19] else []) =
        (if isLead then [(.contrib (mbarObjId bEmptyQ) 1, ((q / 2 : Nat) : ℤ))] else [], [], st16) := by
      cases isLead
      · rfl
      · by_cases hqe : q % 2 = 0
        · simp only [↓reduceIte]
          rw [evalSimpleOps_cons_mbarArrive_hit (nVal := ((q / 2 : Nat) : ℤ)) (by simpa [hqe] using ht107) (by rw [ht22]; congr 2; omega)]
          rw [evalSimpleOps_cons_mbarArrive_skip (by simpa [hqe] using ht108)]
          simp [evalSimpleOps, bEmptyQ, hqe]
        · have hqo : q % 2 = 1 := by omega
          simp only [↓reduceIte]
          rw [evalSimpleOps_cons_mbarArrive_skip (by simpa [hqo] using ht107)]
          rw [evalSimpleOps_cons_mbarArrive_hit (by simpa [hqo] using ht108) ht19]
          simp [evalSimpleOps, bEmptyQ, hqo]
    exact ⟨st16, by simpa using evalSimpleOps_append_eq hev16 h7, g1, g2, g3⟩
  obtain ⟨stJ, hevJ, hJsw, hJwg, hJmb⟩ := hend
  have hALL := evalSimpleOps_append_eq (evalSimpleOps_append_eq (evalSimpleOps_append_eq
    (evalSimpleOps_append_eq (evalSimpleOps_append_eq (evalSimpleOps_append_eq
    (evalSimpleOps_append_eq (evalSimpleOps_append_eq (evalSimpleOps_append_eq
    (evalSimpleOps_append_eq hevA hevB) hevC) hevD) hevE) hevF) hevBar5) hevG) hevH) hevI) hevJ
  refine ⟨stJ, ?_, hJsw, hJwg,
    by rw [hJmb]; exact hCm0, by rw [hJmb]; exact hCm32,
    by rw [hJmb]; exact hCm8, by rw [hJmb]; exact hCm40⟩
  have hbody_split : consBodyS wg isLead =
      ((((((((([.mbarWait 0 t47 t48, .mbarWait 8 t49 t48] ++ wgBatchS wg 8) ++
       [.mbarWait 32 t66 t48, .mbarWait 40 t67 t48]) ++ wgBatchS wg 8) ++
       [.wgWait wg 1, .warp 2, .wgWait wg 0, .warp 2]) ++ wgBatchS wg 5) ++
       [.barSync 5 (.var (.iter 0))]) ++ wgBatchS wg 8) ++
       ([.wgWait wg 1, .warp 2] ++ (if isLead then [.mbarArrive 48 t96 t22, .mbarArrive 56 t97 t19] else []))) ++
       wgBatchS wg 5) ++
       ([.wgWait wg 1, .warp 2, .barSync (if wg = 1 then 9 else 10) (.var (.iter 0)),
         .barArrive (if wg = 1 then 6 else 7) (.var (.iter 0)), .wgWait wg 0, .warp 2] ++
        (if isLead then [.mbarArrive 16 t107 t22, .mbarArrive 24 t108 t19] else [])) := by
    cases isLead <;> simp only [consBodyS, optL, List.flatten_cons, List.flatten_nil,
      List.append_assoc, List.append_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte]
  rw [hbody_split, hALL]
  have hiter_eq :
      (([(.waitParity (mbarObjId bFullQ) ((q % 4) / 2), ((q / 2 : Nat) : ℤ))] ++
        stripRank (wgBatchActs (tid / 32) wg q 1 (44 * q) (34 * q) 8)) ++
        [(.waitParity (mbarObjId bFullO) ((q % 4) / 2), ((q / 2 : Nat) : ℤ))]) ++
        stripRank (wgBatchActs (tid / 32) wg q 28 (44 * q + 9) (34 * q + 8) 8) ++
        [(.waitParity (wgObjId wg (34 * q + 7)) 0, 0),
         (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 18 : Nat) : ℤ)),
         (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 18 : Nat) : ℤ)),
         (.waitParity (wgObjId wg (34 * q + 15)) 0, 0),
         (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 19 : Nat) : ℤ)),
         (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 19 : Nat) : ℤ))] ++
        stripRank (wgBatchActs (tid / 32) wg q 60 (44 * q + 20) (34 * q + 16) 5) ++
        [(.contrib (barObjId 5) 1, (q : ℤ)), (.waitRound (barObjId 5), (q : ℤ))] ++
        stripRank (wgBatchActs (tid / 32) wg q 79 (44 * q + 26) (34 * q + 21) 8) ++
        ([(.waitParity (wgObjId wg (34 * q + 20)) 0, 0),
          (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 35 : Nat) : ℤ)),
          (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 35 : Nat) : ℤ))] ++
         if isLead then [(.contrib (mbarObjId bEmptyO) 1, ((q / 2 : Nat) : ℤ))] else []) ++
        stripRank (wgBatchActs (tid / 32) wg q 109 (44 * q + 36) (34 * q + 29) 5) ++
        ([(.waitParity (wgObjId wg (34 * q + 28)) 0, 0),
          (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 42 : Nat) : ℤ)),
          (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 42 : Nat) : ℤ)),
          (.contrib (barObjId (if wg = 1 then 9 else 10)) 1, (q : ℤ)),
          (.waitRound (barObjId (if wg = 1 then 9 else 10)), (q : ℤ)),
          (.contrib (barObjId (if wg = 1 then 6 else 7)) 1, (q : ℤ)),
          (.waitParity (wgObjId wg (34 * q + 33)) 0, 0),
          (.contrib (warpObjId (tid / 32) 2) 1, ((44 * q + 43 : Nat) : ℤ)),
          (.waitRound (warpObjId (tid / 32) 2), ((44 * q + 43 : Nat) : ℤ))] ++
         if isLead then [(.contrib (mbarObjId bEmptyQ) 1, ((q / 2 : Nat) : ℤ))] else []) =
      stripRank (consIter (tid / 32) wg isLead q) := by
    cases isLead <;> simp only [consIter, optL, List.flatten_cons, List.flatten_nil, bFullQ, bFullO,
      bEmptyO, bEmptyQ, symPair, stripRank, List.map_append, List.map_cons,
      List.map_nil, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rw [hiter_eq]

private theorem evalSimple_consGroup {tid wg n : Nat} {isLead : Bool}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} (hn_hi : n ≤ 26843547)
    (ht39 : evalInt env M₀ t39 = some (if 1 ≤ n then 1 else 0))
    (ht42 : 1 ≤ n → evalInt env M₀ t42 = some (n : ℤ)) :
    let res := evalSimple tid env M₀ [] {} (consGroupS wg isLead)
    res.1 = stripRank (consProg (tid / 32) wg isLead n) ∧ res.2.1 = [] := by
  have hne02 : warpObjId (tid / 32) 2 ≠ warpObjId (tid / 32) 0 := by simp [warpObjId]
  obtain ⟨st1, hev1, hsw1, hoth1, _, hwg1, _, hmb1⟩ := evalSimpleOps_commonPrefix (tid := tid) (env := env) (M₀ := M₀)
  have hpreOps : ∃ st2,
      evalSimpleOps tid env M₀ [] {} (commonPrefixS ++ [.barSync 0 (.const 0), .warp 0]) =
        (stripRank (commonPrefix (tid / 32)) ++
         [(.contrib (barObjId 0) 1, 0), (.waitRound (barObjId 0), 0),
          (.contrib (warpObjId (tid / 32) 0) 1, 3), (.waitRound (warpObjId (tid / 32) 0), 3)], [], st2) ∧
      (st2.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = 0 ∧
      st2.wgIssued = [] ∧ st2.mbarWaitLast = [] := by
    have htail : ∃ st2,
        evalSimpleOps tid env M₀ [] st1 [.barSync 0 (.const 0), .warp 0] =
          ([(.contrib (barObjId 0) 1, 0), (.waitRound (barObjId 0), 0),
            (.contrib (warpObjId (tid / 32) 0) 1, 3), (.waitRound (warpObjId (tid / 32) 0), 3)], [], st2) ∧
        (st2.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = 0 ∧
        st2.wgIssued = [] ∧ st2.mbarWaitLast = [] := by
      apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
      · rw [evalSimpleOps_cons_barSync (nVal := 0)]; swap; · exact evalInt_const _ _ 0
        rw [evalSimpleOps_cons_warp (r := 3)]; swap; · exact hsw1
        simp [evalSimpleOps]; rfl
      · rw [lookup_updateAssoc_local]; simp [hne02, hoth1 _ hne02]
      · exact hwg1
      · exact hmb1
    obtain ⟨st2, hevt, g1, g2, g3⟩ := htail
    exact ⟨st2, by simpa using evalSimpleOps_append_eq hev1 hevt, g1, g2, g3⟩
  obtain ⟨st2, hevPreOps, h2sw, h2wg, h2mb⟩ := hpreOps
  have hevPre := (evalSimple_map_op (tid := tid) (env := env) (M₀ := M₀) (iters := []) (st := {})
    (xs := commonPrefixS ++ [SimpleOp.barSync 0 (.const 0), SimpleOp.warp 0])).trans hevPreOps
  have hloop : ∃ stL, evalSimple tid env M₀ [] st2 [.loop0 t39 t42 (consBodyS wg isLead)] =
      ((List.range n).flatMap (fun q => stripRank (consIter (tid / 32) wg isLead q)), [], stL) := by
    by_cases hn1 : 1 ≤ n
    · have hg1 : evalInt env M₀ t39 = some 1 := by simpa [hn1] using ht39
      rw [evalSimple_loop0_true hg1 (ht42 hn1)]
      let Inv : Nat → DynEvalState → Prop := fun q st =>
        (st.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = 44 * q ∧
        (st.wgIssued.lookup wg).getD 0 = 34 * q ∧
        (st.mbarWaitLast.lookup 0).getD (-1) = (((q + 1) / 2 : Nat) : ℤ) - 1 ∧
        (st.mbarWaitLast.lookup 32).getD (-1) = (((q + 1) / 2 : Nat) : ℤ) - 1 ∧
        (st.mbarWaitLast.lookup 8).getD (-1) = ((q / 2 : Nat) : ℤ) - 1 ∧
        (st.mbarWaitLast.lookup 40).getD (-1) = ((q / 2 : Nat) : ℤ) - 1
      have h0 : Inv 0 st2 :=
        ⟨h2sw, by simp [h2wg], by simp [h2mb], by simp [h2mb], by simp [h2mb], by simp [h2mb]⟩
      obtain ⟨stL, hfold, _⟩ := foldl_range_spec (m := n)
        (f := fun q st => evalSimpleOps tid env M₀ [(0, q)] st (consBodyS wg isLead))
        (act := fun q => stripRank (consIter (tid / 32) wg isLead q))
        (cop := fun _ => ([] : List (List (SyncAct × ℤ)))) h0
        (fun q hq st ⟨h1, h2, h3, h4, h5, h6⟩ => by
          obtain ⟨st', hev, g1, g2, g3, g4, g5, g6⟩ :=
            evalSimpleOps_consBody (tid := tid) (wg := wg) (isLead := isLead) (by omega) h1 h2 h3 h4 h5 h6
          exact ⟨st', hev, g1, g2, g3, g4, g5, g6⟩)
      exact ⟨stL, by rw [hfold]; simp⟩
    · have hn0 : n = 0 := by omega
      subst hn0
      exact ⟨st2, by rw [evalSimple_loop0_false (by simpa using ht39)]; rfl⟩
  obtain ⟨stL, hevL⟩ := hloop
  have hevE : evalSimple tid env M₀ [] stL (consEpilogueS.map SimpleItem.op) = (stripRank (consEpilogue n), [], stL) := by
    rw [evalSimple_map_op]; exact evalSimpleOps_consEpilogue
  have hfull := evalSimple_append_eq (evalSimple_append_eq hevPre hevL) hevE
  rw [show consGroupS wg isLead =
    ((commonPrefixS ++ [SimpleOp.barSync 0 (.const 0), SimpleOp.warp 0]).map SimpleItem.op ++
     [.loop0 t39 t42 (consBodyS wg isLead)]) ++ consEpilogueS.map SimpleItem.op from rfl, hfull]
  simp [consProg, symPair, stripRank, List.map_flatMap]

private theorem evalSimple_g3 {tid : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} :
    let res := evalSimple tid env M₀ [] {} g3Simple
    res.1 = stripRank (g3Prog (tid / 32)) ∧ res.2.1 = [] := by
  obtain ⟨st1, hev1, _, _, _, _, _, _⟩ := evalSimpleOps_commonPrefix (tid := tid) (env := env) (M₀ := M₀)
  have hev2 : evalSimpleOps tid env M₀ [] st1 [.barSync 0 (.const 0)] =
      ([(.contrib (barObjId 0) 1, 0), (.waitRound (barObjId 0), 0)], [], st1) := by
    rw [evalSimpleOps_cons_barSync (nVal := 0)]; swap; · exact evalInt_const _ _ 0
    simp [evalSimpleOps]
  dsimp only [g3Simple]
  rw [evalSimple_map_op, evalSimpleOps_append_eq hev1 hev2]
  simp [g3Prog, symPair, stripRank]

private theorem evalSimple_g2 {tid n : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (ht1 : 32 ≤ tid) (ht2 : tid < 64)
    (ht39 : evalInt env M₀ t39 = some (if 1 ≤ n then 1 else 0))
    (ht42 : 1 ≤ n → evalInt env M₀ t42 = some (n : ℤ)) :
    let res := evalSimple tid env M₀ [] {} g2Simple
    res.1 = stripRank (g2Prog n) ∧ res.2.1 = [] := by
  have hw1 : tid / 32 = 1 := by omega
  have hne01 : warpObjId 1 1 ≠ warpObjId 1 0 := by decide
  obtain ⟨st1, hev1, _, hoth1, _, _, _, _⟩ := evalSimpleOps_commonPrefix (tid := tid) (env := env) (M₀ := M₀)
  have hev2 : evalSimpleOps tid env M₀ [] st1 [.barSync 0 (.const 0)] =
      ([(.contrib (barObjId 0) 1, 0), (.waitRound (barObjId 0), 0)], [], st1) := by
    rw [evalSimpleOps_cons_barSync (nVal := 0)]; swap; · exact evalInt_const _ _ 0
    simp [evalSimpleOps]
  have hevPre := (evalSimple_map_op (tid := tid) (env := env) (M₀ := M₀) (iters := []) (st := {})
    (xs := commonPrefixS ++ [SimpleOp.barSync 0 (.const 0)])).trans (evalSimpleOps_append_eq hev1 hev2)
  have hloop : ∃ stL, evalSimple tid env M₀ [] st1 [.loop0 t39 t42 g2BodyS] =
      ((List.range n).flatMap (fun q => stripRank (g2Iter q)), [], stL) := by
    by_cases hn1 : 1 ≤ n
    · rw [evalSimple_loop0_true (by simpa [hn1] using ht39) (ht42 hn1)]
      have h0 : (st1.symCnts.lookup (warpObjId 1 1)).getD 0 = 2 * 0 := by
        simpa [hw1] using hoth1 (warpObjId 1 1) (by rw [hw1]; exact hne01)
      obtain ⟨stL, hfold, _⟩ := foldl_range_spec (m := n)
        (Inv := fun q st => (st.symCnts.lookup (warpObjId 1 1)).getD 0 = 2 * q)
        (f := fun q st => evalSimpleOps tid env M₀ [(0, q)] st g2BodyS)
        (act := fun q => stripRank (g2Iter q))
        (cop := fun _ => ([] : List (List (SyncAct × ℤ)))) h0
        (fun q _ st hst => by
          apply Exists.intro; refine ⟨?_, ?_⟩
          · dsimp only [g2BodyS]
            rw [evalSimpleOps_cons_barArrive (evalInt_iter0 (env := env) (M₀ := M₀) q)]
            rw [evalSimpleOps_cons_barArrive (evalInt_iter0 (env := env) (M₀ := M₀) q)]
            rw [evalSimpleOps_cons_barSync (evalInt_iter0 (env := env) (M₀ := M₀) q)]
            rw [evalSimpleOps_cons_warp (r := 2 * q)]; swap; · rw [hw1]; exact hst
            rw [evalSimpleOps_cons_barSync (evalInt_iter0 (env := env) (M₀ := M₀) q)]
            rw [evalSimpleOps_cons_warp (r := 2 * q + 1)]; swap; · rw [hw1, lookup_updateAssoc_local]; simp
            simp [evalSimpleOps, g2Iter, hw1, symPair, stripRank]; rfl
          · rw [lookup_updateAssoc_local]; simp; omega)
      exact ⟨stL, by rw [hfold]; simp⟩
    · have hn0 : n = 0 := by omega
      subst hn0
      exact ⟨st1, by rw [evalSimple_loop0_false (by simpa using ht39)]; rfl⟩
  obtain ⟨stL, hevL⟩ := hloop
  dsimp only [g2Simple]
  rw [evalSimple_append_eq hevPre hevL]
  simp [g2Prog, hw1, symPair, stripRank, List.map_flatMap]

private theorem evalSimple_prodGroup {L : Launch ℝ} {M₀ : Mem ℝ} {sz : (memSpec (𝕜 := ℝ)).Sizes}
    {cuts : CutVal} {cid : Dim3} {tid n : Nat} {isLead : Bool}
    (htid : tid < 32) (hlead : isLead = true → tid = 0)
    (hSafe : SafeTmaLaunch L M₀ sz) (hn_hi : n ≤ 26843547)
    (ht4 : evalInt (cutThreadEnv cuts L cid tid) M₀ t4 = some (if 2 ≤ n then 1 else 0))
    (ht7 : 2 ≤ n → evalInt (cutThreadEnv cuts L cid tid) M₀ t7 = some ((n - 1 : Nat) : ℤ)) :
    let res := evalSimple tid (cutThreadEnv cuts L cid tid) M₀ [] {} (prodGroupS isLead)
    res.1 = stripRank (prodProg isLead n) ∧
    res.2.1 = if isLead then (List.range (numCopies n)).map (fun c => stripRank (copyProg c)) else [] := by
  have hw0 : tid / 32 = 0 := by omega
  have hne01 : warpObjId 0 1 ≠ warpObjId 0 0 := by decide
  obtain ⟨ht128, ht256, ht384, ht512⟩ := hSafe
  let env := cutThreadEnv cuts L cid tid
  have hb128 : ∀ iters, evalInt (iterListEnv env iters) M₀ (.var (.tmapBytes 128)) = some (10240 : Nat) :=
    fun _ => evalInt_tmapBytes ht128
  have hb256 : ∀ iters, evalInt (iterListEnv env iters) M₀ (.var (.tmapBytes 256)) = some (16384 : Nat) :=
    fun _ => evalInt_tmapBytes ht256
  have hb384 : ∀ iters, evalInt (iterListEnv env iters) M₀ (.var (.tmapBytes 384)) = some (16384 : Nat) :=
    fun _ => evalInt_tmapBytes ht384
  have hb512 : ∀ iters, evalInt (iterListEnv env iters) M₀ (.var (.tmapBytes 512)) = some (10240 : Nat) :=
    fun _ => evalInt_tmapBytes ht512
  have hpro : ∃ stP,
      evalSimpleOps tid env M₀ [] {} (prodPrologueS isLead) =
        (stripRank (prodPrologue isLead),
         if isLead then (List.range 10).map (fun c => stripRank (copyProg c)) else [], stP) ∧
      (stP.symCnts.lookup (warpObjId 0 1)).getD 0 = 16 ∧
      stP.copySeq = (if isLead then 10 else 0) ∧
      (stP.mbarWaitLast.lookup 16).getD (-1) = -1 ∧
      (stP.mbarWaitLast.lookup 48).getD (-1) = -1 ∧
      (stP.mbarWaitLast.lookup 24).getD (-1) = -1 ∧
      (stP.mbarWaitLast.lookup 56).getD (-1) = -1 := by
    obtain ⟨st0, hev0, _, hoth0, hcs0, _, _, hmb0⟩ := evalSimpleOps_commonPrefix (tid := tid) (env := env) (M₀ := M₀)
    have hsw0 : (st0.symCnts.lookup (warpObjId 0 1)).getD 0 = 0 := by
      simpa [hw0] using hoth0 (warpObjId 0 1) (by rw [hw0]; exact hne01)
    cases isLead with
    | false =>
      have hp1 : ∃ stA,
          evalSimpleOps tid env M₀ [] st0 [.warp 1, .warp 1, .warp 1, .warp 1, .barSync 0 (.const 0)] =
            (stripRank ((List.range 4).flatMap (fun j => symPair (warpObjId 0 1) (j : ℤ) 0) ++
              symPair (barObjId 0) 0 0), [], stA) ∧
          (stA.symCnts.lookup (warpObjId 0 1)).getD 0 = 4 ∧ stA.copySeq = 0 ∧ stA.mbarWaitLast = [] := by
        apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
        · rw [evalSimpleOps_cons_warp (r := 0)]; swap; · rw [hw0]; exact hsw0
          rw [evalSimpleOps_cons_warp (r := 1)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_warp (r := 2)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_warp (r := 3)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_barSync (nVal := 0)]; swap; · exact evalInt_const _ _ 0
          simp [evalSimpleOps, hw0, show List.range 4 = [0, 1, 2, 3] by rfl, symPair, stripRank]; rfl
        · rw [lookup_updateAssoc_local]; simp
        · exact hcs0
        · exact hmb0
      obtain ⟨stA, hevA, hAsw, hAcs, hAmb⟩ := hp1
      have hp2 : ∃ stB,
          evalSimpleOps tid env M₀ [] stA
            [.mbarWait 16 (.const 1) (.const 1), .warp 1, .warp 1, .warp 1, .warp 1, .warp 1, .warp 1] =
            (stripRank ([(.waitParity (mbarObjId 16) 1, -1, 0)] ++
              (List.range 6).flatMap (fun j => symPair (warpObjId 0 1) ((4 + j : Nat) : ℤ) 0)), [], stB) ∧
          (stB.symCnts.lookup (warpObjId 0 1)).getD 0 = 10 ∧ stB.copySeq = 0 ∧
          (stB.mbarWaitLast.lookup 16).getD (-1) = -1 ∧ (stB.mbarWaitLast.lookup 48).getD (-1) = -1 ∧
          (stB.mbarWaitLast.lookup 24).getD (-1) = -1 ∧ (stB.mbarWaitLast.lookup 56).getD (-1) = -1 := by
        apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [evalSimpleOps_cons_mbarWait_hit (p := 1) (prev := -1) (ph := -1)
            (evalInt_const _ _ 1) (evalInt_const _ _ 1) (by decide) (by simp [hAmb]) (by decide)]
          rw [evalSimpleOps_cons_warp (r := 4)]; swap; · rw [hw0]; exact hAsw
          rw [evalSimpleOps_cons_warp (r := 5)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_warp (r := 6)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_warp (r := 7)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_warp (r := 8)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_warp (r := 9)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          simp [evalSimpleOps, hw0, show List.range 6 = [0, 1, 2, 3, 4, 5] by rfl, symPair, stripRank]; rfl
        · rw [lookup_updateAssoc_local]; simp
        · exact hAcs
        · rw [lookup_updateAssoc_local]; simp
        · rw [lookup_updateAssoc_local]; simp [hAmb]
        · rw [lookup_updateAssoc_local]; simp [hAmb]
        · rw [lookup_updateAssoc_local]; simp [hAmb]
      obtain ⟨stB, hevB, hBsw, hBcs, hBm16, hBm48, hBm24, hBm56⟩ := hp2
      have hp3 : ∃ stP,
          evalSimpleOps tid env M₀ [] stB
            [.mbarWait 48 (.const 1) (.const 1), .warp 1, .warp 1, .warp 1, .warp 1, .warp 1, .warp 1] =
            (stripRank ([(.waitParity (mbarObjId 48) 1, -1, 0)] ++
              (List.range 6).flatMap (fun j => symPair (warpObjId 0 1) ((10 + j : Nat) : ℤ) 0)), [], stP) ∧
          (stP.symCnts.lookup (warpObjId 0 1)).getD 0 = 16 ∧ stP.copySeq = 0 ∧
          (stP.mbarWaitLast.lookup 16).getD (-1) = -1 ∧ (stP.mbarWaitLast.lookup 48).getD (-1) = -1 ∧
          (stP.mbarWaitLast.lookup 24).getD (-1) = -1 ∧ (stP.mbarWaitLast.lookup 56).getD (-1) = -1 := by
        apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [evalSimpleOps_cons_mbarWait_hit (p := 1) (prev := -1) (ph := -1)
            (evalInt_const _ _ 1) (evalInt_const _ _ 1) (by decide) hBm48 (by decide)]
          rw [evalSimpleOps_cons_warp (r := 10)]; swap; · rw [hw0]; exact hBsw
          rw [evalSimpleOps_cons_warp (r := 11)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_warp (r := 12)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_warp (r := 13)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_warp (r := 14)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_warp (r := 15)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
          simp [evalSimpleOps, hw0, show List.range 6 = [0, 1, 2, 3, 4, 5] by rfl, symPair, stripRank]; rfl
        · rw [lookup_updateAssoc_local]; simp
        · exact hBcs
        · rw [lookup_updateAssoc_local]; simp [hBm16]
        · rw [lookup_updateAssoc_local]; simp
        · rw [lookup_updateAssoc_local]; simp [hBm24]
        · rw [lookup_updateAssoc_local]; simp [hBm56]
      obtain ⟨stP, hevC, g1, g2, g3, g4, g5, g6⟩ := hp3
      have hALL := evalSimpleOps_append_eq (evalSimpleOps_append_eq (evalSimpleOps_append_eq hev0 hevA) hevB) hevC
      refine ⟨stP, ?_, g1, g2, g3, g4, g5, g6⟩
      have hsp : prodPrologueS false =
          ((commonPrefixS ++ [.warp 1, .warp 1, .warp 1, .warp 1, .barSync 0 (.const 0)]) ++
           [.mbarWait 16 (.const 1) (.const 1), .warp 1, .warp 1, .warp 1, .warp 1, .warp 1, .warp 1]) ++
          [.mbarWait 48 (.const 1) (.const 1), .warp 1, .warp 1, .warp 1, .warp 1, .warp 1, .warp 1] := rfl
      rw [hsp, hALL]
      simp [prodPrologue, optL, List.flatten_cons, List.flatten_nil, hw0, show List.range 4 = [0, 1, 2, 3] by rfl,
        show List.range 6 = [0, 1, 2, 3, 4, 5] by rfl, symPair, stripRank]
    | true =>
      have ht0 : tid = 0 := hlead rfl; subst ht0
      have hp1 : ∃ stA,
          evalSimpleOps 0 env M₀ [] st0 [.warp 1, .warp 1, .warp 1, .warp 1, .barSync 0 (.const 0)] =
            (stripRank ((List.range 4).flatMap (fun j => symPair (warpObjId 0 1) (j : ℤ) 0) ++
              symPair (barObjId 0) 0 0), [], stA) ∧
          (stA.symCnts.lookup (warpObjId 0 1)).getD 0 = 4 ∧ stA.copySeq = 0 ∧ stA.mbarWaitLast = [] := by
        apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
        · rw [evalSimpleOps_cons_warp (r := 0)]; swap; · exact hsw0
          rw [evalSimpleOps_cons_warp (r := 1)]; swap; · rw [lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_warp (r := 2)]; swap; · rw [lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_warp (r := 3)]; swap; · rw [lookup_updateAssoc_local]; simp
          rw [evalSimpleOps_cons_barSync (nVal := 0)]; swap; · exact evalInt_const _ _ 0
          simp [evalSimpleOps, show List.range 4 = [0, 1, 2, 3] by rfl, symPair, stripRank]; rfl
        · rw [lookup_updateAssoc_local]; simp
        · exact hcs0
        · exact hmb0
      obtain ⟨stA, hevA, hAsw, hAcs, hAmb⟩ := hp1
      have hstepTma : ∀ (st : DynEvalState) (b r c bytes : Nat) (bt : SymTerm),
          (st.symCnts.lookup (warpObjId 0 1)).getD 0 = r → st.copySeq = c →
          evalInt (iterListEnv env []) M₀ bt = some (bytes : ℤ) → 1 ≤ bytes →
          ∃ st', evalSimpleOps 0 env M₀ [] st [.warp 1, .tmaLoad b (.const 1) bt (.const 0)] =
            ([(.contrib (warpObjId 0 1) 1, (r : ℤ)), (.waitRound (warpObjId 0 1), (r : ℤ)),
              (.contrib (copyObjId (Nat.pair 0 c)) 1, 0)],
             [[(.waitParity (copyObjId (Nat.pair 0 c)) 0, 0), (.contrib (mbarObjId b) bytes, 0)]], st') ∧
          (st'.symCnts.lookup (warpObjId 0 1)).getD 0 = r + 1 ∧ st'.copySeq = c + 1 ∧
          st'.mbarWaitLast = st.mbarWaitLast := by
        intro st b r c bytes bt hr hc hb hbp
        apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
        · rw [evalSimpleOps_cons_warp (r := r)]; swap; · exact hr
          rw [evalSimpleOps_cons_tmaLoad_hit (evalInt_const _ _ 1) hb hbp (evalInt_const _ _ 0)]
          simp [evalSimpleOps, hc]; rfl
        · rw [lookup_updateAssoc_local]; simp
        · simp [hc]
        · rfl
      have hstepWaitArr : ∀ (st : DynEvalState) (bw ba r c : Nat),
          (st.mbarWaitLast.lookup bw).getD (-1) = -1 →
          (st.symCnts.lookup (warpObjId 0 1)).getD 0 = r → st.copySeq = c →
          ∃ st', evalSimpleOps 0 env M₀ [] st [.mbarWait bw (.const 1) (.const 1), .warp 1, .mbarArrive ba (.const 1) (.const 0)] =
            ([(.waitParity (mbarObjId bw) 1, -1),
              (.contrib (warpObjId 0 1) 1, (r : ℤ)), (.waitRound (warpObjId 0 1), (r : ℤ)),
              (.contrib (mbarObjId ba) 1, 0)], [], st') ∧
          (st'.symCnts.lookup (warpObjId 0 1)).getD 0 = r + 1 ∧ st'.copySeq = c ∧
          st'.mbarWaitLast = updateAssoc bw (-1) st.mbarWaitLast := by
        intro st bw ba r c hmb hr hc
        apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
        · rw [evalSimpleOps_cons_mbarWait_hit (p := 1) (prev := -1) (ph := -1)
            (evalInt_const _ _ 1) (evalInt_const _ _ 1) (by decide) hmb (by decide)]
          rw [evalSimpleOps_cons_warp (r := r)]; swap; · exact hr
          rw [evalSimpleOps_cons_mbarArrive_hit (evalInt_const _ _ 1) (evalInt_const _ _ 0)]
          simp [evalSimpleOps]; rfl
        · rw [lookup_updateAssoc_local]; simp
        · exact hc
        · rfl
      obtain ⟨s1, e1, w1, c1, m1⟩ := hstepWaitArr stA 16 0 4 0 (by simp [hAmb]) hAsw hAcs
      obtain ⟨s2, e2, w2, c2, m2⟩ := hstepTma s1 0 5 0 16384 (.var (.tmapBytes 256)) w1 c1 (hb256 []) (by decide)
      obtain ⟨s3, e3, w3, c3, m3⟩ := hstepTma s2 0 6 1 16384 (.var (.tmapBytes 256)) w2 c2 (hb256 []) (by decide)
      obtain ⟨s4, e4, w4, c4, m4⟩ := hstepTma s3 0 7 2 10240 (.var (.tmapBytes 128)) w3 c3 (hb128 []) (by decide)
      obtain ⟨s5, e5, w5, c5, m5⟩ := hstepTma s4 0 8 3 10240 (.var (.tmapBytes 128)) w4 c4 (hb128 []) (by decide)
      obtain ⟨s6, e6, w6, c6, m6⟩ := hstepTma s5 0 9 4 320 (.const 320) w5 c5 (evalInt_const _ _ (320 : Nat)) (by decide)
      have hm6 : s6.mbarWaitLast = updateAssoc 16 (-1) stA.mbarWaitLast := by rw [m6, m5, m4, m3, m2, m1]
      obtain ⟨s7, e7, w7, c7, m7⟩ := hstepWaitArr s6 48 32 10 5 (by rw [hm6, lookup_updateAssoc_local]; simp [hAmb]) w6 c6
      obtain ⟨s8, e8, w8, c8, m8⟩ := hstepTma s7 32 11 5 16384 (.var (.tmapBytes 384)) w7 c7 (hb384 []) (by decide)
      obtain ⟨s9, e9, w9, c9, m9⟩ := hstepTma s8 32 12 6 16384 (.var (.tmapBytes 384)) w8 c8 (hb384 []) (by decide)
      obtain ⟨s10, e10, w10, c10, m10⟩ := hstepTma s9 32 13 7 10240 (.var (.tmapBytes 512)) w9 c9 (hb512 []) (by decide)
      obtain ⟨s11, e11, w11, c11, m11⟩ := hstepTma s10 32 14 8 10240 (.var (.tmapBytes 512)) w10 c10 (hb512 []) (by decide)
      obtain ⟨stP, e12, w12, c12, m12⟩ := hstepTma s11 32 15 9 320 (.const 320) w11 c11 (evalInt_const _ _ (320 : Nat)) (by decide)
      have hmP : stP.mbarWaitLast = updateAssoc 48 (-1) (updateAssoc 16 (-1) stA.mbarWaitLast) := by
        rw [m12, m11, m10, m9, m8, m7, hm6]
      have hALL := evalSimpleOps_append_eq (evalSimpleOps_append_eq (evalSimpleOps_append_eq
        (evalSimpleOps_append_eq (evalSimpleOps_append_eq (evalSimpleOps_append_eq
        (evalSimpleOps_append_eq (evalSimpleOps_append_eq (evalSimpleOps_append_eq
        (evalSimpleOps_append_eq (evalSimpleOps_append_eq (evalSimpleOps_append_eq
        (evalSimpleOps_append_eq hev0 hevA) e1) e2) e3) e4) e5) e6) e7) e8) e9) e10) e11) e12
      refine ⟨stP, ?_, w12, c12,
        by rw [hmP, lookup_updateAssoc_local, lookup_updateAssoc_local]; simp,
        by rw [hmP, lookup_updateAssoc_local]; simp,
        by rw [hmP, lookup_updateAssoc_local, lookup_updateAssoc_local]; simp [hAmb],
        by rw [hmP, lookup_updateAssoc_local, lookup_updateAssoc_local]; simp [hAmb]⟩
      have hsp : prodPrologueS true =
          ((((((((((((commonPrefixS ++ [.warp 1, .warp 1, .warp 1, .warp 1, .barSync 0 (.const 0)]) ++
            [.mbarWait 16 (.const 1) (.const 1), .warp 1, .mbarArrive 0 (.const 1) (.const 0)]) ++
            [.warp 1, .tmaLoad 0 (.const 1) (.var (.tmapBytes 256)) (.const 0)]) ++
            [.warp 1, .tmaLoad 0 (.const 1) (.var (.tmapBytes 256)) (.const 0)]) ++
            [.warp 1, .tmaLoad 0 (.const 1) (.var (.tmapBytes 128)) (.const 0)]) ++
            [.warp 1, .tmaLoad 0 (.const 1) (.var (.tmapBytes 128)) (.const 0)]) ++
            [.warp 1, .tmaLoad 0 (.const 1) (.const 320) (.const 0)]) ++
            [.mbarWait 48 (.const 1) (.const 1), .warp 1, .mbarArrive 32 (.const 1) (.const 0)]) ++
            [.warp 1, .tmaLoad 32 (.const 1) (.var (.tmapBytes 384)) (.const 0)]) ++
            [.warp 1, .tmaLoad 32 (.const 1) (.var (.tmapBytes 384)) (.const 0)]) ++
            [.warp 1, .tmaLoad 32 (.const 1) (.var (.tmapBytes 512)) (.const 0)]) ++
            [.warp 1, .tmaLoad 32 (.const 1) (.var (.tmapBytes 512)) (.const 0)]) ++
            [.warp 1, .tmaLoad 32 (.const 1) (.const 320) (.const 0)] := rfl
      rw [hsp, hALL]
      simp [prodPrologue, optL, List.flatten_cons, List.flatten_nil,
        show List.range 4 = [0, 1, 2, 3] by rfl,
        show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] by rfl, copyProg, symPair, stripRank]
  obtain ⟨stP, hevPOps, hPsw, hPcs, hPm16, hPm48, hPm24, hPm56⟩ := hpro
  have hevP := (evalSimple_map_op (tid := tid) (env := env) (M₀ := M₀) (iters := []) (st := {})
    (xs := prodPrologueS isLead)).trans hevPOps
  by_cases hn2 : 2 ≤ n
  · have hg1 : evalInt env M₀ t4 = some 1 := by simpa [hn2] using ht4
    have hloop_eq := evalSimple_loop0_true (tid := tid) (body := prodBodyS isLead) (st := stP) hg1 (ht7 hn2)
    let Inv : Nat → DynEvalState → Prop := fun k st =>
      (st.symCnts.lookup (warpObjId 0 1)).getD 0 = 16 + 8 * k ∧
      st.copySeq = (if isLead then 10 + 6 * k else 0) ∧
      (st.mbarWaitLast.lookup 16).getD (-1) = ((k / 2 : Nat) : ℤ) - 1 ∧
      (st.mbarWaitLast.lookup 48).getD (-1) = ((k / 2 : Nat) : ℤ) - 1 ∧
      (st.mbarWaitLast.lookup 24).getD (-1) = (((k - 1) / 2 : Nat) : ℤ) - 1 ∧
      (st.mbarWaitLast.lookup 56).getD (-1) = (((k - 1) / 2 : Nat) : ℤ) - 1
    have h0 : Inv 0 stP := ⟨hPsw, by simpa using hPcs, hPm16, hPm48, hPm24, hPm56⟩
    let copyBatch : Nat → List (List (SyncAct × ℤ)) := fun k =>
      if isLead then (List.range 6).map (fun j => stripRank (copyProg (10 + 6 * k + j))) else []
    have hstep : ∀ k < n - 1, ∀ st, Inv k st →
        ∃ st', evalSimpleOps tid env M₀ [(0, k)] st (prodBodyS isLead) =
          (stripRank (prodIter isLead k), copyBatch k, st') ∧ Inv (k + 1) st' := by
      intro k hk st ⟨hsw, hcs, hm16, hm48, hm24, hm56⟩
      have hts := eval_iter_terms (env := env) (M₀ := M₀) (k := k) (by omega)
      obtain ⟨ht12, ht15, ht14, ht18, ht21, ht20, ht22, _, ht29, ht30, ht32_32, ht32_40, ht35, ht36, _⟩ := hts
      set p : Nat := if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0
      have hp2 : p < 2 := by dsimp [p]; split_ifs <;> omega
      have ht14' : evalInt (iterListEnv env [(0, k)]) M₀ t14 = some (p : ℤ) := by
        rw [ht14]; dsimp [p]; split_ifs <;> rfl
      let ph : ℤ := if k % 2 = 1 then (k / 2 : ℤ) else ((k / 2 : ℤ) - 1)
      let bEmptyQ := if k % 2 = 1 then 16 else 24
      let bFullQ := if k % 2 = 1 then 0 else 8
      let bEmptyO := if k % 2 = 1 then 48 else 56
      let bFullO := if k % 2 = 1 then 32 else 40
      let rFull : ℤ := if k % 2 = 1 then ((k / 2 + 1 : Nat) : ℤ) else ((k / 2 : Nat) : ℤ)
      have hwaitQ : ∃ st1,
          evalSimpleOps tid env M₀ [(0, k)] st [.mbarWait 16 t12 t14, .mbarWait 24 t15 t14] =
            ([(.waitParity (mbarObjId bEmptyQ) p, ph)], [], st1) ∧
          st1.symCnts = st.symCnts ∧ st1.copySeq = st.copySeq ∧
          (st1.mbarWaitLast.lookup 16).getD (-1) = (((k + 1) / 2 : Nat) : ℤ) - 1 ∧
          (st1.mbarWaitLast.lookup 24).getD (-1) = ((k / 2 : Nat) : ℤ) - 1 ∧
          (st1.mbarWaitLast.lookup 48).getD (-1) = ((k / 2 : Nat) : ℤ) - 1 ∧
          (st1.mbarWaitLast.lookup 56).getD (-1) = (((k - 1) / 2 : Nat) : ℤ) - 1 := by
        by_cases hke : k % 2 = 0
        · apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [evalSimpleOps_cons_mbarWait_skip (by simpa [hke] using ht12)]
            rw [evalSimpleOps_cons_mbarWait_hit (by simpa [hke] using ht15) ht14' hp2 hm24 (prod_mbar_step_even hke)]
            simp [evalSimpleOps, bEmptyQ, ph, hke]; rfl
          · rfl
          · rfl
          · rw [lookup_updateAssoc_local]; simp [hm16]; omega
          · rw [lookup_updateAssoc_local]; simp
          · rw [lookup_updateAssoc_local]; simp [hm48]
          · rw [lookup_updateAssoc_local]; simp [hm56]
        · have hko : k % 2 = 1 := by omega
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [evalSimpleOps_cons_mbarWait_hit (by simpa [hko] using ht12) ht14' hp2 hm16 (prod_mbar_step_odd hko)]
            rw [evalSimpleOps_cons_mbarWait_skip (by simpa [hko] using ht15)]
            simp [evalSimpleOps, bEmptyQ, ph, hko]; rfl
          · rfl
          · rfl
          · rw [lookup_updateAssoc_local]; simp; omega
          · rw [lookup_updateAssoc_local]; simp [hm24]; omega
          · rw [lookup_updateAssoc_local]; simp [hm48]
          · rw [lookup_updateAssoc_local]; simp [hm56]
      obtain ⟨st1, hev1, h1sym, h1cs, h1m16, h1m24, h1m48, h1m56⟩ := hwaitQ
      have hQrest : ∃ st2,
          evalSimpleOps tid env M₀ [(0, k)] st1 (prodBodyQRestS isLead) =
          (stripRank (List.flatten [
            symPair (warpObjId 0 1) (16 + 8 * k + 0 : Nat) 0,
            optL isLead [(.contrib (mbarObjId bFullQ) 1, rFull, 0)],
            symPair (warpObjId 0 1) (16 + 8 * k + 1 : Nat) 0,
            optL isLead [(.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + 0))) 1, 0, 0)],
            symPair (warpObjId 0 1) (16 + 8 * k + 2 : Nat) 0,
            optL isLead [(.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + 1))) 1, 0, 0)],
            symPair (warpObjId 0 1) (16 + 8 * k + 3 : Nat) 0,
            optL isLead [(.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + 2))) 1, 0, 0)]]),
           if isLead then [stripRank (copyProg (10 + 6 * k + 0)), stripRank (copyProg (10 + 6 * k + 1)), stripRank (copyProg (10 + 6 * k + 2))] else [],
           st2) ∧
          (st2.symCnts.lookup (warpObjId 0 1)).getD 0 = 16 + 8 * k + 4 ∧
          st2.copySeq = (if isLead then 10 + 6 * k + 3 else 0) ∧
          st2.mbarWaitLast = st1.mbarWaitLast := by
        cases isLead with
        | false =>
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [prodBodyQRestS, optL, Bool.false_eq_true, ↓reduceIte]
            rw [evalSimpleOps_cons_warp (r := 16 + 8 * k)]; swap; · rw [hw0, h1sym]; exact hsw
            rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 1)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
            rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 2)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
            rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 3)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
            simp [evalSimpleOps, List.flatten_cons, List.flatten_nil, hw0, symPair, stripRank, Nat.add_assoc]; rfl
          · rw [lookup_updateAssoc_local]; simp; omega
          · rw [h1cs]; simpa using hcs
          · rfl
        | true =>
          have ht0 : tid = 0 := hlead rfl; subst ht0
          have hcs1 : st1.copySeq = 10 + 6 * k := by rw [h1cs]; simpa using hcs
          have hcp : ∀ j < 3, stripRank (copyProg (10 + 6 * k + j)) =
              [(.waitParity (copyObjId (Nat.pair 0 (10 + 6 * k + j))) 0, 0),
               (.contrib (mbarObjId bFullQ) (if j < 2 then 10240 else 320), rFull)] := by
            intro j hj
            have h1 : ¬(10 + 6 * k + j < 5) := by omega
            have h2 : ¬(10 + 6 * k + j < 10) := by omega
            have hdiv : (10 + 6 * k + j - 10) / 6 = k := by omega
            have hmod : (10 + 6 * k + j - 10) % 6 = j := by omega
            simp [copyProg, h1, h2, hdiv, hmod, hj, bFullQ, rFull, stripRank]
          by_cases hke : k % 2 = 0
          · have ht22' : evalInt (iterListEnv env [(0, k)]) M₀ t22 = some rFull := by
              rw [ht22]; dsimp [rFull]; simp [hke]; omega
            apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [prodBodyQRestS, optL, ↓reduceIte]
              rw [hcp 0 (by decide), hcp 1 (by decide), hcp 2 (by decide)]
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k)]; swap; · rw [h1sym]; exact hsw
              rw [evalSimpleOps_cons_mbarArrive_skip (by simpa [hke] using ht18)]
              rw [evalSimpleOps_cons_mbarArrive_hit (by simpa [hke] using ht21) ht22']
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 1)]; swap; · rw [lookup_updateAssoc_local]; simp
              rw [evalSimpleOps_cons_tmaLoad_skip (by simpa [hke] using ht18)]
              rw [evalSimpleOps_cons_tmaLoad_hit (by simpa [hke] using ht21) (hb128 [(0, k)]) (by decide) ht22']
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 2)]; swap; · rw [lookup_updateAssoc_local]; simp
              rw [evalSimpleOps_cons_tmaLoad_skip (by simpa [hke] using ht18)]
              rw [evalSimpleOps_cons_tmaLoad_hit (by simpa [hke] using ht21) (hb128 [(0, k)]) (by decide) ht22']
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 3)]; swap; · rw [lookup_updateAssoc_local]; simp
              rw [evalSimpleOps_cons_tmaLoad_skip (by simpa [hke] using ht18)]
              rw [evalSimpleOps_cons_tmaLoad_hit (bytes := 320) (by simpa [hke] using ht21) (evalInt_const _ _ 320) (by decide) ht22']
              simp [evalSimpleOps, List.flatten_cons, List.flatten_nil, hcs1, bFullQ, rFull, hke, symPair, stripRank, Nat.add_assoc]; rfl
            · rw [lookup_updateAssoc_local]; simp; omega
            · simp [hcs1]; omega
            · rfl
          · have hko : k % 2 = 1 := by omega
            apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [prodBodyQRestS, optL, ↓reduceIte]
              rw [hcp 0 (by decide), hcp 1 (by decide), hcp 2 (by decide)]
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k)]; swap; · rw [h1sym]; exact hsw
              rw [evalSimpleOps_cons_mbarArrive_hit (by simpa [hko] using ht18) ht20]
              rw [evalSimpleOps_cons_mbarArrive_skip (by simpa [hko] using ht21)]
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 1)]; swap; · rw [lookup_updateAssoc_local]; simp
              rw [evalSimpleOps_cons_tmaLoad_hit (by simpa [hko] using ht18) (hb128 [(0, k)]) (by decide) ht20]
              rw [evalSimpleOps_cons_tmaLoad_skip (by simpa [hko] using ht21)]
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 2)]; swap; · rw [lookup_updateAssoc_local]; simp
              rw [evalSimpleOps_cons_tmaLoad_hit (by simpa [hko] using ht18) (hb128 [(0, k)]) (by decide) ht20]
              rw [evalSimpleOps_cons_tmaLoad_skip (by simpa [hko] using ht21)]
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 3)]; swap; · rw [lookup_updateAssoc_local]; simp
              rw [evalSimpleOps_cons_tmaLoad_hit (bytes := 320) (by simpa [hko] using ht18) (evalInt_const _ _ 320) (by decide) ht20]
              rw [evalSimpleOps_cons_tmaLoad_skip (by simpa [hko] using ht21)]
              simp [evalSimpleOps, List.flatten_cons, List.flatten_nil, hcs1, bFullQ, rFull, hko, symPair, stripRank, Nat.add_assoc]; rfl
            · rw [lookup_updateAssoc_local]; simp; omega
            · simp [hcs1]; omega
            · rfl
      obtain ⟨st2, hev2, h2sw, h2cs, h2mb⟩ := hQrest
      have hwaitO : ∃ st3,
          evalSimpleOps tid env M₀ [(0, k)] st2 [.mbarWait 48 t29 t14, .mbarWait 56 t30 t14] =
            ([(.waitParity (mbarObjId bEmptyO) p, ph)], [], st3) ∧
          st3.symCnts = st2.symCnts ∧ st3.copySeq = st2.copySeq ∧
          (st3.mbarWaitLast.lookup 16).getD (-1) = (((k + 1) / 2 : Nat) : ℤ) - 1 ∧
          (st3.mbarWaitLast.lookup 24).getD (-1) = ((k / 2 : Nat) : ℤ) - 1 ∧
          (st3.mbarWaitLast.lookup 48).getD (-1) = (((k + 1) / 2 : Nat) : ℤ) - 1 ∧
          (st3.mbarWaitLast.lookup 56).getD (-1) = ((k / 2 : Nat) : ℤ) - 1 := by
        by_cases hke : k % 2 = 0
        · apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [evalSimpleOps_cons_mbarWait_skip (by simpa [hke] using ht29)]
            rw [evalSimpleOps_cons_mbarWait_hit (by simpa [hke] using ht30) ht14' hp2 (by rw [h2mb]; exact h1m56) (prod_mbar_step_even hke)]
            simp [evalSimpleOps, bEmptyO, ph, hke]; rfl
          · rfl
          · rfl
          · rw [lookup_updateAssoc_local]; simp [h2mb, h1m16]
          · rw [lookup_updateAssoc_local]; simp [h2mb, h1m24]
          · rw [lookup_updateAssoc_local]; simp [h2mb, h1m48]; omega
          · rw [lookup_updateAssoc_local]; simp
        · have hko : k % 2 = 1 := by omega
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [evalSimpleOps_cons_mbarWait_hit (by simpa [hko] using ht29) ht14' hp2 (by rw [h2mb]; exact h1m48) (prod_mbar_step_odd hko)]
            rw [evalSimpleOps_cons_mbarWait_skip (by simpa [hko] using ht30)]
            simp [evalSimpleOps, bEmptyO, ph, hko]; rfl
          · rfl
          · rfl
          · rw [lookup_updateAssoc_local]; simp [h2mb, h1m16]
          · rw [lookup_updateAssoc_local]; simp [h2mb, h1m24]
          · rw [lookup_updateAssoc_local]; simp; omega
          · rw [lookup_updateAssoc_local]; simp [h2mb, h1m56]; omega
      obtain ⟨st3, hev3, h3sym, h3cs, h3m16, h3m24, h3m48, h3m56⟩ := hwaitO
      have hOrest : ∃ st4,
          evalSimpleOps tid env M₀ [(0, k)] st3 (prodBodyORestS isLead) =
          (stripRank (List.flatten [
            symPair (warpObjId 0 1) (16 + 8 * k + 4 : Nat) 0,
            optL isLead [(.contrib (mbarObjId bFullO) 1, rFull, 0)],
            symPair (warpObjId 0 1) (16 + 8 * k + 5 : Nat) 0,
            optL isLead [(.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + 3))) 1, 0, 0)],
            symPair (warpObjId 0 1) (16 + 8 * k + 6 : Nat) 0,
            optL isLead [(.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + 4))) 1, 0, 0)],
            symPair (warpObjId 0 1) (16 + 8 * k + 7 : Nat) 0,
            optL isLead [(.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + 5))) 1, 0, 0)]]),
           if isLead then [stripRank (copyProg (10 + 6 * k + 3)), stripRank (copyProg (10 + 6 * k + 4)), stripRank (copyProg (10 + 6 * k + 5))] else [],
           st4) ∧
          (st4.symCnts.lookup (warpObjId 0 1)).getD 0 = 16 + 8 * (k + 1) ∧
          st4.copySeq = (if isLead then 10 + 6 * (k + 1) else 0) ∧
          st4.mbarWaitLast = st3.mbarWaitLast := by
        cases isLead with
        | false =>
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [prodBodyORestS, optL, Bool.false_eq_true, ↓reduceIte]
            rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 4)]; swap; · rw [hw0, h3sym]; exact h2sw
            rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 5)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
            rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 6)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
            rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 7)]; swap; · rw [hw0, lookup_updateAssoc_local]; simp
            simp [evalSimpleOps, List.flatten_cons, List.flatten_nil, hw0, symPair, stripRank, Nat.add_assoc]; rfl
          · rw [lookup_updateAssoc_local]; simp; omega
          · rw [h3cs]; simpa using h2cs
          · rfl
        | true =>
          have ht0 : tid = 0 := hlead rfl; subst ht0
          have hcs3 : st3.copySeq = 10 + 6 * k + 3 := by rw [h3cs]; simpa using h2cs
          have hcp : ∀ j', j' < 3 → stripRank (copyProg (10 + 6 * k + (3 + j'))) =
              [(.waitParity (copyObjId (Nat.pair 0 (10 + 6 * k + (3 + j')))) 0, 0),
               (.contrib (mbarObjId bFullO) (if j' < 2 then 10240 else 320), rFull)] := by
            intro j' hj'
            have h1 : ¬(10 + 6 * k + (3 + j') < 5) := by omega
            have h2 : ¬(10 + 6 * k + (3 + j') < 10) := by omega
            have hdiv : (10 + 6 * k + (3 + j') - 10) / 6 = k := by omega
            have hmod : (10 + 6 * k + (3 + j') - 10) % 6 = 3 + j' := by omega
            have hge3 : ¬(3 + j' < 3) := by omega
            have hsub : 3 + j' - 3 = j' := by omega
            simp [copyProg, h1, h2, hdiv, hmod, hge3, hsub, bFullO, rFull, stripRank]
          by_cases hke : k % 2 = 0
          · have ht22' : evalInt (iterListEnv env [(0, k)]) M₀ t22 = some rFull := by
              rw [ht22]; dsimp [rFull]; simp [hke]; omega
            apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [prodBodyORestS, optL, ↓reduceIte]
              rw [hcp 0 (by decide), hcp 1 (by decide), hcp 2 (by decide)]
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 4)]; swap; · rw [h3sym]; exact h2sw
              rw [evalSimpleOps_cons_mbarArrive_skip (by simpa [hke] using ht32_32)]
              rw [evalSimpleOps_cons_mbarArrive_hit (by simpa [hke] using ht32_40) ht22']
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 5)]; swap; · rw [lookup_updateAssoc_local]; simp
              rw [evalSimpleOps_cons_tmaLoad_skip (by simpa [hke] using ht35)]
              rw [evalSimpleOps_cons_tmaLoad_hit (by simpa [hke] using ht36) (hb512 [(0, k)]) (by decide) ht22']
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 6)]; swap; · rw [lookup_updateAssoc_local]; simp
              rw [evalSimpleOps_cons_tmaLoad_skip (by simpa [hke] using ht35)]
              rw [evalSimpleOps_cons_tmaLoad_hit (by simpa [hke] using ht36) (hb512 [(0, k)]) (by decide) ht22']
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 7)]; swap; · rw [lookup_updateAssoc_local]; simp
              rw [evalSimpleOps_cons_tmaLoad_skip (by simpa [hke] using ht35)]
              rw [evalSimpleOps_cons_tmaLoad_hit (bytes := 320) (by simpa [hke] using ht36) (evalInt_const _ _ 320) (by decide) ht22']
              simp [evalSimpleOps, List.flatten_cons, List.flatten_nil, hcs3, bFullO, rFull, hke, symPair, stripRank, Nat.add_assoc]; rfl
            · rw [lookup_updateAssoc_local]; simp; omega
            · simp [hcs3]; omega
            · rfl
          · have hko : k % 2 = 1 := by omega
            apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [prodBodyORestS, optL, ↓reduceIte]
              rw [hcp 0 (by decide), hcp 1 (by decide), hcp 2 (by decide)]
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 4)]; swap; · rw [h3sym]; exact h2sw
              rw [evalSimpleOps_cons_mbarArrive_hit (by simpa [hko] using ht32_32) ht20]
              rw [evalSimpleOps_cons_mbarArrive_skip (by simpa [hko] using ht32_40)]
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 5)]; swap; · rw [lookup_updateAssoc_local]; simp
              rw [evalSimpleOps_cons_tmaLoad_hit (by simpa [hko] using ht35) (hb512 [(0, k)]) (by decide) ht20]
              rw [evalSimpleOps_cons_tmaLoad_skip (by simpa [hko] using ht36)]
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 6)]; swap; · rw [lookup_updateAssoc_local]; simp
              rw [evalSimpleOps_cons_tmaLoad_hit (by simpa [hko] using ht35) (hb512 [(0, k)]) (by decide) ht20]
              rw [evalSimpleOps_cons_tmaLoad_skip (by simpa [hko] using ht36)]
              rw [evalSimpleOps_cons_warp (r := 16 + 8 * k + 7)]; swap; · rw [lookup_updateAssoc_local]; simp
              rw [evalSimpleOps_cons_tmaLoad_hit (bytes := 320) (by simpa [hko] using ht35) (evalInt_const _ _ 320) (by decide) ht20]
              rw [evalSimpleOps_cons_tmaLoad_skip (by simpa [hko] using ht36)]
              simp [evalSimpleOps, List.flatten_cons, List.flatten_nil, hcs3, bFullO, rFull, hko, symPair, stripRank, Nat.add_assoc]; rfl
            · rw [lookup_updateAssoc_local]; simp; omega
            · simp [hcs3]; omega
            · rfl
      obtain ⟨st4, hev4, h4sw, h4cs, h4mb⟩ := hOrest
      have hbody_eq := evalSimpleOps_append_eq (evalSimpleOps_append_eq hev1 hev2) (evalSimpleOps_append_eq hev3 hev4)
      refine ⟨st4, ?_, h4sw, h4cs,
        by rw [h4mb]; exact h3m16, by rw [h4mb]; exact h3m48,
        by rw [h4mb]; simpa using h3m24, by rw [h4mb]; simpa using h3m56⟩
      change evalSimpleOps tid env M₀ [(0, k)] st
        (([.mbarWait 16 t12 t14, .mbarWait 24 t15 t14] ++ prodBodyQRestS isLead) ++
         ([.mbarWait 48 t29 t14, .mbarWait 56 t30 t14] ++ prodBodyORestS isLead)) = _
      rw [hbody_eq]
      cases isLead <;> simp [prodIter, optL, List.flatten_cons, List.flatten_nil, copyBatch, show List.range 6 = [0, 1, 2, 3, 4, 5] by rfl,
        bEmptyQ, bFullQ, bEmptyO, bFullO, rFull, ph, p, symPair, stripRank]
    obtain ⟨st', hfold, _⟩ := foldl_range_spec h0 hstep
    rw [hfold] at hloop_eq
    have hfull := evalSimple_append_eq hevP hloop_eq
    dsimp only
    rw [show prodGroupS isLead = (prodPrologueS isLead).map SimpleItem.op ++ [.loop0 t4 t7 (prodBodyS isLead)] from rfl, hfull]
    constructor
    · simp [prodProg, hn2, stripRank_append, stripRank_flatMap]
    · cases isLead with
      | false => simp [copyBatch]
      | true =>
        simp only [copyBatch, ↓reduceIte]
        have hcopies : ∀ (m : Nat) (f : Nat → List (SyncAct × ℤ)),
            (List.range 10).map f ++ (List.range m).flatMap (fun k => (List.range 6).map (fun j => f (10 + 6 * k + j))) =
              (List.range (10 + 6 * m)).map f := by
          intro m f
          induction m with
          | zero => simp
          | succ m' ih =>
            rw [List.range_succ (n := m'), List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, ← List.append_assoc, ih]
            apply List.ext_getElem
            · simp; omega
            · intro i hi1 hi2
              simp only [List.getElem_append, List.length_map, List.length_range, List.getElem_map,
                List.getElem_range]
              split_ifs with hlt
              · rfl
              · congr 1; omega
        exact hcopies (n - 1) (fun c => stripRank (copyProg c))
  · have hloop_eq := evalSimple_loop0_false (tid := tid) (trips := t7) (body := prodBodyS isLead) (st := stP)
      (by simpa [hn2] using ht4)
    have hfull := evalSimple_append_eq hevP hloop_eq
    have hnc : numCopies n = 10 := by dsimp [numCopies]; omega
    dsimp only
    rw [show prodGroupS isLead = (prodPrologueS isLead).map SimpleItem.op ++ [.loop0 t4 t7 (prodBodyS isLead)] from rfl, hfull]
    simp [prodProg, hn2, hnc]

theorem ths_spec {L : Launch ℝ} {M₀ : Mem ℝ} {sz : (memSpec (𝕜 := ℝ)).Sizes}
    {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hSafe : SafeTmaLaunch L M₀ sz) (hn_hi : n ≤ 26843547)
    (ht39 : ∀ t, evalInt (cutThreadEnv cuts L cid t) M₀ t39 = some (if 1 ≤ n then 1 else 0))
    (ht4 : ∀ t, evalInt (cutThreadEnv cuts L cid t) M₀ t4 = some (if 2 ≤ n then 1 else 0))
    (ht42 : ∀ t, 1 ≤ n → evalInt (cutThreadEnv cuts L cid t) M₀ t42 = some (n : ℤ))
    (ht7 : ∀ t, 2 ≤ n → evalInt (cutThreadEnv cuts L cid t) M₀ t7 = some ((n - 1 : Nat) : ℤ)) :
    let ths := summary.allEvaluatedThreads L cid M₀ cuts
    ths.size = 384 + numCopies n ∧
    ∀ (t : Nat) (ht : t < ths.size), ths[t]'ht = stripRank (threadProg n t) := by
  have heval : ∀ t < 384,
      (summary.evalCtaThread L cid M₀ cuts t).1.1 = stripRank (threadProg n t) ∧
      (summary.evalCtaThread L cid M₀ cuts t).2 =
        if t = 0 then (List.range (numCopies n)).map (fun c => stripRank (copyProg c)) else [] := by
    intro t ht
    unfold evalCtaThread
    simp only [show summary.dynamicCopyWg = true from rfl, ↓reduceIte, find_group_idx t ht]
    by_cases c0 : t = 0
    · subst c0
      simp only [↓reduceIte, List.getElem?_eq_getElem (by rw [summary_groups_len]; omega : 0 < summary.groups.length)]
      rw [evalItemsDyn_eq_evalSimple _ _ _ _ _ _ (g_simpleOk ⟨0, by decide⟩), g0_simple_eq]
      simpa [threadProg] using evalSimple_prodGroup (tid := 0) (isLead := true) (by omega) (fun _ => rfl) hSafe hn_hi (ht4 0) (ht7 0)
    · by_cases c1 : t < 32
      · simp only [c0, c1, ↓reduceIte, List.getElem?_eq_getElem (by rw [summary_groups_len]; omega : 1 < summary.groups.length)]
        rw [evalItemsDyn_eq_evalSimple _ _ _ _ _ _ (g_simpleOk ⟨1, by decide⟩), g1_simple_eq]
        simpa [threadProg, c0, c1] using evalSimple_prodGroup (tid := t) (isLead := false) c1 (by simp) hSafe hn_hi (ht4 t) (ht7 t)
      · by_cases c2 : t < 64
        · simp only [c0, c1, c2, ↓reduceIte, List.getElem?_eq_getElem (by rw [summary_groups_len]; omega : 2 < summary.groups.length)]
          rw [evalItemsDyn_eq_evalSimple _ _ _ _ _ _ (g_simpleOk ⟨2, by decide⟩), g2_simple_eq]
          simpa [threadProg, c0, c1, c2] using evalSimple_g2 (tid := t) (by omega) c2 (ht39 t) (ht42 t)
        · by_cases c3 : t < 128
          · simp only [c0, c1, c2, c3, ↓reduceIte, List.getElem?_eq_getElem (by rw [summary_groups_len]; omega : 3 < summary.groups.length)]
            rw [evalItemsDyn_eq_evalSimple _ _ _ _ _ _ (g_simpleOk ⟨3, by decide⟩), g3_simple_eq]
            simpa [threadProg, c0, c1, c2, c3] using evalSimple_g3 (tid := t) (env := cutThreadEnv cuts L cid t) (M₀ := M₀)
          · by_cases c4 : t < 256
            · by_cases cm : t % 32 = 0
              · simp only [c0, c1, c2, c3, c4, cm, ↓reduceIte, List.getElem?_eq_getElem (by rw [summary_groups_len]; omega : 4 < summary.groups.length)]
                rw [evalItemsDyn_eq_evalSimple _ _ _ _ _ _ (g_simpleOk ⟨4, by decide⟩), g4_simple_eq]
                simpa [threadProg, c0, c1, c2, c3, c4, cm] using evalSimple_consGroup (tid := t) (wg := 1) (isLead := true) hn_hi (ht39 t) (ht42 t)
              · simp only [c0, c1, c2, c3, c4, cm, ↓reduceIte, List.getElem?_eq_getElem (by rw [summary_groups_len]; omega : 5 < summary.groups.length)]
                rw [evalItemsDyn_eq_evalSimple _ _ _ _ _ _ (g_simpleOk ⟨5, by decide⟩), g5_simple_eq]
                have hbm : (t % 32 == 0) = false := beq_eq_false_iff_ne.mpr cm
                simpa [threadProg, c0, c1, c2, c3, c4, hbm] using evalSimple_consGroup (tid := t) (wg := 1) (isLead := false) hn_hi (ht39 t) (ht42 t)
            · by_cases cm : t % 32 = 0
              · simp only [c0, c1, c2, c3, c4, cm, ↓reduceIte, List.getElem?_eq_getElem (by rw [summary_groups_len]; omega : 6 < summary.groups.length)]
                rw [evalItemsDyn_eq_evalSimple _ _ _ _ _ _ (g_simpleOk ⟨6, by decide⟩), g6_simple_eq]
                simpa [threadProg, c0, c1, c2, c3, c4, cm, ht] using evalSimple_consGroup (tid := t) (wg := 2) (isLead := true) hn_hi (ht39 t) (ht42 t)
              · simp only [c0, c1, c2, c3, c4, cm, ↓reduceIte, List.getElem?_eq_getElem (by rw [summary_groups_len]; omega : 7 < summary.groups.length)]
                rw [evalItemsDyn_eq_evalSimple _ _ _ _ _ _ (g_simpleOk ⟨7, by decide⟩), g7_simple_eq]
                have hbm : (t % 32 == 0) = false := beq_eq_false_iff_ne.mpr cm
                simpa [threadProg, c0, c1, c2, c3, c4, hbm, ht] using evalSimple_consGroup (tid := t) (wg := 2) (isLead := false) hn_hi (ht39 t) (ht42 t)
  have hcta : ((List.range 384).map (summary.evalCtaThread L cid M₀ cuts)).map (·.1.1) =
      (List.range 384).map (fun t => stripRank (threadProg n t)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    exact (heval t (List.mem_range.mp ht)).1
  have hcopy : ((List.range 384).map (summary.evalCtaThread L cid M₀ cuts)).flatMap (·.2) =
      (List.range (numCopies n)).map (fun c => stripRank (copyProg c)) := by
    rw [List.flatMap_map]
    have hsplit : List.range 384 = 0 :: (List.range 383).map (· + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i <;> simp
    rw [hsplit, List.flatMap_cons, (heval 0 (by decide)).2]
    simp only [↓reduceIte]
    have hrest : ((List.range 383).map (· + 1)).flatMap
        (fun x => (summary.evalCtaThread L cid M₀ cuts x).2) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hlt : y + 1 < 384 := by have := List.mem_range.mp hy; omega
      rw [(heval (y + 1) hlt).2]
      simp
    rw [hrest, List.append_nil]
  have hlist : (summary.allEvaluatedThreads L cid M₀ cuts).toList =
      (List.range 384).map (fun t => stripRank (threadProg n t)) ++
      (List.range (numCopies n)).map (fun c => stripRank (copyProg c)) := by
    change (((List.range 384).map (summary.evalCtaThread L cid M₀ cuts)).map (·.1.1) ++
      ((List.range 384).map (summary.evalCtaThread L cid M₀ cuts)).flatMap (·.2)) = _
    rw [hcta, hcopy]
  have hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n := by
    have := congrArg List.length hlist
    simpa using this
  refine ⟨hsz, fun t ht => ?_⟩
  rw [← Array.getElem_toList ht]
  simp only [hlist, List.getElem_append, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  split_ifs with h384
  · rfl
  · simp [threadProg, show ¬(t = 0) by omega, show ¬(t < 32) by omega,
      show ¬(t < 64) by omega, show ¬(t < 128) by omega,
      show ¬(t < 256) by omega, h384]

/-! ## 3. Strict Rank Ordering, `RankedOk`, & `NoCircularWait` -/

private structure StrictlyInRange (lo hi : Nat) (xs : List RankedAct) : Prop where
  bounds : ∀ (i : Nat) (h : i < xs.length), lo < (xs[i]'h).2.2 ∧ (xs[i]'h).2.2 < hi
  mono : ∀ (i : Nat) (h : i + 1 < xs.length), (xs[i]'(Nat.lt_of_succ_lt h)).2.2 < (xs[i + 1]'h).2.2

private theorem StrictlyInRange.nil {lo hi : Nat} : StrictlyInRange lo hi [] :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

private theorem StrictlyInRange.singleton {lo hi : Nat} {a : SyncAct} {z : ℤ} {r : Nat}
    (h1 : lo < r) (h2 : r < hi) : StrictlyInRange lo hi [(a, z, r)] :=
  ⟨fun i h => by
    have hi0 : i = 0 := by simp at h; omega
    subst hi0; exact ⟨h1, h2⟩,
   fun i h => by simp at h⟩

private theorem StrictlyInRange.mono_bounds {lo lo' hi hi' : Nat} {xs : List RankedAct}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (h : StrictlyInRange lo hi xs) :
    StrictlyInRange lo' hi' xs :=
  ⟨fun i hi_i => let ⟨a, b⟩ := h.bounds i hi_i; ⟨by omega, by omega⟩, h.mono⟩

private theorem StrictlyInRange.append_le {lo mid hi : Nat} {xs ys : List RankedAct}
    (h1 : StrictlyInRange lo mid xs) (h2 : StrictlyInRange mid hi ys) (hlm : lo ≤ mid) (hmh : mid ≤ hi) :
    StrictlyInRange lo hi (xs ++ ys) := by
  refine ⟨fun i hi_i => ?_, fun i hi_i => ?_⟩
  · by_cases hlt : i < xs.length
    · rw [List.getElem_append_left hlt]
      have ⟨a, b⟩ := h1.bounds i hlt
      exact ⟨a, by omega⟩
    · rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
      have ⟨a, b⟩ := h2.bounds (i - xs.length) (by simp at hi_i; omega)
      exact ⟨by omega, b⟩
  · by_cases hlt : i + 1 < xs.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
      exact h1.mono i hlt
    · by_cases heq : i + 1 = xs.length
      · have hi_x : i < xs.length := by omega
        have h0_y : 0 < ys.length := by simp at hi_i; omega
        rw [List.getElem_append_left hi_x, List.getElem_append_right (by omega)]
        have hsub : i + 1 - xs.length = 0 := by omega
        simp only [hsub]
        exact (h1.bounds i hi_x).2.trans (h2.bounds 0 h0_y).1
      · have hge : xs.length ≤ i := by omega
        rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
        have hsub : i + 1 - xs.length = (i - xs.length) + 1 := by omega
        simp only [hsub]
        exact h2.mono (i - xs.length) (by simp at hi_i; omega)

private theorem StrictlyInRange.cons_flatten (mid : Nat) {lo hi : Nat}
    {x : List RankedAct} {xs : List (List RankedAct)}
    (h1 : StrictlyInRange lo mid x) (h2 : StrictlyInRange mid hi (List.flatten xs))
    (hlm : lo ≤ mid) (hmh : mid ≤ hi) :
    StrictlyInRange lo hi (List.flatten (x :: xs)) := by
  rw [List.flatten_cons]; exact h1.append_le h2 hlm hmh

private theorem StrictlyInRange.optL {lo hi : Nat} {b : Bool} {xs : List RankedAct}
    (h : StrictlyInRange lo hi xs) : StrictlyInRange lo hi (optL b xs) := by
  cases b
  · exact .nil
  · exact h

private theorem StrictlyInRange.symPair {lo hi : Nat} {o : Nat} {r : ℤ} {mid : Nat}
    (h1 : lo + 2 < mid) (h2 : mid + 2 < hi) :
    StrictlyInRange lo hi (symPair o r mid) :=
  StrictlyInRange.append_le
    (.singleton (by omega) (show mid - 2 < mid by omega))
    (.singleton (show mid < mid + 2 by omega) (by omega))
    (by omega) (by omega)

private theorem StrictlyInRange.flatMap_range {m : Nat} {f : Nat → List RankedAct} {b : Nat → Nat}
    (hb : ∀ k < m, StrictlyInRange (b k) (b (k + 1)) (f k))
    (hmono : ∀ k < m, b k ≤ b (k + 1)) :
    StrictlyInRange (b 0) (b m) ((List.range m).flatMap f) := by
  induction m with
  | zero => exact .nil
  | succ m' ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h0m : b 0 ≤ b m' := by
      clear ih hb
      induction m' with
      | zero => exact le_refl _
      | succ k ihk => exact (ihk (fun j hj => hmono j (by omega))).trans (hmono k (by omega))
    exact (ih (fun k hk => hb k (by omega)) (fun k hk => hmono k (by omega))).append_le
      (hb m' (Nat.lt_succ_self m')) h0m (hmono m' (Nat.lt_succ_self m'))

private theorem StrictlyInRange.lt_of_idx_lt {lo hi : Nat} {xs : List RankedAct}
    (h : StrictlyInRange lo hi xs) {i j : Nat} (hij : i < j) (hj : j < xs.length) :
    (xs[i]'(hij.trans hj)).2.2 < (xs[j]'hj).2.2 := by
  have hrec : ∀ d, ∀ i, (hi' : i + d + 1 < xs.length) →
      (xs[i]'(Nat.lt_of_le_of_lt (by omega) hi')).2.2 < (xs[i + d + 1]'hi').2.2 := by
    intro d
    induction d with
    | zero => intro i hi'; exact h.mono i hi'
    | succ d' ih =>
      intro i hi'
      exact (ih i (Nat.lt_of_succ_lt hi')).trans (h.mono (i + d' + 1) hi')
  have heq : j = i + (j - i - 1) + 1 := by omega
  have hlt := hrec (j - i - 1) i (by omega)
  simpa [← heq] using hlt

private theorem StrictlyInRange.lt_iff {lo hi : Nat} {xs : List RankedAct}
    (h : StrictlyInRange lo hi xs) {i j : Nat} (hi' : i < xs.length) (hj' : j < xs.length) :
    i < j ↔ (xs[i]'hi').2.2 < (xs[j]'hj').2.2 := by
  constructor
  · intro hij; exact h.lt_of_idx_lt hij hj'
  · intro hr
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt
    · exact absurd hr (Nat.lt_irrefl _)
    · exact absurd (hr.trans (h.lt_of_idx_lt hgt hi')) (Nat.lt_irrefl _)

private theorem StrictlyInRange.eq_of_rank_eq {lo hi : Nat} {xs : List RankedAct}
    (h : StrictlyInRange lo hi xs) {i j : Nat} (hi' : i < xs.length) (hj' : j < xs.length)
    (hr : (xs[i]'hi').2.2 = (xs[j]'hj').2.2) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hr (ne_of_lt (h.lt_of_idx_lt hlt hj'))
  · exact heq
  · exact absurd hr (ne_of_gt (h.lt_of_idx_lt hgt hi'))

private theorem commonPrefix_strict (w : Nat) : StrictlyInRange 90 150 (commonPrefix w) :=
  ((StrictlyInRange.symPair (lo := 90) (hi := 110) (by omega) (by omega)).append_le
    (.symPair (lo := 110) (hi := 130) (by omega) (by omega)) (by omega) (by omega)).append_le
    (.symPair (lo := 130) (hi := 150) (by omega) (by omega)) (by omega) (by omega)

private theorem prodPrologue_strict (isLead : Bool) :
    StrictlyInRange 90 (qBase 1) (prodPrologue isLead) := by
  unfold prodPrologue
  refine .cons_flatten 150 (commonPrefix_strict 0) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten 210 (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten 230 (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten 250 (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten 270 (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten 600 (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 15) (.singleton (by simp only [qBase]; omega) (by omega)) ?_ (by simp only [qBase]; omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 25) (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 35) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 45) (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 55) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 65) (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 75) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 85) (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 95) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 105) (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 115) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 125) (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 205) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 215) (.singleton (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 225) (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 235) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 245) (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 255) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 265) (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 275) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 285) (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 295) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 305) (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 315) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 0 + 325) (.symPair (by omega) (by omega)) ?_ (by omega) (by simp only [qBase]; omega)
  refine .cons_flatten (qBase 1) (.optL (.singleton (by omega) (by simp only [qBase]; omega))) .nil (by simp only [qBase]; omega) (by omega)

private theorem prodIter_strict (isLead : Bool) (k : Nat) :
    StrictlyInRange (qBase (k + 1)) (qBase (k + 2)) (prodIter isLead k) := by
  unfold prodIter; dsimp only
  set q := k + 1
  have hqb : qBase (k + 2) = qBase q + 2000 := by simp only [qBase, q]; omega
  rw [hqb]
  refine .cons_flatten (qBase q + 15) (.singleton (by omega) (by omega)) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 25) (.symPair (by omega) (by omega)) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 35) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 45) (.symPair (by omega) (by omega)) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 55) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 65) (.symPair (by omega) (by omega)) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 75) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 85) (.symPair (by omega) (by omega)) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 205) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 215) (.singleton (by omega) (by omega)) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 225) (.symPair (by omega) (by omega)) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 235) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 245) (.symPair (by omega) (by omega)) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 255) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 265) (.symPair (by omega) (by omega)) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 275) (.optL (.singleton (by omega) (by omega))) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 285) (.symPair (by omega) (by omega)) ?_ (by omega) (by omega)
  refine .cons_flatten (qBase q + 2000) (.optL (.singleton (by omega) (by omega))) .nil (by omega) (by omega)

private theorem prodProg_strict (isLead : Bool) (n : Nat) :
    StrictlyInRange 90 (qBase (n + 1)) (prodProg isLead n) := by
  unfold prodProg
  split_ifs with h2
  · have hfm := StrictlyInRange.flatMap_range (m := n - 1) (f := prodIter isLead) (b := fun k => qBase (k + 1))
      (fun k _ => prodIter_strict isLead k) (fun k _ => by simp only [qBase]; omega)
    have hq : qBase (n - 1 + 1) ≤ qBase (n + 1) := by simp only [qBase]; omega
    exact (prodPrologue_strict isLead).append_le (hfm.mono_bounds (le_refl _) hq) (by simp only [qBase]; omega) (by simp only [qBase]; omega)
  · rw [List.append_nil]
    exact (prodPrologue_strict isLead).mono_bounds (le_refl _) (by simp only [qBase]; omega)

private theorem g2Iter_strict (q : Nat) : StrictlyInRange (qBase q) (qBase (q + 1)) (g2Iter q) := by
  have hqb : qBase (q + 1) = qBase q + 2000 := by simp only [qBase]; omega
  rw [hqb]; unfold g2Iter
  have h12 : StrictlyInRange (qBase q) (qBase q + 430)
      [(.contrib (barObjId 9) 1, (q : ℤ), qBase q + 410), (.contrib (barObjId 10) 1, (q : ℤ), qBase q + 420)] :=
    StrictlyInRange.append_le (.singleton (by omega) (by omega : qBase q + 410 < qBase q + 415))
      (.singleton (by omega) (by omega)) (by omega) (by omega)
  exact (((h12.append_le (.symPair (hi := qBase q + 1510) (by omega) (by omega)) (by omega) (by omega)).append_le
    (.symPair (hi := qBase q + 1530) (by omega) (by omega)) (by omega) (by omega)).append_le
    (.symPair (hi := qBase q + 1610) (by omega) (by omega)) (by omega) (by omega)).append_le
    (.symPair (hi := qBase q + 2000) (by omega) (by omega)) (by omega) (by omega)

private theorem g2Prog_strict (n : Nat) : StrictlyInRange 90 (qBase n) (g2Prog n) := by
  unfold g2Prog
  have hpre : StrictlyInRange 90 (qBase 0) (commonPrefix 1 ++ symPair (barObjId 0) 0 500) :=
    (commonPrefix_strict 1).append_le (.symPair (by omega) (by simp only [qBase]; omega)) (by omega) (by simp only [qBase]; omega)
  have hfm := StrictlyInRange.flatMap_range (m := n) (f := g2Iter) (b := qBase)
    (fun q _ => g2Iter_strict q) (fun q _ => by simp only [qBase]; omega)
  exact hpre.append_le hfm (by simp only [qBase]; omega) (by simp only [qBase]; omega)

private theorem g3Prog_strict (w : Nat) : StrictlyInRange 90 600 (g3Prog w) :=
  (commonPrefix_strict w).append_le (.symPair (by omega) (by omega)) (by omega) (by omega)

private theorem wgBatchActs_strict (w wg q slot0 wOff gOff m : Nat) :
    StrictlyInRange (cSlot q slot0 - 1) (cSlot q (slot0 + 3 * m + 1) + 1)
      (wgBatchActs w wg q slot0 wOff gOff m) := by
  unfold wgBatchActs
  have hfm := StrictlyInRange.flatMap_range (m := m) (b := fun u => cSlot q (slot0 + 3 * u) - 1)
    (f := fun u => symPair (warpObjId w 2) ((wOff + u : Nat) : ℤ) (cSlot q (slot0 + 3 * u) + 2) ++
      [(.contrib (wgObjId wg (gOff + u)) 1, 0, cSlot q (slot0 + 3 * u + 2))])
    (fun u _ =>
      StrictlyInRange.append_le (mid := cSlot q (slot0 + 3 * u + 2) - 1)
        (.symPair (by simp only [cSlot, qBase]; omega) (by simp only [cSlot, qBase]; omega))
        (.singleton (by simp only [cSlot, qBase]; omega) (by simp only [cSlot, qBase]; omega))
        (by simp only [cSlot, qBase]; omega) (by simp only [cSlot, qBase]; omega))
    (fun u _ => by simp only [cSlot, qBase]; omega)
  exact hfm.append_le
    (.symPair (by simp only [cSlot, qBase]; omega) (by simp only [cSlot, qBase]; omega))
    (by simp only [cSlot, qBase]; omega) (by simp only [cSlot, qBase]; omega)

private theorem consIter_strict (w wg : Nat) (isLead : Bool) (q : Nat) :
    StrictlyInRange (qBase q) (qBase (q + 1)) (consIter w wg isLead q) := by
  unfold consIter; dsimp only
  have hqb : qBase (q + 1) = qBase q + 2000 := by simp only [qBase]; omega
  rw [hqb]
  refine .cons_flatten (cSlot q 1 - 1) (.singleton (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 26 + 1) (wgBatchActs_strict w wg q 1 (44 * q) (34 * q) 8) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 28 - 1) (.singleton (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 53 + 1) (wgBatchActs_strict w wg q 28 (44 * q + 9) (34 * q + 8) 8) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 55 - 1) (.singleton (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 57 - 1) (.symPair (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 58 - 1) (.singleton (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 60 - 1) (.symPair (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 76 + 1) (wgBatchActs_strict w wg q 60 (44 * q + 20) (34 * q + 16) 5) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 79 - 1) (.symPair (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 104 + 1) (wgBatchActs_strict w wg q 79 (44 * q + 26) (34 * q + 21) 8) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 106 - 1) (.singleton (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 108 - 1) (.symPair (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 109 - 1) (.optL (.singleton (by simp only [cSlot]; omega) (by simp only [cSlot]; omega))) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 125 + 1) (wgBatchActs_strict w wg q 109 (44 * q + 36) (34 * q + 29) 5) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 127 - 1) (.singleton (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 129 - 1) (.symPair (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 131 - 1) (.symPair (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  have h131_132 : StrictlyInRange (cSlot q 131 - 1) (cSlot q 133 - 1)
      [(.contrib (barObjId (if wg = 1 then 6 else 7)) 1, (q : ℤ), cSlot q 131),
       (.waitParity (wgObjId wg (34 * q + 33)) 0, 0, cSlot q 132)] :=
    StrictlyInRange.append_le (mid := cSlot q 131 + 2)
      (.singleton (by simp only [cSlot]; omega) (by simp only [cSlot]; omega))
      (.singleton (by simp only [cSlot]; omega) (by simp only [cSlot]; omega))
      (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 133 - 1) h131_132 ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (cSlot q 135 - 1) (.symPair (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)) ?_ (by simp only [cSlot]; omega) (by simp only [cSlot]; omega)
  refine .cons_flatten (qBase q + 2000) (.optL (.singleton (by simp only [cSlot]; omega) (by simp only [cSlot]; omega))) .nil (by simp only [cSlot]; omega) (by omega)

private theorem consEpilogue_strict (n : Nat) :
    StrictlyInRange (qBase n) (qBase (n + 2)) (consEpilogue n) := by
  unfold consEpilogue
  exact (((StrictlyInRange.symPair (lo := qBase n) (hi := 2000 * (n + 2) + 20) (by simp only [qBase]; omega) (by omega)).append_le
    (.symPair (lo := 2000 * (n + 2) + 20) (hi := 2000 * (n + 2) + 40) (by omega) (by omega)) (by simp only [qBase]; omega) (by omega)).append_le
    (.symPair (lo := 2000 * (n + 2) + 40) (hi := 2000 * (n + 2) + 60) (by omega) (by omega)) (by simp only [qBase]; omega) (by omega)).append_le
    (.symPair (lo := 2000 * (n + 2) + 60) (hi := qBase (n + 2)) (by omega) (by simp only [qBase]; omega)) (by simp only [qBase]; omega) (by simp only [qBase]; omega)

private theorem consProg_strict (w wg : Nat) (isLead : Bool) (n : Nat) :
    StrictlyInRange 90 (qBase (n + 2)) (consProg w wg isLead n) := by
  unfold consProg
  have hpre : StrictlyInRange 90 (qBase 0)
      (commonPrefix w ++ symPair (barObjId 0) 0 500 ++ symPair (warpObjId w 0) 3 600) :=
    ((commonPrefix_strict w).append_le (.symPair (hi := 550) (by omega) (by omega)) (by omega) (by omega)).append_le
      (.symPair (by omega) (by simp only [qBase]; omega)) (by omega) (by simp only [qBase]; omega)
  have hfm := StrictlyInRange.flatMap_range (m := n) (f := consIter w wg isLead) (b := qBase)
    (fun q _ => consIter_strict w wg isLead q) (fun q _ => by simp only [qBase]; omega)
  exact (hpre.append_le hfm (by simp only [qBase]; omega) (by simp only [qBase]; omega)).append_le
    (consEpilogue_strict n) (by simp only [qBase]; omega) (by simp only [qBase]; omega)

private theorem copyProg_strict (c : Nat) :
    StrictlyInRange 0 (qBase ((c - 10) / 6 + 2)) (copyProg c) := by
  unfold copyProg
  by_cases h5 : c < 5
  · simp only [h5, ↓reduceIte]
    exact StrictlyInRange.append_le (mid := qBase 0 + 160)
      (.singleton (by simp only [qBase]; omega) (by simp only [qBase]; omega))
      (.singleton (by omega) (by simp only [qBase]; omega)) (by omega) (by simp only [qBase]; omega)
  · by_cases h10 : c < 10
    · simp only [h5, h10, ↓reduceIte]
      exact StrictlyInRange.append_le (mid := qBase 0 + 360)
        (.singleton (by simp only [qBase]; omega) (by simp only [qBase]; omega))
        (.singleton (by omega) (by simp only [qBase]; omega)) (by omega) (by simp only [qBase]; omega)
    · by_cases hj : (c - 10) % 6 < 3
      · simp only [h5, h10, hj, ↓reduceIte]
        exact StrictlyInRange.append_le (mid := qBase ((c - 10) / 6 + 1) + 160)
          (.singleton (by simp only [qBase]; omega) (by simp only [qBase]; omega))
          (.singleton (by omega) (by simp only [qBase]; omega)) (by omega) (by simp only [qBase]; omega)
      · simp only [h5, h10, hj, ↓reduceIte]
        exact StrictlyInRange.append_le (mid := qBase ((c - 10) / 6 + 1) + 360)
          (.singleton (by simp only [qBase]; omega) (by simp only [qBase]; omega))
          (.singleton (by omega) (by simp only [qBase]; omega)) (by omega) (by simp only [qBase]; omega)

private theorem threadProg_strict (n t : Nat) : ∃ hi, StrictlyInRange 0 hi (threadProg n t) := by
  unfold threadProg
  split_ifs
  · exact ⟨_, (prodProg_strict true n).mono_bounds (by omega) (le_refl _)⟩
  · exact ⟨_, (prodProg_strict false n).mono_bounds (by omega) (le_refl _)⟩
  · exact ⟨_, (g2Prog_strict n).mono_bounds (by omega) (le_refl _)⟩
  · exact ⟨_, (g3Prog_strict (t / 32)).mono_bounds (by omega) (le_refl _)⟩
  · exact ⟨_, (consProg_strict (t / 32) 1 (t % 32 == 0) n).mono_bounds (by omega) (le_refl _)⟩
  · exact ⟨_, (consProg_strict (t / 32) 2 (t % 32 == 0) n).mono_bounds (by omega) (le_refl _)⟩
  · exact ⟨_, copyProg_strict (t - 384)⟩

/-! ### `objRank` Evaluation & `RankedOk` -/

private def actRankOk (n : Nat) (p : RankedAct) : Prop :=
  match p.1 with
  | .contrib o _ => p.2.2 < objRank n o p.2.1
  | .waitParity o _ => objRank n o p.2.1 < p.2.2
  | .waitRound o => objRank n o p.2.1 < p.2.2

private def RankedOk (n : Nat) (xs : List RankedAct) : Prop :=
  ∀ p ∈ xs, actRankOk n p

private theorem RankedOk.nil {n : Nat} : RankedOk n [] := fun _ h => by cases h
private theorem RankedOk.cons {n : Nat} {p : RankedAct} {xs : List RankedAct}
    (h1 : actRankOk n p) (h2 : RankedOk n xs) : RankedOk n (p :: xs) := by
  intro q hq; rcases List.mem_cons.mp hq with rfl | hq'; exacts [h1, h2 q hq']
private theorem RankedOk.append {n : Nat} {xs ys : List RankedAct}
    (h1 : RankedOk n xs) (h2 : RankedOk n ys) : RankedOk n (xs ++ ys) := by
  intro q hq; rcases List.mem_append.mp hq with h | h; exacts [h1 q h, h2 q h]
private theorem RankedOk.optL {n : Nat} {b : Bool} {xs : List RankedAct}
    (h : RankedOk n xs) : RankedOk n (optL b xs) := by cases b; exact .nil; exact h
private theorem RankedOk.cons_flatten {n : Nat} {x : List RankedAct} {xs : List (List RankedAct)}
    (h1 : RankedOk n x) (h2 : RankedOk n (List.flatten xs)) : RankedOk n (List.flatten (x :: xs)) := by
  rw [List.flatten_cons]; exact h1.append h2
private theorem RankedOk.flatMap {α : Type} {n : Nat} {l : List α} {f : α → List RankedAct}
    (h : ∀ x ∈ l, RankedOk n (f x)) : RankedOk n (l.flatMap f) := by
  intro q hq; obtain ⟨x, hx, hqf⟩ := List.mem_flatMap.mp hq; exact h x hx q hqf
private theorem RankedOk.symPair {n o mid : Nat} {r : ℤ}
    (hobj : objRank n o r = mid) (h2 : 2 ≤ mid) : RankedOk n (symPair o r mid) :=
  RankedOk.cons (by simp [actRankOk, hobj]; omega)
    (RankedOk.cons (by simp [actRankOk, hobj]) .nil)

private theorem mod5_ne {a b : Nat} (h : a % 5 ≠ b % 5) : a ≠ b := fun heq => h (heq ▸ rfl)

private theorem objRank_bar0 (n : Nat) (r : ℤ) : objRank n (barObjId 0) r = 500 := by
  simp [objRank, barObjId]
private theorem objRank_bar1 (n : Nat) (r : ℤ) : objRank n (barObjId 1) r = 2000 * (n + 2) + 20 * r.toNat + 10 := by
  simp [objRank, barObjId]
private theorem objRank_bar5 (n : Nat) (r : ℤ) : objRank n (barObjId 5) r = cSlot r.toNat 77 + 2 := by
  simp [objRank, barObjId]
private theorem objRank_bar9 (n : Nat) (r : ℤ) : objRank n (barObjId 9) r = cSlot r.toNat 129 + 2 := by
  simp [objRank, barObjId]
private theorem objRank_bar10 (n : Nat) (r : ℤ) : objRank n (barObjId 10) r = cSlot r.toNat 129 + 2 := by
  simp [objRank, barObjId]
private theorem objRank_bar6 (n : Nat) (r : ℤ) : objRank n (barObjId 6) r = qBase r.toNat + 1500 := by
  simp [objRank, barObjId]
private theorem objRank_bar7 (n : Nat) (r : ℤ) : objRank n (barObjId 7) r = qBase r.toNat + 1600 := by
  simp [objRank, barObjId]
private theorem objRank_mbar0 (n : Nat) (r : ℤ) : objRank n (mbarObjId 0) r = qBase (2 * r.toNat) + 190 := by
  simp [objRank, barObjId, mbarObjId]
private theorem objRank_mbar8 (n : Nat) (r : ℤ) : objRank n (mbarObjId 8) r = qBase (2 * r.toNat + 1) + 190 := by
  simp [objRank, barObjId, mbarObjId]
private theorem objRank_mbar32 (n : Nat) (r : ℤ) : objRank n (mbarObjId 32) r = qBase (2 * r.toNat) + 390 := by
  simp [objRank, barObjId, mbarObjId]
private theorem objRank_mbar40 (n : Nat) (r : ℤ) : objRank n (mbarObjId 40) r = qBase (2 * r.toNat + 1) + 390 := by
  simp [objRank, barObjId, mbarObjId]
private theorem objRank_mbar16 (n : Nat) (r : ℤ) :
    objRank n (mbarObjId 16) r = if r < 0 then 0 else cSlot (2 * r.toNat) 135 + 2 := by
  simp [objRank, barObjId, mbarObjId]
private theorem objRank_mbar24 (n : Nat) (r : ℤ) :
    objRank n (mbarObjId 24) r = if r < 0 then 0 else cSlot (2 * r.toNat + 1) 135 + 2 := by
  simp [objRank, barObjId, mbarObjId]
private theorem objRank_mbar48 (n : Nat) (r : ℤ) :
    objRank n (mbarObjId 48) r = if r < 0 then 0 else cSlot (2 * r.toNat) 108 + 2 := by
  simp [objRank, barObjId, mbarObjId]
private theorem objRank_mbar56 (n : Nat) (r : ℤ) :
    objRank n (mbarObjId 56) r = if r < 0 then 0 else cSlot (2 * r.toNat + 1) 108 + 2 := by
  simp [objRank, barObjId, mbarObjId]

private theorem objRank_copy (n tid c : Nat) (r : ℤ) :
    objRank n (copyObjId (Nat.pair tid c)) r =
      if c < 5 then qBase 0 + 50 + 20 * c + 2
      else if c < 10 then qBase 0 + 250 + 20 * (c - 5) + 2
      else
        let k := (c - 10) / 6
        let j := (c - 10) % 6
        if j < 3 then qBase (k + 1) + 50 + 20 * j + 2
        else qBase (k + 1) + 250 + 20 * (j - 3) + 2 := by
  have hm : copyObjId (Nat.pair tid c) % 5 = 2 := by simp only [copyObjId]; omega
  have hd : copyObjId (Nat.pair tid c) / 5 = Nat.pair tid c := by simp only [copyObjId]; omega
  unfold objRank
  simp only [barObjId, mbarObjId, beq_iff_eq,
    show copyObjId (Nat.pair tid c) ≠ 1 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 6 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 26 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 46 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 51 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 31 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 36 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 0 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 40 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 160 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 200 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 80 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 120 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 240 from mod5_ne (by omega),
    show copyObjId (Nat.pair tid c) ≠ 280 from mod5_ne (by omega),
    hm, hd, Nat.unpair_pair, ↓reduceIte]

private theorem objRank_wg (n wg idx : Nat) (r : ℤ) :
    objRank n (wgObjId wg idx) r =
      let q := idx / 34
      let u := idx % 34
      let slot :=
        if u < 8 then 1 + 3 * u + 2
        else if u < 16 then 28 + 3 * (u - 8) + 2
        else if u < 21 then 60 + 3 * (u - 16) + 2
        else if u < 29 then 79 + 3 * (u - 21) + 2
        else 109 + 3 * (u - 29) + 2
      cSlot q slot + 2 := by
  have hm : wgObjId wg idx % 5 = 3 := by simp only [wgObjId]; omega
  have hd : wgObjId wg idx / 5 = Nat.pair wg idx := by simp only [wgObjId]; omega
  unfold objRank
  simp only [barObjId, mbarObjId, beq_iff_eq,
    show wgObjId wg idx ≠ 1 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 6 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 26 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 46 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 51 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 31 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 36 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 0 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 40 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 160 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 200 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 80 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 120 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 240 from mod5_ne (by omega),
    show wgObjId wg idx ≠ 280 from mod5_ne (by omega),
    hm, hd, Nat.unpair_pair, ↓reduceIte, show (3 : Nat) ≠ 2 by decide]

private theorem objRank_warp (n w idx : Nat) (hidx : idx < 2 ^ 24) (r : ℤ) :
    objRank n (warpObjId w idx) r =
      if idx == 0 then
        if r < 3 then 100 + 20 * r.toNat else 600
      else if idx == 1 then
        if w == 0 then
          let rn := r.toNat
          if rn < 4 then 200 + 20 * rn
          else if rn < 10 then qBase 0 + 20 + 20 * (rn - 4)
          else if rn < 16 then qBase 0 + 220 + 20 * (rn - 10)
          else
            let k := (rn - 16) / 8
            let u := (rn - 16) % 8
            if u < 4 then qBase (k + 1) + 20 + 20 * u
            else qBase (k + 1) + 220 + 20 * (u - 4)
        else
          let q := r.toNat / 2
          if r.toNat % 2 == 0 then qBase q + 1520 else qBase q + 1620
      else
        let q := r.toNat / 44
        let u := r.toNat % 44
        let slot :=
          if u < 8 then 1 + 3 * u
          else if u == 8 then 25
          else if u < 17 then 28 + 3 * (u - 9)
          else if u == 17 then 52
          else if u == 18 then 55
          else if u == 19 then 58
          else if u < 25 then 60 + 3 * (u - 20)
          else if u == 25 then 75
          else if u < 34 then 79 + 3 * (u - 26)
          else if u == 34 then 103
          else if u == 35 then 106
          else if u < 41 then 109 + 3 * (u - 36)
          else if u == 41 then 124
          else if u == 42 then 127
          else 133
        cSlot q slot + 2 := by
  have hm : warpObjId w idx % 5 = 4 := by simp only [warpObjId]; omega
  have hd : warpObjId w idx / 5 = w * 2 ^ 24 + idx := by simp only [warpObjId]; omega
  have hdiv : (w * 2 ^ 24 + idx) / 2 ^ 24 = w := by omega
  have hmod : (w * 2 ^ 24 + idx) % 2 ^ 24 = idx := by omega
  unfold objRank
  simp only [barObjId, mbarObjId, beq_iff_eq,
    show warpObjId w idx ≠ 1 from mod5_ne (by omega),
    show warpObjId w idx ≠ 6 from mod5_ne (by omega),
    show warpObjId w idx ≠ 26 from mod5_ne (by omega),
    show warpObjId w idx ≠ 46 from mod5_ne (by omega),
    show warpObjId w idx ≠ 51 from mod5_ne (by omega),
    show warpObjId w idx ≠ 31 from mod5_ne (by omega),
    show warpObjId w idx ≠ 36 from mod5_ne (by omega),
    show warpObjId w idx ≠ 0 from mod5_ne (by omega),
    show warpObjId w idx ≠ 40 from mod5_ne (by omega),
    show warpObjId w idx ≠ 160 from mod5_ne (by omega),
    show warpObjId w idx ≠ 200 from mod5_ne (by omega),
    show warpObjId w idx ≠ 80 from mod5_ne (by omega),
    show warpObjId w idx ≠ 120 from mod5_ne (by omega),
    show warpObjId w idx ≠ 240 from mod5_ne (by omega),
    show warpObjId w idx ≠ 280 from mod5_ne (by omega),
    hm, hd, hdiv, hmod, ↓reduceIte, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide]

private theorem commonPrefix_rankedOk (n w : Nat) : RankedOk n (commonPrefix w) := by
  unfold commonPrefix
  refine ((RankedOk.symPair ?_ (by omega)).append (.symPair ?_ (by omega))).append (.symPair ?_ (by omega))
  · rw [objRank_warp n w 0 (by decide)]; simp
  · rw [objRank_warp n w 0 (by decide)]; simp
  · rw [objRank_warp n w 0 (by decide)]; simp

private theorem prodPrologue_rankedOk (n : Nat) (isLead : Bool) : RankedOk n (prodPrologue isLead) := by
  unfold prodPrologue
  have hw1 : ∀ j : Nat, j < 16 → objRank n (warpObjId 0 1) (j : ℤ) =
      if j < 4 then 200 + 20 * j else if j < 10 then qBase 0 + 20 + 20 * (j - 4)
      else qBase 0 + 220 + 20 * (j - 10) := by
    intro j hj; rw [objRank_warp n 0 1 (by decide)]; simp [hj]
  refine .cons_flatten (commonPrefix_rankedOk n 0) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 0 (by decide)) (by omega)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 1 (by decide)) (by omega)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 2 (by decide)) (by omega)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 3 (by decide)) (by omega)) ?_
  refine .cons_flatten (.symPair (objRank_bar0 n 0) (by omega)) ?_
  refine .cons_flatten (.cons (by simp [actRankOk, objRank_mbar16, qBase]) .nil) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 4 (by decide)) (by simp [qBase])) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, objRank_mbar0]) .nil)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 5 (by decide)) (by simp [qBase])) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, objRank_copy]) .nil)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 6 (by decide)) (by simp [qBase])) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, objRank_copy]) .nil)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 7 (by decide)) (by simp [qBase])) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, objRank_copy]) .nil)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 8 (by decide)) (by simp [qBase])) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, objRank_copy]) .nil)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 9 (by decide)) (by simp [qBase])) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, objRank_copy]) .nil)) ?_
  refine .cons_flatten (.cons (by simp [actRankOk, objRank_mbar48, qBase]) .nil) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 10 (by decide)) (by simp [qBase])) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, objRank_mbar32]) .nil)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 11 (by decide)) (by simp [qBase])) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, objRank_copy]) .nil)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 12 (by decide)) (by simp [qBase])) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, objRank_copy]) .nil)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 13 (by decide)) (by simp [qBase])) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, objRank_copy]) .nil)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 14 (by decide)) (by simp [qBase])) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, objRank_copy]) .nil)) ?_
  refine .cons_flatten (.symPair (by simpa using hw1 15 (by decide)) (by simp [qBase])) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, objRank_copy]) .nil)) .nil

private theorem prodIter_rankedOk (n : Nat) (isLead : Bool) (k : Nat) :
    RankedOk n (prodIter isLead k) := by
  unfold prodIter; dsimp only
  have hw1 : ∀ u < 8, objRank n (warpObjId 0 1) ((16 + 8 * k + u : Nat) : ℤ) =
      if u < 4 then qBase (k + 1) + 20 + 20 * u else qBase (k + 1) + 220 + 20 * (u - 4) := by
    intro u hu
    rw [objRank_warp n 0 1 (by decide)]
    have h1 : ¬(16 + 8 * k + u < 4) := by omega
    have h2 : ¬(16 + 8 * k + u < 10) := by omega
    have h3 : ¬(16 + 8 * k + u < 16) := by omega
    have hd : (16 + 8 * k + u - 16) / 8 = k := by omega
    have hm : (16 + 8 * k + u - 16) % 8 = u := by omega
    simp only [beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Int.toNat_natCast, h1, h2, h3, hd, hm]
  have hcp : ∀ j < 6, objRank n (copyObjId (Nat.pair 0 (10 + 6 * k + j))) 0 =
      if j < 3 then qBase (k + 1) + 50 + 20 * j + 2 else qBase (k + 1) + 250 + 20 * (j - 3) + 2 := by
    intro j hj
    rw [objRank_copy]
    have h1 : ¬(10 + 6 * k + j < 5) := by omega
    have h2 : ¬(10 + 6 * k + j < 10) := by omega
    have hd : (10 + 6 * k + j - 10) / 6 = k := by omega
    have hm : (10 + 6 * k + j - 10) % 6 = j := by omega
    simp only [h1, h2, ↓reduceIte, hd, hm]
  have hdiv2 : ((k : ℤ) / 2) = ((k / 2 : Nat) : ℤ) := by omega
  have heq_emptyQ : actRankOk n (.waitParity (mbarObjId (if k % 2 = 1 then 16 else 24))
      (if (1 + k % 4) % 4 / 2 = 0 then 1 else 0),
      if k % 2 = 1 then ((k : ℤ) / 2) else ((k : ℤ) / 2) - 1, qBase (k + 1) + 10) := by
    dsimp [actRankOk]
    rw [hdiv2]
    split_ifs with hko
    · rw [objRank_mbar16]
      have hnn : ¬(((k / 2 : Nat) : ℤ) < 0) := by omega
      simp only [hnn, ↓reduceIte, Int.toNat_natCast, cSlot, qBase]; omega
    · rw [objRank_mbar24]
      split_ifs with hneg
      · simp only [qBase]; omega
      · have htn : (((k / 2 : Nat) : ℤ) - 1).toNat = k / 2 - 1 := by omega
        rw [htn]; simp only [cSlot, qBase]; omega
  have heq_emptyO : actRankOk n (.waitParity (mbarObjId (if k % 2 = 1 then 48 else 56))
      (if (1 + k % 4) % 4 / 2 = 0 then 1 else 0),
      if k % 2 = 1 then ((k : ℤ) / 2) else ((k : ℤ) / 2) - 1, qBase (k + 1) + 210) := by
    dsimp [actRankOk]
    rw [hdiv2]
    split_ifs with hko
    · rw [objRank_mbar48]
      have hnn : ¬(((k / 2 : Nat) : ℤ) < 0) := by omega
      simp only [hnn, ↓reduceIte, Int.toNat_natCast, cSlot, qBase]; omega
    · rw [objRank_mbar56]
      split_ifs with hneg
      · simp only [qBase]; omega
      · have htn : (((k / 2 : Nat) : ℤ) - 1).toNat = k / 2 - 1 := by omega
        rw [htn]; simp only [cSlot, qBase]; omega
  have heq_fullQ : actRankOk n (.contrib (mbarObjId (if k % 2 = 1 then 0 else 8)) 1,
      if k % 2 = 1 then ((k / 2 + 1 : Nat) : ℤ) else ((k / 2 : Nat) : ℤ), qBase (k + 1) + 30) := by
    dsimp [actRankOk]
    split_ifs with hko
    · rw [objRank_mbar0]; simp only [qBase]; omega
    · rw [objRank_mbar8]; simp only [qBase]; omega
  have heq_fullO : actRankOk n (.contrib (mbarObjId (if k % 2 = 1 then 32 else 40)) 1,
      if k % 2 = 1 then ((k / 2 + 1 : Nat) : ℤ) else ((k / 2 : Nat) : ℤ), qBase (k + 1) + 230) := by
    dsimp [actRankOk]
    split_ifs with hko
    · rw [objRank_mbar32]; simp only [qBase]; omega
    · rw [objRank_mbar40]; simp only [qBase]; omega
  refine .cons_flatten (.cons heq_emptyQ .nil) ?_
  refine .cons_flatten (.symPair (by have := hw1 0 (by decide); simpa using this) (by simp only [qBase]; omega)) ?_
  refine .cons_flatten (.optL (.cons heq_fullQ .nil)) ?_
  refine .cons_flatten (.symPair (by have := hw1 1 (by decide); simpa using this) (by simp only [qBase]; omega)) ?_
  refine .cons_flatten (.optL (.cons (by have := hcp 0 (by decide); simp only [Nat.add_zero, show (0 : Nat) < 3 by decide, ↓reduceIte] at this; dsimp [actRankOk]; rw [this]; omega) .nil)) ?_
  refine .cons_flatten (.symPair (by have := hw1 2 (by decide); simpa using this) (by simp only [qBase]; omega)) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, hcp 1 (by decide)]) .nil)) ?_
  refine .cons_flatten (.symPair (by have := hw1 3 (by decide); simpa using this) (by simp only [qBase]; omega)) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, hcp 2 (by decide)]) .nil)) ?_
  refine .cons_flatten (.cons heq_emptyO .nil) ?_
  refine .cons_flatten (.symPair (by have := hw1 4 (by decide); simpa using this) (by simp only [qBase]; omega)) ?_
  refine .cons_flatten (.optL (.cons heq_fullO .nil)) ?_
  refine .cons_flatten (.symPair (by have := hw1 5 (by decide); simpa using this) (by simp only [qBase]; omega)) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, hcp 3 (by decide)]) .nil)) ?_
  refine .cons_flatten (.symPair (by have := hw1 6 (by decide); simpa using this) (by simp only [qBase]; omega)) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, hcp 4 (by decide)]) .nil)) ?_
  refine .cons_flatten (.symPair (by have := hw1 7 (by decide); simpa using this) (by simp only [qBase]; omega)) ?_
  refine .cons_flatten (.optL (.cons (by simp [actRankOk, hcp 5 (by decide)]) .nil)) .nil

private theorem prodProg_rankedOk (n : Nat) (isLead : Bool) : RankedOk n (prodProg isLead n) := by
  unfold prodProg
  apply (prodPrologue_rankedOk n isLead).append
  split_ifs
  · exact RankedOk.flatMap (fun k _ => prodIter_rankedOk n isLead k)
  · exact .nil

private theorem g2Iter_rankedOk (n q : Nat) : RankedOk n (g2Iter q) := by
  unfold g2Iter
  refine ((((RankedOk.cons ?_ (.cons ?_ .nil)).append (.symPair ?_ (by simp only [qBase]; omega))).append
    (.symPair ?_ (by simp only [qBase]; omega))).append
    (.symPair ?_ (by simp only [qBase]; omega))).append
    (.symPair ?_ (by simp only [qBase]; omega))
  · simp [actRankOk, objRank_bar9, cSlot]
  · simp [actRankOk, objRank_bar10, cSlot]
  · simp [objRank_bar6]
  · rw [objRank_warp n 1 1 (by decide)]
    have h2 : (2 * (q : ℤ)).toNat = 2 * q := by omega
    simp [h2, show (2 * q) / 2 = q by omega]
  · simp [objRank_bar7]
  · rw [objRank_warp n 1 1 (by decide)]
    have h21 : (2 * (q : ℤ) + 1).toNat = 2 * q + 1 := by omega
    simp [h21, show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega]

private theorem g2Prog_rankedOk (n : Nat) : RankedOk n (g2Prog n) := by
  unfold g2Prog
  exact ((commonPrefix_rankedOk n 1).append (.symPair (objRank_bar0 n 0) (by omega))).append
    (.flatMap fun q _ => g2Iter_rankedOk n q)

private theorem g3Prog_rankedOk (n w : Nat) : RankedOk n (g3Prog w) :=
  (commonPrefix_rankedOk n w).append (.symPair (objRank_bar0 n 0) (by omega))

private theorem wgBatchActs_rankedOk (n w wg q slot0 wOff0 gOff0 m : Nat)
    (hwOff : ∀ u ≤ m, objRank n (warpObjId w 2) ((44 * q + wOff0 + u : Nat) : ℤ) = cSlot q (slot0 + 3 * u) + 2)
    (hgOff : ∀ u < m, objRank n (wgObjId wg (34 * q + gOff0 + u)) 0 = cSlot q (slot0 + 3 * u + 2) + 2) :
    RankedOk n (wgBatchActs w wg q slot0 (44 * q + wOff0) (34 * q + gOff0) m) := by
  unfold wgBatchActs
  refine (RankedOk.flatMap fun u hu => ?_).append
    (.symPair (hwOff m (le_refl m)) (by simp [cSlot, qBase]))
  have hum : u < m := List.mem_range.mp hu
  exact (RankedOk.symPair (hwOff u (Nat.le_of_lt hum)) (by simp [cSlot, qBase])).append
    (.cons (by simp [actRankOk, hgOff u hum]) .nil)

private theorem consIter_rankedOk (n w wg : Nat) (isLead : Bool) (q : Nat) :
    RankedOk n (consIter w wg isLead q) := by
  unfold consIter; dsimp only
  have hwa_eval : ∀ rOff < 44, objRank n (warpObjId w 2) ((44 * q + rOff : Nat) : ℤ) =
      cSlot q (if rOff < 8 then 1 + 3 * rOff
        else if rOff == 8 then 25
        else if rOff < 17 then 28 + 3 * (rOff - 9)
        else if rOff == 17 then 52
        else if rOff == 18 then 55
        else if rOff == 19 then 58
        else if rOff < 25 then 60 + 3 * (rOff - 20)
        else if rOff == 25 then 75
        else if rOff < 34 then 79 + 3 * (rOff - 26)
        else if rOff == 34 then 103
        else if rOff == 35 then 106
        else if rOff < 41 then 109 + 3 * (rOff - 36)
        else if rOff == 41 then 124
        else if rOff == 42 then 127
        else 133) + 2 := by
    intro rOff hr
    rw [objRank_warp n w 2 (by decide)]
    have hd : (44 * q + rOff) / 44 = q := by omega
    have hm : (44 * q + rOff) % 44 = rOff := by omega
    simp only [beq_iff_eq, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      ↓reduceIte, Int.toNat_natCast, hd, hm]
  have hwg_eval : ∀ uOff < 34, objRank n (wgObjId wg (34 * q + uOff)) 0 =
      cSlot q (if uOff < 8 then 1 + 3 * uOff + 2
        else if uOff < 16 then 28 + 3 * (uOff - 8) + 2
        else if uOff < 21 then 60 + 3 * (uOff - 16) + 2
        else if uOff < 29 then 79 + 3 * (uOff - 21) + 2
        else 109 + 3 * (uOff - 29) + 2) + 2 := by
    intro uOff hu
    rw [objRank_wg]
    have hd : (34 * q + uOff) / 34 = q := by omega
    have hm : (34 * q + uOff) % 34 = uOff := by omega
    simp only [hd, hm]
  have hb1 : RankedOk n (wgBatchActs w wg q 1 (44 * q) (34 * q) 8) := by
    simpa using wgBatchActs_rankedOk n w wg q 1 0 0 8
      (fun u hu => by
        rw [Nat.add_zero, hwa_eval u (by omega)]
        by_cases h8 : u < 8
        · simp [h8]
        · have hu8 : u = 8 := by omega
          subst hu8; rfl)
      (fun u hu => by rw [Nat.add_zero, hwg_eval u (by omega)]; simp [hu])
  have hb2 : RankedOk n (wgBatchActs w wg q 28 (44 * q + 9) (34 * q + 8) 8) :=
    wgBatchActs_rankedOk n w wg q 28 9 8 8
      (fun u hu => by
        rw [Nat.add_assoc, hwa_eval (9 + u) (by omega)]
        have h1 : ¬(9 + u < 8) := by omega
        have h2 : (9 + u == 8) = false := beq_eq_false_iff_ne.mpr (by omega)
        by_cases h17 : 9 + u < 17
        · simp only [h1, h2, h17, ↓reduceIte, Bool.false_eq_true]; congr 2; omega
        · have hu8 : u = 8 := by omega
          subst hu8; rfl)
      (fun u hu => by
        rw [Nat.add_assoc, hwg_eval (8 + u) (by omega)]
        simp only [show ¬(8 + u < 8) by omega, show 8 + u < 16 by omega, ↓reduceIte]; congr 2; omega)
  have hb3 : RankedOk n (wgBatchActs w wg q 60 (44 * q + 20) (34 * q + 16) 5) :=
    wgBatchActs_rankedOk n w wg q 60 20 16 5
      (fun u hu => by
        rw [Nat.add_assoc, hwa_eval (20 + u) (by omega)]
        have h1 : ¬(20 + u < 8) := by omega
        have h2 : (20 + u == 8) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h3 : ¬(20 + u < 17) := by omega
        have h4 : (20 + u == 17) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h5 : (20 + u == 18) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h6 : (20 + u == 19) = false := beq_eq_false_iff_ne.mpr (by omega)
        by_cases h25 : 20 + u < 25
        · simp only [h1, h2, h3, h4, h5, h6, h25, ↓reduceIte, Bool.false_eq_true]; congr 2; omega
        · have hu5 : u = 5 := by omega
          subst hu5; rfl)
      (fun u hu => by
        rw [Nat.add_assoc, hwg_eval (16 + u) (by omega)]
        simp only [show ¬(16 + u < 8) by omega, show ¬(16 + u < 16) by omega,
          show 16 + u < 21 by omega, ↓reduceIte]; congr 2; omega)
  have hb4 : RankedOk n (wgBatchActs w wg q 79 (44 * q + 26) (34 * q + 21) 8) :=
    wgBatchActs_rankedOk n w wg q 79 26 21 8
      (fun u hu => by
        rw [Nat.add_assoc, hwa_eval (26 + u) (by omega)]
        have h1 : ¬(26 + u < 8) := by omega
        have h2 : (26 + u == 8) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h3 : ¬(26 + u < 17) := by omega
        have h4 : (26 + u == 17) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h5 : (26 + u == 18) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h6 : (26 + u == 19) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h7 : ¬(26 + u < 25) := by omega
        have h8 : (26 + u == 25) = false := beq_eq_false_iff_ne.mpr (by omega)
        by_cases h34 : 26 + u < 34
        · simp only [h1, h2, h3, h4, h5, h6, h7, h8, h34, ↓reduceIte, Bool.false_eq_true]; congr 2; omega
        · have hu8 : u = 8 := by omega
          subst hu8; rfl)
      (fun u hu => by
        rw [Nat.add_assoc, hwg_eval (21 + u) (by omega)]
        simp only [show ¬(21 + u < 8) by omega, show ¬(21 + u < 16) by omega,
          show ¬(21 + u < 21) by omega, show 21 + u < 29 by omega, ↓reduceIte]; congr 2; omega)
  have hb5 : RankedOk n (wgBatchActs w wg q 109 (44 * q + 36) (34 * q + 29) 5) :=
    wgBatchActs_rankedOk n w wg q 109 36 29 5
      (fun u hu => by
        rw [Nat.add_assoc, hwa_eval (36 + u) (by omega)]
        have h1 : ¬(36 + u < 8) := by omega
        have h2 : (36 + u == 8) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h3 : ¬(36 + u < 17) := by omega
        have h4 : (36 + u == 17) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h5 : (36 + u == 18) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h6 : (36 + u == 19) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h7 : ¬(36 + u < 25) := by omega
        have h8 : (36 + u == 25) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h9 : ¬(36 + u < 34) := by omega
        have h10 : (36 + u == 34) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h11 : (36 + u == 35) = false := beq_eq_false_iff_ne.mpr (by omega)
        by_cases h41 : 36 + u < 41
        · simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h41, ↓reduceIte, Bool.false_eq_true]; congr 2; omega
        · have hu5 : u = 5 := by omega
          subst hu5; rfl)
      (fun u hu => by
        rw [Nat.add_assoc, hwg_eval (29 + u) (by omega)]
        simp only [show ¬(29 + u < 8) by omega, show ¬(29 + u < 16) by omega,
          show ¬(29 + u < 21) by omega, show ¬(29 + u < 29) by omega, ↓reduceIte]; congr 2; omega)
  have hq2 : (q : ℤ) / 2 = ((q / 2 : Nat) : ℤ) := by omega
  have heq_fQ : actRankOk n (.waitParity (mbarObjId (if q % 2 = 0 then 0 else 8)) (q % 4 / 2),
      ((q / 2 : Nat) : ℤ), cSlot q 0) := by
    dsimp [actRankOk]
    split_ifs with hqe
    · rw [objRank_mbar0]; simp only [cSlot, qBase]; omega
    · rw [objRank_mbar8]; simp only [cSlot, qBase]; omega
  have heq_fO : actRankOk n (.waitParity (mbarObjId (if q % 2 = 0 then 32 else 40)) (q % 4 / 2),
      ((q / 2 : Nat) : ℤ), cSlot q 27) := by
    dsimp [actRankOk]
    split_ifs with hqe
    · rw [objRank_mbar32]; simp only [cSlot, qBase]; omega
    · rw [objRank_mbar40]; simp only [cSlot, qBase]; omega
  have heq_eO : actRankOk n (.contrib (mbarObjId (if q % 2 = 0 then 48 else 56)) 1,
      ((q / 2 : Nat) : ℤ), cSlot q 108) := by
    dsimp [actRankOk]
    split_ifs with hqe
    · rw [objRank_mbar48]; split_ifs <;> (simp only [cSlot, qBase]; omega)
    · rw [objRank_mbar56]; split_ifs <;> (simp only [cSlot, qBase]; omega)
  have heq_eQ : actRankOk n (.contrib (mbarObjId (if q % 2 = 0 then 16 else 24)) 1,
      ((q / 2 : Nat) : ℤ), cSlot q 135) := by
    dsimp [actRankOk]
    split_ifs with hqe
    · rw [objRank_mbar16]; split_ifs <;> (simp only [cSlot, qBase]; omega)
    · rw [objRank_mbar24]; split_ifs <;> (simp only [cSlot, qBase]; omega)
  refine .cons_flatten (.cons heq_fQ .nil) ?_
  refine .cons_flatten hb1 ?_
  refine .cons_flatten (.cons heq_fO .nil) ?_
  refine .cons_flatten hb2 ?_
  refine .cons_flatten (.cons (by simp [actRankOk, hwg_eval 7 (by decide), cSlot]) .nil) ?_
  refine .cons_flatten (.symPair (by simpa using hwa_eval 18 (by decide)) (by simp only [cSlot, qBase]; omega)) ?_
  refine .cons_flatten (.cons (by simp [actRankOk, hwg_eval 15 (by decide), cSlot]) .nil) ?_
  refine .cons_flatten (.symPair (by simpa using hwa_eval 19 (by decide)) (by simp only [cSlot, qBase]; omega)) ?_
  refine .cons_flatten hb3 ?_
  refine .cons_flatten (.symPair (by simp [objRank_bar5]) (by simp only [cSlot, qBase]; omega)) ?_
  refine .cons_flatten hb4 ?_
  refine .cons_flatten (.cons (by simp [actRankOk, hwg_eval 20 (by decide), cSlot]) .nil) ?_
  refine .cons_flatten (.symPair (by simpa using hwa_eval 35 (by decide)) (by simp only [cSlot, qBase]; omega)) ?_
  refine .cons_flatten (.optL (.cons heq_eO .nil)) ?_
  refine .cons_flatten hb5 ?_
  refine .cons_flatten (.cons (by simp [actRankOk, hwg_eval 28 (by decide), cSlot]) .nil) ?_
  refine .cons_flatten (.symPair (by simpa using hwa_eval 42 (by decide)) (by simp only [cSlot, qBase]; omega)) ?_
  refine .cons_flatten (.symPair (by split_ifs <;> simp [objRank_bar9, objRank_bar10]) (by simp only [cSlot, qBase]; omega)) ?_
  refine .cons_flatten (.cons (by dsimp [actRankOk]; split_ifs <;> simp [objRank_bar6, objRank_bar7, cSlot]) (.cons (by simp [actRankOk, hwg_eval 33 (by decide), cSlot]) .nil)) ?_
  refine .cons_flatten (.symPair (by simpa using hwa_eval 43 (by decide)) (by simp only [cSlot, qBase]; omega)) ?_
  refine .cons_flatten (.optL (.cons heq_eQ .nil)) .nil

private theorem consEpilogue_rankedOk (n : Nat) : RankedOk n (consEpilogue n) := by
  unfold consEpilogue
  exact (((RankedOk.symPair (by simp [objRank_bar1]) (by omega)).append
    (.symPair (by simp [objRank_bar1]) (by omega))).append
    (.symPair (by simp [objRank_bar1]) (by omega))).append
    (.symPair (by simp [objRank_bar1]) (by omega))

private theorem consProg_rankedOk (n w wg : Nat) (isLead : Bool) : RankedOk n (consProg w wg isLead n) := by
  unfold consProg
  refine (((commonPrefix_rankedOk n w).append (.symPair (objRank_bar0 n 0) (by omega))).append
    (.symPair (by rw [objRank_warp n w 0 (by decide)]; simp) (by omega))).append
    ((RankedOk.flatMap fun q _ => consIter_rankedOk n w wg isLead q).append (consEpilogue_rankedOk n))

private theorem copyProg_rankedOk (n c : Nat) : RankedOk n (copyProg c) := by
  unfold copyProg
  by_cases h5 : c < 5
  · simp only [h5, ↓reduceIte]
    exact RankedOk.cons (by simp [actRankOk, objRank_copy, h5])
      (.cons (by simp only [actRankOk, objRank_mbar0, qBase, Int.toNat_zero]; omega) .nil)
  · by_cases h10 : c < 10
    · simp only [h5, h10, ↓reduceIte]
      exact RankedOk.cons (by simp [actRankOk, objRank_copy, h5, h10])
        (.cons (by simp only [actRankOk, objRank_mbar32, qBase, Int.toNat_zero]; omega) .nil)
    · by_cases hj : (c - 10) % 6 < 3
      · simp only [h5, h10, hj, ↓reduceIte]
        refine RankedOk.cons (by simp [actRankOk, objRank_copy, h5, h10, hj]) (.cons ?_ .nil)
        dsimp [actRankOk]
        split_ifs with hko
        · rw [objRank_mbar0]; simp only [qBase]; omega
        · rw [objRank_mbar8]; simp only [qBase]; omega
      · simp only [h5, h10, hj, ↓reduceIte]
        refine RankedOk.cons (by simp [actRankOk, objRank_copy, h5, h10, hj]) (.cons ?_ .nil)
        dsimp [actRankOk]
        split_ifs with hko
        · rw [objRank_mbar32]; simp only [qBase]; omega
        · rw [objRank_mbar40]; simp only [qBase]; omega

private theorem threadProg_rankedOk (n t : Nat) : RankedOk n (threadProg n t) := by
  unfold threadProg
  split_ifs
  · exact prodProg_rankedOk n true
  · exact prodProg_rankedOk n false
  · exact g2Prog_rankedOk n
  · exact g3Prog_rankedOk n (t / 32)
  · exact consProg_rankedOk n (t / 32) 1 (t % 32 == 0)
  · exact consProg_rankedOk n (t / 32) 2 (t % 32 == 0)
  · exact copyProg_rankedOk n (t - 384)

private theorem syncModel_prog_eq {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (t : Fin (summary.numSyncThreads L cid M₀ cuts)) :
    (summary.syncModel L cid M₀ cuts).prog t = (threadProg n t.1).map Prod.fst := by
  have h := hths t.1 t.2
  change ((summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2).map Prod.fst = _
  rw [h]; simp [stripRank]

private theorem syncModel_actAt_eq {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (i : Nat) :
    (summary.syncModel L cid M₀ cuts).actAt (t, i) = ((threadProg n t.1)[i]?).map Prod.fst := by
  simp only [SyncModel.actAt, SyncModel.act, syncModel_prog_eq hths t, List.getElem?_map]

private theorem syncPlan_num_eq {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (i : Nat) :
    (summary.syncPlan L cid M₀ cuts).num (t, i) = (((threadProg n t.1)[i]?).map (·.2.1)).getD 0 := by
  have h := hths t.1 t.2
  change ((((summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2)[i]?).map Prod.snd).getD 0 = _
  rw [h]; simp [stripRank, List.getElem?_map, Option.map_map, Function.comp_def]

private theorem noCircularWait_of_ths {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t)) :
    (summary.syncModel L cid M₀ cuts).NoCircularWait (summary.syncPlan L cid M₀ cuts) := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let evRank : SyncEv (summary.numSyncThreads L cid M₀ cuts) → Nat := fun e =>
    if h : e.2 < (threadProg n e.1.1).length then ((threadProg n e.1.1)[e.2]'h).2.2 else 0
  apply SyncModel.noCircularWait_of_objRank evRank (objRank n)
  · intro t i hi
    have hlen : (M.prog t).length = (threadProg n t.1).length := by
      simp [M, syncModel_prog_eq hths t]
    rw [hlen] at hi
    obtain ⟨_, hstrict⟩ := threadProg_strict n t.1
    simp only [evRank, Nat.lt_of_succ_lt hi, hi, ↓reduceDIte]
    exact hstrict.mono i hi
  · rintro ⟨t, i⟩ o hc
    have hact := SyncModel.actAt_of_contrib hc
    rw [syncModel_actAt_eq hths t i] at hact
    cases hget : (threadProg n t.1)[i]? with
    | none => rw [hget] at hact; cases hact
    | some p =>
      rw [hget] at hact; simp only [Option.map_some, Option.some.injEq] at hact
      have hi : i < (threadProg n t.1).length := by
        cases Nat.lt_or_ge i (threadProg n t.1).length with
        | inl h => exact h
        | inr h => rw [List.getElem?_eq_none h] at hget; cases hget
      have hpeq : (threadProg n t.1)[i]'hi = p := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
      have hpnum : (summary.syncPlan L cid M₀ cuts).num (t, i) = p.2.1 := by rw [syncPlan_num_eq hths t i, hget]; rfl
      have hrok := threadProg_rankedOk n t.1 p (List.mem_of_getElem? hget)
      simp only [evRank, hi, ↓reduceDIte, hpeq, hpnum]
      simpa [actRankOk, hact] using hrok
  · rintro ⟨t, i⟩ o hw
    obtain ⟨p, ha⟩ | ha := SyncModel.waitObj?_eq.mp hw
    · rw [syncModel_actAt_eq hths t i] at ha
      cases hget : (threadProg n t.1)[i]? with
      | none => rw [hget] at ha; cases ha
      | some e =>
        rw [hget] at ha; simp only [Option.map_some, Option.some.injEq] at ha
        have hi : i < (threadProg n t.1).length := by
          cases Nat.lt_or_ge i (threadProg n t.1).length with
          | inl h => exact h
          | inr h => rw [List.getElem?_eq_none h] at hget; cases hget
        have hpeq : (threadProg n t.1)[i]'hi = e := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
        have hpnum : (summary.syncPlan L cid M₀ cuts).num (t, i) = e.2.1 := by rw [syncPlan_num_eq hths t i, hget]; rfl
        have hrok := threadProg_rankedOk n t.1 e (List.mem_of_getElem? hget)
        simp only [evRank, hi, ↓reduceDIte, hpeq, hpnum]
        simpa [actRankOk, ha] using hrok
    · rw [syncModel_actAt_eq hths t i] at ha
      cases hget : (threadProg n t.1)[i]? with
      | none => rw [hget] at ha; cases ha
      | some e =>
        rw [hget] at ha; simp only [Option.map_some, Option.some.injEq] at ha
        have hi : i < (threadProg n t.1).length := by
          cases Nat.lt_or_ge i (threadProg n t.1).length with
          | inl h => exact h
          | inr h => rw [List.getElem?_eq_none h] at hget; cases hget
        have hpeq : (threadProg n t.1)[i]'hi = e := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
        have hpnum : (summary.syncPlan L cid M₀ cuts).num (t, i) = e.2.1 := by rw [syncPlan_num_eq hths t i, hget]; rfl
        have hrok := threadProg_rankedOk n t.1 e (List.mem_of_getElem? hget)
        simp only [evRank, hi, ↓reduceDIte, hpeq, hpnum]
        simpa [actRankOk, ha] using hrok

/-! ## 4. Per-Object DLF Conditions (`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`) -/

private def objOfAct : SyncAct → Nat
  | .contrib o _ => o
  | .waitParity o _ => o
  | .waitRound o => o

private theorem mem_of_contrib {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    {e : SyncEv (summary.numSyncThreads L cid M₀ cuts)} {o : Nat}
    (hc : (summary.syncModel L cid M₀ cuts).contribObj? e = some o) :
    ∃ p, (threadProg n e.1.1)[e.2]? = some p ∧
      p.1 = .contrib o ((summary.syncModel L cid M₀ cuts).amount e) ∧
      (summary.syncPlan L cid M₀ cuts).num e = p.2.1 ∧
      objOfAct p.1 = o := by
  rcases e with ⟨t, i⟩
  have hact := SyncModel.actAt_of_contrib hc
  rw [syncModel_actAt_eq hths t i] at hact
  cases hget : (threadProg n t.1)[i]? with
  | none => rw [hget] at hact; cases hact
  | some p =>
    rw [hget] at hact; simp only [Option.map_some, Option.some.injEq] at hact
    refine ⟨p, rfl, hact, ?_, by rw [hact]; rfl⟩
    rw [syncPlan_num_eq hths t i, hget]; rfl

private theorem mem_of_wait {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    {e : SyncEv (summary.numSyncThreads L cid M₀ cuts)} {o : Nat}
    (hw : (summary.syncModel L cid M₀ cuts).waitObj? e = some o) :
    ∃ p, (threadProg n e.1.1)[e.2]? = some p ∧
      ((∃ par, p.1 = .waitParity o par) ∨ p.1 = .waitRound o) ∧
      (summary.syncPlan L cid M₀ cuts).num e = p.2.1 ∧
      objOfAct p.1 = o := by
  rcases e with ⟨t, i⟩
  rcases SyncModel.waitObj?_eq.mp hw with ⟨par, ha⟩ | ha
  · rw [syncModel_actAt_eq hths t i] at ha
    cases hget : (threadProg n t.1)[i]? with
    | none => rw [hget] at ha; cases ha
    | some p =>
      rw [hget] at ha; simp only [Option.map_some, Option.some.injEq] at ha
      refine ⟨p, rfl, Or.inl ⟨par, ha⟩, ?_, by rw [ha]; rfl⟩
      rw [syncPlan_num_eq hths t i, hget]; rfl
  · rw [syncModel_actAt_eq hths t i] at ha
    cases hget : (threadProg n t.1)[i]? with
    | none => rw [hget] at ha; cases ha
    | some p =>
      rw [hget] at ha; simp only [Option.map_some, Option.some.injEq] at ha
      refine ⟨p, rfl, Or.inr ha, ?_, by rw [ha]; rfl⟩
      rw [syncPlan_num_eq hths t i, hget]; rfl

theorem contrib_of_getElem? {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    {t : Fin (summary.numSyncThreads L cid M₀ cuts)} {i o a rk : Nat} {r : ℤ}
    (h : (threadProg n t.1)[i]? = some (.contrib o a, r, rk)) :
    (summary.syncModel L cid M₀ cuts).contribObj? (t, i) = some o ∧
    (summary.syncModel L cid M₀ cuts).amount (t, i) = a ∧
    (summary.syncPlan L cid M₀ cuts).num (t, i) = r := by
  have ha : (summary.syncModel L cid M₀ cuts).actAt (t, i) = some (.contrib o a) := by
    rw [syncModel_actAt_eq hths t i, h]; rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [SyncModel.contribObj?, ha]
  · simp [SyncModel.amount, ha]
  · rw [syncPlan_num_eq hths t i, h]; rfl

theorem waitParity_of_getElem? {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    {t : Fin (summary.numSyncThreads L cid M₀ cuts)} {i o par rk : Nat} {r : ℤ}
    (h : (threadProg n t.1)[i]? = some (.waitParity o par, r, rk)) :
    (summary.syncModel L cid M₀ cuts).act t i = some (.waitParity o par) ∧
    (summary.syncModel L cid M₀ cuts).waitObj? (t, i) = some o ∧
    (summary.syncPlan L cid M₀ cuts).num (t, i) = r := by
  have ha : (summary.syncModel L cid M₀ cuts).actAt (t, i) = some (.waitParity o par) := by
    rw [syncModel_actAt_eq hths t i, h]; rfl
  refine ⟨ha, ?_, ?_⟩
  · simp [SyncModel.waitObj?, ha]
  · rw [syncPlan_num_eq hths t i, h]; rfl

theorem waitRound_of_getElem? {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    {t : Fin (summary.numSyncThreads L cid M₀ cuts)} {i o rk : Nat} {r : ℤ}
    (h : (threadProg n t.1)[i]? = some (.waitRound o, r, rk)) :
    (summary.syncModel L cid M₀ cuts).waitObj? (t, i) = some o ∧
    (summary.syncPlan L cid M₀ cuts).num (t, i) = r := by
  have ha : (summary.syncModel L cid M₀ cuts).actAt (t, i) = some (.waitRound o) := by
    rw [syncModel_actAt_eq hths t i, h]; rfl
  refine ⟨?_, ?_⟩
  · simp [SyncModel.waitObj?, ha]
  · rw [syncPlan_num_eq hths t i, h]; rfl

private theorem getElem?_lt_length {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge => rw [List.getElem?_eq_none hge] at h; cases h

theorem before_of_rank_lt {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    {t : Fin (summary.numSyncThreads L cid M₀ cuts)} {i j : Nat} {p₁ p₂ : RankedAct}
    (hi : (threadProg n t.1)[i]? = some p₁)
    (hj : (threadProg n t.1)[j]? = some p₂)
    (hlt : p₁.2.2 < p₂.2.2) :
    (summary.syncModel L cid M₀ cuts).Before (summary.syncPlan L cid M₀ cuts) (t, i) (t, j) := by
  have hi' := getElem?_lt_length hi
  have hj' := getElem?_lt_length hj
  have hp1 : (threadProg n t.1)[i]'hi' = p₁ := Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hi)
  have hp2 : (threadProg n t.1)[j]'hj' = p₂ := Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans hj)
  obtain ⟨_, hstrict⟩ := threadProg_strict n t.1
  have hij : i < j := (hstrict.lt_iff hi' hj').mpr (by rw [hp1, hp2]; exact hlt)
  have hlen : ((summary.syncModel L cid M₀ cuts).prog t).length = (threadProg n t.1).length := by
    simp [syncModel_prog_eq hths t]
  exact SyncModel.before_of_prog_lt t hij (by rw [hlen]; exact hj')

private theorem idx_eq_of_rank_eq {n t i j : Nat} {p₁ p₂ : RankedAct}
    (hi : (threadProg n t)[i]? = some p₁)
    (hj : (threadProg n t)[j]? = some p₂)
    (hr : p₁.2.2 = p₂.2.2) : i = j := by
  have hi' := getElem?_lt_length hi
  have hj' := getElem?_lt_length hj
  have hp1 : (threadProg n t)[i]'hi' = p₁ := Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hi)
  have hp2 : (threadProg n t)[j]'hj' = p₂ := Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans hj)
  obtain ⟨_, hstrict⟩ := threadProg_strict n t
  exact hstrict.eq_of_rank_eq hi' hj' (by rw [hp1, hp2]; exact hr)

private theorem hasContribAct_eq_true_iff {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (o : Nat) :
    hasContribAct (summary.allEvaluatedThreads L cid M₀ cuts) o = true ↔
      ∃ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
        p ∈ threadProg n t.1 ∧ ∃ a, p.1 = .contrib o a := by
  unfold hasContribAct
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨t, ht, hacts⟩
    rw [hths t ht, stripRank, List.any_eq_true] at hacts
    obtain ⟨q, hq, hmatch⟩ := hacts
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    cases hpa : p.1 with
    | contrib o' a =>
      rw [hpa] at hmatch; simp only [beq_iff_eq] at hmatch; subst hmatch
      exact ⟨⟨t, ht⟩, p, hp, a, hpa⟩
    | waitParity _ _ => rw [hpa] at hmatch; cases hmatch
    | waitRound _ => rw [hpa] at hmatch; cases hmatch
  · rintro ⟨⟨t, ht⟩, p, hp, a, hpa⟩
    refine ⟨t, ht, ?_⟩
    rw [hths t ht, stripRank, List.any_eq_true]
    exact ⟨(p.1, p.2.1), List.mem_map.mpr ⟨p, hp, rfl⟩, by simp [hpa]⟩

private def finIco {T : Nat} (lo hi : Nat) : Finset (Fin T) :=
  Finset.univ.filter fun t => lo ≤ t.1 ∧ t.1 < hi

private theorem mem_finIco {T lo hi : Nat} {t : Fin T} :
    t ∈ finIco lo hi ↔ lo ≤ t.1 ∧ t.1 < hi := by
  simp [finIco]

private theorem card_finIco {T lo hi : Nat} (hhi : hi ≤ T) :
    (finIco (T := T) lo hi).card = hi - lo := by
  have hbij : (finIco (T := T) lo hi).card = (Finset.Ico lo hi).card := by
    apply Finset.card_bij (fun t _ => t.1)
    · intro t ht; rw [mem_finIco] at ht; exact Finset.mem_Ico.mpr ht
    · intro a _ b _ h; exact Fin.ext h
    · intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k, by omega⟩, mem_finIco.mpr ⟨h1, h2⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

open Classical in
private theorem sum_contrib_eq {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    {o : Nat} {J : ℤ} (S : Finset (Fin (summary.numSyncThreads L cid M₀ cuts)))
    (amt : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat)
    (rk : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat)
    (hmem : ∀ t ∈ S, (.contrib o (amt t), J, rk t) ∈ threadProg n t.1)
    (honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → (∃ a, p.1 = .contrib o a) → p.2.1 = J →
      t ∈ S ∧ p = (.contrib o (amt t), J, rk t)) :
    ∑ e ∈ (summary.syncModel L cid M₀ cuts).events.filter
        (fun e => (summary.syncModel L cid M₀ cuts).contribObj? e = some o ∧
          (summary.syncPlan L cid M₀ cuts).num e = J),
      (summary.syncModel L cid M₀ cuts).amount e =
    ∑ t ∈ S, amt t := by
  apply Finset.sum_bij (fun e _ => e.1)
  · intro e he
    obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
    obtain ⟨p, hget, hact, hpnum, _⟩ := mem_of_contrib hths hc
    exact (honly e.1 p (List.mem_of_getElem? hget) ⟨_, hact⟩ (by rw [← hpnum, hnum])).1
  · rintro ⟨t, i⟩ ha ⟨t', j⟩ hb (rfl : t = t')
    obtain ⟨_, hca, hna⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hcb, hnb⟩ := Finset.mem_filter.mp hb
    obtain ⟨pa, hga, haa, hpna, _⟩ := mem_of_contrib hths hca
    obtain ⟨pb, hgb, hab, hpnb, _⟩ := mem_of_contrib hths hcb
    have hpa := (honly t pa (List.mem_of_getElem? hga) ⟨_, haa⟩ (by rw [← hpna, hna])).2
    have hpb := (honly t pb (List.mem_of_getElem? hgb) ⟨_, hab⟩ (by rw [← hpnb, hnb])).2
    have hij := idx_eq_of_rank_eq hga hgb (by rw [hpa, hpb])
    exact Prod.ext rfl hij
  · intro t ht
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hmem t ht)
    obtain ⟨hc, _, hn⟩ := contrib_of_getElem? hths hi
    exact ⟨(t, i), Finset.mem_filter.mpr ⟨SyncModel.mem_events_of_contrib hc, hc, hn⟩, rfl⟩
  · intro e he
    obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
    obtain ⟨p, hget, hact, hpnum, _⟩ := mem_of_contrib hths hc
    have hpeq := (honly e.1 p (List.mem_of_getElem? hget) ⟨_, hact⟩ (by rw [← hpnum, hnum])).2
    rw [hpeq] at hact; dsimp only at hact
    exact (SyncAct.contrib.inj hact).2.symm

private theorem unused_of_no_mem {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    {o : Nat}
    (hno : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 ≠ o)
    (hph : (summary.syncPlan L cid M₀ cuts).phases o = 0)
    (hneed : ∀ J, 0 < (summary.syncModel L cid M₀ cuts).need o J) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o := by
  have h := SyncModel.unusedObj_conditions
    (M := summary.syncModel L cid M₀ cuts) (P := summary.syncPlan L cid M₀ cuts) (o := o)
    (fun e hc => by
      obtain ⟨p, hget, _, _, ho⟩ := mem_of_contrib hths hc
      exact hno e.1 p (List.mem_of_getElem? hget) ho)
    (fun e hw => by
      obtain ⟨p, hget, _, _, ho⟩ := mem_of_wait hths hw
      exact hno e.1 p (List.mem_of_getElem? hget) ho)
    hph hneed
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private theorem strictMono_gap4_of_step {ph : Nat} {mid : Nat → Nat}
    (hstep : ∀ r, r + 1 < ph → mid r + 2 < mid (r + 1) - 2) :
    ∀ r₁ r₂, r₁ < r₂ → r₂ < ph → mid r₁ + 2 < mid r₂ - 2 := by
  intro r₁ r₂ hlt h2
  have hrec : ∀ d, r₁ + d + 1 < ph → mid r₁ + 2 < mid (r₁ + d + 1) - 2 := by
    intro d
    induction d with
    | zero => intro h; exact hstep r₁ h
    | succ d' ih =>
      intro h
      have h1 := ih (by omega)
      have h2' := hstep (r₁ + d' + 1) (by omega)
      rw [show r₁ + (d' + 1) + 1 = r₁ + d' + 1 + 1 by omega]
      omega
  have heq : r₂ = r₁ + (r₂ - r₁ - 1) + 1 := by omega
  rw [heq]; exact hrec (r₂ - r₁ - 1) (by omega)

open Classical in
private theorem symPair_conditions {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    {o : Nat} (ph : Nat) (S : Finset (Fin (summary.numSyncThreads L cid M₀ cuts))) (mid : Nat → Nat)
    (hneed : ∀ J, (summary.syncModel L cid M₀ cuts).need o J = S.card)
    (hcard : 0 < S.card)
    (hph : (summary.syncPlan L cid M₀ cuts).phases o = ph)
    (hmem : ∀ t ∈ S, ∀ r < ph,
      (.contrib o 1, (r : ℤ), mid r - 2) ∈ threadProg n t.1 ∧
      (.waitRound o, (r : ℤ), mid r + 2) ∈ threadProg n t.1)
    (honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      t ∈ S ∧ ∃ r < ph, p = (.contrib o 1, (r : ℤ), mid r - 2) ∨ p = (.waitRound o, (r : ℤ), mid r + 2))
    (hmono : ∀ r₁ r₂, r₁ < r₂ → r₂ < ph → mid r₁ + 2 < mid r₂ - 2) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; exact hcard, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      obtain ⟨_, r, hr, rfl | rfl⟩ := honly e.1 p (List.mem_of_getElem? hget) hobj
      · have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm
        rw [ha, hpnum, hph]; dsimp only; omega
      · cases hact
    · rw [hph] at hJ
      rw [sum_contrib_eq hths S (fun _ => 1) (fun _ => mid J - 2)
        (fun t ht => (hmem t ht J hJ).1)
        (fun t p hp ⟨a, ha⟩ hnum => by
          obtain ⟨htS, r, hr, rfl | rfl⟩ := honly t p hp (by rw [ha]; rfl)
          · have hrJ : r = J := by dsimp only at hnum; omega
            subst hrJ; exact ⟨htS, rfl⟩
          · cases ha)]
      simp [hneed J]
    · rw [Finset.sum_eq_zero]
      · rw [hneed]; exact hcard
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_contrib hths hc
        obtain ⟨_, r, hr, rfl | rfl⟩ := honly e.1 p (List.mem_of_getElem? hget) hobj <;>
          (dsimp only at hpnum; rw [hph] at hnum; omega)
  · intro e hw
    obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_wait hths hw
    obtain ⟨_, r, hr, rfl | rfl⟩ := honly e.1 p (List.mem_of_getElem? hget) hobj <;>
      (dsimp only at hpnum; rw [hpnum, hph]; omega)
  · rintro x ⟨t, j⟩ hx hy hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    obtain ⟨_, rx, hrx, rfl | rfl⟩ := honly x.1 px (List.mem_of_getElem? hgx) hobx
    swap; · cases hax
    obtain ⟨htS, ry, hry, rfl | rfl⟩ := honly t py (List.mem_of_getElem? hgy) hoby
    swap; · cases hay
    have hry_eq : ry = rx + 1 := by dsimp only at hnx hny; omega
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hmem t htS rx hrx).2
    obtain ⟨hwi, hni⟩ := waitRound_of_getElem? hths hi
    have e1 : M.Before P x (t, i) := SyncModel.before_of_edge (.phase hx hwi (by rw [hnx, hni]))
    have e2 : M.Before P (t, i) (t, j) := before_of_rank_lt hths hi hgy (hmono rx ry (by omega) hry)
    exact SyncModel.before_trans e1 e2
  · rintro ⟨t, i⟩ hw hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    obtain ⟨htS, rw_, hrw, rfl | rfl⟩ := honly t pw (List.mem_of_getElem? hgw) hobw
    · rcases haw with ⟨_, h⟩ | h <;> cases h
    · have hlt' : rw_ + 1 < ph := by dsimp only at hnw; rw [hph] at hlt; omega
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hmem t htS (rw_ + 1) hlt').1
      obtain ⟨hcj, _, hnj⟩ := contrib_of_getElem? hths hj
      refine ⟨(t, j), hcj, by dsimp only at hnw; rw [hnj, hnw]; omega, ?_⟩
      exact before_of_rank_lt hths hgw hj (hmono rw_ (rw_ + 1) (by omega) hlt')

/-! ### Program Component Membership Classifiers -/

private def prodW1Mid (r : Nat) : Nat :=
  if r < 4 then 200 + 20 * r
  else if r < 10 then qBase 0 + 20 + 20 * (r - 4)
  else if r < 16 then qBase 0 + 220 + 20 * (r - 10)
  else
    let k := (r - 16) / 8
    let u := (r - 16) % 8
    if u < 4 then qBase (k + 1) + 20 + 20 * u
    else qBase (k + 1) + 220 + 20 * (u - 4)

private theorem prodW1Mid_step (r : Nat) : prodW1Mid r + 2 < prodW1Mid (r + 1) - 2 := by
  unfold prodW1Mid
  by_cases h1 : r < 4
  · by_cases h1' : r + 1 < 4
    · simp only [h1, h1', ↓reduceIte]; omega
    · simp only [h1, h1', show r + 1 < 10 by omega, ↓reduceIte, qBase]; omega
  · by_cases h2 : r < 10
    · by_cases h2' : r + 1 < 10
      · simp only [h1, show ¬(r + 1 < 4) by omega, h2, h2', ↓reduceIte, qBase]; omega
      · simp only [h1, show ¬(r + 1 < 4) by omega, h2, h2', show r + 1 < 16 by omega, ↓reduceIte, qBase]; omega
    · by_cases h3 : r < 16
      · by_cases h3' : r + 1 < 16
        · simp only [h1, h2, h3, show ¬(r + 1 < 4) by omega, show ¬(r + 1 < 10) by omega, h3', ↓reduceIte, qBase]; omega
        · have hr15 : r = 15 := by omega
          subst hr15; simp [qBase]
      · simp only [h1, h2, h3, show ¬(r + 1 < 4) by omega, show ¬(r + 1 < 10) by omega,
          show ¬(r + 1 < 16) by omega, ↓reduceIte]
        set d := r - 16
        have hsucc : r + 1 - 16 = d + 1 := by omega
        rw [hsucc]
        by_cases hm7 : d % 8 = 7
        · have hd1 : (d + 1) / 8 = d / 8 + 1 := by omega
          have hm1 : (d + 1) % 8 = 0 := by omega
          simp only [hd1, hm1, show ¬(d % 8 < 4) by omega, show (0 : Nat) < 4 by decide, ↓reduceIte, qBase]; omega
        · have hd1 : (d + 1) / 8 = d / 8 := by omega
          have hm1 : (d + 1) % 8 = d % 8 + 1 := by omega
          rw [hd1, hm1]
          split_ifs <;> (simp only [qBase]; omega)

private def consW2Slot (u : Nat) : Nat :=
  if u < 8 then 1 + 3 * u
  else if u == 8 then 25
  else if u < 17 then 28 + 3 * (u - 9)
  else if u == 17 then 52
  else if u == 18 then 55
  else if u == 19 then 58
  else if u < 25 then 60 + 3 * (u - 20)
  else if u == 25 then 75
  else if u < 34 then 79 + 3 * (u - 26)
  else if u == 34 then 103
  else if u == 35 then 106
  else if u < 41 then 109 + 3 * (u - 36)
  else if u == 41 then 124
  else if u == 42 then 127
  else 133

private def consW2Mid (r : Nat) : Nat :=
  cSlot (r / 44) (consW2Slot (r % 44)) + 2

private theorem consW2Slot_step (u : Nat) (hu : u < 43) :
    consW2Slot u + 1 < consW2Slot (u + 1) := by
  interval_cases u <;> decide

private theorem consW2Mid_step (r : Nat) : consW2Mid r + 2 < consW2Mid (r + 1) - 2 := by
  unfold consW2Mid
  by_cases h43 : r % 44 = 43
  · have hd : (r + 1) / 44 = r / 44 + 1 := by omega
    have hm : (r + 1) % 44 = 0 := by omega
    have hs43 : consW2Slot 43 = 133 := by decide
    have hs0 : consW2Slot 0 = 1 := by decide
    rw [hd, hm, h43, hs43, hs0]
    simp only [cSlot, qBase]; omega
  · have hd : (r + 1) / 44 = r / 44 := by omega
    have hm : (r + 1) % 44 = r % 44 + 1 := by omega
    have hlt : r % 44 < 43 := by omega
    have hslot := consW2Slot_step (r % 44) hlt
    rw [hd, hm]; simp only [cSlot, qBase]; omega

private def consWgRank (idx : Nat) : Nat :=
  let q := idx / 34
  let u := idx % 34
  let slot :=
    if u < 8 then 1 + 3 * u + 2
    else if u < 16 then 28 + 3 * (u - 8) + 2
    else if u < 21 then 60 + 3 * (u - 16) + 2
    else if u < 29 then 79 + 3 * (u - 21) + 2
    else 109 + 3 * (u - 29) + 2
  cSlot q slot

private theorem mem_symPair_iff {p : RankedAct} {o mid : Nat} {r : ℤ} :
    p ∈ symPair o r mid ↔ p = (.contrib o 1, r, mid - 2) ∨ p = (.waitRound o, r, mid + 2) := by
  simp [symPair]

private theorem objOfAct_of_mem_symPair {p : RankedAct} {o mid : Nat} {r : ℤ}
    (h : p ∈ symPair o r mid) : objOfAct p.1 = o := by
  rcases mem_symPair_iff.mp h with rfl | rfl <;> rfl

private theorem mem_optL {α : Type} {b : Bool} {xs : List α} {x : α} (h : x ∈ optL b xs) :
    b = true ∧ x ∈ xs := by
  cases b
  · simp [optL] at h
  · exact ⟨rfl, h⟩

private theorem commonPrefix_mem {w : Nat} {p : RankedAct} (h : p ∈ commonPrefix w) :
    ∃ r : Nat, r < 3 ∧ p ∈ symPair (warpObjId w 0) (r : ℤ) (100 + 20 * r) := by
  unfold commonPrefix at h
  simp only [List.mem_append] at h
  rcases h with (h0 | h1) | h2
  · exact ⟨0, by decide, h0⟩
  · exact ⟨1, by decide, h1⟩
  · exact ⟨2, by decide, h2⟩

private theorem prodPrologue_mem {isLead : Bool} {p : RankedAct} (h : p ∈ prodPrologue isLead) :
    (∃ r : Nat, r < 3 ∧ p ∈ symPair (warpObjId 0 0) (r : ℤ) (100 + 20 * r)) ∨
    (∃ r : Nat, r < 16 ∧ p ∈ symPair (warpObjId 0 1) (r : ℤ) (prodW1Mid r)) ∨
    p ∈ symPair (barObjId 0) 0 500 ∨
    p = (.waitParity (mbarObjId 16) 1, -1, qBase 0 + 10) ∨
    p = (.waitParity (mbarObjId 48) 1, -1, qBase 0 + 210) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId 0) 1, 0, qBase 0 + 30)) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId 32) 1, 0, qBase 0 + 230)) ∨
    (isLead = true ∧ ∃ c < 10, p = (.contrib (copyObjId (Nat.pair 0 c)) 1, 0,
      if c < 5 then qBase 0 + 50 + 20 * c else qBase 0 + 250 + 20 * (c - 5))) := by
  unfold prodPrologue at h
  simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨xs, hxs, hpx⟩ := h
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (commonPrefix_mem hpx)
  · exact Or.inr (Or.inl ⟨0, by decide, hpx⟩)
  · exact Or.inr (Or.inl ⟨1, by decide, hpx⟩)
  · exact Or.inr (Or.inl ⟨2, by decide, hpx⟩)
  · exact Or.inr (Or.inl ⟨3, by decide, hpx⟩)
  · exact Or.inr (Or.inr (Or.inl hpx))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inr (Or.inl hpx)))
  · exact Or.inr (Or.inl ⟨4, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩)))))
  · exact Or.inr (Or.inl ⟨5, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 0, by decide, hpx⟩))))))
  · exact Or.inr (Or.inl ⟨6, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 1, by decide, hpx⟩))))))
  · exact Or.inr (Or.inl ⟨7, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 2, by decide, hpx⟩))))))
  · exact Or.inr (Or.inl ⟨8, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 3, by decide, hpx⟩))))))
  · exact Or.inr (Or.inl ⟨9, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 4, by decide, hpx⟩))))))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpx))))
  · exact Or.inr (Or.inl ⟨10, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩))))))
  · exact Or.inr (Or.inl ⟨11, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 5, by decide, hpx⟩))))))
  · exact Or.inr (Or.inl ⟨12, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 6, by decide, hpx⟩))))))
  · exact Or.inr (Or.inl ⟨13, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 7, by decide, hpx⟩))))))
  · exact Or.inr (Or.inl ⟨14, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 8, by decide, hpx⟩))))))
  · exact Or.inr (Or.inl ⟨15, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 9, by decide, hpx⟩))))))

private theorem prodW1Mid_iter (k u : Nat) (hu : u < 8) :
    prodW1Mid (16 + 8 * k + u) =
      if u < 4 then qBase (k + 1) + 20 + 20 * u else qBase (k + 1) + 220 + 20 * (u - 4) := by
  unfold prodW1Mid
  have h1 : ¬(16 + 8 * k + u < 4) := by omega
  have h2 : ¬(16 + 8 * k + u < 10) := by omega
  have h3 : ¬(16 + 8 * k + u < 16) := by omega
  have hd : (16 + 8 * k + u - 16) / 8 = k := by omega
  have hm : (16 + 8 * k + u - 16) % 8 = u := by omega
  simp only [h1, h2, h3, hd, hm, ↓reduceIte]

private theorem prodIter_mem {isLead : Bool} {k : Nat} {p : RankedAct} (h : p ∈ prodIter isLead k) :
    p = (.waitParity (mbarObjId (if k % 2 = 1 then 16 else 24))
          (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0),
          if k % 2 = 1 then (k / 2 : ℤ) else ((k / 2 : ℤ) - 1), qBase (k + 1) + 10) ∨
    p = (.waitParity (mbarObjId (if k % 2 = 1 then 48 else 56))
          (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0),
          if k % 2 = 1 then (k / 2 : ℤ) else ((k / 2 : ℤ) - 1), qBase (k + 1) + 210) ∨
    (∃ u < 8, p ∈ symPair (warpObjId 0 1) ((16 + 8 * k + u : Nat) : ℤ) (prodW1Mid (16 + 8 * k + u))) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId (if k % 2 = 1 then 0 else 8)) 1,
      if k % 2 = 1 then ((k / 2 + 1 : Nat) : ℤ) else ((k / 2 : Nat) : ℤ), qBase (k + 1) + 30)) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId (if k % 2 = 1 then 32 else 40)) 1,
      if k % 2 = 1 then ((k / 2 + 1 : Nat) : ℤ) else ((k / 2 : Nat) : ℤ), qBase (k + 1) + 230)) ∨
    (isLead = true ∧ ∃ j < 6, p = (.contrib (copyObjId (Nat.pair 0 (10 + 6 * k + j))) 1, 0,
      if j < 3 then qBase (k + 1) + 50 + 20 * j else qBase (k + 1) + 250 + 20 * (j - 3))) := by
  unfold prodIter at h; dsimp only at h
  simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨xs, hxs, hpx⟩ := h
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at hpx; exact Or.inl hpx
  · exact Or.inr (Or.inr (Or.inl ⟨0, by decide, by rw [prodW1Mid_iter k 0 (by decide)]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨1, by decide, by rw [prodW1Mid_iter k 1 (by decide)]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 0, by decide, by simpa using hpx⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨2, by decide, by rw [prodW1Mid_iter k 2 (by decide)]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 1, by decide, by simpa using hpx⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨3, by decide, by rw [prodW1Mid_iter k 3 (by decide)]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 2, by decide, by simpa using hpx⟩))))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inl hpx)
  · exact Or.inr (Or.inr (Or.inl ⟨4, by decide, by rw [prodW1Mid_iter k 4 (by decide)]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨5, by decide, by rw [prodW1Mid_iter k 5 (by decide)]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 3, by decide, by simpa using hpx⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨6, by decide, by rw [prodW1Mid_iter k 6 (by decide)]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 4, by decide, by simpa using hpx⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨7, by decide, by rw [prodW1Mid_iter k 7 (by decide)]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 5, by decide, by simpa using hpx⟩))))

private theorem g2Iter_mem {q : Nat} {p : RankedAct} (h : p ∈ g2Iter q) :
    p = (.contrib (barObjId 9) 1, (q : ℤ), qBase q + 410) ∨
    p = (.contrib (barObjId 10) 1, (q : ℤ), qBase q + 420) ∨
    p ∈ symPair (barObjId 6) (q : ℤ) (qBase q + 1500) ∨
    p ∈ symPair (barObjId 7) (q : ℤ) (qBase q + 1600) ∨
    p ∈ symPair (warpObjId 1 1) ((2 * q : Nat) : ℤ) (qBase q + 1520) ∨
    p ∈ symPair (warpObjId 1 1) ((2 * q + 1 : Nat) : ℤ) (qBase q + 1620) := by
  unfold g2Iter at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((((h9 | h10) | h6) | hw0) | h7) | hw1
  · exact Or.inl h9
  · exact Or.inr (Or.inl h10)
  · exact Or.inr (Or.inr (Or.inl h6))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h7)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw1))))

private theorem wgBatchActs_mem {w wg q slot0 wOff gOff m : Nat} {p : RankedAct}
    (h : p ∈ wgBatchActs w wg q slot0 wOff gOff m) :
    (∃ u ≤ m, p ∈ symPair (warpObjId w 2) ((wOff + u : Nat) : ℤ) (cSlot q (slot0 + 3 * u) + 2)) ∨
    (∃ u < m, p = (.contrib (wgObjId wg (gOff + u)) 1, 0, cSlot q (slot0 + 3 * u + 2))) := by
  unfold wgBatchActs at h
  rcases List.mem_append.mp h with hf | hlast
  · obtain ⟨u, hu, hpu⟩ := List.mem_flatMap.mp hf
    have hum := List.mem_range.mp hu
    rcases List.mem_append.mp hpu with hw | hg
    · exact Or.inl ⟨u, Nat.le_of_lt hum, hw⟩
    · simp only [List.mem_singleton] at hg; exact Or.inr ⟨u, hum, hg⟩
  · exact Or.inl ⟨m, le_refl m, hlast⟩

private theorem consW2Mid_eq (q u : Nat) (hu : u < 44) :
    consW2Mid (44 * q + u) = cSlot q (consW2Slot u) + 2 := by
  unfold consW2Mid
  have hd : (44 * q + u) / 44 = q := by omega
  have hm : (44 * q + u) % 44 = u := by omega
  rw [hd, hm]

private theorem consWgRank_eq (q u : Nat) (hu : u < 34) :
    consWgRank (34 * q + u) =
      cSlot q (if u < 8 then 1 + 3 * u + 2
        else if u < 16 then 28 + 3 * (u - 8) + 2
        else if u < 21 then 60 + 3 * (u - 16) + 2
        else if u < 29 then 79 + 3 * (u - 21) + 2
        else 109 + 3 * (u - 29) + 2) := by
  unfold consWgRank
  have hd : (34 * q + u) / 34 = q := by omega
  have hm : (34 * q + u) % 34 = u := by omega
  simp only [hd, hm]

private theorem consIter_mem {w wg : Nat} {isLead : Bool} {q : Nat} {p : RankedAct}
    (h : p ∈ consIter w wg isLead q) :
    p = (.waitParity (mbarObjId (if q % 2 = 0 then 0 else 8)) (q % 4 / 2), ((q / 2 : Nat) : ℤ), cSlot q 0) ∨
    p = (.waitParity (mbarObjId (if q % 2 = 0 then 32 else 40)) (q % 4 / 2), ((q / 2 : Nat) : ℤ), cSlot q 27) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId (if q % 2 = 0 then 48 else 56)) 1, ((q / 2 : Nat) : ℤ), cSlot q 108)) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId (if q % 2 = 0 then 16 else 24)) 1, ((q / 2 : Nat) : ℤ), cSlot q 135)) ∨
    p ∈ symPair (barObjId 5) (q : ℤ) (cSlot q 77 + 2) ∨
    p ∈ symPair (barObjId (if wg = 1 then 9 else 10)) (q : ℤ) (cSlot q 129 + 2) ∨
    p = (.contrib (barObjId (if wg = 1 then 6 else 7)) 1, (q : ℤ), cSlot q 131) ∨
    (∃ u < 44, p ∈ symPair (warpObjId w 2) ((44 * q + u : Nat) : ℤ) (consW2Mid (44 * q + u))) ∨
    (∃ u < 34, p = (.contrib (wgObjId wg (34 * q + u)) 1, 0, consWgRank (34 * q + u))) ∨
    (∃ u < 34, p.1 = .waitParity (wgObjId wg (34 * q + u)) 0 ∧ p.2.1 = 0) := by
  unfold consIter at h; dsimp only at h
  simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨xs, hxs, hpx⟩ := h
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at hpx; exact Or.inl hpx
  · rcases wgBatchActs_mem hpx with ⟨u, hu, hpu⟩ | ⟨u, hu, hpu⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, by omega, ?_⟩)))))))
      rw [consW2Mid_eq q u (by omega)]
      have hs : consW2Slot u = 1 + 3 * u := by interval_cases u <;> decide
      rw [hs]; exact hpu
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, by omega, ?_⟩))))))))
      rw [consWgRank_eq q u (by omega)]; simp only [hu, ↓reduceIte]; exact hpu
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inl hpx)
  · rcases wgBatchActs_mem hpx with ⟨u, hu, hpu⟩ | ⟨u, hu, hpu⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨9 + u, by omega, ?_⟩)))))))
      rw [consW2Mid_eq q (9 + u) (by omega)]
      have hs : consW2Slot (9 + u) = 28 + 3 * u := by interval_cases u <;> decide
      rw [hs, ← Nat.add_assoc]; exact hpu
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨8 + u, by omega, ?_⟩))))))))
      rw [consWgRank_eq q (8 + u) (by omega)]
      simp only [show ¬(8 + u < 8) by omega, show 8 + u < 16 by omega, ↓reduceIte,
        show 8 + u - 8 = u by omega, ← Nat.add_assoc]
      exact hpu
  · simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨7, by decide, by rw [hpx], by rw [hpx]⟩))))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨18, by decide, ?_⟩)))))))
    rw [consW2Mid_eq q 18 (by decide)]; exact hpx
  · simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨15, by decide, by rw [hpx], by rw [hpx]⟩))))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨19, by decide, ?_⟩)))))))
    rw [consW2Mid_eq q 19 (by decide)]; exact hpx
  · rcases wgBatchActs_mem hpx with ⟨u, hu, hpu⟩ | ⟨u, hu, hpu⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨20 + u, by omega, ?_⟩)))))))
      rw [consW2Mid_eq q (20 + u) (by omega)]
      have hs : consW2Slot (20 + u) = 60 + 3 * u := by interval_cases u <;> decide
      rw [hs, ← Nat.add_assoc]; exact hpu
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨16 + u, by omega, ?_⟩))))))))
      rw [consWgRank_eq q (16 + u) (by omega)]
      simp only [show ¬(16 + u < 8) by omega, show ¬(16 + u < 16) by omega,
        show 16 + u < 21 by omega, ↓reduceIte, show 16 + u - 16 = u by omega, ← Nat.add_assoc]
      exact hpu
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpx))))
  · rcases wgBatchActs_mem hpx with ⟨u, hu, hpu⟩ | ⟨u, hu, hpu⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨26 + u, by omega, ?_⟩)))))))
      rw [consW2Mid_eq q (26 + u) (by omega)]
      have hs : consW2Slot (26 + u) = 79 + 3 * u := by interval_cases u <;> decide
      rw [hs, ← Nat.add_assoc]; exact hpu
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨21 + u, by omega, ?_⟩))))))))
      rw [consWgRank_eq q (21 + u) (by omega)]
      simp only [show ¬(21 + u < 8) by omega, show ¬(21 + u < 16) by omega,
        show ¬(21 + u < 21) by omega, show 21 + u < 29 by omega, ↓reduceIte,
        show 21 + u - 21 = u by omega, ← Nat.add_assoc]
      exact hpu
  · simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨20, by decide, by rw [hpx], by rw [hpx]⟩))))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨35, by decide, ?_⟩)))))))
    rw [consW2Mid_eq q 35 (by decide)]; exact hpx
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩))
  · rcases wgBatchActs_mem hpx with ⟨u, hu, hpu⟩ | ⟨u, hu, hpu⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨36 + u, by omega, ?_⟩)))))))
      rw [consW2Mid_eq q (36 + u) (by omega)]
      have hs : consW2Slot (36 + u) = 109 + 3 * u := by interval_cases u <;> decide
      rw [hs, ← Nat.add_assoc]; exact hpu
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨29 + u, by omega, ?_⟩))))))))
      rw [consWgRank_eq q (29 + u) (by omega)]
      simp only [show ¬(29 + u < 8) by omega, show ¬(29 + u < 16) by omega,
        show ¬(29 + u < 21) by omega, show ¬(29 + u < 29) by omega, ↓reduceIte,
        show 29 + u - 29 = u by omega, ← Nat.add_assoc]
      exact hpu
  · simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨28, by decide, by rw [hpx], by rw [hpx]⟩))))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨42, by decide, ?_⟩)))))))
    rw [consW2Mid_eq q 42 (by decide)]; exact hpx
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpx)))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with ha | hw
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨33, by decide, by rw [hw], by rw [hw]⟩))))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨43, by decide, ?_⟩)))))))
    rw [consW2Mid_eq q 43 (by decide)]; exact hpx
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩)))

private theorem consEpilogue_mem {n : Nat} {p : RankedAct} (h : p ∈ consEpilogue n) :
    ∃ r : Nat, r < 4 ∧ p ∈ symPair (barObjId 1) (r : ℤ) (2000 * (n + 2) + 20 * r + 10) := by
  unfold consEpilogue at h
  simp only [List.mem_append] at h
  rcases h with ((h0 | h1) | h2) | h3
  · exact ⟨0, by decide, h0⟩
  · exact ⟨1, by decide, h1⟩
  · exact ⟨2, by decide, h2⟩
  · exact ⟨3, by decide, h3⟩

private theorem objOfAct_ne_of_commonPrefix {w o : Nat} {p : RankedAct}
    (hp : p ∈ commonPrefix w) (hne : o ≠ warpObjId w 0) : objOfAct p.1 ≠ o := by
  obtain ⟨_, _, hs⟩ := commonPrefix_mem hp
  rw [objOfAct_of_mem_symPair hs]; exact hne.symm

/-! ### `summary.objects` Lookup Helpers -/

private theorem find?_objects_none {o : Nat} (h : ∀ ob ∈ summary.objects, ob.objId ≠ o) :
    summary.objects.find? (·.objId == o) = none := by
  rw [List.find?_eq_none]
  intro ob hob; simp [h ob hob]

private theorem syncModel_need_of_find? {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3}
    {o J : Nat} {ob : SyncObjSummary}
    (h2 : o % 5 ≠ 2) (h3 : o % 5 ≠ 3)
    (hfind : summary.objects.find? (·.objId == o) = some ob) :
    (summary.syncModel L cid M₀ cuts).need o J =
      max 1 ((evalInt (cutThreadEnv cuts L cid 0) M₀ ((ob.roundNeeds.lookup J).getD ob.need)).getD 1).toNat := by
  unfold syncModel
  have hd : summary.dynamicCopyWg = true := rfl
  have he : summary.usesExtEval = false := rfl
  have hp : ob.periodicNeeds.isEmpty = true := by
    have hmem := List.mem_of_find?_eq_some hfind
    have hall : summary.objects.all (·.periodicNeeds.isEmpty) = true := by decide
    exact (List.all_eq_true.mp hall) ob hmem
  have hb2 : (o % 5 == 2) = false := beq_eq_false_iff_ne.mpr h2
  have hb3 : (o % 5 == 3) = false := beq_eq_false_iff_ne.mpr h3
  simp only [hd, he, hp, hb2, hb3, hfind, ↓reduceIte, Bool.false_eq_true]

private theorem syncPlan_phases_of_find? {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3}
    {o : Nat} {ob : SyncObjSummary}
    (h2 : o % 5 ≠ 2) (h3 : o % 5 ≠ 3)
    (hfind : summary.objects.find? (·.objId == o) = some ob) :
    (summary.syncPlan L cid M₀ cuts).phases o =
      ((evalInt (cutThreadEnv cuts L cid 0) M₀ ob.phases).getD 0).toNat := by
  unfold syncPlan
  have hd : summary.dynamicCopyWg = true := rfl
  have he : summary.usesExtEval = false := rfl
  have hb2 : (o % 5 == 2) = false := beq_eq_false_iff_ne.mpr h2
  have hb3 : (o % 5 == 3) = false := beq_eq_false_iff_ne.mpr h3
  simp only [hd, he, hb2, hb3, hfind, ↓reduceIte, Bool.or_false, Bool.false_eq_true]

/-! ### Component Object-Set Lemmas & Per-Object Proofs -/

private theorem prodPrologue_obj {isLead : Bool} {p : RankedAct} (h : p ∈ prodPrologue isLead) :
    objOfAct p.1 = warpObjId 0 0 ∨ objOfAct p.1 = warpObjId 0 1 ∨
    objOfAct p.1 = barObjId 0 ∨ objOfAct p.1 = mbarObjId 16 ∨
    objOfAct p.1 = mbarObjId 48 ∨ objOfAct p.1 = mbarObjId 0 ∨
    objOfAct p.1 = mbarObjId 32 ∨ objOfAct p.1 % 5 = 2 := by
  rcases prodPrologue_mem h with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, c, _, rfl⟩
  · exact Or.inl (objOfAct_of_mem_symPair hs)
  · exact Or.inr (Or.inl (objOfAct_of_mem_symPair hs))
  · exact Or.inr (Or.inr (Or.inl (objOfAct_of_mem_symPair hs)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [objOfAct, copyObjId])))))))

private theorem prodIter_obj {isLead : Bool} {k : Nat} {p : RankedAct} (h : p ∈ prodIter isLead k) :
    objOfAct p.1 = mbarObjId 16 ∨ objOfAct p.1 = mbarObjId 24 ∨
    objOfAct p.1 = mbarObjId 48 ∨ objOfAct p.1 = mbarObjId 56 ∨
    objOfAct p.1 = warpObjId 0 1 ∨ objOfAct p.1 = mbarObjId 0 ∨
    objOfAct p.1 = mbarObjId 8 ∨ objOfAct p.1 = mbarObjId 32 ∨
    objOfAct p.1 = mbarObjId 40 ∨ objOfAct p.1 % 5 = 2 := by
  rcases prodIter_mem h with rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, j, _, rfl⟩
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · rw [objOfAct_of_mem_symPair hs]; simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [objOfAct, copyObjId])))))))))

private theorem g2Iter_obj {q : Nat} {p : RankedAct} (h : p ∈ g2Iter q) :
    objOfAct p.1 = barObjId 9 ∨ objOfAct p.1 = barObjId 10 ∨
    objOfAct p.1 = barObjId 6 ∨ objOfAct p.1 = barObjId 7 ∨
    objOfAct p.1 = warpObjId 1 1 := by
  rcases g2Iter_mem h with rfl | rfl | hs | hs | hs | hs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl (objOfAct_of_mem_symPair hs)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (objOfAct_of_mem_symPair hs))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (objOfAct_of_mem_symPair hs))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (objOfAct_of_mem_symPair hs))))

private theorem consIter_obj {w wg : Nat} {isLead : Bool} {q : Nat} {p : RankedAct}
    (h : p ∈ consIter w wg isLead q) :
    objOfAct p.1 = mbarObjId 0 ∨ objOfAct p.1 = mbarObjId 8 ∨
    objOfAct p.1 = mbarObjId 32 ∨ objOfAct p.1 = mbarObjId 40 ∨
    objOfAct p.1 = mbarObjId 48 ∨ objOfAct p.1 = mbarObjId 56 ∨
    objOfAct p.1 = mbarObjId 16 ∨ objOfAct p.1 = mbarObjId 24 ∨
    objOfAct p.1 = barObjId 5 ∨ objOfAct p.1 = barObjId 9 ∨
    objOfAct p.1 = barObjId 10 ∨ objOfAct p.1 = barObjId 6 ∨
    objOfAct p.1 = barObjId 7 ∨
    objOfAct p.1 = warpObjId w 2 ∨ objOfAct p.1 % 5 = 3 := by
  rcases consIter_mem h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hs | hs | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h1, _⟩
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · rw [objOfAct_of_mem_symPair hs]; simp
  · rw [objOfAct_of_mem_symPair hs]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · rw [objOfAct_of_mem_symPair hs]; simp
  · simp [objOfAct, wgObjId]
  · simp [h1, objOfAct, wgObjId]

private theorem copyProg_obj {c : Nat} {p : RankedAct} (h : p ∈ copyProg c) :
    objOfAct p.1 = mbarObjId 0 ∨ objOfAct p.1 = mbarObjId 8 ∨
    objOfAct p.1 = mbarObjId 32 ∨ objOfAct p.1 = mbarObjId 40 ∨
    objOfAct p.1 % 5 = 2 := by
  unfold copyProg at h
  by_cases h5 : c < 5
  · simp only [h5, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · simp [objOfAct, copyObjId]
    · simp [objOfAct]
  · by_cases h10 : c < 10
    · simp only [h5, h10, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · simp [objOfAct, copyObjId]
      · simp [objOfAct]
    · by_cases hj : (c - 10) % 6 < 3
      · simp only [h5, h10, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · simp [objOfAct, copyObjId]
        · dsimp [objOfAct]; split_ifs <;> simp
      · simp only [h5, h10, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · simp [objOfAct, copyObjId]
        · dsimp [objOfAct]; split_ifs <;> simp

private structure TripVals (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (n : Nat) : Prop where
  ht110 : evalInt env M₀ t110 = some (((n + 1) / 2 : Nat) : ℤ)
  ht112 : evalInt env M₀ t112 = some ((max 1 ((n + 1) / 2) : Nat) : ℤ)
  ht113 : evalInt env M₀ t113 = some ((n / 2 : Nat) : ℤ)
  ht114 : evalInt env M₀ t114 = some ((n / 2 : Nat) : ℤ)
  ht115 : evalInt env M₀ t115 = some (n : ℤ)
  ht116 : evalInt env M₀ (.app2 (.zbin .add .int) t116 (.const 16)) = some ((16 + 8 * (n - 1) : Nat) : ℤ)
  ht2n  : evalInt env M₀ (.app3 .selp t39 t117 (.const 0)) = some ((2 * n : Nat) : ℤ)
  ht123 : evalInt env M₀ t123 = some ((44 * n : Nat) : ℤ)

private theorem objCond_bar0 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t)) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (barObjId 0) ∧ M.EnoughAt P (barObjId 0) ∧
    M.NoEarlyArrivalAt P (barObjId 0) ∧ M.NoLappingAt P (barObjId 0) := by
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == barObjId 0) =
      some { objId := 1, need := .const 384, phases := .const 1, symmetric := true } := rfl
  refine symPair_conditions hths 1 (finIco 0 384) (fun _ => 500)
    (fun J => by
      rw [syncModel_need_of_find? (by decide) (by decide) hfind, card_finIco hT]; rfl)
    (by rw [card_finIco hT]; decide)
    (by rw [syncPlan_phases_of_find? (by decide) (by decide) hfind]; rfl)
    ?_ ?_ (fun _ _ h1 h2 => by omega)
  · intro t ht r hr
    have hr0 : r = 0 := by omega
    subst hr0
    obtain ⟨_, ht384⟩ := mem_finIco.mp ht
    unfold threadProg
    split_ifs
    · constructor <;> (unfold prodProg prodPrologue; simp [symPair])
    · constructor <;> (unfold prodProg prodPrologue; simp [symPair])
    · constructor <;> (unfold g2Prog; simp [symPair])
    · constructor <;> (unfold g3Prog; simp [symPair])
    · constructor <;> (unfold consProg; simp [symPair])
    · constructor <;> (unfold consProg; simp [symPair])
  · intro t p hp hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · rcases prodPrologue_mem hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [warpObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [warpObjId, barObjId] at hobj
        · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 0, by decide, mem_symPair_iff.mp hs⟩
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp only [objOfAct, copyObjId, barObjId] at hobj; omega
      · exfalso; split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho
          simp only [barObjId, mbarObjId, warpObjId] at ho; omega
        · cases hlp
    · unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · rcases prodPrologue_mem hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [warpObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [warpObjId, barObjId] at hobj
        · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 0, by decide, mem_symPair_iff.mp hs⟩
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp only [objOfAct, copyObjId, barObjId] at hobj; omega
      · exfalso; split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho
          simp only [barObjId, mbarObjId, warpObjId] at ho; omega
        · cases hlp
    · unfold g2Prog at hp
      simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · exact absurd hobj (objOfAct_ne_of_commonPrefix hcp (by simp [barObjId, warpObjId]))
      · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 0, by decide, mem_symPair_iff.mp hs⟩
      · exfalso; obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := g2Iter_obj hpq; rw [hobj] at ho
        simp only [barObjId, warpObjId] at ho; omega
    · unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact absurd hobj (objOfAct_ne_of_commonPrefix hcp (by simp only [barObjId, warpObjId]; omega))
      · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 0, by decide, mem_symPair_iff.mp hs⟩
    · unfold consProg at hp
      simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exact absurd hobj (objOfAct_ne_of_commonPrefix hcp (by simp only [barObjId, warpObjId]; omega))
      · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 0, by decide, mem_symPair_iff.mp hs⟩
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [barObjId, warpObjId] at hobj; omega
      · exfalso; obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpq; rw [hobj] at ho
        simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
    · unfold consProg at hp
      simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exact absurd hobj (objOfAct_ne_of_commonPrefix hcp (by simp only [barObjId, warpObjId]; omega))
      · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 0, by decide, mem_symPair_iff.mp hs⟩
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [barObjId, warpObjId] at hobj; omega
      · exfalso; obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpq; rw [hobj] at ho
        simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho
      simp only [barObjId, mbarObjId] at ho; omega

private theorem objCond_bar1 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t)) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (barObjId 1) ∧ M.EnoughAt P (barObjId 1) ∧
    M.NoEarlyArrivalAt P (barObjId 1) ∧ M.NoLappingAt P (barObjId 1) := by
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == barObjId 1) =
      some { objId := 6, need := .const 256, phases := .const 4, symmetric := true } := rfl
  refine symPair_conditions hths 4 (finIco 128 384) (fun r => 2000 * (n + 2) + 20 * r + 10)
    (fun J => by rw [syncModel_need_of_find? (by decide) (by decide) hfind, card_finIco hT]; rfl)
    (by rw [card_finIco hT]; decide)
    (by rw [syncPlan_phases_of_find? (by decide) (by decide) hfind]; rfl)
    ?_ ?_ (fun r1 r2 h1 _ => by omega)
  · intro t ht r hr
    obtain ⟨h128, h384⟩ := mem_finIco.mp ht
    have hep : (.contrib (barObjId 1) 1, (r : ℤ), 2000 * (n + 2) + 20 * r + 10 - 2) ∈ consEpilogue n ∧
        (.waitRound (barObjId 1), (r : ℤ), 2000 * (n + 2) + 20 * r + 10 + 2) ∈ consEpilogue n := by
      interval_cases r <;> (constructor <;> simp [consEpilogue, symPair])
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega,
      show ¬(t.1 < 64) by omega, show ¬(t.1 < 128) by omega, h384, ↓reduceIte]
    split_ifs <;> exact ⟨List.mem_append_right _ hep.1, List.mem_append_right _ hep.2⟩
  · intro t p hp hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
        · cases hlp
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
        · cases hlp
    · exfalso; unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · exact objOfAct_ne_of_commonPrefix hcp (by simp [barObjId, warpObjId]) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := g2Iter_obj hpq; rw [hobj] at ho; simp only [barObjId, warpObjId] at ho; omega
    · exfalso; unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [barObjId, warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by simp only [barObjId, warpObjId]; omega) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [barObjId, warpObjId] at hobj; omega
      · exfalso; obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpq; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨r, hr, hs⟩ := consEpilogue_mem hep
        exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, hr, mem_symPair_iff.mp hs⟩
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by simp only [barObjId, warpObjId]; omega) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [barObjId, warpObjId] at hobj; omega
      · exfalso; obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpq; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨r, hr, hs⟩ := consEpilogue_mem hep
        exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, hr, mem_symPair_iff.mp hs⟩
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [barObjId, mbarObjId] at ho; omega

private theorem objCond_bar5 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hTrip : TripVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t)) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (barObjId 5) ∧ M.EnoughAt P (barObjId 5) ∧
    M.NoEarlyArrivalAt P (barObjId 5) ∧ M.NoLappingAt P (barObjId 5) := by
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == barObjId 5) =
      some { objId := 26, need := .const 256, phases := t115, symmetric := true } := rfl
  refine symPair_conditions hths n (finIco 128 384) (fun r => cSlot r 77 + 2)
    (fun J => by rw [syncModel_need_of_find? (by decide) (by decide) hfind, card_finIco hT]; rfl)
    (by rw [card_finIco hT]; decide)
    (by rw [syncPlan_phases_of_find? (by decide) (by decide) hfind]; simp [hTrip.ht115])
    ?_ ?_ (fun r1 r2 h1 _ => by simp only [cSlot, qBase]; omega)
  · intro t ht r hr
    obtain ⟨h128, h384⟩ := mem_finIco.mp ht
    have hmem_it : ∀ w wg isLead, (.contrib (barObjId 5) 1, (r : ℤ), cSlot r 77 + 2 - 2) ∈ consIter w wg isLead r ∧
        (.waitRound (barObjId 5), (r : ℤ), cSlot r 77 + 2 + 2) ∈ consIter w wg isLead r := fun w wg isLead => by
      constructor <;> (unfold consIter; simp [List.mem_flatten, symPair])
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega,
      show ¬(t.1 < 64) by omega, show ¬(t.1 < 128) by omega, h384, ↓reduceIte]
    split_ifs <;>
      exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, (hmem_it _ _ _).1⟩)),
             List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, (hmem_it _ _ _).2⟩))⟩
  · intro t p hp hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
        · cases hlp
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
        · cases hlp
    · exfalso; unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · exact objOfAct_ne_of_commonPrefix hcp (by simp [barObjId, warpObjId]) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := g2Iter_obj hpq; rw [hobj] at ho; simp only [barObjId, warpObjId] at ho; omega
    · exfalso; unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [barObjId, warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by simp only [barObjId, warpObjId]; omega) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [barObjId, warpObjId] at hobj; omega
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        rcases consIter_mem hpq with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hs | hs | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h1, _⟩
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [barObjId, mbarObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [barObjId, mbarObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [barObjId, mbarObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [barObjId, mbarObjId] at hobj
        · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, q, List.mem_range.mp hq, mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
        · exfalso; simp [objOfAct, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, barObjId, wgObjId] at hobj; omega
        · exfalso; rw [h1] at hobj; simp only [objOfAct, barObjId, wgObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by simp only [barObjId, warpObjId]; omega) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [barObjId, warpObjId] at hobj; omega
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        rcases consIter_mem hpq with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hs | hs | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h1, _⟩
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [barObjId, mbarObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [barObjId, mbarObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [barObjId, mbarObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [barObjId, mbarObjId] at hobj
        · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, q, List.mem_range.mp hq, mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
        · exfalso; simp [objOfAct, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, barObjId, wgObjId] at hobj; omega
        · exfalso; rw [h1] at hobj; simp only [objOfAct, barObjId, wgObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId] at hobj
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [barObjId, mbarObjId] at ho; omega

private theorem objCond_warp0 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (w : Nat) (hw : w < 12) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (warpObjId w 0) ∧ M.EnoughAt P (warpObjId w 0) ∧
    M.NoEarlyArrivalAt P (warpObjId w 0) ∧ M.NoLappingAt P (warpObjId w 0) := by
  have hT : 32 * w + 32 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 32 * w + 32 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == warpObjId w 0) =
      some { objId := warpObjId w 0, need := .const 32,
             phases := .const (if w < 4 then 3 else 4), symmetric := true } := by
    interval_cases w <;> rfl
  have hm2 : warpObjId w 0 % 5 ≠ 2 := by simp only [warpObjId]; omega
  have hm3 : warpObjId w 0 % 5 ≠ 3 := by simp only [warpObjId]; omega
  refine symPair_conditions hths (if w < 4 then 3 else 4) (finIco (32 * w) (32 * w + 32))
    (fun r => if r < 3 then 100 + 20 * r else 600)
    (fun J => by rw [syncModel_need_of_find? hm2 hm3 hfind, card_finIco hT]; dsimp only [List.lookup, Option.getD]; rw [evalInt_const]; dsimp only [Option.getD]; omega)
    (by rw [card_finIco hT]; omega)
    (by rw [syncPlan_phases_of_find? hm2 hm3 hfind]; dsimp only; split_ifs <;> rfl)
    ?_ ?_ (fun r1 r2 h1 h2 => by split_ifs at h2 ⊢ <;> omega)
  · intro t ht r hr
    obtain ⟨hlo, hhi⟩ := mem_finIco.mp ht
    have hw_div : t.1 / 32 = w := by omega
    have hcp : ∀ (r' : Nat) (hr' : r' < 3),
        (.contrib (warpObjId w 0) 1, (r' : ℤ), 100 + 20 * r' - 2) ∈ commonPrefix w ∧
        (.waitRound (warpObjId w 0), (r' : ℤ), 100 + 20 * r' + 2) ∈ commonPrefix w := fun r' hr' => by
      interval_cases r' <;> (constructor <;> simp [commonPrefix, symPair])
    by_cases hr3 : r < 3
    · simp only [hr3, ↓reduceIte]
      have ⟨hc, hwr⟩ := hcp r hr3
      unfold threadProg
      split_ifs
      · have hw0 : w = 0 := by omega
        subst hw0; constructor <;> (unfold prodProg prodPrologue; simp [List.mem_flatten, hc, hwr])
      · have hw0 : w = 0 := by omega
        subst hw0; constructor <;> (unfold prodProg prodPrologue; simp [List.mem_flatten, hc, hwr])
      · have hw1 : w = 1 := by omega
        subst hw1; constructor <;> (unfold g2Prog; simp [hc, hwr])
      · rw [hw_div]; constructor <;> (unfold g3Prog; simp [hc, hwr])
      · rw [hw_div]; constructor <;> (unfold consProg; simp [hc, hwr])
      · rw [hw_div]; constructor <;> (unfold consProg; simp [hc, hwr])
      · omega
    · have hw4 : ¬(w < 4) := by split_ifs at hr <;> omega
      have hr_eq : r = 3 := by split_ifs at hr <;> omega
      subst hr_eq
      simp only [hr3, ↓reduceIte]
      unfold threadProg
      simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega,
        show ¬(t.1 < 64) by omega, show ¬(t.1 < 128) by omega, show t.1 < 384 by omega, ↓reduceIte]
      rw [hw_div]
      split_ifs <;> (constructor <;> (unfold consProg; simp [symPair]))
  · intro t p hp hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · rcases prodPrologue_mem hpr with ⟨r, hr, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · have hw0 : w = 0 := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          subst hw0; exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, by simp [hr], by simpa [hr] using mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, copyObjId, warpObjId] at hobj; omega
      · exfalso; split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega
        · cases hlp
    · unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · rcases prodPrologue_mem hpr with ⟨r, hr, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · have hw0 : w = 0 := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          subst hw0; exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, by simp [hr], by simpa [hr] using mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, copyObjId, warpObjId] at hobj; omega
      · exfalso; split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega
        · cases hlp
    · unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · obtain ⟨r, hr, hs⟩ := commonPrefix_mem hcp
        have hw1 : w = 1 := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        subst hw1; exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, by simp [hr], by simpa [hr] using mem_symPair_iff.mp hs⟩
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
      · exfalso; obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := g2Iter_obj hpq; rw [hobj] at ho; simp only [barObjId, warpObjId] at ho; omega
    · unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · obtain ⟨r, hr, hs⟩ := commonPrefix_mem hcp
        have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        refine ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, ?_, by rw [hw_eq] at hs; simpa [hr] using mem_symPair_iff.mp hs⟩
        split_ifs <;> omega
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · obtain ⟨r, hr, hs⟩ := commonPrefix_mem hcp
        have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        refine ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, ?_, by rw [hw_eq] at hs; simpa [hr] using mem_symPair_iff.mp hs⟩
        split_ifs <;> omega
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
      · have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [warpObjId] at hobj; omega
        refine ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 3, ?_, by rw [hw_eq] at hw0; simpa using mem_symPair_iff.mp hw0⟩
        simp only [show ¬(w < 4) by omega, ↓reduceIte]; decide
      · exfalso; obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpq; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · obtain ⟨r, hr, hs⟩ := commonPrefix_mem hcp
        have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        refine ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, ?_, by rw [hw_eq] at hs; simpa [hr] using mem_symPair_iff.mp hs⟩
        split_ifs <;> omega
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
      · have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [warpObjId] at hobj; omega
        refine ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 3, ?_, by rw [hw_eq] at hw0; simpa using mem_symPair_iff.mp hw0⟩
        simp only [show ¬(w < 4) by omega, ↓reduceIte]; decide
      · exfalso; obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpq; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega

private theorem objCond_warp01 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hTrip : TripVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t)) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (warpObjId 0 1) ∧ M.EnoughAt P (warpObjId 0 1) ∧
    M.NoEarlyArrivalAt P (warpObjId 0 1) ∧ M.NoLappingAt P (warpObjId 0 1) := by
  have hT : 32 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 32 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == warpObjId 0 1) =
      some { objId := 9, need := .const 32, phases := .app2 (.zbin .add .int) t116 (.const 16), symmetric := true } := rfl
  refine symPair_conditions hths (16 + 8 * (n - 1)) (finIco 0 32) prodW1Mid
    (fun J => by rw [syncModel_need_of_find? (by decide) (by decide) hfind, card_finIco hT]; rfl)
    (by rw [card_finIco hT]; decide)
    (by rw [syncPlan_phases_of_find? (by decide) (by decide) hfind, hTrip.ht116]; exact Int.toNat_natCast _)
    ?_ ?_ (strictMono_gap4_of_step fun r _ => prodW1Mid_step r)
  · intro t ht r hr
    obtain ⟨_, h32⟩ := mem_finIco.mp ht
    have hmem_p : ∀ isLead,
        (.contrib (warpObjId 0 1) 1, (r : ℤ), prodW1Mid r - 2) ∈ prodProg isLead n ∧
        (.waitRound (warpObjId 0 1), (r : ℤ), prodW1Mid r + 2) ∈ prodProg isLead n := fun isLead => by
      unfold prodProg
      by_cases hr16 : r < 16
      · have hpr : (.contrib (warpObjId 0 1) 1, (r : ℤ), prodW1Mid r - 2) ∈ prodPrologue isLead ∧
            (.waitRound (warpObjId 0 1), (r : ℤ), prodW1Mid r + 2) ∈ prodPrologue isLead := by
          interval_cases r <;> (constructor <;> simp [prodPrologue, prodW1Mid, symPair, List.mem_flatten])
        exact ⟨List.mem_append_left _ hpr.1, List.mem_append_left _ hpr.2⟩
      · have hn2 : 2 ≤ n := by omega
        set k := (r - 16) / 8
        set u := (r - 16) % 8
        have hk : k < n - 1 := by omega
        have hu : u < 8 := by omega
        have hr_eq : r = 16 + 8 * k + u := by omega
        have hmid : prodW1Mid r = if u < 4 then qBase (k + 1) + 20 + 20 * u else qBase (k + 1) + 220 + 20 * (u - 4) := by
          rw [hr_eq]; exact prodW1Mid_iter k u hu
        have hit : (.contrib (warpObjId 0 1) 1, (r : ℤ), prodW1Mid r - 2) ∈ prodIter isLead k ∧
            (.waitRound (warpObjId 0 1), (r : ℤ), prodW1Mid r + 2) ∈ prodIter isLead k := by
          rw [hmid, hr_eq]
          interval_cases u <;> (constructor <;> (unfold prodIter; simp [List.mem_flatten, symPair]))
        simp only [hn2, ↓reduceIte]
        exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hit.1⟩),
               List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hit.2⟩)⟩
    unfold threadProg
    by_cases h0 : t.1 = 0
    · simp only [h0, ↓reduceIte]; exact hmem_p true
    · simp only [h0, h32, ↓reduceIte]; exact hmem_p false
  · intro t p hp hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · rcases prodPrologue_mem hpr with ⟨_, _, hs⟩ | ⟨r, hr, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [warpObjId] at hobj
        · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, by omega, mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, warpObjId] at hobj
        · exfalso; simp only [objOfAct, copyObjId, warpObjId] at hobj; omega
      · split_ifs at hlp with hn2
        · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
          have hkn := List.mem_range.mp hk
          rcases prodIter_mem hpk with rfl | rfl | ⟨u, hu, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
          · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 16 + 8 * k + u, by omega, mem_symPair_iff.mp hs⟩
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
          · exfalso; simp only [objOfAct, copyObjId, warpObjId] at hobj; omega
        · cases hlp
    · unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · rcases prodPrologue_mem hpr with ⟨_, _, hs⟩ | ⟨r, hr, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [warpObjId] at hobj
        · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, by omega, mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, warpObjId] at hobj
        · exfalso; simp only [objOfAct, copyObjId, warpObjId] at hobj; omega
      · split_ifs at hlp with hn2
        · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
          have hkn := List.mem_range.mp hk
          rcases prodIter_mem hpk with rfl | rfl | ⟨u, hu, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
          · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 16 + 8 * k + u, by omega, mem_symPair_iff.mp hs⟩
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
          · exfalso; simp only [objOfAct, copyObjId, warpObjId] at hobj; omega
        · cases hlp
    · exfalso; unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · exact objOfAct_ne_of_commonPrefix hcp (by simp [warpObjId]) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := g2Iter_obj hpq; rw [hobj] at ho; simp only [barObjId, warpObjId] at ho; omega
    · exfalso; unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
    · exfalso; unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
      · rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [warpObjId] at hobj; omega
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpq; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
    · exfalso; unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
      · rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [warpObjId] at hobj; omega
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpq; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega

private theorem objCond_warp11 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hTrip : TripVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t)) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (warpObjId 1 1) ∧ M.EnoughAt P (warpObjId 1 1) ∧
    M.NoEarlyArrivalAt P (warpObjId 1 1) ∧ M.NoLappingAt P (warpObjId 1 1) := by
  have hT : 64 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 64 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == warpObjId 1 1) =
      some { objId := 83886089, need := .const 32, phases := .app3 .selp t39 t117 (.const 0), symmetric := true } := rfl
  let mid : Nat → Nat := fun r => if r % 2 = 0 then qBase (r / 2) + 1520 else qBase (r / 2) + 1620
  refine symPair_conditions hths (2 * n) (finIco 32 64) mid
    (fun J => by rw [syncModel_need_of_find? (by decide) (by decide) hfind, card_finIco hT]; rfl)
    (by rw [card_finIco hT]; decide)
    (by rw [syncPlan_phases_of_find? (by decide) (by decide) hfind, hTrip.ht2n]; exact Int.toNat_natCast _)
    ?_ ?_ (fun r1 r2 h1 _ => by dsimp only [mid]; split_ifs <;> (simp only [qBase]; omega))
  · intro t ht r hr
    obtain ⟨h32, h64⟩ := mem_finIco.mp ht
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, h64, ↓reduceIte]
    unfold g2Prog
    have hq : r / 2 < n := by omega
    by_cases he : r % 2 = 0
    · constructor <;>
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r / 2, List.mem_range.mpr hq, by
          dsimp only [mid]; simp only [he, ↓reduceIte]
          rw [show (r : ℤ) = ((2 * (r / 2) : Nat) : ℤ) by omega]; simp [g2Iter, symPair]⟩)
    · constructor <;>
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r / 2, List.mem_range.mpr hq, by
          dsimp only [mid]; simp only [he, ↓reduceIte]
          rw [show (r : ℤ) = ((2 * (r / 2) + 1 : Nat) : ℤ) by omega]; simp [g2Iter, symPair]⟩)
  · intro t p hp hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
        · cases hlp
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
        · cases hlp
    · unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by simp [warpObjId]) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        have hqn := List.mem_range.mp hq
        rcases g2Iter_mem hpq with rfl | rfl | hs | hs | hs | hs
        · exfalso; simp [objOfAct, barObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, barObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
        · refine ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 2 * q, by omega, ?_⟩
          have hm : mid (2 * q) = qBase q + 1520 := by dsimp [mid]; simp [show (2 * q) / 2 = q by omega]
          rw [hm]; exact mem_symPair_iff.mp hs
        · refine ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 2 * q + 1, by omega, ?_⟩
          have hm : mid (2 * q + 1) = qBase q + 1620 := by
            dsimp [mid]; simp [show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1) / 2 = q by omega]
          rw [hm]; exact mem_symPair_iff.mp hs
    · exfalso; unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
    · exfalso; unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
      · rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [warpObjId] at hobj; omega
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpq; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
    · exfalso; unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
      · rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [warpObjId] at hobj; omega
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpq; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega

private theorem wgBatchActs_mem_warp {w wg q slot0 wOff gOff m u : Nat} (hu : u ≤ m) :
    (.contrib (warpObjId w 2) 1, ((wOff + u : Nat) : ℤ), cSlot q (slot0 + 3 * u) + 2 - 2) ∈
      wgBatchActs w wg q slot0 wOff gOff m ∧
    (.waitRound (warpObjId w 2), ((wOff + u : Nat) : ℤ), cSlot q (slot0 + 3 * u) + 2 + 2) ∈
      wgBatchActs w wg q slot0 wOff gOff m := by
  unfold wgBatchActs
  by_cases hlt : u < m
  · constructor <;>
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hlt, by simp [symPair]⟩)
  · have heq : u = m := by omega
    subst heq
    constructor <;> exact List.mem_append_right _ (by simp [symPair])

private theorem consIter_mem_warp (w wg : Nat) (isLead : Bool) (q u : Nat) (hu : u < 44) :
    (.contrib (warpObjId w 2) 1, ((44 * q + u : Nat) : ℤ), consW2Mid (44 * q + u) - 2) ∈ consIter w wg isLead q ∧
    (.waitRound (warpObjId w 2), ((44 * q + u : Nat) : ℤ), consW2Mid (44 * q + u) + 2) ∈ consIter w wg isLead q := by
  rw [consW2Mid_eq q u hu]
  by_cases h1 : u ≤ 8
  · have hs : consW2Slot u = 1 + 3 * u := by interval_cases u <;> decide
    rw [hs]
    have ⟨hc, hw⟩ := wgBatchActs_mem_warp (w := w) (wg := wg) (q := q) (slot0 := 1) (wOff := 44 * q) (gOff := 34 * q) (m := 8) h1
    exact ⟨by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hc⟩,
           by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hw⟩⟩
  · by_cases h2 : u ≤ 17
    · have hs : consW2Slot u = 28 + 3 * (u - 9) := by interval_cases u <;> decide
      have ha : 44 * q + u = 44 * q + 9 + (u - 9) := by omega
      rw [hs, ha]
      have ⟨hc, hw⟩ := wgBatchActs_mem_warp (w := w) (wg := wg) (q := q) (slot0 := 28) (wOff := 44 * q + 9) (gOff := 34 * q + 8) (m := 8) (u := u - 9) (by omega)
      exact ⟨by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hc⟩,
             by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hw⟩⟩
    · by_cases h18 : u = 18
      · subst h18; constructor <;> (unfold consIter; simp [List.mem_flatten, consW2Slot, symPair])
      · by_cases h19 : u = 19
        · subst h19; constructor <;> (unfold consIter; simp [List.mem_flatten, consW2Slot, symPair])
        · by_cases h3 : u ≤ 25
          · have hu20 : 20 ≤ u := by omega
            have hs : consW2Slot u = 60 + 3 * (u - 20) := by interval_cases u <;> decide
            have ha : 44 * q + u = 44 * q + 20 + (u - 20) := by omega
            rw [hs, ha]
            have ⟨hc, hw⟩ := wgBatchActs_mem_warp (w := w) (wg := wg) (q := q) (slot0 := 60) (wOff := 44 * q + 20) (gOff := 34 * q + 16) (m := 5) (u := u - 20) (by omega)
            exact ⟨by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hc⟩,
                   by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hw⟩⟩
          · by_cases h4 : u ≤ 34
            · have hs : consW2Slot u = 79 + 3 * (u - 26) := by interval_cases u <;> decide
              have ha : 44 * q + u = 44 * q + 26 + (u - 26) := by omega
              rw [hs, ha]
              have ⟨hc, hw⟩ := wgBatchActs_mem_warp (w := w) (wg := wg) (q := q) (slot0 := 79) (wOff := 44 * q + 26) (gOff := 34 * q + 21) (m := 8) (u := u - 26) (by omega)
              exact ⟨by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hc⟩,
                     by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hw⟩⟩
            · by_cases h35 : u = 35
              · subst h35; constructor <;> (unfold consIter; simp [List.mem_flatten, consW2Slot, symPair])
              · by_cases h5 : u ≤ 41
                · have hu36 : 36 ≤ u := by omega
                  have hs : consW2Slot u = 109 + 3 * (u - 36) := by interval_cases u <;> decide
                  have ha : 44 * q + u = 44 * q + 36 + (u - 36) := by omega
                  rw [hs, ha]
                  have ⟨hc, hw⟩ := wgBatchActs_mem_warp (w := w) (wg := wg) (q := q) (slot0 := 109) (wOff := 44 * q + 36) (gOff := 34 * q + 29) (m := 5) (u := u - 36) (by omega)
                  exact ⟨by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hc⟩,
                         by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hw⟩⟩
                · by_cases h42 : u = 42
                  · subst h42; constructor <;> (unfold consIter; simp [List.mem_flatten, consW2Slot, symPair])
                  · have h43 : u = 43 := by omega
                    subst h43; constructor <;> (unfold consIter; simp [List.mem_flatten, consW2Slot, symPair])

private theorem objCond_warp2 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hTrip : TripVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (w : Nat) (hw4 : 4 ≤ w) (hw12 : w < 12) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (warpObjId w 2) ∧ M.EnoughAt P (warpObjId w 2) ∧
    M.NoEarlyArrivalAt P (warpObjId w 2) ∧ M.NoLappingAt P (warpObjId w 2) := by
  have hT : 32 * w + 32 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 32 * w + 32 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == warpObjId w 2) =
      some { objId := warpObjId w 2, need := .const 32, phases := t123, symmetric := true } := by
    interval_cases w <;> rfl
  have hm2 : warpObjId w 2 % 5 ≠ 2 := by simp only [warpObjId]; omega
  have hm3 : warpObjId w 2 % 5 ≠ 3 := by simp only [warpObjId]; omega
  refine symPair_conditions hths (44 * n) (finIco (32 * w) (32 * w + 32)) consW2Mid
    (fun J => by rw [syncModel_need_of_find? hm2 hm3 hfind, card_finIco hT]; dsimp only [List.lookup, Option.getD]; rw [evalInt_const]; dsimp only [Option.getD]; omega)
    (by rw [card_finIco hT]; omega)
    (by rw [syncPlan_phases_of_find? hm2 hm3 hfind, hTrip.ht123]; exact Int.toNat_natCast _)
    ?_ ?_ (strictMono_gap4_of_step fun r _ => consW2Mid_step r)
  · intro t ht r hr
    obtain ⟨hlo, hhi⟩ := mem_finIco.mp ht
    have hw_div : t.1 / 32 = w := by omega
    set q := r / 44
    set u := r % 44
    have hq : q < n := by omega
    have hu : u < 44 := by omega
    have hr_eq : r = 44 * q + u := by omega
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega,
      show ¬(t.1 < 64) by omega, show ¬(t.1 < 128) by omega, show t.1 < 384 by omega, ↓reduceIte]
    rw [hw_div, hr_eq]
    split_ifs <;>
      exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, (consIter_mem_warp w _ _ q u hu).1⟩)),
             List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, (consIter_mem_warp w _ _ q u hu).2⟩))⟩
  · intro t p hp hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
        · cases hlp
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
        · cases hlp
    · exfalso; unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := g2Iter_obj hpq; rw [hobj] at ho; simp only [barObjId, warpObjId] at ho; omega
    · exfalso; unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [warpObjId] at hobj; omega
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        have hqn := List.mem_range.mp hq
        rcases consIter_mem hpq with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hs | hs | rfl | ⟨u, hu, hs⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h1, _⟩
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; simp [objOfAct, barObjId, warpObjId] at hobj; omega
        · have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          rw [hw_eq] at hs
          exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 44 * q + u, by omega, mem_symPair_iff.mp hs⟩
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; rw [h1] at hobj; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [warpObjId] at hobj; omega
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        have hqn := List.mem_range.mp hq
        rcases consIter_mem hpq with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hs | hs | rfl | ⟨u, hu, hs⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h1, _⟩
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; simp [objOfAct, barObjId, warpObjId] at hobj; omega
        · have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          rw [hw_eq] at hs
          exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 44 * q + u, by omega, mem_symPair_iff.mp hs⟩
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; rw [h1] at hobj; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega

private theorem objCond_barW {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hTrip : TripVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (wg : Nat) (hwg : wg = 1 ∨ wg = 2) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    let o := barObjId (if wg = 1 then 9 else 10)
    M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let bW := if wg = 1 then 9 else 10
  let bA := if wg = 1 then 6 else 7
  let o := barObjId bW
  let oA := barObjId bA
  let cLo := if wg = 1 then 128 else 256
  let cHi := if wg = 1 then 256 else 384
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := o, need := .const 160, phases := t115, symmetric := false } := by
    rcases hwg with rfl | rfl <;> rfl
  have hm2 : o % 5 ≠ 2 := by rcases hwg with rfl | rfl <;> decide
  have hm3 : o % 5 ≠ 3 := by rcases hwg with rfl | rfl <;> decide
  have hneed : ∀ J, M.need o J = 160 := fun J => by
    rw [syncModel_need_of_find? hm2 hm3 hfind]; rfl
  have hph : P.phases o = n := by
    rw [syncPlan_phases_of_find? hm2 hm3 hfind, hTrip.ht115]; exact Int.toNat_natCast _
  have h128 : 128 ≤ cLo := by rcases hwg with rfl | rfl <;> decide
  have hcHi384 : cHi ≤ 384 := by rcases hwg with rfl | rfl <;> decide
  have hcDiff : cHi - cLo = 128 := by rcases hwg with rfl | rfl <;> decide
  have hcLo_lt : cLo < cHi := by rcases hwg with rfl | rfl <;> decide
  have ho_mod : o = 46 ∨ o = 51 := by rcases hwg with rfl | rfl <;> simp [o, bW, barObjId]
  let S : Finset (Fin (summary.numSyncThreads L cid M₀ cuts)) := finIco 32 64 ∪ finIco cLo cHi
  have hScard : S.card = 160 := by
    have hdisj : Disjoint (finIco (T := summary.numSyncThreads L cid M₀ cuts) 32 64) (finIco cLo cHi) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have := mem_finIco.mp h1; have := mem_finIco.mp h2; omega
    rw [Finset.card_union_of_disjoint hdisj, card_finIco (by omega), card_finIco (by omega)]
    omega
  let rkC : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat → Nat := fun t q =>
    if t.1 < 64 then qBase q + (if wg = 1 then 410 else 420) else cSlot q 129
  have hmem_g2 : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (q : Nat),
      32 ≤ t.1 → t.1 < 64 → q < n →
      (.contrib o 1, (q : ℤ), qBase q + (if wg = 1 then 410 else 420)) ∈ threadProg n t.1 ∧
      (.waitRound oA, (q : ℤ), qBase q + (if wg = 1 then 1500 else 1600) + 2) ∈ threadProg n t.1 := by
    intro t q h1 h2 hqn
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, h2, ↓reduceIte]
    unfold g2Prog
    rcases hwg with rfl | rfl <;>
      exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by simp [g2Iter, o, bW]⟩),
             List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by simp [g2Iter, symPair, oA, bA]⟩)⟩
  have hmem_c : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (q : Nat),
      cLo ≤ t.1 → t.1 < cHi → q < n →
      (.contrib o 1, (q : ℤ), cSlot q 129) ∈ threadProg n t.1 ∧
      (.waitRound o, (q : ℤ), cSlot q 129 + 4) ∈ threadProg n t.1 ∧
      (.contrib oA 1, (q : ℤ), cSlot q 131) ∈ threadProg n t.1 := by
    intro t q h1 h2 hqn
    unfold threadProg
    rcases hwg with rfl | rfl
    · dsimp only [cLo, cHi] at h1 h2; simp only [↓reduceIte] at h1 h2
      simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 64) by omega,
        show ¬(t.1 < 128) by omega, show t.1 < 256 by omega, ↓reduceIte]
      refine ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by unfold consIter; simp [List.mem_flatten, symPair, o, bW]⟩)),
              List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by unfold consIter; simp [List.mem_flatten, symPair, o, bW]⟩)),
              List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by unfold consIter; simp [List.mem_flatten, oA, bA]⟩))⟩
    · dsimp only [cLo, cHi] at h1 h2; simp only [show ¬(2 = 1) by decide, ↓reduceIte] at h1 h2
      simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 64) by omega,
        show ¬(t.1 < 128) by omega, show ¬(t.1 < 256) by omega, show t.1 < 384 by omega, ↓reduceIte]
      refine ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by unfold consIter; simp [List.mem_flatten, symPair, o, bW]⟩)),
              List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by unfold consIter; simp [List.mem_flatten, symPair, o, bW]⟩)),
              List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by unfold consIter; simp [List.mem_flatten, oA, bA]⟩))⟩
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (32 ≤ t.1 ∧ t.1 < 64 ∧ ∃ q < n, p = (.contrib o 1, (q : ℤ), qBase q + (if wg = 1 then 410 else 420))) ∨
      (cLo ≤ t.1 ∧ t.1 < cHi ∧ ∃ q < n, p = (.contrib o 1, (q : ℤ), cSlot q 129) ∨ p = (.waitRound o, (q : ℤ), cSlot q 129 + 4)) := by
    intro t p hp hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; rcases ho_mod with heq | heq <;> (rw [heq] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega)
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; rcases ho_mod with heq | heq <;> (rw [heq] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega)
        · cases hlp
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; rcases ho_mod with heq | heq <;> (rw [heq] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega)
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; rcases ho_mod with heq | heq <;> (rw [heq] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega)
        · cases hlp
    · unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by rcases ho_mod with heq | heq <;> (rw [heq]; simp only [warpObjId]; omega)) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bW, barObjId] at hobj
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        have hqn := List.mem_range.mp hq
        rcases g2Iter_mem hpq with rfl | rfl | hs | hs | hs | hs
        · rcases hwg with rfl | rfl
          · exact Or.inl ⟨by omega, h64, q, hqn, rfl⟩
          · exfalso; simp [objOfAct, o, bW, barObjId] at hobj
        · rcases hwg with rfl | rfl
          · exfalso; simp [objOfAct, o, bW, barObjId] at hobj
          · exact Or.inl ⟨by omega, h64, q, hqn, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bW, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bW, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bW, barObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bW, barObjId, warpObjId] at hobj
    · exfalso; unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by rcases ho_mod with heq | heq <;> (rw [heq]; simp only [warpObjId]; omega)) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bW, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by rcases ho_mod with heq | heq <;> (rw [heq]; simp only [warpObjId]; omega)) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bW, barObjId] at hobj
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [warpObjId] at hobj; omega)
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        have hqn := List.mem_range.mp hq
        rcases consIter_mem hpq with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hs | hs | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h1, _⟩
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bW, barObjId, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bW, barObjId, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bW, barObjId, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bW, barObjId, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bW, barObjId] at hobj
        · rcases hwg with rfl | rfl
          · exact Or.inr ⟨by dsimp [cLo]; omega, by dsimp [cHi]; omega, q, hqn, by simpa [o, bW] using mem_symPair_iff.mp hs⟩
          · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, bW, barObjId] at hobj
        · exfalso; rcases hwg with rfl | rfl <;> simp [objOfAct, o, bW, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [warpObjId] at hobj; omega)
        · exfalso; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [objOfAct, wgObjId] at hobj; omega)
        · exfalso; rw [h1] at hobj; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [objOfAct, wgObjId] at hobj; omega)
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bW, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by rcases ho_mod with heq | heq <;> (rw [heq]; simp only [warpObjId]; omega)) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bW, barObjId] at hobj
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [warpObjId] at hobj; omega)
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        have hqn := List.mem_range.mp hq
        rcases consIter_mem hpq with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hs | hs | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h1, _⟩
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bW, barObjId, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bW, barObjId, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bW, barObjId, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bW, barObjId, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bW, barObjId] at hobj
        · rcases hwg with rfl | rfl
          · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, bW, barObjId] at hobj
          · exact Or.inr ⟨by dsimp [cLo]; omega, by dsimp [cHi]; omega, q, hqn, by simpa [o, bW] using mem_symPair_iff.mp hs⟩
        · exfalso; rcases hwg with rfl | rfl <;> simp [objOfAct, o, bW, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [warpObjId] at hobj; omega)
        · exfalso; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [objOfAct, wgObjId] at hobj; omega)
        · exfalso; rw [h1] at hobj; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [objOfAct, wgObjId] at hobj; omega)
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bW, barObjId] at hobj
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho
      rcases ho_mod with heq | heq <;> (rw [heq] at ho; simp only [mbarObjId] at ho; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; decide, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, q, hqn, hp⟩ | ⟨_, _, q, hqn, hp | hp⟩
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm
        rw [ha, hpnum, hph]; omega
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm
        rw [ha, hpnum, hph]; omega
      · rw [hp] at hact; cases hact
    · rw [hph] at hJ
      rw [sum_contrib_eq hths S (fun _ => 1) (fun t => rkC t J)
        (fun t ht => by
          rcases Finset.mem_union.mp ht with h1 | h2
          · obtain ⟨a, b⟩ := mem_finIco.mp h1
            dsimp only [rkC]; simp only [b, ↓reduceIte]; exact (hmem_g2 t J a b hJ).1
          · obtain ⟨a, b⟩ := mem_finIco.mp h2
            dsimp only [rkC]; simp only [show ¬(t.1 < 64) by omega, ↓reduceIte]
            exact (hmem_c t J a b hJ).1)
        (fun t p hp ⟨a, ha⟩ hnum => by
          rcases honly t p hp (by rw [ha]; rfl) with ⟨h1, h2, q, _, hpeq⟩ | ⟨h1, h2, q, _, hpeq | hpeq⟩
          · have hqJ : q = J := by rw [hpeq] at hnum; dsimp only at hnum; omega
            subst hqJ
            exact ⟨Finset.mem_union_left _ (mem_finIco.mpr ⟨h1, h2⟩), by dsimp only [rkC]; simp only [h2, ↓reduceIte]; exact hpeq⟩
          · have hqJ : q = J := by rw [hpeq] at hnum; dsimp only at hnum; omega
            subst hqJ
            exact ⟨Finset.mem_union_right _ (mem_finIco.mpr ⟨h1, h2⟩),
              by dsimp only [rkC]; simp only [show ¬(t.1 < 64) by omega, ↓reduceIte]; exact hpeq⟩
          · rw [hpeq] at ha; cases ha)]
      rw [Finset.sum_const, smul_eq_mul, mul_one, hScard, hneed J]
    · rw [Finset.sum_eq_zero]
      · rw [hneed]; decide
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_contrib hths hc
        rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, q, hqn, hp⟩ | ⟨_, _, q, hqn, hp | hp⟩ <;>
          (rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; omega)
  · intro e hw
    obtain ⟨p, hget, haw, hpnum, hobj⟩ := mem_of_wait hths hw
    rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, q, hqn, hp⟩ | ⟨_, _, q, hqn, hp | hp⟩ <;>
      (rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; omega)
  · rintro x ⟨ty, jy⟩ hx hy hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    have hqx : ∃ qx < n, P.num x = (qx : ℤ) := by
      rcases honly x.1 px (List.mem_of_getElem? hgx) hobx with ⟨_, _, q, hqn, hp⟩ | ⟨_, _, q, hqn, hp | hp⟩
      · exact ⟨q, hqn, by rw [hnx, hp]⟩
      · exact ⟨q, hqn, by rw [hnx, hp]⟩
      · rw [hp] at hax; cases hax
    obtain ⟨qx, hqxn, hqxeq⟩ := hqx
    rcases honly ty py (List.mem_of_getElem? hgy) hoby with ⟨h1, h2, qy, hqyn, hpy⟩ | ⟨h1, h2, qy, hqyn, hpy | hpy⟩
    · have hqy_eq : qy = qx + 1 := by rw [hpy] at hny; dsimp only at hny; rw [hny, hqxeq] at hxy; omega
      let tc : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨cLo, by omega⟩
      have htc_lo : cLo ≤ tc.1 := le_refl _
      have htc_hi : tc.1 < cHi := hcLo_lt
      obtain ⟨iw, hiw⟩ := List.mem_iff_getElem?.mp (hmem_c tc qx htc_lo htc_hi hqxn).2.1
      obtain ⟨icA, hicA⟩ := List.mem_iff_getElem?.mp (hmem_c tc qx htc_lo htc_hi hqxn).2.2
      obtain ⟨iwA, hiwA⟩ := List.mem_iff_getElem?.mp (hmem_g2 ty qx h1 h2 hqxn).2
      obtain ⟨hww, hnw⟩ := waitRound_of_getElem? hths hiw
      obtain ⟨hcA, _, hnA⟩ := contrib_of_getElem? hths hicA
      obtain ⟨hwwA, hnwA⟩ := waitRound_of_getElem? hths hiwA
      have e1 : M.Before P x (tc, iw) := SyncModel.before_of_edge (.phase hx hww (by rw [hqxeq, hnw]))
      have e2 : M.Before P (tc, iw) (tc, icA) := before_of_rank_lt hths hiw hicA (by simp only [cSlot, qBase]; omega)
      have e3 : M.Before P (tc, icA) (ty, iwA) := SyncModel.before_of_edge (.phase hcA hwwA (by rw [hnA, hnwA]))
      have e4 : M.Before P (ty, iwA) (ty, jy) := before_of_rank_lt hths hiwA hgy (by rw [hpy, hqy_eq]; rcases hwg with rfl | rfl <;> (simp only [qBase, ↓reduceIte, show ¬(2 = 1) by decide]; omega))
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 e4))
    · have hqy_eq : qy = qx + 1 := by rw [hpy] at hny; dsimp only at hny; rw [hny, hqxeq] at hxy; omega
      obtain ⟨iw, hiw⟩ := List.mem_iff_getElem?.mp (hmem_c ty qx h1 h2 hqxn).2.1
      obtain ⟨hww, hnw⟩ := waitRound_of_getElem? hths hiw
      have e1 : M.Before P x (ty, iw) := SyncModel.before_of_edge (.phase hx hww (by rw [hqxeq, hnw]))
      have e2 : M.Before P (ty, iw) (ty, jy) := before_of_rank_lt hths hiw hgy (by rw [hpy, hqy_eq]; simp only [cSlot, qBase]; omega)
      exact SyncModel.before_trans e1 e2
    · rw [hpy] at hay; cases hay
  · rintro ⟨t, i⟩ hw hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    rcases honly t pw (List.mem_of_getElem? hgw) hobw with ⟨_, _, _, _, hpw⟩ | ⟨h1, h2, q, _, hpw | hpw⟩
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · have hq1 : q + 1 < n := by rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt; omega
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hmem_c t (q + 1) h1 h2 hq1).1
      obtain ⟨hcj, _, hnj⟩ := contrib_of_getElem? hths hj
      refine ⟨(t, j), hcj, by rw [hnj, hnw, hpw]; dsimp only; omega, ?_⟩
      exact before_of_rank_lt hths hgw hj (by rw [hpw]; simp only [cSlot, qBase]; omega)

private theorem objCond_barA {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hTrip : TripVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (wg : Nat) (hwg : wg = 1 ∨ wg = 2) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    let o := barObjId (if wg = 1 then 6 else 7)
    M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let bA := if wg = 1 then 6 else 7
  let bW := if wg = 1 then 9 else 10
  let o := barObjId bA
  let oW := barObjId bW
  let cLo := if wg = 1 then 128 else 256
  let cHi := if wg = 1 then 256 else 384
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := o, need := .const 160, phases := t115, symmetric := false } := by
    rcases hwg with rfl | rfl <;> rfl
  have hm2 : o % 5 ≠ 2 := by rcases hwg with rfl | rfl <;> decide
  have hm3 : o % 5 ≠ 3 := by rcases hwg with rfl | rfl <;> decide
  have hneed : ∀ J, M.need o J = 160 := fun J => by
    rw [syncModel_need_of_find? hm2 hm3 hfind]; rfl
  have hph : P.phases o = n := by
    rw [syncPlan_phases_of_find? hm2 hm3 hfind, hTrip.ht115]; exact Int.toNat_natCast _
  have h128 : 128 ≤ cLo := by rcases hwg with rfl | rfl <;> decide
  have hcHi384 : cHi ≤ 384 := by rcases hwg with rfl | rfl <;> decide
  have hcDiff : cHi - cLo = 128 := by rcases hwg with rfl | rfl <;> decide
  have ho_mod : o = 31 ∨ o = 36 := by rcases hwg with rfl | rfl <;> simp [o, bA, barObjId]
  let S : Finset (Fin (summary.numSyncThreads L cid M₀ cuts)) := finIco 32 64 ∪ finIco cLo cHi
  have hScard : S.card = 160 := by
    have hdisj : Disjoint (finIco (T := summary.numSyncThreads L cid M₀ cuts) 32 64) (finIco cLo cHi) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have := mem_finIco.mp h1; have := mem_finIco.mp h2; omega
    rw [Finset.card_union_of_disjoint hdisj, card_finIco (by omega), card_finIco (by omega)]
    omega
  let rkC : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat → Nat := fun t q =>
    if t.1 < 64 then qBase q + (if wg = 1 then 1500 else 1600) - 2 else cSlot q 131
  have hmem_g2 : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (q : Nat),
      32 ≤ t.1 → t.1 < 64 → q < n →
      (.contrib o 1, (q : ℤ), qBase q + (if wg = 1 then 1500 else 1600) - 2) ∈ threadProg n t.1 ∧
      (.waitRound o, (q : ℤ), qBase q + (if wg = 1 then 1500 else 1600) + 2) ∈ threadProg n t.1 ∧
      (.contrib oW 1, (q : ℤ), qBase q + (if wg = 1 then 410 else 420)) ∈ threadProg n t.1 := by
    intro t q h1 h2 hqn
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, h2, ↓reduceIte]
    unfold g2Prog
    rcases hwg with rfl | rfl <;>
      exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by simp [g2Iter, symPair, o, bA]⟩),
             List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by simp [g2Iter, symPair, o, bA]⟩),
             List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by simp [g2Iter, oW, bW]⟩)⟩
  have hmem_c : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (q : Nat),
      cLo ≤ t.1 → t.1 < cHi → q < n →
      (.contrib o 1, (q : ℤ), cSlot q 131) ∈ threadProg n t.1 ∧
      (.waitRound oW, (q : ℤ), cSlot q 129 + 4) ∈ threadProg n t.1 := by
    intro t q h1 h2 hqn
    unfold threadProg
    rcases hwg with rfl | rfl
    · dsimp only [cLo, cHi] at h1 h2; simp only [↓reduceIte] at h1 h2
      simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 64) by omega,
        show ¬(t.1 < 128) by omega, show t.1 < 256 by omega, ↓reduceIte]
      exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by unfold consIter; simp [List.mem_flatten, o, bA]⟩)),
             List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by unfold consIter; simp [List.mem_flatten, symPair, oW, bW]⟩))⟩
    · dsimp only [cLo, cHi] at h1 h2; simp only [show ¬(2 = 1) by decide, ↓reduceIte] at h1 h2
      simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 64) by omega,
        show ¬(t.1 < 128) by omega, show ¬(t.1 < 256) by omega, show t.1 < 384 by omega, ↓reduceIte]
      exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by unfold consIter; simp [List.mem_flatten, o, bA]⟩)),
             List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, by unfold consIter; simp [List.mem_flatten, symPair, oW, bW]⟩))⟩
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (32 ≤ t.1 ∧ t.1 < 64 ∧ ∃ q < n,
        p = (.contrib o 1, (q : ℤ), qBase q + (if wg = 1 then 1500 else 1600) - 2) ∨
        p = (.waitRound o, (q : ℤ), qBase q + (if wg = 1 then 1500 else 1600) + 2)) ∨
      (cLo ≤ t.1 ∧ t.1 < cHi ∧ ∃ q < n, p = (.contrib o 1, (q : ℤ), cSlot q 131)) := by
    intro t p hp hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; rcases ho_mod with heq | heq <;> (rw [heq] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega)
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; rcases ho_mod with heq | heq <;> (rw [heq] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega)
        · cases hlp
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; rcases ho_mod with heq | heq <;> (rw [heq] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega)
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho; rcases ho_mod with heq | heq <;> (rw [heq] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega)
        · cases hlp
    · unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by rcases ho_mod with heq | heq <;> (rw [heq]; simp only [warpObjId]; omega)) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bA, barObjId] at hobj
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        have hqn := List.mem_range.mp hq
        rcases g2Iter_mem hpq with rfl | rfl | hs | hs | hs | hs
        · exfalso; rcases hwg with rfl | rfl <;> simp [objOfAct, o, bA, barObjId] at hobj
        · exfalso; rcases hwg with rfl | rfl <;> simp [objOfAct, o, bA, barObjId] at hobj
        · rcases hwg with rfl | rfl
          · exact Or.inl ⟨by omega, h64, q, hqn, by simpa [o, bA] using mem_symPair_iff.mp hs⟩
          · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, bA, barObjId] at hobj
        · rcases hwg with rfl | rfl
          · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, bA, barObjId] at hobj
          · exact Or.inl ⟨by omega, h64, q, hqn, by simpa [o, bA] using mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bA, barObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bA, barObjId, warpObjId] at hobj
    · exfalso; unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by rcases ho_mod with heq | heq <;> (rw [heq]; simp only [warpObjId]; omega)) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bA, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by rcases ho_mod with heq | heq <;> (rw [heq]; simp only [warpObjId]; omega)) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bA, barObjId] at hobj
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [warpObjId] at hobj; omega)
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        have hqn := List.mem_range.mp hq
        rcases consIter_mem hpq with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hs | hs | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h1, _⟩
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bA, barObjId, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bA, barObjId, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bA, barObjId, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bA, barObjId, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bA, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bA, barObjId] at hobj
        · rcases hwg with rfl | rfl
          · exact Or.inr ⟨by dsimp [cLo]; omega, by dsimp [cHi]; omega, q, hqn, rfl⟩
          · exfalso; simp [objOfAct, o, bA, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [warpObjId] at hobj; omega)
        · exfalso; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [objOfAct, wgObjId] at hobj; omega)
        · exfalso; rw [h1] at hobj; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [objOfAct, wgObjId] at hobj; omega)
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bA, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · exfalso; exact objOfAct_ne_of_commonPrefix hcp (by rcases ho_mod with heq | heq <;> (rw [heq]; simp only [warpObjId]; omega)) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bA, barObjId] at hobj
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [warpObjId] at hobj; omega)
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        have hqn := List.mem_range.mp hq
        rcases consIter_mem hpq with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hs | hs | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h1, _⟩
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bA, barObjId, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bA, barObjId, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bA, barObjId, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; rcases hwg with rfl | rfl <;> (split_ifs at hobj <;> simp [o, bA, barObjId, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bA, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bA, barObjId] at hobj
        · rcases hwg with rfl | rfl
          · exfalso; simp [objOfAct, o, bA, barObjId] at hobj
          · exact Or.inr ⟨by dsimp [cLo]; omega, by dsimp [cHi]; omega, q, hqn, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [warpObjId] at hobj; omega)
        · exfalso; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [objOfAct, wgObjId] at hobj; omega)
        · exfalso; rw [h1] at hobj; rcases ho_mod with heq | heq <;> (rw [heq] at hobj; simp only [objOfAct, wgObjId] at hobj; omega)
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; rcases hwg with rfl | rfl <;> simp [o, bA, barObjId] at hobj
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho
      rcases ho_mod with heq | heq <;> (rw [heq] at ho; simp only [mbarObjId] at ho; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; decide, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, q, hqn, hp | hp⟩ | ⟨_, _, q, hqn, hp⟩
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm
        rw [ha, hpnum, hph]; omega
      · rw [hp] at hact; cases hact
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm
        rw [ha, hpnum, hph]; omega
    · rw [hph] at hJ
      rw [sum_contrib_eq hths S (fun _ => 1) (fun t => rkC t J)
        (fun t ht => by
          rcases Finset.mem_union.mp ht with h1 | h2
          · obtain ⟨a, b⟩ := mem_finIco.mp h1
            dsimp only [rkC]; simp only [b, ↓reduceIte]; exact (hmem_g2 t J a b hJ).1
          · obtain ⟨a, b⟩ := mem_finIco.mp h2
            dsimp only [rkC]; simp only [show ¬(t.1 < 64) by omega, ↓reduceIte]
            exact (hmem_c t J a b hJ).1)
        (fun t p hp ⟨a, ha⟩ hnum => by
          rcases honly t p hp (by rw [ha]; rfl) with ⟨h1, h2, q, _, hpeq | hpeq⟩ | ⟨h1, h2, q, _, hpeq⟩
          · have hqJ : q = J := by rw [hpeq] at hnum; dsimp only at hnum; omega
            subst hqJ
            exact ⟨Finset.mem_union_left _ (mem_finIco.mpr ⟨h1, h2⟩), by dsimp only [rkC]; simp only [h2, ↓reduceIte]; exact hpeq⟩
          · rw [hpeq] at ha; cases ha
          · have hqJ : q = J := by rw [hpeq] at hnum; dsimp only at hnum; omega
            subst hqJ
            exact ⟨Finset.mem_union_right _ (mem_finIco.mpr ⟨h1, h2⟩),
              by dsimp only [rkC]; simp only [show ¬(t.1 < 64) by omega, ↓reduceIte]; exact hpeq⟩)]
      rw [Finset.sum_const, smul_eq_mul, mul_one, hScard, hneed J]
    · rw [Finset.sum_eq_zero]
      · rw [hneed]; decide
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_contrib hths hc
        rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, q, hqn, hp | hp⟩ | ⟨_, _, q, hqn, hp⟩ <;>
          (rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; omega)
  · intro e hw
    obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_wait hths hw
    rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, q, hqn, hp | hp⟩ | ⟨_, _, q, hqn, hp⟩ <;>
      (rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; omega)
  · rintro x ⟨ty, jy⟩ hx hy hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    have hqx : ∃ qx < n, P.num x = (qx : ℤ) := by
      rcases honly x.1 px (List.mem_of_getElem? hgx) hobx with ⟨_, _, q, hqn, hp | hp⟩ | ⟨_, _, q, hqn, hp⟩
      · exact ⟨q, hqn, by rw [hnx, hp]⟩
      · rw [hp] at hax; cases hax
      · exact ⟨q, hqn, by rw [hnx, hp]⟩
    obtain ⟨qx, hqxn, hqxeq⟩ := hqx
    rcases honly ty py (List.mem_of_getElem? hgy) hoby with ⟨h1, h2, qy, hqyn, hpy | hpy⟩ | ⟨h1, h2, qy, hqyn, hpy⟩
    · have hqy_eq : qy = qx + 1 := by rw [hpy] at hny; dsimp only at hny; rw [hny, hqxeq] at hxy; omega
      obtain ⟨iw, hiw⟩ := List.mem_iff_getElem?.mp (hmem_g2 ty qx h1 h2 hqxn).2.1
      obtain ⟨hww, hnw⟩ := waitRound_of_getElem? hths hiw
      have e1 : M.Before P x (ty, iw) := SyncModel.before_of_edge (.phase hx hww (by rw [hqxeq, hnw]))
      have e2 : M.Before P (ty, iw) (ty, jy) := before_of_rank_lt hths hiw hgy (by rw [hpy, hqy_eq]; rcases hwg with rfl | rfl <;> (simp only [qBase, ↓reduceIte, show ¬(2 = 1) by decide]; omega))
      exact SyncModel.before_trans e1 e2
    · rw [hpy] at hay; cases hay
    · have hqy_eq : qy = qx + 1 := by rw [hpy] at hny; dsimp only at hny; rw [hny, hqxeq] at hxy; omega
      let t32 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨32, by omega⟩
      obtain ⟨iw, hiw⟩ := List.mem_iff_getElem?.mp (hmem_g2 t32 qx (by dsimp [t32]; omega) (by dsimp [t32]; omega) hqxn).2.1
      obtain ⟨icW, hicW⟩ := List.mem_iff_getElem?.mp (hmem_g2 t32 qy (by dsimp [t32]; omega) (by dsimp [t32]; omega) hqyn).2.2
      obtain ⟨iwW, hiwW⟩ := List.mem_iff_getElem?.mp (hmem_c ty qy h1 h2 hqyn).2
      obtain ⟨hww, hnw⟩ := waitRound_of_getElem? hths hiw
      obtain ⟨hcW, _, hnW⟩ := contrib_of_getElem? hths hicW
      obtain ⟨hwwW, hnwW⟩ := waitRound_of_getElem? hths hiwW
      have e1 : M.Before P x (t32, iw) := SyncModel.before_of_edge (.phase hx hww (by rw [hqxeq, hnw]))
      have e2 : M.Before P (t32, iw) (t32, icW) := before_of_rank_lt hths hiw hicW (by rw [hqy_eq]; rcases hwg with rfl | rfl <;> (simp only [qBase, ↓reduceIte, show ¬(2 = 1) by decide]; omega))
      have e3 : M.Before P (t32, icW) (ty, iwW) := SyncModel.before_of_edge (.phase hcW hwwW (by rw [hnW, hnwW]))
      have e4 : M.Before P (ty, iwW) (ty, jy) := before_of_rank_lt hths hiwW hgy (by rw [hpy]; simp only [cSlot, qBase]; omega)
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 e4))
  · rintro ⟨t, i⟩ hw hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    rcases honly t pw (List.mem_of_getElem? hgw) hobw with ⟨h1, h2, q, _, hpw | hpw⟩ | ⟨_, _, _, _, hpw⟩
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · have hq1 : q + 1 < n := by rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt; omega
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hmem_g2 t (q + 1) h1 h2 hq1).1
      obtain ⟨hcj, _, hnj⟩ := contrib_of_getElem? hths hj
      refine ⟨(t, j), hcj, by rw [hnj, hnw, hpw]; dsimp only; omega, ?_⟩
      exact before_of_rank_lt hths hgw hj (by rw [hpw]; rcases hwg with rfl | rfl <;> (simp only [qBase, ↓reduceIte, show ¬(2 = 1) by decide]; omega))
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)

private def finLeads {T : Nat} : Finset (Fin T) :=
  Finset.univ.filter fun t => 128 ≤ t.1 ∧ t.1 < 384 ∧ t.1 % 32 = 0

private theorem mem_finLeads {T : Nat} {t : Fin T} :
    t ∈ finLeads ↔ 128 ≤ t.1 ∧ t.1 < 384 ∧ t.1 % 32 = 0 := by
  simp [finLeads]

private theorem card_finLeads {T : Nat} (h384 : 384 ≤ T) :
    (finLeads (T := T)).card = 8 := by
  have hbij : (finLeads (T := T)).card = (Finset.range 8).card := by
    apply Finset.card_bij (fun t _ => (t.1 - 128) / 32)
    · intro t ht; obtain ⟨h1, h2, _⟩ := mem_finLeads.mp ht; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h
      obtain ⟨ha1, ha2, ha3⟩ := mem_finLeads.mp ha
      obtain ⟨hb1, hb2, hb3⟩ := mem_finLeads.mp hb
      exact Fin.ext (by omega)
    · intro k hk
      have hk8 := Finset.mem_range.mp hk
      exact ⟨⟨128 + 32 * k, by omega⟩, mem_finLeads.mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩
  rw [hbij, Finset.card_range]

private theorem objCond_emptyMbar {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hTrip : TripVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (isO isOdd : Bool) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    let b := if isO then (if isOdd then 56 else 48) else (if isOdd then 24 else 16)
    M.ExactAt P (mbarObjId b) ∧ M.EnoughAt P (mbarObjId b) ∧
    M.NoEarlyArrivalAt P (mbarObjId b) ∧ M.NoLappingAt P (mbarObjId b) := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let b := if isO then (if isOdd then 56 else 48) else (if isOdd then 24 else 16)
  let bFull := if isO then (if isOdd then 40 else 32) else (if isOdd then 8 else 0)
  let o := mbarObjId b
  let oFull := mbarObjId bFull
  let ph : Nat := if isOdd then n / 2 else (n + 1) / 2
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := o, need := .const 8, phases := if isOdd then t113 else t110, symmetric := false } := by
    cases isO <;> cases isOdd <;> rfl
  have hm2 : o % 5 ≠ 2 := by cases isO <;> cases isOdd <;> decide
  have hm3 : o % 5 ≠ 3 := by cases isO <;> cases isOdd <;> decide
  have hneed : ∀ J, M.need o J = 8 := fun J => by
    rw [syncModel_need_of_find? hm2 hm3 hfind]; rfl
  have hph : P.phases o = ph := by
    rw [syncPlan_phases_of_find? hm2 hm3 hfind]
    cases isOdd <;> simp only [ph, hTrip.ht110, hTrip.ht113, Option.getD_some, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
  let cSlotEmpty := if isO then 108 else 135
  let cSlotFull := if isO then 27 else 0
  let pOffW := if isO then 210 else 10
  let pOffF := if isO then 230 else 30
  have hmem_c : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (J : Nat),
      128 ≤ t.1 → t.1 < 384 → t.1 % 32 = 0 → J < ph →
      let q := if isOdd then 2 * J + 1 else 2 * J
      (.contrib o 1, (J : ℤ), cSlot q cSlotEmpty) ∈ threadProg n t.1 ∧
      (.waitParity oFull (q % 4 / 2), (J : ℤ), cSlot q cSlotFull) ∈ threadProg n t.1 := by
    intro t J h1 h2 hmod hJ q
    have hqn : q < n := by cases isOdd <;> (dsimp only [ph, q] at hJ ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hJ ⊢; omega)
    have hq2 : q / 2 = J := by cases isOdd <;> (dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have hbm : (t.1 % 32 == 0) = true := beq_iff_eq.mpr hmod
    have hit : ∀ w wg, (.contrib o 1, (J : ℤ), cSlot q cSlotEmpty) ∈ consIter w wg true q ∧
        (.waitParity oFull (q % 4 / 2), (J : ℤ), cSlot q cSlotFull) ∈ consIter w wg true q := fun w wg => by
      cases isO <;> cases isOdd
      · have hqe : q % 2 = 0 := by dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        constructor <;> (unfold consIter; simp [List.mem_flatten, optL, o, oFull, b, bFull, cSlotEmpty, cSlotFull, hqe, hq2])
      · have hqo : ¬(q % 2 = 0) := by dsimp only [q]; simp only [↓reduceIte]; omega
        constructor <;> (unfold consIter; simp [List.mem_flatten, optL, o, oFull, b, bFull, cSlotEmpty, cSlotFull, hqo, hq2])
      · have hqe : q % 2 = 0 := by dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        constructor <;> (unfold consIter; simp [List.mem_flatten, optL, o, oFull, b, bFull, cSlotEmpty, cSlotFull, hqe, hq2])
      · have hqo : ¬(q % 2 = 0) := by dsimp only [q]; simp only [↓reduceIte]; omega
        constructor <;> (unfold consIter; simp [List.mem_flatten, optL, o, oFull, b, bFull, cSlotEmpty, cSlotFull, hqo, hq2])
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 64) by omega,
      show ¬(t.1 < 128) by omega, h2, hbm, ↓reduceIte]
    split_ifs <;>
      exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, (hit _ _).1⟩)),
             List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, (hit _ _).2⟩))⟩
  have hmem_p_pro : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)), t.1 < 32 → isOdd = false →
      (.contrib (warpObjId 0 1) 1, (if isO then 10 else 4 : ℤ), qBase 0 + (if isO then 220 else 20) - 2) ∈ threadProg n t.1 ∧
      (.waitRound (warpObjId 0 1), (if isO then 10 else 4 : ℤ), qBase 0 + (if isO then 220 else 20) + 2) ∈ threadProg n t.1 ∧
      (t.1 = 0 → (.contrib oFull 1, 0, qBase 0 + pOffF) ∈ threadProg n t.1) := by
    intro t ht hiso
    subst hiso
    have hpr : ∀ isLead,
        (.contrib (warpObjId 0 1) 1, (if isO then 10 else 4 : ℤ), qBase 0 + (if isO then 220 else 20) - 2) ∈ prodPrologue isLead ∧
        (.waitRound (warpObjId 0 1), (if isO then 10 else 4 : ℤ), qBase 0 + (if isO then 220 else 20) + 2) ∈ prodPrologue isLead := fun isLead => by
      cases isO <;> (constructor <;> (unfold prodPrologue; simp [List.mem_flatten, symPair]))
    have hpr0 : (.contrib oFull 1, 0, qBase 0 + pOffF) ∈ prodPrologue true := by
      cases isO <;> (unfold prodPrologue; simp [List.mem_flatten, optL, oFull, bFull, pOffF])
    unfold threadProg
    by_cases h0 : t.1 = 0
    · simp only [h0, ↓reduceIte]; unfold prodProg
      exact ⟨List.mem_append_left _ (hpr true).1, List.mem_append_left _ (hpr true).2, fun _ => List.mem_append_left _ hpr0⟩
    · simp only [h0, ht, ↓reduceIte]; unfold prodProg
      exact ⟨List.mem_append_left _ (hpr false).1, List.mem_append_left _ (hpr false).2, False.elim⟩
  have hmem_p_it : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (k : Nat),
      t.1 < 32 → 2 ≤ n → k < n - 1 → k % 2 = (if isOdd then 0 else 1) →
      let phW : ℤ := if isOdd then (k / 2 : ℤ) - 1 else (k / 2 : ℤ)
      let rF : ℤ := if isOdd then ((k / 2 : Nat) : ℤ) else ((k / 2 + 1 : Nat) : ℤ)
      let wIdx : Nat := 16 + 8 * k + (if isO then 4 else 0)
      (.waitParity o (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0), phW, qBase (k + 1) + pOffW) ∈ threadProg n t.1 ∧
      (.contrib (warpObjId 0 1) 1, (wIdx : ℤ), qBase (k + 1) + (if isO then 220 else 20) - 2) ∈ threadProg n t.1 ∧
      (.waitRound (warpObjId 0 1), (wIdx : ℤ), qBase (k + 1) + (if isO then 220 else 20) + 2) ∈ threadProg n t.1 ∧
      (t.1 = 0 → (.contrib oFull 1, rF, qBase (k + 1) + pOffF) ∈ threadProg n t.1) := by
    intro t k ht hn2 hkn hkmod phW rF wIdx
    have hit : ∀ isLead,
        (.waitParity o (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0), phW, qBase (k + 1) + pOffW) ∈ prodIter isLead k ∧
        (.contrib (warpObjId 0 1) 1, (wIdx : ℤ), qBase (k + 1) + (if isO then 220 else 20) - 2) ∈ prodIter isLead k ∧
        (.waitRound (warpObjId 0 1), (wIdx : ℤ), qBase (k + 1) + (if isO then 220 else 20) + 2) ∈ prodIter isLead k := fun isLead => by
      cases isO <;> cases isOdd
      · have hko : k % 2 = 1 := by simpa using hkmod
        refine ⟨?_, ?_, ?_⟩ <;> (unfold prodIter; simp [List.mem_flatten, symPair, o, b, phW, pOffW, wIdx, hko])
      · have hke : ¬(k % 2 = 1) := by simp at hkmod; omega
        refine ⟨?_, ?_, ?_⟩ <;> (unfold prodIter; simp [List.mem_flatten, symPair, o, b, phW, pOffW, wIdx, hke])
      · have hko : k % 2 = 1 := by simpa using hkmod
        refine ⟨?_, ?_, ?_⟩ <;> (unfold prodIter; simp [List.mem_flatten, symPair, o, b, phW, pOffW, wIdx, hko])
      · have hke : ¬(k % 2 = 1) := by simp at hkmod; omega
        refine ⟨?_, ?_, ?_⟩ <;> (unfold prodIter; simp [List.mem_flatten, symPair, o, b, phW, pOffW, wIdx, hke])
    have hit0 : (.contrib oFull 1, rF, qBase (k + 1) + pOffF) ∈ prodIter true k := by
      cases isO <;> cases isOdd
      · have hko : k % 2 = 1 := by simpa using hkmod
        unfold prodIter; simp [List.mem_flatten, optL, oFull, bFull, rF, pOffF, hko]
      · have hke : ¬(k % 2 = 1) := by simp at hkmod; omega
        unfold prodIter; simp [List.mem_flatten, optL, oFull, bFull, rF, pOffF, hke]
      · have hko : k % 2 = 1 := by simpa using hkmod
        unfold prodIter; simp [List.mem_flatten, optL, oFull, bFull, rF, pOffF, hko]
      · have hke : ¬(k % 2 = 1) := by simp at hkmod; omega
        unfold prodIter; simp [List.mem_flatten, optL, oFull, bFull, rF, pOffF, hke]
    unfold threadProg
    by_cases h0 : t.1 = 0
    · simp only [h0, ↓reduceIte]; unfold prodProg; simp only [hn2, ↓reduceIte]
      exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit true).1⟩),
             List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit true).2.1⟩),
             List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit true).2.2⟩),
             fun _ => List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, hit0⟩)⟩
    · simp only [h0, ht, ↓reduceIte]; unfold prodProg; simp only [hn2, ↓reduceIte]
      exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit false).1⟩),
             List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit false).2.1⟩),
             List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit false).2.2⟩),
             False.elim⟩
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (t.1 < 32 ∧ isOdd = false ∧ p = (.waitParity o 1, -1, qBase 0 + pOffW)) ∨
      (t.1 < 32 ∧ 2 ≤ n ∧ ∃ k < n - 1, k % 2 = (if isOdd then 0 else 1) ∧
        p = (.waitParity o (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0),
          if isOdd then (k / 2 : ℤ) - 1 else (k / 2 : ℤ), qBase (k + 1) + pOffW)) ∨
      (128 ≤ t.1 ∧ t.1 < 384 ∧ t.1 % 32 = 0 ∧ ∃ J < ph,
        p = (.contrib o 1, (J : ℤ), cSlot (if isOdd then 2 * J + 1 else 2 * J) cSlotEmpty)) := by
    intro t p hp hobj
    have hprod_only : ∀ isLead, p ∈ prodProg isLead n → t.1 < 32 →
        (t.1 < 32 ∧ isOdd = false ∧ p = (.waitParity o 1, -1, qBase 0 + pOffW)) ∨
        (t.1 < 32 ∧ 2 ≤ n ∧ ∃ k < n - 1, k % 2 = (if isOdd then 0 else 1) ∧
          p = (.waitParity o (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0),
            if isOdd then (k / 2 : ℤ) - 1 else (k / 2 : ℤ), qBase (k + 1) + pOffW)) := by
      intro isLead hpp ht32
      unfold prodProg at hpp
      rcases List.mem_append.mp hpp with hpr | hlp
      · rcases prodPrologue_mem hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · cases isO <;> cases isOdd
          · exact Or.inl ⟨ht32, rfl, rfl⟩
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
        · cases isO <;> cases isOdd
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
          · exact Or.inl ⟨ht32, rfl, rfl⟩
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isO <;> cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isO <;> cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isO <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId] at hobj; omega)
      · split_ifs at hlp with hn2
        · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
          have hkn := List.mem_range.mp hk
          rcases prodIter_mem hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
          · cases isO <;> cases isOdd
            · by_cases hko : k % 2 = 1
              · exact Or.inr ⟨ht32, hn2, k, hkn, hko, by simp [o, b, pOffW, hko]⟩
              · exfalso; simp [objOfAct, o, b, mbarObjId, hko] at hobj
            · by_cases hko : k % 2 = 1
              · exfalso; simp [objOfAct, o, b, mbarObjId, hko] at hobj
              · exact Or.inr ⟨ht32, hn2, k, hkn, by simp only [↓reduceIte]; omega, by simp [o, b, pOffW, hko]⟩
            · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
            · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
          · cases isO <;> cases isOdd
            · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
            · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
            · by_cases hko : k % 2 = 1
              · exact Or.inr ⟨ht32, hn2, k, hkn, hko, by simp [o, b, pOffW, hko]⟩
              · exfalso; simp [objOfAct, o, b, mbarObjId, hko] at hobj
            · by_cases hko : k % 2 = 1
              · exfalso; simp [objOfAct, o, b, mbarObjId, hko] at hobj
              · exact Or.inr ⟨ht32, hn2, k, hkn, by simp only [↓reduceIte]; omega, by simp [o, b, pOffW, hko]⟩
          · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
          · exfalso; dsimp [objOfAct] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
          · exfalso; dsimp [objOfAct] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
          · exfalso; cases isO <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId] at hobj; omega)
        · cases hlp
    have hcons_only : ∀ wg, p ∈ consProg (t.1 / 32) wg (t.1 % 32 == 0) n → 128 ≤ t.1 → t.1 < 384 →
        128 ≤ t.1 ∧ t.1 < 384 ∧ t.1 % 32 = 0 ∧ ∃ J < ph,
          p = (.contrib o 1, (J : ℤ), cSlot (if isOdd then 2 * J + 1 else 2 * J) cSlotEmpty) := by
      intro wg hcp h128 h384
      unfold consProg at hcp; simp only [List.mem_append] at hcp
      rcases hcp with (((hpre | hs) | hw0) | hlp) | hep
      · exfalso; exact objOfAct_ne_of_commonPrefix hpre (by cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId]; omega)) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId] at hobj; omega)
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        have hqn := List.mem_range.mp hq
        rcases consIter_mem hpq with rfl | rfl | ⟨hl, rfl⟩ | ⟨hl, rfl⟩ | hs | hs | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h1, _⟩
        · exfalso; dsimp [objOfAct] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · have hmod : t.1 % 32 = 0 := beq_iff_eq.mp hl
          cases isO <;> cases isOdd
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
          · by_cases hqe : q % 2 = 0
            · refine ⟨h128, h384, hmod, q / 2, by dsimp [ph]; omega, ?_⟩
              simp [o, b, cSlotEmpty, hqe, show 2 * (q / 2) = q by omega]
            · exfalso; simp [objOfAct, o, b, mbarObjId, hqe] at hobj
          · by_cases hqe : q % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hqe] at hobj
            · refine ⟨h128, h384, hmod, q / 2, by dsimp [ph]; omega, ?_⟩
              simp [o, b, cSlotEmpty, hqe, show 2 * (q / 2) + 1 = q by omega]
        · have hmod : t.1 % 32 = 0 := beq_iff_eq.mp hl
          cases isO <;> cases isOdd
          · by_cases hqe : q % 2 = 0
            · refine ⟨h128, h384, hmod, q / 2, by dsimp [ph]; omega, ?_⟩
              simp [o, b, cSlotEmpty, hqe, show 2 * (q / 2) = q by omega]
            · exfalso; simp [objOfAct, o, b, mbarObjId, hqe] at hobj
          · by_cases hqe : q % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hqe] at hobj
            · refine ⟨h128, h384, hmod, q / 2, by dsimp [ph]; omega, ?_⟩
              simp [o, b, cSlotEmpty, hqe, show 2 * (q / 2) + 1 = q by omega]
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId, barObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId, barObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId] at hobj; omega)
        · exfalso; cases isO <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId] at hobj; omega)
        · exfalso; rw [h1] at hobj; cases isO <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId] at hobj; omega)
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · rcases hprod_only true hp (by omega) with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
    · rcases hprod_only false hp h32 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
    · exfalso; unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · exact objOfAct_ne_of_commonPrefix hcp (by cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId]; omega)) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := g2Iter_obj hpq; rw [hobj] at ho
        cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, barObjId, warpObjId] at ho; omega)
    · exfalso; unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId]; omega)) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
    · exact Or.inr (Or.inr (hcons_only 1 hp (by omega) (by omega)))
    · exact Or.inr (Or.inr (hcons_only 2 hp (by omega) h384))
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho
      cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; decide, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, hp⟩ | ⟨_, _, _, _, _, hp⟩ | ⟨_, _, _, J, hJ, hp⟩
      · rw [hp] at hact; cases hact
      · rw [hp] at hact; cases hact
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm
        rw [ha, hpnum, hph]; omega
    · rw [hph] at hJ
      rw [sum_contrib_eq hths finLeads (fun _ => 1) (fun _ => cSlot (if isOdd then 2 * J + 1 else 2 * J) cSlotEmpty)
        (fun t ht => by
          obtain ⟨h1, h2, hmod⟩ := mem_finLeads.mp ht
          exact (hmem_c t J h1 h2 hmod hJ).1)
        (fun t p hp ⟨a, ha⟩ hnum => by
          rcases honly t p hp (by rw [ha]; rfl) with ⟨_, _, hpeq⟩ | ⟨_, _, _, _, _, hpeq⟩ | ⟨h1, h2, hmod, J', _, hpeq⟩
          · rw [hpeq] at ha; cases ha
          · rw [hpeq] at ha; cases ha
          · have hJJ : J' = J := by rw [hpeq] at hnum; dsimp only at hnum; omega
            subst hJJ
            exact ⟨mem_finLeads.mpr ⟨h1, h2, hmod⟩, hpeq⟩)]
      rw [Finset.sum_const, smul_eq_mul, mul_one, card_finLeads hT, hneed J]
    · rw [Finset.sum_eq_zero]
      · rw [hneed]; decide
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths hc
        rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, hp⟩ | ⟨_, _, _, _, _, hp⟩ | ⟨_, _, _, J, hJ, hp⟩
        · rw [hp] at hact; cases hact
        · rw [hp] at hact; cases hact
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; omega
  · intro e hw
    obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_wait hths hw
    rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, hp⟩ | ⟨_, hn2, k, hkn, hkmod, hp⟩ | ⟨_, _, _, J, hJ, hp⟩
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; omega
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega)
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; omega
  · rintro x ⟨ty, jy⟩ hx hy hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    have hJx : ∃ Jx < ph, P.num x = (Jx : ℤ) := by
      rcases honly x.1 px (List.mem_of_getElem? hgx) hobx with ⟨_, _, hp⟩ | ⟨_, _, _, _, _, hp⟩ | ⟨_, _, _, J, hJ, hp⟩
      · rw [hp] at hax; cases hax
      · rw [hp] at hax; cases hax
      · exact ⟨J, hJ, by rw [hnx, hp]⟩
    obtain ⟨Jx, hJx, hJxeq⟩ := hJx
    rcases honly ty py (List.mem_of_getElem? hgy) hoby with ⟨_, _, hpy⟩ | ⟨_, _, _, _, _, hpy⟩ | ⟨h1, h2, hmod, Jy, hJy, hpy⟩
    · rw [hpy] at hay; cases hay
    · rw [hpy] at hay; cases hay
    · have hJy_eq : Jy = Jx + 1 := by rw [hpy] at hny; dsimp only at hny; rw [hny, hJxeq] at hxy; omega
      let k := if isOdd then 2 * Jy else 2 * Jy - 1
      have hn2 : 2 ≤ n := by cases isOdd <;> (dsimp only [ph] at hJy; simp only [Bool.false_eq_true, ↓reduceIte] at hJy; omega)
      have hkn : k < n - 1 := by cases isOdd <;> (dsimp only [ph, k] at hJy ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hJy ⊢; omega)
      have hkmod : k % 2 = (if isOdd then 0 else 1) := by cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
      have hpit := hmem_p_it t0 k (by dsimp [t0]; omega) hn2 hkn hkmod
      obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp hpit.1
      obtain ⟨ic0, hic0⟩ := List.mem_iff_getElem?.mp (hpit.2.2.2 rfl)
      obtain ⟨iwy, hiwy⟩ := List.mem_iff_getElem?.mp (hmem_c ty Jy h1 h2 hmod hJy).2
      obtain ⟨_, hww0, hnw0⟩ := waitParity_of_getElem? hths hiw0
      obtain ⟨hc0, _, hn0⟩ := contrib_of_getElem? hths hic0
      obtain ⟨_, hwwy, hnwy⟩ := waitParity_of_getElem? hths hiwy
      have hnw0_eq : P.num x = P.num (t0, iw0) := by
        rw [hJxeq, hnw0]; cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      have hn0_eq : P.num (t0, ic0) = P.num (ty, iwy) := by
        rw [hn0, hnwy]; cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      have e1 : M.Before P x (t0, iw0) := SyncModel.before_of_edge (.phase hx hww0 hnw0_eq)
      have e2 : M.Before P (t0, iw0) (t0, ic0) := before_of_rank_lt hths hiw0 hic0 (by dsimp only [pOffW, pOffF]; cases isO <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
      have e3 : M.Before P (t0, ic0) (ty, iwy) := SyncModel.before_of_edge (.phase hc0 hwwy hn0_eq)
      have e4 : M.Before P (ty, iwy) (ty, jy) := before_of_rank_lt hths hiwy hgy (by rw [hpy]; dsimp only [cSlotFull, cSlotEmpty]; cases isO <;> (simp only [cSlot, qBase, Bool.false_eq_true, ↓reduceIte]; omega))
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 e4))
  · rintro ⟨tw, iw⟩ hw hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
    let t128 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨128, by omega⟩
    rcases honly tw pw (List.mem_of_getElem? hgw) hobw with ⟨ht32, hiso, hpw⟩ | ⟨ht32, hn2, k, hkn, hkmod, hpw⟩ | ⟨_, _, _, _, _, hpw⟩
    · have h0lt : 0 < ph := by rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt; omega
      have hpr_w := hmem_p_pro tw ht32 hiso
      have hpr_0 := hmem_p_pro t0 (by dsimp [t0]; omega) hiso
      have hmc := hmem_c t128 0 (by dsimp [t128]; omega) (by dsimp [t128]; omega) (by dsimp [t128]) h0lt
      obtain ⟨icw, hicw⟩ := List.mem_iff_getElem?.mp hpr_w.1
      obtain ⟨iww0, hiww0⟩ := List.mem_iff_getElem?.mp hpr_0.2.1
      obtain ⟨ic0, hic0⟩ := List.mem_iff_getElem?.mp (hpr_0.2.2 rfl)
      obtain ⟨iw128, hiw128⟩ := List.mem_iff_getElem?.mp hmc.2
      obtain ⟨ic128, hic128⟩ := List.mem_iff_getElem?.mp hmc.1
      obtain ⟨hcw, _, hncw⟩ := contrib_of_getElem? hths hicw
      obtain ⟨hww0, hnww0⟩ := waitRound_of_getElem? hths hiww0
      obtain ⟨hc0, _, hnc0⟩ := contrib_of_getElem? hths hic0
      obtain ⟨_, hww128, hnww128⟩ := waitParity_of_getElem? hths hiw128
      obtain ⟨hc128, _, hnc128⟩ := contrib_of_getElem? hths hic128
      refine ⟨(t128, ic128), hc128, by rw [hnc128, hnw, hpw]; dsimp only; omega, ?_⟩
      have e1 : M.Before P (tw, iw) (tw, icw) := before_of_rank_lt hths hgw hicw (by rw [hpw]; dsimp only [pOffW]; cases isO <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
      have e2 : M.Before P (tw, icw) (t0, iww0) := SyncModel.before_of_edge (.phase hcw hww0 (by rw [hncw, hnww0]))
      have e3 : M.Before P (t0, iww0) (t0, ic0) := before_of_rank_lt hths hiww0 hic0 (by dsimp only [pOffF]; cases isO <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
      have e4 : M.Before P (t0, ic0) (t128, iw128) := SyncModel.before_of_edge (.phase hc0 hww128 (by rw [hnc0, hnww128]; rfl))
      have e5 : M.Before P (t128, iw128) (t128, ic128) := before_of_rank_lt hths hiw128 hic128 (by dsimp only [cSlotFull, cSlotEmpty]; cases isO <;> (simp only [cSlot, qBase, Bool.false_eq_true, ↓reduceIte]; omega))
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 (SyncModel.before_trans e4 e5)))
    · let J1 : Nat := if isOdd then k / 2 else k / 2 + 1
      have hJ1 : J1 < ph := by
        rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt
        cases isOdd <;> (dsimp only [J1] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢; omega)
      have hpit_w := hmem_p_it tw k ht32 hn2 hkn hkmod
      have hpit_0 := hmem_p_it t0 k (by dsimp [t0]; omega) hn2 hkn hkmod
      have hmc := hmem_c t128 J1 (by dsimp [t128]; omega) (by dsimp [t128]; omega) (by dsimp [t128]) hJ1
      obtain ⟨icw, hicw⟩ := List.mem_iff_getElem?.mp hpit_w.2.1
      obtain ⟨iww0, hiww0⟩ := List.mem_iff_getElem?.mp hpit_0.2.2.1
      obtain ⟨ic0, hic0⟩ := List.mem_iff_getElem?.mp (hpit_0.2.2.2 rfl)
      obtain ⟨iw128, hiw128⟩ := List.mem_iff_getElem?.mp hmc.2
      obtain ⟨ic128, hic128⟩ := List.mem_iff_getElem?.mp hmc.1
      obtain ⟨hcw, _, hncw⟩ := contrib_of_getElem? hths hicw
      obtain ⟨hww0, hnww0⟩ := waitRound_of_getElem? hths hiww0
      obtain ⟨hc0, _, hnc0⟩ := contrib_of_getElem? hths hic0
      obtain ⟨_, hww128, hnww128⟩ := waitParity_of_getElem? hths hiw128
      obtain ⟨hc128, _, hnc128⟩ := contrib_of_getElem? hths hic128
      refine ⟨(t128, ic128), hc128, ?_, ?_⟩
      · rw [hnc128, hnw, hpw]; dsimp only; cases isOdd <;> (dsimp only [J1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      · have e1 : M.Before P (tw, iw) (tw, icw) := before_of_rank_lt hths hgw hicw (by rw [hpw]; dsimp only [pOffW]; cases isO <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
        have e2 : M.Before P (tw, icw) (t0, iww0) := SyncModel.before_of_edge (.phase hcw hww0 (by rw [hncw, hnww0]))
        have e3 : M.Before P (t0, iww0) (t0, ic0) := before_of_rank_lt hths hiww0 hic0 (by dsimp only [pOffF]; cases isO <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
        have e4 : M.Before P (t0, ic0) (t128, iw128) := SyncModel.before_of_edge (.phase hc0 hww128 (by rw [hnc0, hnww128]; cases isOdd <;> rfl))
        have e5 : M.Before P (t128, iw128) (t128, ic128) := before_of_rank_lt hths hiw128 hic128 (by dsimp only [cSlotFull, cSlotEmpty]; cases isO <;> (simp only [cSlot, qBase, Bool.false_eq_true, ↓reduceIte]; omega))
        exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 (SyncModel.before_trans e4 e5)))
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)

private theorem objCond_fullMbar {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hTrip : TripVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (isO isOdd : Bool) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    let b := if isO then (if isOdd then 40 else 32) else (if isOdd then 8 else 0)
    M.ExactAt P (mbarObjId b) ∧ M.EnoughAt P (mbarObjId b) ∧
    M.NoEarlyArrivalAt P (mbarObjId b) ∧ M.NoLappingAt P (mbarObjId b) := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let b := if isO then (if isOdd then 40 else 32) else (if isOdd then 8 else 0)
  let bEmpty := if isO then (if isOdd then 56 else 48) else (if isOdd then 24 else 16)
  let o := mbarObjId b
  let oEmpty := mbarObjId bEmpty
  let ph : Nat := if isOdd then n / 2 else max 1 ((n + 1) / 2)
  have hT : summary.numSyncThreads L cid M₀ cuts = 384 + numCopies n := hsz
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := o, need := .const 20801, phases := if isOdd then t114 else t112,
             symmetric := false, roundNeeds := if isOdd then [] else [(0, .const 53569)] } := by
    cases isO <;> cases isOdd <;> rfl
  have hm2 : o % 5 ≠ 2 := by cases isO <;> cases isOdd <;> decide
  have hm3 : o % 5 ≠ 3 := by cases isO <;> cases isOdd <;> decide
  have hneed : ∀ J, M.need o J = if isOdd = false ∧ J = 0 then 53569 else 20801 := fun J => by
    rw [syncModel_need_of_find? hm2 hm3 hfind]
    cases isOdd
    · cases J <;> rfl
    · rfl
  have hph : P.phases o = ph := by
    rw [syncPlan_phases_of_find? hm2 hm3 hfind]
    cases isOdd <;> simp only [ph, hTrip.ht112, hTrip.ht114, Option.getD_some, Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte]
  let pOffW := if isO then 210 else 10
  let pOffF := if isO then 230 else 30
  let pOffC := if isO then 250 else 50
  let cOffC := if isO then 370 else 170
  let cSlotFull := if isO then 27 else 0
  let cSlotEmpty := if isO then 108 else 135
  let proOff := if isO then 5 else 0
  have hmem_pro0 : isOdd = false →
      (.contrib o 1, 0, qBase 0 + pOffF) ∈ threadProg n 0 ∧
      ∀ j < 5,
        let bytes := if j < 2 then 16384 else if j < 4 then 10240 else 320
        (.contrib o bytes, 0, qBase 0 + cOffC + j) ∈ threadProg n (384 + (proOff + j)) := by
    intro hiso
    subst hiso
    constructor
    · unfold threadProg prodProg prodPrologue
      cases isO <;> simp [List.mem_flatten, optL, o, b, pOffF]
    · intro j hj
      unfold threadProg
      simp only [show ¬(384 + (proOff + j) = 0) by omega, show ¬(384 + (proOff + j) < 32) by omega,
        show ¬(384 + (proOff + j) < 64) by omega, show ¬(384 + (proOff + j) < 128) by omega,
        show ¬(384 + (proOff + j) < 256) by omega, show ¬(384 + (proOff + j) < 384) by omega,
        show 384 + (proOff + j) - 384 = proOff + j by omega, ↓reduceIte]
      unfold copyProg
      cases isO
      · simp [proOff, hj, o, b, cOffC]
      · simp [proOff, show ¬(5 + j < 5) by omega, show 5 + j < 10 by omega, show 5 + j - 5 = j by omega, o, b, cOffC]
  have hmem_it : ∀ (k : Nat), 2 ≤ n → k < n - 1 → k % 2 = (if isOdd then 0 else 1) →
      let rF : ℤ := if isOdd then ((k / 2 : Nat) : ℤ) else ((k / 2 + 1 : Nat) : ℤ)
      let phW : ℤ := if isOdd then (k / 2 : ℤ) - 1 else (k / 2 : ℤ)
      (.waitParity oEmpty (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0), phW, qBase (k + 1) + pOffW) ∈ threadProg n 0 ∧
      (.contrib o 1, rF, qBase (k + 1) + pOffF) ∈ threadProg n 0 ∧
      ∀ j < 3,
        let c := 10 + 6 * k + (if isO then 3 else 0) + j
        let bytes := if j < 2 then 10240 else 320
        (.contrib (copyObjId (Nat.pair 0 c)) 1, 0, qBase (k + 1) + pOffC + 20 * j) ∈ threadProg n 0 ∧
        (.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, qBase (k + 1) + pOffC + 20 * j + 4) ∈ threadProg n (384 + c) ∧
        (.contrib o bytes, rF, qBase (k + 1) + cOffC + j) ∈ threadProg n (384 + c) := by
    intro k hn2 hkn hkmod rF phW
    have h0w : (.waitParity oEmpty (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0), phW, qBase (k + 1) + pOffW) ∈ prodIter true k := by
      cases isO <;> cases isOdd
      · have hko : k % 2 = 1 := by simpa using hkmod
        unfold prodIter; simp [List.mem_flatten, oEmpty, bEmpty, phW, pOffW, hko]
      · have hke : ¬(k % 2 = 1) := by simp at hkmod; omega
        unfold prodIter; simp [List.mem_flatten, oEmpty, bEmpty, phW, pOffW, hke]
      · have hko : k % 2 = 1 := by simpa using hkmod
        unfold prodIter; simp [List.mem_flatten, oEmpty, bEmpty, phW, pOffW, hko]
      · have hke : ¬(k % 2 = 1) := by simp at hkmod; omega
        unfold prodIter; simp [List.mem_flatten, oEmpty, bEmpty, phW, pOffW, hke]
    have h0c : (.contrib o 1, rF, qBase (k + 1) + pOffF) ∈ prodIter true k := by
      cases isO <;> cases isOdd
      · have hko : k % 2 = 1 := by simpa using hkmod
        unfold prodIter; simp [List.mem_flatten, optL, o, b, rF, pOffF, hko]
      · have hke : ¬(k % 2 = 1) := by simp at hkmod; omega
        unfold prodIter; simp [List.mem_flatten, optL, o, b, rF, pOffF, hke]
      · have hko : k % 2 = 1 := by simpa using hkmod
        unfold prodIter; simp [List.mem_flatten, optL, o, b, rF, pOffF, hko]
      · have hke : ¬(k % 2 = 1) := by simp at hkmod; omega
        unfold prodIter; simp [List.mem_flatten, optL, o, b, rF, pOffF, hke]
    refine ⟨by unfold threadProg prodProg; simp only [hn2, ↓reduceIte]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, h0w⟩),
            by unfold threadProg prodProg; simp only [hn2, ↓reduceIte]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, h0c⟩),
            fun j hj => ?_⟩
    intro c bytes
    have h0cp : (.contrib (copyObjId (Nat.pair 0 c)) 1, 0, qBase (k + 1) + pOffC + 20 * j) ∈ prodIter true k := by
      dsimp only [c]; cases isO <;> (interval_cases j <;> (unfold prodIter; simp [List.mem_flatten, optL, pOffC]))
    have hcd : (c - 10) / 6 = k := by cases isO <;> (dsimp only [c]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have hcm : (c - 10) % 6 = (if isO then 3 else 0) + j := by cases isO <;> (dsimp only [c]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have hcp_mem : (.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, qBase (k + 1) + pOffC + 20 * j + 4) ∈ copyProg c ∧
        (.contrib o bytes, rF, qBase (k + 1) + cOffC + j) ∈ copyProg c := by
      unfold copyProg
      simp only [show ¬(c < 5) by dsimp [c]; omega, show ¬(c < 10) by dsimp [c]; omega, hcd, hcm, ↓reduceIte]
      cases isO <;> cases isOdd
      · have hko : k % 2 = 1 := by simpa using hkmod
        simp [hj, o, b, bytes, rF, pOffC, cOffC, hko]
      · have hke : ¬(k % 2 = 1) := by simp at hkmod; omega
        simp [hj, o, b, bytes, rF, pOffC, cOffC, hke]
      · have hko : k % 2 = 1 := by simpa using hkmod
        simp [show ¬(3 + j < 3) by omega, show 3 + j - 3 = j by omega, o, b, bytes, rF, pOffC, cOffC, hko]
      · have hke : ¬(k % 2 = 1) := by simp at hkmod; omega
        simp [show ¬(3 + j < 3) by omega, show 3 + j - 3 = j by omega, o, b, bytes, rF, pOffC, cOffC, hke]
    refine ⟨by unfold threadProg prodProg; simp only [hn2, ↓reduceIte]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, h0cp⟩), ?_, ?_⟩
    · unfold threadProg
      simp only [show ¬(384 + c = 0) by omega, show ¬(384 + c < 32) by omega,
        show ¬(384 + c < 64) by omega, show ¬(384 + c < 128) by omega,
        show ¬(384 + c < 256) by omega, show ¬(384 + c < 384) by omega,
        show 384 + c - 384 = c by omega, ↓reduceIte]
      exact hcp_mem.1
    · unfold threadProg
      simp only [show ¬(384 + c = 0) by omega, show ¬(384 + c < 32) by omega,
        show ¬(384 + c < 64) by omega, show ¬(384 + c < 128) by omega,
        show ¬(384 + c < 256) by omega, show ¬(384 + c < 384) by omega,
        show 384 + c - 384 = c by omega, ↓reduceIte]
      exact hcp_mem.2
  have hmem_c : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (q : Nat),
      128 ≤ t.1 → t.1 < 384 → q < n → q % 2 = (if isOdd then 1 else 0) →
      (.waitParity o (q % 4 / 2), ((q / 2 : Nat) : ℤ), cSlot q cSlotFull) ∈ threadProg n t.1 ∧
      (.contrib (barObjId 5) 1, (q : ℤ), cSlot q 77) ∈ threadProg n t.1 ∧
      (.waitRound (barObjId 5), (q : ℤ), cSlot q 77 + 4) ∈ threadProg n t.1 ∧
      (t.1 % 32 = 0 → (.contrib oEmpty 1, ((q / 2 : Nat) : ℤ), cSlot q cSlotEmpty) ∈ threadProg n t.1) := by
    intro t q h1 h2 hqn hqm
    have hit : ∀ w wg isLead,
        (.waitParity o (q % 4 / 2), ((q / 2 : Nat) : ℤ), cSlot q cSlotFull) ∈ consIter w wg isLead q ∧
        (.contrib (barObjId 5) 1, (q : ℤ), cSlot q 77) ∈ consIter w wg isLead q ∧
        (.waitRound (barObjId 5), (q : ℤ), cSlot q 77 + 4) ∈ consIter w wg isLead q := fun w wg isLead => by
      cases isO <;> cases isOdd
      · have hqe : q % 2 = 0 := by simpa using hqm
        refine ⟨?_, ?_, ?_⟩ <;> (unfold consIter; simp [List.mem_flatten, symPair, o, b, cSlotFull, hqe])
      · have hqo : ¬(q % 2 = 0) := by simp at hqm; omega
        refine ⟨?_, ?_, ?_⟩ <;> (unfold consIter; simp [List.mem_flatten, symPair, o, b, cSlotFull, hqo])
      · have hqe : q % 2 = 0 := by simpa using hqm
        refine ⟨?_, ?_, ?_⟩ <;> (unfold consIter; simp [List.mem_flatten, symPair, o, b, cSlotFull, hqe])
      · have hqo : ¬(q % 2 = 0) := by simp at hqm; omega
        refine ⟨?_, ?_, ?_⟩ <;> (unfold consIter; simp [List.mem_flatten, symPair, o, b, cSlotFull, hqo])
    have hitL : ∀ w wg, (.contrib oEmpty 1, ((q / 2 : Nat) : ℤ), cSlot q cSlotEmpty) ∈ consIter w wg true q := fun w wg => by
      cases isO <;> cases isOdd
      · have hqe : q % 2 = 0 := by simpa using hqm
        unfold consIter; simp [List.mem_flatten, optL, oEmpty, bEmpty, cSlotEmpty, hqe]
      · have hqo : ¬(q % 2 = 0) := by simp at hqm; omega
        unfold consIter; simp [List.mem_flatten, optL, oEmpty, bEmpty, cSlotEmpty, hqo]
      · have hqe : q % 2 = 0 := by simpa using hqm
        unfold consIter; simp [List.mem_flatten, optL, oEmpty, bEmpty, cSlotEmpty, hqe]
      · have hqo : ¬(q % 2 = 0) := by simp at hqm; omega
        unfold consIter; simp [List.mem_flatten, optL, oEmpty, bEmpty, cSlotEmpty, hqo]
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 64) by omega,
      show ¬(t.1 < 128) by omega, h2, ↓reduceIte]
    split_ifs <;>
      refine ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, (hit _ _ _).1⟩)),
              List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, (hit _ _ _).2.1⟩)),
              List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, (hit _ _ _).2.2⟩)),
              fun hm => ?_⟩ <;>
      · have hbm : (t.1 % 32 == 0) = true := beq_iff_eq.mpr hm
        rw [hbm]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hqn, hitL _ _⟩))
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (t.1 = 0 ∧ isOdd = false ∧ p = (.contrib o 1, 0, qBase 0 + pOffF)) ∨
      (t.1 = 0 ∧ 2 ≤ n ∧ ∃ k < n - 1, k % 2 = (if isOdd then 0 else 1) ∧
        p = (.contrib o 1, if isOdd then ((k / 2 : Nat) : ℤ) else ((k / 2 + 1 : Nat) : ℤ), qBase (k + 1) + pOffF)) ∨
      (isOdd = false ∧ ∃ j < 5, t.1 = 384 + (proOff + j) ∧
        p = (.contrib o (if j < 2 then 16384 else if j < 4 then 10240 else 320), 0, qBase 0 + cOffC + j)) ∨
      (2 ≤ n ∧ ∃ k < n - 1, k % 2 = (if isOdd then 0 else 1) ∧ ∃ j < 3,
        t.1 = 384 + (10 + 6 * k + (if isO then 3 else 0) + j) ∧
        p = (.contrib o (if j < 2 then 10240 else 320),
          if isOdd then ((k / 2 : Nat) : ℤ) else ((k / 2 + 1 : Nat) : ℤ), qBase (k + 1) + cOffC + j)) ∨
      (128 ≤ t.1 ∧ t.1 < 384 ∧ ∃ q < n, q % 2 = (if isOdd then 1 else 0) ∧
        p = (.waitParity o (q % 4 / 2), ((q / 2 : Nat) : ℤ), cSlot q cSlotFull)) := by
    intro t p hp hobj
    have hcons_only : ∀ wg, p ∈ consProg (t.1 / 32) wg (t.1 % 32 == 0) n → 128 ≤ t.1 → t.1 < 384 →
        128 ≤ t.1 ∧ t.1 < 384 ∧ ∃ q < n, q % 2 = (if isOdd then 1 else 0) ∧
          p = (.waitParity o (q % 4 / 2), ((q / 2 : Nat) : ℤ), cSlot q cSlotFull) := by
      intro wg hcp h128 h384
      unfold consProg at hcp; simp only [List.mem_append] at hcp
      rcases hcp with (((hpre | hs) | hw0) | hlp) | hep
      · exfalso; exact objOfAct_ne_of_commonPrefix hpre (by cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId]; omega)) hobj
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId] at hobj; omega)
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        have hqn := List.mem_range.mp hq
        rcases consIter_mem hpq with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hs | hs | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h1, _⟩
        · cases isO <;> cases isOdd
          · by_cases hqe : q % 2 = 0
            · exact ⟨h128, h384, q, hqn, hqe, by simp [o, b, cSlotFull, hqe]⟩
            · exfalso; simp [objOfAct, o, b, mbarObjId, hqe] at hobj
          · by_cases hqe : q % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hqe] at hobj
            · exact ⟨h128, h384, q, hqn, by simp only [↓reduceIte]; omega, by simp [o, b, cSlotFull, hqe]⟩
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
        · cases isO <;> cases isOdd
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
          · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
          · by_cases hqe : q % 2 = 0
            · exact ⟨h128, h384, q, hqn, hqe, by simp [o, b, cSlotFull, hqe]⟩
            · exfalso; simp [objOfAct, o, b, mbarObjId, hqe] at hobj
          · by_cases hqe : q % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hqe] at hobj
            · exact ⟨h128, h384, q, hqn, by simp only [↓reduceIte]; omega, by simp [o, b, cSlotFull, hqe]⟩
        · exfalso; dsimp [objOfAct] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId, barObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId, barObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId] at hobj; omega)
        · exfalso; cases isO <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId] at hobj; omega)
        · exfalso; rw [h1] at hobj; cases isO <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId] at hobj; omega)
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep
        rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · rcases prodPrologue_mem hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · exfalso; cases isO <;> cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isO <;> cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · cases isO <;> cases isOdd
          · exact Or.inl ⟨h0, rfl, rfl⟩
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
        · cases isO <;> cases isOdd
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
          · exact Or.inl ⟨h0, rfl, rfl⟩
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isO <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId] at hobj; omega)
      · split_ifs at hlp with hn2
        · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
          have hkn := List.mem_range.mp hk
          rcases prodIter_mem hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
          · exfalso; dsimp [objOfAct] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
          · exfalso; dsimp [objOfAct] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
          · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
          · cases isO <;> cases isOdd
            · by_cases hko : k % 2 = 1
              · exact Or.inr (Or.inl ⟨h0, hn2, k, hkn, hko, by simp [o, b, pOffF, hko]⟩)
              · exfalso; simp [objOfAct, o, b, mbarObjId, hko] at hobj
            · by_cases hko : k % 2 = 1
              · exfalso; simp [objOfAct, o, b, mbarObjId, hko] at hobj
              · exact Or.inr (Or.inl ⟨h0, hn2, k, hkn, by simp only [↓reduceIte]; omega, by simp [o, b, pOffF, hko]⟩)
            · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
            · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
          · cases isO <;> cases isOdd
            · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
            · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
            · by_cases hko : k % 2 = 1
              · exact Or.inr (Or.inl ⟨h0, hn2, k, hkn, hko, by simp [o, b, pOffF, hko]⟩)
              · exfalso; simp [objOfAct, o, b, mbarObjId, hko] at hobj
            · by_cases hko : k % 2 = 1
              · exfalso; simp [objOfAct, o, b, mbarObjId, hko] at hobj
              · exact Or.inr (Or.inl ⟨h0, hn2, k, hkn, by simp only [↓reduceIte]; omega, by simp [o, b, pOffF, hko]⟩)
          · exfalso; cases isO <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId] at hobj; omega)
        · cases hlp
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · rcases prodPrologue_mem hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
        · rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · cases isO <;> cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · cases isO <;> cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · cases hf
        · cases hf
        · cases hf
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          rcases prodIter_mem hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
          · dsimp [objOfAct] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
          · dsimp [objOfAct] at hobj; cases isO <;> cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
          · rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
          · cases hf
          · cases hf
          · cases hf
        · cases hlp
    · exfalso; unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · exact objOfAct_ne_of_commonPrefix hcp (by cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId]; omega)) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := g2Iter_obj hpq; rw [hobj] at ho
        cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, barObjId, warpObjId] at ho; omega)
    · exfalso; unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by cases isO <;> cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId]; omega)) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; cases isO <;> cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hcons_only 1 hp (by omega) (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hcons_only 2 hp (by omega) h384))))
    · set c := t.1 - 384
      have hc_lt : c < numCopies n := by have ht : t.1 < 384 + numCopies n := (by rw [← hT]; exact t.2); omega
      unfold copyProg at hp
      by_cases h5 : c < 5
      · simp only [h5, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exfalso; cases isO <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId] at hobj; omega)
        · cases isO <;> cases isOdd
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, c, h5, by dsimp [proOff]; omega, rfl⟩))
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
      · by_cases h10 : c < 10
        · simp only [h5, h10, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exfalso; cases isO <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId] at hobj; omega)
          · cases isO <;> cases isOdd
            · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
            · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, c - 5, by omega, by dsimp [proOff]; omega, rfl⟩))
            · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
        · have hn2 : 2 ≤ n := by unfold numCopies at hc_lt; omega
          set k := (c - 10) / 6
          set j := (c - 10) % 6
          have hkn : k < n - 1 := by unfold numCopies at hc_lt; omega
          by_cases hj : j < 3
          · simp only [h5, h10, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exfalso; cases isO <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId] at hobj; omega)
            · cases isO <;> cases isOdd
              · by_cases hko : k % 2 = 1
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hn2, k, hkn, hko, j, hj, by simp only [Bool.false_eq_true, ↓reduceIte]; omega, by simp [o, b, cOffC, hko]⟩)))
                · exfalso; simp [objOfAct, o, b, mbarObjId, hko] at hobj
              · by_cases hko : k % 2 = 1
                · exfalso; simp [objOfAct, o, b, mbarObjId, hko] at hobj
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hn2, k, hkn, by simp only [↓reduceIte]; omega, j, hj, by simp only [Bool.false_eq_true, ↓reduceIte]; omega, by simp [o, b, cOffC, hko]⟩)))
              · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
              · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
          · simp only [h5, h10, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exfalso; cases isO <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId] at hobj; omega)
            · cases isO <;> cases isOdd
              · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
              · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj
              · by_cases hko : k % 2 = 1
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hn2, k, hkn, hko, j - 3, by omega, by simp only [↓reduceIte]; omega, by simp [o, b, cOffC, hko]⟩)))
                · exfalso; simp [objOfAct, o, b, mbarObjId, hko] at hobj
              · by_cases hko : k % 2 = 1
                · exfalso; simp [objOfAct, o, b, mbarObjId, hko] at hobj
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hn2, k, hkn, by simp only [↓reduceIte]; omega, j - 3, by omega, by simp only [↓reduceIte]; omega, by simp [o, b, cOffC, hko]⟩)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; split_ifs <;> decide, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      rcases honly e.1 p (List.mem_of_getElem? hget) hobj with
        ⟨_, hiso, hp⟩ | ⟨_, hn2, k, hkn, hkmod, hp⟩ | ⟨hiso, j, hj, _, hp⟩ | ⟨hn2, k, hkn, hkmod, j, hj, _, hp⟩ | ⟨_, _, _, _, _, hp⟩
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm
        rw [ha, hpnum, hph]; cases isOdd
        · simp only [ph, Bool.false_eq_true, ↓reduceIte]; omega
        · cases hiso
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm
        rw [ha, hpnum, hph]; cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega)
      · rw [hp] at hact hpnum; dsimp only at hact hpnum
        have ha : M.amount e = if j < 2 then 16384 else if j < 4 then 10240 else 320 := (SyncAct.contrib.inj hact).2.symm
        rw [ha, hpnum, hph]; cases isOdd
        · simp only [ph, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
        · cases hiso
      · rw [hp] at hact hpnum; dsimp only at hact hpnum
        have ha : M.amount e = if j < 2 then 10240 else 320 := (SyncAct.contrib.inj hact).2.symm
        rw [ha, hpnum, hph]; split_ifs <;> (cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega))
      · rw [hp] at hact; cases hact
    · rw [hph] at hJ
      by_cases hpro : isOdd = false ∧ J = 0
      · obtain ⟨hiso, rfl⟩ := hpro
        have hc5 : 384 + proOff + 4 < summary.numSyncThreads L cid M₀ cuts := by
          rw [hT]; unfold numCopies; cases isO <;> (dsimp only [proOff]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
        let f0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
        let f1 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + (proOff + 0), by omega⟩
        let f2 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + (proOff + 1), by omega⟩
        let f3 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + (proOff + 2), by omega⟩
        let f4 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + (proOff + 3), by omega⟩
        let f5 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + (proOff + 4), by omega⟩
        let S0 : Finset (Fin (summary.numSyncThreads L cid M₀ cuts)) := {f0, f1, f2, f3, f4, f5}
        let amt0 : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat := fun t =>
          if t.1 = 0 then 1
          else if t.1 - (384 + proOff) < 2 then 16384
          else if t.1 - (384 + proOff) < 4 then 10240 else 320
        let rk0 : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat := fun t =>
          if t.1 = 0 then qBase 0 + pOffF else qBase 0 + cOffC + (t.1 - (384 + proOff))
        have hsubP : ∀ j, 384 + (proOff + j) - (384 + proOff) = j := fun j => by omega
        have hmp := hmem_pro0 hiso
        rw [sum_contrib_eq hths S0 amt0 rk0
          (fun t ht => by
            simp only [S0, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
            · simpa [amt0, rk0, f0] using hmp.1
            · simpa only [amt0, rk0, f1, hsubP, show ¬(384 + (proOff + 0) = 0) by omega, ↓reduceIte, o, b, Nat.cast_zero] using hmp.2 0 (by decide)
            · simpa only [amt0, rk0, f2, hsubP, show ¬(384 + (proOff + 1) = 0) by omega, ↓reduceIte, o, b, Nat.cast_zero] using hmp.2 1 (by decide)
            · simpa only [amt0, rk0, f3, hsubP, show ¬(384 + (proOff + 2) = 0) by omega, ↓reduceIte, o, b, Nat.cast_zero] using hmp.2 2 (by decide)
            · simpa only [amt0, rk0, f4, hsubP, show ¬(384 + (proOff + 3) = 0) by omega, ↓reduceIte, o, b, Nat.cast_zero] using hmp.2 3 (by decide)
            · simpa only [amt0, rk0, f5, hsubP, show ¬(384 + (proOff + 4) = 0) by omega, ↓reduceIte, o, b, Nat.cast_zero] using hmp.2 4 (by decide))
          (fun t p hp ⟨a, ha⟩ hnum => by
            rcases honly t p hp (by rw [ha]; rfl) with
              ⟨ht0, _, hpeq⟩ | ⟨_, _, _, _, hkmod, hpeq⟩ | ⟨_, j, hj, hteq, hpeq⟩ | ⟨_, _, _, hkmod, _, _, _, hpeq⟩ | ⟨_, _, _, _, _, hpeq⟩
            · have hf : t = f0 := Fin.ext ht0
              subst hf; exact ⟨by simp [S0], by simpa [amt0, rk0, f0] using hpeq⟩
            · exfalso; rw [hpeq] at hnum; dsimp only at hnum; simp [hiso] at hnum; omega
            · have hsub : t.1 - (384 + proOff) = j := by omega
              have hne0 : t.1 ≠ 0 := by omega
              have hmemS : t ∈ S0 := by
                interval_cases j
                · rw [show t = f1 from Fin.ext hteq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · rw [show t = f2 from Fin.ext hteq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                · rw [show t = f3 from Fin.ext hteq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                · rw [show t = f4 from Fin.ext hteq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
                · rw [show t = f5 from Fin.ext hteq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
              exact ⟨hmemS, by simpa only [amt0, rk0, hne0, hsub, ↓reduceIte, o, b, Nat.cast_zero] using hpeq⟩
            · exfalso; rw [hpeq] at hnum; dsimp only at hnum; simp [hiso] at hnum; omega
            · rw [hpeq] at ha; cases ha)]
        rw [hneed 0]; simp only [hiso, and_self, ↓reduceIte]
        have hne01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
        have hne02 : f0 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f0, f2] at this; omega
        have hne03 : f0 ≠ f3 := fun h => by have := congrArg Fin.val h; dsimp [f0, f3] at this; omega
        have hne04 : f0 ≠ f4 := fun h => by have := congrArg Fin.val h; dsimp [f0, f4] at this; omega
        have hne05 : f0 ≠ f5 := fun h => by have := congrArg Fin.val h; dsimp [f0, f5] at this; omega
        have hne12 : f1 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f1, f2] at this; omega
        have hne13 : f1 ≠ f3 := fun h => by have := congrArg Fin.val h; dsimp [f1, f3] at this; omega
        have hne14 : f1 ≠ f4 := fun h => by have := congrArg Fin.val h; dsimp [f1, f4] at this; omega
        have hne15 : f1 ≠ f5 := fun h => by have := congrArg Fin.val h; dsimp [f1, f5] at this; omega
        have hne23 : f2 ≠ f3 := fun h => by have := congrArg Fin.val h; dsimp [f2, f3] at this; omega
        have hne24 : f2 ≠ f4 := fun h => by have := congrArg Fin.val h; dsimp [f2, f4] at this; omega
        have hne25 : f2 ≠ f5 := fun h => by have := congrArg Fin.val h; dsimp [f2, f5] at this; omega
        have hne34 : f3 ≠ f4 := fun h => by have := congrArg Fin.val h; dsimp [f3, f4] at this; omega
        have hne35 : f3 ≠ f5 := fun h => by have := congrArg Fin.val h; dsimp [f3, f5] at this; omega
        have hne45 : f4 ≠ f5 := fun h => by have := congrArg Fin.val h; dsimp [f4, f5] at this; omega
        simp only [S0, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45,
          or_self, not_false_eq_true]
        dsimp only [amt0, f0, f1, f2, f3, f4, f5]
        simp only [hsubP, show 384 + (proOff + 0) ≠ 0 by omega, show 384 + (proOff + 1) ≠ 0 by omega,
          show 384 + (proOff + 2) ≠ 0 by omega, show 384 + (proOff + 3) ≠ 0 by omega,
          show 384 + (proOff + 4) ≠ 0 by omega, ↓reduceIte]
        decide
      · let k := if isOdd then 2 * J else 2 * J - 1
        have hn2 : 2 ≤ n := by cases isOdd <;> (dsimp only [ph] at hJ; simp only [Bool.false_eq_true, ↓reduceIte] at hJ hpro; simp at hpro; omega)
        have hkn : k < n - 1 := by cases isOdd <;> (dsimp only [ph, k] at hJ ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hJ hpro ⊢; simp at hpro; omega)
        have hkmod : k % 2 = (if isOdd then 0 else 1) := by cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte] at hpro ⊢; simp at hpro; omega)
        have hrF : (if isOdd then ((k / 2 : Nat) : ℤ) else ((k / 2 + 1 : Nat) : ℤ)) = (J : ℤ) := by
          cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte] at hpro ⊢; simp at hpro; omega)
        let baseC := 10 + 6 * k + (if isO then 3 else 0)
        have hbc_lt : 384 + baseC + 2 < summary.numSyncThreads L cid M₀ cuts := by
          rw [hT]; unfold numCopies; cases isO <;> (dsimp only [baseC]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
        let f0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
        let f1 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + (baseC + 0), by omega⟩
        let f2 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + (baseC + 1), by omega⟩
        let f3 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + (baseC + 2), by omega⟩
        let Sk : Finset (Fin (summary.numSyncThreads L cid M₀ cuts)) := {f0, f1, f2, f3}
        let amtk : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat := fun t =>
          if t.1 = 0 then 1 else if t.1 - (384 + baseC) < 2 then 10240 else 320
        let rkk : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat := fun t =>
          if t.1 = 0 then qBase (k + 1) + pOffF else qBase (k + 1) + cOffC + (t.1 - (384 + baseC))
        have hsubB : ∀ j, 384 + (baseC + j) - (384 + baseC) = j := fun j => by omega
        have hmit := hmem_it k hn2 hkn hkmod
        rw [sum_contrib_eq hths Sk amtk rkk
          (fun t ht => by
            simp only [Sk, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl
            · dsimp only [amtk, rkk, f0]; simp only [↓reduceIte]; rw [← hrF]; exact hmit.2.1
            · simpa only [amtk, rkk, f1, hsubB, show ¬(384 + (baseC + 0) = 0) by omega, ← hrF, ↓reduceIte] using (hmit.2.2 0 (by decide)).2.2
            · simpa only [amtk, rkk, f2, hsubB, show ¬(384 + (baseC + 1) = 0) by omega, ← hrF, ↓reduceIte] using (hmit.2.2 1 (by decide)).2.2
            · simpa only [amtk, rkk, f3, hsubB, show ¬(384 + (baseC + 2) = 0) by omega, ← hrF, ↓reduceIte] using (hmit.2.2 2 (by decide)).2.2)
          (fun t p hp ⟨a, ha⟩ hnum => by
            rcases honly t p hp (by rw [ha]; rfl) with
              ⟨_, hiso, hpeq⟩ | ⟨ht0, _, k', _, hk'm, hpeq⟩ | ⟨hiso, _, _, _, hpeq⟩ | ⟨_, k', _, hk'm, j, hj, hteq, hpeq⟩ | ⟨_, _, _, _, _, hpeq⟩
            · exfalso; rw [hpeq] at hnum; dsimp only at hnum; exact hpro ⟨hiso, by omega⟩
            · have hk_eq : k' = k := by
                rw [hpeq] at hnum; dsimp only at hnum; cases isOdd <;> (dsimp only [k] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hk'm hnum hpro ⊢; simp at hpro; omega)
              subst hk_eq
              have hf : t = f0 := Fin.ext ht0
              subst hf; exact ⟨by simp [Sk], by dsimp only [amtk, rkk, f0]; simp only [↓reduceIte]; rw [← hrF]; exact hpeq⟩
            · exfalso; rw [hpeq] at hnum; dsimp only at hnum; exact hpro ⟨hiso, by omega⟩
            · have hk_eq : k' = k := by
                rw [hpeq] at hnum; dsimp only at hnum; cases isOdd <;> (dsimp only [k] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hk'm hnum hpro ⊢; simp at hpro; omega)
              subst hk_eq
              have hsub : t.1 - (384 + baseC) = j := by dsimp [baseC]; omega
              have hne0 : t.1 ≠ 0 := by omega
              have hmemS : t ∈ Sk := by
                interval_cases j
                · rw [show t = f1 from Fin.ext hteq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · rw [show t = f2 from Fin.ext hteq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                · rw [show t = f3 from Fin.ext hteq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              exact ⟨hmemS, by simpa only [amtk, rkk, hne0, hsub, ← hrF, ↓reduceIte] using hpeq⟩
            · rw [hpeq] at ha; cases ha)]
        rw [hneed J]; simp only [hpro, ↓reduceIte]
        have hne01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
        have hne02 : f0 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f0, f2] at this; omega
        have hne03 : f0 ≠ f3 := fun h => by have := congrArg Fin.val h; dsimp [f0, f3] at this; omega
        have hne12 : f1 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f1, f2] at this; omega
        have hne13 : f1 ≠ f3 := fun h => by have := congrArg Fin.val h; dsimp [f1, f3] at this; omega
        have hne23 : f2 ≠ f3 := fun h => by have := congrArg Fin.val h; dsimp [f2, f3] at this; omega
        simp only [Sk, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          hne01, hne02, hne03, hne12, hne13, hne23, or_self, not_false_eq_true]
        dsimp only [amtk, f0, f1, f2, f3]
        simp only [hsubB, show 384 + (baseC + 0) ≠ 0 by omega, show 384 + (baseC + 1) ≠ 0 by omega,
          show 384 + (baseC + 2) ≠ 0 by omega, ↓reduceIte]
        decide
    · rw [Finset.sum_eq_zero]
      · rw [hneed]; split_ifs <;> decide
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths hc
        rcases honly e.1 p (List.mem_of_getElem? hget) hobj with
          ⟨_, hiso, hp⟩ | ⟨_, _, k, hkn, hkmod, hp⟩ | ⟨hiso, _, _, _, hp⟩ | ⟨_, k, hkn, hkmod, _, _, _, hp⟩ | ⟨_, _, _, _, _, hp⟩
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; cases isOdd
          · simp only [ph, Bool.false_eq_true, ↓reduceIte] at hnum; omega
          · cases hiso
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod hpnum hnum ⊢; omega)
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; cases isOdd
          · simp only [ph, Bool.false_eq_true, ↓reduceIte] at hnum; omega
          · cases hiso
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod hpnum hnum ⊢; omega)
        · rw [hp] at hact; cases hact
  · intro e hw
    obtain ⟨p, hget, haw, hpnum, hobj⟩ := mem_of_wait hths hw
    rcases honly e.1 p (List.mem_of_getElem? hget) hobj with
      ⟨_, _, hp⟩ | ⟨_, _, _, _, _, hp⟩ | ⟨_, _, _, _, hp⟩ | ⟨_, _, _, _, _, _, _, hp⟩ | ⟨_, _, q, hqn, hqm, hp⟩
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hp] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hp] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hp] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hp] at h; cases h)
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hqm ⊢; omega)
  · rintro x ⟨ty, jy⟩ hx hy hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    have hJx_nn : 0 ≤ P.num x := by
      rcases honly x.1 px (List.mem_of_getElem? hgx) hobx with
        ⟨_, _, hp⟩ | ⟨_, _, _, _, _, hp⟩ | ⟨_, _, _, _, hp⟩ | ⟨_, _, _, _, _, _, _, hp⟩ | ⟨_, _, _, _, _, hp⟩
      · rw [hnx, hp]
      · rw [hnx, hp]; dsimp only; split_ifs <;> omega
      · rw [hnx, hp]
      · rw [hnx, hp]; dsimp only; split_ifs <;> omega
      · rw [hp] at hax; cases hax
    let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by rw [hT]; omega⟩
    let t128 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨128, by rw [hT]; omega⟩
    have hchain_to_wait0 : ∀ (k : Nat), 2 ≤ n → k < n - 1 → k % 2 = (if isOdd then 0 else 1) →
        P.num x + 1 = (if isOdd then ((k / 2 : Nat) : ℤ) else ((k / 2 + 1 : Nat) : ℤ)) →
        ∃ iw0, (threadProg n 0)[iw0]? = some (.waitParity oEmpty (if ((1 + k % 4) % 4) / 2 = 0 then 1 else 0),
          if isOdd then (k / 2 : ℤ) - 1 else (k / 2 : ℤ), qBase (k + 1) + pOffW) ∧
          M.Before P x (t0, iw0) := by
      intro k hn2 hkn hkmod hnumx1
      let q := k - 1
      have hqn : q < n := by omega
      have hqm : q % 2 = (if isOdd then 1 else 0) := by
        dsimp only [P] at hJx_nn hnumx1
        cases isOdd <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hkmod hnumx1 ⊢; dsimp only [q]; omega)
      have hq2 : ((q / 2 : Nat) : ℤ) = P.num x := by
        dsimp only [P] at hJx_nn hnumx1 ⊢
        cases isOdd <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hkmod hnumx1 ⊢; dsimp only [q]; omega)
      have hmc := hmem_c t128 q (by dsimp [t128]; omega) (by dsimp [t128]; omega) hqn hqm
      have hmit := hmem_it k hn2 hkn hkmod
      obtain ⟨iw128, hiw128⟩ := List.mem_iff_getElem?.mp hmc.1
      obtain ⟨ic128, hic128⟩ := List.mem_iff_getElem?.mp (hmc.2.2.2 (by dsimp [t128]))
      obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp hmit.1
      obtain ⟨_, hww128, hnww128⟩ := waitParity_of_getElem? hths hiw128
      obtain ⟨hc128, _, hnc128⟩ := contrib_of_getElem? hths hic128
      obtain ⟨_, hww0, hnww0⟩ := waitParity_of_getElem? (t := t0) hths hiw0
      have e1 : M.Before P x (t128, iw128) := SyncModel.before_of_edge (.phase hx hww128 (by rw [hnww128, hq2]))
      have e2 : M.Before P (t128, iw128) (t128, ic128) := before_of_rank_lt hths hiw128 hic128 (by dsimp only [cSlotFull, cSlotEmpty]; cases isO <;> (simp only [cSlot, qBase, Bool.false_eq_true, ↓reduceIte]; omega))
      have e3 : M.Before P (t128, ic128) (t0, iw0) := SyncModel.before_of_edge (.phase hc128 hww0 (by rw [hnc128, hnww0, hq2]; cases isOdd <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hnumx1 ⊢; omega)))
      exact ⟨iw0, hiw0, SyncModel.before_trans e1 (SyncModel.before_trans e2 e3)⟩
    rcases honly ty py (List.mem_of_getElem? hgy) hoby with
      ⟨_, _, hpy⟩ | ⟨hty0, hn2, k, hkn, hkmod, hpy⟩ | ⟨_, _, _, _, hpy⟩ | ⟨hn2, k, hkn, hkmod, j, hj, hty_eq, hpy⟩ | ⟨_, _, _, _, _, hpy⟩
    · exfalso; rw [hpy] at hny; dsimp only at hny; rw [hny] at hxy; dsimp only [P] at hJx_nn; omega
    · obtain ⟨iw0, hiw0, hbf⟩ := hchain_to_wait0 k hn2 hkn hkmod (by rw [← hxy, hny, hpy])
      have htf : ty = t0 := Fin.ext hty0
      have hgy0 : (threadProg n t0.1)[jy]? = some py := by rw [← htf]; exact hgy
      have e : M.Before P (t0, iw0) (t0, jy) := before_of_rank_lt (t := t0) hths hiw0 hgy0 (by rw [hpy]; dsimp only [pOffW, pOffF]; cases isO <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
      rw [htf]; exact SyncModel.before_trans hbf e
    · exfalso; rw [hpy] at hny; dsimp only at hny; rw [hny] at hxy; dsimp only [P] at hJx_nn; omega
    · obtain ⟨iw0, hiw0, hbf⟩ := hchain_to_wait0 k hn2 hkn hkmod (by rw [← hxy, hny, hpy])
      have hmit := (hmem_it k hn2 hkn hkmod).2.2 j hj
      obtain ⟨icp0, hicp0⟩ := List.mem_iff_getElem?.mp hmit.1
      have hmem_ty : (.waitParity (copyObjId (Nat.pair 0 (10 + 6 * k + (if isO then 3 else 0) + j))) 0, 0, qBase (k + 1) + pOffC + 20 * j + 4) ∈ threadProg n ty.1 := by
        rw [hty_eq]; exact hmit.2.1
      obtain ⟨iwp, hiwp⟩ := List.mem_iff_getElem?.mp hmem_ty
      obtain ⟨hcp0, _, hncp0⟩ := contrib_of_getElem? (t := t0) hths hicp0
      obtain ⟨_, hwwp, hnwwp⟩ := waitParity_of_getElem? hths hiwp
      have e1 : M.Before P (t0, iw0) (t0, icp0) := before_of_rank_lt (t := t0) hths hiw0 hicp0 (by dsimp only [pOffW, pOffC]; cases isO <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
      have e2 : M.Before P (t0, icp0) (ty, iwp) := SyncModel.before_of_edge (.phase hcp0 hwwp (by rw [hncp0, hnwwp]))
      have e3 : M.Before P (ty, iwp) (ty, jy) := before_of_rank_lt hths hiwp hgy (by rw [hpy]; dsimp only [pOffC, cOffC]; cases isO <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
      exact SyncModel.before_trans hbf (SyncModel.before_trans e1 (SyncModel.before_trans e2 e3))
    · rw [hpy] at hay; cases hay
  · rintro ⟨tw, iw⟩ hw hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    rcases honly tw pw (List.mem_of_getElem? hgw) hobw with
      ⟨_, _, hpw⟩ | ⟨_, _, _, _, _, hpw⟩ | ⟨_, _, _, _, hpw⟩ | ⟨_, _, _, _, _, _, _, hpw⟩ | ⟨h128, h384, q, hqn, hqm, hpw⟩
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · let k := q + 1
      have hn2 : 2 ≤ n := by rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt; cases isOdd <;> (dsimp only [ph] at hlt; simp only [Bool.false_eq_true, ↓reduceIte] at hlt hqm; omega)
      have hkn : k < n - 1 := by rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt; cases isOdd <;> (dsimp only [ph, k] at hlt ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hlt hqm; omega)
      have hkmod : k % 2 = (if isOdd then 0 else 1) := by cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte] at hqm ⊢; omega)
      let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by rw [hT]; omega⟩
      let t128 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨128, by rw [hT]; omega⟩
      have hmc_w := hmem_c tw q h128 h384 hqn hqm
      have hmc_128 := hmem_c t128 q (by dsimp [t128]; omega) (by dsimp [t128]; omega) hqn hqm
      have hmit := hmem_it k hn2 hkn hkmod
      obtain ⟨ic5w, hic5w⟩ := List.mem_iff_getElem?.mp hmc_w.2.1
      obtain ⟨iw5, hiw5⟩ := List.mem_iff_getElem?.mp hmc_128.2.2.1
      obtain ⟨ice128, hice128⟩ := List.mem_iff_getElem?.mp (hmc_128.2.2.2 (by dsimp [t128]))
      obtain ⟨iwe0, hiwe0⟩ := List.mem_iff_getElem?.mp hmit.1
      obtain ⟨icf0, hicf0⟩ := List.mem_iff_getElem?.mp hmit.2.1
      obtain ⟨hc5w, _, hnc5w⟩ := contrib_of_getElem? hths hic5w
      obtain ⟨hw5, hnw5⟩ := waitRound_of_getElem? hths hiw5
      obtain ⟨hce128, _, hnce128⟩ := contrib_of_getElem? hths hice128
      obtain ⟨_, hwe0, hnwe0⟩ := waitParity_of_getElem? (t := t0) hths hiwe0
      obtain ⟨hcf0, _, hncf0⟩ := contrib_of_getElem? (t := t0) hths hicf0
      refine ⟨(t0, icf0), hcf0, ?_, ?_⟩
      · rw [hncf0, hnw, hpw]; dsimp only; cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte] at hqm ⊢; omega)
      · have e1 : M.Before P (tw, iw) (tw, ic5w) := before_of_rank_lt hths hgw hic5w (by rw [hpw]; dsimp only [cSlotFull]; cases isO <;> (simp only [cSlot, qBase, Bool.false_eq_true, ↓reduceIte]; omega))
        have e2 : M.Before P (tw, ic5w) (t128, iw5) := SyncModel.before_of_edge (.phase hc5w hw5 (by rw [hnc5w, hnw5]))
        have e3 : M.Before P (t128, iw5) (t128, ice128) := before_of_rank_lt hths hiw5 hice128 (by dsimp only [cSlotEmpty]; cases isO <;> (simp only [cSlot, qBase, Bool.false_eq_true, ↓reduceIte]; omega))
        have e4 : M.Before P (t128, ice128) (t0, iwe0) := SyncModel.before_of_edge (.phase hce128 hwe0 (by rw [hnce128, hnwe0]; cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte] at hqm ⊢; omega)))
        have e5 : M.Before P (t0, iwe0) (t0, icf0) := before_of_rank_lt (t := t0) hths hiwe0 hicf0 (by dsimp only [pOffW, pOffF]; cases isO <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
        exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 (SyncModel.before_trans e4 e5)))

private theorem objCond_copy {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (o : Nat) (ho : o % 5 = 2) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  rcases hup : (o / 5).unpair with ⟨tid, c⟩
  have ho_eq : o = copyObjId (Nat.pair tid c) := by
    have hpu : Nat.pair tid c = o / 5 := by
      have h := Nat.pair_unpair (o / 5); rw [hup] at h; exact h
    unfold copyObjId; rw [hpu]; omega
  have hT : summary.numSyncThreads L cid M₀ cuts = 384 + numCopies n := hsz
  have hneed : ∀ J, M.need o J = 1 := fun J => by
    unfold M syncModel; simp [show summary.dynamicCopyWg = true from rfl, beq_iff_eq, ho]
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      tid = 0 ∧ c < numCopies n ∧
        ((t.1 = 0 ∧ p = (.contrib o 1, 0,
            if c < 5 then qBase 0 + 50 + 20 * c
            else if c < 10 then qBase 0 + 250 + 20 * (c - 5)
            else if (c - 10) % 6 < 3 then qBase ((c - 10) / 6 + 1) + 50 + 20 * ((c - 10) % 6)
            else qBase ((c - 10) / 6 + 1) + 250 + 20 * ((c - 10) % 6 - 3))) ∨
         (t.1 = 384 + c ∧ p.1 = .waitParity o 0 ∧ p.2.1 = 0)) := by
    intro t p hp hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · rcases prodPrologue_mem hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, c', hc', rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · rw [ho_eq] at hobj; simp only [objOfAct, copyObjId] at hobj
          have hpair : Nat.pair 0 c' = Nat.pair tid c := by omega
          obtain ⟨htid, hc_eq⟩ := Nat.pair_eq_pair.mp hpair
          subst htid hc_eq
          refine ⟨rfl, by unfold numCopies; omega, Or.inl ⟨h0, ?_⟩⟩
          rw [ho_eq]; simp only [hc', ↓reduceIte]
      · split_ifs at hlp with hn2
        · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
          have hkn := List.mem_range.mp hk
          rcases prodIter_mem hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, j, hj, rfl⟩
          · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
          · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
          · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
          · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
          · rw [ho_eq] at hobj; simp only [objOfAct, copyObjId] at hobj
            have hpair : Nat.pair 0 (10 + 6 * k + j) = Nat.pair tid c := by omega
            obtain ⟨htid, hc_eq⟩ := Nat.pair_eq_pair.mp hpair
            subst htid; rw [← hc_eq]
            refine ⟨rfl, by unfold numCopies; omega, Or.inl ⟨h0, ?_⟩⟩
            have h5 : ¬(10 + 6 * k + j < 5) := by omega
            have h10 : ¬(10 + 6 * k + j < 10) := by omega
            have hd : (10 + 6 * k + j - 10) / 6 = k := by omega
            have hm : (10 + 6 * k + j - 10) % 6 = j := by omega
            rw [ho_eq, ← hc_eq]; simp only [h5, h10, hd, hm, ↓reduceIte]
        · cases hlp
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · rcases prodPrologue_mem hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
        · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
        · simp only [objOfAct, mbarObjId] at hobj; omega
        · simp only [objOfAct, mbarObjId] at hobj; omega
        · cases hf
        · cases hf
        · cases hf
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          rcases prodIter_mem hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
          · simp only [objOfAct, mbarObjId] at hobj; omega
          · simp only [objOfAct, mbarObjId] at hobj; omega
          · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          · cases hf
          · cases hf
          · cases hf
        · cases hlp
    · exfalso; unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · obtain ⟨_, _, hs⟩ := commonPrefix_mem hcp; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have hoo := g2Iter_obj hpq; rw [hobj] at hoo; simp only [barObjId, warpObjId] at hoo; omega
    · exfalso; unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · obtain ⟨_, _, hs⟩ := commonPrefix_mem hcp; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
    · exfalso; unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · obtain ⟨_, _, hs⟩ := commonPrefix_mem hcp; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
      · rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [warpObjId] at hobj; omega
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have hoo := consIter_obj hpq; rw [hobj] at hoo; simp only [barObjId, mbarObjId, warpObjId] at hoo; omega
      · obtain ⟨_, _, hs⟩ := consEpilogue_mem hep; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
    · exfalso; unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · obtain ⟨_, _, hs⟩ := commonPrefix_mem hcp; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
      · rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [warpObjId] at hobj; omega
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have hoo := consIter_obj hpq; rw [hobj] at hoo; simp only [barObjId, mbarObjId, warpObjId] at hoo; omega
      · obtain ⟨_, _, hs⟩ := consEpilogue_mem hep; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
    · set c' := t.1 - 384
      have hc'_lt : c' < numCopies n := by have ht : t.1 < 384 + numCopies n := (by rw [← hT]; exact t.2); omega
      unfold copyProg at hp
      have hcp_case : p.1 = .waitParity (copyObjId (Nat.pair 0 c')) 0 ∧ p.2.1 = 0 := by
        by_cases h5 : c' < 5
        · simp only [h5, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl; exact ⟨rfl, rfl⟩; exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · by_cases h10 : c' < 10
          · simp only [h5, h10, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl; exact ⟨rfl, rfl⟩; exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
          · by_cases hj : (c' - 10) % 6 < 3
            · simp only [h5, h10, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl; exact ⟨rfl, rfl⟩; exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
            · simp only [h5, h10, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl; exact ⟨rfl, rfl⟩; exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
      rw [hcp_case.1, ho_eq] at hobj; simp only [objOfAct, copyObjId] at hobj
      have hpair : Nat.pair 0 c' = Nat.pair tid c := by omega
      obtain ⟨htid, hc_eq⟩ := Nat.pair_eq_pair.mp hpair
      subst htid hc_eq
      exact ⟨rfl, hc'_lt, Or.inr ⟨by omega, by rw [ho_eq]; exact hcp_case.1, hcp_case.2⟩⟩
  by_cases hact : tid = 0 ∧ c < numCopies n
  · obtain ⟨htid, hc_lt⟩ := hact
    let rk0 := if c < 5 then qBase 0 + 50 + 20 * c
      else if c < 10 then qBase 0 + 250 + 20 * (c - 5)
      else if (c - 10) % 6 < 3 then qBase ((c - 10) / 6 + 1) + 50 + 20 * ((c - 10) % 6)
      else qBase ((c - 10) / 6 + 1) + 250 + 20 * ((c - 10) % 6 - 3)
    have hmem0 : (.contrib o 1, 0, rk0) ∈ threadProg n 0 := by
      rw [ho_eq, htid]
      unfold threadProg prodProg; dsimp only [rk0]
      by_cases h10 : c < 10
      · apply List.mem_append_left
        interval_cases c <;> (unfold prodPrologue; simp [List.mem_flatten, optL])
      · have hn2 : 2 ≤ n := by unfold numCopies at hc_lt; omega
        simp only [hn2, ↓reduceIte]
        apply List.mem_append_right
        set k := (c - 10) / 6
        set j := (c - 10) % 6
        have hkn : k < n - 1 := by unfold numCopies at hc_lt; omega
        have hc_eq : c = 10 + 6 * k + j := by omega
        refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, ?_⟩
        have h5 : ¬(c < 5) := by omega
        simp only [h5, h10, ↓reduceIte]
        have hj6 : j < 6 := by omega
        rw [hc_eq]
        interval_cases j <;> (unfold prodIter; simp [List.mem_flatten, optL])
    have hph1 : P.phases o = 1 := by
      have hhas : hasContribAct (summary.allEvaluatedThreads L cid M₀ cuts) o = true :=
        (hasContribAct_eq_true_iff hths o).mpr ⟨⟨0, by rw [hT]; omega⟩, _, hmem0, 1, rfl⟩
      unfold P syncPlan
      simp [show summary.dynamicCopyWg = true from rfl, beq_iff_eq, ho, hhas]
    have h1 := SyncModel.singlePhase_conditions (M := M) (P := P) (o := o) hph1
      (fun J => by rw [hneed J]; decide)
      (fun e hc => by
        obtain ⟨p, hget, ha, hnum, hobj⟩ := mem_of_contrib hths hc
        obtain ⟨_, _, ⟨_, hpeq⟩ | ⟨_, hwp, _⟩⟩ := honly e.1 p (List.mem_of_getElem? hget) hobj
        · rw [hpeq] at ha hnum; dsimp only at ha hnum; have : M.amount e = 1 := (SyncAct.contrib.inj ha).2.symm
          exact ⟨by omega, hnum⟩
        · rw [hwp] at ha; cases ha)
      (by
        let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by rw [hT]; omega⟩
        rw [sum_contrib_eq hths ({t0} : Finset _) (fun _ => 1) (fun _ => rk0)
          (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact hmem0)
          (fun t p hp ⟨a, ha⟩ _ => by
            obtain ⟨_, _, ⟨ht0, hpeq⟩ | ⟨_, hwp, _⟩⟩ := honly t p hp (by rw [ha]; rfl)
            · exact ⟨Finset.mem_singleton.mpr (Fin.ext ht0), hpeq⟩
            · rw [hwp] at ha; cases ha)]
        simp [hneed 0])
      (fun t i hw => by
        obtain ⟨p, hget, haw, hnum, hobj⟩ := mem_of_wait hths hw
        obtain ⟨_, _, ⟨_, hpeq⟩ | ⟨_, hwp, hp2⟩⟩ := honly t p (List.mem_of_getElem? hget) hobj
        · exfalso; rcases haw with ⟨_, h⟩ | h <;> (rw [hpeq] at h; cases h)
        · have ha : M.act t i = some (.waitParity o 0) := by
            change M.actAt (t, i) = _; rw [syncModel_actAt_eq hths t i, hget]; simp [hwp]
          exact ⟨ha, by rw [hnum, hp2]⟩)
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
  · have hno : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
        p ∈ threadProg n t.1 → objOfAct p.1 ≠ o := fun t p hp hobj => by
      obtain ⟨h1, h2, _⟩ := honly t p hp hobj; exact hact ⟨h1, h2⟩
    have hph0 : P.phases o = 0 := by
      have hnh : hasContribAct (summary.allEvaluatedThreads L cid M₀ cuts) o = false := by
        cases h : hasContribAct (summary.allEvaluatedThreads L cid M₀ cuts) o with
        | false => rfl
        | true =>
          obtain ⟨t, p, hp, a, ha⟩ := (hasContribAct_eq_true_iff hths o).mp h
          exact absurd (by rw [ha]; rfl) (hno t p hp)
      unfold P syncPlan
      simp [show summary.dynamicCopyWg = true from rfl, beq_iff_eq, ho, hnh]
    exact unused_of_no_mem hths hno hph0 (fun J => by rw [hneed J]; decide)

private theorem wgBatchActs_mem_wg {w wg q slot0 wOff gOff m u : Nat} (hu : u < m) :
    (.contrib (wgObjId wg (gOff + u)) 1, 0, cSlot q (slot0 + 3 * u + 2)) ∈
      wgBatchActs w wg q slot0 wOff gOff m := by
  unfold wgBatchActs
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, by simp⟩)

private theorem consIter_mem_wg (w wg : Nat) (isLead : Bool) (q u : Nat) (hu : u < 34) :
    (.contrib (wgObjId wg (34 * q + u)) 1, 0, consWgRank (34 * q + u)) ∈ consIter w wg isLead q := by
  rw [consWgRank_eq q u hu]
  by_cases h1 : u < 8
  · simp only [h1, ↓reduceIte]
    have hm := wgBatchActs_mem_wg (w := w) (wg := wg) (q := q) (slot0 := 1) (wOff := 44 * q) (gOff := 34 * q) (m := 8) h1
    unfold consIter; simp [List.mem_flatten, hm]
  · by_cases h2 : u < 16
    · simp only [h1, h2, ↓reduceIte]
      have hm := wgBatchActs_mem_wg (w := w) (wg := wg) (q := q) (slot0 := 28) (wOff := 44 * q + 9) (gOff := 34 * q + 8) (m := 8) (u := u - 8) (by omega)
      rw [show 34 * q + 8 + (u - 8) = 34 * q + u by omega] at hm
      unfold consIter; simp [List.mem_flatten, hm]
    · by_cases h3 : u < 21
      · simp only [h1, h2, h3, ↓reduceIte]
        have hm := wgBatchActs_mem_wg (w := w) (wg := wg) (q := q) (slot0 := 60) (wOff := 44 * q + 20) (gOff := 34 * q + 16) (m := 5) (u := u - 16) (by omega)
        rw [show 34 * q + 16 + (u - 16) = 34 * q + u by omega] at hm
        unfold consIter; simp [List.mem_flatten, hm]
      · by_cases h4 : u < 29
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          have hm := wgBatchActs_mem_wg (w := w) (wg := wg) (q := q) (slot0 := 79) (wOff := 44 * q + 26) (gOff := 34 * q + 21) (m := 8) (u := u - 21) (by omega)
          rw [show 34 * q + 21 + (u - 21) = 34 * q + u by omega] at hm
          unfold consIter; simp [List.mem_flatten, hm]
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          have hm := wgBatchActs_mem_wg (w := w) (wg := wg) (q := q) (slot0 := 109) (wOff := 44 * q + 36) (gOff := 34 * q + 29) (m := 5) (u := u - 29) (by omega)
          rw [show 34 * q + 29 + (u - 29) = 34 * q + u by omega] at hm
          unfold consIter; simp [List.mem_flatten, hm]

private theorem objCond_wg {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (o : Nat) (ho : o % 5 = 3) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  rcases hup : (o / 5).unpair with ⟨wg, idx⟩
  have ho_eq : o = wgObjId wg idx := by
    have hpu : Nat.pair wg idx = o / 5 := by
      have h := Nat.pair_unpair (o / 5); rw [hup] at h; exact h
    unfold wgObjId; rw [hpu]; omega
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hneed : ∀ J, M.need o J = 128 := fun J => by
    unfold M syncModel
    simp [show summary.dynamicCopyWg = true from rfl, beq_iff_eq, show o % 5 ≠ 2 by omega, ho]
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (wg = 1 ∨ wg = 2) ∧ idx < 34 * n ∧
        (if wg = 1 then 128 ≤ t.1 ∧ t.1 < 256 else 256 ≤ t.1 ∧ t.1 < 384) ∧
        (p = (.contrib o 1, 0, consWgRank idx) ∨ (p.1 = .waitParity o 0 ∧ p.2.1 = 0)) := by
    intro t p hp hobj
    have hcons_only : ∀ wg', p ∈ consProg (t.1 / 32) wg' (t.1 % 32 == 0) n →
        (wg' = 1 → 128 ≤ t.1 ∧ t.1 < 256) → (wg' = 2 → 256 ≤ t.1 ∧ t.1 < 384) → (wg' = 1 ∨ wg' = 2) →
        (wg = 1 ∨ wg = 2) ∧ idx < 34 * n ∧
          (if wg = 1 then 128 ≤ t.1 ∧ t.1 < 256 else 256 ≤ t.1 ∧ t.1 < 384) ∧
          (p = (.contrib o 1, 0, consWgRank idx) ∨ (p.1 = .waitParity o 0 ∧ p.2.1 = 0)) := by
      intro wg' hcp ht1 ht2 hwg'
      unfold consProg at hcp; simp only [List.mem_append] at hcp
      rcases hcp with (((hpre | hs) | hw0) | hlp) | hep
      · exfalso; obtain ⟨_, _, hs⟩ := commonPrefix_mem hpre; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
      · exfalso; rw [objOfAct_of_mem_symPair hw0] at hobj; simp only [warpObjId] at hobj; omega
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hlp
        have hqn := List.mem_range.mp hq
        rcases consIter_mem hpq with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hs | hs | rfl | ⟨_, _, hs⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, h1, h2⟩
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
        · exfalso; simp only [objOfAct, barObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · rw [ho_eq] at hobj; simp only [objOfAct, wgObjId] at hobj
          have hpair : Nat.pair wg' (34 * q + u) = Nat.pair wg idx := by omega
          obtain ⟨hwg_eq, hidx_eq⟩ := Nat.pair_eq_pair.mp hpair
          subst hwg_eq
          refine ⟨hwg', by omega, ?_, Or.inl (by rw [ho_eq, hidx_eq])⟩
          rcases hwg' with rfl | rfl
          · simpa using ht1 rfl
          · simpa using ht2 rfl
        · rw [h1, ho_eq] at hobj; simp only [objOfAct, wgObjId] at hobj
          have hpair : Nat.pair wg' (34 * q + u) = Nat.pair wg idx := by omega
          obtain ⟨hwg_eq, hidx_eq⟩ := Nat.pair_eq_pair.mp hpair
          subst hwg_eq
          refine ⟨hwg', by omega, ?_, Or.inr ⟨by rw [ho_eq, ← hidx_eq]; exact h1, h2⟩⟩
          rcases hwg' with rfl | rfl
          · simpa using ht1 rfl
          · simpa using ht2 rfl
      · exfalso; obtain ⟨_, _, hs⟩ := consEpilogue_mem hep; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have hoo := prodPrologue_obj hpr; rw [hobj] at hoo; simp only [barObjId, mbarObjId, warpObjId] at hoo; omega
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have hoo := prodIter_obj hpk; rw [hobj] at hoo; simp only [mbarObjId, warpObjId] at hoo; omega
        · cases hlp
    · exfalso; unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have hoo := prodPrologue_obj hpr; rw [hobj] at hoo; simp only [barObjId, mbarObjId, warpObjId] at hoo; omega
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have hoo := prodIter_obj hpk; rw [hobj] at hoo; simp only [mbarObjId, warpObjId] at hoo; omega
        · cases hlp
    · exfalso; unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · obtain ⟨_, _, hs⟩ := commonPrefix_mem hcp; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have hoo := g2Iter_obj hpq; rw [hobj] at hoo; simp only [barObjId, warpObjId] at hoo; omega
    · exfalso; unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · obtain ⟨_, _, hs⟩ := commonPrefix_mem hcp; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
    · exact hcons_only 1 hp (fun _ => ⟨by omega, h256⟩) (fun h => by cases h) (Or.inl rfl)
    · exact hcons_only 2 hp (fun h => by cases h) (fun _ => ⟨by omega, h384⟩) (Or.inr rfl)
    · exfalso; have hoo := copyProg_obj hp; rw [hobj] at hoo; simp only [mbarObjId] at hoo; omega
  by_cases hact : (wg = 1 ∨ wg = 2) ∧ idx < 34 * n
  · obtain ⟨hwg, hidx⟩ := hact
    let cLo := if wg = 1 then 128 else 256
    let cHi := if wg = 1 then 256 else 384
    have hmem_t : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)), cLo ≤ t.1 → t.1 < cHi →
        (.contrib o 1, 0, consWgRank idx) ∈ threadProg n t.1 := by
      intro t h1 h2
      set q := idx / 34
      set u := idx % 34
      have hq : q < n := by omega
      have hu : u < 34 := by omega
      have hi_eq : idx = 34 * q + u := by omega
      rw [ho_eq, hi_eq]
      unfold threadProg
      rcases hwg with rfl | rfl
      · dsimp only [cLo, cHi] at h1 h2; simp only [↓reduceIte] at h1 h2
        simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega,
          show ¬(t.1 < 64) by omega, show ¬(t.1 < 128) by omega,
          show t.1 < 256 by omega, ↓reduceIte]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, consIter_mem_wg _ 1 _ q u hu⟩))
      · dsimp only [cLo, cHi] at h1 h2; simp only [show ¬(2 = 1) by decide, ↓reduceIte] at h1 h2
        simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega,
          show ¬(t.1 < 64) by omega, show ¬(t.1 < 128) by omega,
          show ¬(t.1 < 256) by omega, show t.1 < 384 by omega, ↓reduceIte]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, consIter_mem_wg _ 2 _ q u hu⟩))
    have hph1 : P.phases o = 1 := by
      let tc : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨cLo, by rcases hwg with rfl | rfl <;> (dsimp [cLo]; omega)⟩
      have hhas : hasContribAct (summary.allEvaluatedThreads L cid M₀ cuts) o = true :=
        (hasContribAct_eq_true_iff hths o).mpr ⟨tc, _, hmem_t tc (le_refl _) (by rcases hwg with rfl | rfl <;> (dsimp [tc, cLo, cHi]; omega)), 1, rfl⟩
      unfold P syncPlan
      simp [show summary.dynamicCopyWg = true from rfl, beq_iff_eq, ho, hhas]
    have h1 := SyncModel.singlePhase_conditions (M := M) (P := P) (o := o) hph1
      (fun J => by rw [hneed J]; decide)
      (fun e hc => by
        obtain ⟨p, hget, ha, hnum, hobj⟩ := mem_of_contrib hths hc
        obtain ⟨_, _, _, hpeq | ⟨hwp, _⟩⟩ := honly e.1 p (List.mem_of_getElem? hget) hobj
        · rw [hpeq] at ha hnum; dsimp only at ha hnum; have : M.amount e = 1 := (SyncAct.contrib.inj ha).2.symm
          exact ⟨by omega, hnum⟩
        · rw [hwp] at ha; cases ha)
      (by
        rw [sum_contrib_eq hths (finIco cLo cHi) (fun _ => 1) (fun _ => consWgRank idx)
          (fun t ht => by obtain ⟨h1, h2⟩ := mem_finIco.mp ht; exact hmem_t t h1 h2)
          (fun t p hp ⟨a, ha⟩ _ => by
            obtain ⟨_, _, htr, hpeq | ⟨hwp, _⟩⟩ := honly t p hp (by rw [ha]; rfl)
            · refine ⟨mem_finIco.mpr ?_, hpeq⟩
              rcases hwg with rfl | rfl <;> simpa [cLo, cHi] using htr
            · rw [hwp] at ha; cases ha)]
        rw [Finset.sum_const, smul_eq_mul, mul_one, card_finIco (by rcases hwg with rfl | rfl <;> (dsimp [cHi]; omega)), hneed 0]
        rcases hwg with rfl | rfl <;> decide)
      (fun t i hw => by
        obtain ⟨p, hget, haw, hnum, hobj⟩ := mem_of_wait hths hw
        obtain ⟨_, _, _, hpeq | ⟨hwp, hp2⟩⟩ := honly t p (List.mem_of_getElem? hget) hobj
        · exfalso; rcases haw with ⟨_, h⟩ | h <;> (rw [hpeq] at h; cases h)
        · have ha : M.act t i = some (.waitParity o 0) := by
            change M.actAt (t, i) = _; rw [syncModel_actAt_eq hths t i, hget]; simp [hwp]
          exact ⟨ha, by rw [hnum, hp2]⟩)
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
  · have hno : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
        p ∈ threadProg n t.1 → objOfAct p.1 ≠ o := fun t p hp hobj => by
      obtain ⟨h1, h2, _⟩ := honly t p hp hobj; exact hact ⟨h1, h2⟩
    have hph0 : P.phases o = 0 := by
      have hnh : hasContribAct (summary.allEvaluatedThreads L cid M₀ cuts) o = false := by
        cases h : hasContribAct (summary.allEvaluatedThreads L cid M₀ cuts) o with
        | false => rfl
        | true =>
          obtain ⟨t, p, hp, a, ha⟩ := (hasContribAct_eq_true_iff hths o).mp h
          exact absurd (by rw [ha]; rfl) (hno t p hp)
      unfold P syncPlan
      simp [show summary.dynamicCopyWg = true from rfl, beq_iff_eq, ho, hnh]
    exact unused_of_no_mem hths hno hph0 (fun J => by rw [hneed J]; decide)

private theorem objCond_unused {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (o : Nat) (h2 : o % 5 ≠ 2) (h3 : o % 5 ≠ 3)
    (hnot : ∀ ob ∈ summary.objects, ob.objId ≠ o) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o := by
  have hfind : summary.objects.find? (·.objId == o) = none := find?_objects_none hnot
  have hmem_obj : ∀ x ∈ ([80, 0, 240, 160, 120, 40, 280, 200, 1, 46, 51, 31, 36, 26, 6,
      4, 83886084, 167772164, 251658244, 335544324, 419430404, 503316484, 587202564,
      671088644, 754974724, 838860804, 922746884, 9, 83886089,
      335544334, 419430414, 503316494, 587202574, 671088654, 754974734, 838860814, 922746894] : List Nat),
      x ≠ o := by
    intro x hx
    have hmap : summary.objects.map (·.objId) =
        [80, 0, 240, 160, 120, 40, 280, 200, 1, 46, 51, 31, 36, 26, 6,
         4, 83886084, 167772164, 251658244, 335544324, 419430404, 503316484, 587202564,
         671088644, 754974724, 838860804, 922746884, 9, 83886089,
         335544334, 419430414, 503316494, 587202574, 671088654, 754974734, 838860814, 922746894] := rfl
    rw [← hmap, List.mem_map] at hx
    obtain ⟨ob, hob, rfl⟩ := hx
    exact hnot ob hob
  have hne_w0 : ∀ w < 12, warpObjId w 0 ≠ o := fun w hw => by
    interval_cases w <;> exact hmem_obj _ (by decide)
  have hne_w2 : ∀ w, 4 ≤ w → w < 12 → warpObjId w 2 ≠ o := fun w hw4 hw12 => by
    interval_cases w <;> exact hmem_obj _ (by decide)
  have hno : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 ≠ o := by
    intro t p hp hobj
    unfold threadProg at hp
    split_ifs at hp with h0 h32 h64 h128 h256 h384
    · unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho
        rcases ho with h | h | h | h | h | h | h | h
        · exact hmem_obj 4 (by decide) h.symm
        · exact hmem_obj 9 (by decide) h.symm
        · exact hmem_obj 1 (by decide) h.symm
        · exact hmem_obj 80 (by decide) h.symm
        · exact hmem_obj 240 (by decide) h.symm
        · exact hmem_obj 0 (by decide) h.symm
        · exact hmem_obj 160 (by decide) h.symm
        · exact h2 h
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho
          rcases ho with h | h | h | h | h | h | h | h | h | h
          · exact hmem_obj 80 (by decide) h.symm
          · exact hmem_obj 120 (by decide) h.symm
          · exact hmem_obj 240 (by decide) h.symm
          · exact hmem_obj 280 (by decide) h.symm
          · exact hmem_obj 9 (by decide) h.symm
          · exact hmem_obj 0 (by decide) h.symm
          · exact hmem_obj 40 (by decide) h.symm
          · exact hmem_obj 160 (by decide) h.symm
          · exact hmem_obj 200 (by decide) h.symm
          · exact h2 h
        · cases hlp
    · unfold prodProg at hp
      rcases List.mem_append.mp hp with hpr | hlp
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho
        rcases ho with h | h | h | h | h | h | h | h
        · exact hmem_obj 4 (by decide) h.symm
        · exact hmem_obj 9 (by decide) h.symm
        · exact hmem_obj 1 (by decide) h.symm
        · exact hmem_obj 80 (by decide) h.symm
        · exact hmem_obj 240 (by decide) h.symm
        · exact hmem_obj 0 (by decide) h.symm
        · exact hmem_obj 160 (by decide) h.symm
        · exact h2 h
      · split_ifs at hlp
        · obtain ⟨k, _, hpk⟩ := List.mem_flatMap.mp hlp
          have ho := prodIter_obj hpk; rw [hobj] at ho
          rcases ho with h | h | h | h | h | h | h | h | h | h
          · exact hmem_obj 80 (by decide) h.symm
          · exact hmem_obj 120 (by decide) h.symm
          · exact hmem_obj 240 (by decide) h.symm
          · exact hmem_obj 280 (by decide) h.symm
          · exact hmem_obj 9 (by decide) h.symm
          · exact hmem_obj 0 (by decide) h.symm
          · exact hmem_obj 40 (by decide) h.symm
          · exact hmem_obj 160 (by decide) h.symm
          · exact hmem_obj 200 (by decide) h.symm
          · exact h2 h
        · cases hlp
    · unfold g2Prog at hp; simp only [List.mem_append] at hp
      rcases hp with (hcp | hs) | hlp
      · obtain ⟨_, _, hs⟩ := commonPrefix_mem hcp; rw [objOfAct_of_mem_symPair hs] at hobj; exact hne_w0 1 (by decide) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; exact hmem_obj 1 (by decide) hobj
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := g2Iter_obj hpq; rw [hobj] at ho
        rcases ho with h | h | h | h | h
        · exact hmem_obj 46 (by decide) h.symm
        · exact hmem_obj 51 (by decide) h.symm
        · exact hmem_obj 31 (by decide) h.symm
        · exact hmem_obj 36 (by decide) h.symm
        · exact hmem_obj 83886089 (by decide) h.symm
    · unfold g3Prog at hp
      rcases List.mem_append.mp hp with hcp | hs
      · obtain ⟨_, _, hs⟩ := commonPrefix_mem hcp; rw [objOfAct_of_mem_symPair hs] at hobj; exact hne_w0 (t.1 / 32) (by omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; exact hmem_obj 1 (by decide) hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · obtain ⟨_, _, hs⟩ := commonPrefix_mem hcp; rw [objOfAct_of_mem_symPair hs] at hobj; exact hne_w0 (t.1 / 32) (by omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; exact hmem_obj 1 (by decide) hobj
      · rw [objOfAct_of_mem_symPair hw0] at hobj; exact hne_w0 (t.1 / 32) (by omega) hobj
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpq; rw [hobj] at ho
        rcases ho with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · exact hmem_obj 0 (by decide) h.symm
        · exact hmem_obj 40 (by decide) h.symm
        · exact hmem_obj 160 (by decide) h.symm
        · exact hmem_obj 200 (by decide) h.symm
        · exact hmem_obj 240 (by decide) h.symm
        · exact hmem_obj 280 (by decide) h.symm
        · exact hmem_obj 80 (by decide) h.symm
        · exact hmem_obj 120 (by decide) h.symm
        · exact hmem_obj 26 (by decide) h.symm
        · exact hmem_obj 46 (by decide) h.symm
        · exact hmem_obj 51 (by decide) h.symm
        · exact hmem_obj 31 (by decide) h.symm
        · exact hmem_obj 36 (by decide) h.symm
        · exact hne_w2 (t.1 / 32) (by omega) (by omega) h.symm
        · exact h3 h
      · obtain ⟨_, _, hs⟩ := consEpilogue_mem hep; rw [objOfAct_of_mem_symPair hs] at hobj; exact hmem_obj 6 (by decide) hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (((hcp | hs) | hw0) | hlp) | hep
      · obtain ⟨_, _, hs⟩ := commonPrefix_mem hcp; rw [objOfAct_of_mem_symPair hs] at hobj; exact hne_w0 (t.1 / 32) (by omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; exact hmem_obj 1 (by decide) hobj
      · rw [objOfAct_of_mem_symPair hw0] at hobj; exact hne_w0 (t.1 / 32) (by omega) hobj
      · obtain ⟨q, _, hpq⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpq; rw [hobj] at ho
        rcases ho with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · exact hmem_obj 0 (by decide) h.symm
        · exact hmem_obj 40 (by decide) h.symm
        · exact hmem_obj 160 (by decide) h.symm
        · exact hmem_obj 200 (by decide) h.symm
        · exact hmem_obj 240 (by decide) h.symm
        · exact hmem_obj 280 (by decide) h.symm
        · exact hmem_obj 80 (by decide) h.symm
        · exact hmem_obj 120 (by decide) h.symm
        · exact hmem_obj 26 (by decide) h.symm
        · exact hmem_obj 46 (by decide) h.symm
        · exact hmem_obj 51 (by decide) h.symm
        · exact hmem_obj 31 (by decide) h.symm
        · exact hmem_obj 36 (by decide) h.symm
        · exact hne_w2 (t.1 / 32) (by omega) (by omega) h.symm
        · exact h3 h
      · obtain ⟨_, _, hs⟩ := consEpilogue_mem hep; rw [objOfAct_of_mem_symPair hs] at hobj; exact hmem_obj 6 (by decide) hobj
    · have ho := copyProg_obj hp; rw [hobj] at ho
      rcases ho with h | h | h | h | h
      · exact hmem_obj 0 (by decide) h.symm
      · exact hmem_obj 40 (by decide) h.symm
      · exact hmem_obj 160 (by decide) h.symm
      · exact hmem_obj 200 (by decide) h.symm
      · exact h2 h
  have hb2 : (o % 5 == 2) = false := beq_eq_false_iff_ne.mpr h2
  have hb3 : (o % 5 == 3) = false := beq_eq_false_iff_ne.mpr h3
  have hph0 : (summary.syncPlan L cid M₀ cuts).phases o = 0 := by
    unfold syncPlan
    simp only [show summary.dynamicCopyWg = true from rfl, hb2, hb3, hfind, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have hneed1 : ∀ J, 0 < (summary.syncModel L cid M₀ cuts).need o J := fun J => by
    unfold syncModel
    simp only [show summary.dynamicCopyWg = true from rfl, hb2, hb3, hfind, Bool.false_eq_true, ↓reduceIte]
    decide
  exact unused_of_no_mem hths hno hph0 hneed1

private theorem perObj_conditions {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hTrip : TripVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ (t : Nat) (ht : t < (summary.allEvaluatedThreads L cid M₀ cuts).size),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t))
    (o : Nat) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o := by
  by_cases h2 : o % 5 = 2
  · exact objCond_copy hsz hths o h2
  · by_cases h3 : o % 5 = 3
    · exact objCond_wg hsz hths o h3
    · by_cases hmem : ∃ ob ∈ summary.objects, ob.objId = o
      · obtain ⟨ob, hob, rfl⟩ := hmem
        have hids : ob.objId ∈
            [80, 0, 240, 160, 120, 40, 280, 200, 1, 46, 51, 31, 36, 26, 6,
             4, 83886084, 167772164, 251658244, 335544324, 419430404, 503316484, 587202564,
             671088644, 754974724, 838860804, 922746884, 9, 83886089,
             335544334, 419430414, 503316494, 587202574, 671088654, 754974734, 838860814, 922746894] := by
          change ob.objId ∈ summary.objects.map (·.objId)
          exact List.mem_map.mpr ⟨ob, hob, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hids
        rcases hids with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h
        · rw [h]; exact objCond_emptyMbar hTrip hsz hths false false
        · rw [h]; exact objCond_fullMbar hTrip hsz hths false false
        · rw [h]; exact objCond_emptyMbar hTrip hsz hths true false
        · rw [h]; exact objCond_fullMbar hTrip hsz hths true false
        · rw [h]; exact objCond_emptyMbar hTrip hsz hths false true
        · rw [h]; exact objCond_fullMbar hTrip hsz hths false true
        · rw [h]; exact objCond_emptyMbar hTrip hsz hths true true
        · rw [h]; exact objCond_fullMbar hTrip hsz hths true true
        · rw [h]; exact objCond_bar0 hsz hths
        · rw [h]; exact objCond_barW hTrip hsz hths 1 (Or.inl rfl)
        · rw [h]; exact objCond_barW hTrip hsz hths 2 (Or.inr rfl)
        · rw [h]; exact objCond_barA hTrip hsz hths 1 (Or.inl rfl)
        · rw [h]; exact objCond_barA hTrip hsz hths 2 (Or.inr rfl)
        · rw [h]; exact objCond_bar5 hTrip hsz hths
        · rw [h]; exact objCond_bar1 hsz hths
        · rw [h]; exact objCond_warp0 hsz hths 0 (by decide)
        · rw [h]; exact objCond_warp0 hsz hths 1 (by decide)
        · rw [h]; exact objCond_warp0 hsz hths 2 (by decide)
        · rw [h]; exact objCond_warp0 hsz hths 3 (by decide)
        · rw [h]; exact objCond_warp0 hsz hths 4 (by decide)
        · rw [h]; exact objCond_warp0 hsz hths 5 (by decide)
        · rw [h]; exact objCond_warp0 hsz hths 6 (by decide)
        · rw [h]; exact objCond_warp0 hsz hths 7 (by decide)
        · rw [h]; exact objCond_warp0 hsz hths 8 (by decide)
        · rw [h]; exact objCond_warp0 hsz hths 9 (by decide)
        · rw [h]; exact objCond_warp0 hsz hths 10 (by decide)
        · rw [h]; exact objCond_warp0 hsz hths 11 (by decide)
        · rw [h]; exact objCond_warp01 hTrip hsz hths
        · rw [h]; exact objCond_warp11 hTrip hsz hths
        · rw [h]; exact objCond_warp2 hTrip hsz hths 4 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 hTrip hsz hths 5 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 hTrip hsz hths 6 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 hTrip hsz hths 7 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 hTrip hsz hths 8 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 hTrip hsz hths 9 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 hTrip hsz hths 10 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 hTrip hsz hths 11 (by decide) (by decide)
      · push Not at hmem
        exact objCond_unused hths o h2 h3 hmem

/-! ## 5. Param Extraction & Master Hopper DLF Theorems -/

theorem extract_param0 {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀) :
    ∃ z0 : ℤ, MemRead.load L.param 0 .w32 = some (.int z0) ∧ 0 ≤ z0 ∧ z0 < 2 ^ 32 := by
  have hPos := by
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec,
      CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_sm90.FlashAttentionBackwardSm90_spec,
      Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer, Spec.Lowering.lower] at hpre
    rcases hpre with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPos', _⟩
    exact hPos'
  have h_str : ((Spec.Layout.Expr.var "mQ.shape").get (.lit 0)).toString = "mQ.shape[0]" := rfl
  have h_val : binding "mQ.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_0" 0 (.int .w32 true)) := rfl
  have hPos0 := hPos ()
  have hcontra :
      (MemRead.load L.param 0 .w32).bind (Spec.Lowering.SrcType.decode (.int .w32 true)) = none → False := by
    intro hnone
    simp only [Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil,
      Spec.Layout.Expr.getElem_eq, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Lowering.absent_bool, Bool.false_eq_true, ↓reduceIte,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Nat.cast_zero,
      Spec.Lowering.eval, h_str, h_val, Option.isSome_some,
      Spec.Lowering.srcVar, Spec.Lowering.read_eq,
      kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0.params,
      List.find?, Frontend.Param.name, Frontend.Param.offset, String.reduceBEq,
      Int.reduceAdd, Int.reduceLT, Int.toNat_zero, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
      Spec.Lowering.SrcType.ptxWidth, hnone,
      Spec.Lowering.cmpOp, Spec.Lowering.intOp, Spec.Lowering.SrcValue.toInt, Spec.Lowering.SrcValue.toReal?,
      Spec.Lowering.srcValue_bool, Spec.Lowering.SrcValue.same_none] at hPos0
    cases hPos0
  cases hload : MemRead.load L.param 0 .w32 with
  | none => exact absurd (by rw [hload]; rfl) hcontra
  | some v =>
    cases v with
    | int z0 => exact ⟨z0, rfl, hL.2.2.2.2.2 0 .w32 z0 hload⟩
    | num _ _ => exact absurd (by rw [hload]; rfl) hcontra
    | pair _ _ => exact absurd (by rw [hload]; rfl) hcontra

theorem evalVal_t3_eq {env1 env2 : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (hp : env1 (.param 0 .w32) = env2 (.param 0 .w32)) :
    evalInt env1 M₀ t3 = evalInt env2 M₀ t3 := by
  have heq_app2 : ∀ (f : Fn2) (a b : SymTerm),
      (∀ u v, f.evalVal env1 M₀ u v = f.evalVal env2 M₀ u v) →
      SymTerm.evalVal env1 M₀ a = SymTerm.evalVal env2 M₀ a →
      SymTerm.evalVal env1 M₀ b = SymTerm.evalVal env2 M₀ b →
      SymTerm.evalVal env1 M₀ (.app2 f a b) = SymTerm.evalVal env2 M₀ (.app2 f a b) := by
    intro f a b hf ha hb; simp only [SymTerm.evalVal, ha, hb]
    cases SymTerm.evalVal env2 M₀ a with
    | none => rfl
    | some u =>
      cases SymTerm.evalVal env2 M₀ b with
      | none => rfl
      | some v => exact hf u v
  have heq_selp : ∀ (c a b : SymTerm),
      SymTerm.evalVal env1 M₀ c = SymTerm.evalVal env2 M₀ c →
      SymTerm.evalVal env1 M₀ a = SymTerm.evalVal env2 M₀ a →
      SymTerm.evalVal env1 M₀ b = SymTerm.evalVal env2 M₀ b →
      SymTerm.evalVal env1 M₀ (.app3 .selp c a b) = SymTerm.evalVal env2 M₀ (.app3 .selp c a b) := by
    intro c a b hc ha hb; simp only [SymTerm.evalVal, hc, ha, hb]
  have hpv : SymTerm.evalVal env1 M₀ (.var (.param 0 .w32)) = SymTerm.evalVal env2 M₀ (.var (.param 0 .w32)) := hp
  have ht0 : SymTerm.evalVal env1 M₀ t0 = SymTerm.evalVal env2 M₀ t0 :=
    heq_app2 _ _ _ (fun u v => by cases u <;> cases v <;> rfl) hpv rfl
  have ht1 : SymTerm.evalVal env1 M₀ t1 = SymTerm.evalVal env2 M₀ t1 :=
    heq_app2 _ _ _ (fun u v => by cases u <;> cases v <;> rfl)
      (heq_app2 _ _ _ (fun u v => by cases u <;> cases v <;> rfl) ht0 rfl)
      (heq_app2 _ _ _ (fun u v => by cases u <;> cases v <;> rfl) ht0 rfl)
  have ht2 : SymTerm.evalVal env1 M₀ t2 = SymTerm.evalVal env2 M₀ t2 :=
    heq_selp _ _ _
      (heq_app2 _ _ _ (fun u v => by cases u <;> cases v <;> rfl)
        (heq_app2 _ _ _ (fun u v => by cases u <;> cases v <;> rfl) hpv rfl)
        (heq_app2 _ _ _ (fun u v => by cases u <;> cases v <;> rfl) hpv (heq_app2 _ _ _ (fun u v => by cases u <;> cases v <;> rfl) ht1 rfl)))
      rfl rfl
  have ht3 : SymTerm.evalVal env1 M₀ t3 = SymTerm.evalVal env2 M₀ t3 :=
    heq_app2 _ _ _ (fun u v => by cases u <;> cases v <;> rfl) ht1 ht2
  simp only [evalInt, ht3]

end Helpers

/-- All six `SyncModel` conditions hold on `FlashAttentionBackwardSm90`'s concrete `syncModel`
and `syncPlan` across every valid Hopper CTA launch satisfying `SafeTmaLaunch`. -/
theorem dlf_six_conditions :
    summary.AllCtasConditionsHold (memSpec (𝕜 := ℝ)) params binding SafeTmaLaunch := by
  intro L M₀ sz s i cuts cid hSafe hL _ _ hpre _ _
  obtain ⟨z0, hload0, hz0_lo, hz0_hi⟩ := extract_param0 hL hpre
  have hp0 : ∀ t, cutThreadEnv cuts L cid t (.param 0 .w32) = some (.int z0) := fun t => by
    simp [cutThreadEnv, withCutVal, threadEnv, hload0]
  obtain ⟨z3, ht3_0, hz3_lo, hz3_hi, hz3_s_lo, hz3_s_hi⟩ :=
    eval_t3_bounded (hp0 0) hz0_lo hz0_hi
  have htrip0 := eval_trip_terms ht3_0 hz3_lo hz3_hi hz3_s_lo hz3_s_hi
  let M3 : ℤ := ({ basic := Basic.s, width := Width.w32 } : ITy).read z3
  let n : Nat := if M3 < 1 then 0 else M3.toNat
  have hn_hi : n ≤ 26843547 := by dsimp [n, M3]; split_ifs <;> omega
  have hTrip : TripVals (cutThreadEnv cuts L cid 0) M₀ n :=
    ⟨htrip0.2.2.2.2.1, htrip0.2.2.2.2.2.1, htrip0.2.2.2.2.2.2.1, htrip0.2.2.2.2.2.2.2.1,
     htrip0.2.2.2.2.2.2.2.2.1, htrip0.2.2.2.2.2.2.2.2.2.1, htrip0.2.2.2.2.2.2.2.2.2.2.1,
     htrip0.2.2.2.2.2.2.2.2.2.2.2⟩
  have ht_all : ∀ t,
      evalInt (cutThreadEnv cuts L cid t) M₀ t39 = some (if 1 ≤ n then 1 else 0) ∧
      evalInt (cutThreadEnv cuts L cid t) M₀ t4 = some (if 2 ≤ n then 1 else 0) ∧
      (1 ≤ n → evalInt (cutThreadEnv cuts L cid t) M₀ t42 = some (n : ℤ)) ∧
      (2 ≤ n → evalInt (cutThreadEnv cuts L cid t) M₀ t7 = some ((n - 1 : Nat) : ℤ)) := by
    intro t
    obtain ⟨z3', ht3', hz3'_lo, hz3'_hi, hz3'_s_lo, hz3'_s_hi⟩ :=
      eval_t3_bounded (hp0 t) hz0_lo hz0_hi
    have ht3_eq : evalInt (cutThreadEnv cuts L cid t) M₀ t3 = evalInt (cutThreadEnv cuts L cid 0) M₀ t3 :=
      evalVal_t3_eq (by rw [hp0 t, hp0 0])
    have hz3_eq : z3' = z3 := Option.some.inj (ht3'.symm.trans (ht3_eq.trans ht3_0))
    subst hz3_eq
    have htr := eval_trip_terms ht3' hz3_lo hz3_hi hz3_s_lo hz3_s_hi
    exact ⟨htr.1, htr.2.1, htr.2.2.1, htr.2.2.2.1⟩
  obtain ⟨hsz, hths⟩ := ths_spec hSafe hn_hi
    (fun t => (ht_all t).1) (fun t => (ht_all t).2.1)
    (fun t => (ht_all t).2.2.1) (fun t => (ht_all t).2.2.2)
  have hper := fun o => perObj_conditions hTrip hsz hths o
  exact ⟨SyncModel.exact_of_at (fun o => (hper o).1),
    fun o => (hper o).2.1,
    fun o => (hper o).2.2.1,
    fun o => (hper o).2.2.2,
    noCircularWait_of_ths hths,
    summary.wellNumbered_of_dynamicCopyWg rfl L cid M₀ cuts⟩

/-- Concrete kernel-instantiated Deadlock-Freedom & Termination theorem for Hopper
`FlashAttentionBackwardSm90` (`c5dd280e2d`): proves all six `SyncModel` conditions,
`DeadlockFree`, `Terminates`, and operational `SCTADeadlockFree` across all valid CTAs. -/
theorem dlf_all_ctas :
    summary.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding SafeTmaLaunch :=
  summary.allCtasDeadlockFree_of_conditions dlf_six_conditions

#print axioms dlf_six_conditions
#print axioms dlf_all_ctas

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_sm.c5dd280e2d.DLF

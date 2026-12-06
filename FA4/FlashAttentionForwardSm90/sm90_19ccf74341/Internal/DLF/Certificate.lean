import FA4.FlashAttentionForwardSm90.sm90_19ccf74341.Internal.DLF.Summary
import Spec.Lowering.LoweredSimp

/-! Standalone, `ProofCore`-only Deadlock-Freedom & Termination proof for FA-4
`FlashAttentionForwardSm90` (sm90, `19ccf74341`), instantiating its concrete
`summary.syncModel` and `summary.syncPlan` across all valid Hopper launches
(zero `Check`, zero `HB`, zero SMT, zero `sorryAx`, zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf DlfSummary
open kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm.«19ccf74341».DLF

/-- Host-built TMA descriptors matching the kernel's compiled box and element widths:
`mQ` (`param 128`, `64×128 bf16 = 16384 B`), `mK` (`param 256`, `64×128 bf16 = 16384 B`),
`mV` (`param 384`, `64×128 bf16 = 16384 B`). -/
def SafeTmaLaunch (L : Launch ℝ) (_M₀ : Mem ℝ) (_sz : (memSpec (𝕜 := ℝ)).Sizes) : Prop :=
  (∃ m, L.tmaps 128 = some m ∧ m.box.foldl (· * ·) 1 * m.elem.bytes = 16384) ∧
  (∃ m, L.tmaps 256 = some m ∧ m.box.foldl (· * ·) 1 * m.elem.bytes = 16384) ∧
  (∃ m, L.tmaps 384 = some m ∧ m.box.foldl (· * ·) 1 * m.elem.bytes = 16384)

/-! ## 1. Arithmetic & Term Evaluation Helpers -/

section Helpers


private theorem evalInt_const (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (z : ℤ) :
    evalInt env M₀ (.const z) = some z := rfl

private theorem evalInt_var_int {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : Var} {z : ℤ}
    (h : env v = some (.int z)) : evalInt env M₀ (.var v) = some z := by
  simp [evalInt, SymTerm.evalVal, h]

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

private theorem evalInt_iun {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {op : IUn} {ty : ITy}
    {a : SymTerm} {za z : ℤ} (ha : evalInt env M₀ a = some za)
    (h : (Fn1.iun op ty).eval za = some z) :
    evalInt env M₀ (.app1 (.iun op ty) a) = some z :=
  evalInt_app1 ha (by simp [Fn1.evalVal, Fn1.isData, h])

private theorem evalInt_cvt {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {s1 : Bool} {w1 : Width} {s2 : Bool} {w2 wr : Width}
    {a : SymTerm} {za z : ℤ} (ha : evalInt env M₀ a = some za)
    (h : (Fn1.cvt s1 w1 s2 w2 wr).eval za = some z) :
    evalInt env M₀ (.app1 (.cvt s1 w1 s2 w2 wr) a) = some z :=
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

private theorem evalInt_zadd {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zbin .add .int) a b) = some (za + zb) :=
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

private theorem nat_and_4294967168 (m : Nat) (hm : m < 2 ^ 31) :
    m &&& 4294967168 = (m / 128) * 128 := by
  have h1 : m &&& (2 ^ 32 - 128) = (m / 128) * 128 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 7
    · have h2 : (2 ^ 32 - 128 : Nat).testBit i = false := by interval_cases i <;> decide
      have h3 : ((m / 128) * 128).testBit i = false := by
        rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.mul_comm, Nat.testBit_two_pow_mul]
        simp [show ¬(7 ≤ i) by omega]
      rw [h2, h3, Bool.and_false]
    · by_cases hi32 : i < 32
      · have hi7 : 7 ≤ i := by omega
        have h2 : (2 ^ 32 - 128 : Nat).testBit i = true := by interval_cases i <;> decide
        rw [h2, Bool.and_true, show (128 : Nat) = 2 ^ 7 from rfl, Nat.mul_comm, Nat.testBit_two_pow_mul]
        simp only [hi7, decide_true, Bool.true_and, Nat.testBit_div_two_pow, show i - 7 + 7 = i by omega]
      · have hlt : ∀ a b : Nat, a < 2 ^ b → a.testBit b = false := by
          intro a b hab; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hab]; rfl
        have hm1 : m.testBit i = false := hlt m i (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
        have hmd : (m / 128) * 128 < 2 ^ 31 := by omega
        have hm2 : ((m / 128) * 128).testBit i = false := hlt _ i (lt_of_lt_of_le hmd (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hm1, hm2, Bool.false_and]
  exact h1

/-- All outer (non-loop-index) symbolic terms evaluated at `param 16 .w32 = z16` with `1 ≤ z16 < 2^31`,
where `n = ((z16 + 127) / 128).toNat` satisfies `1 ≤ n ≤ 16777216`. -/
structure OuterVals (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (n : Nat) : Prop where
  hn1   : 1 ≤ n
  hn_hi : n ≤ 16777216
  ht4   : evalInt env M₀ t4 = some (if 2 ≤ n then 1 else 0)
  ht7   : evalInt env M₀ t7 = some ((n - 1 : Nat) : ℤ)
  ht50  : evalInt env M₀ t50 = some (if (n - 1) % 2 = 0 then 1 else 0)
  ht53  : evalInt env M₀ t53 = some (if ((n - 1) % 4) / 2 = 0 then 1 else 0)
  ht54  : evalInt env M₀ t54 = some (if (n - 1) % 2 = 1 then 1 else 0)
  ht57  : evalInt env M₀ t57 = some ((6 * (n - 1) : Nat) : ℤ)
  ht61  : evalInt env M₀ t61 = some ((n / 2 : Nat) : ℤ)
  ht62  : evalInt env M₀ t62 = some (((n - 1) / 2 : Nat) : ℤ)
  ht69  : evalInt env M₀ t69 = some (if n % 2 = 0 then 1 else 0)
  ht70  : evalInt env M₀ t70 = some (if n = 1 then 1 else ((((n - 2) % 4) / 2 : Nat) : ℤ))
  ht71  : evalInt env M₀ t71 = some (if n % 2 = 1 then 1 else 0)
  ht75  : evalInt env M₀ t75 = some (if (n - 1) % 2 = 0 then 1 else 0)
  ht76  : evalInt env M₀ t76 = some ((((n - 1) % 4) / 2 : Nat) : ℤ)
  ht77  : evalInt env M₀ t77 = some (if (n - 1) % 2 = 1 then 1 else 0)
  ht79  : evalInt env M₀ t79 = some (if 2 ≤ n then 1 else 0)
  ht116 : evalInt env M₀ t116 = some (if (n - 1) % 2 = 0 then 1 else 0)
  ht117 : evalInt env M₀ t117 = some ((((n - 1) % 4) / 2 : Nat) : ℤ)
  ht118 : evalInt env M₀ t118 = some (if (n - 1) % 2 = 1 then 1 else 0)
  ht131 : evalInt env M₀ t131 = some ((n / 2 : Nat) : ℤ)
  ht132 : evalInt env M₀ t132 = some (((n - 1) / 2 : Nat) : ℤ)
  ht139 : evalInt env M₀ t139 = some ((n - 1 : Nat) : ℤ)
  ht140 : evalInt env M₀ t140 = some ((20 * n : Nat) : ℤ)
  ht141 : evalInt env M₀ t141 = some ((4 * n + 4 : Nat) : ℤ)

private theorem toSigned_w32_of_pos (z : ℤ) (h1 : 0 ≤ z) (h2 : z < 2 ^ 31) :
    toSigned Width.w32 z = z := by
  simp only [toSigned, Width.bits]; split_ifs <;> omega

private theorem toSigned_w64_of_nonneg (z : ℤ) (h1 : 0 ≤ z) (h2 : z < 2 ^ 63) :
    toSigned Width.w64 z = z := by
  simp only [toSigned, Width.bits]; split_ifs <;> omega

theorem eval_outerVals {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {z16 : ℤ}
    (hp16 : env (.param 16 .w32) = some (.int z16)) (hz_lo : 1 ≤ z16) (hz_hi : z16 < 2 ^ 31) :
    OuterVals env M₀ ((z16 + 127) / 128).toNat := by
  set n : Nat := ((z16 + 127) / 128).toNat
  have hn1 : 1 ≤ n := by omega
  have hn_hi : n ≤ 16777216 := by omega
  have hv16 : evalInt env M₀ (.var (.param 16 .w32)) = some z16 := evalInt_var_int hp16
  have hs32_z16 : toSigned Width.w32 z16 = z16 := toSigned_w32_of_pos z16 (by omega) hz_hi
  have hr16 : ({ basic := Basic.s, width := Width.w32 } : ITy).read z16 = z16 := by
    simp only [ITy.read, hs32_z16]; rfl
  have ht0 : evalInt env M₀ t0 = some z16 := by
    have hsh1 : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var (.param 16 .w32)) (.const 31)) = some 0 :=
      evalInt_shr hv16 (evalInt_const _ _ _) (by
        simp only [Fn2.eval, Width.bits, hr16, Option.some.injEq]
        have hq : z16 / (2 : ℤ) ^ min (Int.toNat 31) 32 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by norm_num; omega)
        rw [hq]; decide)
    have hsh2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var (.param 16 .w32)) (.const 31)) (.const 25)) = some 0 :=
      evalInt_shr hsh1 (evalInt_const _ _ _) (by decide)
    exact evalInt_ibin hv16 hsh2 (by
      simp only [Fn2.eval, IBin.eval, Width.bits, hr16, Option.map_some, Option.some.injEq]
      have h0 : ({ basic := Basic.s, width := Width.w32 } : ITy).read 0 = 0 := by decide
      rw [h0, add_zero, Int.emod_eq_of_lt (by omega) (by omega)])
  have ht1 : evalInt env M₀ t1 = some (if z16 % 128 ≠ 0 then 1 else 0) := by
    have hgt : evalInt env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) (.var (.param 16 .w32)) (.const 4294967295)) = some 1 :=
      evalInt_setp hv16 (evalInt_const _ _ _) (by
        have h4 : toSigned Width.w32 4294967295 = -1 := by decide
        simp only [Fn2.eval, Cmp.eval, hs32_z16, h4, ↓reduceIte, Option.some.injEq]
        have : z16 > -1 := by omega
        simp [this])
    have hand : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t0 (.const 4294967168)) = some ((z16 / 128) * 128) := by
      refine evalInt_ibin ht0 (evalInt_const _ _ _) ?_
      have hmask : z16.toNat &&& 4294967168 = (z16.toNat / 128) * 128 := nat_and_4294967168 z16.toNat (by omega)
      have hb1 : bitsOf Width.w32 z16 = z16.toNat := by
        simp only [bitsOf, Width.bits, Int.emod_eq_of_lt (by omega : 0 ≤ z16) (by omega : z16 < 2 ^ 32)]
      have hb2 : bitsOf Width.w32 4294967168 = 4294967168 := by decide
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte,
        hb1, hb2, hmask, Option.map_some, Option.some.injEq]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hne : evalInt env M₀ (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.param 16 .w32))
        (.app2 (.ibin .and ⟨.b, .w32⟩) t0 (.const 4294967168))) = some (if z16 % 128 ≠ 0 then 1 else 0) :=
      evalInt_setp hv16 hand (by
        simp only [Fn2.eval, Cmp.eval, show ¬(Basic.b = Basic.s) by decide, ↓reduceIte, Option.some.injEq]
        by_cases hm : z16 % 128 = 0
        · simp only [hm, not_true_eq_false, ↓reduceIte, show z16 / 128 * 128 = z16 by omega]; simp
        · simp [hm, show z16 ≠ z16 / 128 * 128 by omega])
    exact evalInt_pbin hgt hne (by
      simp only [Fn2.eval, Option.some.injEq]
      by_cases hm : z16 % 128 ≠ 0 <;> simp [hm])
  have ht2 : evalInt env M₀ t2 = some (n : ℤ) := by
    have hsh : evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) t0 (.const 7)) = some (z16 / 128) :=
      evalInt_shr ht0 (evalInt_const _ _ _) (by
        simp only [Fn2.eval, Width.bits, hr16, Option.some.injEq]
        have h7 : (2 : ℤ) ^ min (Int.toNat 7) 32 = 128 := by decide
        rw [h7, Int.emod_eq_of_lt (by omega) (by omega)])
    have hsel : evalInt env M₀ (.app3 .selp t1 (.const 1) (.const 0)) = some (if z16 % 128 ≠ 0 then 1 else 0) := by
      have h := evalInt_selp ht1 (evalInt_const env M₀ 1) (evalInt_const env M₀ 0)
      rw [h]; congr 1; split_ifs <;> omega
    exact evalInt_ibin hsh hsel (by
      have h1 : ({ basic := Basic.s, width := Width.w32 } : ITy).read (z16 / 128) = z16 / 128 := by
        simp only [ITy.read, ↓reduceIte, toSigned_w32_of_pos (z16 / 128) (by omega) (by omega)]
      have h2 : ({ basic := Basic.s, width := Width.w32 } : ITy).read (if z16 % 128 ≠ 0 then 1 else 0) =
          if z16 % 128 ≠ 0 then 1 else 0 := by split_ifs <;> decide
      simp only [Fn2.eval, IBin.eval, Width.bits, h1, h2, Option.map_some, Option.some.injEq]
      split_ifs with hm
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
  have hs32_n : toSigned Width.w32 (n : ℤ) = (n : ℤ) := toSigned_w32_of_pos (n : ℤ) (by omega) (by omega)
  have hr2 : ({ basic := Basic.s, width := Width.w32 } : ITy).read (n : ℤ) = (n : ℤ) := by
    simp only [ITy.read, ↓reduceIte, hs32_n]
  have ht3 : evalInt env M₀ t3 = some (if n < 2 then 1 else 0) :=
    evalInt_setp ht2 (evalInt_const _ _ _) (by
      have h2r : toSigned Width.w32 2 = 2 := by decide
      simp only [Fn2.eval, Cmp.eval, hs32_n, h2r, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]
      split_ifs <;> omega)
  have ht4 : evalInt env M₀ t4 = some (if 2 ≤ n then 1 else 0) := by
    unfold t4; rw [evalInt_pnot ht3]; congr 1; split_ifs <;> omega
  have ht5 : evalInt env M₀ t5 = some ((1 - (n : ℤ)) % 2 ^ 64) := by
    have hneg : evalInt env M₀ (.app1 (.iun .neg ⟨.s, .w32⟩) t2) = some ((-(n : ℤ)) % 2 ^ 32) :=
      evalInt_iun ht2 (by simp [Fn1.eval, Width.bits, hr2])
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app1 (.iun .neg ⟨.s, .w32⟩) t2) (.const 1)) =
        some ((1 - (n : ℤ)) % 2 ^ 32) :=
      evalInt_ibin hneg (evalInt_const _ _ _) (by
        have h1 : ({ basic := Basic.s, width := Width.w32 } : ITy).read ((-(n : ℤ)) % 2 ^ 32) = -(n : ℤ) :=
          s32_read_mod_eq (-(n : ℤ)) (by omega) (by omega)
        have h2 : ({ basic := Basic.s, width := Width.w32 } : ITy).read 1 = 1 := by decide
        simp only [Fn2.eval, IBin.eval, Width.bits, h1, h2, Option.map_some, Option.some.injEq]
        congr 1; ring)
    exact evalInt_cvt hadd (by
      have h1 : toSigned Width.w32 ((1 - (n : ℤ)) % 2 ^ 32) = 1 - (n : ℤ) := by
        simpa [ITy.read] using s32_read_mod_eq (1 - (n : ℤ)) (by omega) (by omega)
      simp only [Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte, Int.emod_emod, h1, Option.some.injEq])
  have hr5 : ({ basic := Basic.s, width := Width.w64 } : ITy).read ((1 - (n : ℤ)) % 2 ^ 64) = 1 - (n : ℤ) :=
    s64_read_mod_eq (1 - (n : ℤ)) (by omega) (by omega)
  have ht6 : evalInt env M₀ t6 = some (((n : ℤ) - 2) % 2 ^ 64) :=
    evalInt_ibin (evalInt_const _ _ _) ht5 (by
      have hm1 : ({ basic := Basic.s, width := Width.w64 } : ITy).read 18446744073709551615 = -1 := by decide
      simp only [Fn2.eval, IBin.eval, Width.bits, hm1, hr5, Option.map_some, Option.some.injEq]
      congr 1; ring)
  have hr6 : ({ basic := Basic.s, width := Width.w64 } : ITy).read (((n : ℤ) - 2) % 2 ^ 64) = (n : ℤ) - 2 :=
    s64_read_mod_eq ((n : ℤ) - 2) (by omega) (by omega)
  have ht7 : evalInt env M₀ t7 = some ((n - 1 : Nat) : ℤ) :=
    evalInt_ibin ht6 (evalInt_const _ _ _) (by
      have h1 : ({ basic := Basic.s, width := Width.w64 } : ITy).read 1 = 1 := by decide
      simp only [Fn2.eval, IBin.eval, Width.bits, hr6, h1, Option.map_some, Option.some.injEq]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
  have ht78 : evalInt env M₀ t78 = some (if n < 2 then 1 else 0) := by
    have hsub : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t2 (.const 4294967295)) = some ((n - 1 : Nat) : ℤ) :=
      evalInt_ibin ht2 (evalInt_const _ _ _) (by
        have hm1 : ({ basic := Basic.s, width := Width.w32 } : ITy).read 4294967295 = -1 := by decide
        simp only [Fn2.eval, IBin.eval, Width.bits, hr2, hm1, Option.map_some, Option.some.injEq]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
    exact evalInt_setp hsub (evalInt_const _ _ _) (by
      have h1 : toSigned Width.w32 1 = 1 := by decide
      have hr : toSigned Width.w32 ((n - 1 : Nat) : ℤ) = ((n - 1 : Nat) : ℤ) :=
        toSigned_w32_of_pos _ (by omega) (by omega)
      simp only [Fn2.eval, Cmp.eval, hr, h1, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]; split_ifs <;> omega)
  have ht79 : evalInt env M₀ t79 = some (if 2 ≤ n then 1 else 0) := by
    unfold t79; rw [evalInt_pnot ht78]; congr 1; split_ifs <;> omega
  have ht44 : evalInt env M₀ t44 = some ((((n - 1 : Nat) : ℤ) - 1) % 2 ^ 64) :=
    evalInt_ibin ht7 (evalInt_const _ _ _) (by
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, show ¬(Basic.b = Basic.s) by decide,
        ↓reduceIte, Option.map_some, Option.some.injEq])
  have h44_u32 : ({ basic := Basic.u, width := Width.w32 } : ITy).read ((((n - 1 : Nat) : ℤ) - 1) % 2 ^ 64) =
      if n = 1 then 18446744073709551615 else ((n - 2 : Nat) : ℤ) := by
    simp only [ITy.read, show ¬(Basic.u = Basic.s) by decide, ↓reduceIte]
    by_cases h1 : n = 1
    · simp only [h1, ↓reduceIte]; decide
    · simp only [h1, ↓reduceIte]; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have ht45 : evalInt env M₀ t45 = some (if n = 1 then 2 else (((n - 2) % 2 + 1 : Nat) : ℤ)) := by
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t44 (.const 2)) =
        some (if n = 1 then 1 else (((n - 2) % 2 : Nat) : ℤ)) :=
      evalInt_ibin ht44 (evalInt_const _ _ _) (by
        have h2 : ({ basic := Basic.u, width := Width.w32 } : ITy).read 2 = 2 := by decide
        simp only [Fn2.eval, IBin.eval, Width.bits, h44_u32, h2, Option.map_some, Option.some.injEq]
        by_cases h1 : n = 1
        · simp only [h1, ↓reduceIte]; decide
        · simp only [h1, ↓reduceIte, show ¬((2 : ℤ) = 0) by decide, show ¬(Basic.u = Basic.s) by decide,
            false_and, or_false, show ¬(IBin.rem = IBin.div) by decide, Option.map_some, Option.some.injEq]
          have he : (((n - 2 : Nat) : ℤ)).tmod 2 = ((n - 2) % 2 : Nat) := rfl
          rw [he, Int.emod_eq_of_lt (by omega) (by omega)])
    exact evalInt_ibin hrem (evalInt_const _ _ _) (by
      have h1 : ({ basic := Basic.s, width := Width.w32 } : ITy).read 1 = 1 := by decide
      by_cases h1n : n = 1
      · simp only [h1n, ↓reduceIte]; decide
      · simp only [h1n, ↓reduceIte]
        have hm : (n - 2) % 2 = 0 ∨ (n - 2) % 2 = 1 := by omega
        rcases hm with h | h <;> (rw [h]; decide))
  have ht46 : evalInt env M₀ t46 = some (if n = 1 ∨ (n - 2) % 2 = 1 then 1 else 0) :=
    evalInt_setp ht45 (evalInt_const _ _ _) (by
      by_cases h1 : n = 1
      · simp only [h1, ↓reduceIte, true_or]; decide
      · have hm : (n - 2) % 2 = 0 ∨ (n - 2) % 2 = 1 := by omega
        rcases hm with h | h <;> (simp only [h1, h, false_or, ↓reduceIte]; decide))
  have ht47 : evalInt env M₀ t47 = some (if n = 1 then 0 else (((n - 1) % 2 : Nat) : ℤ)) := by
    unfold t47; rw [evalInt_selp ht46 (evalInt_const _ _ _) ht45]; congr 1; split_ifs <;> omega
  have ht48 : evalInt env M₀ t48 = some (((n - 1) % 2 : Nat) : ℤ) := by
    unfold t48; rw [evalInt_selp ht3 (evalInt_const _ _ _) ht47]; congr 1; split_ifs <;> omega
  have ht49 : evalInt env M₀ t49 = some ((8 * ((n - 1) % 2) : Nat) : ℤ) :=
    evalInt_shl ht48 (evalInt_const _ _ _) (by
      have hm : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
      rcases hm with h | h <;> (rw [h]; decide))
  have ht50 : evalInt env M₀ t50 = some (if (n - 1) % 2 = 0 then 1 else 0) :=
    evalInt_setp ht49 (evalInt_const _ _ _) (by
      have hm : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht54 : evalInt env M₀ t54 = some (if (n - 1) % 2 = 1 then 1 else 0) :=
    evalInt_setp ht49 (evalInt_const _ _ _) (by
      have hm : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht51 : evalInt env M₀ t51 = some (if n = 1 then 1 else ((((n - 2) % 4) / 2 : Nat) : ℤ)) := by
    have hrem : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) t44 (.const 4)) =
        some (if n = 1 then 3 else (((n - 2) % 4 : Nat) : ℤ)) :=
      evalInt_ibin ht44 (evalInt_const _ _ _) (by
        have h4 : ({ basic := Basic.u, width := Width.w32 } : ITy).read 4 = 4 := by decide
        simp only [Fn2.eval, IBin.eval, Width.bits, h44_u32, h4, Option.map_some, Option.some.injEq]
        by_cases h1 : n = 1
        · simp only [h1, ↓reduceIte]; decide
        · simp only [h1, ↓reduceIte, show ¬((4 : ℤ) = 0) by decide, show ¬(Basic.u = Basic.s) by decide,
            false_and, or_false, show ¬(IBin.rem = IBin.div) by decide, Option.map_some, Option.some.injEq]
          have he : (((n - 2 : Nat) : ℤ)).tmod 4 = ((n - 2) % 4 : Nat) := rfl
          rw [he, Int.emod_eq_of_lt (by omega) (by omega)])
    have hdiv : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) (.app2 (.ibin .rem ⟨.u, .w32⟩) t44 (.const 4)) (.const 2)) =
        some (if n = 1 then 1 else ((((n - 2) % 4) / 2 : Nat) : ℤ)) :=
      evalInt_ibin hrem (evalInt_const _ _ _) (by
        by_cases h1 : n = 1
        · simp only [h1, ↓reduceIte]; decide
        · simp only [h1, ↓reduceIte]
          have hm : (n - 2) % 4 = 0 ∨ (n - 2) % 4 = 1 ∨ (n - 2) % 4 = 2 ∨ (n - 2) % 4 = 3 := by omega
          rcases hm with h | h | h | h <;> (rw [h]; decide))
    exact evalInt_ibin hdiv (evalInt_const _ _ _) (by
      by_cases h1 : n = 1
      · simp only [h1, ↓reduceIte]; decide
      · simp only [h1, ↓reduceIte]
        have hd : ((n - 2) % 4) / 2 = 0 ∨ ((n - 2) % 4) / 2 = 1 := by omega
        rcases hd with h | h <;> (rw [h]; decide))
  have ht52 : evalInt env M₀ t52 = some (if n = 1 ∨ (n - 2) % 2 = 1 then 1 else 0) := by
    unfold t52; rw [evalInt_selp ht46 (evalInt_const _ _ _) (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
  have ht53 : evalInt env M₀ t53 = some (if ((n - 1) % 4) / 2 = 0 then 1 else 0) := by
    have hx1 : evalInt env M₀ (.app2 (.ibin .xor ⟨.b, .w32⟩) (.const 1) t51) =
        some (if n = 1 then 0 else if ((n - 2) % 4) / 2 = 0 then 1 else 0) :=
      evalInt_ibin (evalInt_const _ _ _) ht51 (by
        by_cases h1 : n = 1
        · simp only [h1, ↓reduceIte]; decide
        · simp only [h1, ↓reduceIte]
          have hd : ((n - 2) % 4) / 2 = 0 ∨ ((n - 2) % 4) / 2 = 1 := by omega
          rcases hd with h | h <;> (simp only [h]; decide))
    have hx2 : evalInt env M₀ (.app2 (.ibin .xor ⟨.b, .w32⟩) (.app2 (.ibin .xor ⟨.b, .w32⟩) (.const 1) t51) t52) =
        some (if n = 1 then 1 else if ((n - 1) % 4) / 2 = 0 then 1 else 0) :=
      evalInt_ibin hx1 ht52 (by
        by_cases h1 : n = 1
        · simp only [h1, ↓reduceIte, true_or]; decide
        · have hm : (n - 2) % 4 = 0 ∨ (n - 2) % 4 = 1 ∨ (n - 2) % 4 = 2 ∨ (n - 2) % 4 = 3 := by omega
          rcases hm with h | h | h | h
          · have h' : (n - 1) % 4 = 1 := by omega
            have h2' : (n - 2) % 2 = 0 := by omega
            simp only [h1, h, h', h2', false_or]; decide
          · have h' : (n - 1) % 4 = 2 := by omega
            have h2' : (n - 2) % 2 = 1 := by omega
            simp only [h1, h, h', h2', false_or]; decide
          · have h' : (n - 1) % 4 = 3 := by omega
            have h2' : (n - 2) % 2 = 0 := by omega
            simp only [h1, h, h', h2', false_or]; decide
          · have h' : (n - 1) % 4 = 0 := by omega
            have h2' : (n - 2) % 2 = 1 := by omega
            simp only [h1, h, h', h2', false_or]; decide)
    unfold t53; rw [evalInt_selp ht3 (evalInt_const _ _ _) hx2]; congr 1; split_ifs <;> omega
  have ht55 : evalInt env M₀ t55 = some ((4 * (n - 1) : Nat) : ℤ) := by
    unfold t55; rw [evalInt_zadd (evalInt_zadd (evalInt_zadd ht7 ht7) ht7) ht7]; congr 1; omega
  have ht56 : evalInt env M₀ t56 = some ((6 * (n - 1) : Nat) : ℤ) := by
    unfold t56; rw [evalInt_zadd (evalInt_zadd ht55 ht7) ht7]; congr 1; omega
  have ht57 : evalInt env M₀ t57 = some ((6 * (n - 1) : Nat) : ℤ) := by
    unfold t57; rw [evalInt_selp ht4 ht56 (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
  have ht59 : evalInt env M₀ t59 = some (((n - 1) / 2 : Nat) : ℤ) := by
    unfold t59; rw [evalInt_zediv (by decide) ht7 (evalInt_const _ _ _)]; rfl
  have ht60 : evalInt env M₀ t60 = some ((n / 2 : Nat) : ℤ) := by
    have hmod : evalInt env M₀ (.app2 (.zbin .emod .int) t7 (.const 2)) = some (((n - 1) % 2 : Nat) : ℤ) := by
      rw [evalInt_zemod (by decide) ht7 (evalInt_const _ _ _)]; rfl
    have hlt : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w64⟩) (.const 0) (.app2 (.zbin .emod .int) t7 (.const 2))) =
        some (if (n - 1) % 2 = 1 then 1 else 0) :=
      evalInt_setp (evalInt_const _ _ _) hmod (by
        have hm : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
        rcases hm with h | h <;> (simp only [h]; decide))
    unfold t60; rw [evalInt_zadd ht59 hlt]; congr 1; split_ifs <;> omega
  have ht61 : evalInt env M₀ t61 = some ((n / 2 : Nat) : ℤ) := by
    unfold t61; rw [evalInt_selp ht4 ht60 (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
  have ht62 : evalInt env M₀ t62 = some (((n - 1) / 2 : Nat) : ℤ) := by
    unfold t62; rw [evalInt_selp ht4 ht59 (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
  have ht65 : evalInt env M₀ t65 = some (((n - 1) % 2 + 1 : Nat) : ℤ) :=
    evalInt_ibin ht48 (evalInt_const _ _ _) (by
      have hm : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
      rcases hm with h | h <;> (rw [h]; decide))
  have ht66 : evalInt env M₀ t66 = some (if n % 2 = 0 then 1 else 0) :=
    evalInt_setp ht65 (evalInt_const _ _ _) (by
      have hm : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
      rcases hm with h | h
      · have h2 : n % 2 = 1 := by omega
        simp only [h, h2]; decide
      · have h2 : n % 2 = 0 := by omega
        simp only [h, h2]; decide)
  have ht67 : evalInt env M₀ t67 = some ((n % 2 : Nat) : ℤ) := by
    unfold t67; rw [evalInt_selp ht66 (evalInt_const _ _ _) ht65]; congr 1; split_ifs <;> omega
  have ht68 : evalInt env M₀ t68 = some ((8 * (n % 2) : Nat) : ℤ) :=
    evalInt_shl ht67 (evalInt_const _ _ _) (by
      have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hm with h | h <;> (rw [h]; decide))
  have ht69 : evalInt env M₀ t69 = some (if n % 2 = 0 then 1 else 0) :=
    evalInt_setp ht68 (evalInt_const _ _ _) (by
      have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht71 : evalInt env M₀ t71 = some (if n % 2 = 1 then 1 else 0) :=
    evalInt_setp ht68 (evalInt_const _ _ _) (by
      have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht70 : evalInt env M₀ t70 = some (if n = 1 then 1 else ((((n - 2) % 4) / 2 : Nat) : ℤ)) := by
    have hs : evalInt env M₀ (.app3 .selp t66 (.const 1) (.const 0)) = some (if n % 2 = 0 then 1 else 0) := by
      rw [evalInt_selp ht66 (evalInt_const _ _ _) (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
    exact evalInt_ibin ht53 hs (by
      by_cases h1 : n = 1
      · simp only [h1, ↓reduceIte]; decide
      · have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hm with h | h | h | h
        · have h1' : (n - 1) % 4 = 3 := by omega
          have h2' : (n - 2) % 4 = 2 := by omega
          have he : n % 2 = 0 := by omega
          simp only [h1, h1', h2', he]; decide
        · have h1' : (n - 1) % 4 = 0 := by omega
          have h2' : (n - 2) % 4 = 3 := by omega
          have he : n % 2 = 1 := by omega
          simp only [h1, h1', h2', he]; decide
        · have h1' : (n - 1) % 4 = 1 := by omega
          have h2' : (n - 2) % 4 = 0 := by omega
          have he : n % 2 = 0 := by omega
          simp only [h1, h1', h2', he]; decide
        · have h1' : (n - 1) % 4 = 2 := by omega
          have h2' : (n - 2) % 4 = 1 := by omega
          have he : n % 2 = 1 := by omega
          simp only [h1, h1', h2', he]; decide)
  have ht72 : evalInt env M₀ t72 = some ((n % 2 + 1 : Nat) : ℤ) :=
    evalInt_ibin ht67 (evalInt_const _ _ _) (by
      have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hm with h | h <;> (rw [h]; decide))
  have ht73 : evalInt env M₀ t73 = some (if n % 2 = 1 then 1 else 0) :=
    evalInt_setp ht72 (evalInt_const _ _ _) (by
      have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht74 : evalInt env M₀ t74 = some ((8 * ((n - 1) % 2) : Nat) : ℤ) := by
    have hs : evalInt env M₀ (.app3 .selp t73 (.const 0) t72) = some (((n - 1) % 2 : Nat) : ℤ) := by
      rw [evalInt_selp ht73 (evalInt_const _ _ _) ht72]; congr 1; split_ifs <;> omega
    exact evalInt_shl hs (evalInt_const _ _ _) (by
      have hm : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
      rcases hm with h | h <;> (rw [h]; decide))
  have ht75 : evalInt env M₀ t75 = some (if (n - 1) % 2 = 0 then 1 else 0) :=
    evalInt_setp ht74 (evalInt_const _ _ _) (by
      have hm : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht77 : evalInt env M₀ t77 = some (if (n - 1) % 2 = 1 then 1 else 0) :=
    evalInt_setp ht74 (evalInt_const _ _ _) (by
      have hm : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht76 : evalInt env M₀ t76 = some ((((n - 1) % 4) / 2 : Nat) : ℤ) := by
    have hs : evalInt env M₀ (.app3 .selp t73 (.const 1) (.const 0)) = some (if n % 2 = 1 then 1 else 0) := by
      rw [evalInt_selp ht73 (evalInt_const _ _ _) (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
    exact evalInt_ibin ht70 hs (by
      by_cases h1 : n = 1
      · simp only [h1, ↓reduceIte]; decide
      · have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hm with h | h | h | h
        · have h1' : (n - 1) % 4 = 3 := by omega
          have h2' : (n - 2) % 4 = 2 := by omega
          have he : n % 2 = 0 := by omega
          simp only [h1, h1', h2', he]; decide
        · have h1' : (n - 1) % 4 = 0 := by omega
          have h2' : (n - 2) % 4 = 3 := by omega
          have he : n % 2 = 1 := by omega
          simp only [h1, h1', h2', he]; decide
        · have h1' : (n - 1) % 4 = 1 := by omega
          have h2' : (n - 2) % 4 = 0 := by omega
          have he : n % 2 = 0 := by omega
          simp only [h1, h1', h2', he]; decide
        · have h1' : (n - 1) % 4 = 2 := by omega
          have h2' : (n - 2) % 4 = 1 := by omega
          have he : n % 2 = 1 := by omega
          simp only [h1, h1', h2', he]; decide)
  have ht115 : evalInt env M₀ t115 = some ((8 * ((n - 1) % 2) : Nat) : ℤ) := by
    have hs : evalInt env M₀ (.app3 .selp t78 (.const 0) t47) = some (((n - 1) % 2 : Nat) : ℤ) := by
      rw [evalInt_selp ht78 (evalInt_const _ _ _) ht47]; congr 1; split_ifs <;> omega
    exact evalInt_shl hs (evalInt_const _ _ _) (by
      have hm : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
      rcases hm with h | h <;> (rw [h]; decide))
  have ht116 : evalInt env M₀ t116 = some (if (n - 1) % 2 = 0 then 1 else 0) :=
    evalInt_setp ht115 (evalInt_const _ _ _) (by
      have hm : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht118 : evalInt env M₀ t118 = some (if (n - 1) % 2 = 1 then 1 else 0) :=
    evalInt_setp ht115 (evalInt_const _ _ _) (by
      have hm : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht117 : evalInt env M₀ t117 = some ((((n - 1) % 4) / 2 : Nat) : ℤ) := by
    have hx : evalInt env M₀ (.app2 (.ibin .xor ⟨.b, .w32⟩) t51 t52) =
        some (if n = 1 then 0 else ((((n - 1) % 4) / 2 : Nat) : ℤ)) :=
      evalInt_ibin ht51 ht52 (by
        by_cases h1 : n = 1
        · simp only [h1, ↓reduceIte, true_or]; decide
        · have hm : (n - 2) % 4 = 0 ∨ (n - 2) % 4 = 1 ∨ (n - 2) % 4 = 2 ∨ (n - 2) % 4 = 3 := by omega
          rcases hm with h | h | h | h
          · have h' : (n - 1) % 4 = 1 := by omega
            have h2' : (n - 2) % 2 = 0 := by omega
            simp only [h1, h, h', h2', false_or]; decide
          · have h' : (n - 1) % 4 = 2 := by omega
            have h2' : (n - 2) % 2 = 1 := by omega
            simp only [h1, h, h', h2', false_or]; decide
          · have h' : (n - 1) % 4 = 3 := by omega
            have h2' : (n - 2) % 2 = 0 := by omega
            simp only [h1, h, h', h2', false_or]; decide
          · have h' : (n - 1) % 4 = 0 := by omega
            have h2' : (n - 2) % 2 = 1 := by omega
            simp only [h1, h, h', h2', false_or]; decide)
    unfold t117; rw [evalInt_selp ht78 (evalInt_const _ _ _) hx]; congr 1; split_ifs <;> omega
  have ht119 : evalInt env M₀ t119 = some ((14 * (n - 1) : Nat) : ℤ) := by
    unfold t119; rw [evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd ht56 ht7) ht7) ht7) ht7) ht7) ht7) ht7) ht7]; congr 1; omega
  have ht120 : evalInt env M₀ t120 = some ((20 * (n - 1) : Nat) : ℤ) := by
    have hsum : evalInt env M₀ (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) t119 t7) t7) t7) t7) t7) t7) = some ((20 * (n - 1) : Nat) : ℤ) := by
      rw [evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd (evalInt_zadd ht119 ht7) ht7) ht7) ht7) ht7) ht7]; congr 1; omega
    unfold t120; rw [evalInt_selp ht79 hsum (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
  have ht131 : evalInt env M₀ t131 = some ((n / 2 : Nat) : ℤ) := by
    unfold t131; rw [evalInt_selp ht79 ht60 (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
  have ht132 : evalInt env M₀ t132 = some (((n - 1) / 2 : Nat) : ℤ) := by
    unfold t132; rw [evalInt_selp ht79 ht59 (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
  have ht133 : evalInt env M₀ t133 = some ((4 * (n - 1) : Nat) : ℤ) := by
    unfold t133; rw [evalInt_selp ht79 ht55 (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
  have ht139 : evalInt env M₀ t139 = some ((n - 1 : Nat) : ℤ) := by
    unfold t139; rw [evalInt_selp ht79 ht7 (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
  have ht140 : evalInt env M₀ t140 = some ((20 * n : Nat) : ℤ) := by
    unfold t140; rw [evalInt_zadd ht120 (evalInt_const _ _ _)]; congr 1; omega
  have ht141 : evalInt env M₀ t141 = some ((4 * n + 4 : Nat) : ℤ) := by
    unfold t141; rw [evalInt_zadd ht133 (evalInt_const _ _ _)]; congr 1; omega
  exact
    ⟨hn1, hn_hi, ht4, ht7, ht50, ht53, ht54, ht57, ht61, ht62,
      ht69, ht70, ht71, ht75, ht76, ht77, ht79, ht116, ht117, ht118,
      ht131, ht132, ht139, ht140, ht141⟩

/-- All loop-body symbolic terms evaluated at `param 16 .w32 = z16`, `iter 0 = k` (`k < n - 1`). -/
structure LoopVals (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (n k : Nat) : Prop where
  ht14  : evalInt env M₀ t14 = some (if k % 2 = 1 then 1 else 0)
  ht15  : evalInt env M₀ t15 = some (((k % 4) / 2 : Nat) : ℤ)
  ht16  : evalInt env M₀ t16 = some (if (k % 4) / 2 = 0 then 1 else 0)
  ht18  : evalInt env M₀ t18 = some (if ((k + 1) % 4) / 2 = 0 then 1 else 0)
  ht19  : evalInt env M₀ t19 = some (if k % 2 = 0 then 1 else 0)
  ht21_16 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t21 (.const 16)) = some (if k % 2 = 1 then 1 else 0)
  ht21_24 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t21 (.const 24)) = some (if k % 2 = 0 then 1 else 0)
  ht22  : evalInt env M₀ t22 = some ((k / 2 : Nat) : ℤ)
  ht23  : evalInt env M₀ t23 = some ((k / 2 + 1 : Nat) : ℤ)
  ht24  : evalInt env M₀ t24 = some (((k + 1) / 2 : Nat) : ℤ)
  ht30  : evalInt env M₀ t30 = some (if k % 2 = 1 then 1 else 0)
  ht31  : evalInt env M₀ t31 = some (if k % 2 = 0 then 1 else 0)
  ht35  : evalInt env M₀ t35 = some (if k % 2 = 0 then 1 else 0)
  ht36  : evalInt env M₀ t36 = some (if k % 2 = 1 then 1 else 0)
  ht38_48 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t38 (.const 48)) = some (if k % 2 = 0 then 1 else 0)
  ht38_56 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t38 (.const 56)) = some (if k % 2 = 1 then 1 else 0)
  ht41  : evalInt env M₀ t41 = some (if k % 2 = 0 then 1 else 0)
  ht42  : evalInt env M₀ t42 = some (if k % 2 = 1 then 1 else 0)
  ht80  : evalInt env M₀ t80 = some ((((k + 1) % 4) / 2 : Nat) : ℤ)
  ht105 : evalInt env M₀ t105 = some (if k % 2 = 1 then 1 else 0)
  ht106 : evalInt env M₀ t106 = some (if k % 2 = 0 then 1 else 0)
  ht113 : evalInt env M₀ t113 = some (if k % 2 = 0 then 1 else 0)
  ht114 : evalInt env M₀ t114 = some (if k % 2 = 1 then 1 else 0)
  ht138 : evalInt env M₀ t138 = some ((k + 1 : Nat) : ℤ)

theorem eval_loopVals {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {n k : Nat}
    (ho : OuterVals env M₀ n) (hk_var : env (.iter 0) = some (.int (k : ℤ))) (hkn : k < n - 1) :
    LoopVals env M₀ n k := by
  have hvk : evalInt env M₀ (.var (.iter 0)) = some (k : ℤ) := evalInt_var_int hk_var
  have hk_hi : k < 16777216 := by have := ho.hn_hi; omega
  have ht9 : evalInt env M₀ t9 = some ((k % 2 : Nat) : ℤ) := by
    have h1 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.var (.iter 0)) (.const 2)) = some ((k % 2 : Nat) : ℤ) :=
      evalInt_ibin hvk (evalInt_const _ _ _) (by
        have h2 : ({ basic := Basic.u, width := Width.w32 } : ITy).read 2 = 2 := by decide
        have hk : ({ basic := Basic.u, width := Width.w32 } : ITy).read (k : ℤ) = (k : ℤ) := by
          simp [ITy.read]
        simp only [Fn2.eval, IBin.eval, Width.bits, hk, h2, show ¬((2 : ℤ) = 0) by decide,
          show ¬(Basic.u = Basic.s) by decide, false_and, or_false, show ¬(IBin.rem = IBin.div) by decide,
          ↓reduceIte, Option.map_some, Option.some.injEq]
        have he : (k : ℤ).tmod 2 = ((k % 2 : Nat) : ℤ) := rfl
        rw [he, Int.emod_eq_of_lt (by omega) (by omega)])
    exact evalInt_ibin h1 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (rw [h]; decide))
  have ht10 : evalInt env M₀ t10 = some ((k % 2 + 1 : Nat) : ℤ) :=
    evalInt_ibin ht9 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (rw [h]; decide))
  have ht11 : evalInt env M₀ t11 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht10 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht12 : evalInt env M₀ t12 = some (if k % 2 = 0 then 8 else 0) := by
    have hs : evalInt env M₀ (.app3 .selp t11 (.const 0) t10) = some (if k % 2 = 0 then 1 else 0) := by
      rw [evalInt_selp ht11 (evalInt_const _ _ _) ht10]; congr 1; split_ifs <;> omega
    exact evalInt_shl hs (evalInt_const _ _ _) (by split_ifs <;> decide)
  have ht13 : evalInt env M₀ t13 = some (if k % 2 = 0 then 40 else 32) :=
    evalInt_ibin ht12 (evalInt_const _ _ _) (by split_ifs <;> decide)
  have ht14 : evalInt env M₀ t14 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht13 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht19 : evalInt env M₀ t19 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht13 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht15 : evalInt env M₀ t15 = some (((k % 4) / 2 : Nat) : ℤ) := by
    have hr1 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.var (.iter 0)) (.const 4)) = some ((k % 4 : Nat) : ℤ) :=
      evalInt_ibin hvk (evalInt_const _ _ _) (by
        have h4 : ({ basic := Basic.u, width := Width.w32 } : ITy).read 4 = 4 := by decide
        have hk : ({ basic := Basic.u, width := Width.w32 } : ITy).read (k : ℤ) = (k : ℤ) := by simp [ITy.read]
        simp only [Fn2.eval, IBin.eval, Width.bits, hk, h4, show ¬((4 : ℤ) = 0) by decide,
          show ¬(Basic.u = Basic.s) by decide, false_and, or_false, show ¬(IBin.rem = IBin.div) by decide,
          ↓reduceIte, Option.map_some, Option.some.injEq]
        have he : (k : ℤ).tmod 4 = ((k % 4 : Nat) : ℤ) := rfl
        rw [he, Int.emod_eq_of_lt (by omega) (by omega)])
    have hr2 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.app2 (.ibin .rem ⟨.u, .w32⟩) (.var (.iter 0)) (.const 4)) (.const 4)) = some ((k % 4 : Nat) : ℤ) :=
      evalInt_ibin hr1 (evalInt_const _ _ _) (by
        have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hm with h | h | h | h <;> (rw [h]; decide))
    have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) (.app2 (.ibin .rem ⟨.u, .w32⟩) (.app2 (.ibin .rem ⟨.u, .w32⟩) (.var (.iter 0)) (.const 4)) (.const 4)) (.const 2)) = some (((k % 4) / 2 : Nat) : ℤ) :=
      evalInt_ibin hr2 (evalInt_const _ _ _) (by
        have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hm with h | h | h | h <;> (rw [h]; decide))
    exact evalInt_ibin hd (evalInt_const _ _ _) (by
      have hm : (k % 4) / 2 = 0 ∨ (k % 4) / 2 = 1 := by omega
      rcases hm with h | h <;> (rw [h]; decide))
  have ht16 : evalInt env M₀ t16 = some (if (k % 4) / 2 = 0 then 1 else 0) :=
    evalInt_ibin (evalInt_const _ _ _) ht15 (by
      have hm : (k % 4) / 2 = 0 ∨ (k % 4) / 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht17 : evalInt env M₀ t17 = some (if k % 2 = 1 then 1 else 0) := by
    unfold t17; rw [evalInt_selp ht11 (evalInt_const _ _ _) (evalInt_const _ _ _)]; congr 1; split_ifs <;> omega
  have ht18 : evalInt env M₀ t18 = some (if ((k + 1) % 4) / 2 = 0 then 1 else 0) :=
    evalInt_ibin ht16 ht17 (by
      have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hm with h | h | h | h
      · have h1 : (k + 1) % 4 = 1 := by omega
        have h2 : k % 2 = 0 := by omega
        simp only [h, h1, h2]; decide
      · have h1 : (k + 1) % 4 = 2 := by omega
        have h2 : k % 2 = 1 := by omega
        simp only [h, h1, h2]; decide
      · have h1 : (k + 1) % 4 = 3 := by omega
        have h2 : k % 2 = 0 := by omega
        simp only [h, h1, h2]; decide
      · have h1 : (k + 1) % 4 = 0 := by omega
        have h2 : k % 2 = 1 := by omega
        simp only [h, h1, h2]; decide)
  have ht80 : evalInt env M₀ t80 = some ((((k + 1) % 4) / 2 : Nat) : ℤ) :=
    evalInt_ibin ht15 ht17 (by
      have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hm with h | h | h | h
      · have h1 : (k + 1) % 4 = 1 := by omega
        have h2 : k % 2 = 0 := by omega
        simp only [h, h1, h2]; decide
      · have h1 : (k + 1) % 4 = 2 := by omega
        have h2 : k % 2 = 1 := by omega
        simp only [h, h1, h2]; decide
      · have h1 : (k + 1) % 4 = 3 := by omega
        have h2 : k % 2 = 0 := by omega
        simp only [h, h1, h2]; decide
      · have h1 : (k + 1) % 4 = 0 := by omega
        have h2 : k % 2 = 1 := by omega
        simp only [h, h1, h2]; decide)
  have ht21 : evalInt env M₀ t21 = some (if k % 2 = 0 then 24 else 16) :=
    evalInt_ibin ht12 (evalInt_const _ _ _) (by split_ifs <;> decide)
  have ht21_16 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t21 (.const 16)) = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht21 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht21_24 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t21 (.const 24)) = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht21 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht22 : evalInt env M₀ t22 = some ((k / 2 : Nat) : ℤ) := by
    unfold t22; rw [evalInt_zediv (by decide) hvk (evalInt_const _ _ _)]; rfl
  have ht23 : evalInt env M₀ t23 = some ((k / 2 + 1 : Nat) : ℤ) := by
    unfold t23; rw [evalInt_zadd ht22 (evalInt_const _ _ _)]; rfl
  have ht24 : evalInt env M₀ t24 = some (((k + 1) / 2 : Nat) : ℤ) := by
    have hmod : evalInt env M₀ (.app2 (.zbin .emod .int) (.var (.iter 0)) (.const 2)) = some ((k % 2 : Nat) : ℤ) := by
      rw [evalInt_zemod (by decide) hvk (evalInt_const _ _ _)]; rfl
    have hlt : evalInt env M₀ (.app2 (.setp .lt ⟨.s, .w64⟩) (.const 0) (.app2 (.zbin .emod .int) (.var (.iter 0)) (.const 2))) =
        some (if k % 2 = 1 then 1 else 0) :=
      evalInt_setp (evalInt_const _ _ _) hmod (by
        have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hm with h | h <;> (simp only [h]; decide))
    unfold t24; rw [evalInt_zadd ht22 hlt]; congr 1; split_ifs <;> omega
  have ht29 : evalInt env M₀ t29 = some (if k % 2 = 0 then 24 else 16) :=
    evalInt_ibin ht12 (evalInt_const _ _ _) (by split_ifs <;> decide)
  have ht30 : evalInt env M₀ t30 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht29 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht31 : evalInt env M₀ t31 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht29 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht33 : evalInt env M₀ t33 = some ((8 * (k % 2) : Nat) : ℤ) :=
    evalInt_shl ht9 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (rw [h]; decide))
  have ht34 : evalInt env M₀ t34 = some (if k % 2 = 0 then 64 else 72) :=
    evalInt_ibin ht33 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht35 : evalInt env M₀ t35 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht34 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht36 : evalInt env M₀ t36 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht34 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht38 : evalInt env M₀ t38 = some (if k % 2 = 0 then 48 else 56) :=
    evalInt_ibin ht33 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht38_48 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t38 (.const 48)) = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht38 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht38_56 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t38 (.const 56)) = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht38 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht40 : evalInt env M₀ t40 = some (if k % 2 = 0 then 48 else 56) :=
    evalInt_ibin ht33 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht41 : evalInt env M₀ t41 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht40 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht42 : evalInt env M₀ t42 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht40 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht104 : evalInt env M₀ t104 = some (if k % 2 = 0 then 40 else 32) :=
    evalInt_ibin ht12 (evalInt_const _ _ _) (by split_ifs <;> decide)
  have ht105 : evalInt env M₀ t105 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht104 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht106 : evalInt env M₀ t106 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht104 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht112 : evalInt env M₀ t112 = some (if k % 2 = 0 then 64 else 72) :=
    evalInt_ibin ht33 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht113 : evalInt env M₀ t113 = some (if k % 2 = 0 then 1 else 0) :=
    evalInt_setp ht112 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht114 : evalInt env M₀ t114 = some (if k % 2 = 1 then 1 else 0) :=
    evalInt_setp ht112 (evalInt_const _ _ _) (by
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hm with h | h <;> (simp only [h]; decide))
  have ht138 : evalInt env M₀ t138 = some ((k + 1 : Nat) : ℤ) := by
    unfold t138; rw [evalInt_zadd hvk (evalInt_const _ _ _)]; rfl
  exact
    ⟨ht14, ht15, ht16, ht18, ht19, ht21_16, ht21_24, ht22, ht23, ht24,
      ht30, ht31, ht35, ht36, ht38_48, ht38_56, ht41, ht42, ht80,
      ht105, ht106, ht113, ht114, ht138⟩

/-! ## 2. Ranked Thread Model & Global Acyclicity (`NoCircularWait`) -/

abbrev RankedAct := SyncAct × ℤ × Nat

def stripRank (xs : List RankedAct) : List (SyncAct × ℤ) :=
  xs.map fun p => (p.1, p.2.1)

def symPair (o : Nat) (r : ℤ) (mid : Nat) : List RankedAct :=
  [(.contrib o 1, r, mid - 2), (.waitRound o, r, mid + 2)]

def optL (b : Bool) (xs : List RankedAct) : List RankedAct :=
  if b then xs else []

def numCopies (n : Nat) : Nat := 4 * n + 2

def lBase (k : Nat) : Nat := 2000 + 2000 * k
def eBase (n : Nat) : Nat := 2000 * n
def wgOff (wg : Nat) : Nat := if wg = 1 then 300 else 1100

def commonPrefix (w : Nat) : List RankedAct :=
  symPair (warpObjId w 0) 0 100 ++
  symPair (warpObjId w 0) 1 120 ++
  symPair (warpObjId w 0) 2 140

def prodPrologue (isLead : Bool) : List RankedAct :=
  List.flatten [
    commonPrefix 0,
    symPair (warpObjId 0 1) 0 200,
    symPair (warpObjId 0 1) 1 220,
    symPair (warpObjId 0 1) 2 240,
    symPair (warpObjId 0 1) 3 260,
    symPair (warpObjId 0 1) 4 280,
    symPair (warpObjId 0 1) 5 300,
    symPair (barObjId 0) 0 500,
    [(.waitParity (mbarObjId 32) 1, -1, 1010)],
    symPair (warpObjId 0 1) 6 1020,
    optL isLead [(.contrib (mbarObjId 16) 1, 0, 1030)],
    symPair (warpObjId 0 1) 7 1040,
    optL isLead [(.contrib (copyObjId (Nat.pair 0 0)) 1, 0, 1050)],
    symPair (warpObjId 0 1) 8 1070,
    optL isLead [(.contrib (copyObjId (Nat.pair 0 1)) 1, 0, 1080)],
    [(.waitParity (mbarObjId 8) 1, -1, 1110)],
    symPair (warpObjId 0 1) 9 1120,
    optL isLead [(.contrib (mbarObjId 0) 1, 0, 1130)],
    symPair (warpObjId 0 1) 10 1140,
    optL isLead [(.contrib (copyObjId (Nat.pair 0 2)) 1, 0, 1150)],
    symPair (warpObjId 0 1) 11 1170,
    optL isLead [(.contrib (copyObjId (Nat.pair 0 3)) 1, 0, 1180)]
  ]

def prodIter (isLead : Bool) (k : Nat) : List RankedAct :=
  let B := lBase k
  let mbKE := if k % 2 = 0 then 40 else 32
  let mbKF := if k % 2 = 0 then 24 else 16
  let rKE : ℤ := if k % 2 = 0 then (k / 2 : ℤ) - 1 else (k / 2 : ℤ)
  let rKF : ℤ := ((k + 1) / 2 : ℤ)
  let pKE : Nat := if ((k + 1) % 4) / 2 = 0 then 1 else 0
  let mbVE := if k % 2 = 0 then 64 else 72
  let mbVF := if k % 2 = 0 then 48 else 56
  let rVE : ℤ := (k / 2 : ℤ) - 1
  let rVF : ℤ := (k / 2 : ℤ)
  let pVE : Nat := if (k % 4) / 2 = 0 then 1 else 0
  List.flatten [
    [(.waitParity (mbarObjId mbKE) pKE, rKE, B + 10)],
    symPair (warpObjId 0 1) (6 * k + 12 : Nat) (B + 20),
    optL isLead [(.contrib (mbarObjId mbKF) 1, rKF, B + 30)],
    symPair (warpObjId 0 1) (6 * k + 13 : Nat) (B + 40),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 (4 + 4 * k))) 1, 0, B + 50)],
    symPair (warpObjId 0 1) (6 * k + 14 : Nat) (B + 70),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 (4 + 4 * k + 1))) 1, 0, B + 80)],
    [(.waitParity (mbarObjId mbVE) pVE, rVE, B + 110)],
    symPair (warpObjId 0 1) (6 * k + 15 : Nat) (B + 120),
    optL isLead [(.contrib (mbarObjId mbVF) 1, rVF, B + 130)],
    symPair (warpObjId 0 1) (6 * k + 16 : Nat) (B + 140),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 (4 + 4 * k + 2))) 1, 0, B + 150)],
    symPair (warpObjId 0 1) (6 * k + 17 : Nat) (B + 170),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 (4 + 4 * k + 3))) 1, 0, B + 180)]
  ]

def prodEpilogue (isLead : Bool) (n : Nat) : List RankedAct :=
  let E := eBase n
  let mbVE := if (n - 1) % 2 = 0 then 64 else 72
  let mbVF := if (n - 1) % 2 = 0 then 48 else 56
  let rVE : ℤ := ((n - 1) / 2 : ℤ) - 1
  let rVF : ℤ := ((n - 1) / 2 : ℤ)
  let pVE : Nat := if ((n - 1) % 4) / 2 = 0 then 1 else 0
  let mbD1 := if n % 2 = 0 then 64 else 72
  let rD1 : ℤ := if n = 1 then -1 else ((n - 2) / 2 : ℤ)
  let pD1 : Nat := if n = 1 then 1 else ((n - 2) % 4) / 2
  let mbD2 := if (n - 1) % 2 = 0 then 64 else 72
  let rD2 : ℤ := ((n - 1) / 2 : ℤ)
  let pD2 : Nat := ((n - 1) % 4) / 2
  List.flatten [
    [(.waitParity (mbarObjId mbVE) pVE, rVE, E + 10)],
    symPair (warpObjId 0 1) (6 * (n - 1) + 12 : Nat) (E + 20),
    optL isLead [(.contrib (mbarObjId mbVF) 1, rVF, E + 30)],
    symPair (warpObjId 0 1) (6 * (n - 1) + 13 : Nat) (E + 40),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 (4 * n))) 1, 0, E + 50)],
    symPair (warpObjId 0 1) (6 * (n - 1) + 14 : Nat) (E + 70),
    optL isLead [(.contrib (copyObjId (Nat.pair 0 (4 * n + 1))) 1, 0, E + 80)],
    [(.waitParity (mbarObjId mbD1) pD1, rD1, E + 700)],
    [(.waitParity (mbarObjId mbD2) pD2, rD2, E + 710)]
  ]

def prodProg (isLead : Bool) (n : Nat) : List RankedAct :=
  prodPrologue isLead ++
  ((List.range (n - 1)).flatMap (prodIter isLead)) ++
  prodEpilogue isLead n

def idleProg (w : Nat) : List RankedAct :=
  commonPrefix w ++ symPair (barObjId 0) 0 500

def wgBatch8 (w wg : Nat) (rk0 wOff gOff : Nat) : List RankedAct :=
  (List.range 8).flatMap fun j =>
    symPair (warpObjId w 2) (wOff + j : Nat) (rk0 + 20 * j) ++
    [(.contrib (wgObjId wg (gOff + j)) 1, 0, rk0 + 20 * j + 10)]

def consPrologue (w wg : Nat) (isLead : Bool) : List RankedAct :=
  List.flatten [
    commonPrefix w,
    symPair (barObjId 0) 0 500,
    symPair (warpObjId w 0) 3 540,
    optL (wg == 1) [(.contrib (barObjId 2) 1, 0, 560)],
    [(.waitParity (mbarObjId 0) 0, 0, 1210)],
    [(.waitParity (mbarObjId 16) 0, 0, 1220)],
    wgBatch8 w wg 1240 0 0,
    symPair (warpObjId w 2) 8 1400,
    [(.waitParity (wgObjId wg 7) 0, 0, 1410)],
    symPair (warpObjId w 2) 9 1430,
    optL isLead [(.contrib (mbarObjId 32) 1, 0, 1450)],
    symPair (warpObjId w 3) 0 1500,
    symPair (warpObjId w 3) 1 1520,
    symPair (warpObjId w 3) 2 1540,
    symPair (warpObjId w 3) 3 1560
  ]

def consIter (w wg : Nat) (isLead : Bool) (k : Nat) : List RankedAct :=
  let B := lBase k + wgOff wg
  let mbKF := if k % 2 = 0 then 24 else 16
  let mbKE := if k % 2 = 0 then 40 else 32
  let rK : ℤ := ((k + 1) / 2 : ℤ)
  let pK : Nat := ((k + 1) % 4) / 2
  let mbVF := if k % 2 = 0 then 48 else 56
  let mbVE := if k % 2 = 0 then 64 else 72
  let rV : ℤ := (k / 2 : ℤ)
  let pV : Nat := (k % 4) / 2
  let barWaitId := if wg = 1 then 2 else 3
  let barArrId := if wg = 1 then 3 else 2
  let barArrR : ℤ := if wg = 1 then (k : ℤ) else ((k + 1 : Nat) : ℤ)
  List.flatten [
    [(.waitParity (mbarObjId mbKF) pK, rK, B + 10)],
    symPair (barObjId barWaitId) (k : ℤ) (B + 30),
    wgBatch8 w wg (B + 50) (20 * k + 10) (8 + 16 * k),
    symPair (warpObjId w 2) (20 * k + 18 : Nat) (B + 220),
    [(.waitParity (mbarObjId mbVF) pV, rV, B + 240)],
    wgBatch8 w wg (B + 260) (20 * k + 19) (8 + 16 * k + 8),
    symPair (warpObjId w 2) (20 * k + 27 : Nat) (B + 425),
    [(.contrib (barObjId barArrId) 1, barArrR, B + 440)],
    [(.waitParity (wgObjId wg (8 + 16 * k + 7)) 0, 0, B + 450)],
    symPair (warpObjId w 2) (20 * k + 28 : Nat) (B + 470),
    optL isLead [(.contrib (mbarObjId mbKE) 1, rK, B + 490)],
    symPair (warpObjId w 3) (4 * k + 4 : Nat) (B + 520),
    symPair (warpObjId w 3) (4 * k + 5 : Nat) (B + 540),
    symPair (warpObjId w 3) (4 * k + 6 : Nat) (B + 560),
    symPair (warpObjId w 3) (4 * k + 7 : Nat) (B + 580),
    [(.waitParity (wgObjId wg (8 + 16 * k + 15)) 0, 0, B + 600)],
    symPair (warpObjId w 2) (20 * k + 29 : Nat) (B + 620),
    optL isLead [(.contrib (mbarObjId mbVE) 1, rV, B + 640)]
  ]

def consEpilogue (w wg : Nat) (isLead isW4 : Bool) (n : Nat) : List RankedAct :=
  let E := eBase n
  let mbVF := if (n - 1) % 2 = 0 then 48 else 56
  let mbVE := if (n - 1) % 2 = 0 then 64 else 72
  let rV : ℤ := ((n - 1) / 2 : ℤ)
  let pV : Nat := ((n - 1) % 4) / 2
  List.flatten [
    optL isLead [(.contrib (mbarObjId 8) 1, 0, E + 210)],
    [(.waitParity (mbarObjId mbVF) pV, rV, E + 230)],
    wgBatch8 w wg (E + 250) (20 * (n - 1) + 10) (8 + 16 * (n - 1)),
    symPair (warpObjId w 2) (20 * (n - 1) + 18 : Nat) (E + 420),
    [(.waitParity (wgObjId wg (8 + 16 * (n - 1) + 7)) 0, 0, E + 430)],
    symPair (warpObjId w 2) (20 * (n - 1) + 19 : Nat) (E + 450),
    optL isLead [(.contrib (mbarObjId mbVE) 1, rV, E + 470)],
    symPair (warpObjId w 3) (4 * (n - 1) + 4 : Nat) (E + 500),
    symPair (warpObjId w 3) (4 * (n - 1) + 5 : Nat) (E + 520),
    symPair (warpObjId w 3) (4 * (n - 1) + 6 : Nat) (E + 540),
    symPair (warpObjId w 3) (4 * (n - 1) + 7 : Nat) (E + 560),
    symPair (barObjId 1) 0 (E + 600),
    [(.contrib (barObjId 1) 1, 1, E + 620)],
    optL isW4 (symPair (barObjId 1) 1 (E + 640))
  ]

def consProg (w wg : Nat) (isLead isW4 : Bool) (n : Nat) : List RankedAct :=
  consPrologue w wg isLead ++
  ((List.range (n - 1)).flatMap (consIter w wg isLead)) ++
  consEpilogue w wg isLead isW4 n

def copyProg (n c : Nat) : List RankedAct :=
  if c < 2 then
    [(.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, 1054 + 30 * c),
     (.contrib (mbarObjId 16) 16384, 0, 1056 + 30 * c)]
  else if c < 4 then
    [(.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, 1154 + 30 * (c - 2)),
     (.contrib (mbarObjId 0) 16384, 0, 1156 + 30 * (c - 2))]
  else if c < 4 * n then
    let k := (c - 4) / 4
    let j := (c - 4) % 4
    if j < 2 then
      let mbKF := if k % 2 = 0 then 24 else 16
      [(.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, lBase k + 54 + 30 * j),
       (.contrib (mbarObjId mbKF) 16384, ((k + 1) / 2 : ℤ), lBase k + 56 + 30 * j)]
    else
      let mbVF := if k % 2 = 0 then 48 else 56
      [(.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, lBase k + 154 + 30 * (j - 2)),
       (.contrib (mbarObjId mbVF) 16384, (k / 2 : ℤ), lBase k + 156 + 30 * (j - 2))]
  else
    let j := c - 4 * n
    let mbVF := if (n - 1) % 2 = 0 then 48 else 56
    [(.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, eBase n + 54 + 30 * j),
     (.contrib (mbarObjId mbVF) 16384, ((n - 1) / 2 : ℤ), eBase n + 56 + 30 * j)]

def threadProg (n t : Nat) : List RankedAct :=
  if t = 0 then prodProg true n
  else if t < 32 then prodProg false n
  else if t < 128 then idleProg (t / 32)
  else if t < 384 then consProg (t / 32) (if t < 256 then 1 else 2) (t % 32 == 0) (t < 160) n
  else copyProg n (t - 384)

def objRank (n o : Nat) (r : ℤ) : Nat :=
  match o % 5 with
  | 0 =>
    match o / 5 with
    | 0 => if r < 0 then 0 else 1200
    | 8 => if r < 0 then 0 else eBase n + 220
    | 16 => if r < 0 then 0 else if r = 0 then 1100 else lBase (2 * r.toNat - 1) + 100
    | 24 => if r < 0 then 0 else lBase (2 * r.toNat) + 100
    | 32 => if r < 0 then 0 else if r = 0 then 1460 else lBase (2 * r.toNat - 1) + 1600
    | 40 => if r < 0 then 0 else lBase (2 * r.toNat) + 1600
    | 48 => if r < 0 then 0 else if 2 * r.toNat < n - 1 then lBase (2 * r.toNat) + 200 else eBase n + 100
    | 56 => if r < 0 then 0 else if 2 * r.toNat + 1 < n - 1 then lBase (2 * r.toNat + 1) + 200 else eBase n + 100
    | 64 => if r < 0 then 0 else if 2 * r.toNat < n - 1 then lBase (2 * r.toNat) + 1750 else eBase n + 480
    | 72 => if r < 0 then 0 else if 2 * r.toNat + 1 < n - 1 then lBase (2 * r.toNat + 1) + 1750 else eBase n + 480
    | _ => 0
  | 1 =>
    match o / 5 with
    | 0 => 500
    | 1 => if r = 0 then eBase n + 600 else eBase n + 640
    | 2 => lBase r.toNat + 330
    | 3 => lBase r.toNat + 1130
    | _ => 0
  | 2 =>
    let c := (o / 5).unpair.2
    if c < 2 then 1052 + 30 * c
    else if c < 4 then 1152 + 30 * (c - 2)
    else if c < 4 * n then
      let k := (c - 4) / 4
      let j := (c - 4) % 4
      if j < 2 then lBase k + 52 + 30 * j
      else lBase k + 152 + 30 * (j - 2)
    else eBase n + 52 + 30 * (c - 4 * n)
  | 3 =>
    let (wg, g) := (o / 5).unpair
    if g < 8 then 1240 + 20 * g + 12
    else if g < 8 + 16 * (n - 1) then
      let k := (g - 8) / 16
      let u := (g - 8) % 16
      if u < 8 then lBase k + wgOff wg + 50 + 20 * u + 12
      else lBase k + wgOff wg + 260 + 20 * (u - 8) + 12
    else
      let u := g - (8 + 16 * (n - 1))
      eBase n + 250 + 20 * u + 12
  | _ =>
    let q := o / 5
    let w := q / 2 ^ 24
    let rn := r.toNat
    match q % 2 ^ 24 with
    | 0 => if rn = 0 then 100 else if rn = 1 then 120 else if rn = 2 then 140 else 540
    | 1 =>
      if rn < 6 then 200 + 20 * rn
      else if rn = 6 then 1020 else if rn = 7 then 1040 else if rn = 8 then 1070
      else if rn = 9 then 1120 else if rn = 10 then 1140 else if rn = 11 then 1170
      else
        let k := (rn - 12) / 6
        let u := (rn - 12) % 6
        if k < n - 1 then
          lBase k + (if u = 0 then 20 else if u = 1 then 40 else if u = 2 then 70
            else if u = 3 then 120 else if u = 4 then 140 else 170)
        else
          eBase n + (if u = 0 then 20 else if u = 1 then 40 else 70)
    | 2 =>
      if rn < 8 then 1240 + 20 * rn
      else if rn = 8 then 1400
      else if rn = 9 then 1430
      else
        let k := (rn - 10) / 20
        let u := (rn - 10) % 20
        if k < n - 1 then
          lBase k + wgOff (if w < 8 then 1 else 2) +
            (if u < 8 then 50 + 20 * u
             else if u = 8 then 220
             else if u < 17 then 260 + 20 * (u - 9)
             else if u = 17 then 425
             else if u = 18 then 470
             else 620)
        else
          eBase n + (if u < 8 then 250 + 20 * u else if u = 8 then 420 else 450)
    | 3 =>
      if rn < 4 then 1500 + 20 * rn
      else
        let k := (rn - 4) / 4
        let u := (rn - 4) % 4
        if k < n - 1 then lBase k + wgOff (if w < 8 then 1 else 2) + 520 + 20 * u
        else eBase n + 500 + 20 * u
    | _ => 0

private theorem objRank_warp2 (n w : Nat) (r : ℤ) :
    objRank n (warpObjId w 2) r =
      let rn := r.toNat
      if rn < 8 then 1240 + 20 * rn
      else if rn = 8 then 1400
      else if rn = 9 then 1430
      else
        let k := (rn - 10) / 20
        let u := (rn - 10) % 20
        if k < n - 1 then
          lBase k + wgOff (if w < 8 then 1 else 2) +
            (if u < 8 then 50 + 20 * u
             else if u = 8 then 220
             else if u < 17 then 260 + 20 * (u - 9)
             else if u = 17 then 425
             else if u = 18 then 470
             else 620)
        else
          eBase n + (if u < 8 then 250 + 20 * u else if u = 8 then 420 else 450) := by
  have h5 : warpObjId w 2 % 5 = 4 := by unfold warpObjId; omega
  have hd : warpObjId w 2 / 5 / 2 ^ 24 = w := by unfold warpObjId; omega
  have hm : warpObjId w 2 / 5 % 2 ^ 24 = 2 := by unfold warpObjId; omega
  unfold objRank; dsimp only; rw [h5, hd, hm]; rfl

private theorem objRank_warp3 (n w : Nat) (r : ℤ) :
    objRank n (warpObjId w 3) r =
      let rn := r.toNat
      if rn < 4 then 1500 + 20 * rn
      else
        let k := (rn - 4) / 4
        let u := (rn - 4) % 4
        if k < n - 1 then lBase k + wgOff (if w < 8 then 1 else 2) + 520 + 20 * u
        else eBase n + 500 + 20 * u := by
  have h5 : warpObjId w 3 % 5 = 4 := by unfold warpObjId; omega
  have hd : warpObjId w 3 / 5 / 2 ^ 24 = w := by unfold warpObjId; omega
  have hm : warpObjId w 3 / 5 % 2 ^ 24 = 3 := by unfold warpObjId; omega
  unfold objRank; dsimp only; rw [h5, hd, hm]; rfl

private def actRankOk (n : Nat) (p : RankedAct) : Prop :=
  match p.1 with
  | .contrib o _ => p.2.2 < objRank n o p.2.1
  | .waitParity o _ => objRank n o p.2.1 < p.2.2
  | .waitRound o => objRank n o p.2.1 < p.2.2

private def StrictlyRanked (xs : List RankedAct) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧
  (∀ p ∈ xs, lo ≤ p.2.2 ∧ p.2.2 < hi) ∧
  (∀ i, ∀ h : i + 1 < xs.length, (xs[i]'(Nat.lt_of_succ_lt h)).2.2 < (xs[i + 1]'h).2.2)

private theorem StrictlyRanked.nil {lo hi : Nat} (hle : lo ≤ hi := by omega) : StrictlyRanked [] lo hi :=
  ⟨hle, (fun _ h => nomatch h), (fun _ h => by simp at h)⟩

private theorem StrictlyRanked.singleton {p : RankedAct} {lo hi : Nat}
    (h1 : lo ≤ p.2.2) (h2 : p.2.2 < hi) : StrictlyRanked [p] lo hi :=
  ⟨by omega, (fun q hq => by simp at hq; subst hq; exact ⟨h1, h2⟩), (fun i h => by simp at h)⟩

private theorem StrictlyRanked.append {xs ys : List RankedAct} {lo mid hi : Nat}
    (hx : StrictlyRanked xs lo mid) (hy : StrictlyRanked ys mid hi) :
    StrictlyRanked (xs ++ ys) lo hi := by
  refine ⟨Nat.le_trans hx.1 hy.1, fun p hp => ?_, fun i h => ?_⟩
  · rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨a, b⟩ := hx.2.1 p h1; exact ⟨a, by have := hy.1; omega⟩
    · obtain ⟨a, b⟩ := hy.2.1 p h2; exact ⟨by have := hx.1; omega, b⟩
  · by_cases h1 : i + 1 < xs.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt h1), List.getElem_append_left h1]
      exact hx.2.2 i h1
    · by_cases h2 : i < xs.length
      · have heq : i + 1 - xs.length = 0 := by omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        have hpa := hx.2.1 (xs[i]'h2) (List.getElem_mem h2)
        have hpb := hy.2.1 (ys[i + 1 - xs.length]'(by simp at h; omega)) (List.getElem_mem _)
        omega
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hlen : i - xs.length + 1 < ys.length := by simp at h; omega
        have heq : i + 1 - xs.length = i - xs.length + 1 := by omega
        simpa only [heq] using hy.2.2 (i - xs.length) hlen

private theorem StrictlyRanked.weaken {xs : List RankedAct} {lo lo' hi hi' : Nat}
    (h : StrictlyRanked xs lo hi) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    StrictlyRanked xs lo' hi' :=
  ⟨by have := h.1; omega, fun p hp => by obtain ⟨a, b⟩ := h.2.1 p hp; exact ⟨by omega, by omega⟩, h.2.2⟩

private theorem StrictlyRanked.optL {b : Bool} {xs : List RankedAct} {lo hi : Nat}
    (h : StrictlyRanked xs lo hi) : StrictlyRanked (optL b xs) lo hi := by
  cases b
  · exact StrictlyRanked.nil h.1
  · exact h

private theorem StrictlyRanked.symPair {o : Nat} {r : ℤ} {mid lo hi : Nat}
    (h1 : lo ≤ mid - 2) (h2 : 2 ≤ mid) (h3 : mid + 2 < hi) :
    StrictlyRanked (_root_.FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm.«19ccf74341».DLF.symPair o r mid) lo hi := by
  refine ⟨by omega, fun p hp => ?_, fun i h => ?_⟩
  · simp only [_root_.FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm.«19ccf74341».DLF.symPair,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (dsimp only; omega)
  · simp only [_root_.FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm.«19ccf74341».DLF.symPair,
      List.length_cons, List.length_nil] at h
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [_root_.FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm.«19ccf74341».DLF.symPair,
      List.getElem_cons_zero, List.getElem_cons_succ]
    omega

private theorem StrictlyRanked.flatMap_range {m : Nat} {f : Nat → List RankedAct} {B : Nat → Nat}
    (hstep : ∀ k < m, StrictlyRanked (f k) (B k) (B (k + 1))) :
    StrictlyRanked ((List.range m).flatMap f) (B 0) (B m) := by
  induction m with
  | zero => simp; exact .nil (le_refl _)
  | succ m' ih =>
    rw [List.range_succ (n := m'), List.flatMap_append, List.flatMap_singleton]
    exact (ih fun k hk => hstep k (by omega)).append (hstep m' (by omega))

private theorem StrictlyRanked.lt_iff {xs : List RankedAct} {lo hi : Nat}
    (hs : StrictlyRanked xs lo hi) {i j : Nat} (hi' : i < xs.length) (hj' : j < xs.length) :
    i < j ↔ (xs[i]'hi').2.2 < (xs[j]'hj').2.2 := by
  have hmono : ∀ a b, (hab : a < b) → ∀ (hb : b < xs.length), (xs[a]'(Nat.lt_trans hab hb)).2.2 < (xs[b]'hb).2.2 := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero => exact hs.2.2 a hb
    | succ d' ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hs.2.2 (a + d' + 1) (by omega)
      exact Nat.lt_trans h1 (by simpa [Nat.add_assoc, Nat.add_comm] using h2)
  constructor
  · intro h; exact hmono i j h hj'
  · intro h
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt
    · omega
    · have := hmono j i hgt hi'; omega

private theorem StrictlyRanked.eq_of_rank_eq {xs : List RankedAct} {lo hi : Nat}
    (hs : StrictlyRanked xs lo hi) {i j : Nat} (hi' : i < xs.length) (hj' : j < xs.length)
    (heq : (xs[i]'hi').2.2 = (xs[j]'hj').2.2) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · have := (hs.lt_iff hi' hj').mp hlt; omega
  · rfl
  · have := (hs.lt_iff hj' hi').mp hgt; omega

private theorem StrictlyRanked.mono {xs : List RankedAct} {lo hi : Nat}
    (hs : StrictlyRanked xs lo hi) (i : Nat) (h : i + 1 < xs.length) :
    (xs[i]'(Nat.lt_of_succ_lt h)).2.2 < (xs[i + 1]'h).2.2 := hs.2.2 i h

private theorem commonPrefix_strict (w : Nat) : StrictlyRanked (commonPrefix w) 90 150 := by
  unfold commonPrefix
  exact ((StrictlyRanked.symPair (lo := 90) (hi := 110) (by omega) (by omega) (by omega)).append
    (StrictlyRanked.symPair (lo := 110) (hi := 130) (by omega) (by omega) (by omega))).append
    (StrictlyRanked.symPair (lo := 130) (hi := 150) (by omega) (by omega) (by omega))

private theorem wgBatch8_strict (w wg rk0 wOff gOff : Nat) (h2 : 2 ≤ rk0) :
    StrictlyRanked (wgBatch8 w wg rk0 wOff gOff) (rk0 - 2) (rk0 + 158) := by
  unfold wgBatch8
  have h := StrictlyRanked.flatMap_range (m := 8) (B := fun j => rk0 + 20 * j - 2)
    (f := fun j => symPair (warpObjId w 2) (wOff + j : Nat) (rk0 + 20 * j) ++
      [(.contrib (wgObjId wg (gOff + j)) 1, 0, rk0 + 20 * j + 10)])
    (fun j hj =>
      (StrictlyRanked.symPair (lo := rk0 + 20 * j - 2) (hi := rk0 + 20 * j + 5) (by omega) (by omega) (by omega)).append
      (StrictlyRanked.singleton (lo := rk0 + 20 * j + 5) (hi := rk0 + 20 * (j + 1) - 2) (by dsimp; omega) (by dsimp; omega)))
  exact h.weaken (by omega) (by omega)

private theorem prodPrologue_strict (isLead : Bool) : StrictlyRanked (prodPrologue isLead) 90 1200 := by
  unfold prodPrologue; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  refine (commonPrefix_strict 0).append ?_
  refine (StrictlyRanked.symPair (lo := 150) (hi := 210) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 210) (hi := 230) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 230) (hi := 250) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 250) (hi := 270) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 270) (hi := 290) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 290) (hi := 400) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 400) (hi := 1005) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.singleton (lo := 1005) (hi := 1015) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 1015) (hi := 1025) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := 1025) (hi := 1035) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := 1035) (hi := 1045) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := 1045) (hi := 1060) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := 1060) (hi := 1075) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := 1075) (hi := 1105) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.singleton (lo := 1105) (hi := 1115) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 1115) (hi := 1125) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := 1125) (hi := 1135) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := 1135) (hi := 1145) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := 1145) (hi := 1160) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := 1160) (hi := 1175) (by omega) (by omega) (by omega)).append ?_
  exact StrictlyRanked.optL (StrictlyRanked.singleton (lo := 1175) (hi := 1200) (by dsimp; omega) (by dsimp; omega))

private theorem prodIter_strict (isLead : Bool) (k : Nat) :
    StrictlyRanked (prodIter isLead k) (lBase k) (lBase (k + 1)) := by
  unfold prodIter; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  set B := lBase k
  have hB : lBase (k + 1) = B + 2000 := by dsimp [B, lBase]; omega
  rw [hB]
  refine (StrictlyRanked.singleton (lo := B) (hi := B + 15) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine (StrictlyRanked.symPair (lo := B + 15) (hi := B + 25) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := B + 25) (hi := B + 35) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := B + 35) (hi := B + 45) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := B + 45) (hi := B + 60) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := B + 60) (hi := B + 75) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := B + 75) (hi := B + 105) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.singleton (lo := B + 105) (hi := B + 115) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine (StrictlyRanked.symPair (lo := B + 115) (hi := B + 125) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := B + 125) (hi := B + 135) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := B + 135) (hi := B + 145) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := B + 145) (hi := B + 160) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := B + 160) (hi := B + 175) (by omega) (by omega) (by omega)).append ?_
  exact StrictlyRanked.optL (StrictlyRanked.singleton (lo := B + 175) (hi := B + 2000) (by dsimp; omega) (by dsimp; omega))

private theorem prodEpilogue_strict (isLead : Bool) (n : Nat) :
    StrictlyRanked (prodEpilogue isLead n) (eBase n) (eBase n + 1000) := by
  unfold prodEpilogue; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  set E := eBase n
  refine (StrictlyRanked.singleton (lo := E) (hi := E + 15) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine (StrictlyRanked.symPair (lo := E + 15) (hi := E + 25) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := E + 25) (hi := E + 35) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := E + 35) (hi := E + 45) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := E + 45) (hi := E + 60) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := E + 60) (hi := E + 75) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := E + 75) (hi := E + 695) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.singleton (lo := E + 695) (hi := E + 705) (by dsimp; omega) (by dsimp; omega)).append ?_
  exact StrictlyRanked.singleton (lo := E + 705) (hi := E + 1000) (by dsimp; omega) (by dsimp; omega)

private theorem consPrologue_strict (w wg : Nat) (isLead : Bool) :
    StrictlyRanked (consPrologue w wg isLead) 90 2000 := by
  unfold consPrologue; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  refine (commonPrefix_strict w).append ?_
  refine (StrictlyRanked.symPair (lo := 150) (hi := 530) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 530) (hi := 550) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := 550) (hi := 1205) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.singleton (lo := 1205) (hi := 1215) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine (StrictlyRanked.singleton (lo := 1215) (hi := 1235) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine ((wgBatch8_strict w wg 1240 0 0 (by omega)).weaken (lo' := 1235) (hi' := 1398) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 1398) (hi := 1405) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.singleton (lo := 1405) (hi := 1420) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 1420) (hi := 1440) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := 1440) (hi := 1490) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := 1490) (hi := 1510) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 1510) (hi := 1530) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := 1530) (hi := 1550) (by omega) (by omega) (by omega)).append ?_
  exact StrictlyRanked.symPair (lo := 1550) (hi := 2000) (by omega) (by omega) (by omega)

private theorem consIter_strict (w wg : Nat) (isLead : Bool) (k : Nat) :
    StrictlyRanked (consIter w wg isLead k) (lBase k) (lBase (k + 1)) := by
  unfold consIter; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  set B := lBase k + wgOff wg
  have hB1 : lBase k ≤ B := by dsimp [B]; omega
  have hB2 : B + 650 ≤ lBase (k + 1) := by dsimp [B, lBase, wgOff]; split_ifs <;> omega
  refine ((StrictlyRanked.singleton (lo := B) (hi := B + 20) (by dsimp; omega) (by dsimp; omega)).weaken hB1 (le_refl _)).append ?_
  refine (StrictlyRanked.symPair (lo := B + 20) (hi := B + 45) (by omega) (by omega) (by omega)).append ?_
  refine ((wgBatch8_strict w wg (B + 50) (20 * k + 10) (8 + 16 * k) (by omega)).weaken (lo' := B + 45) (hi' := B + 215) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := B + 215) (hi := B + 230) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.singleton (lo := B + 230) (hi := B + 255) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine ((wgBatch8_strict w wg (B + 260) (20 * k + 19) (8 + 16 * k + 8) (by omega)).weaken (lo' := B + 255) (hi' := B + 422) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := B + 422) (hi := B + 435) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.singleton (lo := B + 435) (hi := B + 445) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine (StrictlyRanked.singleton (lo := B + 445) (hi := B + 460) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine (StrictlyRanked.symPair (lo := B + 460) (hi := B + 480) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := B + 480) (hi := B + 510) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := B + 510) (hi := B + 530) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := B + 530) (hi := B + 550) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := B + 550) (hi := B + 570) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := B + 570) (hi := B + 595) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.singleton (lo := B + 595) (hi := B + 610) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine (StrictlyRanked.symPair (lo := B + 610) (hi := B + 630) (by omega) (by omega) (by omega)).append ?_
  exact (StrictlyRanked.optL (StrictlyRanked.singleton (lo := B + 630) (hi := B + 650) (by dsimp; omega) (by dsimp; omega))).weaken (le_refl _) hB2

private theorem consEpilogue_strict (w wg : Nat) (isLead isW4 : Bool) (n : Nat) :
    StrictlyRanked (consEpilogue w wg isLead isW4 n) (eBase n) (eBase n + 1000) := by
  unfold consEpilogue; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  set E := eBase n
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := E) (hi := E + 220) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.singleton (lo := E + 220) (hi := E + 245) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine ((wgBatch8_strict w wg (E + 250) (20 * (n - 1) + 10) (8 + 16 * (n - 1)) (by omega)).weaken (lo' := E + 245) (hi' := E + 415) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := E + 415) (hi := E + 425) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.singleton (lo := E + 425) (hi := E + 440) (by dsimp; omega) (by dsimp; omega)).append ?_
  refine (StrictlyRanked.symPair (lo := E + 440) (hi := E + 460) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.optL (StrictlyRanked.singleton (lo := E + 460) (hi := E + 490) (by dsimp; omega) (by dsimp; omega))).append ?_
  refine (StrictlyRanked.symPair (lo := E + 490) (hi := E + 510) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := E + 510) (hi := E + 530) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := E + 530) (hi := E + 550) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := E + 550) (hi := E + 590) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.symPair (lo := E + 590) (hi := E + 610) (by omega) (by omega) (by omega)).append ?_
  refine (StrictlyRanked.singleton (lo := E + 610) (hi := E + 630) (by dsimp; omega) (by dsimp; omega)).append ?_
  exact StrictlyRanked.optL (StrictlyRanked.symPair (lo := E + 630) (hi := E + 1000) (by omega) (by omega) (by omega))

private theorem threadProg_strict (n t : Nat) (hn1 : 1 ≤ n) :
    ∃ hi, StrictlyRanked (threadProg n t) 0 hi := by
  have he : lBase (n - 1) = eBase n := by unfold lBase eBase; omega
  unfold threadProg
  by_cases h0 : t = 0
  · simp only [h0, ↓reduceIte]
    refine ⟨eBase n + 1000, ?_⟩
    unfold prodProg
    have hlp := StrictlyRanked.flatMap_range (m := n - 1) (B := lBase) (fun k _ => prodIter_strict true k)
    rw [he] at hlp
    exact (((prodPrologue_strict true).weaken (by omega) (by unfold lBase; omega)).append hlp).append (prodEpilogue_strict true n)
  · by_cases h32 : t < 32
    · simp only [h0, h32, ↓reduceIte]
      refine ⟨eBase n + 1000, ?_⟩
      unfold prodProg
      have hlp := StrictlyRanked.flatMap_range (m := n - 1) (B := lBase) (fun k _ => prodIter_strict false k)
      rw [he] at hlp
      exact (((prodPrologue_strict false).weaken (by omega) (by unfold lBase; omega)).append hlp).append (prodEpilogue_strict false n)
    · by_cases h128 : t < 128
      · simp only [h0, h32, h128, ↓reduceIte]
        exact ⟨600, ((commonPrefix_strict (t / 32)).weaken (by omega) (by omega)).append
          (StrictlyRanked.symPair (lo := 150) (hi := 600) (by omega) (by omega) (by omega))⟩
      · by_cases h384 : t < 384
        · simp only [h0, h32, h128, h384, ↓reduceIte]
          refine ⟨eBase n + 1000, ?_⟩
          unfold consProg
          have hlp := StrictlyRanked.flatMap_range (m := n - 1) (B := lBase) (fun k _ => consIter_strict (t / 32) (if t < 256 then 1 else 2) (t % 32 == 0) k)
          rw [he] at hlp
          exact (((consPrologue_strict (t / 32) (if t < 256 then 1 else 2) (t % 32 == 0)).weaken (by omega) (by unfold lBase; omega)).append hlp).append
            (consEpilogue_strict (t / 32) (if t < 256 then 1 else 2) (t % 32 == 0) (t < 160) n)
        · simp only [h0, h32, h128, h384, ↓reduceIte]
          set c := t - 384
          unfold copyProg
          by_cases h2 : c < 2
          · simp only [h2, ↓reduceIte]
            exact ⟨1060 + 30 * c, (StrictlyRanked.singleton (lo := 0) (hi := 1055 + 30 * c) (by dsimp; omega) (by dsimp; omega)).append
              (StrictlyRanked.singleton (lo := 1055 + 30 * c) (hi := 1060 + 30 * c) (by dsimp; omega) (by dsimp; omega))⟩
          · by_cases h4 : c < 4
            · simp only [h2, h4, ↓reduceIte]
              exact ⟨1160 + 30 * (c - 2), (StrictlyRanked.singleton (lo := 0) (hi := 1155 + 30 * (c - 2)) (by dsimp; omega) (by dsimp; omega)).append
                (StrictlyRanked.singleton (lo := 1155 + 30 * (c - 2)) (hi := 1160 + 30 * (c - 2)) (by dsimp; omega) (by dsimp; omega))⟩
            · by_cases h4n : c < 4 * n
              · simp only [h2, h4, h4n, ↓reduceIte]
                by_cases hj : (c - 4) % 4 < 2
                · simp only [hj, ↓reduceIte]
                  exact ⟨_, (StrictlyRanked.singleton (lo := 0) (hi := lBase ((c - 4) / 4) + 55 + 30 * ((c - 4) % 4)) (by dsimp; omega) (by dsimp; omega)).append
                    (StrictlyRanked.singleton (lo := lBase ((c - 4) / 4) + 55 + 30 * ((c - 4) % 4)) (hi := lBase ((c - 4) / 4) + 60 + 30 * ((c - 4) % 4)) (by dsimp; omega) (by dsimp; omega))⟩
                · simp only [hj, ↓reduceIte]
                  exact ⟨_, (StrictlyRanked.singleton (lo := 0) (hi := lBase ((c - 4) / 4) + 155 + 30 * ((c - 4) % 4 - 2)) (by dsimp; omega) (by dsimp; omega)).append
                    (StrictlyRanked.singleton (lo := lBase ((c - 4) / 4) + 155 + 30 * ((c - 4) % 4 - 2)) (hi := lBase ((c - 4) / 4) + 160 + 30 * ((c - 4) % 4 - 2)) (by dsimp; omega) (by dsimp; omega))⟩
              · simp only [h2, h4, h4n, ↓reduceIte]
                exact ⟨_, (StrictlyRanked.singleton (lo := 0) (hi := eBase n + 55 + 30 * (c - 4 * n)) (by dsimp; omega) (by dsimp; omega)).append
                  (StrictlyRanked.singleton (lo := eBase n + 55 + 30 * (c - 4 * n)) (hi := eBase n + 60 + 30 * (c - 4 * n)) (by dsimp; omega) (by dsimp; omega))⟩

private theorem commonPrefix_rankedOk (n w : Nat) (p : RankedAct) (hp : p ∈ commonPrefix w) :
    actRankOk n p := by
  unfold commonPrefix symPair at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
    (unfold actRankOk objRank warpObjId; dsimp only;
     have h5 : (5 * (2 ^ 24 * w + 0) + 4) % 5 = 4 := by omega
     have hd : (5 * (2 ^ 24 * w + 0) + 4) / 5 = 2 ^ 24 * w := by omega
     have hm : (2 ^ 24 * w) % 2 ^ 24 = 0 := by omega
     simp only [h5, hd, hm]; decide)

private theorem prodPrologue_rankedOk (n : Nat) (isLead : Bool) (p : RankedAct)
    (hp : p ∈ prodPrologue isLead) : actRankOk n p := by
  unfold prodPrologue at hp; simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨xs, hxs, hpx⟩ := hp
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact commonPrefix_rankedOk n 0 p hpx
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank warpObjId; simp)
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank warpObjId; simp)
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank warpObjId; simp)
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank warpObjId; simp)
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank warpObjId; simp)
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank warpObjId; simp)
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank barObjId; simp)
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; simp
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank warpObjId; simp)
  · cases isLead <;> simp [optL] at hpx; subst hpx; unfold actRankOk objRank mbarObjId; simp
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank warpObjId; simp)
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank copyObjId; dsimp only; rw [show (5 * Nat.pair 0 0 + 2) % 5 = 2 by omega, show (5 * Nat.pair 0 0 + 2) / 5 = Nat.pair 0 0 by omega, Nat.unpair_pair]; simp
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank warpObjId; simp)
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank copyObjId; dsimp only; rw [show (5 * Nat.pair 0 1 + 2) % 5 = 2 by omega, show (5 * Nat.pair 0 1 + 2) / 5 = Nat.pair 0 1 by omega, Nat.unpair_pair]; simp
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; simp
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank warpObjId; simp)
  · cases isLead <;> simp [optL] at hpx; subst hpx; unfold actRankOk objRank mbarObjId; simp
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank warpObjId; simp)
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank copyObjId; dsimp only; rw [show (5 * Nat.pair 0 2 + 2) % 5 = 2 by omega, show (5 * Nat.pair 0 2 + 2) / 5 = Nat.pair 0 2 by omega, Nat.unpair_pair]; simp
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank warpObjId; simp)
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank copyObjId; dsimp only; rw [show (5 * Nat.pair 0 3 + 2) % 5 = 2 by omega, show (5 * Nat.pair 0 3 + 2) / 5 = Nat.pair 0 3 by omega, Nat.unpair_pair]; simp

private theorem prodIter_rankedOk (n : Nat) (isLead : Bool) (k : Nat) (hkn : k < n - 1)
    (p : RankedAct) (hp : p ∈ prodIter isLead k) : actRankOk n p := by
  unfold prodIter at hp; simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨xs, hxs, hpx⟩ := hp
  have hw1 : ∀ (u off : Nat), u < 6 →
      (u = 0 → off = 20) → (u = 1 → off = 40) → (u = 2 → off = 70) →
      (u = 3 → off = 120) → (u = 4 → off = 140) → (u = 5 → off = 170) →
      ∀ q ∈ symPair (warpObjId 0 1) (6 * k + 12 + u : Nat) (lBase k + off), actRankOk n q := by
    intro u off hu h0 h1 h2 h3 h4 h5 q hq
    unfold symPair at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hdiv : (6 * k + 12 + u - 12) / 6 = k := by omega
    have hmod : (6 * k + 12 + u - 12) % 6 = u := by omega
    rcases hq with rfl | rfl <;> (
      unfold actRankOk objRank warpObjId; dsimp only
      rw [Int.toNat_natCast]
      have ha : (5 * (2 ^ 24 * 0 + 1) + 4) % 5 = 4 := by decide
      have hb : (5 * (2 ^ 24 * 0 + 1) + 4) / 5 = 1 := by decide
      have hm1 : (1 : Nat) % 2 ^ 24 = 1 := by decide
      simp only [ha, hb, hm1,
        show ¬(6 * k + 12 + u < 6) by omega, show ¬(6 * k + 12 + u = 6) by omega,
        show ¬(6 * k + 12 + u = 7) by omega, show ¬(6 * k + 12 + u = 8) by omega,
        show ¬(6 * k + 12 + u = 9) by omega, show ¬(6 * k + 12 + u = 10) by omega,
        show ¬(6 * k + 12 + u = 11) by omega, hdiv, hmod, hkn, ↓reduceIte]
      interval_cases u <;> simp [h0, h1, h2, h3, h4, h5])
  have hcp : ∀ (j : Nat), j < 4 →
      actRankOk n (.contrib (copyObjId (Nat.pair 0 (4 + 4 * k + j))) 1, 0,
        lBase k + (if j < 2 then 50 + 30 * j else 150 + 30 * (j - 2))) := by
    intro j hj
    unfold actRankOk objRank copyObjId; dsimp only
    rw [show (5 * Nat.pair 0 (4 + 4 * k + j) + 2) % 5 = 2 by omega,
        show (5 * Nat.pair 0 (4 + 4 * k + j) + 2) / 5 = Nat.pair 0 (4 + 4 * k + j) by omega,
        Nat.unpair_pair]
    simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide,
      show ¬(4 + 4 * k + j < 2) by omega, show ¬(4 + 4 * k + j < 4) by omega,
      show 4 + 4 * k + j < 4 * n by omega,
      show (4 + 4 * k + j - 4) / 4 = k by omega, show (4 + 4 * k + j - 4) % 4 = j by omega, ↓reduceIte]
    split_ifs <;> omega
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; dsimp only
    by_cases hke : k % 2 = 0
    · simp only [hke, ↓reduceIte, show (5 * 40) % 5 = 0 by decide, show (5 * 40) / 5 = 40 by decide,
        show ¬(40 = 0) by decide, show ¬(40 = 8) by decide, show ¬(40 = 16) by decide,
        show ¬(40 = 24) by decide, show ¬(40 = 32) by decide]
      by_cases hk0 : k = 0
      · subst hk0; simp only [show ((0 : Nat) / 2 : ℤ) - 1 < 0 by decide, ↓reduceIte]; unfold lBase; omega
      · simp only [show ¬((k / 2 : ℤ) - 1 < 0) by omega, ↓reduceIte]
        have htn : ((k / 2 : ℤ) - 1).toNat = k / 2 - 1 := by omega
        rw [htn]; unfold lBase; omega
    · simp only [hke, ↓reduceIte, show (5 * 32) % 5 = 0 by decide, show (5 * 32) / 5 = 32 by decide,
        show ¬((k / 2 : ℤ) < 0) by omega]
      by_cases hk1 : k = 1
      · subst hk1; simp only [show ((1 : Nat) / 2 : ℤ) = 0 by decide, ↓reduceIte]; unfold lBase; omega
      · simp only [show ¬((k / 2 : ℤ) = 0) by omega, ↓reduceIte]
        have htn : ((k / 2 : ℤ)).toNat = k / 2 := by omega
        rw [htn]; unfold lBase; omega
  · exact hw1 0 20 (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) (by omega) (by omega) p hpx
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; dsimp only
    by_cases hke : k % 2 = 0
    · simp only [hke, ↓reduceIte, show (5 * 24) % 5 = 0 by decide, show (5 * 24) / 5 = 24 by decide,
        show ¬(((k + 1) / 2 : ℤ) < 0) by omega]
      have htn : (((k + 1) / 2 : ℤ)).toNat = k / 2 := by omega
      rw [htn]; unfold lBase; omega
    · simp only [hke, ↓reduceIte, show (5 * 16) % 5 = 0 by decide, show (5 * 16) / 5 = 16 by decide,
        show ¬(((k + 1) / 2 : ℤ) < 0) by omega, show ¬(((k + 1) / 2 : ℤ) = 0) by omega]
      have htn : (((k + 1) / 2 : ℤ)).toNat = k / 2 + 1 := by omega
      rw [htn]; unfold lBase; omega
  · exact hw1 1 40 (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) (by omega) p hpx
  · cases isLead <;> simp [optL] at hpx; subst hpx; simpa using hcp 0 (by decide)
  · exact hw1 2 70 (by omega) (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) p hpx
  · cases isLead <;> simp [optL] at hpx; subst hpx; simpa using hcp 1 (by decide)
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; dsimp only
    by_cases hke : k % 2 = 0
    · simp only [hke, ↓reduceIte, show (5 * 64) % 5 = 0 by decide, show (5 * 64) / 5 = 64 by decide]
      by_cases hk0 : k = 0
      · subst hk0; unfold lBase; simp
      · simp only [show ¬((k / 2 : ℤ) - 1 < 0) by omega, ↓reduceIte]
        have htn : ((k / 2 : ℤ) - 1).toNat = k / 2 - 1 := by omega
        simp only [htn, show 2 * (k / 2 - 1) < n - 1 by omega, ↓reduceIte]; unfold lBase; omega
    · simp only [hke, ↓reduceIte, show (5 * 72) % 5 = 0 by decide, show (5 * 72) / 5 = 72 by decide]
      by_cases hk1 : k = 1
      · subst hk1; unfold lBase; simp
      · simp only [show ¬((k / 2 : ℤ) - 1 < 0) by omega, ↓reduceIte]
        have htn : ((k / 2 : ℤ) - 1).toNat = k / 2 - 1 := by omega
        simp only [htn, show 2 * (k / 2 - 1) + 1 < n - 1 by omega, ↓reduceIte]; unfold lBase; omega
  · exact hw1 3 120 (by omega) (by omega) (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) p hpx
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; dsimp only
    by_cases hke : k % 2 = 0
    · simp only [hke, ↓reduceIte, show (5 * 48) % 5 = 0 by decide, show (5 * 48) / 5 = 48 by decide,
        show ¬((k / 2 : ℤ) < 0) by omega]
      have htn : ((k / 2 : ℤ)).toNat = k / 2 := by omega
      simp only [htn, show 2 * (k / 2) = k by omega, hkn, ↓reduceIte]; omega
    · simp only [hke, ↓reduceIte, show (5 * 56) % 5 = 0 by decide, show (5 * 56) / 5 = 56 by decide,
        show ¬((k / 2 : ℤ) < 0) by omega]
      have htn : ((k / 2 : ℤ)).toNat = k / 2 := by omega
      simp only [htn, show 2 * (k / 2) + 1 = k by omega, hkn, ↓reduceIte]; omega
  · exact hw1 4 140 (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => rfl) (by omega) p hpx
  · cases isLead <;> simp [optL] at hpx; subst hpx; simpa using hcp 2 (by decide)
  · exact hw1 5 170 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => rfl) p hpx
  · cases isLead <;> simp [optL] at hpx; subst hpx; simpa using hcp 3 (by decide)

private theorem prodEpilogue_rankedOk (n : Nat) (hn1 : 1 ≤ n) (isLead : Bool)
    (p : RankedAct) (hp : p ∈ prodEpilogue isLead n) : actRankOk n p := by
  unfold prodEpilogue at hp; simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨xs, hxs, hpx⟩ := hp
  have hw1 : ∀ (u off : Nat), u < 3 →
      (u = 0 → off = 20) → (u = 1 → off = 40) → (u = 2 → off = 70) →
      ∀ q ∈ symPair (warpObjId 0 1) (6 * (n - 1) + 12 + u : Nat) (eBase n + off), actRankOk n q := by
    intro u off hu h0 h1 h2 q hq
    unfold symPair at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hdiv : (6 * (n - 1) + 12 + u - 12) / 6 = n - 1 := by omega
    have hmod : (6 * (n - 1) + 12 + u - 12) % 6 = u := by omega
    rcases hq with rfl | rfl <;> (
      unfold actRankOk objRank warpObjId; dsimp only
      rw [Int.toNat_natCast]
      have ha : (5 * (2 ^ 24 * 0 + 1) + 4) % 5 = 4 := by decide
      have hb : (5 * (2 ^ 24 * 0 + 1) + 4) / 5 = 1 := by decide
      have hm1 : (1 : Nat) % 2 ^ 24 = 1 := by decide
      simp only [ha, hb, hm1,
        show ¬(6 * (n - 1) + 12 + u < 6) by omega, show ¬(6 * (n - 1) + 12 + u = 6) by omega,
        show ¬(6 * (n - 1) + 12 + u = 7) by omega, show ¬(6 * (n - 1) + 12 + u = 8) by omega,
        show ¬(6 * (n - 1) + 12 + u = 9) by omega, show ¬(6 * (n - 1) + 12 + u = 10) by omega,
        show ¬(6 * (n - 1) + 12 + u = 11) by omega, hdiv, hmod, show ¬(n - 1 < n - 1) by omega, ↓reduceIte]
      interval_cases u <;> simp [h0, h1, h2])
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; dsimp only
    by_cases hne : (n - 1) % 2 = 0
    · simp only [hne, ↓reduceIte, show (5 * 64) % 5 = 0 by decide, show (5 * 64) / 5 = 64 by decide]
      by_cases hlt : n < 3
      · simp only [show ((n - 1) / 2 : ℤ) - 1 < 0 by omega, ↓reduceIte]; unfold eBase; omega
      · simp only [show ¬(((n - 1) / 2 : ℤ) - 1 < 0) by omega, ↓reduceIte]
        have htn : (((n - 1) / 2 : ℤ) - 1).toNat = (n - 1) / 2 - 1 := by omega
        simp only [htn, show 2 * ((n - 1) / 2 - 1) < n - 1 by omega, ↓reduceIte]; unfold lBase eBase; omega
    · simp only [hne, ↓reduceIte, show (5 * 72) % 5 = 0 by decide, show (5 * 72) / 5 = 72 by decide]
      by_cases hlt : n < 3
      · simp only [show ((n - 1) / 2 : ℤ) - 1 < 0 by omega, ↓reduceIte]; unfold eBase; omega
      · simp only [show ¬(((n - 1) / 2 : ℤ) - 1 < 0) by omega, ↓reduceIte]
        have htn : (((n - 1) / 2 : ℤ) - 1).toNat = (n - 1) / 2 - 1 := by omega
        simp only [htn, show 2 * ((n - 1) / 2 - 1) + 1 < n - 1 by omega, ↓reduceIte]; unfold lBase eBase; omega
  · exact hw1 0 20 (by omega) (fun _ => rfl) (by omega) (by omega) p hpx
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; dsimp only
    by_cases hne : (n - 1) % 2 = 0
    · simp only [hne, ↓reduceIte, show (5 * 48) % 5 = 0 by decide, show (5 * 48) / 5 = 48 by decide,
        show ¬(((n - 1) / 2 : ℤ) < 0) by omega]
      have htn : (((n - 1) / 2 : ℤ)).toNat = (n - 1) / 2 := by omega
      simp only [htn, show ¬(2 * ((n - 1) / 2) < n - 1) by omega, ↓reduceIte]; omega
    · simp only [hne, ↓reduceIte, show (5 * 56) % 5 = 0 by decide, show (5 * 56) / 5 = 56 by decide,
        show ¬(((n - 1) / 2 : ℤ) < 0) by omega]
      have htn : (((n - 1) / 2 : ℤ)).toNat = (n - 1) / 2 := by omega
      simp only [htn, show ¬(2 * ((n - 1) / 2) + 1 < n - 1) by omega, ↓reduceIte]; omega
  · exact hw1 1 40 (by omega) (by omega) (fun _ => rfl) (by omega) p hpx
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank copyObjId; dsimp only
    rw [show (5 * Nat.pair 0 (4 * n) + 2) % 5 = 2 by omega,
        show (5 * Nat.pair 0 (4 * n) + 2) / 5 = Nat.pair 0 (4 * n) by omega, Nat.unpair_pair]
    simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide,
      show ¬(4 * n < 2) by omega, show ¬(4 * n < 4) by omega, show ¬(4 * n < 4 * n) by omega, ↓reduceIte]; omega
  · exact hw1 2 70 (by omega) (by omega) (by omega) (fun _ => rfl) p hpx
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank copyObjId; dsimp only
    rw [show (5 * Nat.pair 0 (4 * n + 1) + 2) % 5 = 2 by omega,
        show (5 * Nat.pair 0 (4 * n + 1) + 2) / 5 = Nat.pair 0 (4 * n + 1) by omega, Nat.unpair_pair]
    simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide,
      show ¬(4 * n + 1 < 2) by omega, show ¬(4 * n + 1 < 4) by omega, show ¬(4 * n + 1 < 4 * n) by omega, ↓reduceIte]; omega
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; dsimp only
    by_cases h1 : n = 1
    · subst h1; unfold eBase; simp
    · by_cases hne : n % 2 = 0
      · simp only [h1, hne, ↓reduceIte, show (5 * 64) % 5 = 0 by decide, show (5 * 64) / 5 = 64 by decide,
          show ¬(((n - 2) / 2 : ℤ) < 0) by omega]
        have htn : (((n - 2) / 2 : ℤ)).toNat = (n - 2) / 2 := by omega
        simp only [htn, show 2 * ((n - 2) / 2) < n - 1 by omega, ↓reduceIte]; unfold lBase eBase; omega
      · simp only [h1, hne, ↓reduceIte, show (5 * 72) % 5 = 0 by decide, show (5 * 72) / 5 = 72 by decide,
          show ¬(((n - 2) / 2 : ℤ) < 0) by omega]
        have htn : (((n - 2) / 2 : ℤ)).toNat = (n - 2) / 2 := by omega
        simp only [htn, show 2 * ((n - 2) / 2) + 1 < n - 1 by omega, ↓reduceIte]; unfold lBase eBase; omega
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; dsimp only
    by_cases hne : (n - 1) % 2 = 0
    · simp only [hne, ↓reduceIte, show (5 * 64) % 5 = 0 by decide, show (5 * 64) / 5 = 64 by decide,
        show ¬(((n - 1) / 2 : ℤ) < 0) by omega]
      have htn : (((n - 1) / 2 : ℤ)).toNat = (n - 1) / 2 := by omega
      simp only [htn, show ¬(2 * ((n - 1) / 2) < n - 1) by omega, ↓reduceIte]; omega
    · simp only [hne, ↓reduceIte, show (5 * 72) % 5 = 0 by decide, show (5 * 72) / 5 = 72 by decide,
        show ¬(((n - 1) / 2 : ℤ) < 0) by omega]
      have htn : (((n - 1) / 2 : ℤ)).toNat = (n - 1) / 2 := by omega
      simp only [htn, show ¬(2 * ((n - 1) / 2) + 1 < n - 1) by omega, ↓reduceIte]; omega

private theorem consPrologue_rankedOk (n w wg : Nat) (hw : 4 ≤ w ∧ w < 12)
    (hwg : wg = if w < 8 then 1 else 2) (isLead : Bool)
    (p : RankedAct) (hp : p ∈ consPrologue w wg isLead) : actRankOk n p := by
  unfold consPrologue at hp; simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨xs, hxs, hpx⟩ := hp
  have hw_id : ∀ (i : Nat), i < 4 → (warpObjId w i) % 5 = 4 ∧ (warpObjId w i) / 5 / 2 ^ 24 = w ∧ (warpObjId w i) / 5 % 2 ^ 24 = i := by
    intro i hi; unfold warpObjId; refine ⟨by omega, by omega, by omega⟩
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact commonPrefix_rankedOk n w p hpx
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank barObjId; simp)
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    obtain ⟨h5, _, hm⟩ := hw_id 0 (by decide)
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank; dsimp only; rw [h5, hm]; simp)
  · cases h : (wg == 1) <;> simp [optL, h] at hpx; subst hpx
    unfold actRankOk objRank barObjId lBase; simp
  · simp only [List.mem_singleton] at hpx; subst hpx; unfold actRankOk objRank mbarObjId; simp
  · simp only [List.mem_singleton] at hpx; subst hpx; unfold actRankOk objRank mbarObjId; simp
  · unfold wgBatch8 at hpx; obtain ⟨j, hj, hpj⟩ := List.mem_flatMap.mp hpx
    have hj8 := List.mem_range.mp hj
    rcases List.mem_append.mp hpj with hsp | hwgA
    · unfold symPair at hsp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl | rfl <;> (
        unfold actRankOk; dsimp only; rw [objRank_warp2, Int.toNat_natCast]
        simp only [show 0 + j < 8 by omega, ↓reduceIte]; omega)
    · simp only [List.mem_singleton] at hwgA; subst hwgA
      unfold actRankOk objRank wgObjId; dsimp only
      rw [show (5 * Nat.pair wg (0 + j) + 3) % 5 = 3 by omega,
          show (5 * Nat.pair wg (0 + j) + 3) / 5 = Nat.pair wg (0 + j) by omega, Nat.unpair_pair]
      simp only [show 0 + j < 8 by omega, ↓reduceIte]; omega
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    obtain ⟨h5, _, hm⟩ := hw_id 2 (by decide)
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank; dsimp only; rw [h5, hm]; simp)
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank wgObjId; dsimp only
    rw [show (5 * Nat.pair wg 7 + 3) % 5 = 3 by omega, show (5 * Nat.pair wg 7 + 3) / 5 = Nat.pair wg 7 by omega, Nat.unpair_pair]
    simp
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    obtain ⟨h5, _, hm⟩ := hw_id 2 (by decide)
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank; dsimp only; rw [h5, hm]; simp)
  · cases isLead <;> simp [optL] at hpx; subst hpx; unfold actRankOk objRank mbarObjId; simp
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    obtain ⟨h5, _, hm⟩ := hw_id 3 (by decide)
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank; dsimp only; rw [h5, hm]; simp)
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    obtain ⟨h5, _, hm⟩ := hw_id 3 (by decide)
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank; dsimp only; rw [h5, hm]; simp)
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    obtain ⟨h5, _, hm⟩ := hw_id 3 (by decide)
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank; dsimp only; rw [h5, hm]; simp)
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    obtain ⟨h5, _, hm⟩ := hw_id 3 (by decide)
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank; dsimp only; rw [h5, hm]; simp)

private theorem consIter_rankedOk (n w wg : Nat) (hw : 4 ≤ w ∧ w < 12)
    (hwg : wg = if w < 8 then 1 else 2) (isLead : Bool) (k : Nat) (hkn : k < n - 1)
    (p : RankedAct) (hp : p ∈ consIter w wg isLead k) : actRankOk n p := by
  unfold consIter at hp; simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨xs, hxs, hpx⟩ := hp
  have hw_id : ∀ (i : Nat), i < 4 → (warpObjId w i) % 5 = 4 ∧ (warpObjId w i) / 5 / 2 ^ 24 = w ∧ (warpObjId w i) / 5 % 2 ^ 24 = i := by
    intro i hi; unfold warpObjId; refine ⟨by omega, by omega, by omega⟩
  have hwg_w : (if w < 8 then 1 else 2) = wg := hwg.symm
  have hw2 : ∀ (u off : Nat), u < 20 →
      (u < 8 → off = 50 + 20 * u) → (u = 8 → off = 220) →
      (9 ≤ u → u < 17 → off = 260 + 20 * (u - 9)) → (u = 17 → off = 425) →
      (u = 18 → off = 470) → (u = 19 → off = 620) →
      ∀ q ∈ symPair (warpObjId w 2) (20 * k + 10 + u : Nat) (lBase k + wgOff wg + off), actRankOk n q := by
    intro u off hu h1 h2 h3 h4 h5 h6 q hq
    unfold symPair at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hdiv : (20 * k + 10 + u - 10) / 20 = k := by omega
    have hmod : (20 * k + 10 + u - 10) % 20 = u := by omega
    rcases hq with rfl | rfl <;> (
      unfold actRankOk; dsimp only; rw [objRank_warp2, Int.toNat_natCast]
      simp only [hwg_w,
        show ¬(20 * k + 10 + u < 8) by omega, show ¬(20 * k + 10 + u = 8) by omega, show ¬(20 * k + 10 + u = 9) by omega,
        hdiv, hmod, hkn, ↓reduceIte]
      split_ifs
      · have := h1 (by omega); omega
      · have := h2 (by omega); omega
      · have := h3 (by omega) (by omega); omega
      · have := h4 (by omega); omega
      · have := h5 (by omega); omega
      · have := h6 (by omega); omega)
  have hw3 : ∀ (u : Nat), u < 4 →
      ∀ q ∈ symPair (warpObjId w 3) (4 * k + 4 + u : Nat) (lBase k + wgOff wg + 520 + 20 * u), actRankOk n q := by
    intro u hu q hq
    unfold symPair at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hdiv : (4 * k + 4 + u - 4) / 4 = k := by omega
    have hmod : (4 * k + 4 + u - 4) % 4 = u := by omega
    rcases hq with rfl | rfl <;> (
      unfold actRankOk; dsimp only; rw [objRank_warp3, Int.toNat_natCast]
      simp only [hwg_w, show ¬(4 * k + 4 + u < 4) by omega, hdiv, hmod, hkn, ↓reduceIte]; omega)
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId wgOff; dsimp only
    by_cases hke : k % 2 = 0
    · simp only [hke, ↓reduceIte, show (5 * 24) % 5 = 0 by decide, show (5 * 24) / 5 = 24 by decide,
        show ¬(((k + 1) / 2 : ℤ) < 0) by omega]
      have htn : (((k + 1) / 2 : ℤ)).toNat = k / 2 := by omega
      rw [htn]; unfold lBase; split_ifs <;> omega
    · simp only [hke, ↓reduceIte, show (5 * 16) % 5 = 0 by decide, show (5 * 16) / 5 = 16 by decide,
        show ¬(((k + 1) / 2 : ℤ) < 0) by omega, show ¬(((k + 1) / 2 : ℤ) = 0) by omega]
      have htn : (((k + 1) / 2 : ℤ)).toNat = k / 2 + 1 := by omega
      rw [htn]; unfold lBase; split_ifs <;> omega
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (
      unfold actRankOk objRank barObjId wgOff; dsimp only; rw [Int.toNat_natCast]
      by_cases h1 : wg = 1
      · simp only [h1, ↓reduceIte, show (5 * 2 + 1) % 5 = 1 by decide, show (5 * 2 + 1) / 5 = 2 by decide]; omega
      · simp only [h1, ↓reduceIte, show (5 * 3 + 1) % 5 = 1 by decide, show (5 * 3 + 1) / 5 = 3 by decide]; omega)
  · unfold wgBatch8 at hpx; obtain ⟨j, hj, hpj⟩ := List.mem_flatMap.mp hpx
    have hj8 := List.mem_range.mp hj
    rcases List.mem_append.mp hpj with hsp | hwgA
    · have h := hw2 j (50 + 20 * j) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) (by omega) (by omega) p (by simpa [Nat.add_assoc] using hsp)
      exact h
    · simp only [List.mem_singleton] at hwgA; subst hwgA
      unfold actRankOk objRank wgObjId; dsimp only
      rw [show (5 * Nat.pair wg (8 + 16 * k + j) + 3) % 5 = 3 by omega,
          show (5 * Nat.pair wg (8 + 16 * k + j) + 3) / 5 = Nat.pair wg (8 + 16 * k + j) by omega, Nat.unpair_pair]
      simp only [show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide,
        show ¬(8 + 16 * k + j < 8) by omega, show 8 + 16 * k + j < 8 + 16 * (n - 1) by omega,
        show (8 + 16 * k + j - 8) / 16 = k by omega, show (8 + 16 * k + j - 8) % 16 = j by omega, hj8, ↓reduceIte]; omega
  · exact hw2 8 220 (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega) (by omega) p hpx
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId wgOff; dsimp only
    by_cases hke : k % 2 = 0
    · simp only [hke, ↓reduceIte, show (5 * 48) % 5 = 0 by decide, show (5 * 48) / 5 = 48 by decide,
        show ¬((k / 2 : ℤ) < 0) by omega]
      have htn : ((k / 2 : ℤ)).toNat = k / 2 := by omega
      simp only [htn, show 2 * (k / 2) < n - 1 by omega, show 2 * (k / 2) = k by omega, ↓reduceIte]; split_ifs <;> omega
    · simp only [hke, ↓reduceIte, show (5 * 56) % 5 = 0 by decide, show (5 * 56) / 5 = 56 by decide,
        show ¬((k / 2 : ℤ) < 0) by omega]
      have htn : ((k / 2 : ℤ)).toNat = k / 2 := by omega
      simp only [htn, show 2 * (k / 2) + 1 < n - 1 by omega, show 2 * (k / 2) + 1 = k by omega, ↓reduceIte]; split_ifs <;> omega
  · unfold wgBatch8 at hpx; obtain ⟨j, hj, hpj⟩ := List.mem_flatMap.mp hpx
    have hj8 := List.mem_range.mp hj
    rcases List.mem_append.mp hpj with hsp | hwgA
    · have h := hw2 (9 + j) (260 + 20 * j) (by omega) (by omega) (by omega) (fun _ _ => by congr 1; omega) (by omega) (by omega) (by omega) p
        (by rw [show 20 * k + 10 + (9 + j) = 20 * k + 19 + j by omega, show lBase k + wgOff wg + (260 + 20 * j) = lBase k + wgOff wg + 260 + 20 * j by omega]; exact hsp)
      exact h
    · simp only [List.mem_singleton] at hwgA; subst hwgA
      unfold actRankOk objRank wgObjId; dsimp only
      rw [show (5 * Nat.pair wg (8 + 16 * k + 8 + j) + 3) % 5 = 3 by omega,
          show (5 * Nat.pair wg (8 + 16 * k + 8 + j) + 3) / 5 = Nat.pair wg (8 + 16 * k + 8 + j) by omega, Nat.unpair_pair]
      simp only [show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide,
        show ¬(8 + 16 * k + 8 + j < 8) by omega, show 8 + 16 * k + 8 + j < 8 + 16 * (n - 1) by omega,
        show (8 + 16 * k + 8 + j - 8) / 16 = k by omega, show (8 + 16 * k + 8 + j - 8) % 16 = 8 + j by omega,
        show ¬(8 + j < 8) by omega, show 8 + j - 8 = j by omega, ↓reduceIte]; omega
  · exact hw2 17 425 (by omega) (by omega) (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) p hpx
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank barObjId wgOff lBase; dsimp only
    by_cases h1 : wg = 1
    · simp only [h1, ↓reduceIte, Int.toNat_natCast, show (5 * 3 + 1) % 5 = 1 by decide, show (5 * 3 + 1) / 5 = 3 by decide]; omega
    · simp only [h1, ↓reduceIte, Int.toNat_natCast, show (5 * 2 + 1) % 5 = 1 by decide, show (5 * 2 + 1) / 5 = 2 by decide]; omega
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank wgObjId; dsimp only
    rw [show (5 * Nat.pair wg (8 + 16 * k + 7) + 3) % 5 = 3 by omega,
        show (5 * Nat.pair wg (8 + 16 * k + 7) + 3) / 5 = Nat.pair wg (8 + 16 * k + 7) by omega, Nat.unpair_pair]
    simp only [show ¬(8 + 16 * k + 7 < 8) by omega, show 8 + 16 * k + 7 < 8 + 16 * (n - 1) by omega,
      show (8 + 16 * k + 7 - 8) / 16 = k by omega, show (8 + 16 * k + 7 - 8) % 16 = 7 by omega,
      show (7 : Nat) < 8 by decide, ↓reduceIte]; omega
  · exact hw2 18 470 (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => rfl) (by omega) p hpx
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId wgOff; dsimp only
    by_cases hke : k % 2 = 0
    · simp only [hke, ↓reduceIte, show (5 * 40) % 5 = 0 by decide, show (5 * 40) / 5 = 40 by decide,
        show ¬(((k + 1) / 2 : ℤ) < 0) by omega]
      have htn : (((k + 1) / 2 : ℤ)).toNat = k / 2 := by omega
      rw [htn]; unfold lBase; split_ifs <;> omega
    · simp only [hke, ↓reduceIte, show (5 * 32) % 5 = 0 by decide, show (5 * 32) / 5 = 32 by decide,
        show ¬(((k + 1) / 2 : ℤ) < 0) by omega, show ¬(((k + 1) / 2 : ℤ) = 0) by omega]
      have htn : (((k + 1) / 2 : ℤ)).toNat = k / 2 + 1 := by omega
      rw [htn]; unfold lBase; split_ifs <;> omega
  · simpa using hw3 0 (by decide) p hpx
  · simpa using hw3 1 (by decide) p hpx
  · simpa using hw3 2 (by decide) p hpx
  · simpa using hw3 3 (by decide) p hpx
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank wgObjId; dsimp only
    rw [show (5 * Nat.pair wg (8 + 16 * k + 15) + 3) % 5 = 3 by omega,
        show (5 * Nat.pair wg (8 + 16 * k + 15) + 3) / 5 = Nat.pair wg (8 + 16 * k + 15) by omega, Nat.unpair_pair]
    simp only [show ¬(8 + 16 * k + 15 < 8) by omega, show 8 + 16 * k + 15 < 8 + 16 * (n - 1) by omega,
      show (8 + 16 * k + 15 - 8) / 16 = k by omega, show (8 + 16 * k + 15 - 8) % 16 = 15 by omega,
      show ¬((15 : Nat) < 8) by decide, ↓reduceIte]; omega
  · exact hw2 19 620 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => rfl) p hpx
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId wgOff; dsimp only
    by_cases hke : k % 2 = 0
    · simp only [hke, ↓reduceIte, show (5 * 64) % 5 = 0 by decide, show (5 * 64) / 5 = 64 by decide,
        show ¬((k / 2 : ℤ) < 0) by omega]
      have htn : ((k / 2 : ℤ)).toNat = k / 2 := by omega
      simp only [htn, show 2 * (k / 2) < n - 1 by omega, show 2 * (k / 2) = k by omega, ↓reduceIte]; split_ifs <;> omega
    · simp only [hke, ↓reduceIte, show (5 * 72) % 5 = 0 by decide, show (5 * 72) / 5 = 72 by decide,
        show ¬((k / 2 : ℤ) < 0) by omega]
      have htn : ((k / 2 : ℤ)).toNat = k / 2 := by omega
      simp only [htn, show 2 * (k / 2) + 1 < n - 1 by omega, show 2 * (k / 2) + 1 = k by omega, ↓reduceIte]; split_ifs <;> omega

private theorem consEpilogue_rankedOk (n w wg : Nat) (hn1 : 1 ≤ n) (hw : 4 ≤ w ∧ w < 12)
    (isLead isW4 : Bool) (p : RankedAct) (hp : p ∈ consEpilogue w wg isLead isW4 n) :
    actRankOk n p := by
  unfold consEpilogue at hp; simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨xs, hxs, hpx⟩ := hp
  have hw_id : ∀ (i : Nat), i < 4 → (warpObjId w i) % 5 = 4 ∧ (warpObjId w i) / 5 / 2 ^ 24 = w ∧ (warpObjId w i) / 5 % 2 ^ 24 = i := by
    intro i hi; unfold warpObjId; refine ⟨by omega, by omega, by omega⟩
  have hw2 : ∀ (u off : Nat), u < 10 →
      (u < 8 → off = 250 + 20 * u) → (u = 8 → off = 420) → (u = 9 → off = 450) →
      ∀ q ∈ symPair (warpObjId w 2) (20 * (n - 1) + 10 + u : Nat) (eBase n + off), actRankOk n q := by
    intro u off hu h1 h2 h3 q hq
    unfold symPair at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hdiv : (20 * (n - 1) + 10 + u - 10) / 20 = n - 1 := by omega
    have hmod : (20 * (n - 1) + 10 + u - 10) % 20 = u := by omega
    rcases hq with rfl | rfl <;> (
      unfold actRankOk; dsimp only; rw [objRank_warp2, Int.toNat_natCast]
      simp only [show ¬(20 * (n - 1) + 10 + u < 8) by omega, show ¬(20 * (n - 1) + 10 + u = 8) by omega,
        show ¬(20 * (n - 1) + 10 + u = 9) by omega, hdiv, hmod, show ¬(n - 1 < n - 1) by omega, ↓reduceIte]
      split_ifs
      · have := h1 (by omega); omega
      · have := h2 (by omega); omega
      · have := h3 (by omega); omega)
  have hw3 : ∀ (u : Nat), u < 4 →
      ∀ q ∈ symPair (warpObjId w 3) (4 * (n - 1) + 4 + u : Nat) (eBase n + 500 + 20 * u), actRankOk n q := by
    intro u hu q hq
    unfold symPair at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hdiv : (4 * (n - 1) + 4 + u - 4) / 4 = n - 1 := by omega
    have hmod : (4 * (n - 1) + 4 + u - 4) % 4 = u := by omega
    rcases hq with rfl | rfl <;> (
      unfold actRankOk; dsimp only; rw [objRank_warp3, Int.toNat_natCast]
      simp only [show ¬(4 * (n - 1) + 4 + u < 4) by omega,
        hdiv, hmod, show ¬(n - 1 < n - 1) by omega, ↓reduceIte]; omega)
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; dsimp only; simp only [show (5 * 8) % 5 = 0 by decide, show (5 * 8) / 5 = 8 by decide, show ¬((0 : ℤ) < 0) by decide, ↓reduceIte]; omega
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; dsimp only
    by_cases hne : (n - 1) % 2 = 0
    · simp only [hne, ↓reduceIte, show (5 * 48) % 5 = 0 by decide, show (5 * 48) / 5 = 48 by decide,
        show ¬(((n - 1) / 2 : ℤ) < 0) by omega]
      have htn : (((n - 1) / 2 : ℤ)).toNat = (n - 1) / 2 := by omega
      simp only [htn, show ¬(2 * ((n - 1) / 2) < n - 1) by omega, ↓reduceIte]; omega
    · simp only [hne, ↓reduceIte, show (5 * 56) % 5 = 0 by decide, show (5 * 56) / 5 = 56 by decide,
        show ¬(((n - 1) / 2 : ℤ) < 0) by omega]
      have htn : (((n - 1) / 2 : ℤ)).toNat = (n - 1) / 2 := by omega
      simp only [htn, show ¬(2 * ((n - 1) / 2) + 1 < n - 1) by omega, ↓reduceIte]; omega
  · unfold wgBatch8 at hpx; obtain ⟨j, hj, hpj⟩ := List.mem_flatMap.mp hpx
    have hj8 := List.mem_range.mp hj
    rcases List.mem_append.mp hpj with hsp | hwgA
    · exact hw2 j (250 + 20 * j) (by omega) (fun _ => rfl) (by omega) (by omega) p (by simpa [Nat.add_assoc] using hsp)
    · simp only [List.mem_singleton] at hwgA; subst hwgA
      unfold actRankOk objRank wgObjId; dsimp only
      rw [show (5 * Nat.pair wg (8 + 16 * (n - 1) + j) + 3) % 5 = 3 by omega,
          show (5 * Nat.pair wg (8 + 16 * (n - 1) + j) + 3) / 5 = Nat.pair wg (8 + 16 * (n - 1) + j) by omega, Nat.unpair_pair]
      simp only [show ¬(8 + 16 * (n - 1) + j < 8) by omega, show ¬(8 + 16 * (n - 1) + j < 8 + 16 * (n - 1)) by omega,
        show 8 + 16 * (n - 1) + j - (8 + 16 * (n - 1)) = j by omega, ↓reduceIte]; omega
  · exact hw2 8 420 (by omega) (by omega) (fun _ => rfl) (by omega) p hpx
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank wgObjId; dsimp only
    rw [show (5 * Nat.pair wg (8 + 16 * (n - 1) + 7) + 3) % 5 = 3 by omega,
        show (5 * Nat.pair wg (8 + 16 * (n - 1) + 7) + 3) / 5 = Nat.pair wg (8 + 16 * (n - 1) + 7) by omega, Nat.unpair_pair]
    simp only [show ¬(8 + 16 * (n - 1) + 7 < 8) by omega, show ¬(8 + 16 * (n - 1) + 7 < 8 + 16 * (n - 1)) by omega,
      show 8 + 16 * (n - 1) + 7 - (8 + 16 * (n - 1)) = 7 by omega, ↓reduceIte]; omega
  · exact hw2 9 450 (by omega) (by omega) (by omega) (fun _ => rfl) p hpx
  · cases isLead <;> simp [optL] at hpx; subst hpx
    unfold actRankOk objRank mbarObjId; dsimp only
    by_cases hne : (n - 1) % 2 = 0
    · simp only [hne, ↓reduceIte, show (5 * 64) % 5 = 0 by decide, show (5 * 64) / 5 = 64 by decide,
        show ¬(((n - 1) / 2 : ℤ) < 0) by omega]
      have htn : (((n - 1) / 2 : ℤ)).toNat = (n - 1) / 2 := by omega
      simp only [htn, show ¬(2 * ((n - 1) / 2) < n - 1) by omega, ↓reduceIte]; omega
    · simp only [hne, ↓reduceIte, show (5 * 72) % 5 = 0 by decide, show (5 * 72) / 5 = 72 by decide,
        show ¬(((n - 1) / 2 : ℤ) < 0) by omega]
      have htn : (((n - 1) / 2 : ℤ)).toNat = (n - 1) / 2 := by omega
      simp only [htn, show ¬(2 * ((n - 1) / 2) + 1 < n - 1) by omega, ↓reduceIte]; omega
  · simpa using hw3 0 (by decide) p hpx
  · simpa using hw3 1 (by decide) p hpx
  · simpa using hw3 2 (by decide) p hpx
  · simpa using hw3 3 (by decide) p hpx
  · unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank barObjId; dsimp only; simp only [show (5 * 1 + 1) % 5 = 1 by decide, show (5 * 1 + 1) / 5 = 1 by decide, ↓reduceIte]; omega)
  · simp only [List.mem_singleton] at hpx; subst hpx
    unfold actRankOk objRank barObjId; dsimp only; simp only [show (5 * 1 + 1) % 5 = 1 by decide, show (5 * 1 + 1) / 5 = 1 by decide, show ¬((1 : ℤ) = 0) by decide, ↓reduceIte]; omega
  · cases isW4 <;> simp [optL] at hpx
    unfold symPair at hpx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rcases hpx with rfl | rfl <;> (unfold actRankOk objRank barObjId; dsimp only; simp only [show (5 * 1 + 1) % 5 = 1 by decide, show (5 * 1 + 1) / 5 = 1 by decide, show ¬((1 : ℤ) = 0) by decide, ↓reduceIte]; omega)

private theorem threadProg_rankedOk (n t : Nat) (hn1 : 1 ≤ n) (ht : t < 384 + numCopies n)
    (p : RankedAct) (hp : p ∈ threadProg n t) : actRankOk n p := by
  unfold threadProg at hp
  by_cases h0 : t = 0
  · simp only [h0, ↓reduceIte] at hp
    unfold prodProg at hp; simp only [List.mem_append] at hp
    rcases hp with (h1 | h2) | h3
    · exact prodPrologue_rankedOk n true p h1
    · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp h2
      exact prodIter_rankedOk n true k (List.mem_range.mp hk) p hpk
    · exact prodEpilogue_rankedOk n hn1 true p h3
  · by_cases h32 : t < 32
    · simp only [h0, h32, ↓reduceIte] at hp
      unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (h1 | h2) | h3
      · exact prodPrologue_rankedOk n false p h1
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp h2
        exact prodIter_rankedOk n false k (List.mem_range.mp hk) p hpk
      · exact prodEpilogue_rankedOk n hn1 false p h3
    · by_cases h128 : t < 128
      · simp only [h0, h32, h128, ↓reduceIte] at hp
        unfold idleProg at hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact commonPrefix_rankedOk n (t / 32) p h1
        · unfold symPair at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl <;> (unfold actRankOk objRank barObjId; simp)
      · by_cases h384 : t < 384
        · simp only [h0, h32, h128, h384, ↓reduceIte] at hp
          have hw : 4 ≤ t / 32 ∧ t / 32 < 12 := by omega
          have hwg : (if t < 256 then 1 else 2) = if t / 32 < 8 then 1 else 2 := by split_ifs <;> omega
          unfold consProg at hp; simp only [List.mem_append] at hp
          rcases hp with (h1 | h2) | h3
          · exact consPrologue_rankedOk n (t / 32) (if t < 256 then 1 else 2) hw hwg (t % 32 == 0) p h1
          · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp h2
            exact consIter_rankedOk n (t / 32) (if t < 256 then 1 else 2) hw hwg (t % 32 == 0) k (List.mem_range.mp hk) p hpk
          · exact consEpilogue_rankedOk n (t / 32) (if t < 256 then 1 else 2) hn1 hw (t % 32 == 0) (t < 160) p h3
        · simp only [h0, h32, h128, h384, ↓reduceIte] at hp
          set c := t - 384
          have hc_lt : c < 4 * n + 2 := by unfold numCopies at ht; omega
          unfold copyProg at hp
          by_cases h2 : c < 2
          · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · unfold actRankOk objRank copyObjId; dsimp only
              rw [show (5 * Nat.pair 0 c + 2) % 5 = 2 by omega, show (5 * Nat.pair 0 c + 2) / 5 = Nat.pair 0 c by omega, Nat.unpair_pair]
              simp only [h2, ↓reduceIte]; omega
            · unfold actRankOk objRank mbarObjId; dsimp only; simp only [show (5 * 16) % 5 = 0 by decide, show (5 * 16) / 5 = 16 by decide, show ¬((0 : ℤ) < 0) by decide, ↓reduceIte]; omega
          · by_cases h4 : c < 4
            · simp only [h2, h4, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · unfold actRankOk objRank copyObjId; dsimp only
                rw [show (5 * Nat.pair 0 c + 2) % 5 = 2 by omega, show (5 * Nat.pair 0 c + 2) / 5 = Nat.pair 0 c by omega, Nat.unpair_pair]
                simp only [h2, h4, ↓reduceIte]; omega
              · unfold actRankOk objRank mbarObjId; dsimp only; simp only [show (5 * 0) % 5 = 0 by decide, show (5 * 0) / 5 = 0 by decide, show ¬((0 : ℤ) < 0) by decide, ↓reduceIte]; omega
            · by_cases h4n : c < 4 * n
              · set k := (c - 4) / 4; set j := (c - 4) % 4
                have hk_eq : (c - 4) / 4 = k := rfl
                have hj_eq : (c - 4) % 4 = j := rfl
                have hkn : k < n - 1 := by omega
                by_cases hj : j < 2
                · simp only [h2, h4, h4n, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl
                  · unfold actRankOk objRank copyObjId; dsimp only
                    rw [show (5 * Nat.pair 0 c + 2) % 5 = 2 by omega, show (5 * Nat.pair 0 c + 2) / 5 = Nat.pair 0 c by omega, Nat.unpair_pair]
                    simp only [h2, h4, h4n, hk_eq, hj_eq, hj, ↓reduceIte]; omega
                  · unfold actRankOk objRank mbarObjId; dsimp only
                    by_cases hke : k % 2 = 0
                    · simp only [hke, ↓reduceIte, show (5 * 24) % 5 = 0 by decide, show (5 * 24) / 5 = 24 by decide, show ¬(((k + 1) / 2 : ℤ) < 0) by omega]
                      have htn : (((k + 1) / 2 : ℤ)).toNat = k / 2 := by omega
                      rw [htn, show 2 * (k / 2) = k by omega]; omega
                    · simp only [hke, ↓reduceIte, show (5 * 16) % 5 = 0 by decide, show (5 * 16) / 5 = 16 by decide, show ¬(((k + 1) / 2 : ℤ) < 0) by omega, show ¬(((k + 1) / 2 : ℤ) = 0) by omega]
                      have htn : (((k + 1) / 2 : ℤ)).toNat = k / 2 + 1 := by omega
                      rw [htn, show 2 * (k / 2 + 1) - 1 = k by omega]; omega
                · simp only [h2, h4, h4n, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl
                  · unfold actRankOk objRank copyObjId; dsimp only
                    rw [show (5 * Nat.pair 0 c + 2) % 5 = 2 by omega, show (5 * Nat.pair 0 c + 2) / 5 = Nat.pair 0 c by omega, Nat.unpair_pair]
                    simp only [h2, h4, h4n, hk_eq, hj_eq, hj, ↓reduceIte]; omega
                  · unfold actRankOk objRank mbarObjId; dsimp only
                    by_cases hke : k % 2 = 0
                    · simp only [hke, ↓reduceIte, show (5 * 48) % 5 = 0 by decide, show (5 * 48) / 5 = 48 by decide, show ¬((k / 2 : ℤ) < 0) by omega]
                      have htn : ((k / 2 : ℤ)).toNat = k / 2 := by omega
                      simp only [htn, show 2 * (k / 2) = k by omega, hkn, ↓reduceIte]; omega
                    · simp only [hke, ↓reduceIte, show (5 * 56) % 5 = 0 by decide, show (5 * 56) / 5 = 56 by decide, show ¬((k / 2 : ℤ) < 0) by omega]
                      have htn : ((k / 2 : ℤ)).toNat = k / 2 := by omega
                      simp only [htn, show 2 * (k / 2) + 1 = k by omega, hkn, ↓reduceIte]; omega
              · simp only [h2, h4, h4n, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl
                · unfold actRankOk objRank copyObjId; dsimp only
                  rw [show (5 * Nat.pair 0 c + 2) % 5 = 2 by omega, show (5 * Nat.pair 0 c + 2) / 5 = Nat.pair 0 c by omega, Nat.unpair_pair]
                  simp only [h2, h4, h4n, ↓reduceIte]; omega
                · unfold actRankOk objRank mbarObjId; dsimp only
                  by_cases hne : (n - 1) % 2 = 0
                  · simp only [hne, ↓reduceIte, show (5 * 48) % 5 = 0 by decide, show (5 * 48) / 5 = 48 by decide, show ¬(((n - 1) / 2 : ℤ) < 0) by omega]
                    have htn : (((n - 1) / 2 : ℤ)).toNat = (n - 1) / 2 := by omega
                    simp only [htn, show ¬(2 * ((n - 1) / 2) < n - 1) by omega, ↓reduceIte]; omega
                  · simp only [hne, ↓reduceIte, show (5 * 56) % 5 = 0 by decide, show (5 * 56) / 5 = 56 by decide, show ¬(((n - 1) / 2 : ℤ) < 0) by omega]
                    have htn : (((n - 1) / 2 : ℤ)).toNat = (n - 1) / 2 := by omega
                    simp only [htn, show ¬(2 * ((n - 1) / 2) + 1 < n - 1) by omega, ↓reduceIte]; omega


private theorem syncModel_prog_eq {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    (t : Fin (summary.numSyncThreads L cid M₀ cuts)) :
    (summary.syncModel L cid M₀ cuts).prog t = (threadProg n t.1).map Prod.fst := by
  have h := hths t
  change ((summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2).map Prod.fst = _
  rw [h]; simp [stripRank]

private theorem syncModel_actAt_eq {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (i : Nat) :
    (summary.syncModel L cid M₀ cuts).actAt (t, i) = ((threadProg n t.1)[i]?).map Prod.fst := by
  simp only [SyncModel.actAt, SyncModel.act, syncModel_prog_eq hths t, List.getElem?_map]

private theorem syncPlan_num_eq {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (i : Nat) :
    (summary.syncPlan L cid M₀ cuts).num (t, i) = (((threadProg n t.1)[i]?).map (·.2.1)).getD 0 := by
  have h := hths t
  change ((((summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2)[i]?).map Prod.snd).getD 0 = _
  rw [h]; simp [stripRank, List.getElem?_map, Option.map_map, Function.comp_def]

private theorem noCircularWait_of_ths {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hn1 : 1 ≤ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1)) :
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
    obtain ⟨_, hstrict⟩ := threadProg_strict n t.1 hn1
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
      have hrok := threadProg_rankedOk n t.1 hn1 (hsz ▸ t.2) p (List.mem_of_getElem? hget)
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
        have hrok := threadProg_rankedOk n t.1 hn1 (hsz ▸ t.2) e (List.mem_of_getElem? hget)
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
        have hrok := threadProg_rankedOk n t.1 hn1 (hsz ▸ t.2) e (List.mem_of_getElem? hget)
        simp only [evRank, hi, ↓reduceDIte, hpeq, hpnum]
        simpa [actRankOk, ha] using hrok

/-! ## 3. Exact `summary.allEvaluatedThreads` Characterization (`ths_spec`) -/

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
    rw [evalItemsDyn_eq_evalSimpleOps tid env M₀ iters rest _ hok.2]

private theorem evalItemsDyn_eq_evalSimple (tid : Nat) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (iters : List (Nat × Nat)) :
    ∀ (items : List SyncItemSummary) (st : DynEvalState),
      (items.map toSimple).all simpleItemOk = true →
      evalItemsDyn tid env M₀ iters st items = evalSimple tid env M₀ iters st (items.map toSimple)
  | [], st, _ => by rw [evalItemsDyn]; rfl
  | item :: rest, st, hok => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hok
    have ih := evalItemsDyn_eq_evalSimple tid env M₀ iters rest
    cases item with
    | op s p guard op num =>
      have hop : simpleOpOk (toSimpleOp (.op s p guard op num)) = true := hok.1
      rw [evalItemsDyn_cons_op hop]
      simp only [List.map_cons, toSimple, evalSimple, evalSimpleOne]
      rw [ih _ hok.2]
    | loop depth s p guard trips th body =>
      cases depth with
      | succ d => simp [toSimple, toSimpleOp, simpleItemOk, simpleOpOk] at hok
      | zero =>
        have hbody : (body.map toSimpleOp).all simpleOpOk = true := hok.1
        rw [evalItemsDyn]
        simp only [List.map_cons, toSimple, evalSimple, evalSimpleOne]
        have hbody_eq : ∀ k stAcc, evalItemsDyn tid env M₀ ((0, k) :: iters) stAcc body =
            evalSimpleOps tid env M₀ ((0, k) :: iters) stAcc (body.map toSimpleOp) :=
          fun k stAcc => evalItemsDyn_eq_evalSimpleOps tid env M₀ ((0, k) :: iters) body stAcc hbody
        have hfold_eq : ∀ (ks : List Nat) (acc : List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) × DynEvalState),
            ks.foldl (init := acc) (fun (aAcc, cAcc, stAcc) k =>
              let (bA, bC, stNext) := evalItemsDyn tid env M₀ ((0, k) :: iters) stAcc body
              (aAcc ++ bA, cAcc ++ bC, stNext)) =
            ks.foldl (init := acc) (fun (aAcc, cAcc, stAcc) k =>
              let (bA, bC, stNext) := evalSimpleOps tid env M₀ ((0, k) :: iters) stAcc (body.map toSimpleOp)
              (aAcc ++ bA, cAcc ++ bC, stNext)) := by
          intro ks
          induction ks with
          | nil => intro _; rfl
          | cons k ks ihk =>
            intro acc; rcases acc with ⟨aA, cA, stA⟩
            simp only [List.foldl_cons, hbody_eq k stA]
            exact ihk _
        by_cases hg : (evalInt (iterListEnv env iters) M₀ guard != some 1) = true
        · simp only [hg, ↓reduceIte, ih st hok.2]
        · simp only [hg, Bool.false_eq_true, ↓reduceIte, hfold_eq, ih _ hok.2]

private theorem evalSimple_append (tid : Nat) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (iters : List (Nat × Nat)) (xs ys : List SimpleItem) (st : DynEvalState) :
    evalSimple tid env M₀ iters st (xs ++ ys) =
      let (a1, c1, st1) := evalSimple tid env M₀ iters st xs
      let (a2, c2, st2) := evalSimple tid env M₀ iters st1 ys
      (a1 ++ a2, c1 ++ c2, st2) := by
  induction xs generalizing st with
  | nil => simp [evalSimple]
  | cons x xs ih =>
    simp only [List.cons_append, evalSimple, ih, List.append_assoc]

private theorem evalSimpleOps_append (tid : Nat) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (iters : List (Nat × Nat)) (xs ys : List SimpleOp) (st : DynEvalState) :
    evalSimpleOps tid env M₀ iters st (xs ++ ys) =
      let (a1, c1, st1) := evalSimpleOps tid env M₀ iters st xs
      let (a2, c2, st2) := evalSimpleOps tid env M₀ iters st1 ys
      (a1 ++ a2, c1 ++ c2, st2) := by
  induction xs generalizing st with
  | nil => simp [evalSimpleOps]
  | cons x xs ih =>
    simp only [List.cons_append, evalSimpleOps, ih, List.append_assoc]

private def prependRes (a : List (SyncAct × ℤ)) (c : List (List (SyncAct × ℤ)))
    (r : List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) × DynEvalState) :
    List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) × DynEvalState :=
  (a ++ r.1, c ++ r.2.1, r.2.2)

@[simp] private theorem prependRes_mk (a c a' c' st) :
    prependRes a c (a', c', st) = (a ++ a', c ++ c', st) := rfl

@[simp] private theorem prependRes_comp (a1 c1 a2 c2 r) :
    prependRes a1 c1 (prependRes a2 c2 r) = prependRes (a1 ++ a2) (c1 ++ c2) r := by
  rcases r with ⟨rA, rC, st⟩; simp [prependRes, List.append_assoc]

private theorem evalSimpleOps_nil {tid : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {iters : List (Nat × Nat)} {st : DynEvalState} :
    evalSimpleOps tid env M₀ iters st [] = ([], [], st) := rfl

private theorem evalSimpleOps_cons_warp {tid idx r : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {iters : List (Nat × Nat)} {sc wi : List (Nat × Nat)} {cs : Nat}
    {wc : List (Nat × List Nat)} {mw : List (Nat × ℤ)} {rest : List SimpleOp}
    (hr : (sc.lookup (warpObjId (tid / 32) idx)).getD 0 = r) :
    evalSimpleOps tid env M₀ iters ⟨sc, cs, wi, wc, mw⟩ (.warp idx :: rest) =
      prependRes [(.contrib (warpObjId (tid / 32) idx) 1, (r : ℤ)),
                  (.waitRound (warpObjId (tid / 32) idx), (r : ℤ))] []
        (evalSimpleOps tid env M₀ iters
          ⟨updateAssoc (warpObjId (tid / 32) idx) (r + 1) sc, cs, wi, wc, mw⟩ rest) := by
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
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)}
    {sc wi : List (Nat × Nat)} {cs : Nat} {wc : List (Nat × List Nat)} {mw : List (Nat × ℤ)} {rest : List SimpleOp}
    (hg : evalInt (iterListEnv env iters) M₀ guard = some 1)
    (hp : evalInt (iterListEnv env iters) M₀ par = some (p : ℤ)) (hp2 : p < 2)
    (hprev : (mw.lookup b).getD (-1) = prev)
    (hph : (if (p : ℤ) = prev % 2 then prev else prev + 1) = ph) :
    evalSimpleOps tid env M₀ iters ⟨sc, cs, wi, wc, mw⟩ (.mbarWait b guard par :: rest) =
      prependRes [(.waitParity (mbarObjId b) p, ph)] []
        (evalSimpleOps tid env M₀ iters
          ⟨sc, cs, wi, wc, updateAssoc b ph mw⟩ rest) := by
  have hmod : (((p : ℤ) % 2).toNat) = p := by omega
  simp only [evalSimpleOps, evalSimpleOp, prependRes, hg, hp, Option.getD_some, hmod, hprev,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hph]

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
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)}
    {sc wi : List (Nat × Nat)} {cs : Nat} {wc : List (Nat × List Nat)} {mw : List (Nat × ℤ)} {rest : List SimpleOp}
    (hg : evalInt (iterListEnv env iters) M₀ guard = some 1)
    (hb : evalInt (iterListEnv env iters) M₀ bt = some (bytes : ℤ)) (hbp : 1 ≤ bytes)
    (hn : evalInt (iterListEnv env iters) M₀ num = some nVal) :
    evalSimpleOps tid env M₀ iters ⟨sc, cs, wi, wc, mw⟩ (.tmaLoad b guard bt num :: rest) =
      prependRes [(.contrib (copyObjId (Nat.pair tid cs)) 1, 0)]
        [[(.waitParity (copyObjId (Nat.pair tid cs)) 0, 0),
          (.contrib (mbarObjId b) bytes, nVal)]]
        (evalSimpleOps tid env M₀ iters ⟨sc, cs + 1, wi, wc, mw⟩ rest) := by
  have hmax : max 1 bytes = bytes := Nat.max_eq_right hbp
  simp only [evalSimpleOps, evalSimpleOp, prependRes, hg, hb, hn, Option.getD_some, Int.toNat_natCast, hmax,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

private theorem evalSimpleOps_cons_wgCommit {tid wg r : Nat} {csL : List Nat}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)}
    {sc wi : List (Nat × Nat)} {cs : Nat} {wc : List (Nat × List Nat)} {mw : List (Nat × ℤ)} {rest : List SimpleOp}
    (hr : (wi.lookup wg).getD 0 = r)
    (hcs : (wc.lookup wg).getD [] = csL) :
    evalSimpleOps tid env M₀ iters ⟨sc, cs, wi, wc, mw⟩ (.wgCommit wg :: rest) =
      evalSimpleOps tid env M₀ iters ⟨sc, cs, wi, updateAssoc wg (r :: csL) wc, mw⟩ rest := by
  simp only [evalSimpleOps, evalSimpleOp, hr, hcs, List.nil_append]

private theorem evalSimpleOps_cons_wgWait {tid wg keep m : Nat} {csL : List Nat}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)}
    {sc wi : List (Nat × Nat)} {cs : Nat} {wc : List (Nat × List Nat)} {mw : List (Nat × ℤ)} {rest : List SimpleOp}
    (hcs : (wc.lookup wg).getD [] = csL) (hget : csL[keep]? = some (m + 1)) :
    evalSimpleOps tid env M₀ iters ⟨sc, cs, wi, wc, mw⟩ (.wgWait wg keep :: rest) =
      prependRes [(.waitParity (wgObjId wg m) 0, 0)] []
        (evalSimpleOps tid env M₀ iters ⟨sc, cs, wi, wc, mw⟩ rest) := by
  simp only [evalSimpleOps, evalSimpleOp, prependRes, hcs, hget, Nat.add_sub_cancel, gt_iff_lt,
    Nat.succ_pos, ↓reduceIte]

private theorem lookup_updateAssoc_self {α : Type} (k : Nat) (v : α) (xs : List (Nat × α)) :
    (updateAssoc k v xs).lookup k = some v := by
  simp [updateAssoc, List.lookup]

private theorem lookup_updateAssoc_ne {α : Type} {k₁ k₂ : Nat} (hne : k₁ ≠ k₂) (v : α)
    (xs : List (Nat × α)) :
    (updateAssoc k₁ v xs).lookup k₂ = xs.lookup k₂ := by
  have h1 : (k₂ == k₁) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [updateAssoc, List.lookup, h1]
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h : hd.1 = k₁
    · have hb : (! (hd.1 == k₁)) = false := by simp [h]
      have hb2 : (k₂ == hd.1) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [List.filter, hb, List.lookup, hb2]; exact ih
    · have hb : (! (hd.1 == k₁)) = true := by simp [h]
      simp only [List.filter, hb, List.lookup]
      cases k₂ == hd.1 <;> [exact ih; rfl]

private theorem iterListEnv_nil (env : Var → Option (Val ℝ)) : iterListEnv env [] = env := by
  funext v; cases v <;> simp [iterListEnv]

private theorem foldl_range_step (m : Nat) (st0 : DynEvalState)
    (step : DynEvalState → Nat → List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) × DynEvalState)
    (inv : Nat → DynEvalState → Prop) (fA : Nat → List (SyncAct × ℤ)) (fC : Nat → List (List (SyncAct × ℤ)))
    (h0 : inv 0 st0)
    (hstep : ∀ k < m, ∀ st, inv k st →
      ∃ st', step st k = (fA k, fC k, st') ∧ inv (k + 1) st') :
    ∃ stEnd,
      (List.range m).foldl (init := ([], [], st0)) (fun (aA, cA, stA) k =>
        let (bA, bC, stN) := step stA k
        (aA ++ bA, cA ++ bC, stN)) =
        ((List.range m).flatMap fA, (List.range m).flatMap fC, stEnd) ∧
      inv m stEnd := by
  induction m with
  | zero => exact ⟨st0, by simp, h0⟩
  | succ m' ih =>
    obtain ⟨stM, hfold, hinvM⟩ := ih (fun k hk => hstep k (by omega))
    obtain ⟨stE, hstM, hinvE⟩ := hstep m' (by omega) stM hinvM
    refine ⟨stE, ?_, hinvE⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold]
    simp only [hstM, List.flatMap_append, List.flatMap_singleton]

private theorem stripRank_nil : stripRank [] = [] := rfl

private theorem stripRank_cons (x : RankedAct) (xs : List RankedAct) :
    stripRank (x :: xs) = (x.1, x.2.1) :: stripRank xs := rfl

private theorem stripRank_append (xs ys : List RankedAct) :
    stripRank (xs ++ ys) = stripRank xs ++ stripRank ys := List.map_append

private theorem stripRank_flatMap {α : Type} (xs : List α) (f : α → List RankedAct) :
    stripRank (xs.flatMap f) = xs.flatMap (fun x => stripRank (f x)) := List.map_flatMap

private theorem stripRank_flatten (xss : List (List RankedAct)) :
    stripRank xss.flatten = (xss.map stripRank).flatten := by
  induction xss with
  | nil => rfl
  | cons xs rest ih => simp [List.flatten_cons, stripRank_append, ih]

private theorem stripRank_optL (b : Bool) (xs : List RankedAct) :
    stripRank (optL b xs) = if b then stripRank xs else [] := by
  cases b <;> rfl

private theorem stripRank_symPair (o : Nat) (r : ℤ) (mid : Nat) :
    stripRank (symPair o r mid) = [(.contrib o 1, r), (.waitRound o, r)] := rfl

private def prodLoopBodyS (isLead : Bool) : List SimpleOp :=
  List.flatten ([
    [ .mbarWait 32 t14 t18, .mbarWait 40 t19 t18, .warp 1 ],
    if isLead then
      [ .mbarArrive 16 (.app2 (.setp .eq ⟨.s, .w64⟩) t21 (.const 16)) t23,
        .mbarArrive 24 (.app2 (.setp .eq ⟨.s, .w64⟩) t21 (.const 24)) t24 ]
    else [],
    [ .warp 1 ],
    if isLead then
      [ .tmaLoad 16 t30 (.var (.tmapBytes 256)) t23,
        .tmaLoad 24 t31 (.var (.tmapBytes 256)) t24 ]
    else [],
    [ .warp 1 ],
    if isLead then
      [ .tmaLoad 16 t30 (.var (.tmapBytes 256)) t23,
        .tmaLoad 24 t31 (.var (.tmapBytes 256)) t24 ]
    else [],
    [ .mbarWait 64 t35 t16, .mbarWait 72 t36 t16, .warp 1 ],
    if isLead then
      [ .mbarArrive 48 (.app2 (.setp .eq ⟨.s, .w64⟩) t38 (.const 48)) t24,
        .mbarArrive 56 (.app2 (.setp .eq ⟨.s, .w64⟩) t38 (.const 56)) t22 ]
    else [],
    [ .warp 1 ],
    if isLead then
      [ .tmaLoad 48 t41 (.var (.tmapBytes 384)) t24,
        .tmaLoad 56 t42 (.var (.tmapBytes 384)) t22 ]
    else [],
    [ .warp 1 ],
    if isLead then
      [ .tmaLoad 48 t41 (.var (.tmapBytes 384)) t24,
        .tmaLoad 56 t42 (.var (.tmapBytes 384)) t22 ]
    else []
  ] : List (List SimpleOp))

private def prodPreOps (isLead : Bool) : List SimpleOp :=
  List.flatten ([
    [ .warp 0, .warp 0, .warp 0,
      .warp 1, .warp 1, .warp 1, .warp 1, .warp 1, .warp 1,
      .barSync 0 (.const 0),
      .mbarWait 32 (.const 1) (.const 1), .warp 1 ],
    if isLead then [ .mbarArrive 16 (.const 1) (.const 0) ] else [],
    [ .warp 1 ],
    if isLead then [ .tmaLoad 16 (.const 1) (.var (.tmapBytes 256)) (.const 0) ] else [],
    [ .warp 1 ],
    if isLead then [ .tmaLoad 16 (.const 1) (.var (.tmapBytes 256)) (.const 0) ] else [],
    [ .mbarWait 8 (.const 1) (.const 1), .warp 1 ],
    if isLead then [ .mbarArrive 0 (.const 1) (.const 0) ] else [],
    [ .warp 1 ],
    if isLead then [ .tmaLoad 0 (.const 1) (.var (.tmapBytes 128)) (.const 0) ] else [],
    [ .warp 1 ],
    if isLead then [ .tmaLoad 0 (.const 1) (.var (.tmapBytes 128)) (.const 0) ] else []
  ] : List (List SimpleOp))

private def prodPostOps (isLead : Bool) : List SimpleOp :=
  List.flatten ([
    [ .mbarWait 64 t50 t53, .mbarWait 72 t54 t53, .warp 1 ],
    if isLead then [ .mbarArrive 48 t50 t61, .mbarArrive 56 t54 t62 ] else [],
    [ .warp 1 ],
    if isLead then [ .tmaLoad 48 t50 (.var (.tmapBytes 384)) t61, .tmaLoad 56 t54 (.var (.tmapBytes 384)) t62 ] else [],
    [ .warp 1 ],
    if isLead then [ .tmaLoad 48 t50 (.var (.tmapBytes 384)) t61, .tmaLoad 56 t54 (.var (.tmapBytes 384)) t62 ] else [],
    [ .mbarWait 64 t69 t70, .mbarWait 72 t71 t70,
      .mbarWait 64 t75 t76, .mbarWait 72 t77 t76 ]
  ] : List (List SimpleOp))

private def prodGroupS (isLead : Bool) : List SimpleItem :=
  (prodPreOps isLead).map SimpleItem.op ++ [ .loop0 t4 t7 (prodLoopBodyS isLead) ] ++ (prodPostOps isLead).map SimpleItem.op

private def idleGroupS : List SimpleItem :=
  ([ .warp 0, .warp 0, .warp 0, .barSync 0 (.const 0) ] : List SimpleOp).map SimpleItem.op

private def wgBatch8S (wg : Nat) : List SimpleOp :=
  [ .warp 2, .wgIssue wg, .warp 2, .wgIssue wg, .warp 2, .wgIssue wg, .warp 2, .wgIssue wg,
    .warp 2, .wgIssue wg, .warp 2, .wgIssue wg, .warp 2, .wgIssue wg, .warp 2, .wgIssue wg ]

private def consLoopP1 (wg : Nat) : List SimpleOp :=
  [ .mbarWait 16 t30 t80, .mbarWait 24 t31 t80,
    .barSync (if wg = 1 then 2 else 3) (.var (.iter 0)) ]

private def consLoopP2 (wg : Nat) : List SimpleOp :=
  [ .warp 2, .wgCommit wg, .mbarWait 48 t41 t15, .mbarWait 56 t42 t15 ]

private def consLoopP3 (wg : Nat) (isLead : Bool) : List SimpleOp :=
  List.flatten ([
    [ .warp 2, .wgCommit wg,
      .barArrive (if wg = 1 then 3 else 2) (if wg = 1 then .var (.iter 0) else t138),
      .wgWait wg 1, .warp 2 ],
    if isLead then [ .mbarArrive 32 t105 t23, .mbarArrive 40 t106 t24 ] else [],
    [ .warp 3, .warp 3, .warp 3, .warp 3, .wgWait wg 0, .warp 2 ],
    if isLead then [ .mbarArrive 64 t113 t24, .mbarArrive 72 t114 t22 ] else []
  ] : List (List SimpleOp))

private def consLoopBodyS (wg : Nat) (isLead : Bool) : List SimpleOp :=
  consLoopP1 wg ++ wgBatch8S wg ++ consLoopP2 wg ++ wgBatch8S wg ++ consLoopP3 wg isLead

private def consPreA (wg : Nat) : List SimpleOp :=
  List.flatten ([
    [ .warp 0, .warp 0, .warp 0, .barSync 0 (.const 0), .warp 0 ],
    if wg = 1 then [ .barArrive 2 (.const 0) ] else [],
    [ .mbarWait 0 (.const 1) (.const 0), .mbarWait 16 (.const 1) (.const 0) ]
  ] : List (List SimpleOp))

private def consPreB (wg : Nat) (isLead : Bool) : List SimpleOp :=
  List.flatten ([
    [ .warp 2, .wgCommit wg, .wgWait wg 0, .warp 2 ],
    if isLead then [ .mbarArrive 32 (.const 1) (.const 0) ] else [],
    [ .warp 3, .warp 3, .warp 3, .warp 3 ]
  ] : List (List SimpleOp))

private def consEpA (isLead : Bool) : List SimpleOp :=
  List.flatten ([
    if isLead then [ .mbarArrive 8 (.const 1) (.const 0) ] else [],
    [ .mbarWait 48 t116 t117, .mbarWait 56 t118 t117 ]
  ] : List (List SimpleOp))

private def consEpBHead (wg : Nat) (isLead : Bool) : List SimpleOp :=
  List.flatten ([
    [ .warp 2, .wgCommit wg, .wgWait wg 0, .warp 2 ],
    if isLead then [ .mbarArrive 64 t116 t131, .mbarArrive 72 t118 t132 ] else []
  ] : List (List SimpleOp))

private def consEpBTail (isW4 : Bool) : List SimpleOp :=
  List.flatten ([
    [ .warp 3, .warp 3, .warp 3, .warp 3, .barSync 1 (.const 0), .barArrive 1 (.const 1) ],
    if isW4 then [ .barSync 1 (.const 1) ] else []
  ] : List (List SimpleOp))

private def consGroupS (wg : Nat) (isLead isW4 : Bool) : List SimpleItem :=
  (consPreA wg ++ wgBatch8S wg ++ consPreB wg isLead).map SimpleItem.op ++
  [ .loop0 t79 t7 (consLoopBodyS wg isLead) ] ++
  (consEpA isLead ++ wgBatch8S wg ++ (consEpBHead wg isLead ++ consEpBTail isW4)).map SimpleItem.op

private theorem g0_simple : (summary.groups[0]!).items.map toSimple = prodGroupS true := rfl
private theorem g1_simple : (summary.groups[1]!).items.map toSimple = prodGroupS false := rfl
private theorem g2_simple : (summary.groups[2]!).items.map toSimple = idleGroupS := rfl
private theorem g3_simple : (summary.groups[3]!).items.map toSimple = consGroupS 1 true true := rfl
private theorem g4_simple : (summary.groups[4]!).items.map toSimple = consGroupS 1 false true := rfl
private theorem g5_simple : (summary.groups[5]!).items.map toSimple = consGroupS 1 true false := rfl
private theorem g6_simple : (summary.groups[6]!).items.map toSimple = consGroupS 1 false false := rfl
private theorem g7_simple : (summary.groups[7]!).items.map toSimple = consGroupS 2 true false := rfl
private theorem g8_simple : (summary.groups[8]!).items.map toSimple = consGroupS 2 false false := rfl

private theorem g0_ok : ((summary.groups[0]!).items.map toSimple).all simpleItemOk = true := by rw [g0_simple]; rfl
private theorem g1_ok : ((summary.groups[1]!).items.map toSimple).all simpleItemOk = true := by rw [g1_simple]; rfl
private theorem g2_ok : ((summary.groups[2]!).items.map toSimple).all simpleItemOk = true := by rw [g2_simple]; rfl
private theorem g3_ok : ((summary.groups[3]!).items.map toSimple).all simpleItemOk = true := by rw [g3_simple]; rfl
private theorem g4_ok : ((summary.groups[4]!).items.map toSimple).all simpleItemOk = true := by rw [g4_simple]; rfl
private theorem g5_ok : ((summary.groups[5]!).items.map toSimple).all simpleItemOk = true := by rw [g5_simple]; rfl
private theorem g6_ok : ((summary.groups[6]!).items.map toSimple).all simpleItemOk = true := by rw [g6_simple]; rfl
private theorem g7_ok : ((summary.groups[7]!).items.map toSimple).all simpleItemOk = true := by rw [g7_simple]; rfl
private theorem g8_ok : ((summary.groups[8]!).items.map toSimple).all simpleItemOk = true := by rw [g8_simple]; rfl

private def grpThreadsList : List (List Nat) :=
  [ [0],
    (List.range 31).map (· + 1),
    (List.range 96).map (· + 32),
    [128],
    (List.range 31).map (· + 129),
    [160, 192, 224],
    ((List.range 96).map (· + 160)).filter (fun x => x % 32 != 0),
    [256, 288, 320, 352],
    ((List.range 128).map (· + 256)).filter (fun x => x % 32 != 0) ]

private theorem summary_groups_eq :
    summary.groups = [summary.groups[0]!, summary.groups[1]!, summary.groups[2]!,
      summary.groups[3]!, summary.groups[4]!, summary.groups[5]!,
      summary.groups[6]!, summary.groups[7]!, summary.groups[8]!] := rfl

private theorem grpThreads_eq0 : (summary.groups[0]!).threads = grpThreadsList[0]! := rfl
private theorem grpThreads_eq1 : (summary.groups[1]!).threads = grpThreadsList[1]! := rfl
private theorem grpThreads_eq2 : (summary.groups[2]!).threads = grpThreadsList[2]! := rfl
private theorem grpThreads_eq3 : (summary.groups[3]!).threads = grpThreadsList[3]! := rfl
private theorem grpThreads_eq4 : (summary.groups[4]!).threads = grpThreadsList[4]! := rfl
private theorem grpThreads_eq5 : (summary.groups[5]!).threads = grpThreadsList[5]! := rfl
private theorem grpThreads_eq6 : (summary.groups[6]!).threads = grpThreadsList[6]! := rfl
private theorem grpThreads_eq7 : (summary.groups[7]!).threads = grpThreadsList[7]! := rfl
private theorem grpThreads_eq8 : (summary.groups[8]!).threads = grpThreadsList[8]! := rfl

private theorem contains_range_add (m a t : Nat) :
    ((List.range m).map (· + a)).contains t = decide (a ≤ t ∧ t < a + m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_eq_mem, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨t - a, by omega, by omega⟩

private theorem contains_range_add_filter_ne32 (m a t : Nat) :
    (((List.range m).map (· + a)).filter (fun x => x % 32 != 0)).contains t =
      decide (a ≤ t ∧ t < a + m ∧ t % 32 ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_eq_mem, List.mem_filter, List.mem_map, List.mem_range, bne_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hne⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨t - a, by omega, by omega⟩, h3⟩

private theorem find_group_eq (t : Nat) (ht : t < 384) :
    summary.groups.find? (fun g => g.threads.contains t) =
      some (if t = 0 then summary.groups[0]!
            else if t < 32 then summary.groups[1]!
            else if t < 128 then summary.groups[2]!
            else if t = 128 then summary.groups[3]!
            else if t < 160 then summary.groups[4]!
            else if t < 256 ∧ t % 32 = 0 then summary.groups[5]!
            else if t < 256 then summary.groups[6]!
            else if t % 32 = 0 then summary.groups[7]!
            else summary.groups[8]!) := by
  conv_lhs => rw [summary_groups_eq]
  simp only [List.find?_cons, List.find?_nil,
    grpThreads_eq0, grpThreads_eq1, grpThreads_eq2, grpThreads_eq3, grpThreads_eq4,
    grpThreads_eq5, grpThreads_eq6, grpThreads_eq7, grpThreads_eq8]
  have h0 : (grpThreadsList[0]!).contains t = decide (t = 0) := by
    apply Bool.eq_iff_iff.mpr; simp [grpThreadsList]
  have h1 : (grpThreadsList[1]!).contains t = decide (1 ≤ t ∧ t < 32) :=
    contains_range_add 31 1 t
  have h2 : (grpThreadsList[2]!).contains t = decide (32 ≤ t ∧ t < 128) :=
    contains_range_add 96 32 t
  have h3 : (grpThreadsList[3]!).contains t = decide (t = 128) := by
    apply Bool.eq_iff_iff.mpr; simp [grpThreadsList]
  have h4 : (grpThreadsList[4]!).contains t = decide (129 ≤ t ∧ t < 160) :=
    contains_range_add 31 129 t
  have h5 : (grpThreadsList[5]!).contains t = decide (160 ≤ t ∧ t < 256 ∧ t % 32 = 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [grpThreadsList, List.getElem!_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]; omega
  have h6 : (grpThreadsList[6]!).contains t = decide (160 ≤ t ∧ t < 256 ∧ t % 32 ≠ 0) :=
    contains_range_add_filter_ne32 96 160 t
  have h7 : (grpThreadsList[7]!).contains t = decide (256 ≤ t ∧ t < 384 ∧ t % 32 = 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [grpThreadsList, List.getElem!_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]; omega
  have h8 : (grpThreadsList[8]!).contains t = decide (256 ≤ t ∧ t < 384 ∧ t % 32 ≠ 0) :=
    contains_range_add_filter_ne32 128 256 t
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  by_cases c0 : t = 0
  · simp [c0]
  · by_cases c1 : t < 32
    · simp [c0, c1, show 1 ≤ t by omega]
    · by_cases c2 : t < 128
      · simp [c0, c1, c2, show 32 ≤ t by omega]
      · by_cases c3 : t = 128
        · simp [c0, c1, c2, c3]
        · by_cases c4 : t < 160
          · simp [c0, c1, c2, c3, c4, show 129 ≤ t by omega]
          · by_cases c5 : t < 256
            · by_cases cm : t % 32 = 0
              · simp [c0, c1, c2, c3, c4, c5, cm, show 160 ≤ t by omega]
              · simp [c0, c1, c2, c3, c4, c5, cm, show 160 ≤ t by omega]
            · by_cases cm : t % 32 = 0
              · simp [c0, c1, c2, c3, c4, c5, cm, ht, show 256 ≤ t by omega]
              · simp [c0, c1, c2, c3, c4, c5, cm, ht, show 256 ≤ t by omega]

private theorem eval_wgBatch8S {tid wg : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {iters : List (Nat × Nat)} {st : DynEvalState} {wOff gOff rk0 : Nat}
    (hw2 : (st.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = wOff)
    (hwg : (st.wgIssued.lookup wg).getD 0 = gOff) :
    ∃ st', evalSimpleOps tid env M₀ iters st (wgBatch8S wg) =
      (stripRank (wgBatch8 (tid / 32) wg rk0 wOff gOff), [], st') ∧
      (∀ o, o ≠ warpObjId (tid / 32) 2 → st'.symCnts.lookup o = st.symCnts.lookup o) ∧
      (st'.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = wOff + 8 ∧
      st'.wgIssued.lookup wg = some (gOff + 8) ∧
      st'.wgCommits = st.wgCommits ∧ st'.mbarWaitLast = st.mbarWaitLast ∧ st'.copySeq = st.copySeq := by
  have hstep1 : ∀ (st1 : DynEvalState) (w1 g1 : Nat),
      (st1.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = w1 →
      (st1.wgIssued.lookup wg).getD 0 = g1 →
      ∃ st2, evalSimpleOps tid env M₀ iters st1 [.warp 2, .wgIssue wg] =
        ([(.contrib (warpObjId (tid / 32) 2) 1, (w1 : ℤ)),
          (.waitRound (warpObjId (tid / 32) 2), (w1 : ℤ)),
          (.contrib (wgObjId wg g1) 1, 0)], [], st2) ∧
        (∀ o, o ≠ warpObjId (tid / 32) 2 → st2.symCnts.lookup o = st1.symCnts.lookup o) ∧
        (st2.symCnts.lookup (warpObjId (tid / 32) 2)).getD 0 = w1 + 1 ∧
        (st2.wgIssued.lookup wg).getD 0 = g1 + 1 ∧
        st2.wgIssued.lookup wg = some (g1 + 1) ∧
        st2.wgCommits = st1.wgCommits ∧ st2.mbarWaitLast = st1.mbarWaitLast ∧ st2.copySeq = st1.copySeq := by
    intro st1 w1 g1 h1 h2
    refine ⟨{ st1 with
        symCnts := updateAssoc (warpObjId (tid / 32) 2) (w1 + 1) st1.symCnts,
        wgIssued := updateAssoc wg (g1 + 1) st1.wgIssued }, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp only [evalSimpleOps, evalSimpleOp, h1, h2, List.append_nil, List.cons_append, List.nil_append]
    · intro o hne; exact lookup_updateAssoc_ne hne.symm _ _
    · simp [lookup_updateAssoc_self]
    · simp [lookup_updateAssoc_self]
    · simp [lookup_updateAssoc_self]
  let step2 : List SimpleOp := [.warp 2, .wgIssue wg]
  have hsplit : wgBatch8S wg = step2 ++ step2 ++ step2 ++ step2 ++ step2 ++ step2 ++ step2 ++ step2 := rfl
  rw [hsplit]
  simp only [evalSimpleOps_append]
  obtain ⟨s1, hs1, ho1, hw_1, hg_1, _, hc1, hm1, hcs1⟩ := hstep1 st wOff gOff hw2 hwg
  obtain ⟨s2, hs2, ho2, hw_2, hg_2, _, hc2, hm2, hcs2⟩ := hstep1 s1 (wOff + 1) (gOff + 1) hw_1 hg_1
  obtain ⟨s3, hs3, ho3, hw_3, hg_3, _, hc3, hm3, hcs3⟩ := hstep1 s2 (wOff + 2) (gOff + 2) hw_2 hg_2
  obtain ⟨s4, hs4, ho4, hw_4, hg_4, _, hc4, hm4, hcs4⟩ := hstep1 s3 (wOff + 3) (gOff + 3) hw_3 hg_3
  obtain ⟨s5, hs5, ho5, hw_5, hg_5, _, hc5, hm5, hcs5⟩ := hstep1 s4 (wOff + 4) (gOff + 4) hw_4 hg_4
  obtain ⟨s6, hs6, ho6, hw_6, hg_6, _, hc6, hm6, hcs6⟩ := hstep1 s5 (wOff + 5) (gOff + 5) hw_5 hg_5
  obtain ⟨s7, hs7, ho7, hw_7, hg_7, _, hc7, hm7, hcs7⟩ := hstep1 s6 (wOff + 6) (gOff + 6) hw_6 hg_6
  obtain ⟨s8, hs8, ho8, hw_8, _, hg_8s, hc8, hm8, hcs8⟩ := hstep1 s7 (wOff + 7) (gOff + 7) hw_7 hg_7
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  refine ⟨s8, ?_, ?_, by omega, by simpa only [Nat.add_assoc] using hg_8s,
    by rw [hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1],
    by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    by rw [hcs8, hcs7, hcs6, hcs5, hcs4, hcs3, hcs2, hcs1]⟩
  · unfold wgBatch8
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, stripRank_append, stripRank_symPair,
      List.cons_append, List.nil_append, Nat.add_zero, Nat.add_assoc]
    rfl
  · intro o hne
    rw [ho8 o hne, ho7 o hne, ho6 o hne, ho5 o hne, ho4 o hne, ho3 o hne, ho2 o hne, ho1 o hne]

private theorem eval_tmapBytes {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {t : Nat}
    {m : TensorMap} {off : Nat} {iters : List (Nat × Nat)}
    (hm : L.tmaps off = some m) (hb : m.box.foldl (· * ·) 1 * m.elem.bytes = 16384) :
    evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ (.var (.tmapBytes off)) = some 16384 := by
  have hno : ∀ it : List (Nat × Nat), iterListEnv (cutThreadEnv cuts L cid t) it (.tmapBytes off) =
      cutThreadEnv cuts L cid t (.tmapBytes off) := by
    intro it; induction it with
    | nil => rfl
    | cons hd tl ih => simp [iterListEnv, ih]
  simp only [evalInt, SymTerm.evalVal, hno, cutThreadEnv, withCutVal, threadEnv, hm, Option.map_some, hb]; rfl

private theorem exists_triple_eq {α β γ : Type} {a1 a2 : α} {b1 b2 : β} {c : γ} {P : γ → Prop}
    (h : (a1, b1, c) = (a2, b2, c)) (hp : P c) :
    ∃ x, (a1, b1, c) = (a2, b2, x) ∧ P x := ⟨c, h, hp⟩

private theorem exists_triple_eq2 {α β γ : Type} {a1 a2 : α} {b1 b2 : β} {c : γ}
    (h : (a1, b1) = (a2, b2)) :
    ∃ x, (a1, b1, c) = (a2, b2, x) := ⟨c, by cases h; rfl⟩

private theorem eval_prodPost {L : Launch ℝ} {M₀ : Mem ℝ} {sz : (memSpec (𝕜 := ℝ)).Sizes}
    {cuts : CutVal} {cid : Dim3} {t : Nat} {z16 : ℤ} {isLead : Bool}
    (hSafe : SafeTmaLaunch L M₀ sz)
    (hp16 : cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int z16))
    (hz_lo : 1 ≤ z16) (hz_hi : z16 < 2 ^ 31)
    (hlead : isLead = true → t = 0)
    (ht32 : t < 32)
    (st2 : DynEvalState)
    (hw1 : (st2.symCnts.lookup (warpObjId 0 1)).getD 0 = 12 + 6 * ((((z16 + 127) / 128).toNat) - 1))
    (hm32 : (st2.mbarWaitLast.lookup 32).getD (-1) = (((((z16 + 127) / 128).toNat) - 1) / 2 : Nat) - 1)
    (hm40 : (st2.mbarWaitLast.lookup 40).getD (-1) = (((((z16 + 127) / 128).toNat) - 1 - 1) / 2 : Nat) - 1)
    (hm64 : (st2.mbarWaitLast.lookup 64).getD (-1) = (((((z16 + 127) / 128).toNat) - 1 - 1) / 2 : Nat) - 1)
    (hm72 : (st2.mbarWaitLast.lookup 72).getD (-1) = (((((z16 + 127) / 128).toNat) - 1 - 2) / 2 : Nat) - 1)
    (hcs : isLead = true → st2.copySeq = 4 * (((z16 + 127) / 128).toNat)) :
    ∃ st3,
      evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] st2 (prodPostOps isLead) =
        (stripRank (prodEpilogue isLead (((z16 + 127) / 128).toNat)),
         if isLead then (List.range 2).map (fun j => stripRank (copyProg (((z16 + 127) / 128).toNat) (4 * (((z16 + 127) / 128).toNat) + j))) else [],
         st3) := by
  set n := ((z16 + 127) / 128).toNat
  have ho : OuterVals (cutThreadEnv cuts L cid t) M₀ n := eval_outerVals (M₀ := M₀) hp16 hz_lo hz_hi
  have hn1 : 1 ≤ n := by omega
  have hdiv : t / 32 = 0 := by omega
  obtain ⟨_, _, ⟨mV, hmV, hbV⟩⟩ := hSafe
  have hbtV : ∀ iters, evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ (.var (.tmapBytes 384)) = some 16384 :=
    fun _ => eval_tmapBytes hmV hbV
  let postOps := prodPostOps isLead
  change ∃ st3, evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] st2 postOps = _
  rcases st2 with ⟨sc, cs, wi, wc, mw⟩
  dsimp only at hw1 hm32 hm40 hm64 hm72 hcs
  have hcopy_ep : ∀ j < 2, copyProg n (4 * n + j) =
      [(.waitParity (copyObjId (Nat.pair 0 (4 * n + j))) 0, 0, eBase n + 54 + 30 * j),
       (.contrib (mbarObjId (if (n - 1) % 2 = 0 then 48 else 56)) 16384, ((n - 1) / 2 : ℤ), eBase n + 56 + 30 * j)] := by
    intro j hj; unfold copyProg
    simp only [show ¬(4 * n + j < 2) by omega, show ¬(4 * n + j < 4) by omega,
      show ¬(4 * n + j < 4 * n) by omega, show 4 * n + j - 4 * n = j by omega, ↓reduceIte]
  have hp53_eq : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t53 =
      some (((if ((n - 1) % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ)) := by
    rw [iterListEnv_nil, ho.ht53]; congr 1; split_ifs <;> rfl
  have hp70_eq : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t70 =
      some (((if n = 1 then 1 else ((n - 2) % 4) / 2 : Nat) : ℤ)) := by
    rw [iterListEnv_nil, ho.ht70]; congr 1; split_ifs <;> rfl
  have hp76_eq : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t76 =
      some (((((n - 1) % 4) / 2 : Nat) : ℤ)) := by
    rw [iterListEnv_nil, ho.ht76]
  have hp53_lt : (if ((n - 1) % 4) / 2 = 0 then 1 else 0) < 2 := by split_ifs <;> decide
  have hp70_lt : (if n = 1 then 1 else ((n - 2) % 4) / 2) < 2 := by split_ifs <;> omega
  have hp76_lt : ((n - 1) % 4) / 2 < 2 := by omega
  have hne_or : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
  cases isLead with
  | false =>
    rcases hne_or with hne | hne
    · have h50 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t50 = some 1 := by simp [iterListEnv_nil, ho.ht50, hne]
      have h54 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t54 = some 0 := by simp [iterListEnv_nil, ho.ht54, hne]
      have h69 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t69 = some 0 := by simp [iterListEnv_nil, ho.ht69, show ¬(n % 2 = 0) by omega]
      have h71 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t71 = some 1 := by simp [iterListEnv_nil, ho.ht71, show n % 2 = 1 by omega]
      have h75 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t75 = some 1 := by simp [iterListEnv_nil, ho.ht75, hne]
      have h77 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t77 = some 0 := by simp [iterListEnv_nil, ho.ht77, hne]
      have hph1 : (if ((if ((n - 1) % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ) = ((((n - 1 - 1) / 2 : Nat) : ℤ) - 1) % 2
          then (((n - 1 - 1) / 2 : Nat) : ℤ) - 1 else (((n - 1 - 1) / 2 : Nat) : ℤ) - 1 + 1) = ((n - 1) / 2 : ℤ) - 1 := by split_ifs <;> omega
      have hph2 : (if ((if n = 1 then 1 else ((n - 2) % 4) / 2 : Nat) : ℤ) = ((((n - 1 - 2) / 2 : Nat) : ℤ) - 1) % 2
          then (((n - 1 - 2) / 2 : Nat) : ℤ) - 1 else (((n - 1 - 2) / 2 : Nat) : ℤ) - 1 + 1) =
          (if n = 1 then (-1 : ℤ) else ((n - 2) / 2 : ℤ)) := by split_ifs <;> omega
      have hph3 : (if ((((n - 1) % 4) / 2 : Nat) : ℤ) = (((n - 1) / 2 : ℤ) - 1) % 2
          then ((n - 1) / 2 : ℤ) - 1 else ((n - 1) / 2 : ℤ) - 1 + 1) = ((n - 1) / 2 : ℤ) := by split_ifs <;> omega
      dsimp only [postOps, prodPostOps]; simp only [List.flatten_cons, List.flatten_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
      rw [evalSimpleOps_cons_mbarWait_hit h50 hp53_eq hp53_lt hm64 hph1,
          evalSimpleOps_cons_mbarWait_skip h54,
          evalSimpleOps_cons_warp (r := 12 + 6 * (n - 1)) (by simpa [hdiv] using hw1),
          evalSimpleOps_cons_warp (r := 12 + 6 * (n - 1) + 1) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 12 + 6 * (n - 1) + 2) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_mbarWait_skip h69,
          evalSimpleOps_cons_mbarWait_hit h71 hp70_eq hp70_lt (by rw [lookup_updateAssoc_ne (show (64 : Nat) ≠ 72 by decide)]; exact hm72) hph2,
          evalSimpleOps_cons_mbarWait_hit h75 hp76_eq hp76_lt (by rw [lookup_updateAssoc_ne (show (72 : Nat) ≠ 64 by decide), lookup_updateAssoc_self]; rfl) hph3,
          evalSimpleOps_cons_mbarWait_skip h77,
          evalSimpleOps_nil]
      simp only [prependRes_mk, prependRes_comp, hdiv]
      refine exists_triple_eq2 ?_
      unfold prodEpilogue
      simp only [hne, show ¬(n % 2 = 0) by omega, ↓reduceIte, Bool.false_eq_true, stripRank_flatten,
        stripRank_append, stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil, List.flatten_cons, List.flatten_nil,
        List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append]
      refine Prod.ext ?_ rfl
      simp only [List.cons.injEq, Prod.mk.injEq, SyncAct.waitParity.injEq, SyncAct.contrib.injEq,
        SyncAct.waitRound.injEq, and_true, true_and]
      repeat' constructor
      all_goals first | rfl | omega
    · have h50 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t50 = some 0 := by simp [iterListEnv_nil, ho.ht50, hne]
      have h54 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t54 = some 1 := by simp [iterListEnv_nil, ho.ht54, hne]
      have h69 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t69 = some 1 := by simp [iterListEnv_nil, ho.ht69, show n % 2 = 0 by omega]
      have h71 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t71 = some 0 := by simp [iterListEnv_nil, ho.ht71, show ¬(n % 2 = 1) by omega]
      have h75 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t75 = some 0 := by simp [iterListEnv_nil, ho.ht75, hne]
      have h77 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t77 = some 1 := by simp [iterListEnv_nil, ho.ht77, hne]
      have hph1 : (if ((if ((n - 1) % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ) = ((((n - 1 - 2) / 2 : Nat) : ℤ) - 1) % 2
          then (((n - 1 - 2) / 2 : Nat) : ℤ) - 1 else (((n - 1 - 2) / 2 : Nat) : ℤ) - 1 + 1) = ((n - 1) / 2 : ℤ) - 1 := by split_ifs <;> omega
      have hph2 : (if ((if n = 1 then 1 else ((n - 2) % 4) / 2 : Nat) : ℤ) = ((((n - 1 - 1) / 2 : Nat) : ℤ) - 1) % 2
          then (((n - 1 - 1) / 2 : Nat) : ℤ) - 1 else (((n - 1 - 1) / 2 : Nat) : ℤ) - 1 + 1) =
          (if n = 1 then (-1 : ℤ) else ((n - 2) / 2 : ℤ)) := by split_ifs <;> omega
      have hph3 : (if ((((n - 1) % 4) / 2 : Nat) : ℤ) = (((n - 1) / 2 : ℤ) - 1) % 2
          then ((n - 1) / 2 : ℤ) - 1 else ((n - 1) / 2 : ℤ) - 1 + 1) = ((n - 1) / 2 : ℤ) := by split_ifs <;> omega
      dsimp only [postOps, prodPostOps]; simp only [List.flatten_cons, List.flatten_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
      rw [evalSimpleOps_cons_mbarWait_skip h50,
          evalSimpleOps_cons_mbarWait_hit h54 hp53_eq hp53_lt hm72 hph1,
          evalSimpleOps_cons_warp (r := 12 + 6 * (n - 1)) (by simpa [hdiv] using hw1),
          evalSimpleOps_cons_warp (r := 12 + 6 * (n - 1) + 1) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 12 + 6 * (n - 1) + 2) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_mbarWait_hit h69 hp70_eq hp70_lt (by rw [lookup_updateAssoc_ne (show (72 : Nat) ≠ 64 by decide)]; exact hm64) hph2,
          evalSimpleOps_cons_mbarWait_skip h71,
          evalSimpleOps_cons_mbarWait_skip h75,
          evalSimpleOps_cons_mbarWait_hit h77 hp76_eq hp76_lt (by rw [lookup_updateAssoc_ne (show (64 : Nat) ≠ 72 by decide), lookup_updateAssoc_self]; rfl) hph3,
          evalSimpleOps_nil]
      simp only [prependRes_mk, prependRes_comp, hdiv]
      refine exists_triple_eq2 ?_
      unfold prodEpilogue
      simp only [show ¬((n - 1) % 2 = 0) by omega, show n % 2 = 0 by omega, ↓reduceIte, Bool.false_eq_true,
        stripRank_flatten, stripRank_append, stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil, List.flatten_cons,
        List.flatten_nil, List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append]
      refine Prod.ext ?_ rfl
      simp only [List.cons.injEq, Prod.mk.injEq, SyncAct.waitParity.injEq, SyncAct.contrib.injEq,
        SyncAct.waitRound.injEq, and_true, true_and]
      repeat' constructor
      all_goals first | rfl | omega
  | true =>
    have ht0 : t = 0 := hlead rfl
    subst ht0
    have h61 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t61 = some ((n / 2 : Nat) : ℤ) := by
      rw [iterListEnv_nil, ho.ht61]
    have h62 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t62 = some (((n - 1) / 2 : Nat) : ℤ) := by
      rw [iterListEnv_nil, ho.ht62]
    rcases hne_or with hne | hne
    · have h50 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t50 = some 1 := by simp [iterListEnv_nil, ho.ht50, hne]
      have h54 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t54 = some 0 := by simp [iterListEnv_nil, ho.ht54, hne]
      have h69 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t69 = some 0 := by simp [iterListEnv_nil, ho.ht69, show ¬(n % 2 = 0) by omega]
      have h71 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t71 = some 1 := by simp [iterListEnv_nil, ho.ht71, show n % 2 = 1 by omega]
      have h75 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t75 = some 1 := by simp [iterListEnv_nil, ho.ht75, hne]
      have h77 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t77 = some 0 := by simp [iterListEnv_nil, ho.ht77, hne]
      have hph1 : (if ((if ((n - 1) % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ) = ((((n - 1 - 1) / 2 : Nat) : ℤ) - 1) % 2
          then (((n - 1 - 1) / 2 : Nat) : ℤ) - 1 else (((n - 1 - 1) / 2 : Nat) : ℤ) - 1 + 1) = ((n - 1) / 2 : ℤ) - 1 := by split_ifs <;> omega
      have hph2 : (if ((if n = 1 then 1 else ((n - 2) % 4) / 2 : Nat) : ℤ) = ((((n - 1 - 2) / 2 : Nat) : ℤ) - 1) % 2
          then (((n - 1 - 2) / 2 : Nat) : ℤ) - 1 else (((n - 1 - 2) / 2 : Nat) : ℤ) - 1 + 1) =
          (if n = 1 then (-1 : ℤ) else ((n - 2) / 2 : ℤ)) := by split_ifs <;> omega
      have hph3 : (if ((((n - 1) % 4) / 2 : Nat) : ℤ) = (((n - 1) / 2 : ℤ) - 1) % 2
          then ((n - 1) / 2 : ℤ) - 1 else ((n - 1) / 2 : ℤ) - 1 + 1) = ((n - 1) / 2 : ℤ) := by split_ifs <;> omega
      dsimp only [postOps, prodPostOps]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
      rw [evalSimpleOps_cons_mbarWait_hit h50 hp53_eq hp53_lt hm64 hph1,
          evalSimpleOps_cons_mbarWait_skip h54,
          evalSimpleOps_cons_warp (r := 12 + 6 * (n - 1)) (by simpa using hw1),
          evalSimpleOps_cons_mbarArrive_hit h50 h61,
          evalSimpleOps_cons_mbarArrive_skip h54,
          evalSimpleOps_cons_warp (r := 12 + 6 * (n - 1) + 1) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_tmaLoad_hit h50 (hbtV []) (by decide) h61,
          evalSimpleOps_cons_tmaLoad_skip h54,
          evalSimpleOps_cons_warp (r := 12 + 6 * (n - 1) + 2) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_tmaLoad_hit h50 (hbtV []) (by decide) h61,
          evalSimpleOps_cons_tmaLoad_skip h54,
          evalSimpleOps_cons_mbarWait_skip h69,
          evalSimpleOps_cons_mbarWait_hit h71 hp70_eq hp70_lt (by rw [lookup_updateAssoc_ne (show (64 : Nat) ≠ 72 by decide)]; exact hm72) hph2,
          evalSimpleOps_cons_mbarWait_hit h75 hp76_eq hp76_lt (by rw [lookup_updateAssoc_ne (show (72 : Nat) ≠ 64 by decide), lookup_updateAssoc_self]; rfl) hph3,
          evalSimpleOps_cons_mbarWait_skip h77,
          evalSimpleOps_nil]
      simp only [prependRes_mk, prependRes_comp, hcs]
      refine exists_triple_eq2 ?_
      rw [show List.range 2 = [0, 1] by decide]
      unfold prodEpilogue
      simp only [List.map_cons, List.map_nil, hcopy_ep 0 (by decide), hcopy_ep 1 (by decide),
        hne, show ¬(n % 2 = 0) by omega, ↓reduceIte, stripRank_flatten, stripRank_append,
        stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil, Nat.zero_div, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.cons_append, List.nil_append]
      refine Prod.ext ?_ ?_
      · simp only [List.cons.injEq, Prod.mk.injEq, SyncAct.waitParity.injEq, SyncAct.contrib.injEq,
          SyncAct.waitRound.injEq, copyObjId, and_true, true_and]
        repeat' constructor
        all_goals first | rfl | omega
      · simp only [List.cons.injEq, Prod.mk.injEq, SyncAct.waitParity.injEq, SyncAct.contrib.injEq,
          SyncAct.waitRound.injEq, copyObjId, and_true, true_and]
        repeat' constructor
        all_goals first | rfl | omega
    · have h50 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t50 = some 0 := by simp [iterListEnv_nil, ho.ht50, hne]
      have h54 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t54 = some 1 := by simp [iterListEnv_nil, ho.ht54, hne]
      have h69 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t69 = some 1 := by simp [iterListEnv_nil, ho.ht69, show n % 2 = 0 by omega]
      have h71 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t71 = some 0 := by simp [iterListEnv_nil, ho.ht71, show ¬(n % 2 = 1) by omega]
      have h75 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t75 = some 0 := by simp [iterListEnv_nil, ho.ht75, hne]
      have h77 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) []) M₀ t77 = some 1 := by simp [iterListEnv_nil, ho.ht77, hne]
      have hph1 : (if ((if ((n - 1) % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ) = ((((n - 1 - 2) / 2 : Nat) : ℤ) - 1) % 2
          then (((n - 1 - 2) / 2 : Nat) : ℤ) - 1 else (((n - 1 - 2) / 2 : Nat) : ℤ) - 1 + 1) = ((n - 1) / 2 : ℤ) - 1 := by split_ifs <;> omega
      have hph2 : (if ((if n = 1 then 1 else ((n - 2) % 4) / 2 : Nat) : ℤ) = ((((n - 1 - 1) / 2 : Nat) : ℤ) - 1) % 2
          then (((n - 1 - 1) / 2 : Nat) : ℤ) - 1 else (((n - 1 - 1) / 2 : Nat) : ℤ) - 1 + 1) =
          (if n = 1 then (-1 : ℤ) else ((n - 2) / 2 : ℤ)) := by split_ifs <;> omega
      have hph3 : (if ((((n - 1) % 4) / 2 : Nat) : ℤ) = (((n - 1) / 2 : ℤ) - 1) % 2
          then ((n - 1) / 2 : ℤ) - 1 else ((n - 1) / 2 : ℤ) - 1 + 1) = ((n - 1) / 2 : ℤ) := by split_ifs <;> omega
      dsimp only [postOps, prodPostOps]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
      rw [evalSimpleOps_cons_mbarWait_skip h50,
          evalSimpleOps_cons_mbarWait_hit h54 hp53_eq hp53_lt hm72 hph1,
          evalSimpleOps_cons_warp (r := 12 + 6 * (n - 1)) (by simpa using hw1),
          evalSimpleOps_cons_mbarArrive_skip h50,
          evalSimpleOps_cons_mbarArrive_hit h54 h62,
          evalSimpleOps_cons_warp (r := 12 + 6 * (n - 1) + 1) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_tmaLoad_skip h50,
          evalSimpleOps_cons_tmaLoad_hit h54 (hbtV []) (by decide) h62,
          evalSimpleOps_cons_warp (r := 12 + 6 * (n - 1) + 2) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_tmaLoad_skip h50,
          evalSimpleOps_cons_tmaLoad_hit h54 (hbtV []) (by decide) h62,
          evalSimpleOps_cons_mbarWait_hit h69 hp70_eq hp70_lt (by rw [lookup_updateAssoc_ne (show (72 : Nat) ≠ 64 by decide)]; exact hm64) hph2,
          evalSimpleOps_cons_mbarWait_skip h71,
          evalSimpleOps_cons_mbarWait_skip h75,
          evalSimpleOps_cons_mbarWait_hit h77 hp76_eq hp76_lt (by rw [lookup_updateAssoc_ne (show (64 : Nat) ≠ 72 by decide), lookup_updateAssoc_self]; rfl) hph3,
          evalSimpleOps_nil]
      simp only [prependRes_mk, prependRes_comp, hcs]
      refine exists_triple_eq2 ?_
      rw [show List.range 2 = [0, 1] by decide]
      unfold prodEpilogue
      simp only [List.map_cons, List.map_nil, hcopy_ep 0 (by decide), hcopy_ep 1 (by decide),
        show ¬((n - 1) % 2 = 0) by omega, show n % 2 = 0 by omega, ↓reduceIte, stripRank_flatten,
        stripRank_append, stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil, Nat.zero_div, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.cons_append, List.nil_append]
      refine Prod.ext ?_ ?_
      · simp only [List.cons.injEq, Prod.mk.injEq, SyncAct.waitParity.injEq, SyncAct.contrib.injEq,
          SyncAct.waitRound.injEq, copyObjId, and_true, true_and]
        repeat' constructor
        all_goals first | rfl | omega
      · simp only [List.cons.injEq, Prod.mk.injEq, SyncAct.waitParity.injEq, SyncAct.contrib.injEq,
          SyncAct.waitRound.injEq, copyObjId, and_true, true_and]
        repeat' constructor
        all_goals first | rfl | omega

private theorem eval_prodGroup {L : Launch ℝ} {M₀ : Mem ℝ} {sz : (memSpec (𝕜 := ℝ)).Sizes}
    {cuts : CutVal} {cid : Dim3} {t : Nat} {z16 : ℤ} {isLead : Bool}
    (ht : t < 32) (hlead : isLead = true → t = 0)
    (hSafe : SafeTmaLaunch L M₀ sz)
    (hp16 : cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int z16))
    (hz_lo : 1 ≤ z16) (hz_hi : z16 < 2 ^ 31) :
    let n := ((z16 + 127) / 128).toNat
    ∃ stEnd,
      evalSimple t (cutThreadEnv cuts L cid t) M₀ [] {} (prodGroupS isLead) =
        (stripRank (prodProg isLead n),
         if isLead then (List.range (numCopies n)).map (fun c => stripRank (copyProg n c)) else [],
         stEnd) := by
  set n := ((z16 + 127) / 128).toNat
  have ho : OuterVals (cutThreadEnv cuts L cid t) M₀ n := eval_outerVals hp16 hz_lo hz_hi
  have hdiv : t / 32 = 0 := by omega
  have hn1 := ho.hn1
  obtain ⟨⟨mQ, hmQ, hbQ⟩, ⟨mK, hmK, hbK⟩, ⟨mV, hmV, hbV⟩⟩ := hSafe
  have hbtQ : ∀ it, evalInt (iterListEnv (cutThreadEnv cuts L cid t) it) M₀ (.var (.tmapBytes 128)) = some 16384 :=
    fun it => eval_tmapBytes hmQ hbQ
  have hbtK : ∀ it, evalInt (iterListEnv (cutThreadEnv cuts L cid t) it) M₀ (.var (.tmapBytes 256)) = some 16384 :=
    fun it => eval_tmapBytes hmK hbK
  have hbtV : ∀ it, evalInt (iterListEnv (cutThreadEnv cuts L cid t) it) M₀ (.var (.tmapBytes 384)) = some 16384 :=
    fun it => eval_tmapBytes hmV hbV
  -- Step 1: Producer prologue
  let preOps := prodPreOps isLead
  let postOps := prodPostOps isLead
  have hmap_ops : ∀ (ops : List SimpleOp) (st : DynEvalState),
      evalSimple t (cutThreadEnv cuts L cid t) M₀ [] st (ops.map SimpleItem.op) =
        evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] st ops := by
    intro ops
    induction ops with
    | nil => intro _; rfl
    | cons o rs ih => intro st; simp only [List.map_cons, evalSimple, evalSimpleOne, evalSimpleOps, ih]
  have hpre : ∃ st1,
      evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] {} preOps =
        (stripRank (prodPrologue isLead),
         if isLead then (List.range 4).map (fun c => stripRank (copyProg n c)) else [],
         st1) ∧
      (st1.symCnts.lookup (warpObjId 0 1)).getD 0 = 12 ∧
      (st1.mbarWaitLast.lookup 32).getD (-1) = -1 ∧
      (st1.mbarWaitLast.lookup 40).getD (-1) = -1 ∧
      (st1.mbarWaitLast.lookup 64).getD (-1) = -1 ∧
      (st1.mbarWaitLast.lookup 72).getD (-1) = -1 ∧
      st1.copySeq = (if isLead then 4 else 0) := by
    have h01 : warpObjId 0 0 ≠ warpObjId 0 1 := by decide
    have hc1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ (.const 1) = some 1 := evalInt_const _ _ _
    have hc0 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ (.const 0) = some 0 := evalInt_const _ _ _
    change ∃ st1, evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] ⟨[], 0, [], [], []⟩ preOps = _ ∧ _
    cases isLead with
    | false =>
      dsimp only [preOps, prodPreOps]; simp only [List.flatten_cons, List.flatten_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
      rw [evalSimpleOps_cons_warp (r := 0) (by rfl),
          evalSimpleOps_cons_warp (r := 1) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 2) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 0) (by simp [hdiv, lookup_updateAssoc_ne h01]),
          evalSimpleOps_cons_warp (r := 1) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 2) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 3) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 4) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 5) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_barSync hc0,
          evalSimpleOps_cons_mbarWait_hit (p := 1) (prev := -1) (ph := -1) hc1 hc1 (by decide) (by rfl) (by decide),
          evalSimpleOps_cons_warp (r := 6) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 7) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 8) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_mbarWait_hit (p := 1) (prev := -1) (ph := -1) hc1 hc1 (by decide)
            (by simp [lookup_updateAssoc_ne (show (32 : Nat) ≠ 8 by decide)]) (by decide),
          evalSimpleOps_cons_warp (r := 9) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 10) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 11) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_nil]
      simp only [prependRes_mk, prependRes_comp, hdiv]
      refine exists_triple_eq ?_ ⟨ by simp [lookup_updateAssoc_self],
        by simp [lookup_updateAssoc_ne (show (8 : Nat) ≠ 32 by decide), lookup_updateAssoc_self],
        by simp [lookup_updateAssoc_ne (show (8 : Nat) ≠ 40 by decide), lookup_updateAssoc_ne (show (32 : Nat) ≠ 40 by decide)],
        by simp [lookup_updateAssoc_ne (show (8 : Nat) ≠ 64 by decide), lookup_updateAssoc_ne (show (32 : Nat) ≠ 64 by decide)],
        by simp [lookup_updateAssoc_ne (show (8 : Nat) ≠ 72 by decide), lookup_updateAssoc_ne (show (32 : Nat) ≠ 72 by decide)],
        rfl⟩
      unfold prodPrologue commonPrefix; simp only [stripRank_flatten, stripRank_append, stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil, List.flatten_cons, List.flatten_nil, List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    | true =>
      have ht0 : t = 0 := hlead rfl
      subst ht0
      dsimp only [preOps, prodPreOps]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
      rw [evalSimpleOps_cons_warp (r := 0) (by rfl),
          evalSimpleOps_cons_warp (r := 1) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 2) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 0) (by simp [lookup_updateAssoc_ne h01]),
          evalSimpleOps_cons_warp (r := 1) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 2) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 3) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 4) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 5) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_barSync hc0,
          evalSimpleOps_cons_mbarWait_hit (p := 1) (prev := -1) (ph := -1) hc1 hc1 (by decide) (by rfl) (by decide),
          evalSimpleOps_cons_warp (r := 6) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_mbarArrive_hit hc1 hc0,
          evalSimpleOps_cons_warp (r := 7) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_tmaLoad_hit hc1 (hbtK []) (by decide) hc0,
          evalSimpleOps_cons_warp (r := 8) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_tmaLoad_hit hc1 (hbtK []) (by decide) hc0,
          evalSimpleOps_cons_mbarWait_hit (p := 1) (prev := -1) (ph := -1) hc1 hc1 (by decide)
            (by simp [lookup_updateAssoc_ne (show (32 : Nat) ≠ 8 by decide)]) (by decide),
          evalSimpleOps_cons_warp (r := 9) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_mbarArrive_hit hc1 hc0,
          evalSimpleOps_cons_warp (r := 10) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_tmaLoad_hit hc1 (hbtQ []) (by decide) hc0,
          evalSimpleOps_cons_warp (r := 11) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_tmaLoad_hit hc1 (hbtQ []) (by decide) hc0,
          evalSimpleOps_nil]
      simp only [prependRes_mk, prependRes_comp]
      refine exists_triple_eq ?_ ⟨ by simp [lookup_updateAssoc_self],
        by simp [lookup_updateAssoc_ne (show (8 : Nat) ≠ 32 by decide), lookup_updateAssoc_self],
        by simp [lookup_updateAssoc_ne (show (8 : Nat) ≠ 40 by decide), lookup_updateAssoc_ne (show (32 : Nat) ≠ 40 by decide)],
        by simp [lookup_updateAssoc_ne (show (8 : Nat) ≠ 64 by decide), lookup_updateAssoc_ne (show (32 : Nat) ≠ 64 by decide)],
        by simp [lookup_updateAssoc_ne (show (8 : Nat) ≠ 72 by decide), lookup_updateAssoc_ne (show (32 : Nat) ≠ 72 by decide)],
        rfl⟩
      rw [show List.range 4 = [0, 1, 2, 3] by decide]
      unfold prodPrologue commonPrefix copyProg
      simp only [stripRank_flatten, stripRank_append, stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil, List.flatten_cons, List.flatten_nil, List.map_cons, List.map_nil, show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide, show ¬((2 : Nat) < 2) by decide, show ¬((3 : Nat) < 2) by decide, show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  -- Step 2: Producer loop body invariant
  let prodInv : Nat → DynEvalState → Prop := fun k st =>
    (st.symCnts.lookup (warpObjId 0 1)).getD 0 = 12 + 6 * k ∧
    (st.mbarWaitLast.lookup 32).getD (-1) = ((k / 2 : Nat) : ℤ) - 1 ∧
    (st.mbarWaitLast.lookup 40).getD (-1) = (((k - 1) / 2 : Nat) : ℤ) - 1 ∧
    (st.mbarWaitLast.lookup 64).getD (-1) = (((k - 1) / 2 : Nat) : ℤ) - 1 ∧
    (st.mbarWaitLast.lookup 72).getD (-1) = (((k - 2) / 2 : Nat) : ℤ) - 1 ∧
    st.copySeq = if isLead then 4 + 4 * k else 0
  have hloop_step : ∀ k < n - 1, ∀ st, prodInv k st →
      ∃ st',
        evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [(0, k)] st (prodLoopBodyS isLead) =
          (stripRank (prodIter isLead k),
           if isLead then (List.range 4).map (fun j => stripRank (copyProg n (4 + 4 * k + j))) else [],
           st') ∧
        prodInv (k + 1) st' := by
    intro k hkn st ⟨hw1, hm32, hm40, hm64, hm72, hcs⟩
    rcases st with ⟨sc, cs, wi, wc, mw⟩
    dsimp only at hw1 hm32 hm40 hm64 hm72 hcs
    have hlv : LoopVals (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ n k := by
      have ho' : OuterVals (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ n :=
        eval_outerVals (by simp [iterListEnv, hp16]) hz_lo hz_hi
      exact eval_loopVals ho' (by simp [iterListEnv]) hkn
    have hcopy_eq : ∀ j < 4, copyProg n (4 + 4 * k + j) =
        if j < 2 then
          [(.waitParity (copyObjId (Nat.pair 0 (4 + 4 * k + j))) 0, 0, lBase k + 54 + 30 * j),
           (.contrib (mbarObjId (if k % 2 = 0 then 24 else 16)) 16384, ((k + 1) / 2 : ℤ), lBase k + 56 + 30 * j)]
        else
          [(.waitParity (copyObjId (Nat.pair 0 (4 + 4 * k + j))) 0, 0, lBase k + 154 + 30 * (j - 2)),
           (.contrib (mbarObjId (if k % 2 = 0 then 48 else 56)) 16384, (k / 2 : ℤ), lBase k + 156 + 30 * (j - 2))] := by
      intro j hj; unfold copyProg
      simp only [show ¬(4 + 4 * k + j < 2) by omega, show ¬(4 + 4 * k + j < 4) by omega,
        show 4 + 4 * k + j < 4 * n by omega, show (4 + 4 * k + j - 4) / 4 = k by omega,
        show (4 + 4 * k + j - 4) % 4 = j by omega, ↓reduceIte]
    have hpK_eq : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t18 =
        some (((if ((k + 1) % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ)) := by
      rw [hlv.ht18]; congr 1; split_ifs <;> rfl
    have hpV_eq : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t16 =
        some (((if (k % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ)) := by
      rw [hlv.ht16]; congr 1; split_ifs <;> rfl
    have hpK_lt : (if ((k + 1) % 4) / 2 = 0 then 1 else 0) < 2 := by split_ifs <;> decide
    have hpV_lt : (if (k % 4) / 2 = 0 then 1 else 0) < 2 := by split_ifs <;> decide
    have hke_or : k % 2 = 0 ∨ k % 2 = 1 := by omega
    cases isLead with
    | false =>
      rcases hke_or with hke | hke
      · have h14 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t14 = some 0 := by simp [hlv.ht14, hke]
        have h19 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t19 = some 1 := by simp [hlv.ht19, hke]
        have h35 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t35 = some 1 := by simp [hlv.ht35, hke]
        have h36 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t36 = some 0 := by simp [hlv.ht36, hke]
        have hphK : (if ((if ((k + 1) % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ) = ((((k - 1) / 2 : Nat) : ℤ) - 1) % 2
            then (((k - 1) / 2 : Nat) : ℤ) - 1 else (((k - 1) / 2 : Nat) : ℤ) - 1 + 1) = (k / 2 : ℤ) - 1 := by split_ifs <;> omega
        have hphV : (if ((if (k % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ) = ((((k - 1) / 2 : Nat) : ℤ) - 1) % 2
            then (((k - 1) / 2 : Nat) : ℤ) - 1 else (((k - 1) / 2 : Nat) : ℤ) - 1 + 1) = (k / 2 : ℤ) - 1 := by split_ifs <;> omega
        dsimp only [prodLoopBodyS]; simp only [List.flatten_cons, List.flatten_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
        rw [evalSimpleOps_cons_mbarWait_skip h14,
            evalSimpleOps_cons_mbarWait_hit h19 hpK_eq hpK_lt hm40 hphK,
            evalSimpleOps_cons_warp (r := 12 + 6 * k) (by simpa [hdiv] using hw1),
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 1) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 2) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_mbarWait_hit h35 hpV_eq hpV_lt (by rw [lookup_updateAssoc_ne (show (40 : Nat) ≠ 64 by decide)]; exact hm64) hphV,
            evalSimpleOps_cons_mbarWait_skip h36,
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 3) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 4) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 5) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp, hdiv]
        refine exists_triple_eq ?_ ⟨ by simp [lookup_updateAssoc_self]; omega,
          by rw [lookup_updateAssoc_ne (show (64 : Nat) ≠ 32 by decide), lookup_updateAssoc_ne (show (40 : Nat) ≠ 32 by decide), hm32]; omega,
          by rw [lookup_updateAssoc_ne (show (64 : Nat) ≠ 40 by decide), lookup_updateAssoc_self]; rfl,
          by rw [lookup_updateAssoc_self]; rfl,
          by rw [lookup_updateAssoc_ne (show (64 : Nat) ≠ 72 by decide), lookup_updateAssoc_ne (show (40 : Nat) ≠ 72 by decide), hm72]; omega,
          hcs⟩
        unfold prodIter; simp only [hke, ↓reduceIte, Bool.false_eq_true, stripRank_flatten, stripRank_append,
          stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil, List.flatten_cons, List.flatten_nil, List.map_cons,
          List.map_nil, List.append_nil, List.cons_append, List.nil_append]
        refine Prod.ext ?_ rfl
        simp only [List.cons.injEq, and_true, true_and]
        repeat' (first | rfl | trivial | refine ⟨?_, ?_⟩ | (congr 1; omega))
      · have h14 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t14 = some 1 := by simp [hlv.ht14, hke]
        have h19 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t19 = some 0 := by simp [hlv.ht19, hke]
        have h35 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t35 = some 0 := by simp [hlv.ht35, hke]
        have h36 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t36 = some 1 := by simp [hlv.ht36, hke]
        have hphK : (if ((if ((k + 1) % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ) = (((k / 2 : Nat) : ℤ) - 1) % 2
            then ((k / 2 : Nat) : ℤ) - 1 else ((k / 2 : Nat) : ℤ) - 1 + 1) = (k / 2 : ℤ) := by split_ifs <;> omega
        have hphV : (if ((if (k % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ) = ((((k - 2) / 2 : Nat) : ℤ) - 1) % 2
            then (((k - 2) / 2 : Nat) : ℤ) - 1 else (((k - 2) / 2 : Nat) : ℤ) - 1 + 1) = (k / 2 : ℤ) - 1 := by split_ifs <;> omega
        dsimp only [prodLoopBodyS]; simp only [List.flatten_cons, List.flatten_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
        rw [evalSimpleOps_cons_mbarWait_hit h14 hpK_eq hpK_lt hm32 hphK,
            evalSimpleOps_cons_mbarWait_skip h19,
            evalSimpleOps_cons_warp (r := 12 + 6 * k) (by simpa [hdiv] using hw1),
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 1) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 2) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_mbarWait_skip h35,
            evalSimpleOps_cons_mbarWait_hit h36 hpV_eq hpV_lt (by rw [lookup_updateAssoc_ne (show (32 : Nat) ≠ 72 by decide)]; exact hm72) hphV,
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 3) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 4) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 5) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp, hdiv]
        refine exists_triple_eq ?_ ⟨ by simp [lookup_updateAssoc_self]; omega,
          by rw [lookup_updateAssoc_ne (show (72 : Nat) ≠ 32 by decide), lookup_updateAssoc_self]; dsimp; omega,
          by rw [lookup_updateAssoc_ne (show (72 : Nat) ≠ 40 by decide), lookup_updateAssoc_ne (show (32 : Nat) ≠ 40 by decide), hm40]; omega,
          by rw [lookup_updateAssoc_ne (show (72 : Nat) ≠ 64 by decide), lookup_updateAssoc_ne (show (32 : Nat) ≠ 64 by decide), hm64]; omega,
          by rw [lookup_updateAssoc_self]; dsimp; omega,
          hcs⟩
        unfold prodIter; simp only [show ¬(k % 2 = 0) by omega, ↓reduceIte, Bool.false_eq_true, stripRank_flatten,
          stripRank_append, stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil, List.flatten_cons, List.flatten_nil,
          List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append]
        refine Prod.ext ?_ rfl
        simp only [List.cons.injEq, and_true, true_and]
        repeat' (first | rfl | trivial | refine ⟨?_, ?_⟩ | (congr 1; omega))
    | true =>
      have ht0 : t = 0 := hlead rfl
      subst ht0
      rcases hke_or with hke | hke
      · have h14 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t14 = some 0 := by simp [hlv.ht14, hke]
        have h19 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t19 = some 1 := by simp [hlv.ht19, hke]
        have h21_16 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t21 (.const 16)) = some 0 := by simp [hlv.ht21_16, hke]
        have h21_24 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t21 (.const 24)) = some 1 := by simp [hlv.ht21_24, hke]
        have h30 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t30 = some 0 := by simp [hlv.ht30, hke]
        have h31 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t31 = some 1 := by simp [hlv.ht31, hke]
        have h35 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t35 = some 1 := by simp [hlv.ht35, hke]
        have h36 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t36 = some 0 := by simp [hlv.ht36, hke]
        have h38_48 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t38 (.const 48)) = some 1 := by simp [hlv.ht38_48, hke]
        have h38_56 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t38 (.const 56)) = some 0 := by simp [hlv.ht38_56, hke]
        have h41 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t41 = some 1 := by simp [hlv.ht41, hke]
        have h42 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t42 = some 0 := by simp [hlv.ht42, hke]
        have hphK : (if ((if ((k + 1) % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ) = ((((k - 1) / 2 : Nat) : ℤ) - 1) % 2
            then (((k - 1) / 2 : Nat) : ℤ) - 1 else (((k - 1) / 2 : Nat) : ℤ) - 1 + 1) = (k / 2 : ℤ) - 1 := by split_ifs <;> omega
        have hphV : (if ((if (k % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ) = ((((k - 1) / 2 : Nat) : ℤ) - 1) % 2
            then (((k - 1) / 2 : Nat) : ℤ) - 1 else (((k - 1) / 2 : Nat) : ℤ) - 1 + 1) = (k / 2 : ℤ) - 1 := by split_ifs <;> omega
        dsimp only [prodLoopBodyS]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
        rw [evalSimpleOps_cons_mbarWait_skip h14,
            evalSimpleOps_cons_mbarWait_hit h19 hpK_eq hpK_lt hm40 hphK,
            evalSimpleOps_cons_warp (r := 12 + 6 * k) (by simpa using hw1),
            evalSimpleOps_cons_mbarArrive_skip h21_16,
            evalSimpleOps_cons_mbarArrive_hit h21_24 hlv.ht24,
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 1) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_tmaLoad_skip h30,
            evalSimpleOps_cons_tmaLoad_hit h31 (hbtK [(0, k)]) (by decide) hlv.ht24,
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 2) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_tmaLoad_skip h30,
            evalSimpleOps_cons_tmaLoad_hit h31 (hbtK [(0, k)]) (by decide) hlv.ht24,
            evalSimpleOps_cons_mbarWait_hit h35 hpV_eq hpV_lt (by rw [lookup_updateAssoc_ne (show (40 : Nat) ≠ 64 by decide)]; exact hm64) hphV,
            evalSimpleOps_cons_mbarWait_skip h36,
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 3) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_mbarArrive_hit h38_48 hlv.ht24,
            evalSimpleOps_cons_mbarArrive_skip h38_56,
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 4) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_tmaLoad_hit h41 (hbtV [(0, k)]) (by decide) hlv.ht24,
            evalSimpleOps_cons_tmaLoad_skip h42,
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 5) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_tmaLoad_hit h41 (hbtV [(0, k)]) (by decide) hlv.ht24,
            evalSimpleOps_cons_tmaLoad_skip h42,
            evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp, hcs]
        refine exists_triple_eq ?_ ⟨ by simp [lookup_updateAssoc_self]; omega,
          by rw [lookup_updateAssoc_ne (show (64 : Nat) ≠ 32 by decide), lookup_updateAssoc_ne (show (40 : Nat) ≠ 32 by decide), hm32]; omega,
          by rw [lookup_updateAssoc_ne (show (64 : Nat) ≠ 40 by decide), lookup_updateAssoc_self]; rfl,
          by rw [lookup_updateAssoc_self]; rfl,
          by rw [lookup_updateAssoc_ne (show (64 : Nat) ≠ 72 by decide), lookup_updateAssoc_ne (show (40 : Nat) ≠ 72 by decide), hm72]; omega,
          by dsimp; omega⟩
        rw [show List.range 4 = [0, 1, 2, 3] by decide]
        unfold prodIter
        simp only [List.map_cons, List.map_nil, hcopy_eq 0 (by decide), hcopy_eq 1 (by decide),
          hcopy_eq 2 (by decide), hcopy_eq 3 (by decide),
          show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide, show ¬((2 : Nat) < 2) by decide, show ¬((3 : Nat) < 2) by decide,
          hke, ↓reduceIte, stripRank_flatten, stripRank_append, stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil, Nat.zero_div,
          List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append]
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · simp only [List.cons.injEq, and_true, true_and]
          repeat' (first | rfl | trivial | refine ⟨?_, ?_⟩ | (congr 1; omega) | (congr 2; omega))
        · simp only [List.cons.injEq, and_true, true_and]
          repeat' (first | rfl | trivial | refine ⟨?_, ?_⟩ | (congr 1; omega) | (congr 2; omega))
      · have h14 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t14 = some 1 := by simp [hlv.ht14, hke]
        have h19 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t19 = some 0 := by simp [hlv.ht19, hke]
        have h21_16 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t21 (.const 16)) = some 1 := by simp [hlv.ht21_16, hke]
        have h21_24 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t21 (.const 24)) = some 0 := by simp [hlv.ht21_24, hke]
        have h30 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t30 = some 1 := by simp [hlv.ht30, hke]
        have h31 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t31 = some 0 := by simp [hlv.ht31, hke]
        have h35 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t35 = some 0 := by simp [hlv.ht35, hke]
        have h36 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t36 = some 1 := by simp [hlv.ht36, hke]
        have h38_48 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t38 (.const 48)) = some 0 := by simp [hlv.ht38_48, hke]
        have h38_56 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) t38 (.const 56)) = some 1 := by simp [hlv.ht38_56, hke]
        have h41 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t41 = some 0 := by simp [hlv.ht41, hke]
        have h42 : evalInt (iterListEnv (cutThreadEnv cuts L cid 0) [(0, k)]) M₀ t42 = some 1 := by simp [hlv.ht42, hke]
        have hphK : (if ((if ((k + 1) % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ) = (((k / 2 : Nat) : ℤ) - 1) % 2
            then ((k / 2 : Nat) : ℤ) - 1 else ((k / 2 : Nat) : ℤ) - 1 + 1) = (k / 2 : ℤ) := by split_ifs <;> omega
        have hphV : (if ((if (k % 4) / 2 = 0 then 1 else 0 : Nat) : ℤ) = ((((k - 2) / 2 : Nat) : ℤ) - 1) % 2
            then (((k - 2) / 2 : Nat) : ℤ) - 1 else (((k - 2) / 2 : Nat) : ℤ) - 1 + 1) = (k / 2 : ℤ) - 1 := by split_ifs <;> omega
        dsimp only [prodLoopBodyS]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
        rw [evalSimpleOps_cons_mbarWait_hit h14 hpK_eq hpK_lt hm32 hphK,
            evalSimpleOps_cons_mbarWait_skip h19,
            evalSimpleOps_cons_warp (r := 12 + 6 * k) (by simpa using hw1),
            evalSimpleOps_cons_mbarArrive_hit h21_16 hlv.ht23,
            evalSimpleOps_cons_mbarArrive_skip h21_24,
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 1) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_tmaLoad_hit h30 (hbtK [(0, k)]) (by decide) hlv.ht23,
            evalSimpleOps_cons_tmaLoad_skip h31,
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 2) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_tmaLoad_hit h30 (hbtK [(0, k)]) (by decide) hlv.ht23,
            evalSimpleOps_cons_tmaLoad_skip h31,
            evalSimpleOps_cons_mbarWait_skip h35,
            evalSimpleOps_cons_mbarWait_hit h36 hpV_eq hpV_lt (by rw [lookup_updateAssoc_ne (show (32 : Nat) ≠ 72 by decide)]; exact hm72) hphV,
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 3) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_mbarArrive_skip h38_48,
            evalSimpleOps_cons_mbarArrive_hit h38_56 hlv.ht22,
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 4) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_tmaLoad_skip h41,
            evalSimpleOps_cons_tmaLoad_hit h42 (hbtV [(0, k)]) (by decide) hlv.ht22,
            evalSimpleOps_cons_warp (r := 12 + 6 * k + 5) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_tmaLoad_skip h41,
            evalSimpleOps_cons_tmaLoad_hit h42 (hbtV [(0, k)]) (by decide) hlv.ht22,
            evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp, hcs]
        refine exists_triple_eq ?_ ⟨ by simp [lookup_updateAssoc_self]; omega,
          by rw [lookup_updateAssoc_ne (show (72 : Nat) ≠ 32 by decide), lookup_updateAssoc_self]; dsimp; omega,
          by rw [lookup_updateAssoc_ne (show (72 : Nat) ≠ 40 by decide), lookup_updateAssoc_ne (show (32 : Nat) ≠ 40 by decide), hm40]; omega,
          by rw [lookup_updateAssoc_ne (show (72 : Nat) ≠ 64 by decide), lookup_updateAssoc_ne (show (32 : Nat) ≠ 64 by decide), hm64]; omega,
          by rw [lookup_updateAssoc_self]; dsimp; omega,
          by dsimp; omega⟩
        rw [show List.range 4 = [0, 1, 2, 3] by decide]
        unfold prodIter
        simp only [List.map_cons, List.map_nil, hcopy_eq 0 (by decide), hcopy_eq 1 (by decide),
          hcopy_eq 2 (by decide), hcopy_eq 3 (by decide),
          show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide, show ¬((2 : Nat) < 2) by decide, show ¬((3 : Nat) < 2) by decide,
          show ¬(k % 2 = 0) by omega, ↓reduceIte, stripRank_flatten, stripRank_append, stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil, Nat.zero_div,
          List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append]
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · simp only [List.cons.injEq, and_true, true_and]
          repeat' (first | rfl | trivial | refine ⟨?_, ?_⟩ | (congr 1; omega) | (congr 2; omega))
        · simp only [List.cons.injEq, and_true, true_and]
          repeat' (first | rfl | trivial | refine ⟨?_, ?_⟩ | (congr 1; omega) | (congr 2; omega))
  -- Step 3: Producer epilogue from `prodInv (n - 1) st2`
  have hpost : ∀ st2, prodInv (n - 1) st2 →
      ∃ st3,
        evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] st2 postOps =
          (stripRank (prodEpilogue isLead n),
           if isLead then (List.range 2).map (fun j => stripRank (copyProg n (4 * n + j))) else [],
           st3) := fun st2 ⟨hw1, hm32, hm40, hm64, hm72, hcs⟩ =>
    eval_prodPost (sz := sz) ⟨⟨mQ, hmQ, hbQ⟩, ⟨mK, hmK, hbK⟩, ⟨mV, hmV, hbV⟩⟩ hp16 hz_lo hz_hi hlead ht st2 hw1 hm32 hm40 hm64 hm72 (fun h => by simp only [h, ↓reduceIte] at hcs; omega)
  -- Combine prologue + loop + epilogue
  obtain ⟨st1, hpre_eq, hw1_0, hm32_0, hm40_0, hm64_0, hm72_0, hcs_0⟩ := hpre
  have hinv0 : prodInv 0 st1 := ⟨hw1_0, hm32_0, hm40_0, hm64_0, hm72_0, by simpa using hcs_0⟩
  obtain ⟨st2, hloop_eq, hinvEnd⟩ := foldl_range_step (n - 1) st1
    (fun st k => evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [(0, k)] st (prodLoopBodyS isLead))
    prodInv
    (fun k => stripRank (prodIter isLead k))
    (fun k => if isLead then (List.range 4).map (fun j => stripRank (copyProg n (4 + 4 * k + j))) else [])
    hinv0 hloop_step
  obtain ⟨st3, hpost_eq⟩ := hpost st2 hinvEnd
  refine ⟨st3, ?_⟩
  change evalSimple t (cutThreadEnv cuts L cid t) M₀ [] {}
    (preOps.map SimpleItem.op ++ [.loop0 t4 t7 (prodLoopBodyS isLead)] ++ postOps.map SimpleItem.op) = _
  rw [evalSimple_append, evalSimple_append, hmap_ops preOps, hpre_eq]; dsimp only
  have hloop_item : evalSimple t (cutThreadEnv cuts L cid t) M₀ [] st1 [.loop0 t4 t7 (prodLoopBodyS isLead)] =
      ((List.range (n - 1)).flatMap (fun k => stripRank (prodIter isLead k)),
       (List.range (n - 1)).flatMap (fun k => if isLead then (List.range 4).map (fun j => stripRank (copyProg n (4 + 4 * k + j))) else []),
       st2) := by
    simp only [evalSimple, evalSimpleOne, iterListEnv_nil, ho.ht4, ho.ht7, List.append_nil]
    by_cases hn2 : 2 ≤ n
    · simp only [hn2, ↓reduceIte, Int.toNat_natCast]
      exact hloop_eq
    · have hn1' : n = 1 := by omega
      have h0 : n - 1 = 0 := by omega
      simp only [hn2, ↓reduceIte]; rw [h0] at hloop_eq; simpa [h0] using hloop_eq
  rw [hloop_item, hmap_ops postOps, hpost_eq]; dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · unfold prodProg; simp only [stripRank_append, stripRank_flatMap, List.append_assoc]
  · cases isLead with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have hrc : (List.range 4 ++ (List.range (n - 1)).flatMap (fun k => (List.range 4).map (fun j => 4 + 4 * k + j))) ++
          (List.range 2).map (fun j => 4 * n + j) = List.range (numCopies n) := by
        unfold numCopies
        have hmid : ∀ m, List.range 4 ++ (List.range m).flatMap (fun k => (List.range 4).map (fun j => 4 + 4 * k + j)) =
            List.range (4 + 4 * m) := by
          intro m; induction m with
          | zero => simp
          | succ m' ih =>
            rw [List.range_succ (n := m'), List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ih]
            conv_rhs => rw [show 4 + 4 * (m' + 1) = (4 + 4 * m') + 4 by omega, List.range_add]
        rw [hmid (n - 1), show 4 + 4 * (n - 1) = 4 * n by omega, List.range_add]
      rw [← hrc, List.map_append, List.map_append, List.map_flatMap, List.map_map]
      simp only [List.map_map, Function.comp_def]


private theorem eval_idleGroup {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {t : Nat} :
    ∃ stEnd,
      evalSimple t (cutThreadEnv cuts L cid t) M₀ [] {} idleGroupS =
        (stripRank (idleProg (t / 32)), [], stEnd) := by
  dsimp only [idleGroupS, idleProg, commonPrefix]
  simp only [List.map_cons, List.map_nil, evalSimple, evalSimpleOne, evalSimpleOp,
    iterListEnv_nil, evalInt_const, lookup_updateAssoc_self, Option.getD_none, Option.getD_some,
    stripRank_append, stripRank_symPair, List.append_nil, List.cons_append, List.nil_append]
  exact ⟨_, rfl⟩

private theorem eval_consGroup {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3}
    {t wg : Nat} {z16 : ℤ} {isLead isW4 : Bool}
    (hwg : wg = 1 ∨ wg = 2)
    (hp16 : cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int z16))
    (hz_lo : 1 ≤ z16) (hz_hi : z16 < 2 ^ 31) :
    let n := ((z16 + 127) / 128).toNat
    ∃ stEnd,
      evalSimple t (cutThreadEnv cuts L cid t) M₀ [] {} (consGroupS wg isLead isW4) =
        (stripRank (consProg (t / 32) wg isLead isW4 n), [], stEnd) := by
  set n := ((z16 + 127) / 128).toNat
  set w := t / 32
  have ho : OuterVals (cutThreadEnv cuts L cid t) M₀ n := eval_outerVals hp16 hz_lo hz_hi
  have hn1 := ho.hn1
  have hmap_ops : ∀ (ops : List SimpleOp) (st : DynEvalState),
      evalSimple t (cutThreadEnv cuts L cid t) M₀ [] st (ops.map SimpleItem.op) =
        evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] st ops := by
    intro ops
    induction ops with
    | nil => intro _; rfl
    | cons o rs ih => intro st; simp only [List.map_cons, evalSimple, evalSimpleOne, evalSimpleOps, ih]
  have hw2_ne_w0 : warpObjId w 2 ≠ warpObjId w 0 := by simp only [warpObjId]; omega
  have hw2_ne_w3 : warpObjId w 2 ≠ warpObjId w 3 := by simp only [warpObjId]; omega
  have hw3_ne_w0 : warpObjId w 3 ≠ warpObjId w 0 := by simp only [warpObjId]; omega
  -- Prologue
  let preA := consPreA wg
  let preB := consPreB wg isLead
  have hpre : ∃ st1,
      evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] {} (preA ++ wgBatch8S wg ++ preB) =
        (stripRank (consPrologue w wg isLead), [], st1) ∧
      (st1.symCnts.lookup (warpObjId w 2)).getD 0 = 10 ∧
      (st1.symCnts.lookup (warpObjId w 3)).getD 0 = 4 ∧
      (st1.wgIssued.lookup wg).getD 0 = 8 ∧
      (st1.mbarWaitLast.lookup 16).getD (-1) = 0 ∧
      (st1.mbarWaitLast.lookup 24).getD (-1) = -1 ∧
      (st1.mbarWaitLast.lookup 48).getD (-1) = -1 ∧
      (st1.mbarWaitLast.lookup 56).getD (-1) = -1 := by
    rw [evalSimpleOps_append, evalSimpleOps_append]
    have hc0 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ (.const 0) = some 0 := evalInt_const _ _ _
    have hc1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ (.const 1) = some 1 := evalInt_const _ _ _
    have hpreA : ∃ sA,
        evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] {} preA =
          (stripRank (commonPrefix w) ++ stripRank (symPair (barObjId 0) 0 500) ++
           stripRank (symPair (warpObjId w 0) 3 540) ++
           (if wg = 1 then [(.contrib (barObjId 2) 1, 0)] else []) ++
           [(.waitParity (mbarObjId 0) 0, 0), (.waitParity (mbarObjId 16) 0, 0)], [], sA) ∧
        (sA.symCnts.lookup (warpObjId w 2)).getD 0 = 0 ∧
        (sA.symCnts.lookup (warpObjId w 3)).getD 0 = 0 ∧
        (sA.wgIssued.lookup wg).getD 0 = 0 ∧
        (sA.mbarWaitLast.lookup 16).getD (-1) = 0 ∧
        (sA.mbarWaitLast.lookup 24).getD (-1) = -1 ∧
        (sA.mbarWaitLast.lookup 48).getD (-1) = -1 ∧
        (sA.mbarWaitLast.lookup 56).getD (-1) = -1 := by
      rcases hwg with rfl | rfl
      · dsimp only [preA, consPreA]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
        rw [evalSimpleOps_cons_warp (r := 0) (by rfl),
            evalSimpleOps_cons_warp (r := 1) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 2) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_barSync hc0,
            evalSimpleOps_cons_warp (r := 3) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_barArrive hc0,
            evalSimpleOps_cons_mbarWait_hit (p := 0) (prev := -1) (ph := 0) hc1 hc0 (by decide) (by rfl) (by decide),
            evalSimpleOps_cons_mbarWait_hit (p := 0) (prev := -1) (ph := 0) hc1 hc0 (by decide)
              (by simp [lookup_updateAssoc_ne (show (0 : Nat) ≠ 16 by decide)]) (by decide),
            evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp]
        refine exists_triple_eq ?_ ⟨
          by simp [w, lookup_updateAssoc_ne (by simpa [w] using hw2_ne_w0.symm)],
          by simp [w, lookup_updateAssoc_ne (by simpa [w] using hw3_ne_w0.symm)],
          rfl,
          by simp [lookup_updateAssoc_self],
          by simp [lookup_updateAssoc_ne (show (16 : Nat) ≠ 24 by decide), lookup_updateAssoc_ne (show (0 : Nat) ≠ 24 by decide)],
          by simp [lookup_updateAssoc_ne (show (16 : Nat) ≠ 48 by decide), lookup_updateAssoc_ne (show (0 : Nat) ≠ 48 by decide)],
          by simp [lookup_updateAssoc_ne (show (16 : Nat) ≠ 56 by decide), lookup_updateAssoc_ne (show (0 : Nat) ≠ 56 by decide)]⟩
        simp [commonPrefix, stripRank_append, stripRank_symPair, w]
      · dsimp only [preA, consPreA]; simp only [List.flatten_cons, List.flatten_nil, show ¬((2 : Nat) = 1) by decide, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
        rw [evalSimpleOps_cons_warp (r := 0) (by rfl),
            evalSimpleOps_cons_warp (r := 1) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 2) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_barSync hc0,
            evalSimpleOps_cons_warp (r := 3) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_mbarWait_hit (p := 0) (prev := -1) (ph := 0) hc1 hc0 (by decide) (by rfl) (by decide),
            evalSimpleOps_cons_mbarWait_hit (p := 0) (prev := -1) (ph := 0) hc1 hc0 (by decide)
              (by simp [lookup_updateAssoc_ne (show (0 : Nat) ≠ 16 by decide)]) (by decide),
            evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp]
        refine exists_triple_eq ?_ ⟨
          by simp [w, lookup_updateAssoc_ne (by simpa [w] using hw2_ne_w0.symm)],
          by simp [w, lookup_updateAssoc_ne (by simpa [w] using hw3_ne_w0.symm)],
          rfl,
          by simp [lookup_updateAssoc_self],
          by simp [lookup_updateAssoc_ne (show (16 : Nat) ≠ 24 by decide), lookup_updateAssoc_ne (show (0 : Nat) ≠ 24 by decide)],
          by simp [lookup_updateAssoc_ne (show (16 : Nat) ≠ 48 by decide), lookup_updateAssoc_ne (show (0 : Nat) ≠ 48 by decide)],
          by simp [lookup_updateAssoc_ne (show (16 : Nat) ≠ 56 by decide), lookup_updateAssoc_ne (show (0 : Nat) ≠ 56 by decide)]⟩
        simp [commonPrefix, stripRank_append, stripRank_symPair, w]
    obtain ⟨sA, hsA, hw2A, hw3A, hwgA, hm16A, hm24A, hm48A, hm56A⟩ := hpreA
    rw [hsA]; dsimp only
    obtain ⟨sB, hsB, hsymB, hw2B, hwgB, _, hmB, _⟩ := eval_wgBatch8S (rk0 := 1240) hw2A hwgA
    rw [hsB]; dsimp only
    have hw3B : (sB.symCnts.lookup (warpObjId w 3)).getD 0 = 0 := by
      rw [hsymB _ hw2_ne_w3.symm]; exact hw3A
    have hwgB' : (sB.wgIssued.lookup wg).getD 0 = 8 := by simp [hwgB]
    rcases sB with ⟨scB, csB, wiB, wcB, mwB⟩
    dsimp only [w] at hw2B hw3B hwgB' hmB hw2_ne_w3
    cases isLead with
    | false =>
      dsimp only [preB, consPreB]; simp only [List.flatten_cons, List.flatten_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
      rw [evalSimpleOps_cons_warp (r := 8) (by exact hw2B),
          evalSimpleOps_cons_wgCommit (r := 8) (csL := (wcB.lookup wg).getD []) hwgB' rfl,
          evalSimpleOps_cons_wgWait (m := 7) (csL := 8 :: (wcB.lookup wg).getD []) (by rw [lookup_updateAssoc_self]; rfl) rfl,
          evalSimpleOps_cons_warp (r := 9) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 0) (by simp [lookup_updateAssoc_ne hw2_ne_w3, hw3B]),
          evalSimpleOps_cons_warp (r := 1) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 2) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 3) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_nil]
      simp only [prependRes_mk, prependRes_comp]
      refine exists_triple_eq ?_ ⟨
        by simp [w, lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_self],
        by simp [w, lookup_updateAssoc_self],
        hwgB', by rw [hmB]; exact hm16A, by rw [hmB]; exact hm24A, by rw [hmB]; exact hm48A, by rw [hmB]; exact hm56A⟩
      unfold consPrologue
      simp only [stripRank_flatten, stripRank_append, stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil,
        List.flatten_cons, List.flatten_nil, List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, List.cons_append, List.nil_append, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      rcases hwg with rfl | rfl <;> simp [List.append_assoc, w]
    | true =>
      dsimp only [preB, consPreB]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
      rw [evalSimpleOps_cons_warp (r := 8) (by exact hw2B),
          evalSimpleOps_cons_wgCommit (r := 8) (csL := (wcB.lookup wg).getD []) hwgB' rfl,
          evalSimpleOps_cons_wgWait (m := 7) (csL := 8 :: (wcB.lookup wg).getD []) (by rw [lookup_updateAssoc_self]; rfl) rfl,
          evalSimpleOps_cons_warp (r := 9) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_mbarArrive_hit hc1 hc0,
          evalSimpleOps_cons_warp (r := 0) (by simp [lookup_updateAssoc_ne hw2_ne_w3, hw3B]),
          evalSimpleOps_cons_warp (r := 1) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 2) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_cons_warp (r := 3) (by simp [lookup_updateAssoc_self]),
          evalSimpleOps_nil]
      simp only [prependRes_mk, prependRes_comp]
      refine exists_triple_eq ?_ ⟨
        by simp [w, lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_self],
        by simp [w, lookup_updateAssoc_self],
        hwgB', by rw [hmB]; exact hm16A, by rw [hmB]; exact hm24A, by rw [hmB]; exact hm48A, by rw [hmB]; exact hm56A⟩
      unfold consPrologue
      simp only [stripRank_flatten, stripRank_append, stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil,
        List.flatten_cons, List.flatten_nil, List.map_cons, List.map_nil, ↓reduceIte,
        List.append_nil, List.cons_append, List.nil_append, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      rcases hwg with rfl | rfl <;> simp [List.append_assoc, w]
  -- Loop invariant
  let consInv : Nat → DynEvalState → Prop := fun k st =>
    (st.symCnts.lookup (warpObjId w 2)).getD 0 = 10 + 20 * k ∧
    (st.symCnts.lookup (warpObjId w 3)).getD 0 = 4 + 4 * k ∧
    (st.wgIssued.lookup wg).getD 0 = 8 + 16 * k ∧
    (st.mbarWaitLast.lookup 16).getD (-1) = ((k / 2 : Nat) : ℤ) ∧
    (st.mbarWaitLast.lookup 24).getD (-1) = (((k + 1) / 2 : Nat) : ℤ) - 1 ∧
    (st.mbarWaitLast.lookup 48).getD (-1) = (((k + 1) / 2 : Nat) : ℤ) - 1 ∧
    (st.mbarWaitLast.lookup 56).getD (-1) = ((k / 2 : Nat) : ℤ) - 1
  have hloop_step : ∀ k < n - 1, ∀ st, consInv k st →
      ∃ st',
        evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [(0, k)] st (consLoopBodyS wg isLead) =
          (stripRank (consIter w wg isLead k), [], st') ∧
        consInv (k + 1) st' := by
    intro k hkn st ⟨hw2, hw3, hwgI, hm16, hm24, hm48, hm56⟩
    rcases st with ⟨sc, cs, wi, wc, mw⟩
    dsimp only at hw2 hw3 hwgI hm16 hm24 hm48 hm56
    have ho' : OuterVals (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ n :=
      eval_outerVals (by simp [iterListEnv, hp16]) hz_lo hz_hi
    have hlv : LoopVals (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ n k :=
      eval_loopVals ho' (by simp [iterListEnv]) hkn
    have hvk : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ (.var (.iter 0)) = some (k : ℤ) :=
      evalInt_var_int (by simp [iterListEnv])
    let p1 := consLoopP1 wg
    let p2 := consLoopP2 wg
    let p3 := consLoopP3 wg isLead
    have hbody_split : consLoopBodyS wg isLead = p1 ++ wgBatch8S wg ++ p2 ++ wgBatch8S wg ++ p3 := rfl
    rw [hbody_split]
    simp only [evalSimpleOps_append]
    have hke_or : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have hp80_eq : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t80 =
        some (((((k + 1) % 4) / 2 : Nat) : ℤ)) := hlv.ht80
    have hp15_eq : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t15 =
        some ((((k % 4) / 2 : Nat) : ℤ)) := hlv.ht15
    have hp80_lt : ((k + 1) % 4) / 2 < 2 := by omega
    have hp15_lt : (k % 4) / 2 < 2 := by omega
    -- Evaluate p1
    have hp1 : ∃ s1,
        evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [(0, k)] ⟨sc, cs, wi, wc, mw⟩ p1 =
          ([(.waitParity (mbarObjId (if k % 2 = 0 then 24 else 16)) (((k + 1) % 4) / 2), ((k + 1) / 2 : ℤ))] ++
           stripRank (symPair (barObjId (if wg = 1 then 2 else 3)) (k : ℤ) 0), [], s1) ∧
        s1.symCnts = sc ∧ s1.wgIssued = wi ∧ s1.wgCommits = wc ∧
        (s1.mbarWaitLast.lookup 16).getD (-1) = (((k + 1) / 2 : Nat) : ℤ) ∧
        (s1.mbarWaitLast.lookup 24).getD (-1) = (((k + 2) / 2 : Nat) : ℤ) - 1 ∧
        (s1.mbarWaitLast.lookup 48).getD (-1) = (((k + 1) / 2 : Nat) : ℤ) - 1 ∧
        (s1.mbarWaitLast.lookup 56).getD (-1) = ((k / 2 : Nat) : ℤ) - 1 := by
      rcases hke_or with hke | hke
      · have h30 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t30 = some 0 := by simp [hlv.ht30, hke]
        have h31 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t31 = some 1 := by simp [hlv.ht31, hke]
        have hph : (if ((((k + 1) % 4) / 2 : Nat) : ℤ) = ((((k + 1) / 2 : Nat) : ℤ) - 1) % 2
            then (((k + 1) / 2 : Nat) : ℤ) - 1 else (((k + 1) / 2 : Nat) : ℤ) - 1 + 1) = ((k + 1) / 2 : ℤ) := by split_ifs <;> omega
        dsimp only [p1, consLoopP1]
        rw [evalSimpleOps_cons_mbarWait_skip h30,
            evalSimpleOps_cons_mbarWait_hit h31 hp80_eq hp80_lt hm24 hph,
            evalSimpleOps_cons_barSync hvk, evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp]
        refine exists_triple_eq ?_ ⟨ rfl, rfl, rfl,
          by rw [lookup_updateAssoc_ne (show (24 : Nat) ≠ 16 by decide), hm16]; omega,
          by rw [lookup_updateAssoc_self]; dsimp; omega,
          by rw [lookup_updateAssoc_ne (show (24 : Nat) ≠ 48 by decide)]; exact hm48,
          by rw [lookup_updateAssoc_ne (show (24 : Nat) ≠ 56 by decide)]; exact hm56⟩
        simp [hke, stripRank_symPair]
      · have h30 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t30 = some 1 := by simp [hlv.ht30, hke]
        have h31 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t31 = some 0 := by simp [hlv.ht31, hke]
        have hph : (if ((((k + 1) % 4) / 2 : Nat) : ℤ) = ((k / 2 : Nat) : ℤ) % 2
            then ((k / 2 : Nat) : ℤ) else ((k / 2 : Nat) : ℤ) + 1) = ((k + 1) / 2 : ℤ) := by split_ifs <;> omega
        dsimp only [p1, consLoopP1]
        rw [evalSimpleOps_cons_mbarWait_hit h30 hp80_eq hp80_lt hm16 hph,
            evalSimpleOps_cons_mbarWait_skip h31,
            evalSimpleOps_cons_barSync hvk, evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp]
        refine exists_triple_eq ?_ ⟨ rfl, rfl, rfl,
          by rw [lookup_updateAssoc_self]; rfl,
          by rw [lookup_updateAssoc_ne (show (16 : Nat) ≠ 24 by decide), hm24]; omega,
          by rw [lookup_updateAssoc_ne (show (16 : Nat) ≠ 48 by decide)]; exact hm48,
          by rw [lookup_updateAssoc_ne (show (16 : Nat) ≠ 56 by decide)]; exact hm56⟩
        simp [show ¬(k % 2 = 0) by omega, stripRank_symPair]
    obtain ⟨s1, hs1, hsym1, hwg1, _, hm16_1, hm24_1, hm48_1, hm56_1⟩ := hp1
    rw [hs1]; dsimp only
    -- Batch 1 (8 issues)
    obtain ⟨s2, hs2, hsym2, hw2_2, hwg2, _, hm2, _⟩ := eval_wgBatch8S (rk0 := lBase k + wgOff wg + 50)
      (wOff := 10 + 20 * k) (gOff := 8 + 16 * k) (by rw [hsym1]; exact hw2) (by rw [hwg1]; exact hwgI)
    rw [hs2]; dsimp only
    have hw3_2 : (s2.symCnts.lookup (warpObjId w 3)).getD 0 = 4 + 4 * k := by
      rw [hsym2 _ hw2_ne_w3.symm, hsym1]; exact hw3
    have hwg2' : (s2.wgIssued.lookup wg).getD 0 = 8 + 16 * k + 8 := by simp [hwg2]
    rcases s2 with ⟨sc2, cs2, wi2, wc2, mw2⟩
    dsimp only at hw2_2 hw3_2 hwg2' hm2
    -- Evaluate p2
    have hp2 : ∃ s3,
        evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [(0, k)] ⟨sc2, cs2, wi2, wc2, mw2⟩ p2 =
          (stripRank (symPair (warpObjId w 2) (20 * k + 18 : Nat) 0) ++
           [(.waitParity (mbarObjId (if k % 2 = 0 then 48 else 56)) ((k % 4) / 2), (k / 2 : ℤ))], [], s3) ∧
        (s3.symCnts.lookup (warpObjId w 2)).getD 0 = 20 * k + 19 ∧
        (s3.symCnts.lookup (warpObjId w 3)).getD 0 = 4 + 4 * k ∧
        (s3.wgIssued.lookup wg).getD 0 = 8 + 16 * k + 8 ∧
        (s3.wgCommits.lookup wg).getD [] = (8 + 16 * k + 8) :: (wc2.lookup wg).getD [] ∧
        (s3.mbarWaitLast.lookup 16).getD (-1) = (((k + 1) / 2 : Nat) : ℤ) ∧
        (s3.mbarWaitLast.lookup 24).getD (-1) = (((k + 2) / 2 : Nat) : ℤ) - 1 ∧
        (s3.mbarWaitLast.lookup 48).getD (-1) = (((k + 2) / 2 : Nat) : ℤ) - 1 ∧
        (s3.mbarWaitLast.lookup 56).getD (-1) = (((k + 1) / 2 : Nat) : ℤ) - 1 := by
      rcases hke_or with hke | hke
      · have h41 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t41 = some 1 := by simp [hlv.ht41, hke]
        have h42 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t42 = some 0 := by simp [hlv.ht42, hke]
        have hph : (if (((k % 4) / 2 : Nat) : ℤ) = ((((k + 1) / 2 : Nat) : ℤ) - 1) % 2
            then (((k + 1) / 2 : Nat) : ℤ) - 1 else (((k + 1) / 2 : Nat) : ℤ) - 1 + 1) = (k / 2 : ℤ) := by split_ifs <;> omega
        dsimp only [p2, consLoopP2]
        rw [evalSimpleOps_cons_warp (r := 20 * k + 18) (by change (sc2.lookup (warpObjId w 2)).getD 0 = _; rw [hw2_2]; omega),
            evalSimpleOps_cons_wgCommit (r := 8 + 16 * k + 8) (csL := (wc2.lookup wg).getD []) hwg2' rfl,
            evalSimpleOps_cons_mbarWait_hit h41 hp15_eq hp15_lt (by rw [hm2]; exact hm48_1) hph,
            evalSimpleOps_cons_mbarWait_skip h42, evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp]
        refine exists_triple_eq ?_ ⟨
          by simp [w, lookup_updateAssoc_self],
          by change (List.lookup (warpObjId w 3) (updateAssoc (warpObjId w 2) _ sc2)).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3, hw3_2],
          hwg2',
          by simp [lookup_updateAssoc_self],
          by rw [lookup_updateAssoc_ne (show (48 : Nat) ≠ 16 by decide), hm2]; exact hm16_1,
          by rw [lookup_updateAssoc_ne (show (48 : Nat) ≠ 24 by decide), hm2]; exact hm24_1,
          by rw [lookup_updateAssoc_self]; dsimp; omega,
          by rw [lookup_updateAssoc_ne (show (48 : Nat) ≠ 56 by decide), hm2, hm56_1]; omega⟩
        simp [hke, stripRank_symPair, w]
      · have h41 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t41 = some 0 := by simp [hlv.ht41, hke]
        have h42 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t42 = some 1 := by simp [hlv.ht42, hke]
        have hph : (if (((k % 4) / 2 : Nat) : ℤ) = (((k / 2 : Nat) : ℤ) - 1) % 2
            then ((k / 2 : Nat) : ℤ) - 1 else ((k / 2 : Nat) : ℤ) - 1 + 1) = (k / 2 : ℤ) := by split_ifs <;> omega
        dsimp only [p2, consLoopP2]
        rw [evalSimpleOps_cons_warp (r := 20 * k + 18) (by change (sc2.lookup (warpObjId w 2)).getD 0 = _; rw [hw2_2]; omega),
            evalSimpleOps_cons_wgCommit (r := 8 + 16 * k + 8) (csL := (wc2.lookup wg).getD []) hwg2' rfl,
            evalSimpleOps_cons_mbarWait_skip h41,
            evalSimpleOps_cons_mbarWait_hit h42 hp15_eq hp15_lt (by rw [hm2]; exact hm56_1) hph,
            evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp]
        refine exists_triple_eq ?_ ⟨
          by simp [w, lookup_updateAssoc_self],
          by change (List.lookup (warpObjId w 3) (updateAssoc (warpObjId w 2) _ sc2)).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3, hw3_2],
          hwg2',
          by simp [lookup_updateAssoc_self],
          by rw [lookup_updateAssoc_ne (show (56 : Nat) ≠ 16 by decide), hm2]; exact hm16_1,
          by rw [lookup_updateAssoc_ne (show (56 : Nat) ≠ 24 by decide), hm2]; exact hm24_1,
          by rw [lookup_updateAssoc_ne (show (56 : Nat) ≠ 48 by decide), hm2, hm48_1]; omega,
          by rw [lookup_updateAssoc_self]; dsimp; omega⟩
        simp [show ¬(k % 2 = 0) by omega, stripRank_symPair, w]
    obtain ⟨s3, hs3, hw2_3, hw3_3, hwg3, hcm3, hm16_3, hm24_3, hm48_3, hm56_3⟩ := hp2
    rw [hs3]; dsimp only
    -- Batch 2 (8 issues)
    obtain ⟨s4, hs4, hsym4, hw2_4, hwg4, hcm4, hm4, _⟩ := eval_wgBatch8S (rk0 := lBase k + wgOff wg + 260) (wOff := 20 * k + 19) (gOff := 8 + 16 * k + 8) hw2_3 hwg3
    rw [hs4]; dsimp only
    have hw3_4 : (s4.symCnts.lookup (warpObjId w 3)).getD 0 = 4 + 4 * k := by
      rw [hsym4 _ hw2_ne_w3.symm]; exact hw3_3
    have hwg4' : (s4.wgIssued.lookup wg).getD 0 = 8 + 16 * k + 16 := by simp [hwg4]
    have hcm4' : (s4.wgCommits.lookup wg).getD [] = (8 + 16 * k + 8) :: (wc2.lookup wg).getD [] := by
      rw [hcm4]; exact hcm3
    rcases s4 with ⟨sc4, cs4, wi4, wc4, mw4⟩
    dsimp only at hw2_4 hw3_4 hwg4' hcm4' hm4
    have hbarA_num : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀
        (if wg = 1 then .var (.iter 0) else t138) =
        some (if wg = 1 then (k : ℤ) else ((k + 1 : Nat) : ℤ)) := by
      rcases hwg with rfl | rfl
      · simpa using hvk
      · simpa [show ¬((2 : Nat) = 1) by decide] using hlv.ht138
    -- Evaluate p3
    have hp3 : ∃ s5,
        evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [(0, k)] ⟨sc4, cs4, wi4, wc4, mw4⟩ p3 =
          (stripRank (symPair (warpObjId w 2) (20 * k + 27 : Nat) 0) ++
           [(.contrib (barObjId (if wg = 1 then 3 else 2)) 1, if wg = 1 then (k : ℤ) else ((k + 1 : Nat) : ℤ)),
            (.waitParity (wgObjId wg (8 + 16 * k + 7)) 0, 0)] ++
           stripRank (symPair (warpObjId w 2) (20 * k + 28 : Nat) 0) ++
           (if isLead then [(.contrib (mbarObjId (if k % 2 = 0 then 40 else 32)) 1, ((k + 1) / 2 : ℤ))] else []) ++
           stripRank (symPair (warpObjId w 3) (4 * k + 4 : Nat) 0) ++
           stripRank (symPair (warpObjId w 3) (4 * k + 5 : Nat) 0) ++
           stripRank (symPair (warpObjId w 3) (4 * k + 6 : Nat) 0) ++
           stripRank (symPair (warpObjId w 3) (4 * k + 7 : Nat) 0) ++
           [(.waitParity (wgObjId wg (8 + 16 * k + 15)) 0, 0)] ++
           stripRank (symPair (warpObjId w 2) (20 * k + 29 : Nat) 0) ++
           (if isLead then [(.contrib (mbarObjId (if k % 2 = 0 then 64 else 72)) 1, (k / 2 : ℤ))] else []),
           [], s5) ∧
        (s5.symCnts.lookup (warpObjId w 2)).getD 0 = 10 + 20 * (k + 1) ∧
        (s5.symCnts.lookup (warpObjId w 3)).getD 0 = 4 + 4 * (k + 1) ∧
        (s5.wgIssued.lookup wg).getD 0 = 8 + 16 * (k + 1) ∧
        s5.mbarWaitLast = mw4 := by
      cases isLead with
      | false =>
        dsimp only [p3, consLoopP3]; simp only [List.flatten_cons, List.flatten_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
        rw [evalSimpleOps_cons_warp (r := 20 * k + 27) (by change (sc4.lookup (warpObjId w 2)).getD 0 = _; rw [hw2_4]),
            evalSimpleOps_cons_wgCommit (r := 8 + 16 * k + 16) (csL := (8 + 16 * k + 8) :: (wc2.lookup wg).getD []) hwg4' hcm4',
            evalSimpleOps_cons_barArrive hbarA_num,
            evalSimpleOps_cons_wgWait (m := 8 + 16 * k + 7) (csL := (8 + 16 * k + 16) :: (8 + 16 * k + 8) :: (wc2.lookup wg).getD []) (by rw [lookup_updateAssoc_self]; rfl) rfl,
            evalSimpleOps_cons_warp (r := 20 * k + 28) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 4 * k + 4) (by change (List.lookup (warpObjId w 3) (updateAssoc (warpObjId w 2) _ (updateAssoc (warpObjId w 2) _ sc4))).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3, lookup_updateAssoc_ne hw2_ne_w3, hw3_4]; omega),
            evalSimpleOps_cons_warp (r := 4 * k + 5) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 4 * k + 6) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 4 * k + 7) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_wgWait (m := 8 + 16 * k + 15) (csL := (8 + 16 * k + 16) :: (8 + 16 * k + 8) :: (wc2.lookup wg).getD []) (by rw [lookup_updateAssoc_self]; rfl) rfl,
            evalSimpleOps_cons_warp (r := 20 * k + 29) (by change (List.lookup (warpObjId w 2) (updateAssoc (warpObjId w 3) _ (updateAssoc (warpObjId w 3) _ (updateAssoc (warpObjId w 3) _ (updateAssoc (warpObjId w 3) _ (updateAssoc (warpObjId w 2) _ _)))))).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_self]; rfl),
            evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp]
        refine exists_triple_eq ?_ ⟨
          by change (List.lookup (warpObjId w 2) (updateAssoc (warpObjId w 2) _ _)).getD 0 = _; rw [lookup_updateAssoc_self]; dsimp; omega,
          by change (List.lookup (warpObjId w 3) (updateAssoc (warpObjId w 2) _ (updateAssoc (warpObjId w 3) _ _))).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3, lookup_updateAssoc_self]; dsimp; omega,
          by rw [hwg4']; omega, rfl⟩
        simp [stripRank_symPair, w]
      | true =>
        rcases hke_or with hke | hke
        · have h105 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t105 = some 0 := by simp [hlv.ht105, hke]
          have h106 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t106 = some 1 := by simp [hlv.ht106, hke]
          have h113 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t113 = some 1 := by simp [hlv.ht113, hke]
          have h114 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t114 = some 0 := by simp [hlv.ht114, hke]
          dsimp only [p3, consLoopP3]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
          rw [evalSimpleOps_cons_warp (r := 20 * k + 27) (by change (sc4.lookup (warpObjId w 2)).getD 0 = _; rw [hw2_4]),
              evalSimpleOps_cons_wgCommit (r := 8 + 16 * k + 16) (csL := (8 + 16 * k + 8) :: (wc2.lookup wg).getD []) hwg4' hcm4',
              evalSimpleOps_cons_barArrive hbarA_num,
              evalSimpleOps_cons_wgWait (m := 8 + 16 * k + 7) (csL := (8 + 16 * k + 16) :: (8 + 16 * k + 8) :: (wc2.lookup wg).getD []) (by rw [lookup_updateAssoc_self]; rfl) rfl,
              evalSimpleOps_cons_warp (r := 20 * k + 28) (by simp [lookup_updateAssoc_self]),
              evalSimpleOps_cons_mbarArrive_skip h105,
              evalSimpleOps_cons_mbarArrive_hit h106 hlv.ht24,
              evalSimpleOps_cons_warp (r := 4 * k + 4) (by change (List.lookup (warpObjId w 3) (updateAssoc (warpObjId w 2) _ (updateAssoc (warpObjId w 2) _ sc4))).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3, lookup_updateAssoc_ne hw2_ne_w3, hw3_4]; omega),
              evalSimpleOps_cons_warp (r := 4 * k + 5) (by simp [lookup_updateAssoc_self]),
              evalSimpleOps_cons_warp (r := 4 * k + 6) (by simp [lookup_updateAssoc_self]),
              evalSimpleOps_cons_warp (r := 4 * k + 7) (by simp [lookup_updateAssoc_self]),
              evalSimpleOps_cons_wgWait (m := 8 + 16 * k + 15) (csL := (8 + 16 * k + 16) :: (8 + 16 * k + 8) :: (wc2.lookup wg).getD []) (by rw [lookup_updateAssoc_self]; rfl) rfl,
              evalSimpleOps_cons_warp (r := 20 * k + 29) (by change (List.lookup (warpObjId w 2) (updateAssoc (warpObjId w 3) _ (updateAssoc (warpObjId w 3) _ (updateAssoc (warpObjId w 3) _ (updateAssoc (warpObjId w 3) _ (updateAssoc (warpObjId w 2) _ _)))))).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_self]; rfl),
              evalSimpleOps_cons_mbarArrive_hit h113 hlv.ht24,
              evalSimpleOps_cons_mbarArrive_skip h114,
              evalSimpleOps_nil]
          simp only [prependRes_mk, prependRes_comp]
          refine exists_triple_eq ?_ ⟨
            by change (List.lookup (warpObjId w 2) (updateAssoc (warpObjId w 2) _ _)).getD 0 = _; rw [lookup_updateAssoc_self]; dsimp; omega,
            by change (List.lookup (warpObjId w 3) (updateAssoc (warpObjId w 2) _ (updateAssoc (warpObjId w 3) _ _))).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3, lookup_updateAssoc_self]; dsimp; omega,
            by rw [hwg4']; omega, rfl⟩
          simp only [hke, ↓reduceIte, stripRank_symPair, List.append_nil, List.cons_append, List.nil_append, w]
          refine Prod.ext ?_ rfl
          simp only [List.cons.injEq, and_true, true_and]
          repeat' (first | rfl | trivial | refine ⟨?_, ?_⟩ | (congr 1; omega))
        · have h105 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t105 = some 1 := by simp [hlv.ht105, hke]
          have h106 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t106 = some 0 := by simp [hlv.ht106, hke]
          have h113 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t113 = some 0 := by simp [hlv.ht113, hke]
          have h114 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ t114 = some 1 := by simp [hlv.ht114, hke]
          dsimp only [p3, consLoopP3]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
          rw [evalSimpleOps_cons_warp (r := 20 * k + 27) (by change (sc4.lookup (warpObjId w 2)).getD 0 = _; rw [hw2_4]),
              evalSimpleOps_cons_wgCommit (r := 8 + 16 * k + 16) (csL := (8 + 16 * k + 8) :: (wc2.lookup wg).getD []) hwg4' hcm4',
              evalSimpleOps_cons_barArrive hbarA_num,
              evalSimpleOps_cons_wgWait (m := 8 + 16 * k + 7) (csL := (8 + 16 * k + 16) :: (8 + 16 * k + 8) :: (wc2.lookup wg).getD []) (by rw [lookup_updateAssoc_self]; rfl) rfl,
              evalSimpleOps_cons_warp (r := 20 * k + 28) (by simp [lookup_updateAssoc_self]),
              evalSimpleOps_cons_mbarArrive_hit h105 hlv.ht23,
              evalSimpleOps_cons_mbarArrive_skip h106,
              evalSimpleOps_cons_warp (r := 4 * k + 4) (by change (List.lookup (warpObjId w 3) (updateAssoc (warpObjId w 2) _ (updateAssoc (warpObjId w 2) _ sc4))).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3, lookup_updateAssoc_ne hw2_ne_w3, hw3_4]; omega),
              evalSimpleOps_cons_warp (r := 4 * k + 5) (by simp [lookup_updateAssoc_self]),
              evalSimpleOps_cons_warp (r := 4 * k + 6) (by simp [lookup_updateAssoc_self]),
              evalSimpleOps_cons_warp (r := 4 * k + 7) (by simp [lookup_updateAssoc_self]),
              evalSimpleOps_cons_wgWait (m := 8 + 16 * k + 15) (csL := (8 + 16 * k + 16) :: (8 + 16 * k + 8) :: (wc2.lookup wg).getD []) (by rw [lookup_updateAssoc_self]; rfl) rfl,
              evalSimpleOps_cons_warp (r := 20 * k + 29) (by change (List.lookup (warpObjId w 2) (updateAssoc (warpObjId w 3) _ (updateAssoc (warpObjId w 3) _ (updateAssoc (warpObjId w 3) _ (updateAssoc (warpObjId w 3) _ (updateAssoc (warpObjId w 2) _ _)))))).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_ne hw2_ne_w3.symm, lookup_updateAssoc_self]; rfl),
              evalSimpleOps_cons_mbarArrive_skip h113,
              evalSimpleOps_cons_mbarArrive_hit h114 hlv.ht22,
              evalSimpleOps_nil]
          simp only [prependRes_mk, prependRes_comp]
          refine exists_triple_eq ?_ ⟨
            by change (List.lookup (warpObjId w 2) (updateAssoc (warpObjId w 2) _ _)).getD 0 = _; rw [lookup_updateAssoc_self]; dsimp; omega,
            by change (List.lookup (warpObjId w 3) (updateAssoc (warpObjId w 2) _ (updateAssoc (warpObjId w 3) _ _))).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3, lookup_updateAssoc_self]; dsimp; omega,
            by rw [hwg4']; omega, rfl⟩
          simp only [show ¬(k % 2 = 0) by omega, ↓reduceIte, stripRank_symPair, List.append_nil, List.cons_append, List.nil_append, w]
          refine Prod.ext ?_ rfl
          simp only [List.cons.injEq, and_true, true_and]
          repeat' (first | rfl | trivial | refine ⟨?_, ?_⟩ | (congr 1; omega))
    obtain ⟨s5, hs5, hw2_5, hw3_5, hwg5, hm5⟩ := hp3
    rw [hs5]; dsimp only
    refine ⟨s5, ?_, hw2_5, hw3_5, hwg5,
      by rw [hm5, hm4]; exact hm16_3, by rw [hm5, hm4]; exact hm24_3,
      by rw [hm5, hm4]; exact hm48_3, by rw [hm5, hm4]; exact hm56_3⟩
    unfold consIter
    simp only [stripRank_flatten, stripRank_append, stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil,
      List.flatten_cons, List.flatten_nil, List.map_cons, List.map_nil, List.append_nil, List.append_assoc]
    have hwg2' : 10 + 20 * k = 20 * k + 10 := by omega
    rw [hwg2']
    cases isLead <;> simp [List.append_assoc, w]
  -- Epilogue
  let epA := consEpA isLead
  let epB := consEpBHead wg isLead ++ consEpBTail isW4
  have hpost : ∀ st2, consInv (n - 1) st2 →
      ∃ st3,
        evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] st2 (epA ++ wgBatch8S wg ++ epB) =
          (stripRank (consEpilogue w wg isLead isW4 n), [], st3) := by
    intro st2 ⟨hw2, hw3, hwgI, hm16, hm24, hm48, hm56⟩
    rcases st2 with ⟨sc, cs, wi, wc, mw⟩
    dsimp only at hw2 hw3 hwgI hm16 hm24 hm48 hm56
    rw [evalSimpleOps_append, evalSimpleOps_append]
    have hc0 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ (.const 0) = some 0 := evalInt_const _ _ _
    have hc1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ (.const 1) = some 1 := evalInt_const _ _ _
    have hp117_eq : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t117 =
        some (((((n - 1) % 4) / 2 : Nat) : ℤ)) := by rw [iterListEnv_nil, ho.ht117]
    have hp117_lt : ((n - 1) % 4) / 2 < 2 := by omega
    have hne_or : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := by omega
    have hepA : ∃ sA,
        evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] ⟨sc, cs, wi, wc, mw⟩ epA =
          ((if isLead then [(.contrib (mbarObjId 8) 1, 0)] else []) ++
           [(.waitParity (mbarObjId (if (n - 1) % 2 = 0 then 48 else 56)) (((n - 1) % 4) / 2), ((n - 1) / 2 : ℤ))],
           [], sA) ∧
        sA.symCnts = sc ∧ sA.wgIssued = wi := by
      rcases hne_or with hne | hne
      · have h116 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t116 = some 1 := by simp [iterListEnv_nil, ho.ht116, hne]
        have h118 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t118 = some 0 := by simp [iterListEnv_nil, ho.ht118, hne]
        have hph : (if ((((n - 1) % 4) / 2 : Nat) : ℤ) = ((((n - 1 + 1) / 2 : Nat) : ℤ) - 1) % 2
            then (((n - 1 + 1) / 2 : Nat) : ℤ) - 1 else (((n - 1 + 1) / 2 : Nat) : ℤ) - 1 + 1) = ((n - 1) / 2 : ℤ) := by split_ifs <;> omega
        cases isLead
        · dsimp only [epA, consEpA]; simp only [List.flatten_cons, List.flatten_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append]
          rw [evalSimpleOps_cons_mbarWait_hit h116 hp117_eq hp117_lt hm48 hph,
              evalSimpleOps_cons_mbarWait_skip h118, evalSimpleOps_nil]
          simp only [prependRes_mk, prependRes_comp]
          exact exists_triple_eq (by simp [hne]) ⟨rfl, rfl⟩
        · dsimp only [epA, consEpA]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
          rw [evalSimpleOps_cons_mbarArrive_hit hc1 hc0,
              evalSimpleOps_cons_mbarWait_hit h116 hp117_eq hp117_lt hm48 hph,
              evalSimpleOps_cons_mbarWait_skip h118, evalSimpleOps_nil]
          simp only [prependRes_mk, prependRes_comp]
          exact exists_triple_eq (by simp [hne]) ⟨rfl, rfl⟩
      · have h116 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t116 = some 0 := by simp [iterListEnv_nil, ho.ht116, hne]
        have h118 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t118 = some 1 := by simp [iterListEnv_nil, ho.ht118, hne]
        have hph : (if ((((n - 1) % 4) / 2 : Nat) : ℤ) = ((((n - 1) / 2 : Nat) : ℤ) - 1) % 2
            then (((n - 1) / 2 : Nat) : ℤ) - 1 else (((n - 1) / 2 : Nat) : ℤ) - 1 + 1) = ((n - 1) / 2 : ℤ) := by split_ifs <;> omega
        cases isLead
        · dsimp only [epA, consEpA]; simp only [List.flatten_cons, List.flatten_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append]
          rw [evalSimpleOps_cons_mbarWait_skip h116,
              evalSimpleOps_cons_mbarWait_hit h118 hp117_eq hp117_lt hm56 hph, evalSimpleOps_nil]
          simp only [prependRes_mk, prependRes_comp]
          exact exists_triple_eq (by simp [show ¬((n - 1) % 2 = 0) by omega]) ⟨rfl, rfl⟩
        · dsimp only [epA, consEpA]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
          rw [evalSimpleOps_cons_mbarArrive_hit hc1 hc0,
              evalSimpleOps_cons_mbarWait_skip h116,
              evalSimpleOps_cons_mbarWait_hit h118 hp117_eq hp117_lt hm56 hph, evalSimpleOps_nil]
          simp only [prependRes_mk, prependRes_comp]
          exact exists_triple_eq (by simp [show ¬((n - 1) % 2 = 0) by omega]) ⟨rfl, rfl⟩
    obtain ⟨sA, hsA, hsymA, hwgA⟩ := hepA
    rw [hsA]; dsimp only
    obtain ⟨sB, hsB, hsymB, hw2B, hwgB, _, _, _⟩ := eval_wgBatch8S (rk0 := eBase n + 250)
      (wOff := 10 + 20 * (n - 1)) (gOff := 8 + 16 * (n - 1)) (by rw [hsymA]; exact hw2) (by rw [hwgA]; exact hwgI)
    rw [hsB]; dsimp only
    have hw3B : (sB.symCnts.lookup (warpObjId w 3)).getD 0 = 4 + 4 * (n - 1) := by
      rw [hsymB _ hw2_ne_w3.symm, hsymA]; exact hw3
    have hwgB' : (sB.wgIssued.lookup wg).getD 0 = 8 + 16 * (n - 1) + 8 := by simp [hwgB]
    rcases sB with ⟨scB, csB, wiB, wcB, mwB⟩
    dsimp only at hw2B hw3B hwgB'
    have h131 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t131 = some ((n / 2 : Nat) : ℤ) := by rw [iterListEnv_nil, ho.ht131]
    have h132 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t132 = some (((n - 1) / 2 : Nat) : ℤ) := by rw [iterListEnv_nil, ho.ht132]
    have hwg_off : 10 + 20 * (n - 1) = 20 * (n - 1) + 10 := by omega
    have htail : ∀ (stT : DynEvalState),
        (stT.symCnts.lookup (warpObjId w 3)).getD 0 = 4 + 4 * (n - 1) →
        ∃ sT, evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] stT (consEpBTail isW4) =
          (stripRank (symPair (warpObjId w 3) (4 * (n - 1) + 4 : Nat) 0) ++
           stripRank (symPair (warpObjId w 3) (4 * (n - 1) + 5 : Nat) 0) ++
           stripRank (symPair (warpObjId w 3) (4 * (n - 1) + 6 : Nat) 0) ++
           stripRank (symPair (warpObjId w 3) (4 * (n - 1) + 7 : Nat) 0) ++
           stripRank (symPair (barObjId 1) 0 0) ++
           [(.contrib (barObjId 1) 1, 1)] ++
           (if isW4 then stripRank (symPair (barObjId 1) 1 0) else []), [], sT) := by
      intro stT hw3T
      rcases stT with ⟨scT, csT, wiT, wcT, mwT⟩
      dsimp only at hw3T
      cases isW4
      · dsimp only [consEpBTail]; simp only [List.flatten_cons, List.flatten_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
        rw [evalSimpleOps_cons_warp (r := 4 * (n - 1) + 4) (by change (scT.lookup (warpObjId w 3)).getD 0 = _; rw [hw3T]; omega),
            evalSimpleOps_cons_warp (r := 4 * (n - 1) + 5) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 4 * (n - 1) + 6) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 4 * (n - 1) + 7) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_barSync hc0, evalSimpleOps_cons_barArrive hc1, evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp]
        exact exists_triple_eq2 (by simp [stripRank_symPair, w])
      · dsimp only [consEpBTail]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
        rw [evalSimpleOps_cons_warp (r := 4 * (n - 1) + 4) (by change (scT.lookup (warpObjId w 3)).getD 0 = _; rw [hw3T]; omega),
            evalSimpleOps_cons_warp (r := 4 * (n - 1) + 5) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 4 * (n - 1) + 6) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_warp (r := 4 * (n - 1) + 7) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_cons_barSync hc0, evalSimpleOps_cons_barArrive hc1, evalSimpleOps_cons_barSync hc1, evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp]
        exact exists_triple_eq2 (by simp [stripRank_symPair, w])
    rw [show epB = consEpBHead wg isLead ++ consEpBTail isW4 from rfl, evalSimpleOps_append]
    have hhead : ∃ sH,
        evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [] ⟨scB, csB, wiB, wcB, mwB⟩ (consEpBHead wg isLead) =
          (stripRank (symPair (warpObjId w 2) (20 * (n - 1) + 18 : Nat) 0) ++
           [(.waitParity (wgObjId wg (8 + 16 * (n - 1) + 7)) 0, 0)] ++
           stripRank (symPair (warpObjId w 2) (20 * (n - 1) + 19 : Nat) 0) ++
           (if isLead then [(.contrib (mbarObjId (if (n - 1) % 2 = 0 then 64 else 72)) 1, ((n - 1) / 2 : ℤ))] else []),
           [], sH) ∧
        (sH.symCnts.lookup (warpObjId w 3)).getD 0 = 4 + 4 * (n - 1) := by
      cases isLead
      · dsimp only [consEpBHead]; simp only [List.flatten_cons, List.flatten_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
        rw [evalSimpleOps_cons_warp (r := 20 * (n - 1) + 18) (by change (scB.lookup (warpObjId w 2)).getD 0 = _; rw [hw2B]; omega),
            evalSimpleOps_cons_wgCommit (r := 8 + 16 * (n - 1) + 8) (csL := (wcB.lookup wg).getD []) hwgB' rfl,
            evalSimpleOps_cons_wgWait (m := 8 + 16 * (n - 1) + 7) (csL := (8 + 16 * (n - 1) + 8) :: (wcB.lookup wg).getD []) (by rw [lookup_updateAssoc_self]; rfl) rfl,
            evalSimpleOps_cons_warp (r := 20 * (n - 1) + 19) (by simp [lookup_updateAssoc_self]),
            evalSimpleOps_nil]
        simp only [prependRes_mk, prependRes_comp]
        exact exists_triple_eq (by simp [stripRank_symPair, w]) (by change (List.lookup (warpObjId w 3) (updateAssoc (warpObjId w 2) _ (updateAssoc (warpObjId w 2) _ scB))).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3, lookup_updateAssoc_ne hw2_ne_w3, hw3B])
      · rcases hne_or with hne | hne
        · have h116 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t116 = some 1 := by simp [iterListEnv_nil, ho.ht116, hne]
          have h118 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t118 = some 0 := by simp [iterListEnv_nil, ho.ht118, hne]
          dsimp only [consEpBHead]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
          rw [evalSimpleOps_cons_warp (r := 20 * (n - 1) + 18) (by change (scB.lookup (warpObjId w 2)).getD 0 = _; rw [hw2B]; omega),
              evalSimpleOps_cons_wgCommit (r := 8 + 16 * (n - 1) + 8) (csL := (wcB.lookup wg).getD []) hwgB' rfl,
              evalSimpleOps_cons_wgWait (m := 8 + 16 * (n - 1) + 7) (csL := (8 + 16 * (n - 1) + 8) :: (wcB.lookup wg).getD []) (by rw [lookup_updateAssoc_self]; rfl) rfl,
              evalSimpleOps_cons_warp (r := 20 * (n - 1) + 19) (by simp [lookup_updateAssoc_self]),
              evalSimpleOps_cons_mbarArrive_hit h116 h131,
              evalSimpleOps_cons_mbarArrive_skip h118, evalSimpleOps_nil]
          simp only [prependRes_mk, prependRes_comp]
          refine exists_triple_eq ?_ (by change (List.lookup (warpObjId w 3) (updateAssoc (warpObjId w 2) _ (updateAssoc (warpObjId w 2) _ scB))).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3, lookup_updateAssoc_ne hw2_ne_w3, hw3B])
          simp only [hne, ↓reduceIte, stripRank_symPair, List.append_nil, List.cons_append, List.nil_append, w]
          refine Prod.ext ?_ rfl
          simp only [List.cons.injEq, and_true, true_and]
          repeat' (first | rfl | trivial | refine ⟨?_, ?_⟩ | (congr 1; omega))
        · have h116 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t116 = some 0 := by simp [iterListEnv_nil, ho.ht116, hne]
          have h118 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ t118 = some 1 := by simp [iterListEnv_nil, ho.ht118, hne]
          dsimp only [consEpBHead]; simp only [List.flatten_cons, List.flatten_nil, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
          rw [evalSimpleOps_cons_warp (r := 20 * (n - 1) + 18) (by change (scB.lookup (warpObjId w 2)).getD 0 = _; rw [hw2B]; omega),
              evalSimpleOps_cons_wgCommit (r := 8 + 16 * (n - 1) + 8) (csL := (wcB.lookup wg).getD []) hwgB' rfl,
              evalSimpleOps_cons_wgWait (m := 8 + 16 * (n - 1) + 7) (csL := (8 + 16 * (n - 1) + 8) :: (wcB.lookup wg).getD []) (by rw [lookup_updateAssoc_self]; rfl) rfl,
              evalSimpleOps_cons_warp (r := 20 * (n - 1) + 19) (by simp [lookup_updateAssoc_self]),
              evalSimpleOps_cons_mbarArrive_skip h116,
              evalSimpleOps_cons_mbarArrive_hit h118 h132, evalSimpleOps_nil]
          simp only [prependRes_mk, prependRes_comp]
          refine exists_triple_eq ?_ (by change (List.lookup (warpObjId w 3) (updateAssoc (warpObjId w 2) _ (updateAssoc (warpObjId w 2) _ scB))).getD 0 = _; rw [lookup_updateAssoc_ne hw2_ne_w3, lookup_updateAssoc_ne hw2_ne_w3, hw3B])
          simp only [show ¬((n - 1) % 2 = 0) by omega, ↓reduceIte, stripRank_symPair, List.append_nil, List.cons_append, List.nil_append, w]
          refine Prod.ext ?_ rfl
          simp only [List.cons.injEq, and_true, true_and]
          repeat' (first | rfl | trivial | refine ⟨?_, ?_⟩ | (congr 1; omega))
    obtain ⟨sH, hsH, hw3H⟩ := hhead
    rw [hsH]; dsimp only
    obtain ⟨sT, hsT⟩ := htail sH hw3H
    rw [hsT]; dsimp only
    refine ⟨sT, ?_⟩
    unfold consEpilogue
    rw [hwg_off]
    simp only [stripRank_flatten, stripRank_append, stripRank_symPair, stripRank_optL, stripRank_cons, stripRank_nil,
      List.flatten_cons, List.flatten_nil, List.map_cons, List.map_nil, List.append_nil, List.append_assoc]
    cases isLead <;> cases isW4 <;> simp [List.append_assoc, w]
  -- Combine prologue + loop + epilogue
  obtain ⟨st1, hpre_eq, hw2_0, hw3_0, hwg_0, hm16_0, hm24_0, hm48_0, hm56_0⟩ := hpre
  have hinv0 : consInv 0 st1 := ⟨hw2_0, hw3_0, hwg_0, hm16_0, hm24_0, hm48_0, hm56_0⟩
  obtain ⟨st2, hloop_eq, hinvEnd⟩ := foldl_range_step (n - 1) st1
    (fun st k => evalSimpleOps t (cutThreadEnv cuts L cid t) M₀ [(0, k)] st (consLoopBodyS wg isLead))
    consInv
    (fun k => stripRank (consIter w wg isLead k))
    (fun _ => ([] : List (List (SyncAct × ℤ))))
    hinv0 hloop_step
  obtain ⟨st3, hpost_eq⟩ := hpost st2 hinvEnd
  refine ⟨st3, ?_⟩
  have hgroup_eq : consGroupS wg isLead isW4 =
      (preA ++ wgBatch8S wg ++ preB).map SimpleItem.op ++
      [.loop0 t79 t7 (consLoopBodyS wg isLead)] ++
      (epA ++ wgBatch8S wg ++ epB).map SimpleItem.op := rfl
  rw [hgroup_eq, evalSimple_append, evalSimple_append, hmap_ops, hpre_eq]; dsimp only
  have hloop_item : evalSimple t (cutThreadEnv cuts L cid t) M₀ [] st1 [.loop0 t79 t7 (consLoopBodyS wg isLead)] =
      ((List.range (n - 1)).flatMap (fun k => stripRank (consIter w wg isLead k)), [], st2) := by
    simp only [evalSimple, evalSimpleOne, iterListEnv_nil, ho.ht79, ho.ht7, List.append_nil]
    have hfl_nil : (List.range (n - 1)).flatMap (fun _ => ([] : List (List (SyncAct × ℤ)))) = [] := by
      simp
    rw [hfl_nil] at hloop_eq
    by_cases hn2 : 2 ≤ n
    · simp only [hn2, ↓reduceIte, Int.toNat_natCast]; exact hloop_eq
    · have hn1' : n = 1 := by omega
      have h0 : n - 1 = 0 := by omega
      simp only [hn2, ↓reduceIte]; rw [h0] at hloop_eq; simpa [h0] using hloop_eq
  rw [hloop_item, hmap_ops, hpost_eq]; dsimp only
  unfold consProg
  simp only [stripRank_append, stripRank_flatMap, List.append_assoc, List.append_nil]

theorem ths_spec {L : Launch ℝ} {M₀ : Mem ℝ} {sz : (memSpec (𝕜 := ℝ)).Sizes}
    {cuts : CutVal} {cid : Dim3} {z16 : ℤ}
    (hSafe : SafeTmaLaunch L M₀ sz)
    (hp16 : ∀ t, cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int z16))
    (hz_lo : 1 ≤ z16) (hz_hi : z16 < 2 ^ 31) :
    let n := ((z16 + 127) / 128).toNat
    (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n ∧
    ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1) := by
  set n := ((z16 + 127) / 128).toNat
  have hcta : ∀ t < 384,
      (summary.evalCtaThread L cid M₀ cuts t).1.1 = stripRank (threadProg n t) ∧
      (summary.evalCtaThread L cid M₀ cuts t).2 =
        if t = 0 then (List.range (numCopies n)).map (fun c => stripRank (copyProg n c)) else [] := by
    intro t ht
    have hdyn : summary.dynamicCopyWg = true := rfl
    unfold evalCtaThread
    simp only [hdyn, ↓reduceIte, find_group_eq t ht]
    by_cases h0 : t = 0
    · subst h0
      simp only [↓reduceIte, evalItemsDyn_eq_evalSimple _ _ _ _ _ _ g0_ok, g0_simple]
      obtain ⟨st, hst⟩ := eval_prodGroup (t := 0) (isLead := true) (by decide) (fun _ => rfl) hSafe (hp16 0) hz_lo hz_hi
      rw [hst]; simp [threadProg, n]
    · by_cases h32 : t < 32
      · simp only [h0, h32, ↓reduceIte, evalItemsDyn_eq_evalSimple _ _ _ _ _ _ g1_ok, g1_simple]
        obtain ⟨st, hst⟩ := eval_prodGroup (t := t) (isLead := false) h32 (by intro h; cases h) hSafe (hp16 t) hz_lo hz_hi
        rw [hst]; simp [threadProg, h0, h32, n]
      · by_cases h128 : t < 128
        · simp only [h0, h32, h128, ↓reduceIte, evalItemsDyn_eq_evalSimple _ _ _ _ _ _ g2_ok, g2_simple]
          obtain ⟨st, hst⟩ := eval_idleGroup (L := L) (M₀ := M₀) (cuts := cuts) (cid := cid) (t := t)
          rw [hst]; simp [threadProg, h0, h32, h128]
        · by_cases he128 : t = 128
          · subst he128
            simp only [show ¬(128 = 0) by decide, show ¬(128 < 32) by decide, show ¬(128 < 128) by decide,
              ↓reduceIte, evalItemsDyn_eq_evalSimple _ _ _ _ _ _ g3_ok, g3_simple]
            obtain ⟨st, hst⟩ := eval_consGroup (t := 128) (wg := 1) (isLead := true) (isW4 := true)
              (Or.inl rfl) (hp16 128) hz_lo hz_hi
            rw [hst]; simp [threadProg, n]
          · by_cases h160 : t < 160
            · simp only [h0, h32, h128, he128, h160, ↓reduceIte, evalItemsDyn_eq_evalSimple _ _ _ _ _ _ g4_ok, g4_simple]
              obtain ⟨st, hst⟩ := eval_consGroup (t := t) (wg := 1) (isLead := false) (isW4 := true)
                (Or.inl rfl) (hp16 t) hz_lo hz_hi
              have hm : (t % 32 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
              rw [hst]; simp [threadProg, h0, h32, h128, show t < 384 by omega, show t < 256 by omega, hm, h160, n]
            · by_cases h256 : t < 256
              · by_cases hm : t % 32 = 0
                · simp only [h0, h32, h128, he128, h160, h256, hm, and_self, ↓reduceIte,
                    evalItemsDyn_eq_evalSimple _ _ _ _ _ _ g5_ok, g5_simple]
                  obtain ⟨st, hst⟩ := eval_consGroup (t := t) (wg := 1) (isLead := true) (isW4 := false)
                    (Or.inl rfl) (hp16 t) hz_lo hz_hi
                  have hmb : (t % 32 == 0) = true := beq_iff_eq.mpr hm
                  rw [hst]; simp [threadProg, h0, h32, h128, ht, h256, hmb, h160, n]
                · simp only [h0, h32, h128, he128, h160, h256, hm, and_false, ↓reduceIte,
                    evalItemsDyn_eq_evalSimple _ _ _ _ _ _ g6_ok, g6_simple]
                  obtain ⟨st, hst⟩ := eval_consGroup (t := t) (wg := 1) (isLead := false) (isW4 := false)
                    (Or.inl rfl) (hp16 t) hz_lo hz_hi
                  have hmb : (t % 32 == 0) = false := beq_eq_false_iff_ne.mpr hm
                  rw [hst]; simp [threadProg, h0, h32, h128, ht, h256, hmb, h160, n]
              · by_cases hm : t % 32 = 0
                · simp only [h0, h32, h128, he128, h160, h256, hm, false_and, ↓reduceIte,
                    evalItemsDyn_eq_evalSimple _ _ _ _ _ _ g7_ok, g7_simple]
                  obtain ⟨st, hst⟩ := eval_consGroup (t := t) (wg := 2) (isLead := true) (isW4 := false)
                    (Or.inr rfl) (hp16 t) hz_lo hz_hi
                  have hmb : (t % 32 == 0) = true := beq_iff_eq.mpr hm
                  rw [hst]; simp [threadProg, h0, h32, h128, ht, h256, hmb, h160, n]
                · simp only [h0, h32, h128, he128, h160, h256, hm, false_and, ↓reduceIte,
                    evalItemsDyn_eq_evalSimple _ _ _ _ _ _ g8_ok, g8_simple]
                  obtain ⟨st, hst⟩ := eval_consGroup (t := t) (wg := 2) (isLead := false) (isW4 := false)
                    (Or.inr rfl) (hp16 t) hz_lo hz_hi
                  have hmb : (t % 32 == 0) = false := beq_eq_false_iff_ne.mpr hm
                  rw [hst]; simp [threadProg, h0, h32, h128, ht, h256, hmb, h160, n]
  have hcopy_flat : ((List.range 384).map (summary.evalCtaThread L cid M₀ cuts)).flatMap (·.2) =
      (List.range (numCopies n)).map (fun c => stripRank (copyProg n c)) := by
    rw [List.flatMap_map]
    have hsplit : List.range 384 = 0 :: (List.range 383).map (· + 1) := by decide
    rw [hsplit, List.flatMap_cons]
    have h0 := (hcta 0 (by decide)).2
    simp only [↓reduceIte] at h0
    have hrest : ((List.range 383).map (· + 1)).flatMap (fun t => (summary.evalCtaThread L cid M₀ cuts t).2) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro t ht
      rw [List.mem_map] at ht
      obtain ⟨k, hk, rfl⟩ := ht
      rw [List.mem_range] at hk
      have hne : k + 1 ≠ 0 := by omega
      have h2 := (hcta (k + 1) (by omega)).2
      simp only [hne, ↓reduceIte] at h2
      exact h2
    rw [h0, hrest, List.append_nil]
  have hlist : (summary.allEvaluatedThreads L cid M₀ cuts).toList =
      ((List.range 384).map (fun t => stripRank (threadProg n t))) ++
      ((List.range (numCopies n)).map (fun c => stripRank (copyProg n c))) := by
    unfold allEvaluatedThreads
    have hntid : summary.ntid = 384 := rfl
    rw [hntid, List.toList_toArray, hcopy_flat]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun t ht => (hcta t (List.mem_range.mp ht)).1
  have hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n := by
    rw [← Array.length_toList, hlist, List.length_append, List.length_map, List.length_map,
      List.length_range, List.length_range]
  refine ⟨hsz, fun t => ?_⟩
  have ht_sz : t.1 < (summary.allEvaluatedThreads L cid M₀ cuts).size := t.2
  have hget : (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'ht_sz =
      ((List.range 384).map (fun t => stripRank (threadProg n t)) ++
       (List.range (numCopies n)).map (fun c => stripRank (copyProg n c)))[t.1]'(by rw [← hlist, Array.length_toList]; exact ht_sz) := by
    rw [← Array.getElem_toList]; simp only [hlist]
  change (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'ht_sz = _
  rw [hget]
  by_cases ht384 : t.1 < 384
  · rw [List.getElem_append_left (by simp [ht384])]
    simp [ht384]
  · rw [List.getElem_append_right (by simp; omega)]
    have hlt : t.1 - 384 < numCopies n := by have := t.2; unfold numSyncThreads at this; omega
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    unfold threadProg
    have h0 : ¬(t.1 = 0) := by omega
    have h32 : ¬(t.1 < 32) := by omega
    have h128 : ¬(t.1 < 128) := by omega
    simp only [h0, h32, h128, ht384, ↓reduceIte]

/-! ## 4. Per-Object DLF Conditions (`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`) -/

private def objOfAct : SyncAct → Nat
  | .contrib o _ => o
  | .waitParity o _ => o
  | .waitRound o => o

private theorem mem_of_contrib {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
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
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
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
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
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
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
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
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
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
    (hn1 : 1 ≤ n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    {t : Fin (summary.numSyncThreads L cid M₀ cuts)} {i j : Nat} {p₁ p₂ : RankedAct}
    (hi : (threadProg n t.1)[i]? = some p₁)
    (hj : (threadProg n t.1)[j]? = some p₂)
    (hlt : p₁.2.2 < p₂.2.2) :
    (summary.syncModel L cid M₀ cuts).Before (summary.syncPlan L cid M₀ cuts) (t, i) (t, j) := by
  have hi' := getElem?_lt_length hi
  have hj' := getElem?_lt_length hj
  have hp1 : (threadProg n t.1)[i]'hi' = p₁ := Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hi)
  have hp2 : (threadProg n t.1)[j]'hj' = p₂ := Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans hj)
  obtain ⟨_, hstrict⟩ := threadProg_strict n t.1 hn1
  have hij : i < j := (hstrict.lt_iff hi' hj').mpr (by rw [hp1, hp2]; exact hlt)
  have hlen : ((summary.syncModel L cid M₀ cuts).prog t).length = (threadProg n t.1).length := by
    simp [syncModel_prog_eq hths t]
  exact SyncModel.before_of_prog_lt t hij (by rw [hlen]; exact hj')

private theorem idx_eq_of_rank_eq {n t i j : Nat} {p₁ p₂ : RankedAct} (hn1 : 1 ≤ n)
    (hi : (threadProg n t)[i]? = some p₁)
    (hj : (threadProg n t)[j]? = some p₂)
    (hr : p₁.2.2 = p₂.2.2) : i = j := by
  have hi' := getElem?_lt_length hi
  have hj' := getElem?_lt_length hj
  have hp1 : (threadProg n t)[i]'hi' = p₁ := Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hi)
  have hp2 : (threadProg n t)[j]'hj' = p₂ := Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans hj)
  obtain ⟨_, hstrict⟩ := threadProg_strict n t hn1
  exact hstrict.eq_of_rank_eq hi' hj' (by rw [hp1, hp2]; exact hr)

private theorem hasContribAct_eq_true_iff {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    (o : Nat) :
    hasContribAct (summary.allEvaluatedThreads L cid M₀ cuts) o = true ↔
      ∃ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
        p ∈ threadProg n t.1 ∧ ∃ a, p.1 = .contrib o a := by
  unfold hasContribAct
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨t, ht, hacts⟩
    have hteq : (summary.allEvaluatedThreads L cid M₀ cuts)[t]'ht = stripRank (threadProg n t) := hths ⟨t, ht⟩
    rw [hteq, stripRank, List.any_eq_true] at hacts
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
    have hteq := hths ⟨t, ht⟩
    rw [hteq, stripRank, List.any_eq_true]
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

open Classical in
private theorem sum_contrib_eq {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hn1 : 1 ≤ n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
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
    have hij := idx_eq_of_rank_eq hn1 hga hgb (by rw [hpa, hpb])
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

open Classical in
/-- Two-piece contribution sum when threads may contribute at two distinct ranks `rk₁ ≠ rk₂`
(e.g. `barObjId 1` round 1, or `barObjId 2` round 0). -/
private theorem sum_contrib_two_eq {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hn1 : 1 ≤ n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    {o : Nat} {J : ℤ}
    (S₁ S₂ : Finset (Fin (summary.numSyncThreads L cid M₀ cuts)))
    (rk₁ rk₂ : Nat) (hrk_ne : rk₁ ≠ rk₂)
    (hmem₁ : ∀ t ∈ S₁, (.contrib o 1, J, rk₁) ∈ threadProg n t.1)
    (hmem₂ : ∀ t ∈ S₂, (.contrib o 1, J, rk₂) ∈ threadProg n t.1)
    (honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → (∃ a, p.1 = .contrib o a) → p.2.1 = J →
      (t ∈ S₁ ∧ p = (.contrib o 1, J, rk₁)) ∨ (t ∈ S₂ ∧ p = (.contrib o 1, J, rk₂))) :
    ∑ e ∈ (summary.syncModel L cid M₀ cuts).events.filter
        (fun e => (summary.syncModel L cid M₀ cuts).contribObj? e = some o ∧
          (summary.syncPlan L cid M₀ cuts).num e = J),
      (summary.syncModel L cid M₀ cuts).amount e =
    S₁.card + S₂.card := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let E := M.events.filter (fun e => M.contribObj? e = some o ∧ P.num e = J)
  let E₁ := E.filter (fun e => (threadProg n e.1.1)[e.2]? = some (.contrib o 1, J, rk₁))
  let E₂ := E.filter (fun e => (threadProg n e.1.1)[e.2]? = some (.contrib o 1, J, rk₂))
  have hunion : E = E₁ ∪ E₂ := by
    ext e
    simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
      obtain ⟨p, hget, hact, hpnum, _⟩ := mem_of_contrib hths hc
      rcases honly e.1 p (List.mem_of_getElem? hget) ⟨_, hact⟩ (by rw [← hpnum, hnum]) with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl ⟨he, hget⟩
      · exact Or.inr ⟨he, hget⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨_, g1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, g2⟩ := Finset.mem_filter.mp h2
    rw [g1] at g2; injection g2 with g2; exact hrk_ne (by simpa using congrArg (fun x : RankedAct => x.2.2) g2)
  have hsum_half : ∀ (S : Finset (Fin (summary.numSyncThreads L cid M₀ cuts))) (rk : Nat),
      (∀ t ∈ S, (.contrib o 1, J, rk) ∈ threadProg n t.1) →
      (∀ e ∈ E.filter (fun e => (threadProg n e.1.1)[e.2]? = some (.contrib o 1, J, rk)), e.1 ∈ S) →
      ∑ e ∈ E.filter (fun e => (threadProg n e.1.1)[e.2]? = some (.contrib o 1, J, rk)), M.amount e = S.card := by
    intro S rk hmem hsub
    rw [show S.card = ∑ _t ∈ S, (1 : Nat) by simp]
    apply Finset.sum_bij (fun e _ => e.1)
    · exact hsub
    · rintro ⟨t, i⟩ ha ⟨t', j⟩ hb (rfl : t = t')
      obtain ⟨_, ga⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, gb⟩ := Finset.mem_filter.mp hb
      exact Prod.ext rfl (idx_eq_of_rank_eq hn1 ga gb rfl)
    · intro t ht
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hmem t ht)
      obtain ⟨hc, _, hn⟩ := contrib_of_getElem? hths hi
      exact ⟨(t, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨SyncModel.mem_events_of_contrib hc, hc, hn⟩, hi⟩, rfl⟩
    · intro e he
      exact (contrib_of_getElem? hths (Finset.mem_filter.mp he).2).2.1
  have hsum1 : ∑ e ∈ E₁, M.amount e = S₁.card := hsum_half S₁ rk₁ hmem₁ fun e he => by
    obtain ⟨heE, hget⟩ := Finset.mem_filter.mp he
    obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp heE
    obtain ⟨p, hget', hact, hpnum, _⟩ := mem_of_contrib hths hc
    have hp : p = (.contrib o 1, J, rk₁) := Option.some.inj (hget'.symm.trans hget); subst hp
    rcases honly e.1 _ (List.mem_of_getElem? hget) ⟨_, hact⟩ (by rw [← hpnum, hnum]) with ⟨ht, _⟩ | ⟨_, hbad⟩
    · exact ht
    · exact absurd (congrArg (fun x : RankedAct => x.2.2) hbad) hrk_ne
  have hsum2 : ∑ e ∈ E₂, M.amount e = S₂.card := hsum_half S₂ rk₂ hmem₂ fun e he => by
    obtain ⟨heE, hget⟩ := Finset.mem_filter.mp he
    obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp heE
    obtain ⟨p, hget', hact, hpnum, _⟩ := mem_of_contrib hths hc
    have hp : p = (.contrib o 1, J, rk₂) := Option.some.inj (hget'.symm.trans hget); subst hp
    rcases honly e.1 _ (List.mem_of_getElem? hget) ⟨_, hact⟩ (by rw [← hpnum, hnum]) with ⟨_, hbad⟩ | ⟨ht, _⟩
    · exact absurd (congrArg (fun x : RankedAct => x.2.2) hbad).symm hrk_ne
    · exact ht
  change ∑ e ∈ E, M.amount e = S₁.card + S₂.card
  rw [hunion, Finset.sum_union hdisj, hsum1, hsum2]

private theorem unused_of_no_mem {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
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
    (hn1 : 1 ≤ n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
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
      rw [sum_contrib_eq hn1 hths S (fun _ => 1) (fun _ => mid J - 2)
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
    have e2 : M.Before P (t, i) (t, j) := before_of_rank_lt hn1 hths hi hgy (hmono rx ry (by omega) hry)
    exact SyncModel.before_trans e1 e2
  · rintro ⟨t, i⟩ hw hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    obtain ⟨htS, rw_, hrw, rfl | rfl⟩ := honly t pw (List.mem_of_getElem? hgw) hobw
    · rcases haw with ⟨_, h⟩ | h <;> cases h
    · have hlt' : rw_ + 1 < ph := by dsimp only at hnw; rw [hph] at hlt; omega
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hmem t htS (rw_ + 1) hlt').1
      obtain ⟨hcj, _, hnj⟩ := contrib_of_getElem? hths hj
      refine ⟨(t, j), hcj, by dsimp only at hnw; rw [hnj, hnw]; omega, ?_⟩
      exact before_of_rank_lt hn1 hths hgw hj (hmono rw_ (rw_ + 1) (by omega) hlt')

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

/-! ### Component Membership Classifiers & Rank Functions -/

private theorem mem_symPair_iff {p : RankedAct} {o mid : Nat} {r : ℤ} :
    p ∈ symPair o r mid ↔ p = (.contrib o 1, r, mid - 2) ∨ p = (.waitRound o, r, mid + 2) := by
  simp [symPair]

private theorem objOfAct_of_mem_symPair {p : RankedAct} {o mid : Nat} {r : ℤ}
    (h : p ∈ symPair o r mid) : objOfAct p.1 = o := by
  rcases mem_symPair_iff.mp h with rfl | rfl <;> rfl

private theorem mem_optL {b : Bool} {xs : List RankedAct} {x : RankedAct} (h : x ∈ optL b xs) :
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

private theorem objOfAct_ne_of_commonPrefix {w o : Nat} {p : RankedAct}
    (hp : p ∈ commonPrefix w) (hne : o ≠ warpObjId w 0) : objOfAct p.1 ≠ o := by
  obtain ⟨_, _, hs⟩ := commonPrefix_mem hp
  rw [objOfAct_of_mem_symPair hs]; exact hne.symm

private def prodW1Mid (n r : Nat) : Nat :=
  if r < 6 then 200 + 20 * r
  else if r = 6 then 1020 else if r = 7 then 1040 else if r = 8 then 1070
  else if r = 9 then 1120 else if r = 10 then 1140 else if r = 11 then 1170
  else
    let k := (r - 12) / 6
    let u := (r - 12) % 6
    if k < n - 1 then
      lBase k + (if u = 0 then 20 else if u = 1 then 40 else if u = 2 then 70
        else if u = 3 then 120 else if u = 4 then 140 else 170)
    else
      eBase n + (if u = 0 then 20 else if u = 1 then 40 else 70)

private theorem prodW1Mid_step (n r : Nat) (hn1 : 1 ≤ n) (hr : r + 1 < 6 * n + 9) :
    prodW1Mid n r + 2 < prodW1Mid n (r + 1) - 2 := by
  unfold prodW1Mid
  by_cases h12 : r < 12
  · interval_cases r
    all_goals (norm_num [lBase, eBase]; try split_ifs) <;> omega
  · have h12' : ¬(r + 1 < 6) := by omega
    simp only [show ¬(r < 6) by omega, show ¬(r = 6) by omega, show ¬(r = 7) by omega,
      show ¬(r = 8) by omega, show ¬(r = 9) by omega, show ¬(r = 10) by omega, show ¬(r = 11) by omega,
      h12', show ¬(r + 1 = 6) by omega, show ¬(r + 1 = 7) by omega, show ¬(r + 1 = 8) by omega,
      show ¬(r + 1 = 9) by omega, show ¬(r + 1 = 10) by omega, show ¬(r + 1 = 11) by omega, ↓reduceIte]
    set d := r - 12
    have hs : r + 1 - 12 = d + 1 := by omega
    rw [hs]
    by_cases hm5 : d % 6 = 5
    · have hd1 : (d + 1) / 6 = d / 6 + 1 := by omega
      have hm1 : (d + 1) % 6 = 0 := by omega
      have hkn : d / 6 < n - 1 := by omega
      rw [hd1, hm1]; simp only [hm5, hkn, ↓reduceIte, lBase, eBase]
      split_ifs <;> omega
    · have hd1 : (d + 1) / 6 = d / 6 := by omega
      have hm1 : (d + 1) % 6 = d % 6 + 1 := by omega
      rw [hd1, hm1]
      have hdm : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 := by omega
      by_cases hkn : d / 6 < n - 1
      · simp only [hkn, ↓reduceIte]; rcases hdm with h | h | h | h | h <;> (simp only [h]; norm_num)
      · simp only [hkn, ↓reduceIte]
        have hu2 : d % 6 = 0 ∨ d % 6 = 1 := by omega
        rcases hu2 with h | h <;> (simp only [h]; norm_num)

private def consW2Mid (n wg r : Nat) : Nat :=
  if r < 8 then 1240 + 20 * r
  else if r = 8 then 1400
  else if r = 9 then 1430
  else
    let k := (r - 10) / 20
    let u := (r - 10) % 20
    if k < n - 1 then
      lBase k + wgOff wg +
        (if u < 8 then 50 + 20 * u
         else if u = 8 then 220
         else if u < 17 then 260 + 20 * (u - 9)
         else if u = 17 then 425
         else if u = 18 then 470
         else 620)
    else
      eBase n + (if u < 8 then 250 + 20 * u else if u = 8 then 420 else 450)

private theorem consW2Mid_step (n wg r : Nat) (hn1 : 1 ≤ n) (hr : r + 1 < 20 * n) :
    consW2Mid n wg r + 2 < consW2Mid n wg (r + 1) - 2 := by
  unfold consW2Mid
  by_cases h10 : r < 10
  · interval_cases r
    all_goals (norm_num [lBase, eBase, wgOff]; try split_ifs) <;> omega
  · simp only [show ¬(r < 8) by omega, show ¬(r = 8) by omega, show ¬(r = 9) by omega,
      show ¬(r + 1 < 8) by omega, show ¬(r + 1 = 8) by omega, show ¬(r + 1 = 9) by omega, ↓reduceIte]
    set d := r - 10
    have hs : r + 1 - 10 = d + 1 := by omega
    rw [hs]
    by_cases hm19 : d % 20 = 19
    · have hd1 : (d + 1) / 20 = d / 20 + 1 := by omega
      have hm1 : (d + 1) % 20 = 0 := by omega
      have hkn : d / 20 < n - 1 := by omega
      rw [hd1, hm1]; simp only [hm19, hkn, ↓reduceIte, lBase, eBase, wgOff]
      split_ifs <;> omega
    · have hd1 : (d + 1) / 20 = d / 20 := by omega
      have hm1 : (d + 1) % 20 = d % 20 + 1 := by omega
      rw [hd1, hm1]
      by_cases hkn : d / 20 < n - 1
      · simp only [hkn, ↓reduceIte]; split_ifs <;> omega
      · simp only [hkn, ↓reduceIte]
        have hu9 : d % 20 < 9 := by omega
        split_ifs <;> omega

private def consW3Mid (n wg r : Nat) : Nat :=
  if r < 4 then 1500 + 20 * r
  else
    let k := (r - 4) / 4
    let u := (r - 4) % 4
    if k < n - 1 then lBase k + wgOff wg + 520 + 20 * u
    else eBase n + 500 + 20 * u

private theorem consW3Mid_step (n wg r : Nat) (hn1 : 1 ≤ n) (hr : r + 1 < 4 * n + 4) :
    consW3Mid n wg r + 2 < consW3Mid n wg (r + 1) - 2 := by
  unfold consW3Mid
  by_cases h4 : r < 4
  · interval_cases r
    all_goals (norm_num [lBase, eBase, wgOff]; try split_ifs) <;> omega
  · simp only [show ¬(r < 4) by omega, show ¬(r + 1 < 4) by omega, ↓reduceIte]
    set d := r - 4
    have hs : r + 1 - 4 = d + 1 := by omega
    rw [hs]
    by_cases hm3 : d % 4 = 3
    · have hd1 : (d + 1) / 4 = d / 4 + 1 := by omega
      have hm1 : (d + 1) % 4 = 0 := by omega
      have hkn : d / 4 < n - 1 := by omega
      rw [hd1, hm1]; simp only [hm3, hkn, ↓reduceIte, lBase, eBase, wgOff]
      split_ifs <;> omega
    · have hd1 : (d + 1) / 4 = d / 4 := by omega
      have hm1 : (d + 1) % 4 = d % 4 + 1 := by omega
      rw [hd1, hm1]
      by_cases hkn : d / 4 < n - 1
      · simp only [hkn, ↓reduceIte]; omega
      · simp only [hkn, ↓reduceIte]; omega

private def consWgRank (n wg g : Nat) : Nat :=
  if g < 8 then 1240 + 20 * g + 10
  else if g < 8 + 16 * (n - 1) then
    let k := (g - 8) / 16
    let u := (g - 8) % 16
    if u < 8 then lBase k + wgOff wg + 50 + 20 * u + 10
    else lBase k + wgOff wg + 260 + 20 * (u - 8) + 10
  else
    let u := g - (8 + 16 * (n - 1))
    eBase n + 250 + 20 * u + 10

private def copyContribRank (n c : Nat) : Nat :=
  if c < 2 then 1050 + 30 * c
  else if c < 4 then 1150 + 30 * (c - 2)
  else if c < 4 * n then
    let k := (c - 4) / 4
    let j := (c - 4) % 4
    if j < 2 then lBase k + 50 + 30 * j
    else lBase k + 150 + 30 * (j - 2)
  else eBase n + 50 + 30 * (c - 4 * n)

private theorem wgBatch8_mem {w wg rk0 wOff gOff : Nat} {p : RankedAct}
    (h : p ∈ wgBatch8 w wg rk0 wOff gOff) :
    ∃ j < 8,
      p ∈ symPair (warpObjId w 2) ((wOff + j : Nat) : ℤ) (rk0 + 20 * j) ∨
      p = (.contrib (wgObjId wg (gOff + j)) 1, 0, rk0 + 20 * j + 10) := by
  unfold wgBatch8 at h
  obtain ⟨j, hj, hpj⟩ := List.mem_flatMap.mp h
  have hj8 := List.mem_range.mp hj
  rcases List.mem_append.mp hpj with hs | hc
  · exact ⟨j, hj8, Or.inl hs⟩
  · simp only [List.mem_singleton] at hc; exact ⟨j, hj8, Or.inr hc⟩

private theorem prodPrologue_mem {isLead : Bool} {n : Nat} {p : RankedAct} (h : p ∈ prodPrologue isLead) :
    (∃ r : Nat, r < 3 ∧ p ∈ symPair (warpObjId 0 0) (r : ℤ) (100 + 20 * r)) ∨
    (∃ r : Nat, r < 12 ∧ p ∈ symPair (warpObjId 0 1) (r : ℤ) (prodW1Mid n r)) ∨
    p ∈ symPair (barObjId 0) 0 500 ∨
    p = (.waitParity (mbarObjId 32) 1, -1, 1010) ∨
    p = (.waitParity (mbarObjId 8) 1, -1, 1110) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId 16) 1, 0, 1030)) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId 0) 1, 0, 1130)) ∨
    (isLead = true ∧ ∃ c < 4, p = (.contrib (copyObjId (Nat.pair 0 c)) 1, 0, copyContribRank n c)) := by
  unfold prodPrologue at h
  simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨xs, hxs, hpx⟩ := h
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (commonPrefix_mem hpx)
  · exact Or.inr (Or.inl ⟨0, by decide, hpx⟩)
  · exact Or.inr (Or.inl ⟨1, by decide, hpx⟩)
  · exact Or.inr (Or.inl ⟨2, by decide, hpx⟩)
  · exact Or.inr (Or.inl ⟨3, by decide, hpx⟩)
  · exact Or.inr (Or.inl ⟨4, by decide, hpx⟩)
  · exact Or.inr (Or.inl ⟨5, by decide, hpx⟩)
  · exact Or.inr (Or.inr (Or.inl hpx))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inr (Or.inl hpx)))
  · exact Or.inr (Or.inl ⟨6, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩)))))
  · exact Or.inr (Or.inl ⟨7, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 0, by decide, hpx⟩))))))
  · exact Or.inr (Or.inl ⟨8, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 1, by decide, hpx⟩))))))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpx))))
  · exact Or.inr (Or.inl ⟨9, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩))))))
  · exact Or.inr (Or.inl ⟨10, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 2, by decide, hpx⟩))))))
  · exact Or.inr (Or.inl ⟨11, by decide, hpx⟩)
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 3, by decide, hpx⟩))))))

private theorem prodIter_mem {isLead : Bool} {n k : Nat} (hkn : k < n - 1) {p : RankedAct}
    (h : p ∈ prodIter isLead k) :
    p = (.waitParity (mbarObjId (if k % 2 = 0 then 40 else 32))
          (if ((k + 1) % 4) / 2 = 0 then 1 else 0),
          if k % 2 = 0 then (k / 2 : ℤ) - 1 else (k / 2 : ℤ), lBase k + 10) ∨
    p = (.waitParity (mbarObjId (if k % 2 = 0 then 64 else 72))
          (if (k % 4) / 2 = 0 then 1 else 0),
          (k / 2 : ℤ) - 1, lBase k + 110) ∨
    (∃ u < 6, p ∈ symPair (warpObjId 0 1) ((6 * k + 12 + u : Nat) : ℤ) (prodW1Mid n (6 * k + 12 + u))) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId (if k % 2 = 0 then 24 else 16)) 1, ((k + 1) / 2 : ℤ), lBase k + 30)) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId (if k % 2 = 0 then 48 else 56)) 1, (k / 2 : ℤ), lBase k + 130)) ∨
    (isLead = true ∧ ∃ j < 4, p = (.contrib (copyObjId (Nat.pair 0 (4 + 4 * k + j))) 1, 0, copyContribRank n (4 + 4 * k + j))) := by
  have hwmid : ∀ u < 6, prodW1Mid n (6 * k + 12 + u) =
      lBase k + (if u = 0 then 20 else if u = 1 then 40 else if u = 2 then 70
        else if u = 3 then 120 else if u = 4 then 140 else 170) := fun u hu => by
    unfold prodW1Mid
    simp only [show ¬(6 * k + 12 + u < 6) by omega, show ¬(6 * k + 12 + u = 6) by omega,
      show ¬(6 * k + 12 + u = 7) by omega, show ¬(6 * k + 12 + u = 8) by omega,
      show ¬(6 * k + 12 + u = 9) by omega, show ¬(6 * k + 12 + u = 10) by omega,
      show ¬(6 * k + 12 + u = 11) by omega,
      show (6 * k + 12 + u - 12) / 6 = k by omega, show (6 * k + 12 + u - 12) % 6 = u by omega,
      hkn, ↓reduceIte]
  have hcr : ∀ j < 4, copyContribRank n (4 + 4 * k + j) =
      if j < 2 then lBase k + 50 + 30 * j else lBase k + 150 + 30 * (j - 2) := fun j hj => by
    unfold copyContribRank
    simp only [show ¬(4 + 4 * k + j < 2) by omega, show ¬(4 + 4 * k + j < 4) by omega,
      show 4 + 4 * k + j < 4 * n by omega, show (4 + 4 * k + j - 4) / 4 = k by omega,
      show (4 + 4 * k + j - 4) % 4 = j by omega, ↓reduceIte]
  unfold prodIter at h; dsimp only at h
  simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨xs, hxs, hpx⟩ := h
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at hpx; exact Or.inl hpx
  · exact Or.inr (Or.inr (Or.inl ⟨0, by decide, by rw [hwmid 0 (by decide)]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨1, by decide, by rw [hwmid 1 (by decide), show 6 * k + 12 + 1 = 6 * k + 13 by omega]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 0, by decide, by rw [hcr 0 (by decide)]; simpa using hpx⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨2, by decide, by rw [hwmid 2 (by decide), show 6 * k + 12 + 2 = 6 * k + 14 by omega]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 1, by decide, by rw [hcr 1 (by decide)]; simpa using hpx⟩))))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inl hpx)
  · exact Or.inr (Or.inr (Or.inl ⟨3, by decide, by rw [hwmid 3 (by decide), show 6 * k + 12 + 3 = 6 * k + 15 by omega]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨4, by decide, by rw [hwmid 4 (by decide), show 6 * k + 12 + 4 = 6 * k + 16 by omega]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 2, by decide, by rw [hcr 2 (by decide)]; simpa using hpx⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨5, by decide, by rw [hwmid 5 (by decide), show 6 * k + 12 + 5 = 6 * k + 17 by omega]; simpa using hpx⟩))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 3, by decide, by rw [hcr 3 (by decide)]; simpa using hpx⟩))))

private theorem prodEpilogue_mem {isLead : Bool} {n : Nat} (hn1 : 1 ≤ n) {p : RankedAct}
    (h : p ∈ prodEpilogue isLead n) :
    p = (.waitParity (mbarObjId (if (n - 1) % 2 = 0 then 64 else 72))
          (if ((n - 1) % 4) / 2 = 0 then 1 else 0),
          ((n - 1) / 2 : ℤ) - 1, eBase n + 10) ∨
    p = (.waitParity (mbarObjId (if n % 2 = 0 then 64 else 72))
          (if n = 1 then 1 else ((n - 2) % 4) / 2),
          if n = 1 then -1 else ((n - 2) / 2 : ℤ), eBase n + 700) ∨
    p = (.waitParity (mbarObjId (if (n - 1) % 2 = 0 then 64 else 72))
          (((n - 1) % 4) / 2),
          ((n - 1) / 2 : ℤ), eBase n + 710) ∨
    (∃ u < 3, p ∈ symPair (warpObjId 0 1) ((6 * (n - 1) + 12 + u : Nat) : ℤ) (prodW1Mid n (6 * (n - 1) + 12 + u))) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId (if (n - 1) % 2 = 0 then 48 else 56)) 1, ((n - 1) / 2 : ℤ), eBase n + 30)) ∨
    (isLead = true ∧ ∃ j < 2, p = (.contrib (copyObjId (Nat.pair 0 (4 * n + j))) 1, 0, copyContribRank n (4 * n + j))) := by
  have hwmid : ∀ u < 3, prodW1Mid n (6 * (n - 1) + 12 + u) =
      eBase n + (if u = 0 then 20 else if u = 1 then 40 else 70) := fun u hu => by
    unfold prodW1Mid
    simp only [show ¬(6 * (n - 1) + 12 + u < 6) by omega, show ¬(6 * (n - 1) + 12 + u = 6) by omega,
      show ¬(6 * (n - 1) + 12 + u = 7) by omega, show ¬(6 * (n - 1) + 12 + u = 8) by omega,
      show ¬(6 * (n - 1) + 12 + u = 9) by omega, show ¬(6 * (n - 1) + 12 + u = 10) by omega,
      show ¬(6 * (n - 1) + 12 + u = 11) by omega,
      show (6 * (n - 1) + 12 + u - 12) / 6 = n - 1 by omega, show (6 * (n - 1) + 12 + u - 12) % 6 = u by omega,
      show ¬(n - 1 < n - 1) by omega, ↓reduceIte]
  have hcr : ∀ j < 2, copyContribRank n (4 * n + j) = eBase n + 50 + 30 * j := fun j hj => by
    unfold copyContribRank
    simp only [show ¬(4 * n + j < 2) by omega, show ¬(4 * n + j < 4) by omega,
      show ¬(4 * n + j < 4 * n) by omega, show 4 * n + j - 4 * n = j by omega, ↓reduceIte]
  unfold prodEpilogue at h; dsimp only at h
  simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨xs, hxs, hpx⟩ := h
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at hpx; exact Or.inl hpx
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by decide, by rw [hwmid 0 (by decide)]; simpa using hpx⟩)))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by decide, by rw [hwmid 1 (by decide), show 6 * (n - 1) + 12 + 1 = 6 * (n - 1) + 13 by omega]; simpa using hpx⟩)))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 0, by decide, by rw [hcr 0 (by decide)]; simpa using hpx⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, by decide, by rw [hwmid 2 (by decide), show 6 * (n - 1) + 12 + 2 = 6 * (n - 1) + 14 by omega]; simpa using hpx⟩)))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, 1, by decide, by rw [hcr 1 (by decide)]; simpa using hpx⟩))))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inl hpx)
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inl hpx))

private theorem consPrologue_mem {w wg n : Nat} {isLead : Bool} {p : RankedAct}
    (h : p ∈ consPrologue w wg isLead) :
    (∃ r : Nat, r < 3 ∧ p ∈ symPair (warpObjId w 0) (r : ℤ) (100 + 20 * r)) ∨
    p ∈ symPair (barObjId 0) 0 500 ∨
    p ∈ symPair (warpObjId w 0) 3 540 ∨
    (wg = 1 ∧ p = (.contrib (barObjId 2) 1, 0, 560)) ∨
    p = (.waitParity (mbarObjId 0) 0, 0, 1210) ∨
    p = (.waitParity (mbarObjId 16) 0, 0, 1220) ∨
    (∃ r : Nat, r < 10 ∧ p ∈ symPair (warpObjId w 2) (r : ℤ) (consW2Mid n wg r)) ∨
    (∃ g < 8, p = (.contrib (wgObjId wg g) 1, 0, consWgRank n wg g)) ∨
    p = (.waitParity (wgObjId wg 7) 0, 0, 1410) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId 32) 1, 0, 1450)) ∨
    (∃ r : Nat, r < 4 ∧ p ∈ symPair (warpObjId w 3) (r : ℤ) (consW3Mid n wg r)) := by
  unfold consPrologue at h
  simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨xs, hxs, hpx⟩ := h
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (commonPrefix_mem hpx)
  · exact Or.inr (Or.inl hpx)
  · exact Or.inr (Or.inr (Or.inl hpx))
  · obtain ⟨hwg1, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp hwg1, hpx⟩)))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpx))))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpx)))))
  · obtain ⟨j, hj, hsp | hc⟩ := wgBatch8_mem hpx
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega, by unfold consW2Mid; simpa [hj] using hsp⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, by unfold consWgRank; simpa [hj] using hc⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨8, by decide, hpx⟩))))))
  · simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpx))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨9, by decide, hpx⟩))))))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by decide, hpx⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by decide, hpx⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨2, by decide, hpx⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨3, by decide, hpx⟩)))))))))

private theorem consIter_mem {w wg n k : Nat} {isLead : Bool} (hkn : k < n - 1) {p : RankedAct}
    (h : p ∈ consIter w wg isLead k) :
    p = (.waitParity (mbarObjId (if k % 2 = 0 then 24 else 16)) (((k + 1) % 4) / 2), ((k + 1) / 2 : ℤ), lBase k + wgOff wg + 10) ∨
    p ∈ symPair (barObjId (if wg = 1 then 2 else 3)) (k : ℤ) (lBase k + wgOff wg + 30) ∨
    p = (.waitParity (mbarObjId (if k % 2 = 0 then 48 else 56)) ((k % 4) / 2), (k / 2 : ℤ), lBase k + wgOff wg + 240) ∨
    p = (.contrib (barObjId (if wg = 1 then 3 else 2)) 1, if wg = 1 then (k : ℤ) else ((k + 1 : Nat) : ℤ), lBase k + wgOff wg + 440) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId (if k % 2 = 0 then 40 else 32)) 1, ((k + 1) / 2 : ℤ), lBase k + wgOff wg + 490)) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId (if k % 2 = 0 then 64 else 72)) 1, (k / 2 : ℤ), lBase k + wgOff wg + 640)) ∨
    (∃ u < 20, p ∈ symPair (warpObjId w 2) ((20 * k + 10 + u : Nat) : ℤ) (consW2Mid n wg (20 * k + 10 + u))) ∨
    (∃ u < 4, p ∈ symPair (warpObjId w 3) ((4 * k + 4 + u : Nat) : ℤ) (consW3Mid n wg (4 * k + 4 + u))) ∨
    (∃ u < 16, p = (.contrib (wgObjId wg (8 + 16 * k + u)) 1, 0, consWgRank n wg (8 + 16 * k + u))) ∨
    (p = (.waitParity (wgObjId wg (8 + 16 * k + 7)) 0, 0, lBase k + wgOff wg + 450) ∨
     p = (.waitParity (wgObjId wg (8 + 16 * k + 15)) 0, 0, lBase k + wgOff wg + 600)) := by
  have hw2 : ∀ u < 20, consW2Mid n wg (20 * k + 10 + u) =
      lBase k + wgOff wg +
        (if u < 8 then 50 + 20 * u
         else if u = 8 then 220
         else if u < 17 then 260 + 20 * (u - 9)
         else if u = 17 then 425
         else if u = 18 then 470
         else 620) := fun u hu => by
    unfold consW2Mid
    simp only [show ¬(20 * k + 10 + u < 8) by omega, show ¬(20 * k + 10 + u = 8) by omega,
      show ¬(20 * k + 10 + u = 9) by omega,
      show (20 * k + 10 + u - 10) / 20 = k by omega, show (20 * k + 10 + u - 10) % 20 = u by omega,
      hkn, ↓reduceIte]
  have hw3 : ∀ u < 4, consW3Mid n wg (4 * k + 4 + u) = lBase k + wgOff wg + 520 + 20 * u := fun u hu => by
    unfold consW3Mid
    simp only [show ¬(4 * k + 4 + u < 4) by omega,
      show (4 * k + 4 + u - 4) / 4 = k by omega, show (4 * k + 4 + u - 4) % 4 = u by omega,
      hkn, ↓reduceIte]
  have hwgR : ∀ u < 16, consWgRank n wg (8 + 16 * k + u) =
      if u < 8 then lBase k + wgOff wg + 50 + 20 * u + 10 else lBase k + wgOff wg + 260 + 20 * (u - 8) + 10 := fun u hu => by
    unfold consWgRank
    simp only [show ¬(8 + 16 * k + u < 8) by omega, show 8 + 16 * k + u < 8 + 16 * (n - 1) by omega,
      show (8 + 16 * k + u - 8) / 16 = k by omega, show (8 + 16 * k + u - 8) % 16 = u by omega, ↓reduceIte]
  unfold consIter at h; dsimp only at h
  simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨xs, hxs, hpx⟩ := h
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at hpx; exact Or.inl hpx
  · exact Or.inr (Or.inl hpx)
  · obtain ⟨j, hj, hsp | hc⟩ := wgBatch8_mem hpx
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega, by rw [hw2 j (by omega)]; simpa [hj, Nat.add_assoc] using hsp⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega, by rw [hwgR j (by omega)]; simpa [hj, Nat.add_assoc] using hc⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨8, by decide, by rw [hw2 8 (by decide), show 20 * k + 10 + 8 = 20 * k + 18 by omega]; simpa using hpx⟩))))))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inl hpx))
  · obtain ⟨j, hj, hsp | hc⟩ := wgBatch8_mem hpx
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨9 + j, by omega, ?_⟩))))))
      rw [hw2 (9 + j) (by omega)]
      simp only [show ¬(9 + j < 8) by omega, show ¬(9 + j = 8) by omega, show 9 + j < 17 by omega,
        show 9 + j - 9 = j by omega, ↓reduceIte, show 20 * k + 10 + (9 + j) = 20 * k + 19 + j by omega]
      simpa [Nat.add_assoc] using hsp
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨8 + j, by omega, ?_⟩))))))))
      rw [hwgR (8 + j) (by omega)]
      simp only [show ¬(8 + j < 8) by omega, show 8 + j - 8 = j by omega, ↓reduceIte,
        show 8 + 16 * k + (8 + j) = 8 + 16 * k + 8 + j by omega]
      simpa [Nat.add_assoc] using hc
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨17, by decide, by rw [hw2 17 (by decide), show 20 * k + 10 + 17 = 20 * k + 27 by omega]; simpa using hpx⟩))))))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inr (Or.inl hpx)))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpx)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨18, by decide, by rw [hw2 18 (by decide), show 20 * k + 10 + 18 = 20 * k + 28 by omega]; simpa using hpx⟩))))))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by decide, by rw [hw3 0 (by decide)]; simpa using hpx⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by decide, by rw [hw3 1 (by decide), show 4 * k + 4 + 1 = 4 * k + 5 by omega]; simpa using hpx⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, by decide, by rw [hw3 2 (by decide), show 4 * k + 4 + 2 = 4 * k + 6 by omega]; simpa using hpx⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, by decide, by rw [hw3 3 (by decide), show 4 * k + 4 + 3 = 4 * k + 7 by omega]; simpa using hpx⟩)))))))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpx)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨19, by decide, by rw [hw2 19 (by decide), show 20 * k + 10 + 19 = 20 * k + 29 by omega]; simpa using hpx⟩))))))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩)))))

private theorem consEpilogue_mem {w wg n : Nat} {isLead isW4 : Bool} (hn1 : 1 ≤ n) {p : RankedAct}
    (h : p ∈ consEpilogue w wg isLead isW4 n) :
    (isLead = true ∧ p = (.contrib (mbarObjId 8) 1, 0, eBase n + 210)) ∨
    p = (.waitParity (mbarObjId (if (n - 1) % 2 = 0 then 48 else 56)) (((n - 1) % 4) / 2), ((n - 1) / 2 : ℤ), eBase n + 230) ∨
    (isLead = true ∧ p = (.contrib (mbarObjId (if (n - 1) % 2 = 0 then 64 else 72)) 1, ((n - 1) / 2 : ℤ), eBase n + 470)) ∨
    p ∈ symPair (barObjId 1) 0 (eBase n + 600) ∨
    p = (.contrib (barObjId 1) 1, 1, eBase n + 620) ∨
    (isW4 = true ∧ p ∈ symPair (barObjId 1) 1 (eBase n + 640)) ∨
    (∃ u < 10, p ∈ symPair (warpObjId w 2) ((20 * (n - 1) + 10 + u : Nat) : ℤ) (consW2Mid n wg (20 * (n - 1) + 10 + u))) ∨
    (∃ u < 4, p ∈ symPair (warpObjId w 3) ((4 * (n - 1) + 4 + u : Nat) : ℤ) (consW3Mid n wg (4 * (n - 1) + 4 + u))) ∨
    (∃ u < 8, p = (.contrib (wgObjId wg (8 + 16 * (n - 1) + u)) 1, 0, consWgRank n wg (8 + 16 * (n - 1) + u))) ∨
    p = (.waitParity (wgObjId wg (8 + 16 * (n - 1) + 7)) 0, 0, eBase n + 430) := by
  have hw2 : ∀ u < 10, consW2Mid n wg (20 * (n - 1) + 10 + u) =
      eBase n + (if u < 8 then 250 + 20 * u else if u = 8 then 420 else 450) := fun u hu => by
    unfold consW2Mid
    simp only [show ¬(20 * (n - 1) + 10 + u < 8) by omega, show ¬(20 * (n - 1) + 10 + u = 8) by omega,
      show ¬(20 * (n - 1) + 10 + u = 9) by omega,
      show (20 * (n - 1) + 10 + u - 10) / 20 = n - 1 by omega, show (20 * (n - 1) + 10 + u - 10) % 20 = u by omega,
      show ¬(n - 1 < n - 1) by omega, ↓reduceIte]
  have hw3 : ∀ u < 4, consW3Mid n wg (4 * (n - 1) + 4 + u) = eBase n + 500 + 20 * u := fun u hu => by
    unfold consW3Mid
    simp only [show ¬(4 * (n - 1) + 4 + u < 4) by omega,
      show (4 * (n - 1) + 4 + u - 4) / 4 = n - 1 by omega, show (4 * (n - 1) + 4 + u - 4) % 4 = u by omega,
      show ¬(n - 1 < n - 1) by omega, ↓reduceIte]
  have hwgR : ∀ u < 8, consWgRank n wg (8 + 16 * (n - 1) + u) = eBase n + 250 + 20 * u + 10 := fun u hu => by
    unfold consWgRank
    simp only [show ¬(8 + 16 * (n - 1) + u < 8) by omega, show ¬(8 + 16 * (n - 1) + u < 8 + 16 * (n - 1)) by omega,
      show 8 + 16 * (n - 1) + u - (8 + 16 * (n - 1)) = u by omega, ↓reduceIte]
  unfold consEpilogue at h; dsimp only at h
  simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨xs, hxs, hpx⟩ := h
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx; exact Or.inl ⟨hl, hpx⟩
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inl hpx)
  · obtain ⟨j, hj, hsp | hc⟩ := wgBatch8_mem hpx
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega, by rw [hw2 j (by omega)]; simpa [hj, Nat.add_assoc] using hsp⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, by rw [hwgR j hj]; simpa [Nat.add_assoc] using hc⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨8, by decide, by rw [hw2 8 (by decide), show 20 * (n - 1) + 10 + 8 = 20 * (n - 1) + 18 by omega]; simpa using hpx⟩))))))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpx))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨9, by decide, by rw [hw2 9 (by decide), show 20 * (n - 1) + 10 + 9 = 20 * (n - 1) + 19 by omega]; simpa using hpx⟩))))))
  · obtain ⟨hl, hpx⟩ := mem_optL hpx; simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inl ⟨hl, hpx⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by decide, by rw [hw3 0 (by decide)]; simpa using hpx⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by decide, by rw [hw3 1 (by decide), show 4 * (n - 1) + 4 + 1 = 4 * (n - 1) + 5 by omega]; simpa using hpx⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, by decide, by rw [hw3 2 (by decide), show 4 * (n - 1) + 4 + 2 = 4 * (n - 1) + 6 by omega]; simpa using hpx⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, by decide, by rw [hw3 3 (by decide), show 4 * (n - 1) + 4 + 3 = 4 * (n - 1) + 7 by omega]; simpa using hpx⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hpx)))
  · simp only [List.mem_singleton] at hpx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpx))))
  · obtain ⟨hw4, hpx⟩ := mem_optL hpx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw4, hpx⟩)))))

/-! ### Component Object-Set Lemmas -/

private theorem prodPrologue_obj {isLead : Bool} {p : RankedAct} (h : p ∈ prodPrologue isLead) :
    objOfAct p.1 = warpObjId 0 0 ∨ objOfAct p.1 = warpObjId 0 1 ∨
    objOfAct p.1 = barObjId 0 ∨ objOfAct p.1 = mbarObjId 32 ∨
    objOfAct p.1 = mbarObjId 8 ∨ objOfAct p.1 = mbarObjId 16 ∨
    objOfAct p.1 = mbarObjId 0 ∨ objOfAct p.1 % 5 = 2 := by
  rcases prodPrologue_mem (n := 1) h with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, c, _, rfl⟩
  · exact Or.inl (objOfAct_of_mem_symPair hs)
  · exact Or.inr (Or.inl (objOfAct_of_mem_symPair hs))
  · exact Or.inr (Or.inr (Or.inl (objOfAct_of_mem_symPair hs)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [objOfAct, copyObjId])))))))

private theorem prodIter_obj {isLead : Bool} {k : Nat} {p : RankedAct} (h : p ∈ prodIter isLead k) :
    objOfAct p.1 = mbarObjId 40 ∨ objOfAct p.1 = mbarObjId 32 ∨
    objOfAct p.1 = mbarObjId 64 ∨ objOfAct p.1 = mbarObjId 72 ∨
    objOfAct p.1 = warpObjId 0 1 ∨ objOfAct p.1 = mbarObjId 24 ∨
    objOfAct p.1 = mbarObjId 16 ∨ objOfAct p.1 = mbarObjId 48 ∨
    objOfAct p.1 = mbarObjId 56 ∨ objOfAct p.1 % 5 = 2 := by
  rcases prodIter_mem (n := k + 2) (by omega) h with rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, j, _, rfl⟩
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · rw [objOfAct_of_mem_symPair hs]; simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [objOfAct, copyObjId])))))))))

private theorem prodEpilogue_obj {isLead : Bool} {n : Nat} (hn1 : 1 ≤ n) {p : RankedAct}
    (h : p ∈ prodEpilogue isLead n) :
    objOfAct p.1 = mbarObjId 64 ∨ objOfAct p.1 = mbarObjId 72 ∨
    objOfAct p.1 = warpObjId 0 1 ∨ objOfAct p.1 = mbarObjId 48 ∨
    objOfAct p.1 = mbarObjId 56 ∨ objOfAct p.1 % 5 = 2 := by
  rcases prodEpilogue_mem hn1 h with rfl | rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, j, _, rfl⟩
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · rw [objOfAct_of_mem_symPair hs]; simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [objOfAct, copyObjId])))))

private theorem consPrologue_obj {w wg : Nat} {isLead : Bool} {p : RankedAct}
    (h : p ∈ consPrologue w wg isLead) :
    objOfAct p.1 = warpObjId w 0 ∨ objOfAct p.1 = barObjId 0 ∨
    objOfAct p.1 = barObjId 2 ∨ objOfAct p.1 = mbarObjId 0 ∨
    objOfAct p.1 = mbarObjId 16 ∨ objOfAct p.1 = mbarObjId 32 ∨
    objOfAct p.1 = warpObjId w 2 ∨ objOfAct p.1 = warpObjId w 3 ∨
    objOfAct p.1 % 5 = 3 := by
  rcases consPrologue_mem (n := 1) h with ⟨_, _, hs⟩ | hs | hs | ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, hs⟩
  · rw [objOfAct_of_mem_symPair hs]; simp
  · rw [objOfAct_of_mem_symPair hs]; simp
  · rw [objOfAct_of_mem_symPair hs]; simp
  · simp [objOfAct]
  · simp [objOfAct]
  · simp [objOfAct]
  · rw [objOfAct_of_mem_symPair hs]; simp
  · simp [objOfAct, wgObjId]
  · simp [objOfAct, wgObjId]
  · simp [objOfAct]
  · rw [objOfAct_of_mem_symPair hs]; simp

private theorem consIter_obj {w wg : Nat} {isLead : Bool} {k : Nat} {p : RankedAct}
    (h : p ∈ consIter w wg isLead k) :
    objOfAct p.1 = mbarObjId 24 ∨ objOfAct p.1 = mbarObjId 16 ∨
    objOfAct p.1 = mbarObjId 48 ∨ objOfAct p.1 = mbarObjId 56 ∨
    objOfAct p.1 = mbarObjId 40 ∨ objOfAct p.1 = mbarObjId 32 ∨
    objOfAct p.1 = mbarObjId 64 ∨ objOfAct p.1 = mbarObjId 72 ∨
    objOfAct p.1 = barObjId 2 ∨ objOfAct p.1 = barObjId 3 ∨
    objOfAct p.1 = warpObjId w 2 ∨ objOfAct p.1 = warpObjId w 3 ∨
    objOfAct p.1 % 5 = 3 := by
  rcases consIter_mem (n := k + 2) (by omega) h with rfl | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | (rfl | rfl)
  · dsimp [objOfAct]; split_ifs <;> simp
  · rw [objOfAct_of_mem_symPair hs]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · rw [objOfAct_of_mem_symPair hs]; simp
  · rw [objOfAct_of_mem_symPair hs]; simp
  · simp [objOfAct, wgObjId]
  · simp [objOfAct, wgObjId]
  · simp [objOfAct, wgObjId]

private theorem consEpilogue_obj {w wg n : Nat} {isLead isW4 : Bool} (hn1 : 1 ≤ n) {p : RankedAct}
    (h : p ∈ consEpilogue w wg isLead isW4 n) :
    objOfAct p.1 = mbarObjId 8 ∨ objOfAct p.1 = mbarObjId 48 ∨
    objOfAct p.1 = mbarObjId 56 ∨ objOfAct p.1 = mbarObjId 64 ∨
    objOfAct p.1 = mbarObjId 72 ∨ objOfAct p.1 = barObjId 1 ∨
    objOfAct p.1 = warpObjId w 2 ∨ objOfAct p.1 = warpObjId w 3 ∨
    objOfAct p.1 % 5 = 3 := by
  rcases consEpilogue_mem hn1 h with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | hs | rfl | ⟨_, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl
  · simp [objOfAct]
  · dsimp [objOfAct]; split_ifs <;> simp
  · dsimp [objOfAct]; split_ifs <;> simp
  · rw [objOfAct_of_mem_symPair hs]; simp
  · simp [objOfAct]
  · rw [objOfAct_of_mem_symPair hs]; simp
  · rw [objOfAct_of_mem_symPair hs]; simp
  · rw [objOfAct_of_mem_symPair hs]; simp
  · simp [objOfAct, wgObjId]
  · simp [objOfAct, wgObjId]

private theorem copyProg_obj {n c : Nat} {p : RankedAct} (h : p ∈ copyProg n c) :
    objOfAct p.1 = mbarObjId 16 ∨ objOfAct p.1 = mbarObjId 0 ∨
    objOfAct p.1 = mbarObjId 24 ∨ objOfAct p.1 = mbarObjId 48 ∨
    objOfAct p.1 = mbarObjId 56 ∨ objOfAct p.1 % 5 = 2 := by
  unfold copyProg at h
  by_cases h2 : c < 2
  · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [objOfAct, copyObjId]
  · by_cases h4 : c < 4
    · simp only [h2, h4, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [objOfAct, copyObjId]
    · by_cases h4n : c < 4 * n
      · by_cases hj : (c - 4) % 4 < 2
        · simp only [h2, h4, h4n, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · simp [objOfAct, copyObjId]
          · dsimp [objOfAct]; split_ifs <;> simp
        · simp only [h2, h4, h4n, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · simp [objOfAct, copyObjId]
          · dsimp [objOfAct]; split_ifs <;> simp
      · simp only [h2, h4, h4n, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · simp [objOfAct, copyObjId]
        · dsimp [objOfAct]; split_ifs <;> simp

private theorem threadProg_mem {n t : Nat} {p : RankedAct} (h : p ∈ threadProg n t) :
    (t = 0 ∧ p ∈ prodProg true n) ∨
    (t ≠ 0 ∧ t < 32 ∧ p ∈ prodProg false n) ∨
    (32 ≤ t ∧ t < 128 ∧ p ∈ idleProg (t / 32)) ∨
    (128 ≤ t ∧ t < 384 ∧ p ∈ consProg (t / 32) (if t < 256 then 1 else 2) (t % 32 == 0) (t < 160) n) ∨
    (384 ≤ t ∧ p ∈ copyProg n (t - 384)) := by
  unfold threadProg at h
  by_cases h0 : t = 0
  · simp only [h0, ↓reduceIte] at h; exact Or.inl ⟨h0, h⟩
  · by_cases h32 : t < 32
    · simp only [h0, h32, ↓reduceIte] at h; exact Or.inr (Or.inl ⟨h0, h32, h⟩)
    · by_cases h128 : t < 128
      · simp only [h0, h32, h128, ↓reduceIte] at h; exact Or.inr (Or.inr (Or.inl ⟨by omega, h128, h⟩))
      · by_cases h384 : t < 384
        · simp only [h0, h32, h128, h384, ↓reduceIte] at h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h384, h⟩)))
        · simp only [h0, h32, h128, h384, ↓reduceIte] at h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h⟩)))

/-! ### Per-Object Proofs: Barriers (`bar 0..3`) and Warp Barriers (`warp 0..3`) -/

private theorem objCond_bar0 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hn1 : 1 ≤ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1)) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (barObjId 0) ∧ M.EnoughAt P (barObjId 0) ∧
    M.NoEarlyArrivalAt P (barObjId 0) ∧ M.NoLappingAt P (barObjId 0) := by
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == barObjId 0) =
      some { objId := 1, need := .const 384, phases := .const 1, symmetric := true } := rfl
  refine symPair_conditions hn1 hths 1 (finIco 0 384) (fun _ => 500)
    (fun J => by rw [syncModel_need_of_find? (by decide) (by decide) hfind, card_finIco hT]; rfl)
    (by rw [card_finIco hT]; decide)
    (by rw [syncPlan_phases_of_find? (by decide) (by decide) hfind]; rfl)
    ?_ ?_ (fun _ _ h1 h2 => by omega)
  · intro t ht r hr
    have hr0 : r = 0 := by omega
    subst hr0
    obtain ⟨_, ht384⟩ := mem_finIco.mp ht
    unfold threadProg
    by_cases h0 : t.1 = 0
    · simp only [h0, ↓reduceIte]; constructor <;> (unfold prodProg prodPrologue; simp [List.mem_flatten, symPair])
    · by_cases h32 : t.1 < 32
      · simp only [h0, h32, ↓reduceIte]; constructor <;> (unfold prodProg prodPrologue; simp [List.mem_flatten, symPair])
      · by_cases h128 : t.1 < 128
        · simp only [h0, h32, h128, ↓reduceIte]; constructor <;> (unfold idleProg; simp [symPair])
        · simp only [h0, h32, h128, ht384, ↓reduceIte]; constructor <;> (unfold consProg consPrologue; simp [List.mem_flatten, symPair])
  · intro t p hp hobj
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [warpObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [warpObjId, barObjId] at hobj
        · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 0, by decide, mem_symPair_iff.mp hs⟩
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp only [objOfAct, copyObjId, barObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · exfalso; have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
    · unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [warpObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [warpObjId, barObjId] at hobj
        · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 0, by decide, mem_symPair_iff.mp hs⟩
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp only [objOfAct, copyObjId, barObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · exfalso; have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
    · unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact absurd hobj (objOfAct_ne_of_commonPrefix hcp (by simp only [barObjId, warpObjId]; omega))
      · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 0, by decide, mem_symPair_iff.mp hs⟩
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases consPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | hs | hs | ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId, barObjId] at hobj; omega
        · exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 0, by decide, mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId, barObjId] at hobj; omega
        · exfalso; simp [objOfAct, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId, barObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, barObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, barObjId] at hobj; omega
        · exfalso; simp [objOfAct, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId, barObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · exfalso; have ho := consEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [barObjId, mbarObjId] at ho; omega

private theorem objCond_bar1 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hn1 : 1 ≤ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1)) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (barObjId 1) ∧ M.EnoughAt P (barObjId 1) ∧
    M.NoEarlyArrivalAt P (barObjId 1) ∧ M.NoLappingAt P (barObjId 1) := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let o := barObjId 1
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := 6, need := .const 256, phases := .const 2, symmetric := false, roundNeeds := [(1, .const 288)] } := rfl
  have hneed : ∀ J, M.need o J = if J = 1 then 288 else 256 := fun J => by
    rw [syncModel_need_of_find? (by decide) (by decide) hfind]
    cases J with
    | zero => rfl
    | succ J' => cases J' <;> rfl
  have hph : P.phases o = 2 := by
    rw [syncPlan_phases_of_find? (by decide) (by decide) hfind]; rfl
  have hmem_c : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)), 128 ≤ t.1 → t.1 < 384 →
      (.contrib o 1, 0, eBase n + 600 - 2) ∈ threadProg n t.1 ∧
      (.waitRound o, 0, eBase n + 600 + 2) ∈ threadProg n t.1 ∧
      (.contrib o 1, 1, eBase n + 620) ∈ threadProg n t.1 ∧
      (t.1 < 160 →
        (.contrib o 1, 1, eBase n + 640 - 2) ∈ threadProg n t.1 ∧
        (.waitRound o, 1, eBase n + 640 + 2) ∈ threadProg n t.1) := by
    intro t h1 h2
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega, h2, ↓reduceIte]
    refine ⟨List.mem_append_right _ (by unfold consEpilogue; simp [List.mem_flatten, symPair, o]),
            List.mem_append_right _ (by unfold consEpilogue; simp [List.mem_flatten, symPair, o]),
            List.mem_append_right _ (by unfold consEpilogue; simp [List.mem_flatten, o]),
            fun hw4 => by
              have hbw4 : decide (t.1 < 160) = true := decide_eq_true hw4
              constructor <;> exact List.mem_append_right _ (by unfold consEpilogue; simp [List.mem_flatten, optL, symPair, o, hbw4])⟩
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      128 ≤ t.1 ∧ t.1 < 384 ∧
        (p = (.contrib o 1, 0, eBase n + 600 - 2) ∨
         p = (.waitRound o, 0, eBase n + 600 + 2) ∨
         p = (.contrib o 1, 1, eBase n + 620) ∨
         (t.1 < 160 ∧ (p = (.contrib o 1, 1, eBase n + 640 - 2) ∨ p = (.waitRound o, 1, eBase n + 640 + 2)))) := by
    intro t p hp hobj
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [o, barObjId, warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · exfalso; have ho := consPrologue_obj hpr; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · exfalso; obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpk; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · rcases consEpilogue_mem hn1 hep with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | hs | rfl | ⟨hw4, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl
        · exfalso; simp [objOfAct, o, barObjId, mbarObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, barObjId, mbarObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, barObjId, mbarObjId] at hobj
        · rcases mem_symPair_iff.mp hs with rfl | rfl
          · exact ⟨by omega, h384, Or.inl rfl⟩
          · exact ⟨by omega, h384, Or.inr (Or.inl rfl)⟩
        · exact ⟨by omega, h384, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨by omega, h384, Or.inr (Or.inr (Or.inr ⟨of_decide_eq_true hw4, mem_symPair_iff.mp hs⟩))⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, barObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, barObjId, wgObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, barObjId, wgObjId] at hobj; omega
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [o, barObjId, mbarObjId] at ho; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; split_ifs <;> decide, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      obtain ⟨_, _, hp | hp | hp | ⟨_, hp | hp⟩⟩ := honly e.1 p (List.mem_of_getElem? hget) hobj
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; omega
      · rw [hp] at hact; cases hact
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; omega
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; omega
      · rw [hp] at hact; cases hact
    · rw [hph] at hJ
      interval_cases J
      · rw [sum_contrib_eq hn1 hths (finIco 128 384) (fun _ => 1) (fun _ => eBase n + 600 - 2)
          (fun t ht => by obtain ⟨h1, h2⟩ := mem_finIco.mp ht; exact (hmem_c t h1 h2).1)
          (fun t p hp ⟨a, ha⟩ hnum => by
            obtain ⟨h1, h2, hpeq | hpeq | hpeq | ⟨_, hpeq | hpeq⟩⟩ := honly t p hp (by rw [ha]; rfl)
            · exact ⟨mem_finIco.mpr ⟨h1, h2⟩, hpeq⟩
            · rw [hpeq] at ha; cases ha
            · rw [hpeq] at hnum; dsimp only at hnum; omega
            · rw [hpeq] at hnum; dsimp only at hnum; omega
            · rw [hpeq] at ha; cases ha)]
        rw [Finset.sum_const, smul_eq_mul, mul_one, card_finIco hT, hneed 0]; rfl
      · rw [sum_contrib_two_eq hn1 hths (finIco 128 384) (finIco 128 160)
          (eBase n + 620) (eBase n + 640 - 2) (by omega)
          (fun t ht => by obtain ⟨h1, h2⟩ := mem_finIco.mp ht; exact (hmem_c t h1 h2).2.2.1)
          (fun t ht => by obtain ⟨h1, h2⟩ := mem_finIco.mp ht; exact ((hmem_c t h1 (by omega)).2.2.2 h2).1)
          (fun t p hp ⟨a, ha⟩ hnum => by
            obtain ⟨h1, h2, hpeq | hpeq | hpeq | ⟨hw4, hpeq | hpeq⟩⟩ := honly t p hp (by rw [ha]; rfl)
            · rw [hpeq] at hnum; dsimp only at hnum; omega
            · rw [hpeq] at ha; cases ha
            · exact Or.inl ⟨mem_finIco.mpr ⟨h1, h2⟩, hpeq⟩
            · exact Or.inr ⟨mem_finIco.mpr ⟨h1, hw4⟩, hpeq⟩
            · rw [hpeq] at ha; cases ha)]
        rw [card_finIco hT, card_finIco (by omega), hneed 1]; decide
    · rw [Finset.sum_eq_zero]
      · rw [hneed]; split_ifs <;> decide
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_contrib hths hc
        obtain ⟨_, _, hp | hp | hp | ⟨_, hp | hp⟩⟩ := honly e.1 p (List.mem_of_getElem? hget) hobj <;>
          (rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; omega)
  · intro e hw
    obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_wait hths hw
    obtain ⟨_, _, hp | hp | hp | ⟨_, hp | hp⟩⟩ := honly e.1 p (List.mem_of_getElem? hget) hobj <;>
      (rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; omega)
  · rintro x ⟨ty, jy⟩ hx hy hxy
    try dsimp only [P] at hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    have hx0 : (summary.syncPlan L cid M₀ cuts).num x = 0 := by
      obtain ⟨_, _, hp | hp | hp | ⟨_, hp | hp⟩⟩ := honly x.1 px (List.mem_of_getElem? hgx) hobx
      · rw [hnx, hp]
      · rw [hp] at hax; cases hax
      · exfalso
        obtain ⟨_, _, hpy | hpy | hpy | ⟨_, hpy | hpy⟩⟩ := honly ty py (List.mem_of_getElem? hgy) hoby
        · rw [hp] at hnx; rw [hpy] at hny; dsimp only at hnx hny; omega
        · rw [hpy] at hay; cases hay
        · rw [hp] at hnx; rw [hpy] at hny; dsimp only at hnx hny; omega
        · rw [hp] at hnx; rw [hpy] at hny; dsimp only at hnx hny; omega
        · rw [hpy] at hay; cases hay
      · exfalso
        obtain ⟨_, _, hpy | hpy | hpy | ⟨_, hpy | hpy⟩⟩ := honly ty py (List.mem_of_getElem? hgy) hoby
        · rw [hp] at hnx; rw [hpy] at hny; dsimp only at hnx hny; omega
        · rw [hpy] at hay; cases hay
        · rw [hp] at hnx; rw [hpy] at hny; dsimp only at hnx hny; omega
        · rw [hp] at hnx; rw [hpy] at hny; dsimp only at hnx hny; omega
        · rw [hpy] at hay; cases hay
      · rw [hp] at hax; cases hax
    obtain ⟨h1, h2, hpy | hpy | hpy | ⟨_, hpy | hpy⟩⟩ := honly ty py (List.mem_of_getElem? hgy) hoby
    · rw [hpy] at hny; dsimp only at hny; omega
    · rw [hpy] at hay; cases hay
    · obtain ⟨iw, hiw⟩ := List.mem_iff_getElem?.mp (hmem_c ty h1 h2).2.1
      obtain ⟨hww, hnw⟩ := waitRound_of_getElem? hths hiw
      exact SyncModel.before_trans
        (SyncModel.before_of_edge (.phase hx hww (by rw [hx0, hnw])))
        (before_of_rank_lt hn1 hths hiw hgy (by rw [hpy]; dsimp only; omega))
    · obtain ⟨iw, hiw⟩ := List.mem_iff_getElem?.mp (hmem_c ty h1 h2).2.1
      obtain ⟨hww, hnw⟩ := waitRound_of_getElem? hths hiw
      exact SyncModel.before_trans
        (SyncModel.before_of_edge (.phase hx hww (by rw [hx0, hnw])))
        (before_of_rank_lt hn1 hths hiw hgy (by rw [hpy]; dsimp only; omega))
    · rw [hpy] at hay; cases hay
  · rintro ⟨t, i⟩ hw hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    obtain ⟨h1, h2, hpw | hpw | hpw | ⟨_, hpw | hpw⟩⟩ := honly t pw (List.mem_of_getElem? hgw) hobw
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hmem_c t h1 h2).2.2.1
      obtain ⟨hcj, _, hnj⟩ := contrib_of_getElem? hths hj
      refine ⟨(t, j), hcj, by rw [hnj, hnw, hpw]; rfl, ?_⟩
      exact before_of_rank_lt hn1 hths hgw hj (by rw [hpw]; dsimp only; omega)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt; omega

private theorem objCond_bar2 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (ho : OuterVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1)) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (barObjId 2) ∧ M.EnoughAt P (barObjId 2) ∧
    M.NoEarlyArrivalAt P (barObjId 2) ∧ M.NoLappingAt P (barObjId 2) := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let o := barObjId 2
  have hn1 := ho.hn1
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := 11, need := .const 256, phases := t139, symmetric := false } := rfl
  have hneed : ∀ J, M.need o J = 256 := fun J => by
    rw [syncModel_need_of_find? (by decide) (by decide) hfind]; rfl
  have hph : P.phases o = n - 1 := by
    rw [syncPlan_phases_of_find? (by decide) (by decide) hfind]; simp [ho.ht139]
  have hmem_pro : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)), 128 ≤ t.1 → t.1 < 256 →
      (.contrib o 1, 0, 560) ∈ threadProg n t.1 := by
    intro t h1 h2
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega,
      show t.1 < 384 by omega, h2, ↓reduceIte]
    exact List.mem_append_left _ (List.mem_append_left _ (by unfold consPrologue; simp [List.mem_flatten, optL, o]))
  have hmem_wg1 : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (k : Nat),
      128 ≤ t.1 → t.1 < 256 → k < n - 1 →
      (.contrib o 1, (k : ℤ), lBase k + 330 - 2) ∈ threadProg n t.1 ∧
      (.waitRound o, (k : ℤ), lBase k + 330 + 2) ∈ threadProg n t.1 ∧
      (.contrib (barObjId 3) 1, (k : ℤ), lBase k + 740) ∈ threadProg n t.1 := by
    intro t k h1 h2 hk
    have hit : ∀ w isLead,
        (.contrib o 1, (k : ℤ), lBase k + 330 - 2) ∈ consIter w 1 isLead k ∧
        (.waitRound o, (k : ℤ), lBase k + 330 + 2) ∈ consIter w 1 isLead k ∧
        (.contrib (barObjId 3) 1, (k : ℤ), lBase k + 740) ∈ consIter w 1 isLead k := fun w isLead => by
      refine ⟨?_, ?_, ?_⟩ <;> (unfold consIter; simp [List.mem_flatten, symPair, wgOff, o])
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega,
      show t.1 < 384 by omega, h2, ↓reduceIte]
    exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, (hit _ _).1⟩)),
           List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, (hit _ _).2.1⟩)),
           List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, (hit _ _).2.2⟩))⟩
  have hmem_wg2 : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (k : Nat),
      256 ≤ t.1 → t.1 < 384 → k < n - 1 →
      (.waitRound (barObjId 3), (k : ℤ), lBase k + 1130 + 2) ∈ threadProg n t.1 ∧
      (.contrib o 1, ((k + 1 : Nat) : ℤ), lBase k + 1540) ∈ threadProg n t.1 := by
    intro t k h1 h2 hk
    have hit : ∀ w isLead,
        (.waitRound (barObjId 3), (k : ℤ), lBase k + 1130 + 2) ∈ consIter w 2 isLead k ∧
        (.contrib o 1, ((k + 1 : Nat) : ℤ), lBase k + 1540) ∈ consIter w 2 isLead k := fun w isLead => by
      constructor <;> (unfold consIter; simp [List.mem_flatten, symPair, wgOff, o])
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega,
      h2, show ¬(t.1 < 256) by omega, ↓reduceIte]
    exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, (hit _ _).1⟩)),
           List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, (hit _ _).2⟩))⟩
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (128 ≤ t.1 ∧ t.1 < 256 ∧ p = (.contrib o 1, 0, 560)) ∨
      (128 ≤ t.1 ∧ t.1 < 256 ∧ ∃ k < n - 1,
        p = (.contrib o 1, (k : ℤ), lBase k + 330 - 2) ∨ p = (.waitRound o, (k : ℤ), lBase k + 330 + 2)) ∨
      (256 ≤ t.1 ∧ t.1 < 384 ∧ ∃ k < n - 1, p = (.contrib o 1, ((k + 1 : Nat) : ℤ), lBase k + 1540)) := by
    intro t p hp hobj
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [o, barObjId, warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases consPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | hs | hs | ⟨hwg1, rfl⟩ | rfl | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, barObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, barObjId, warpObjId] at hobj; omega
        · have ht256 : t.1 < 256 := by split_ifs at hwg1 <;> omega
          exact Or.inl ⟨by omega, ht256, rfl⟩
        · exfalso; simp [objOfAct, o, barObjId, mbarObjId] at hobj
        · exfalso; simp [objOfAct, o, barObjId, mbarObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, barObjId, wgObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, barObjId, wgObjId] at hobj; omega
        · exfalso; simp [objOfAct, o, barObjId, mbarObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, barObjId, warpObjId] at hobj; omega
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases consIter_mem hkn hpk with rfl | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | (rfl | rfl)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, barObjId, mbarObjId] at hobj
        · by_cases ht256 : t.1 < 256
          · simp only [ht256, ↓reduceIte, wgOff] at hs
            exact Or.inr (Or.inl ⟨by omega, ht256, k, hkn, by simpa [o, Nat.add_assoc] using mem_symPair_iff.mp hs⟩)
          · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [ht256, o, barObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, barObjId, mbarObjId] at hobj
        · by_cases ht256 : t.1 < 256
          · exfalso; simp [objOfAct, ht256, o, barObjId] at hobj
          · exact Or.inr (Or.inr ⟨by omega, h384, k, hkn, by simp [ht256, wgOff, o, Nat.add_assoc]⟩)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, barObjId, mbarObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, barObjId, mbarObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, barObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, barObjId, wgObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, barObjId, wgObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, barObjId, wgObjId] at hobj; omega
      · exfalso; have ho := consEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [o, barObjId, mbarObjId] at ho; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; decide, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, hp⟩ | ⟨_, _, k, hkn, hp | hp⟩ | ⟨_, _, k, hkn, hp⟩
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; omega
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; omega
      · rw [hp] at hact; cases hact
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; omega
    · rw [hph] at hJ
      by_cases hJ0 : J = 0
      · subst hJ0
        rw [sum_contrib_two_eq hn1 hths (finIco 128 256) (finIco 128 256) 560 (lBase 0 + 330 - 2) (by unfold lBase; omega)
          (fun t ht => by obtain ⟨h1, h2⟩ := mem_finIco.mp ht; exact hmem_pro t h1 h2)
          (fun t ht => by obtain ⟨h1, h2⟩ := mem_finIco.mp ht; exact (hmem_wg1 t 0 h1 h2 hJ).1)
          (fun t p hp ⟨a, ha⟩ hnum => by
            rcases honly t p hp (by rw [ha]; rfl) with ⟨h1, h2, hpeq⟩ | ⟨h1, h2, k, _, hpeq | hpeq⟩ | ⟨_, _, k, _, hpeq⟩
            · exact Or.inl ⟨mem_finIco.mpr ⟨h1, h2⟩, hpeq⟩
            · have hk0 : k = 0 := by rw [hpeq] at hnum; dsimp only at hnum; omega
              subst hk0; exact Or.inr ⟨mem_finIco.mpr ⟨h1, h2⟩, hpeq⟩
            · rw [hpeq] at ha; cases ha
            · rw [hpeq] at hnum; dsimp only at hnum; omega)]
        rw [card_finIco (by omega), hneed 0]
      · rw [sum_contrib_eq hn1 hths (finIco 128 384) (fun _ => 1)
          (fun t => if t.1 < 256 then lBase J + 330 - 2 else lBase (J - 1) + 1540)
          (fun t ht => by
            obtain ⟨h1, h2⟩ := mem_finIco.mp ht
            by_cases ht256 : t.1 < 256
            · simp only [ht256, ↓reduceIte]; exact (hmem_wg1 t J h1 ht256 hJ).1
            · simp only [ht256, ↓reduceIte]
              have h := (hmem_wg2 t (J - 1) (by omega) h2 (by omega)).2
              rwa [show J - 1 + 1 = J by omega] at h)
          (fun t p hp ⟨a, ha⟩ hnum => by
            rcases honly t p hp (by rw [ha]; rfl) with ⟨_, _, hpeq⟩ | ⟨h1, h2, k, _, hpeq | hpeq⟩ | ⟨h1, h2, k, _, hpeq⟩
            · rw [hpeq] at hnum; dsimp only at hnum; omega
            · have hkJ : k = J := by rw [hpeq] at hnum; dsimp only at hnum; omega
              subst hkJ; exact ⟨mem_finIco.mpr ⟨h1, by omega⟩, by simpa [h2] using hpeq⟩
            · rw [hpeq] at ha; cases ha
            · have hkJ : k = J - 1 := by rw [hpeq] at hnum; dsimp only at hnum; omega
              subst hkJ; exact ⟨mem_finIco.mpr ⟨by omega, h2⟩, by simp only [show ¬(t.1 < 256) by omega, ↓reduceIte]; simpa [show J - 1 + 1 = J by omega] using hpeq⟩)]
        rw [Finset.sum_const, smul_eq_mul, mul_one, card_finIco hT, hneed J]
    · rw [hph]
      by_cases h1 : n = 1
      · subst h1
        rw [sum_contrib_eq hn1 hths (finIco 128 256) (fun _ => 1) (fun _ => 560)
          (fun t ht => by obtain ⟨a, b⟩ := mem_finIco.mp ht; exact hmem_pro t a b)
          (fun t p hp ⟨a, ha⟩ _ => by
            rcases honly t p hp (by rw [ha]; rfl) with ⟨h1, h2, hpeq⟩ | ⟨_, _, k, hkn, _⟩ | ⟨_, _, k, hkn, _⟩
            · exact ⟨mem_finIco.mpr ⟨h1, h2⟩, hpeq⟩
            · omega
            · omega)]
        rw [Finset.sum_const, smul_eq_mul, mul_one, card_finIco (by omega), hneed]; decide
      · rw [sum_contrib_eq hn1 hths (finIco 256 384) (fun _ => 1) (fun _ => lBase (n - 2) + 1540)
          (fun t ht => by
            obtain ⟨a, b⟩ := mem_finIco.mp ht
            have h := (hmem_wg2 t (n - 2) a b (by omega)).2
            rwa [show n - 2 + 1 = n - 1 by omega] at h)
          (fun t p hp ⟨a, ha⟩ hnum => by
            rcases honly t p hp (by rw [ha]; rfl) with ⟨_, _, hpeq⟩ | ⟨_, _, k, hkn, hpeq | hpeq⟩ | ⟨h1, h2, k, _, hpeq⟩
            · rw [hpeq] at hnum; dsimp only at hnum; omega
            · rw [hpeq] at hnum; dsimp only at hnum; omega
            · rw [hpeq] at ha; cases ha
            · have hk : k = n - 2 := by rw [hpeq] at hnum; dsimp only at hnum; omega
              subst hk; exact ⟨mem_finIco.mpr ⟨h1, h2⟩, by simpa [show n - 2 + 1 = n - 1 by omega] using hpeq⟩)]
        rw [Finset.sum_const, smul_eq_mul, mul_one, card_finIco hT, hneed]; decide
  · intro e hw
    obtain ⟨p, hget, haw, hpnum, hobj⟩ := mem_of_wait hths hw
    rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, hp⟩ | ⟨_, _, k, hkn, hp | hp⟩ | ⟨_, _, k, hkn, hp⟩
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hp] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hp] at h; cases h)
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; omega
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hp] at h; cases h)
  · rintro x ⟨ty, jy⟩ hx hy hxy
    try dsimp only [P] at hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    have hJx : ∃ Jx : Nat, (summary.syncPlan L cid M₀ cuts).num x = (Jx : ℤ) := by
      rcases honly x.1 px (List.mem_of_getElem? hgx) hobx with ⟨_, _, hp⟩ | ⟨_, _, k, _, hp | hp⟩ | ⟨_, _, k, _, hp⟩
      · exact ⟨0, by rw [hnx, hp]; rfl⟩
      · exact ⟨k, by rw [hnx, hp]⟩
      · rw [hp] at hax; cases hax
      · exact ⟨k + 1, by rw [hnx, hp]⟩
    obtain ⟨Jx, hJxeq⟩ := hJx
    rcases honly ty py (List.mem_of_getElem? hgy) hoby with ⟨_, _, hpy⟩ | ⟨h1, h2, ky, hkyn, hpy | hpy⟩ | ⟨h1, h2, ky, hkyn, hpy⟩
    · rw [hpy] at hny; dsimp only at hny; omega
    · have hky_eq : ky = Jx + 1 := by rw [hpy] at hny; dsimp only at hny; omega
      have hJxn : Jx < n - 1 := by omega
      obtain ⟨iw, hiw⟩ := List.mem_iff_getElem?.mp (hmem_wg1 ty Jx h1 h2 hJxn).2.1
      obtain ⟨hww, hnw⟩ := waitRound_of_getElem? hths hiw
      exact SyncModel.before_trans
        (SyncModel.before_of_edge (.phase hx hww (by rw [hJxeq, hnw])))
        (before_of_rank_lt hn1 hths hiw hgy (by rw [hpy, hky_eq]; simp only [lBase]; omega))
    · rw [hpy] at hay; cases hay
    · have hky_eq : ky = Jx := by rw [hpy] at hny; dsimp only at hny; omega
      subst hky_eq
      let t128 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨128, by omega⟩
      obtain ⟨iw2, hiw2⟩ := List.mem_iff_getElem?.mp (hmem_wg1 t128 ky (by dsimp [t128]; omega) (by dsimp [t128]; omega) hkyn).2.1
      obtain ⟨ic3, hic3⟩ := List.mem_iff_getElem?.mp (hmem_wg1 t128 ky (by dsimp [t128]; omega) (by dsimp [t128]; omega) hkyn).2.2
      obtain ⟨iw3, hiw3⟩ := List.mem_iff_getElem?.mp (hmem_wg2 ty ky h1 h2 hkyn).1
      obtain ⟨hww2, hnw2⟩ := waitRound_of_getElem? hths hiw2
      obtain ⟨hc3, _, hn3⟩ := contrib_of_getElem? hths hic3
      obtain ⟨hww3, hnw3⟩ := waitRound_of_getElem? hths hiw3
      have e1 : M.Before P x (t128, iw2) := SyncModel.before_of_edge (.phase hx hww2 (by rw [hJxeq, hnw2]))
      have e2 : M.Before P (t128, iw2) (t128, ic3) := before_of_rank_lt hn1 hths hiw2 hic3 (by dsimp only; omega)
      have e3 : M.Before P (t128, ic3) (ty, iw3) := SyncModel.before_of_edge (.phase hc3 hww3 (by rw [hn3, hnw3]))
      have e4 : M.Before P (ty, iw3) (ty, jy) := before_of_rank_lt hn1 hths hiw3 hgy (by rw [hpy]; dsimp only; omega)
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 e4))
  · rintro ⟨t, i⟩ hw hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    rcases honly t pw (List.mem_of_getElem? hgw) hobw with ⟨_, _, hpw⟩ | ⟨h1, h2, k, _, hpw | hpw⟩ | ⟨_, _, _, _, hpw⟩
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · have hk1 : k + 1 < n - 1 := by rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt; omega
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hmem_wg1 t (k + 1) h1 h2 hk1).1
      obtain ⟨hcj, _, hnj⟩ := contrib_of_getElem? hths hj
      refine ⟨(t, j), hcj, by rw [hnj, hnw, hpw]; dsimp only; omega, ?_⟩
      exact before_of_rank_lt hn1 hths hgw hj (by rw [hpw]; simp only [lBase]; omega)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)

private theorem objCond_bar3 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (ho : OuterVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1)) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (barObjId 3) ∧ M.EnoughAt P (barObjId 3) ∧
    M.NoEarlyArrivalAt P (barObjId 3) ∧ M.NoLappingAt P (barObjId 3) := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let o := barObjId 3
  have hn1 := ho.hn1
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := 16, need := .const 256, phases := t139, symmetric := false } := rfl
  have hneed : ∀ J, M.need o J = 256 := fun J => by
    rw [syncModel_need_of_find? (by decide) (by decide) hfind]; rfl
  have hph : P.phases o = n - 1 := by
    rw [syncPlan_phases_of_find? (by decide) (by decide) hfind]; simp [ho.ht139]
  have hmem_wg1 : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (k : Nat),
      128 ≤ t.1 → t.1 < 256 → k < n - 1 →
      (.waitRound (barObjId 2), (k : ℤ), lBase k + 330 + 2) ∈ threadProg n t.1 ∧
      (.contrib o 1, (k : ℤ), lBase k + 740) ∈ threadProg n t.1 := by
    intro t k h1 h2 hk
    have hit : ∀ w isLead,
        (.waitRound (barObjId 2), (k : ℤ), lBase k + 330 + 2) ∈ consIter w 1 isLead k ∧
        (.contrib o 1, (k : ℤ), lBase k + 740) ∈ consIter w 1 isLead k := fun w isLead => by
      constructor <;> (unfold consIter; simp [List.mem_flatten, symPair, wgOff, o])
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega,
      show t.1 < 384 by omega, h2, ↓reduceIte]
    exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, (hit _ _).1⟩)),
           List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, (hit _ _).2⟩))⟩
  have hmem_wg2 : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (k : Nat),
      256 ≤ t.1 → t.1 < 384 → k < n - 1 →
      (.contrib o 1, (k : ℤ), lBase k + 1130 - 2) ∈ threadProg n t.1 ∧
      (.waitRound o, (k : ℤ), lBase k + 1130 + 2) ∈ threadProg n t.1 ∧
      (.contrib (barObjId 2) 1, ((k + 1 : Nat) : ℤ), lBase k + 1540) ∈ threadProg n t.1 := by
    intro t k h1 h2 hk
    have hit : ∀ w isLead,
        (.contrib o 1, (k : ℤ), lBase k + 1130 - 2) ∈ consIter w 2 isLead k ∧
        (.waitRound o, (k : ℤ), lBase k + 1130 + 2) ∈ consIter w 2 isLead k ∧
        (.contrib (barObjId 2) 1, ((k + 1 : Nat) : ℤ), lBase k + 1540) ∈ consIter w 2 isLead k := fun w isLead => by
      refine ⟨?_, ?_, ?_⟩ <;> (unfold consIter; simp [List.mem_flatten, symPair, wgOff, o])
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega,
      h2, show ¬(t.1 < 256) by omega, ↓reduceIte]
    exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, (hit _ _).1⟩)),
           List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, (hit _ _).2.1⟩)),
           List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, (hit _ _).2.2⟩))⟩
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (128 ≤ t.1 ∧ t.1 < 256 ∧ ∃ k < n - 1, p = (.contrib o 1, (k : ℤ), lBase k + 740)) ∨
      (256 ≤ t.1 ∧ t.1 < 384 ∧ ∃ k < n - 1,
        p = (.contrib o 1, (k : ℤ), lBase k + 1130 - 2) ∨ p = (.waitRound o, (k : ℤ), lBase k + 1130 + 2)) := by
    intro t p hp hobj
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [o, barObjId, warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · exfalso; have ho := consPrologue_obj hpr; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases consIter_mem hkn hpk with rfl | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | (rfl | rfl)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, barObjId, mbarObjId] at hobj
        · by_cases ht256 : t.1 < 256
          · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [ht256, o, barObjId] at hobj
          · simp only [ht256, ↓reduceIte, wgOff] at hs
            exact Or.inr ⟨by omega, h384, k, hkn, by simpa [o, Nat.add_assoc] using mem_symPair_iff.mp hs⟩
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, barObjId, mbarObjId] at hobj
        · by_cases ht256 : t.1 < 256
          · exact Or.inl ⟨by omega, ht256, k, hkn, by simp [ht256, wgOff, o, Nat.add_assoc]⟩
          · exfalso; simp [objOfAct, ht256, o, barObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, barObjId, mbarObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, barObjId, mbarObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, barObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, barObjId, wgObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, barObjId, wgObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, barObjId, wgObjId] at hobj; omega
      · exfalso; have ho := consEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [o, barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [o, barObjId, mbarObjId] at ho; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; decide, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, k, hkn, hp⟩ | ⟨_, _, k, hkn, hp | hp⟩
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; omega
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; omega
      · rw [hp] at hact; cases hact
    · rw [hph] at hJ
      rw [sum_contrib_eq hn1 hths (finIco 128 384) (fun _ => 1)
        (fun t => if t.1 < 256 then lBase J + 740 else lBase J + 1130 - 2)
        (fun t ht => by
          obtain ⟨h1, h2⟩ := mem_finIco.mp ht
          by_cases ht256 : t.1 < 256
          · simp only [ht256, ↓reduceIte]; exact (hmem_wg1 t J h1 ht256 hJ).2
          · simp only [ht256, ↓reduceIte]; exact (hmem_wg2 t J (by omega) h2 hJ).1)
        (fun t p hp ⟨a, ha⟩ hnum => by
          rcases honly t p hp (by rw [ha]; rfl) with ⟨h1, h2, k, _, hpeq⟩ | ⟨h1, h2, k, _, hpeq | hpeq⟩
          · have hkJ : k = J := by rw [hpeq] at hnum; dsimp only at hnum; omega
            subst hkJ; exact ⟨mem_finIco.mpr ⟨h1, by omega⟩, by simpa [h2] using hpeq⟩
          · have hkJ : k = J := by rw [hpeq] at hnum; dsimp only at hnum; omega
            subst hkJ; exact ⟨mem_finIco.mpr ⟨by omega, h2⟩, by simp only [show ¬(t.1 < 256) by omega, ↓reduceIte]; exact hpeq⟩
          · rw [hpeq] at ha; cases ha)]
      rw [Finset.sum_const, smul_eq_mul, mul_one, card_finIco hT, hneed J]
    · rw [Finset.sum_eq_zero]
      · rw [hneed]; decide
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_contrib hths hc
        rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, k, hkn, hp⟩ | ⟨_, _, k, hkn, hp | hp⟩ <;>
          (rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; omega)
  · intro e hw
    obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_wait hths hw
    rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, k, hkn, hp⟩ | ⟨_, _, k, hkn, hp | hp⟩ <;>
      (rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; omega)
  · rintro x ⟨ty, jy⟩ hx hy hxy
    try dsimp only [P] at hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    have hkx : ∃ kx < n - 1, (summary.syncPlan L cid M₀ cuts).num x = (kx : ℤ) := by
      rcases honly x.1 px (List.mem_of_getElem? hgx) hobx with ⟨_, _, k, hkn, hp⟩ | ⟨_, _, k, hkn, hp | hp⟩
      · exact ⟨k, hkn, by rw [hnx, hp]⟩
      · exact ⟨k, hkn, by rw [hnx, hp]⟩
      · rw [hp] at hax; cases hax
    obtain ⟨kx, hkx, hkxeq⟩ := hkx
    rcases honly ty py (List.mem_of_getElem? hgy) hoby with ⟨h1, h2, ky, hkyn, hpy⟩ | ⟨h1, h2, ky, hkyn, hpy | hpy⟩
    · have hky_eq : ky = kx + 1 := by rw [hpy] at hny; dsimp only at hny; omega
      let t256 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨256, by omega⟩
      obtain ⟨iw3, hiw3⟩ := List.mem_iff_getElem?.mp (hmem_wg2 t256 kx (by dsimp [t256]; omega) (by dsimp [t256]; omega) hkx).2.1
      obtain ⟨ic2, hic2⟩ := List.mem_iff_getElem?.mp (hmem_wg2 t256 kx (by dsimp [t256]; omega) (by dsimp [t256]; omega) hkx).2.2
      obtain ⟨iw2, hiw2⟩ := List.mem_iff_getElem?.mp (hmem_wg1 ty ky h1 h2 hkyn).1
      obtain ⟨hww3, hnw3⟩ := waitRound_of_getElem? hths hiw3
      obtain ⟨hc2, _, hn2⟩ := contrib_of_getElem? hths hic2
      obtain ⟨hww2, hnw2⟩ := waitRound_of_getElem? hths hiw2
      have e1 : M.Before P x (t256, iw3) := SyncModel.before_of_edge (.phase hx hww3 (by rw [hkxeq, hnw3]))
      have e2 : M.Before P (t256, iw3) (t256, ic2) := before_of_rank_lt hn1 hths hiw3 hic2 (by dsimp only; omega)
      have e3 : M.Before P (t256, ic2) (ty, iw2) := SyncModel.before_of_edge (.phase hc2 hww2 (by rw [hn2, hnw2, hky_eq]))
      have e4 : M.Before P (ty, iw2) (ty, jy) := before_of_rank_lt hn1 hths hiw2 hgy (by rw [hpy]; dsimp only; omega)
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 e4))
    · have hky_eq : ky = kx + 1 := by rw [hpy] at hny; dsimp only at hny; omega
      obtain ⟨iw, hiw⟩ := List.mem_iff_getElem?.mp (hmem_wg2 ty kx h1 h2 hkx).2.1
      obtain ⟨hww, hnw⟩ := waitRound_of_getElem? hths hiw
      exact SyncModel.before_trans
        (SyncModel.before_of_edge (.phase hx hww (by rw [hkxeq, hnw])))
        (before_of_rank_lt hn1 hths hiw hgy (by rw [hpy, hky_eq]; simp only [lBase]; omega))
    · rw [hpy] at hay; cases hay
  · rintro ⟨t, i⟩ hw hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    rcases honly t pw (List.mem_of_getElem? hgw) hobw with ⟨_, _, _, _, hpw⟩ | ⟨h1, h2, k, _, hpw | hpw⟩
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · have hk1 : k + 1 < n - 1 := by rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt; omega
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hmem_wg2 t (k + 1) h1 h2 hk1).1
      obtain ⟨hcj, _, hnj⟩ := contrib_of_getElem? hths hj
      refine ⟨(t, j), hcj, by rw [hnj, hnw, hpw]; dsimp only; omega, ?_⟩
      exact before_of_rank_lt hn1 hths hgw hj (by rw [hpw]; simp only [lBase]; omega)

private theorem objCond_warp0 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hn1 : 1 ≤ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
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
  refine symPair_conditions hn1 hths (if w < 4 then 3 else 4) (finIco (32 * w) (32 * w + 32))
    (fun r => if r < 3 then 100 + 20 * r else 540)
    (fun J => by rw [syncModel_need_of_find? hm2 hm3 hfind, card_finIco hT]; dsimp only [List.lookup, Option.getD]; rw [evalInt_const]; dsimp only [Option.getD]; omega)
    (by rw [card_finIco hT]; omega)
    (by rw [syncPlan_phases_of_find? hm2 hm3 hfind]; dsimp only; split_ifs <;> rfl)
    ?_ ?_ (fun r1 r2 h1 h2 => by split_ifs at h2 ⊢ <;> omega)
  · intro t ht r hr
    obtain ⟨hlo, hhi⟩ := mem_finIco.mp ht
    have hw_div : t.1 / 32 = w := by omega
    have hcp : ∀ (r' : Nat), r' < 3 →
        (.contrib (warpObjId w 0) 1, (r' : ℤ), 100 + 20 * r' - 2) ∈ commonPrefix w ∧
        (.waitRound (warpObjId w 0), (r' : ℤ), 100 + 20 * r' + 2) ∈ commonPrefix w := fun r' hr' => by
      interval_cases r' <;> (constructor <;> simp [commonPrefix, symPair])
    by_cases hr3 : r < 3
    · simp only [hr3, ↓reduceIte]
      have ⟨hc, hwr⟩ := hcp r hr3
      unfold threadProg
      by_cases h0 : t.1 = 0
      · simp only [h0, ↓reduceIte]; have hw0 : w = 0 := by omega
        subst hw0; constructor <;> (unfold prodProg prodPrologue; simp [List.mem_flatten, hc, hwr])
      · by_cases h32 : t.1 < 32
        · simp only [h0, h32, ↓reduceIte]; have hw0 : w = 0 := by omega
          subst hw0; constructor <;> (unfold prodProg prodPrologue; simp [List.mem_flatten, hc, hwr])
        · by_cases h128 : t.1 < 128
          · simp only [h0, h32, h128, ↓reduceIte, hw_div]; constructor <;> (unfold idleProg; simp [hc, hwr])
          · simp only [h0, h32, h128, show t.1 < 384 by omega, ↓reduceIte, hw_div]
            constructor <;> (unfold consProg consPrologue; simp [List.mem_flatten, hc, hwr])
    · have hw4 : ¬(w < 4) := by split_ifs at hr <;> omega
      have hr_eq : r = 3 := by split_ifs at hr <;> omega
      subst hr_eq
      simp only [hr3, ↓reduceIte]
      unfold threadProg
      simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega,
        show ¬(t.1 < 128) by omega, show t.1 < 384 by omega, ↓reduceIte, hw_div]
      constructor <;> (unfold consProg consPrologue; simp [List.mem_flatten, symPair])
  · intro t p hp hobj
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨r, hr, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · have hw0 : w = 0 := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          subst hw0; exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, by simp [hr], by simpa [hr] using mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, copyObjId, warpObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega
      · exfalso; have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega
    · unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨r, hr, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · have hw0 : w = 0 := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          subst hw0; exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, by simp [hr], by simpa [hr] using mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, copyObjId, warpObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega
      · exfalso; have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega
    · unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · obtain ⟨r, hr, hs⟩ := commonPrefix_mem hcp
        have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        refine ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, ?_, by rw [hw_eq] at hs; simpa [hr] using mem_symPair_iff.mp hs⟩
        split_ifs <;> omega
      · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases consPrologue_mem (n := n) hpr with ⟨r, hr, hs⟩ | hs | hs | ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, hs⟩
        · have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          refine ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, ?_, by rw [hw_eq] at hs; simpa [hr] using mem_symPair_iff.mp hs⟩
          split_ifs <;> omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          refine ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 3, ?_, by rw [hw_eq] at hs; simpa using mem_symPair_iff.mp hs⟩
          simp only [show ¬(w < 4) by omega, ↓reduceIte]; decide
        · exfalso; simp only [objOfAct, barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · exfalso; have ho := consEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega

private theorem objCond_warp01 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (ho : OuterVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1)) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (warpObjId 0 1) ∧ M.EnoughAt P (warpObjId 0 1) ∧
    M.NoEarlyArrivalAt P (warpObjId 0 1) ∧ M.NoLappingAt P (warpObjId 0 1) := by
  have hn1 := ho.hn1
  have hT : 32 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 32 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == warpObjId 0 1) =
      some { objId := 9, need := .const 32,
             phases := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t57) (SymTerm.const 15), symmetric := true } := rfl
  have hph : (summary.syncPlan L cid M₀ cuts).phases (warpObjId 0 1) = 6 * n + 9 := by
    rw [syncPlan_phases_of_find? (by decide) (by decide) hfind]
    have hadd := evalInt_zadd ho.ht57 (evalInt_const (cutThreadEnv cuts L cid 0) M₀ 15)
    rw [hadd]; dsimp only [Option.getD]; omega
  refine symPair_conditions hn1 hths (6 * n + 9) (finIco 0 32) (prodW1Mid n)
    (fun J => by rw [syncModel_need_of_find? (by decide) (by decide) hfind, card_finIco hT]; rfl)
    (by rw [card_finIco hT]; decide) hph ?_ ?_ (strictMono_gap4_of_step (prodW1Mid_step n · hn1))
  · intro t ht r hr
    obtain ⟨_, h32⟩ := mem_finIco.mp ht
    have hprog : ∀ isLead,
        (.contrib (warpObjId 0 1) 1, (r : ℤ), prodW1Mid n r - 2) ∈ prodProg isLead n ∧
        (.waitRound (warpObjId 0 1), (r : ℤ), prodW1Mid n r + 2) ∈ prodProg isLead n := fun isLead => by
      by_cases hr12 : r < 12
      · have hpr : (.contrib (warpObjId 0 1) 1, (r : ℤ), prodW1Mid n r - 2) ∈ prodPrologue isLead ∧
            (.waitRound (warpObjId 0 1), (r : ℤ), prodW1Mid n r + 2) ∈ prodPrologue isLead := by
          interval_cases r <;> (constructor <;> (unfold prodPrologue prodW1Mid; simp [List.mem_flatten, symPair]))
        exact ⟨List.mem_append_left _ (List.mem_append_left _ hpr.1),
               List.mem_append_left _ (List.mem_append_left _ hpr.2)⟩
      · set k := (r - 12) / 6
        set u := (r - 12) % 6
        have hr_eq : r = 6 * k + 12 + u := by omega
        by_cases hkn : k < n - 1
        · have hwmid : prodW1Mid n r = lBase k + (if u = 0 then 20 else if u = 1 then 40 else if u = 2 then 70
              else if u = 3 then 120 else if u = 4 then 140 else 170) := by
            unfold prodW1Mid
            simp only [show ¬(r < 6) by omega, show ¬(r = 6) by omega, show ¬(r = 7) by omega,
              show ¬(r = 8) by omega, show ¬(r = 9) by omega, show ¬(r = 10) by omega,
              show ¬(r = 11) by omega, show (r - 12) / 6 = k from rfl, show (r - 12) % 6 = u from rfl, hkn, ↓reduceIte]
          have hit : (.contrib (warpObjId 0 1) 1, (r : ℤ), prodW1Mid n r - 2) ∈ prodIter isLead k ∧
              (.waitRound (warpObjId 0 1), (r : ℤ), prodW1Mid n r + 2) ∈ prodIter isLead k := by
            rw [hwmid, hr_eq]
            have hu : u < 6 := by omega
            interval_cases u <;> (constructor <;> (unfold prodIter; simp [List.mem_flatten, symPair, show 6 * k + 12 + 1 = 6 * k + 13 by omega, show 6 * k + 12 + 2 = 6 * k + 14 by omega, show 6 * k + 12 + 3 = 6 * k + 15 by omega, show 6 * k + 12 + 4 = 6 * k + 16 by omega, show 6 * k + 12 + 5 = 6 * k + 17 by omega]))
          exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, hit.1⟩)),
                 List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, hit.2⟩))⟩
        · have hk_eq : k = n - 1 := by omega
          have hu : u < 3 := by omega
          have hwmid : prodW1Mid n r = eBase n + (if u = 0 then 20 else if u = 1 then 40 else 70) := by
            unfold prodW1Mid
            simp only [show ¬(r < 6) by omega, show ¬(r = 6) by omega, show ¬(r = 7) by omega,
              show ¬(r = 8) by omega, show ¬(r = 9) by omega, show ¬(r = 10) by omega,
              show ¬(r = 11) by omega, show (r - 12) / 6 = k from rfl, show (r - 12) % 6 = u from rfl, hkn, ↓reduceIte]
          have hep : (.contrib (warpObjId 0 1) 1, (r : ℤ), prodW1Mid n r - 2) ∈ prodEpilogue isLead n ∧
              (.waitRound (warpObjId 0 1), (r : ℤ), prodW1Mid n r + 2) ∈ prodEpilogue isLead n := by
            rw [hwmid, hr_eq, hk_eq]
            interval_cases u <;> (constructor <;> (unfold prodEpilogue; simp [List.mem_flatten, symPair, show 6 * (n - 1) + 12 + 1 = 6 * (n - 1) + 13 by omega, show 6 * (n - 1) + 12 + 2 = 6 * (n - 1) + 14 by omega]))
          exact ⟨List.mem_append_right _ hep.1, List.mem_append_right _ hep.2⟩
    unfold threadProg
    by_cases h0 : t.1 = 0
    · simp only [h0, ↓reduceIte]; exact hprog true
    · simp only [h0, h32, ↓reduceIte]; exact hprog false
  · intro t p hp hobj
    have hprod_only : ∀ isLead, p ∈ prodProg isLead n → t.1 < 32 →
        t ∈ finIco 0 32 ∧ ∃ r < 6 * n + 9,
          p = (.contrib (warpObjId 0 1) 1, (r : ℤ), prodW1Mid n r - 2) ∨
          p = (.waitRound (warpObjId 0 1), (r : ℤ), prodW1Mid n r + 2) := fun isLead hpp ht32 => by
      unfold prodProg at hpp; simp only [List.mem_append] at hpp
      rcases hpp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | ⟨r, hr, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [warpObjId] at hobj
        · exact ⟨mem_finIco.mpr ⟨by omega, ht32⟩, r, by omega, mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, warpObjId] at hobj
        · exfalso; simp [objOfAct, mbarObjId, warpObjId] at hobj
        · exfalso; simp only [objOfAct, copyObjId, warpObjId] at hobj; omega
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases prodIter_mem hkn hpk with rfl | rfl | ⟨u, hu, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
        · exact ⟨mem_finIco.mpr ⟨by omega, ht32⟩, 6 * k + 12 + u, by omega, mem_symPair_iff.mp hs⟩
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
        · exfalso; simp only [objOfAct, copyObjId, warpObjId] at hobj; omega
      · rcases prodEpilogue_mem hn1 hep with rfl | rfl | rfl | ⟨u, hu, hs⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
        · exact ⟨mem_finIco.mpr ⟨by omega, ht32⟩, 6 * (n - 1) + 12 + u, by omega, mem_symPair_iff.mp hs⟩
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [mbarObjId, warpObjId] at hobj
        · exfalso; simp only [objOfAct, copyObjId, warpObjId] at hobj; omega
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · exact hprod_only true hp (by omega)
    · exact hprod_only false hp h32
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [barObjId, warpObjId] at hobj
    · exfalso; unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := consPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · have ho := consEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega

private theorem objCond_warp2 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (ho : OuterVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    (w : Nat) (hw4 : 4 ≤ w) (hw12 : w < 12) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (warpObjId w 2) ∧ M.EnoughAt P (warpObjId w 2) ∧
    M.NoEarlyArrivalAt P (warpObjId w 2) ∧ M.NoLappingAt P (warpObjId w 2) := by
  have hn1 := ho.hn1
  let wg := if w < 8 then 1 else 2
  have hT : 32 * w + 32 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 32 * w + 32 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == warpObjId w 2) =
      some { objId := warpObjId w 2, need := .const 32, phases := t140, symmetric := true } := by
    interval_cases w <;> rfl
  have hm2 : warpObjId w 2 % 5 ≠ 2 := by simp only [warpObjId]; omega
  have hm3 : warpObjId w 2 % 5 ≠ 3 := by simp only [warpObjId]; omega
  refine symPair_conditions hn1 hths (20 * n) (finIco (32 * w) (32 * w + 32)) (consW2Mid n wg)
    (fun J => by rw [syncModel_need_of_find? hm2 hm3 hfind, card_finIco hT]; dsimp only [List.lookup, Option.getD]; rw [evalInt_const]; dsimp only [Option.getD]; omega)
    (by rw [card_finIco hT]; omega)
    (by rw [syncPlan_phases_of_find? hm2 hm3 hfind]; simp [ho.ht140]; omega)
    ?_ ?_ (strictMono_gap4_of_step (consW2Mid_step n wg · hn1))
  · intro t ht r hr
    obtain ⟨hlo, hhi⟩ := mem_finIco.mp ht
    have hw_div : t.1 / 32 = w := by omega
    have hwg_eq : (if t.1 < 256 then 1 else 2) = wg := by dsimp [wg]; split_ifs <;> omega
    have hmem_batch : ∀ rk0 wOff gOff j, j < 8 →
        (.contrib (warpObjId w 2) 1, ((wOff + j : Nat) : ℤ), rk0 + 20 * j - 2) ∈ wgBatch8 w wg rk0 wOff gOff ∧
        (.waitRound (warpObjId w 2), ((wOff + j : Nat) : ℤ), rk0 + 20 * j + 2) ∈ wgBatch8 w wg rk0 wOff gOff := fun rk0 wOff gOff j hj => by
      constructor <;> (unfold wgBatch8; exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_append_left _ (by simp [symPair])⟩)
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega,
      show t.1 < 384 by omega, ↓reduceIte, hw_div, hwg_eq]
    by_cases hr10 : r < 10
    · have hpr : ∀ isLead,
          (.contrib (warpObjId w 2) 1, (r : ℤ), consW2Mid n wg r - 2) ∈ consPrologue w wg isLead ∧
          (.waitRound (warpObjId w 2), (r : ℤ), consW2Mid n wg r + 2) ∈ consPrologue w wg isLead := fun isLead => by
        by_cases hr8 : r < 8
        · have hmid : consW2Mid n wg r = 1240 + 20 * r := by unfold consW2Mid; simp [hr8]
          rw [hmid]
          have hb := hmem_batch 1240 0 0 r hr8
          simp only [Nat.zero_add] at hb
          exact ⟨by unfold consPrologue; simp [List.mem_flatten, hb.1],
                 by unfold consPrologue; simp [List.mem_flatten, hb.2]⟩
        · have h89 : r = 8 ∨ r = 9 := by omega
          rcases h89 with rfl | rfl <;> (constructor <;> (unfold consPrologue consW2Mid; simp [List.mem_flatten, symPair]))
      exact ⟨List.mem_append_left _ (List.mem_append_left _ (hpr _).1),
             List.mem_append_left _ (List.mem_append_left _ (hpr _).2)⟩
    · set k := (r - 10) / 20
      set u := (r - 10) % 20
      have hr_eq : r = 20 * k + 10 + u := by omega
      by_cases hkn : k < n - 1
      · have hmid : consW2Mid n wg r = lBase k + wgOff wg +
            (if u < 8 then 50 + 20 * u else if u = 8 then 220 else if u < 17 then 260 + 20 * (u - 9)
             else if u = 17 then 425 else if u = 18 then 470 else 620) := by
          unfold consW2Mid
          simp only [show ¬(r < 8) by omega, show ¬(r = 8) by omega, show ¬(r = 9) by omega, show (r - 10) / 20 = k from rfl, show (r - 10) % 20 = u from rfl, hkn, ↓reduceIte]
        have hit : ∀ isLead,
            (.contrib (warpObjId w 2) 1, (r : ℤ), consW2Mid n wg r - 2) ∈ consIter w wg isLead k ∧
            (.waitRound (warpObjId w 2), (r : ℤ), consW2Mid n wg r + 2) ∈ consIter w wg isLead k := fun isLead => by
          rw [hmid, hr_eq]
          by_cases hu8 : u < 8
          · simp only [hu8, ↓reduceIte]
            have hb := hmem_batch (lBase k + wgOff wg + 50) (20 * k + 10) (8 + 16 * k) u hu8
            rw [show lBase k + wgOff wg + (50 + 20 * u) = lBase k + wgOff wg + 50 + 20 * u by omega]
            exact ⟨by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hb.1⟩,
                   by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hb.2⟩⟩
          · by_cases hu8e : u = 8
            · rw [hu8e]; simp only [hu8, ↓reduceIte]; constructor <;> (unfold consIter; simp [List.mem_flatten, symPair, show 20 * k + 10 + 8 = 20 * k + 18 by omega])
            · by_cases hu17 : u < 17
              · simp only [hu8, hu8e, hu17, ↓reduceIte]
                have hb := hmem_batch (lBase k + wgOff wg + 260) (20 * k + 19) (8 + 16 * k + 8) (u - 9) (by omega)
                rw [show 20 * k + 19 + (u - 9) = 20 * k + 10 + u by omega] at hb
                rw [show lBase k + wgOff wg + (260 + 20 * (u - 9)) = lBase k + wgOff wg + 260 + 20 * (u - 9) by omega]
                exact ⟨by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hb.1⟩,
                       by unfold consIter; exact List.mem_flatten.mpr ⟨_, by simp, hb.2⟩⟩
              · have hu3 : u = 17 ∨ u = 18 ∨ u = 19 := by omega
                rcases hu3 with hu3 | hu3 | hu3 <;>
                  (simp only [hu8, hu8e, hu17, ↓reduceIte]; rw [hu3]; norm_num; constructor <;> (unfold consIter; simp [List.mem_flatten, symPair, show (20 * (k : ℤ) + 10 + 17) = 20 * k + 27 by omega,
                    show (20 * (k : ℤ) + 10 + 18) = 20 * k + 28 by omega, show (20 * (k : ℤ) + 10 + 19) = 20 * k + 29 by omega]))
        exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit _).1⟩)),
               List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit _).2⟩))⟩
      · have hk_eq : k = n - 1 := by omega
        have hu10 : u < 10 := by omega
        have hmid : consW2Mid n wg r = eBase n + (if u < 8 then 250 + 20 * u else if u = 8 then 420 else 450) := by
          unfold consW2Mid
          simp only [show ¬(r < 8) by omega, show ¬(r = 8) by omega, show ¬(r = 9) by omega, show (r - 10) / 20 = k from rfl, show (r - 10) % 20 = u from rfl, hkn, ↓reduceIte]
        have hep : ∀ isLead isW4,
            (.contrib (warpObjId w 2) 1, (r : ℤ), consW2Mid n wg r - 2) ∈ consEpilogue w wg isLead isW4 n ∧
            (.waitRound (warpObjId w 2), (r : ℤ), consW2Mid n wg r + 2) ∈ consEpilogue w wg isLead isW4 n := fun isLead isW4 => by
          rw [hmid, hr_eq, hk_eq]
          by_cases hu8 : u < 8
          · simp only [hu8, ↓reduceIte]
            have hb := hmem_batch (eBase n + 250) (20 * (n - 1) + 10) (8 + 16 * (n - 1)) u hu8
            rw [show eBase n + (250 + 20 * u) = eBase n + 250 + 20 * u by omega]
            exact ⟨by unfold consEpilogue; exact List.mem_flatten.mpr ⟨_, by simp, hb.1⟩,
                   by unfold consEpilogue; exact List.mem_flatten.mpr ⟨_, by simp, hb.2⟩⟩
          · have hu89 : u = 8 ∨ u = 9 := by omega
            rcases hu89 with hu89 | hu89 <;>
              (simp only [hu8, ↓reduceIte]; rw [hu89]; norm_num; constructor <;> (unfold consEpilogue; simp [List.mem_flatten, symPair, show (20 * ((n - 1 : Nat) : ℤ) + 10 + 8) = 20 * (n - 1 : Nat) + 18 by omega,
                show (20 * ((n - 1 : Nat) : ℤ) + 10 + 9) = 20 * (n - 1 : Nat) + 19 by omega]))
        exact ⟨List.mem_append_right _ (hep _ _).1, List.mem_append_right _ (hep _ _).2⟩
  · intro t p hp hobj
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases consPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | hs | hs | ⟨_, rfl⟩ | rfl | rfl | ⟨r, hr, hs⟩ | ⟨_, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          have hwg_eq : (if t.1 < 256 then 1 else 2) = wg := by dsimp [wg]; split_ifs <;> omega
          rw [hw_eq, hwg_eq] at hs
          exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, by omega, mem_symPair_iff.mp hs⟩
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases consIter_mem hkn hpk with rfl | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨u, hu, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | (rfl | rfl)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; split_ifs at hobj <;> (simp only [barObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [barObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          have hwg_eq : (if t.1 < 256 then 1 else 2) = wg := by dsimp [wg]; split_ifs <;> omega
          rw [hw_eq, hwg_eq] at hs
          exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 20 * k + 10 + u, by omega, mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
      · rcases consEpilogue_mem hn1 hep with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | hs | rfl | ⟨_, hs⟩ | ⟨u, hu, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, barObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          have hwg_eq : (if t.1 < 256 then 1 else 2) = wg := by dsimp [wg]; split_ifs <;> omega
          rw [hw_eq, hwg_eq] at hs
          exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 20 * (n - 1) + 10 + u, by omega, mem_symPair_iff.mp hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega

private theorem objCond_warp3 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (ho : OuterVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    (w : Nat) (hw4 : 4 ≤ w) (hw12 : w < 12) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (warpObjId w 3) ∧ M.EnoughAt P (warpObjId w 3) ∧
    M.NoEarlyArrivalAt P (warpObjId w 3) ∧ M.NoLappingAt P (warpObjId w 3) := by
  have hn1 := ho.hn1
  let wg := if w < 8 then 1 else 2
  have hT : 32 * w + 32 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 32 * w + 32 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == warpObjId w 3) =
      some { objId := warpObjId w 3, need := .const 32, phases := t141, symmetric := true } := by
    interval_cases w <;> rfl
  have hm2 : warpObjId w 3 % 5 ≠ 2 := by simp only [warpObjId]; omega
  have hm3 : warpObjId w 3 % 5 ≠ 3 := by simp only [warpObjId]; omega
  refine symPair_conditions hn1 hths (4 * n + 4) (finIco (32 * w) (32 * w + 32)) (consW3Mid n wg)
    (fun J => by rw [syncModel_need_of_find? hm2 hm3 hfind, card_finIco hT]; dsimp only [List.lookup, Option.getD]; rw [evalInt_const]; dsimp only [Option.getD]; omega)
    (by rw [card_finIco hT]; omega)
    (by rw [syncPlan_phases_of_find? hm2 hm3 hfind]; simp [ho.ht141]; omega)
    ?_ ?_ (strictMono_gap4_of_step (consW3Mid_step n wg · hn1))
  · intro t ht r hr
    obtain ⟨hlo, hhi⟩ := mem_finIco.mp ht
    have hw_div : t.1 / 32 = w := by omega
    have hwg_eq : (if t.1 < 256 then 1 else 2) = wg := by dsimp [wg]; split_ifs <;> omega
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega,
      show t.1 < 384 by omega, ↓reduceIte, hw_div, hwg_eq]
    by_cases hr4 : r < 4
    · have hpr : ∀ isLead,
          (.contrib (warpObjId w 3) 1, (r : ℤ), consW3Mid n wg r - 2) ∈ consPrologue w wg isLead ∧
          (.waitRound (warpObjId w 3), (r : ℤ), consW3Mid n wg r + 2) ∈ consPrologue w wg isLead := fun isLead => by
        interval_cases r <;> (constructor <;> (unfold consPrologue consW3Mid; simp [List.mem_flatten, symPair]))
      exact ⟨List.mem_append_left _ (List.mem_append_left _ (hpr _).1),
             List.mem_append_left _ (List.mem_append_left _ (hpr _).2)⟩
    · set k := (r - 4) / 4
      set u := (r - 4) % 4
      have hr_eq : r = 4 * k + 4 + u := by omega
      have hu4 : u < 4 := by omega
      by_cases hkn : k < n - 1
      · have hmid : consW3Mid n wg r = lBase k + wgOff wg + 520 + 20 * u := by
          unfold consW3Mid; simp only [hr4, show (r - 4) / 4 = k from rfl, show (r - 4) % 4 = u from rfl, hkn, ↓reduceIte]
        have hit : ∀ isLead,
            (.contrib (warpObjId w 3) 1, (r : ℤ), consW3Mid n wg r - 2) ∈ consIter w wg isLead k ∧
            (.waitRound (warpObjId w 3), (r : ℤ), consW3Mid n wg r + 2) ∈ consIter w wg isLead k := fun isLead => by
          rw [hmid, hr_eq]
          interval_cases u <;> (constructor <;> (unfold consIter; simp [List.mem_flatten, symPair, show 4 * k + 4 + 1 = 4 * k + 5 by omega, show 4 * k + 4 + 2 = 4 * k + 6 by omega, show 4 * k + 4 + 3 = 4 * k + 7 by omega]))
        exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit _).1⟩)),
               List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit _).2⟩))⟩
      · have hk_eq : k = n - 1 := by omega
        have hmid : consW3Mid n wg r = eBase n + 500 + 20 * u := by
          unfold consW3Mid; simp only [hr4, show (r - 4) / 4 = k from rfl, show (r - 4) % 4 = u from rfl, hkn, ↓reduceIte]
        have hep : ∀ isLead isW4,
            (.contrib (warpObjId w 3) 1, (r : ℤ), consW3Mid n wg r - 2) ∈ consEpilogue w wg isLead isW4 n ∧
            (.waitRound (warpObjId w 3), (r : ℤ), consW3Mid n wg r + 2) ∈ consEpilogue w wg isLead isW4 n := fun isLead isW4 => by
          rw [hmid, hr_eq, hk_eq]
          interval_cases u <;> (constructor <;> (unfold consEpilogue; simp [List.mem_flatten, symPair, show 4 * (n - 1) + 4 + 1 = 4 * (n - 1) + 5 by omega, show 4 * (n - 1) + 4 + 2 = 4 * (n - 1) + 6 by omega, show 4 * (n - 1) + 4 + 3 = 4 * (n - 1) + 7 by omega]))
        exact ⟨List.mem_append_right _ (hep _ _).1, List.mem_append_right _ (hep _ _).2⟩
  · intro t p hp hobj
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [barObjId, mbarObjId, warpObjId] at ho; omega
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases consPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | hs | hs | ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨r, hr, hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          have hwg_eq : (if t.1 < 256 then 1 else 2) = wg := by dsimp [wg]; split_ifs <;> omega
          rw [hw_eq, hwg_eq] at hs
          exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, r, by omega, mem_symPair_iff.mp hs⟩
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases consIter_mem hkn hpk with rfl | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hs⟩ | ⟨u, hu, hs⟩ | ⟨_, _, rfl⟩ | (rfl | rfl)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; split_ifs at hobj <;> (simp only [barObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [barObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          have hwg_eq : (if t.1 < 256 then 1 else 2) = wg := by dsimp [wg]; split_ifs <;> omega
          rw [hw_eq, hwg_eq] at hs
          exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 4 * k + 4 + u, by omega, mem_symPair_iff.mp hs⟩
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
      · rcases consEpilogue_mem hn1 hep with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | hs | rfl | ⟨_, hs⟩ | ⟨_, _, hs⟩ | ⟨u, hu, hs⟩ | ⟨_, _, rfl⟩ | rfl
        · exfalso; simp only [objOfAct, mbarObjId, warpObjId] at hobj; omega
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId, warpObjId] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, barObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · have hw_eq : t.1 / 32 = w := by rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
          have hwg_eq : (if t.1 < 256 then 1 else 2) = wg := by dsimp [wg]; split_ifs <;> omega
          rw [hw_eq, hwg_eq] at hs
          exact ⟨mem_finIco.mpr ⟨by omega, by omega⟩, 4 * (n - 1) + 4 + u, by omega, mem_symPair_iff.mp hs⟩
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, wgObjId, warpObjId] at hobj; omega
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [mbarObjId, warpObjId] at ho; omega

/-! ### Per-Object Proofs: 10 Mbarriers (`mbar 0, 8, 16, 24, 32, 40, 48, 56, 64, 72`) -/

private theorem objCond_mbarQ0 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hn1 : 1 ≤ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1)) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (mbarObjId 0) ∧ M.EnoughAt P (mbarObjId 0) ∧
    M.NoEarlyArrivalAt P (mbarObjId 0) ∧ M.NoLappingAt P (mbarObjId 0) := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let o := mbarObjId 0
  have hT : summary.numSyncThreads L cid M₀ cuts = 384 + numCopies n := hsz
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := 0, need := .const 32769, phases := .const 1, symmetric := false } := rfl
  have hneed : ∀ J, M.need o J = 32769 := fun J => by
    rw [syncModel_need_of_find? (by decide) (by decide) hfind]; rfl
  have hph : P.phases o = 1 := by
    rw [syncPlan_phases_of_find? (by decide) (by decide) hfind]; rfl
  have hmem0 : (.contrib o 1, 0, 1130) ∈ threadProg n 0 := by
    unfold threadProg prodProg prodPrologue; simp [List.mem_flatten, optL, o]
  have hmemC : ∀ j < 2, (.contrib o 16384, 0, 1156 + 30 * j) ∈ threadProg n (384 + (2 + j)) := fun j hj => by
    unfold threadProg
    simp only [show ¬(384 + (2 + j) = 0) by omega, show ¬(384 + (2 + j) < 32) by omega,
      show ¬(384 + (2 + j) < 128) by omega, show ¬(384 + (2 + j) < 384) by omega,
      show 384 + (2 + j) - 384 = 2 + j by omega, ↓reduceIte]
    unfold copyProg
    simp [show ¬(2 + j < 2) by omega, show 2 + j < 4 by omega, show 2 + j - 2 = j by omega, o]
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (t.1 = 0 ∧ p = (.contrib o 1, 0, 1130)) ∨
      (∃ j < 2, t.1 = 384 + (2 + j) ∧ p = (.contrib o 16384, 0, 1156 + 30 * j)) ∨
      (128 ≤ t.1 ∧ t.1 < 384 ∧ p = (.waitParity o 0, 0, 1210)) := by
    intro t p hp hobj
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, o, mbarObjId] at hobj
        · exfalso; simp [objOfAct, o, mbarObjId] at hobj
        · exfalso; simp [objOfAct, o, mbarObjId] at hobj
        · exact Or.inl ⟨h0, rfl⟩
        · exfalso; simp only [objOfAct, o, mbarObjId, copyObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [o, mbarObjId, warpObjId] at ho; omega
      · exfalso; have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [o, mbarObjId, warpObjId] at ho; omega
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
        · rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, warpObjId] at hobj
        · rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, warpObjId] at hobj
        · rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, barObjId] at hobj
        · simp [objOfAct, o, mbarObjId] at hobj
        · simp [objOfAct, o, mbarObjId] at hobj
        · cases hf
        · cases hf
        · cases hf
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [o, mbarObjId, warpObjId] at ho; omega
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [o, mbarObjId, warpObjId] at ho; omega
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [o, mbarObjId, warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases consPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | hs | hs | ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, mbarObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp [objOfAct, o, mbarObjId, barObjId] at hobj
        · exact Or.inr (Or.inr ⟨by omega, h384, rfl⟩)
        · exfalso; simp [objOfAct, o, mbarObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, mbarObjId, wgObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, mbarObjId, wgObjId] at hobj; omega
        · exfalso; simp [objOfAct, o, mbarObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, mbarObjId, warpObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpk; rw [hobj] at ho; simp only [o, mbarObjId, barObjId, warpObjId] at ho; omega
      · exfalso; have ho := consEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [o, mbarObjId, barObjId, warpObjId] at ho; omega
    · set c := t.1 - 384
      unfold copyProg at hp
      by_cases h2 : c < 2
      · exfalso; simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> (simp only [objOfAct, o, mbarObjId, copyObjId] at hobj; omega)
      · by_cases h4 : c < 4
        · simp only [h2, h4, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exfalso; simp only [objOfAct, o, mbarObjId, copyObjId] at hobj; omega
          · exact Or.inr (Or.inl ⟨c - 2, by omega, by omega, rfl⟩)
        · exfalso; by_cases h4n : c < 4 * n
          · by_cases hj : (c - 4) % 4 < 2
            · simp only [h2, h4, h4n, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · simp only [objOfAct, o, mbarObjId, copyObjId] at hobj; omega
              · dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, mbarObjId] at hobj
            · simp only [h2, h4, h4n, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · simp only [objOfAct, o, mbarObjId, copyObjId] at hobj; omega
              · dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, mbarObjId] at hobj
          · simp only [h2, h4, h4n, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · simp only [objOfAct, o, mbarObjId, copyObjId] at hobj; omega
            · dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, mbarObjId] at hobj
  have h1 := SyncModel.singlePhase_conditions (M := M) (P := P) (o := o) hph
    (fun J => by rw [hneed J]; decide)
    (fun e hc => by
      obtain ⟨p, hget, ha, hnum, hobj⟩ := mem_of_contrib hths hc
      rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, hp⟩ | ⟨_, _, _, hp⟩ | ⟨_, _, hp⟩
      · rw [hp] at ha hnum; dsimp only at ha hnum; have : M.amount e = 1 := (SyncAct.contrib.inj ha).2.symm; exact ⟨by omega, hnum⟩
      · rw [hp] at ha hnum; dsimp only at ha hnum; have : M.amount e = 16384 := (SyncAct.contrib.inj ha).2.symm; exact ⟨by omega, hnum⟩
      · rw [hp] at ha; cases ha)
    (by
      have hlt : 384 + 3 < summary.numSyncThreads L cid M₀ cuts := by rw [hT]; unfold numCopies; omega
      let f0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
      let f1 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + 2, by omega⟩
      let f2 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + 3, by omega⟩
      let S0 : Finset (Fin (summary.numSyncThreads L cid M₀ cuts)) := {f0, f1, f2}
      let amt0 : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat := fun t => if t.1 = 0 then 1 else 16384
      let rk0 : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat := fun t => if t.1 = 0 then 1130 else 1156 + 30 * (t.1 - 386)
      rw [sum_contrib_eq hn1 hths S0 amt0 rk0
        (fun t ht => by
          simp only [S0, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact hmem0
          · simpa [amt0, rk0, f1] using hmemC 0 (by decide)
          · simpa [amt0, rk0, f2] using hmemC 1 (by decide))
        (fun t p hp ⟨a, ha⟩ _ => by
          rcases honly t p hp (by rw [ha]; rfl) with ⟨ht0, hpeq⟩ | ⟨j, hj, hteq, hpeq⟩ | ⟨_, _, hpeq⟩
          · rw [show t = f0 from Fin.ext ht0]; exact ⟨by simp [S0], by simpa [amt0, rk0, f0] using hpeq⟩
          · have hj01 : j = 0 ∨ j = 1 := by omega
            rcases hj01 with rfl | rfl
            · rw [show t = f1 from Fin.ext hteq]; exact ⟨by simp [S0], by simpa [amt0, rk0, f1] using hpeq⟩
            · rw [show t = f2 from Fin.ext hteq]; exact ⟨by simp [S0], by simpa [amt0, rk0, f2] using hpeq⟩
          · rw [hpeq] at ha; cases ha)]
      have hne01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
      have hne02 : f0 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f0, f2] at this; omega
      have hne12 : f1 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f1, f2] at this; omega
      simp only [S0, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hne01, hne02, hne12, or_self, not_false_eq_true, hneed 0]
      dsimp only [amt0, f0, f1, f2]; norm_num)
    (fun t i hw => by
      obtain ⟨p, hget, haw, hnum, hobj⟩ := mem_of_wait hths hw
      rcases honly t p (List.mem_of_getElem? hget) hobj with ⟨_, hpeq⟩ | ⟨_, _, _, hpeq⟩ | ⟨_, _, hpeq⟩
      · exfalso; rcases haw with ⟨_, h⟩ | h <;> (rw [hpeq] at h; cases h)
      · exfalso; rcases haw with ⟨_, h⟩ | h <;> (rw [hpeq] at h; cases h)
      · have ha : M.act t i = some (.waitParity o 0) := by
          change M.actAt (t, i) = _; rw [syncModel_actAt_eq hths t i, hget]; simp [hpeq]
        exact ⟨ha, by rw [hnum, hpeq]⟩)
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩

private theorem objCond_mbarQ8 {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hn1 : 1 ≤ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1)) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P (mbarObjId 8) ∧ M.EnoughAt P (mbarObjId 8) ∧
    M.NoEarlyArrivalAt P (mbarObjId 8) ∧ M.NoLappingAt P (mbarObjId 8) := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let o := mbarObjId 8
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := 40, need := .const 8, phases := .const 1, symmetric := false } := rfl
  have hneed : ∀ J, M.need o J = 8 := fun J => by
    rw [syncModel_need_of_find? (by decide) (by decide) hfind]; rfl
  have hph : P.phases o = 1 := by
    rw [syncPlan_phases_of_find? (by decide) (by decide) hfind]; rfl
  have hmem_c : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)), 128 ≤ t.1 → t.1 < 384 → t.1 % 32 = 0 →
      (.contrib o 1, 0, eBase n + 210) ∈ threadProg n t.1 ∧
      (.waitParity (mbarObjId 0) 0, 0, 1210) ∈ threadProg n t.1 := by
    intro t h1 h2 hmod
    have hbm : (t.1 % 32 == 0) = true := beq_iff_eq.mpr hmod
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega, h2, hbm, ↓reduceIte]
    exact ⟨List.mem_append_right _ (by unfold consEpilogue; simp [List.mem_flatten, optL, o]),
           List.mem_append_left _ (List.mem_append_left _ (by unfold consPrologue; simp [List.mem_flatten]))⟩
  have hmem_p : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)), t.1 < 32 →
      (.contrib (warpObjId 0 1) 1, 9, 1120 - 2) ∈ threadProg n t.1 ∧
      (.waitRound (warpObjId 0 1), 9, 1120 + 2) ∈ threadProg n t.1 ∧
      (t.1 = 0 → (.contrib (mbarObjId 0) 1, 0, 1130) ∈ threadProg n t.1) := by
    intro t ht
    unfold threadProg
    by_cases h0 : t.1 = 0
    · simp only [h0, ↓reduceIte]
      exact ⟨List.mem_append_left _ (List.mem_append_left _ (by unfold prodPrologue; simp [List.mem_flatten, symPair])),
             List.mem_append_left _ (List.mem_append_left _ (by unfold prodPrologue; simp [List.mem_flatten, symPair])),
             fun _ => List.mem_append_left _ (List.mem_append_left _ (by unfold prodPrologue; simp [List.mem_flatten, optL]))⟩
    · simp only [h0, ht, ↓reduceIte]
      exact ⟨List.mem_append_left _ (List.mem_append_left _ (by unfold prodPrologue; simp [List.mem_flatten, symPair])),
             List.mem_append_left _ (List.mem_append_left _ (by unfold prodPrologue; simp [List.mem_flatten, symPair])),
             False.elim⟩
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (t.1 < 32 ∧ p = (.waitParity o 1, -1, 1110)) ∨
      (128 ≤ t.1 ∧ t.1 < 384 ∧ t.1 % 32 = 0 ∧ p = (.contrib o 1, 0, eBase n + 210)) := by
    intro t p hp hobj
    have hprod_only : ∀ isLead, p ∈ prodProg isLead n → t.1 < 32 → t.1 < 32 ∧ p = (.waitParity o 1, -1, 1110) := fun isLead hpp ht32 => by
      unfold prodProg at hpp; simp only [List.mem_append] at hpp
      rcases hpp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, o, mbarObjId] at hobj
        · exact ⟨ht32, rfl⟩
        · exfalso; simp [objOfAct, o, mbarObjId] at hobj
        · exfalso; simp [objOfAct, o, mbarObjId] at hobj
        · exfalso; simp only [objOfAct, o, mbarObjId, copyObjId] at hobj; omega
      · exfalso; obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho; simp only [o, mbarObjId, warpObjId] at ho; omega
      · exfalso; have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho; simp only [o, mbarObjId, warpObjId] at ho; omega
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · exact Or.inl (hprod_only true hp (by omega))
    · exact Or.inl (hprod_only false hp h32)
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [o, mbarObjId, warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · exfalso; have ho := consPrologue_obj hpr; rw [hobj] at ho; simp only [o, mbarObjId, barObjId, warpObjId] at ho; omega
      · exfalso; obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpk; rw [hobj] at ho; simp only [o, mbarObjId, barObjId, warpObjId] at ho; omega
      · rcases consEpilogue_mem hn1 hep with ⟨hl, rfl⟩ | rfl | ⟨_, rfl⟩ | hs | rfl | ⟨_, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl
        · exact Or.inr ⟨by omega, h384, beq_iff_eq.mp hl, rfl⟩
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, mbarObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> simp [o, mbarObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, barObjId] at hobj
        · exfalso; simp [objOfAct, o, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp [o, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, mbarObjId, warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [o, mbarObjId, warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, mbarObjId, wgObjId] at hobj; omega
        · exfalso; simp only [objOfAct, o, mbarObjId, wgObjId] at hobj; omega
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho; simp only [o, mbarObjId] at ho; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; decide, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, hp⟩ | ⟨_, _, _, hp⟩
      · rw [hp] at hact; cases hact
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; omega
    · rw [hph] at hJ
      have hJ0 : J = 0 := by omega
      subst hJ0
      rw [sum_contrib_eq hn1 hths finLeads (fun _ => 1) (fun _ => eBase n + 210)
        (fun t ht => by obtain ⟨h1, h2, hmod⟩ := mem_finLeads.mp ht; exact (hmem_c t h1 h2 hmod).1)
        (fun t p hp ⟨a, ha⟩ _ => by
          rcases honly t p hp (by rw [ha]; rfl) with ⟨_, hpeq⟩ | ⟨h1, h2, hmod, hpeq⟩
          · rw [hpeq] at ha; cases ha
          · exact ⟨mem_finLeads.mpr ⟨h1, h2, hmod⟩, hpeq⟩)]
      rw [Finset.sum_const, smul_eq_mul, mul_one, card_finLeads hT, hneed 0]
    · rw [Finset.sum_eq_zero]
      · rw [hneed]; decide
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths hc
        rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, hp⟩ | ⟨_, _, _, hp⟩
        · rw [hp] at hact; cases hact
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; omega
  · intro e hw
    obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_wait hths hw
    rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, hp⟩ | ⟨_, _, _, hp⟩ <;>
      (rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; omega)
  · rintro x y hx hy hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    rcases honly x.1 px (List.mem_of_getElem? hgx) hobx with ⟨_, hpx⟩ | ⟨_, _, _, hpx⟩
    · rw [hpx] at hax; cases hax
    · rcases honly y.1 py (List.mem_of_getElem? hgy) hoby with ⟨_, hpy⟩ | ⟨_, _, _, hpy⟩
      · rw [hpy] at hay; cases hay
      · rw [hpx] at hnx; rw [hpy] at hny; dsimp only at hnx hny; omega
  · rintro ⟨tw, iw⟩ hw hlt
    try dsimp only [P] at hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    rcases honly tw pw (List.mem_of_getElem? hgw) hobw with ⟨ht32, hpw⟩ | ⟨_, _, _, hpw⟩
    · let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
      let t128 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨128, by omega⟩
      obtain ⟨icw, hicw⟩ := List.mem_iff_getElem?.mp (hmem_p tw ht32).1
      obtain ⟨iww0, hiww0⟩ := List.mem_iff_getElem?.mp (hmem_p t0 (by dsimp [t0]; omega)).2.1
      obtain ⟨ic0, hic0⟩ := List.mem_iff_getElem?.mp ((hmem_p t0 (by dsimp [t0]; omega)).2.2 rfl)
      obtain ⟨iw128, hiw128⟩ := List.mem_iff_getElem?.mp (hmem_c t128 (by dsimp [t128]; omega) (by dsimp [t128]; omega) (by dsimp [t128])).2
      obtain ⟨ic128, hic128⟩ := List.mem_iff_getElem?.mp (hmem_c t128 (by dsimp [t128]; omega) (by dsimp [t128]; omega) (by dsimp [t128])).1
      obtain ⟨hcw, _, hncw⟩ := contrib_of_getElem? hths hicw
      obtain ⟨hww0, hnww0⟩ := waitRound_of_getElem? hths hiww0
      obtain ⟨hc0, _, hnc0⟩ := contrib_of_getElem? (t := t0) hths hic0
      obtain ⟨_, hww128, hnww128⟩ := waitParity_of_getElem? hths hiw128
      obtain ⟨hc128, _, hnc128⟩ := contrib_of_getElem? hths hic128
      refine ⟨(t128, ic128), hc128, by rw [hnc128, hnw, hpw]; dsimp only; omega, ?_⟩
      have e1 : M.Before P (tw, iw) (tw, icw) := before_of_rank_lt hn1 hths hgw hicw (by rw [hpw]; dsimp only; omega)
      have e2 : M.Before P (tw, icw) (t0, iww0) := SyncModel.before_of_edge (.phase hcw hww0 (by rw [hncw, hnww0]))
      have e3 : M.Before P (t0, iww0) (t0, ic0) := before_of_rank_lt hn1 hths hiww0 hic0 (by dsimp only; omega)
      have e4 : M.Before P (t0, ic0) (t128, iw128) := SyncModel.before_of_edge (.phase hc0 hww128 (by rw [hnc0, hnww128]))
      have e5 : M.Before P (t128, iw128) (t128, ic128) := before_of_rank_lt hn1 hths hiw128 hic128 (by simp only [eBase]; omega)
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 (SyncModel.before_trans e4 e5)))
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)

private theorem objCond_mbarK_empty {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (ho : OuterVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    (isOdd : Bool) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    let b := if isOdd then 40 else 32
    M.ExactAt P (mbarObjId b) ∧ M.EnoughAt P (mbarObjId b) ∧
    M.NoEarlyArrivalAt P (mbarObjId b) ∧ M.NoLappingAt P (mbarObjId b) := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let b := if isOdd then 40 else 32
  let bFull := if isOdd then 24 else 16
  let o := mbarObjId b
  let oFull := mbarObjId bFull
  let ph : Nat := if isOdd then n / 2 else (n - 1) / 2 + 1
  have hn1 := ho.hn1
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := o, need := .const 8,
             phases := if isOdd then t131 else SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t132) (SymTerm.const 1),
             symmetric := false } := by
    cases isOdd <;> rfl
  have hm2 : o % 5 ≠ 2 := by cases isOdd <;> decide
  have hm3 : o % 5 ≠ 3 := by cases isOdd <;> decide
  have hneed : ∀ J, M.need o J = 8 := fun J => by
    rw [syncModel_need_of_find? hm2 hm3 hfind]; cases isOdd <;> rfl
  have hph : P.phases o = ph := by
    rw [syncPlan_phases_of_find? hm2 hm3 hfind]
    cases isOdd
    · dsimp only [ph]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hadd := evalInt_zadd ho.ht132 (evalInt_const (cutThreadEnv cuts L cid 0) M₀ 1)
      rw [hadd]; dsimp only [Option.getD]; omega
    · simp only [ph, ho.ht131, Option.getD_some, Int.toNat_natCast, ↓reduceIte]
  let cRk : Nat → Nat → Nat := fun t J =>
    if isOdd then lBase (2 * J) + wgOff (if t < 256 then 1 else 2) + 490
    else if J = 0 then 1450 else lBase (2 * J - 1) + wgOff (if t < 256 then 1 else 2) + 490
  let cFullRk : Nat → Nat → Nat := fun t J =>
    if isOdd then lBase (2 * J) + wgOff (if t < 256 then 1 else 2) + 10
    else if J = 0 then 1220 else lBase (2 * J - 1) + wgOff (if t < 256 then 1 else 2) + 10
  have hmem_c : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (J : Nat),
      128 ≤ t.1 → t.1 < 384 → t.1 % 32 = 0 → J < ph →
      (.contrib o 1, (J : ℤ), cRk t.1 J) ∈ threadProg n t.1 ∧
      (.waitParity oFull (J % 2), (J : ℤ), cFullRk t.1 J) ∈ threadProg n t.1 := by
    intro t J h1 h2 hmod hJ
    have hbm : (t.1 % 32 == 0) = true := beq_iff_eq.mpr hmod
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega, h2, hbm, ↓reduceIte]
    cases isOdd
    · by_cases hJ0 : J = 0
      · subst hJ0
        exact ⟨List.mem_append_left _ (List.mem_append_left _ (by unfold consPrologue; simp [List.mem_flatten, optL, o, b, cRk])),
               List.mem_append_left _ (List.mem_append_left _ (by unfold consPrologue; simp [List.mem_flatten, oFull, bFull, cFullRk]))⟩
      · set k := 2 * J - 1
        have hkn : k < n - 1 := by dsimp [ph, k] at hJ ⊢; omega
        have hko : ¬(k % 2 = 0) := by dsimp [k]; omega
        have hk2 : ((k + 1) / 2 : ℤ) = (J : ℤ) := by dsimp [k]; omega
        have hk4 : ((k + 1) % 4) / 2 = J % 2 := by dsimp [k]; omega
        have hit : ∀ w wg, (.contrib o 1, (J : ℤ), lBase k + wgOff wg + 490) ∈ consIter w wg true k ∧
            (.waitParity oFull (J % 2), (J : ℤ), lBase k + wgOff wg + 10) ∈ consIter w wg true k := fun w wg => by
          constructor <;> (unfold consIter; simp [List.mem_flatten, optL, o, oFull, b, bFull, hko, hk2, hk4])
        refine ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, ?_⟩)),
                List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, ?_⟩))⟩
        · simpa [cRk, hJ0, k] using (hit _ _).1
        · simpa [cFullRk, hJ0, k] using (hit _ _).2
    · set k := 2 * J
      have hkn : k < n - 1 := by dsimp [ph, k] at hJ ⊢; omega
      have hke : k % 2 = 0 := by dsimp [k]; omega
      have hk2 : ((k + 1) / 2 : ℤ) = (J : ℤ) := by dsimp [k]; omega
      have hk4 : ((k + 1) % 4) / 2 = J % 2 := by dsimp [k]; omega
      have hit : ∀ w wg, (.contrib o 1, (J : ℤ), lBase k + wgOff wg + 490) ∈ consIter w wg true k ∧
          (.waitParity oFull (J % 2), (J : ℤ), lBase k + wgOff wg + 10) ∈ consIter w wg true k := fun w wg => by
        constructor <;> (unfold consIter; simp [List.mem_flatten, optL, o, oFull, b, bFull, hke, hk2, hk4])
      refine ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, ?_⟩)),
              List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, ?_⟩))⟩
      · simpa [cRk, k] using (hit _ _).1
      · simpa [cFullRk, k] using (hit _ _).2
  have hmem_p_pro : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)), t.1 < 32 → isOdd = false →
      (.contrib (warpObjId 0 1) 1, 6, 1020 - 2) ∈ threadProg n t.1 ∧
      (.waitRound (warpObjId 0 1), 6, 1020 + 2) ∈ threadProg n t.1 ∧
      (t.1 = 0 → (.contrib oFull 1, 0, 1030) ∈ threadProg n t.1) := by
    intro t ht hiso; subst hiso
    unfold threadProg
    by_cases h0 : t.1 = 0
    · simp only [h0, ↓reduceIte]
      exact ⟨List.mem_append_left _ (List.mem_append_left _ (by unfold prodPrologue; simp [List.mem_flatten, symPair])),
             List.mem_append_left _ (List.mem_append_left _ (by unfold prodPrologue; simp [List.mem_flatten, symPair])),
             fun _ => List.mem_append_left _ (List.mem_append_left _ (by unfold prodPrologue; simp [List.mem_flatten, optL, oFull, bFull]))⟩
    · simp only [h0, ht, ↓reduceIte]
      exact ⟨List.mem_append_left _ (List.mem_append_left _ (by unfold prodPrologue; simp [List.mem_flatten, symPair])),
             List.mem_append_left _ (List.mem_append_left _ (by unfold prodPrologue; simp [List.mem_flatten, symPair])),
             False.elim⟩
  have hmem_p_it : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (k : Nat),
      t.1 < 32 → k < n - 1 → k % 2 = (if isOdd then 0 else 1) →
      let rW : ℤ := if isOdd then (k / 2 : ℤ) - 1 else (k / 2 : ℤ)
      (.waitParity o (if ((k + 1) % 4) / 2 = 0 then 1 else 0), rW, lBase k + 10) ∈ threadProg n t.1 ∧
      (.contrib (warpObjId 0 1) 1, ((6 * k + 12 : Nat) : ℤ), lBase k + 20 - 2) ∈ threadProg n t.1 ∧
      (.waitRound (warpObjId 0 1), ((6 * k + 12 : Nat) : ℤ), lBase k + 20 + 2) ∈ threadProg n t.1 ∧
      (t.1 = 0 → (.contrib oFull 1, ((k + 1) / 2 : ℤ), lBase k + 30) ∈ threadProg n t.1) := by
    intro t k ht hkn hkmod rW
    have hit : ∀ isLead,
        (.waitParity o (if ((k + 1) % 4) / 2 = 0 then 1 else 0), rW, lBase k + 10) ∈ prodIter isLead k ∧
        (.contrib (warpObjId 0 1) 1, ((6 * k + 12 : Nat) : ℤ), lBase k + 20 - 2) ∈ prodIter isLead k ∧
        (.waitRound (warpObjId 0 1), ((6 * k + 12 : Nat) : ℤ), lBase k + 20 + 2) ∈ prodIter isLead k := fun isLead => by
      cases isOdd
      · have hko : ¬(k % 2 = 0) := by simp at hkmod; omega
        refine ⟨?_, ?_, ?_⟩ <;> (unfold prodIter; simp [List.mem_flatten, symPair, o, b, rW, hko])
      · have hke : k % 2 = 0 := by simpa using hkmod
        refine ⟨?_, ?_, ?_⟩ <;> (unfold prodIter; simp [List.mem_flatten, symPair, o, b, rW, hke])
    have hit0 : (.contrib oFull 1, ((k + 1) / 2 : ℤ), lBase k + 30) ∈ prodIter true k := by
      cases isOdd
      · have hko : ¬(k % 2 = 0) := by simp at hkmod; omega
        unfold prodIter; simp [List.mem_flatten, optL, oFull, bFull, hko]
      · have hke : k % 2 = 0 := by simpa using hkmod
        unfold prodIter; simp [List.mem_flatten, optL, oFull, bFull, hke]
    unfold threadProg
    by_cases h0 : t.1 = 0
    · simp only [h0, ↓reduceIte]
      exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit true).1⟩)),
             List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit true).2.1⟩)),
             List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit true).2.2⟩)),
             fun _ => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, hit0⟩))⟩
    · simp only [h0, ht, ↓reduceIte]
      exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit false).1⟩)),
             List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit false).2.1⟩)),
             List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit false).2.2⟩)),
             False.elim⟩
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (t.1 < 32 ∧ isOdd = false ∧ p = (.waitParity o 1, -1, 1010)) ∨
      (t.1 < 32 ∧ ∃ k < n - 1, k % 2 = (if isOdd then 0 else 1) ∧
        p = (.waitParity o (if ((k + 1) % 4) / 2 = 0 then 1 else 0),
          if isOdd then (k / 2 : ℤ) - 1 else (k / 2 : ℤ), lBase k + 10)) ∨
      (128 ≤ t.1 ∧ t.1 < 384 ∧ t.1 % 32 = 0 ∧ ∃ J < ph, p = (.contrib o 1, (J : ℤ), cRk t.1 J)) := by
    intro t p hp hobj
    have hprod_only : ∀ isLead, p ∈ prodProg isLead n → t.1 < 32 →
        (t.1 < 32 ∧ isOdd = false ∧ p = (.waitParity o 1, -1, 1010)) ∨
        (t.1 < 32 ∧ ∃ k < n - 1, k % 2 = (if isOdd then 0 else 1) ∧
          p = (.waitParity o (if ((k + 1) % 4) / 2 = 0 then 1 else 0),
            if isOdd then (k / 2 : ℤ) - 1 else (k / 2 : ℤ), lBase k + 10)) := fun isLead hpp ht32 => by
      unfold prodProg at hpp; simp only [List.mem_append] at hpp
      rcases hpp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · cases isOdd
          · exact Or.inl ⟨ht32, rfl, rfl⟩
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases prodIter_mem hkn hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · cases isOdd
          · by_cases hke : k % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
            · exact Or.inr ⟨ht32, k, hkn, by simp only [Bool.false_eq_true, ↓reduceIte]; omega, by simp [o, b, hke]⟩
          · by_cases hke : k % 2 = 0
            · exact Or.inr ⟨ht32, k, hkn, by simpa using hke, by simp [o, b, hke]⟩
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · exfalso; have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho
        cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · rcases hprod_only true hp (by omega) with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
    · rcases hprod_only false hp h32 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte]; omega)) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases consPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | hs | hs | ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl | ⟨hl, rfl⟩ | ⟨_, _, hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId, barObjId] at hobj
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · cases isOdd
          · exact Or.inr (Or.inr ⟨by omega, h384, beq_iff_eq.mp hl, 0, by dsimp [ph]; omega, by simp [o, b, cRk]⟩)
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases consIter_mem hkn hpk with rfl | hs | rfl | rfl | ⟨hl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | (rfl | rfl)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId, barObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId, barObjId] at hobj)
        · have hmod : t.1 % 32 = 0 := beq_iff_eq.mp hl
          cases isOdd
          · by_cases hke : k % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
            · refine Or.inr (Or.inr ⟨by omega, h384, hmod, (k + 1) / 2, by dsimp [ph]; omega, ?_⟩)
              simp only [cRk, Bool.false_eq_true, ↓reduceIte, show ¬((k + 1) / 2 = 0) by omega,
                show 2 * ((k + 1) / 2) - 1 = k by omega, o, b, hke]
              exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
          · by_cases hke : k % 2 = 0
            · refine Or.inr (Or.inr ⟨by omega, h384, hmod, k / 2, by dsimp [ph]; omega, ?_⟩)
              simp only [cRk, ↓reduceIte, show 2 * (k / 2) = k by omega, o, b, hke]
              exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · exfalso; have ho := consEpilogue_obj hn1 hep; rw [hobj] at ho
        cases isOdd <;> (simp only [o, b, mbarObjId, barObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho
      cases isOdd <;> (simp only [o, b, mbarObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; decide, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, hp⟩ | ⟨_, _, _, _, hp⟩ | ⟨_, _, _, J, hJ, hp⟩
      · rw [hp] at hact; cases hact
      · rw [hp] at hact; cases hact
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; omega
    · rw [hph] at hJ
      rw [sum_contrib_eq hn1 hths finLeads (fun _ => 1) (fun t => cRk t.1 J)
        (fun t ht => by obtain ⟨h1, h2, hmod⟩ := mem_finLeads.mp ht; exact (hmem_c t J h1 h2 hmod hJ).1)
        (fun t p hp ⟨a, ha⟩ hnum => by
          rcases honly t p hp (by rw [ha]; rfl) with ⟨_, _, hpeq⟩ | ⟨_, _, _, _, hpeq⟩ | ⟨h1, h2, hmod, J', _, hpeq⟩
          · rw [hpeq] at ha; cases ha
          · rw [hpeq] at ha; cases ha
          · have hJJ : J' = J := by rw [hpeq] at hnum; dsimp only at hnum; omega
            subst hJJ; exact ⟨mem_finLeads.mpr ⟨h1, h2, hmod⟩, hpeq⟩)]
      rw [Finset.sum_const, smul_eq_mul, mul_one, card_finLeads hT, hneed J]
    · rw [Finset.sum_eq_zero]
      · rw [hneed]; decide
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths hc
        rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, hp⟩ | ⟨_, _, _, _, hp⟩ | ⟨_, _, _, J, hJ, hp⟩
        · rw [hp] at hact; cases hact
        · rw [hp] at hact; cases hact
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; omega
  · intro e hw
    obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_wait hths hw
    rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, hp⟩ | ⟨_, k, hkn, hkmod, hp⟩ | ⟨_, _, _, J, hJ, hp⟩
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; omega
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]
      cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega)
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; omega
  · rintro x ⟨ty, jy⟩ hx hy hxy
    try dsimp only [P] at hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    have hJx : ∃ Jx < ph, (summary.syncPlan L cid M₀ cuts).num x = (Jx : ℤ) := by
      rcases honly x.1 px (List.mem_of_getElem? hgx) hobx with ⟨_, _, hp⟩ | ⟨_, _, _, _, hp⟩ | ⟨_, _, _, J, hJ, hp⟩
      · rw [hp] at hax; cases hax
      · rw [hp] at hax; cases hax
      · exact ⟨J, hJ, by rw [hnx, hp]⟩
    obtain ⟨Jx, hJx, hJxeq⟩ := hJx
    rcases honly ty py (List.mem_of_getElem? hgy) hoby with ⟨_, _, hpy⟩ | ⟨_, _, _, _, hpy⟩ | ⟨h1, h2, hmod, Jy, hJy, hpy⟩
    · rw [hpy] at hay; cases hay
    · rw [hpy] at hay; cases hay
    · have hJy_eq : Jy = Jx + 1 := by rw [hpy] at hny; dsimp only at hny; omega
      let k := if isOdd then 2 * Jy else 2 * Jy - 1
      have hkn : k < n - 1 := by cases isOdd <;> (dsimp only [ph, k] at hJy ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hJy ⊢; omega)
      have hkmod : k % 2 = (if isOdd then 0 else 1) := by cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
      have hpit := hmem_p_it t0 k (by dsimp [t0]; omega) hkn hkmod
      obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp hpit.1
      obtain ⟨ic0, hic0⟩ := List.mem_iff_getElem?.mp (hpit.2.2.2 rfl)
      obtain ⟨iwy, hiwy⟩ := List.mem_iff_getElem?.mp (hmem_c ty Jy h1 h2 hmod hJy).2
      obtain ⟨_, hww0, hnw0⟩ := waitParity_of_getElem? (t := t0) hths hiw0
      obtain ⟨hc0, _, hn0⟩ := contrib_of_getElem? hths hic0
      obtain ⟨_, hwwy, hnwy⟩ := waitParity_of_getElem? hths hiwy
      have hnw0_eq : (summary.syncPlan L cid M₀ cuts).num x = P.num (t0, iw0) := by
        rw [hJxeq, hnw0]; cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      have hn0_eq : P.num (t0, ic0) = P.num (ty, iwy) := by
        rw [hn0, hnwy]; cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      have e1 : M.Before P x (t0, iw0) := SyncModel.before_of_edge (.phase hx hww0 hnw0_eq)
      have e2 : M.Before P (t0, iw0) (t0, ic0) := before_of_rank_lt hn1 hths hiw0 hic0 (by dsimp only; omega)
      have e3 : M.Before P (t0, ic0) (ty, iwy) := SyncModel.before_of_edge (.phase hc0 hwwy hn0_eq)
      have e4 : M.Before P (ty, iwy) (ty, jy) := before_of_rank_lt hn1 hths hiwy hgy (by
        rw [hpy]; dsimp only [cFullRk, cRk]; cases isOdd
        · simp only [Bool.false_eq_true, show ¬(Jy = 0) by omega, ↓reduceIte]; omega
        · simp only [↓reduceIte]; omega)
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 e4))
  · rintro ⟨tw, iw⟩ hw hlt
    try dsimp only [P] at hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
    let t128 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨128, by omega⟩
    rcases honly tw pw (List.mem_of_getElem? hgw) hobw with ⟨ht32, hiso, hpw⟩ | ⟨ht32, k, hkn, hkmod, hpw⟩ | ⟨_, _, _, _, _, hpw⟩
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
      obtain ⟨hc0, _, hnc0⟩ := contrib_of_getElem? (t := t0) hths hic0
      obtain ⟨_, hww128, hnww128⟩ := waitParity_of_getElem? hths hiw128
      obtain ⟨hc128, _, hnc128⟩ := contrib_of_getElem? hths hic128
      refine ⟨(t128, ic128), hc128, by rw [hnc128, hnw, hpw]; dsimp only; omega, ?_⟩
      have e1 : M.Before P (tw, iw) (tw, icw) := before_of_rank_lt hn1 hths hgw hicw (by rw [hpw]; dsimp only; omega)
      have e2 : M.Before P (tw, icw) (t0, iww0) := SyncModel.before_of_edge (.phase hcw hww0 (by rw [hncw, hnww0]))
      have e3 : M.Before P (t0, iww0) (t0, ic0) := before_of_rank_lt hn1 hths hiww0 hic0 (by dsimp only; omega)
      have e4 : M.Before P (t0, ic0) (t128, iw128) := SyncModel.before_of_edge (.phase hc0 hww128 (by rw [hnc0, hnww128]; rfl))
      have e5 : M.Before P (t128, iw128) (t128, ic128) := before_of_rank_lt hn1 hths hiw128 hic128 (by subst hiso; dsimp only [cFullRk, cRk]; simp)
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 (SyncModel.before_trans e4 e5)))
    · let J1 : Nat := (k + 1) / 2
      have hJ1 : J1 < ph := by
        rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt
        cases isOdd <;> (dsimp only [J1, ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod hlt ⊢; omega)
      have hpit_w := hmem_p_it tw k ht32 hkn hkmod
      have hpit_0 := hmem_p_it t0 k (by dsimp [t0]; omega) hkn hkmod
      have hmc := hmem_c t128 J1 (by dsimp [t128]; omega) (by dsimp [t128]; omega) (by dsimp [t128]) hJ1
      obtain ⟨icw, hicw⟩ := List.mem_iff_getElem?.mp hpit_w.2.1
      obtain ⟨iww0, hiww0⟩ := List.mem_iff_getElem?.mp hpit_0.2.2.1
      obtain ⟨ic0, hic0⟩ := List.mem_iff_getElem?.mp (hpit_0.2.2.2 rfl)
      obtain ⟨iw128, hiw128⟩ := List.mem_iff_getElem?.mp hmc.2
      obtain ⟨ic128, hic128⟩ := List.mem_iff_getElem?.mp hmc.1
      obtain ⟨hcw, _, hncw⟩ := contrib_of_getElem? hths hicw
      obtain ⟨hww0, hnww0⟩ := waitRound_of_getElem? hths hiww0
      obtain ⟨hc0, _, hnc0⟩ := contrib_of_getElem? (t := t0) hths hic0
      obtain ⟨_, hww128, hnww128⟩ := waitParity_of_getElem? hths hiw128
      obtain ⟨hc128, _, hnc128⟩ := contrib_of_getElem? hths hic128
      refine ⟨(t128, ic128), hc128, ?_, ?_⟩
      · rw [hnc128, hnw, hpw]; dsimp only; cases isOdd <;> (dsimp only [J1]; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega)
      · have e1 : M.Before P (tw, iw) (tw, icw) := before_of_rank_lt hn1 hths hgw hicw (by rw [hpw]; dsimp only; omega)
        have e2 : M.Before P (tw, icw) (t0, iww0) := SyncModel.before_of_edge (.phase hcw hww0 (by rw [hncw, hnww0]))
        have e3 : M.Before P (t0, iww0) (t0, ic0) := before_of_rank_lt hn1 hths hiww0 hic0 (by dsimp only; omega)
        have e4 : M.Before P (t0, ic0) (t128, iw128) := SyncModel.before_of_edge (.phase hc0 hww128 (by rw [hnc0, hnww128]; dsimp only [J1]; cases isOdd <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega)))
        have e5 : M.Before P (t128, iw128) (t128, ic128) := before_of_rank_lt hn1 hths hiw128 hic128 (by
          dsimp only [cFullRk, cRk, J1]; cases isOdd
          · simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢
            simp only [show ¬((k + 1) / 2 = 0) by omega, ↓reduceIte]; omega
          · simp only [↓reduceIte]; omega)
        exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 (SyncModel.before_trans e4 e5)))
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)

private theorem objCond_mbarK_full {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (ho : OuterVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    (isOdd : Bool) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    let b := if isOdd then 24 else 16
    M.ExactAt P (mbarObjId b) ∧ M.EnoughAt P (mbarObjId b) ∧
    M.NoEarlyArrivalAt P (mbarObjId b) ∧ M.NoLappingAt P (mbarObjId b) := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let b := if isOdd then 24 else 16
  let bEmpty := if isOdd then 40 else 32
  let o := mbarObjId b
  let oEmpty := mbarObjId bEmpty
  let ph : Nat := if isOdd then n / 2 else (n - 1) / 2 + 1
  have hn1 := ho.hn1
  have hT : summary.numSyncThreads L cid M₀ cuts = 384 + numCopies n := hsz
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := o, need := .const 32769,
             phases := if isOdd then t61 else SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t62) (SymTerm.const 1),
             symmetric := false } := by
    cases isOdd <;> rfl
  have hm2 : o % 5 ≠ 2 := by cases isOdd <;> decide
  have hm3 : o % 5 ≠ 3 := by cases isOdd <;> decide
  have hneed : ∀ J, M.need o J = 32769 := fun J => by
    rw [syncModel_need_of_find? hm2 hm3 hfind]; cases isOdd <;> rfl
  have hph : P.phases o = ph := by
    rw [syncPlan_phases_of_find? hm2 hm3 hfind]
    cases isOdd
    · dsimp only [ph]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hadd := evalInt_zadd ho.ht62 (evalInt_const (cutThreadEnv cuts L cid 0) M₀ 1)
      rw [hadd]; dsimp only [Option.getD]; omega
    · simp only [ph, ho.ht61, Option.getD_some, Int.toNat_natCast, ↓reduceIte]
  have hmem_pro0 : isOdd = false →
      (.contrib o 1, 0, 1030) ∈ threadProg n 0 ∧
      ∀ j < 2, (.contrib o 16384, 0, 1056 + 30 * j) ∈ threadProg n (384 + j) := by
    intro hiso; subst hiso
    refine ⟨by unfold threadProg prodProg prodPrologue; simp [List.mem_flatten, optL, o, b], fun j hj => ?_⟩
    unfold threadProg
    simp only [show ¬(384 + j = 0) by omega, show ¬(384 + j < 32) by omega, show ¬(384 + j < 128) by omega,
      show ¬(384 + j < 384) by omega, show 384 + j - 384 = j by omega, ↓reduceIte]
    unfold copyProg; simp [hj, o, b]
  have hmem_it : ∀ (k : Nat), k < n - 1 → k % 2 = (if isOdd then 0 else 1) →
      let rW : ℤ := if isOdd then (k / 2 : ℤ) - 1 else (k / 2 : ℤ)
      (.waitParity oEmpty (if ((k + 1) % 4) / 2 = 0 then 1 else 0), rW, lBase k + 10) ∈ threadProg n 0 ∧
      (.contrib o 1, ((k + 1) / 2 : ℤ), lBase k + 30) ∈ threadProg n 0 ∧
      ∀ j < 2,
        let c := 4 + 4 * k + j
        (.contrib (copyObjId (Nat.pair 0 c)) 1, 0, lBase k + 50 + 30 * j) ∈ threadProg n 0 ∧
        (.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, lBase k + 54 + 30 * j) ∈ threadProg n (384 + c) ∧
        (.contrib o 16384, ((k + 1) / 2 : ℤ), lBase k + 56 + 30 * j) ∈ threadProg n (384 + c) := by
    intro k hkn hkmod rW
    have h0w : (.waitParity oEmpty (if ((k + 1) % 4) / 2 = 0 then 1 else 0), rW, lBase k + 10) ∈ prodIter true k := by
      cases isOdd
      · have hko : ¬(k % 2 = 0) := by simp at hkmod; omega
        unfold prodIter; simp [List.mem_flatten, oEmpty, bEmpty, rW, hko]
      · have hke : k % 2 = 0 := by simpa using hkmod
        unfold prodIter; simp [List.mem_flatten, oEmpty, bEmpty, rW, hke]
    have h0c : (.contrib o 1, ((k + 1) / 2 : ℤ), lBase k + 30) ∈ prodIter true k := by
      cases isOdd
      · have hko : ¬(k % 2 = 0) := by simp at hkmod; omega
        unfold prodIter; simp [List.mem_flatten, optL, o, b, hko]
      · have hke : k % 2 = 0 := by simpa using hkmod
        unfold prodIter; simp [List.mem_flatten, optL, o, b, hke]
    refine ⟨by unfold threadProg prodProg; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, h0w⟩)),
            by unfold threadProg prodProg; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, h0c⟩)),
            fun j hj => ?_⟩
    intro c
    have h0cp : (.contrib (copyObjId (Nat.pair 0 c)) 1, 0, lBase k + 50 + 30 * j) ∈ prodIter true k := by
      dsimp [c]; interval_cases j <;> (unfold prodIter; simp [List.mem_flatten, optL])
    have hcp : (.waitParity (copyObjId (Nat.pair 0 c)) 0, 0, lBase k + 54 + 30 * j) ∈ copyProg n c ∧
        (.contrib o 16384, ((k + 1) / 2 : ℤ), lBase k + 56 + 30 * j) ∈ copyProg n c := by
      unfold copyProg
      simp only [show ¬(c < 2) by dsimp [c]; omega, show ¬(c < 4) by dsimp [c]; omega,
        show c < 4 * n by dsimp [c]; omega, show (c - 4) / 4 = k by dsimp [c]; omega,
        show (c - 4) % 4 = j by dsimp [c]; omega, hj, ↓reduceIte]
      cases isOdd
      · have hko : ¬(k % 2 = 0) := by simp at hkmod; omega
        simp [o, b, hko]
      · have hke : k % 2 = 0 := by simpa using hkmod
        simp [o, b, hke]
    refine ⟨by unfold threadProg prodProg; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, h0cp⟩)), ?_, ?_⟩
    · unfold threadProg
      simp only [show ¬(384 + c = 0) by omega, show ¬(384 + c < 32) by omega, show ¬(384 + c < 128) by omega,
        show ¬(384 + c < 384) by omega, show 384 + c - 384 = c by omega, ↓reduceIte]
      exact hcp.1
    · unfold threadProg
      simp only [show ¬(384 + c = 0) by omega, show ¬(384 + c < 32) by omega, show ¬(384 + c < 128) by omega,
        show ¬(384 + c < 384) by omega, show 384 + c - 384 = c by omega, ↓reduceIte]
      exact hcp.2
  have hmem_c_pro : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)), 128 ≤ t.1 → t.1 < 384 → isOdd = false →
      (.waitParity o 0, 0, 1220) ∈ threadProg n t.1 ∧
      (.contrib (warpObjId (t.1 / 32) 2) 1, 9, 1430 - 2) ∈ threadProg n t.1 ∧
      (.waitRound (warpObjId (t.1 / 32) 2), 9, 1430 + 2) ∈ threadProg n t.1 ∧
      (t.1 % 32 = 0 → (.contrib oEmpty 1, 0, 1450) ∈ threadProg n t.1) := by
    intro t h1 h2 hiso; subst hiso
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega, h2, ↓reduceIte]
    refine ⟨List.mem_append_left _ (List.mem_append_left _ (by unfold consPrologue; simp [List.mem_flatten, o, b])),
            List.mem_append_left _ (List.mem_append_left _ (by unfold consPrologue; simp [List.mem_flatten, symPair])),
            List.mem_append_left _ (List.mem_append_left _ (by unfold consPrologue; simp [List.mem_flatten, symPair])),
            fun hm => by
              rw [show (t.1 % 32 == 0) = true from beq_iff_eq.mpr hm]
              exact List.mem_append_left _ (List.mem_append_left _ (by unfold consPrologue; simp [List.mem_flatten, optL, oEmpty, bEmpty]))⟩
  have hmem_c_it : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (k : Nat),
      128 ≤ t.1 → t.1 < 384 → k < n - 1 → k % 2 = (if isOdd then 0 else 1) →
      let wg := if t.1 < 256 then 1 else 2
      (.waitParity o (((k + 1) % 4) / 2), ((k + 1) / 2 : ℤ), lBase k + wgOff wg + 10) ∈ threadProg n t.1 ∧
      (.contrib (warpObjId (t.1 / 32) 2) 1, ((20 * k + 28 : Nat) : ℤ), lBase k + wgOff wg + 470 - 2) ∈ threadProg n t.1 ∧
      (.waitRound (warpObjId (t.1 / 32) 2), ((20 * k + 28 : Nat) : ℤ), lBase k + wgOff wg + 470 + 2) ∈ threadProg n t.1 ∧
      (t.1 % 32 = 0 → (.contrib oEmpty 1, ((k + 1) / 2 : ℤ), lBase k + wgOff wg + 490) ∈ threadProg n t.1) := by
    intro t k h1 h2 hkn hkmod wg
    have hit : ∀ w isLead,
        (.waitParity o (((k + 1) % 4) / 2), ((k + 1) / 2 : ℤ), lBase k + wgOff wg + 10) ∈ consIter w wg isLead k ∧
        (.contrib (warpObjId w 2) 1, ((20 * k + 28 : Nat) : ℤ), lBase k + wgOff wg + 470 - 2) ∈ consIter w wg isLead k ∧
        (.waitRound (warpObjId w 2), ((20 * k + 28 : Nat) : ℤ), lBase k + wgOff wg + 470 + 2) ∈ consIter w wg isLead k := fun w isLead => by
      cases isOdd
      · have hko : ¬(k % 2 = 0) := by simp at hkmod; omega
        refine ⟨?_, ?_, ?_⟩ <;> (unfold consIter; simp [List.mem_flatten, symPair, o, b, hko])
      · have hke : k % 2 = 0 := by simpa using hkmod
        refine ⟨?_, ?_, ?_⟩ <;> (unfold consIter; simp [List.mem_flatten, symPair, o, b, hke])
    have hitL : ∀ w, (.contrib oEmpty 1, ((k + 1) / 2 : ℤ), lBase k + wgOff wg + 490) ∈ consIter w wg true k := fun w => by
      cases isOdd
      · have hko : ¬(k % 2 = 0) := by simp at hkmod; omega
        unfold consIter; simp [List.mem_flatten, optL, oEmpty, bEmpty, hko]
      · have hke : k % 2 = 0 := by simpa using hkmod
        unfold consIter; simp [List.mem_flatten, optL, oEmpty, bEmpty, hke]
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega, h2, ↓reduceIte]
    refine ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit _ _).1⟩)),
            List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit _ _).2.1⟩)),
            List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, (hit _ _).2.2⟩)),
            fun hm => by
              rw [show (t.1 % 32 == 0) = true from beq_iff_eq.mpr hm]
              exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, hitL _⟩))⟩
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (t.1 = 0 ∧ isOdd = false ∧ p = (.contrib o 1, 0, 1030)) ∨
      (t.1 = 0 ∧ ∃ k < n - 1, k % 2 = (if isOdd then 0 else 1) ∧ p = (.contrib o 1, ((k + 1) / 2 : ℤ), lBase k + 30)) ∨
      (isOdd = false ∧ ∃ j < 2, t.1 = 384 + j ∧ p = (.contrib o 16384, 0, 1056 + 30 * j)) ∨
      (∃ k < n - 1, k % 2 = (if isOdd then 0 else 1) ∧ ∃ j < 2,
        t.1 = 384 + (4 + 4 * k + j) ∧ p = (.contrib o 16384, ((k + 1) / 2 : ℤ), lBase k + 56 + 30 * j)) ∨
      (128 ≤ t.1 ∧ t.1 < 384 ∧ isOdd = false ∧ p = (.waitParity o 0, 0, 1220)) ∨
      (128 ≤ t.1 ∧ t.1 < 384 ∧ ∃ k < n - 1, k % 2 = (if isOdd then 0 else 1) ∧
        p = (.waitParity o (((k + 1) % 4) / 2), ((k + 1) / 2 : ℤ), lBase k + wgOff (if t.1 < 256 then 1 else 2) + 10)) := by
    intro t p hp hobj
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · cases isOdd
          · exact Or.inl ⟨h0, rfl, rfl⟩
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases prodIter_mem hkn hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · cases isOdd
          · by_cases hke : k % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
            · exact Or.inr (Or.inl ⟨h0, k, hkn, by simp only [Bool.false_eq_true, ↓reduceIte]; omega, by simp [o, b, hke]⟩)
          · by_cases hke : k % 2 = 0
            · exact Or.inr (Or.inl ⟨h0, k, hkn, by simpa using hke, by simp [o, b, hke]⟩)
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · exfalso; have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho
        cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
        · rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · cases hf
        · cases hf
        · cases hf
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        rcases prodIter_mem (List.mem_range.mp hk) hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
        · dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · cases hf
        · cases hf
        · cases hf
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho
        cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte]; omega)) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases consPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | hs | hs | ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId, barObjId] at hobj
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · cases isOdd
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h384, rfl, rfl⟩))))
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases consIter_mem hkn hpk with rfl | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | (rfl | rfl)
        · cases isOdd
          · by_cases hke : k % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h384, k, hkn, by simp only [Bool.false_eq_true, ↓reduceIte]; omega, by simp [o, b, hke]⟩))))
          · by_cases hke : k % 2 = 0
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h384, k, hkn, by simpa using hke, by simp [o, b, hke]⟩))))
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId, barObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId, barObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · exfalso; have ho := consEpilogue_obj hn1 hep; rw [hobj] at ho
        cases isOdd <;> (simp only [o, b, mbarObjId, barObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
    · set c := t.1 - 384
      have hc_lt : c < numCopies n := by have ht : t.1 < 384 + numCopies n := (by rw [← hT]; exact t.2); omega
      unfold copyProg at hp
      by_cases h2 : c < 2
      · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · cases isOdd
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, c, h2, by omega, rfl⟩))
          · exfalso; simp [objOfAct, o, b, mbarObjId] at hobj
      · by_cases h4 : c < 4
        · exfalso; simp only [h2, h4, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · by_cases h4n : c < 4 * n
          · set k := (c - 4) / 4
            set j := (c - 4) % 4
            have hkn : k < n - 1 := by omega
            by_cases hj : j < 2
            · simp only [h2, h4, h4n, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
              · cases isOdd
                · by_cases hke : k % 2 = 0
                  · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hkn, by simp only [Bool.false_eq_true, ↓reduceIte]; omega, j, hj, by omega, by simp [o, b, hke]⟩)))
                · by_cases hke : k % 2 = 0
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hkn, by simpa using hke, j, hj, by omega, by simp [o, b, hke]⟩)))
                  · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
            · exfalso; simp only [h2, h4, h4n, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
              · dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
          · exfalso; simp only [h2, h4, h4n, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
            · dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; decide, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      rcases honly e.1 p (List.mem_of_getElem? hget) hobj with
        ⟨_, hiso, hp⟩ | ⟨_, k, hkn, hkmod, hp⟩ | ⟨hiso, _, _, _, hp⟩ | ⟨k, hkn, hkmod, _, _, _, hp⟩ | ⟨_, _, _, hp⟩ | ⟨_, _, _, _, _, hp⟩
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; subst hiso; dsimp [ph]; omega
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]
        cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega)
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 16384 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; subst hiso; dsimp [ph]; omega
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 16384 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]
        cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega)
      · rw [hp] at hact; cases hact
      · rw [hp] at hact; cases hact
    · rw [hph] at hJ
      by_cases hpro : isOdd = false ∧ J = 0
      · obtain ⟨hiso, rfl⟩ := hpro
        have hc2 : 384 + 1 < summary.numSyncThreads L cid M₀ cuts := by rw [hT]; unfold numCopies; omega
        let f0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
        let f1 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + 0, by omega⟩
        let f2 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + 1, by omega⟩
        let S0 : Finset (Fin (summary.numSyncThreads L cid M₀ cuts)) := {f0, f1, f2}
        let amt0 : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat := fun t => if t.1 = 0 then 1 else 16384
        let rk0 : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat := fun t => if t.1 = 0 then 1030 else 1056 + 30 * (t.1 - 384)
        have hmp := hmem_pro0 hiso
        rw [sum_contrib_eq hn1 hths S0 amt0 rk0
          (fun t ht => by
            simp only [S0, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact hmp.1
            · simpa [amt0, rk0, f1] using hmp.2 0 (by decide)
            · simpa [amt0, rk0, f2] using hmp.2 1 (by decide))
          (fun t p hp ⟨a, ha⟩ hnum => by
            rcases honly t p hp (by rw [ha]; rfl) with
              ⟨ht0, _, hpeq⟩ | ⟨_, k, _, hkmod, hpeq⟩ | ⟨_, j, hj, hteq, hpeq⟩ | ⟨k, _, hkmod, _, _, _, hpeq⟩ | ⟨_, _, _, hpeq⟩ | ⟨_, _, _, _, _, hpeq⟩
            · rw [show t = f0 from Fin.ext ht0]; exact ⟨by simp [S0], by simpa [amt0, rk0, f0] using hpeq⟩
            · exfalso; rw [hpeq] at hnum; dsimp only at hnum; simp [hiso] at hkmod; omega
            · have hj01 : j = 0 ∨ j = 1 := by omega
              rcases hj01 with rfl | rfl
              · rw [show t = f1 from Fin.ext hteq]; exact ⟨by simp [S0], by simpa [amt0, rk0, f1] using hpeq⟩
              · rw [show t = f2 from Fin.ext hteq]; exact ⟨by simp [S0], by simpa [amt0, rk0, f2] using hpeq⟩
            · exfalso; rw [hpeq] at hnum; dsimp only at hnum; simp [hiso] at hkmod; omega
            · rw [hpeq] at ha; cases ha
            · rw [hpeq] at ha; cases ha)]
        have hne01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
        have hne02 : f0 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f0, f2] at this; omega
        have hne12 : f1 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f1, f2] at this; omega
        rw [show (summary.syncModel L cid M₀ cuts).need o 0 = 32769 from hneed 0]
        simp only [S0, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          hne01, hne02, hne12, or_self, not_false_eq_true]
        dsimp only [amt0, f0, f1, f2]; norm_num
      · let k := if isOdd then 2 * J else 2 * J - 1
        have hkn : k < n - 1 := by cases isOdd <;> (dsimp only [ph, k] at hJ ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hJ hpro ⊢; simp at hpro; omega)
        have hkmod : k % 2 = (if isOdd then 0 else 1) := by cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte] at hpro ⊢; simp at hpro; omega)
        have hrF : (((k + 1) / 2 : ℤ)) = (J : ℤ) := by cases isOdd <;> (dsimp only [k]; simp only [Bool.false_eq_true, ↓reduceIte] at hpro ⊢; simp at hpro; omega)
        let baseC := 4 + 4 * k
        have hbc_lt : 384 + baseC + 1 < summary.numSyncThreads L cid M₀ cuts := by rw [hT]; unfold numCopies; dsimp [baseC]; omega
        let f0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
        let f1 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + (baseC + 0), by omega⟩
        let f2 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + (baseC + 1), by omega⟩
        let Sk : Finset (Fin (summary.numSyncThreads L cid M₀ cuts)) := {f0, f1, f2}
        let amtk : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat := fun t => if t.1 = 0 then 1 else 16384
        let rkk : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat := fun t => if t.1 = 0 then lBase k + 30 else lBase k + 56 + 30 * (t.1 - (384 + baseC))
        have hmit := hmem_it k hkn hkmod
        rw [sum_contrib_eq hn1 hths Sk amtk rkk
          (fun t ht => by
            simp only [Sk, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · dsimp only [amtk, rkk, f0]; simp only [↓reduceIte]; rw [← hrF]; exact hmit.2.1
            · simpa only [amtk, rkk, f1, show 384 + (baseC + 0) - (384 + baseC) = 0 by omega, show ¬(384 + (baseC + 0) = 0) by omega, ← hrF, ↓reduceIte] using (hmit.2.2 0 (by decide)).2.2
            · simpa only [amtk, rkk, f2, show 384 + (baseC + 1) - (384 + baseC) = 1 by omega, show ¬(384 + (baseC + 1) = 0) by omega, ← hrF, ↓reduceIte] using (hmit.2.2 1 (by decide)).2.2)
          (fun t p hp ⟨a, ha⟩ hnum => by
            rcases honly t p hp (by rw [ha]; rfl) with
              ⟨_, hiso, hpeq⟩ | ⟨ht0, k', _, hk'm, hpeq⟩ | ⟨hiso, _, _, _, hpeq⟩ | ⟨k', _, hk'm, j, hj, hteq, hpeq⟩ | ⟨_, _, _, hpeq⟩ | ⟨_, _, _, _, _, hpeq⟩
            · exfalso; rw [hpeq] at hnum; dsimp only at hnum; exact hpro ⟨hiso, by omega⟩
            · have hk_eq : k' = k := by
                rw [hpeq] at hnum; dsimp only at hnum; cases isOdd <;> (dsimp only [k] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hk'm hnum hpro ⊢; simp at hpro; omega)
              subst hk_eq; rw [show t = f0 from Fin.ext ht0]
              exact ⟨by simp [Sk], by dsimp only [amtk, rkk, f0]; simp only [↓reduceIte]; rw [← hrF]; exact hpeq⟩
            · exfalso; rw [hpeq] at hnum; dsimp only at hnum; exact hpro ⟨hiso, by omega⟩
            · have hk_eq : k' = k := by
                rw [hpeq] at hnum; dsimp only at hnum; cases isOdd <;> (dsimp only [k] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hk'm hnum hpro ⊢; simp at hpro; omega)
              subst hk_eq
              have hj01 : j = 0 ∨ j = 1 := by omega
              rcases hj01 with rfl | rfl
              · rw [show t = f1 from Fin.ext hteq]
                exact ⟨by simp [Sk], by simpa only [amtk, rkk, f1, show 384 + (baseC + 0) - (384 + baseC) = 0 by omega, show ¬(384 + (baseC + 0) = 0) by omega, ← hrF, ↓reduceIte] using hpeq⟩
              · rw [show t = f2 from Fin.ext hteq]
                exact ⟨by simp [Sk], by simpa only [amtk, rkk, f2, show 384 + (baseC + 1) - (384 + baseC) = 1 by omega, show ¬(384 + (baseC + 1) = 0) by omega, ← hrF, ↓reduceIte] using hpeq⟩
            · rw [hpeq] at ha; cases ha
            · rw [hpeq] at ha; cases ha)]
        have hne01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
        have hne02 : f0 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f0, f2] at this; omega
        have hne12 : f1 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f1, f2] at this; omega
        rw [show (summary.syncModel L cid M₀ cuts).need o J = 32769 from hneed J]
        simp only [Sk, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          hne01, hne02, hne12, or_self, not_false_eq_true]
        dsimp only [amtk, f0, f1, f2]
        simp only [show 384 + (baseC + 0) ≠ 0 by omega, show 384 + (baseC + 1) ≠ 0 by omega, ↓reduceIte]
        decide
    · rw [Finset.sum_eq_zero]
      · rw [hneed]; decide
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths hc
        rcases honly e.1 p (List.mem_of_getElem? hget) hobj with
          ⟨_, hiso, hp⟩ | ⟨_, k, hkn, hkmod, hp⟩ | ⟨hiso, _, _, _, hp⟩ | ⟨k, hkn, hkmod, _, _, _, hp⟩ | ⟨_, _, _, hp⟩ | ⟨_, _, _, _, _, hp⟩
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; subst hiso; dsimp [ph] at hnum; omega
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; cases isOdd <;> (dsimp only [ph] at hnum; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod hnum; omega)
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; subst hiso; dsimp [ph] at hnum; omega
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; cases isOdd <;> (dsimp only [ph] at hnum; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod hnum; omega)
        · rw [hp] at hact; cases hact
        · rw [hp] at hact; cases hact
  · intro e hw
    obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_wait hths hw
    rcases honly e.1 p (List.mem_of_getElem? hget) hobj with
      ⟨_, hiso, hp⟩ | ⟨_, k, hkn, hkmod, hp⟩ | ⟨hiso, _, _, _, hp⟩ | ⟨k, hkn, hkmod, _, _, _, hp⟩ | ⟨_, _, hiso, hp⟩ | ⟨_, _, k, hkn, hkmod, hp⟩
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; subst hiso; dsimp [ph]; omega
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega)
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; subst hiso; dsimp [ph]; omega
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega)
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; subst hiso; dsimp [ph]; omega
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega)
  · rintro x ⟨ty, jy⟩ hx hy hxy
    try dsimp only [P] at hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    have hJx : ∃ Jx < ph, (summary.syncPlan L cid M₀ cuts).num x = (Jx : ℤ) := by
      rcases honly x.1 px (List.mem_of_getElem? hgx) hobx with
        ⟨_, hiso, hp⟩ | ⟨_, k, hkn, hkmod, hp⟩ | ⟨hiso, _, _, _, hp⟩ | ⟨k, hkn, hkmod, _, _, _, hp⟩ | ⟨_, _, _, hp⟩ | ⟨_, _, _, _, _, hp⟩
      · exact ⟨0, by subst hiso; dsimp [ph]; omega, by rw [hnx, hp]; rfl⟩
      · exact ⟨(k + 1) / 2, by cases isOdd <;> (dsimp only [ph]; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega), by rw [hnx, hp]; dsimp only; omega⟩
      · exact ⟨0, by subst hiso; dsimp [ph]; omega, by rw [hnx, hp]; rfl⟩
      · exact ⟨(k + 1) / 2, by cases isOdd <;> (dsimp only [ph]; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega), by rw [hnx, hp]; dsimp only; omega⟩
      · rw [hp] at hax; cases hax
      · rw [hp] at hax; cases hax
    obtain ⟨Jx, hJx, hJxeq⟩ := hJx
    let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
    let t128 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨128, by omega⟩
    have hX_to_t0w : ∀ (ky : Nat) (hky : ky < n - 1) (hkym : ky % 2 = (if isOdd then 0 else 1))
        (hJx_eq : (if isOdd then (ky / 2 : ℤ) - 1 else (ky / 2 : ℤ)) = (Jx : ℤ)),
        ∃ iw0, (threadProg n 0)[iw0]? = some (.waitParity oEmpty (if ((ky + 1) % 4) / 2 = 0 then 1 else 0), (Jx : ℤ), lBase ky + 10) ∧
          M.Before P x (t0, iw0) := fun ky hky hkym hJx_eq => by
      have hpit := hmem_it ky hky hkym
      obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp hpit.1
      rw [hJx_eq] at hiw0
      obtain ⟨_, hww0, hnw0⟩ := waitParity_of_getElem? (t := t0) hths hiw0
      refine ⟨iw0, hiw0, ?_⟩
      by_cases hxpro : isOdd = false ∧ Jx = 0
      · obtain ⟨hiso, rfl⟩ := hxpro
        have hmc := hmem_c_pro t128 (by dsimp [t128]; omega) (by dsimp [t128]; omega) hiso
        obtain ⟨iwc, hiwc⟩ := List.mem_iff_getElem?.mp hmc.1
        obtain ⟨icc, hicc⟩ := List.mem_iff_getElem?.mp (hmc.2.2.2 (by dsimp [t128]))
        obtain ⟨_, hwwc, hnwc⟩ := waitParity_of_getElem? hths hiwc
        obtain ⟨hcc, _, hncc⟩ := contrib_of_getElem? hths hicc
        exact SyncModel.before_trans
          (SyncModel.before_of_edge (.phase hx hwwc (by rw [hJxeq, hnwc]; rfl)))
          (SyncModel.before_trans
            (before_of_rank_lt hn1 hths hiwc hicc (by dsimp only; omega))
            (SyncModel.before_of_edge (.phase hcc hww0 (by rw [hncc, hnw0]; rfl))))
      · let kx := if isOdd then 2 * Jx else 2 * Jx - 1
        have hkx : kx < n - 1 := by cases isOdd <;> (dsimp only [ph, kx] at hJx ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hJx hxpro ⊢; simp at hxpro; omega)
        have hkxm : kx % 2 = (if isOdd then 0 else 1) := by cases isOdd <;> (dsimp only [kx]; simp only [Bool.false_eq_true, ↓reduceIte] at hxpro ⊢; simp at hxpro; omega)
        have hmc := hmem_c_it t128 kx (by dsimp [t128]; omega) (by dsimp [t128]; omega) hkx hkxm
        obtain ⟨iwc, hiwc⟩ := List.mem_iff_getElem?.mp hmc.1
        obtain ⟨icc, hicc⟩ := List.mem_iff_getElem?.mp (hmc.2.2.2 (by dsimp [t128]))
        obtain ⟨_, hwwc, hnwc⟩ := waitParity_of_getElem? hths hiwc
        obtain ⟨hcc, _, hncc⟩ := contrib_of_getElem? hths hicc
        have hkxJ : ((kx + 1) / 2 : ℤ) = (Jx : ℤ) := by cases isOdd <;> (dsimp only [kx]; simp only [Bool.false_eq_true, ↓reduceIte] at hxpro ⊢; simp at hxpro; omega)
        exact SyncModel.before_trans
          (SyncModel.before_of_edge (.phase hx hwwc (by rw [hJxeq, hnwc, hkxJ])))
          (SyncModel.before_trans
            (before_of_rank_lt hn1 hths hiwc hicc (by dsimp only; omega))
            (SyncModel.before_of_edge (.phase hcc hww0 (by rw [hncc, hnw0, hkxJ]))))
    rcases honly ty py (List.mem_of_getElem? hgy) hoby with
      ⟨_, _, hpy⟩ | ⟨hty0, ky, hky, hkym, hpy⟩ | ⟨_, _, _, _, hpy⟩ | ⟨ky, hky, hkym, j, hj, hty, hpy⟩ | ⟨_, _, _, hpy⟩ | ⟨_, _, _, _, _, hpy⟩
    · rw [hpy] at hny; dsimp only at hny; omega
    · have hJx_eq : (if isOdd then (ky / 2 : ℤ) - 1 else (ky / 2 : ℤ)) = (Jx : ℤ) := by
        rw [hpy] at hny; dsimp only at hny; cases isOdd <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hkym ⊢; omega)
      obtain ⟨iw0, hiw0, hbf⟩ := hX_to_t0w ky hky hkym hJx_eq
      have hty_eq : t0 = ty := Fin.ext hty0.symm
      rw [hty_eq] at hbf
      exact SyncModel.before_trans hbf (before_of_rank_lt hn1 hths (by rw [hty0]; exact hiw0) hgy (by rw [hpy]; dsimp only; omega))
    · rw [hpy] at hny; dsimp only at hny; omega
    · have hJx_eq : (if isOdd then (ky / 2 : ℤ) - 1 else (ky / 2 : ℤ)) = (Jx : ℤ) := by
        rw [hpy] at hny; dsimp only at hny; cases isOdd <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hkym ⊢; omega)
      obtain ⟨iw0, hiw0, hbf⟩ := hX_to_t0w ky hky hkym hJx_eq
      have hmit := (hmem_it ky hky hkym).2.2 j hj
      obtain ⟨icp0, hicp0⟩ := List.mem_iff_getElem?.mp hmit.1
      obtain ⟨iwcp, hiwcp⟩ := List.mem_iff_getElem?.mp (by have h := hmit.2.1; rwa [← hty] at h)
      obtain ⟨hcp0, _, hncp0⟩ := contrib_of_getElem? (t := t0) hths hicp0
      obtain ⟨_, hwwcp, hnwcp⟩ := waitParity_of_getElem? hths hiwcp
      exact SyncModel.before_trans hbf
        (SyncModel.before_trans
          (before_of_rank_lt hn1 hths hiw0 hicp0 (by dsimp only; omega))
          (SyncModel.before_trans
            (SyncModel.before_of_edge (.phase hcp0 hwwcp (by rw [hncp0, hnwcp])))
            (before_of_rank_lt hn1 hths hiwcp hgy (by rw [hpy]; dsimp only; omega))))
    · rw [hpy] at hay; cases hay
    · rw [hpy] at hay; cases hay
  · rintro ⟨tw, iw⟩ hw hlt
    try dsimp only [P] at hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
    rcases honly tw pw (List.mem_of_getElem? hgw) hobw with
      ⟨_, _, hpw⟩ | ⟨_, _, _, _, hpw⟩ | ⟨_, _, _, _, hpw⟩ | ⟨_, _, _, _, _, _, hpw⟩ | ⟨h1, h2, hiso, hpw⟩ | ⟨h1, h2, k, hkn, hkmod, hpw⟩
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · have h1lt : 1 < ph := by rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt; omega
      have h1kn : 1 < n - 1 := by subst hiso; dsimp [ph] at h1lt; omega
      let tl : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨(tw.1 / 32) * 32, by omega⟩
      have hdiv_eq : tl.1 / 32 = tw.1 / 32 := by dsimp [tl]; omega
      have hmc_w := hmem_c_pro tw h1 h2 hiso
      have hmc_l := hmem_c_pro tl (by dsimp [tl]; omega) (by dsimp [tl]; omega) hiso
      have hmit := hmem_it 1 h1kn (by subst hiso; decide)
      obtain ⟨icw, hicw⟩ := List.mem_iff_getElem?.mp hmc_w.2.1
      obtain ⟨iwwl, hiwwl⟩ := List.mem_iff_getElem?.mp (by rw [hdiv_eq] at hmc_l; exact hmc_l.2.2.1)
      obtain ⟨icl, hicl⟩ := List.mem_iff_getElem?.mp (hmc_l.2.2.2 (by dsimp [tl]; omega))
      obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp hmit.1
      obtain ⟨ic0, hic0⟩ := List.mem_iff_getElem?.mp hmit.2.1
      obtain ⟨hcw, _, hncw⟩ := contrib_of_getElem? hths hicw
      obtain ⟨hwwl, hnwwl⟩ := waitRound_of_getElem? hths hiwwl
      obtain ⟨hcl, _, hncl⟩ := contrib_of_getElem? hths hicl
      obtain ⟨_, hww0, hnw0⟩ := waitParity_of_getElem? (t := t0) hths hiw0
      obtain ⟨hc0, _, hnc0⟩ := contrib_of_getElem? (t := t0) hths hic0
      refine ⟨(t0, ic0), hc0, by rw [hnc0, hnw, hpw]; dsimp only; omega, ?_⟩
      have e1 : M.Before P (tw, iw) (tw, icw) := before_of_rank_lt hn1 hths hgw hicw (by rw [hpw]; dsimp only; omega)
      have e2 : M.Before P (tw, icw) (tl, iwwl) := SyncModel.before_of_edge (.phase hcw hwwl (by rw [hncw, hnwwl]))
      have e3 : M.Before P (tl, iwwl) (tl, icl) := before_of_rank_lt hn1 hths hiwwl hicl (by dsimp only; omega)
      have e4 : M.Before P (tl, icl) (t0, iw0) := SyncModel.before_of_edge (.phase hcl hww0 (by rw [hncl, hnw0]; subst hiso; decide))
      have e5 : M.Before P (t0, iw0) (t0, ic0) := before_of_rank_lt hn1 hths hiw0 hic0 (by dsimp only; omega)
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 (SyncModel.before_trans e4 e5)))
    · have hk2n : k + 2 < n - 1 := by
        rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt
        cases isOdd <;> (dsimp only [ph] at hlt; simp only [Bool.false_eq_true, ↓reduceIte] at hkmod hlt; omega)
      have hk2m : (k + 2) % 2 = (if isOdd then 0 else 1) := by cases isOdd <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega)
      let tl : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨(tw.1 / 32) * 32, by omega⟩
      have hdiv_eq : tl.1 / 32 = tw.1 / 32 := by dsimp [tl]; omega
      have hmc_w := hmem_c_it tw k h1 h2 hkn hkmod
      have hmc_l := hmem_c_it tl k (by dsimp [tl]; omega) (by dsimp [tl]; omega) hkn hkmod
      have hmit := hmem_it (k + 2) hk2n hk2m
      obtain ⟨icw, hicw⟩ := List.mem_iff_getElem?.mp hmc_w.2.1
      obtain ⟨iwwl, hiwwl⟩ := List.mem_iff_getElem?.mp (by rw [hdiv_eq] at hmc_l; exact hmc_l.2.2.1)
      obtain ⟨icl, hicl⟩ := List.mem_iff_getElem?.mp (hmc_l.2.2.2 (by dsimp [tl]; omega))
      obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp hmit.1
      obtain ⟨ic0, hic0⟩ := List.mem_iff_getElem?.mp hmit.2.1
      obtain ⟨hcw, _, hncw⟩ := contrib_of_getElem? hths hicw
      obtain ⟨hwwl, hnwwl⟩ := waitRound_of_getElem? hths hiwwl
      obtain ⟨hcl, _, hncl⟩ := contrib_of_getElem? hths hicl
      obtain ⟨_, hww0, hnw0⟩ := waitParity_of_getElem? (t := t0) hths hiw0
      obtain ⟨hc0, _, hnc0⟩ := contrib_of_getElem? (t := t0) hths hic0
      refine ⟨(t0, ic0), hc0, by rw [hnc0, hnw, hpw]; dsimp only; omega, ?_⟩
      have e1 : M.Before P (tw, iw) (tw, icw) := before_of_rank_lt hn1 hths hgw hicw (by rw [hpw]; dsimp only; omega)
      have e2 : M.Before P (tw, icw) (tl, iwwl) := SyncModel.before_of_edge (.phase hcw hwwl (by rw [hncw, hnwwl]))
      have e3 : M.Before P (tl, iwwl) (tl, icl) := before_of_rank_lt hn1 hths hiwwl hicl (by dsimp only; omega)
      have e4 : M.Before P (tl, icl) (t0, iw0) := SyncModel.before_of_edge (.phase hcl hww0 (by
        rw [hncl, hnw0]; cases isOdd <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hkmod ⊢; omega)))
      have e5 : M.Before P (t0, iw0) (t0, ic0) := before_of_rank_lt hn1 hths hiw0 hic0 (by dsimp only; omega)
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 (SyncModel.before_trans e4 e5)))

private theorem objCond_mbarV_empty {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (ho : OuterVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    (isOdd : Bool) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    let b := if isOdd then 72 else 64
    M.ExactAt P (mbarObjId b) ∧ M.EnoughAt P (mbarObjId b) ∧
    M.NoEarlyArrivalAt P (mbarObjId b) ∧ M.NoLappingAt P (mbarObjId b) := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let b := if isOdd then 72 else 64
  let bFull := if isOdd then 56 else 48
  let o := mbarObjId b
  let oFull := mbarObjId bFull
  let ph : Nat := if isOdd then n / 2 else (n + 1) / 2
  have hn1 := ho.hn1
  have hT : 384 ≤ summary.numSyncThreads L cid M₀ cuts := by
    change 384 ≤ (summary.allEvaluatedThreads L cid M₀ cuts).size; omega
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := o, need := .const 8,
             phases := if isOdd then SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t132) (t118)
                       else SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t131) (t116),
             symmetric := false } := by
    cases isOdd <;> rfl
  have hm2 : o % 5 ≠ 2 := by cases isOdd <;> decide
  have hm3 : o % 5 ≠ 3 := by cases isOdd <;> decide
  have hneed : ∀ J, M.need o J = 8 := fun J => by
    rw [syncModel_need_of_find? hm2 hm3 hfind]; cases isOdd <;> rfl
  have hph : P.phases o = ph := by
    rw [syncPlan_phases_of_find? hm2 hm3 hfind]
    cases isOdd
    · dsimp only [ph]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hadd := evalInt_zadd ho.ht131 ho.ht116
      rw [hadd]; dsimp only [Option.getD]; split_ifs <;> omega
    · dsimp only [ph]; simp only [↓reduceIte]
      have hadd := evalInt_zadd ho.ht132 ho.ht118
      rw [hadd]; dsimp only [Option.getD]; split_ifs <;> omega
  let cRk : Nat → Nat → Nat := fun t J =>
    let q := if isOdd then 2 * J + 1 else 2 * J
    if q < n - 1 then lBase q + wgOff (if t < 256 then 1 else 2) + 640
    else eBase n + 470
  let cFullRk : Nat → Nat → Nat := fun t J =>
    let q := if isOdd then 2 * J + 1 else 2 * J
    if q < n - 1 then lBase q + wgOff (if t < 256 then 1 else 2) + 240
    else eBase n + 230
  have hmem_c : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (J : Nat),
      128 ≤ t.1 → t.1 < 384 → t.1 % 32 = 0 → J < ph →
      (.contrib o 1, (J : ℤ), cRk t.1 J) ∈ threadProg n t.1 ∧
      (.waitParity oFull (J % 2), (J : ℤ), cFullRk t.1 J) ∈ threadProg n t.1 := by
    intro t J h1 h2 hmod hJ
    have hbm : (t.1 % 32 == 0) = true := beq_iff_eq.mpr hmod
    let q := if isOdd then 2 * J + 1 else 2 * J
    have hqn : q < n := by cases isOdd <;> (dsimp only [ph, q] at hJ ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hJ ⊢; omega)
    have hqmod : q % 2 = (if isOdd then 1 else 0) := by cases isOdd <;> (dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have hq2 : (q / 2 : ℤ) = (J : ℤ) := by cases isOdd <;> (dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have hq4 : (q % 4) / 2 = J % 2 := by cases isOdd <;> (dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega, h2, hbm, ↓reduceIte]
    by_cases hql : q < n - 1
    · have hit : ∀ w wg, (.contrib o 1, (J : ℤ), lBase q + wgOff wg + 640) ∈ consIter w wg true q ∧
          (.waitParity oFull (J % 2), (J : ℤ), lBase q + wgOff wg + 240) ∈ consIter w wg true q := fun w wg => by
        cases isOdd
        · have hqe : q % 2 = 0 := by simpa using hqmod
          constructor <;> (unfold consIter; simp [List.mem_flatten, optL, o, oFull, b, bFull, hqe, hq2, hq4])
        · have hqo : ¬(q % 2 = 0) := by simp at hqmod; omega
          constructor <;> (unfold consIter; simp [List.mem_flatten, optL, o, oFull, b, bFull, hqo, hq2, hq4])
      refine ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, ?_⟩)),
              List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, ?_⟩))⟩
      · dsimp only [cRk]; rw [ite_eq_left_iff.mpr (fun h => absurd hql h)]; exact (hit _ _).1
      · dsimp only [cFullRk]; rw [ite_eq_left_iff.mpr (fun h => absurd hql h)]; exact (hit _ _).2
    · have hqeq : q = n - 1 := by omega
      have hep : ∀ w wg isW4, (.contrib o 1, (J : ℤ), eBase n + 470) ∈ consEpilogue w wg true isW4 n ∧
          (.waitParity oFull (J % 2), (J : ℤ), eBase n + 230) ∈ consEpilogue w wg true isW4 n := fun w wg isW4 => by
        cases isOdd
        · have hne : (n - 1) % 2 = 0 := by rw [← hqeq]; simpa using hqmod
          have hn2 : ((n - 1) / 2 : ℤ) = (J : ℤ) := by omega
          have hn4 : ((n - 1) % 4) / 2 = J % 2 := by rw [← hqeq]; exact hq4
          constructor <;> (unfold consEpilogue; simp [List.mem_flatten, optL, o, oFull, b, bFull, hne, hn2, hn4])
        · have hno : ¬((n - 1) % 2 = 0) := by rw [← hqeq]; simp at hqmod; omega
          have hn2 : ((n - 1) / 2 : ℤ) = (J : ℤ) := by omega
          have hn4 : ((n - 1) % 4) / 2 = J % 2 := by rw [← hqeq]; exact hq4
          constructor <;> (unfold consEpilogue; simp [List.mem_flatten, optL, o, oFull, b, bFull, hno, hn2, hn4])
      refine ⟨List.mem_append_right _ ?_, List.mem_append_right _ ?_⟩
      · dsimp only [cRk]; rw [ite_eq_right_iff.mpr (fun h => absurd h hql)]; exact (hep _ _ _).1
      · dsimp only [cFullRk]; rw [ite_eq_right_iff.mpr (fun h => absurd h hql)]; exact (hep _ _ _).2
  let pWaitRk : Nat → Nat := fun q => if q < n - 1 then lBase q + 110 else eBase n + 10
  let pW1Mid : Nat → Nat := fun q => if q < n - 1 then lBase q + 120 else eBase n + 20
  let pW1Num : Nat → Nat := fun q => if q < n - 1 then 6 * q + 15 else 6 * (n - 1) + 12
  let pFullRk : Nat → Nat := fun q => if q < n - 1 then lBase q + 130 else eBase n + 30
  have hmem_p : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (q : Nat),
      t.1 < 32 → q < n → q % 2 = (if isOdd then 1 else 0) →
      (.waitParity o (if (q % 4) / 2 = 0 then 1 else 0), (q / 2 : ℤ) - 1, pWaitRk q) ∈ threadProg n t.1 ∧
      (.contrib (warpObjId 0 1) 1, (pW1Num q : ℤ), pW1Mid q - 2) ∈ threadProg n t.1 ∧
      (.waitRound (warpObjId 0 1), (pW1Num q : ℤ), pW1Mid q + 2) ∈ threadProg n t.1 ∧
      (t.1 = 0 → (.contrib oFull 1, (q / 2 : ℤ), pFullRk q) ∈ threadProg n t.1) := by
    intro t q ht hqn hqmod
    by_cases hql : q < n - 1
    · have hit : ∀ isLead,
          (.waitParity o (if (q % 4) / 2 = 0 then 1 else 0), (q / 2 : ℤ) - 1, lBase q + 110) ∈ prodIter isLead q ∧
          (.contrib (warpObjId 0 1) 1, ((6 * q + 15 : Nat) : ℤ), lBase q + 120 - 2) ∈ prodIter isLead q ∧
          (.waitRound (warpObjId 0 1), ((6 * q + 15 : Nat) : ℤ), lBase q + 120 + 2) ∈ prodIter isLead q := fun isLead => by
        cases isOdd
        · have hqe : q % 2 = 0 := by simpa using hqmod
          refine ⟨?_, ?_, ?_⟩ <;> (unfold prodIter; simp [List.mem_flatten, symPair, o, b, hqe])
        · have hqo : ¬(q % 2 = 0) := by simp at hqmod; omega
          refine ⟨?_, ?_, ?_⟩ <;> (unfold prodIter; simp [List.mem_flatten, symPair, o, b, hqo])
      have hit0 : (.contrib oFull 1, (q / 2 : ℤ), lBase q + 130) ∈ prodIter true q := by
        cases isOdd
        · have hqe : q % 2 = 0 := by simpa using hqmod
          unfold prodIter; simp [List.mem_flatten, optL, oFull, bFull, hqe]
        · have hqo : ¬(q % 2 = 0) := by simp at hqmod; omega
          unfold prodIter; simp [List.mem_flatten, optL, oFull, bFull, hqo]
      unfold threadProg
      simp only [pWaitRk, pW1Mid, pW1Num, pFullRk, hql, ↓reduceIte]
      by_cases h0 : t.1 = 0
      · simp only [h0, ↓reduceIte]
        exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, (hit true).1⟩)),
               List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, (hit true).2.1⟩)),
               List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, (hit true).2.2⟩)),
               fun _ => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, hit0⟩))⟩
      · simp only [h0, ht, ↓reduceIte]
        exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, (hit false).1⟩)),
               List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, (hit false).2.1⟩)),
               List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, (hit false).2.2⟩)),
               False.elim⟩
    · have hqeq : q = n - 1 := by omega
      subst hqeq
      have hep : ∀ isLead,
          (.waitParity o (if ((n - 1) % 4) / 2 = 0 then 1 else 0), ((n - 1) / 2 : ℤ) - 1, eBase n + 10) ∈ prodEpilogue isLead n ∧
          (.contrib (warpObjId 0 1) 1, ((6 * (n - 1) + 12 : Nat) : ℤ), eBase n + 20 - 2) ∈ prodEpilogue isLead n ∧
          (.waitRound (warpObjId 0 1), ((6 * (n - 1) + 12 : Nat) : ℤ), eBase n + 20 + 2) ∈ prodEpilogue isLead n := fun isLead => by
        cases isOdd
        · have hqe : (n - 1) % 2 = 0 := by simpa using hqmod
          refine ⟨?_, ?_, ?_⟩ <;> (unfold prodEpilogue; simp [List.mem_flatten, symPair, o, b, hqe])
        · have hqo : ¬((n - 1) % 2 = 0) := by simp at hqmod; omega
          refine ⟨?_, ?_, ?_⟩ <;> (unfold prodEpilogue; simp [List.mem_flatten, symPair, o, b, hqo])
      have hep0 : (.contrib oFull 1, ((n - 1) / 2 : ℤ), eBase n + 30) ∈ prodEpilogue true n := by
        cases isOdd
        · have hqe : (n - 1) % 2 = 0 := by simpa using hqmod
          unfold prodEpilogue; simp [List.mem_flatten, optL, oFull, bFull, hqe]
        · have hqo : ¬((n - 1) % 2 = 0) := by simp at hqmod; omega
          unfold prodEpilogue; simp [List.mem_flatten, optL, oFull, bFull, hqo]
      have hn1z : ((((n - 1 : Nat) : ℤ) / 2)) = ((n - 1) / 2 : ℤ) := by omega
      unfold threadProg
      simp only [pWaitRk, pW1Mid, pW1Num, pFullRk, hql, ↓reduceIte, hn1z]
      by_cases h0 : t.1 = 0
      · simp only [h0, ↓reduceIte]
        exact ⟨List.mem_append_right _ (hep true).1, List.mem_append_right _ (hep true).2.1,
               List.mem_append_right _ (hep true).2.2, fun _ => List.mem_append_right _ hep0⟩
      · simp only [h0, ht, ↓reduceIte]
        exact ⟨List.mem_append_right _ (hep false).1, List.mem_append_right _ (hep false).2.1,
               List.mem_append_right _ (hep false).2.2, False.elim⟩
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (t.1 < 32 ∧ ∃ q < n, q % 2 = (if isOdd then 1 else 0) ∧
        p = (.waitParity o (if (q % 4) / 2 = 0 then 1 else 0), (q / 2 : ℤ) - 1, pWaitRk q)) ∨
      (t.1 < 32 ∧ p.1 = .waitParity o (if n = 1 then 1 else ((n - 2) % 4) / 2) ∧
        p.2.1 = (if n = 1 then -1 else ((n - 2) / 2 : ℤ)) ∧ n % 2 = (if isOdd then 1 else 0)) ∨
      (t.1 < 32 ∧ p.1 = .waitParity o (((n - 1) % 4) / 2) ∧
        p.2.1 = ((n - 1) / 2 : ℤ) ∧ (n - 1) % 2 = (if isOdd then 1 else 0)) ∨
      (128 ≤ t.1 ∧ t.1 < 384 ∧ t.1 % 32 = 0 ∧ ∃ J < ph, p = (.contrib o 1, (J : ℤ), cRk t.1 J)) := by
    intro t p hp hobj
    have hprod_only : ∀ isLead, p ∈ prodProg isLead n → t.1 < 32 →
        (t.1 < 32 ∧ ∃ q < n, q % 2 = (if isOdd then 1 else 0) ∧
          p = (.waitParity o (if (q % 4) / 2 = 0 then 1 else 0), (q / 2 : ℤ) - 1, pWaitRk q)) ∨
        (t.1 < 32 ∧ p.1 = .waitParity o (if n = 1 then 1 else ((n - 2) % 4) / 2) ∧
          p.2.1 = (if n = 1 then -1 else ((n - 2) / 2 : ℤ)) ∧ n % 2 = (if isOdd then 1 else 0)) ∨
        (t.1 < 32 ∧ p.1 = .waitParity o (((n - 1) % 4) / 2) ∧
          p.2.1 = ((n - 1) / 2 : ℤ) ∧ (n - 1) % 2 = (if isOdd then 1 else 0)) := fun isLead hpp ht32 => by
      unfold prodProg at hpp; simp only [List.mem_append] at hpp
      rcases hpp with (hpr | hlp) | hep
      · exfalso; have ho := prodPrologue_obj hpr; rw [hobj] at ho
        cases isOdd <;> (simp only [o, b, mbarObjId, barObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases prodIter_mem hkn hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · cases isOdd
          · by_cases hke : k % 2 = 0
            · exact Or.inl ⟨ht32, k, by omega, by simpa using hke, by simp [o, b, pWaitRk, hke, hkn]⟩
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
          · by_cases hke : k % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
            · exact Or.inl ⟨ht32, k, by omega, by simp only [↓reduceIte]; omega, by simp [o, b, pWaitRk, hke, hkn]⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · rcases prodEpilogue_mem hn1 hep with rfl | rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · cases isOdd
          · by_cases hne : (n - 1) % 2 = 0
            · exact Or.inl ⟨ht32, n - 1, by omega, by simpa using hne, by simp [o, b, pWaitRk, hne]; omega⟩
            · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
          · by_cases hne : (n - 1) % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
            · exact Or.inl ⟨ht32, n - 1, by omega, by simp only [↓reduceIte]; omega, by simp [o, b, pWaitRk, hne]; omega⟩
        · cases isOdd
          · by_cases hne : n % 2 = 0
            · exact Or.inr (Or.inl ⟨ht32, by simp [o, b, hne], rfl, by simpa using hne⟩)
            · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
          · by_cases hne : n % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
            · exact Or.inr (Or.inl ⟨ht32, by simp [o, b, hne], rfl, by simp only [↓reduceIte]; omega⟩)
        · cases isOdd
          · by_cases hne : (n - 1) % 2 = 0
            · exact Or.inr (Or.inr ⟨ht32, by simp [o, b, hne], rfl, by simpa using hne⟩)
            · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
          · by_cases hne : (n - 1) % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
            · exact Or.inr (Or.inr ⟨ht32, by simp [o, b, hne], rfl, by simp only [↓reduceIte]; omega⟩)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · rcases hprod_only true hp (by omega) with h1 | h2 | h3
      exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3))
    · rcases hprod_only false hp h32 with h1 | h2 | h3
      exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3))
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte]; omega)) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · exfalso; have ho := consPrologue_obj hpr; rw [hobj] at ho
        cases isOdd <;> (simp only [o, b, mbarObjId, barObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases consIter_mem hkn hpk with rfl | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨hl, rfl⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | (rfl | rfl)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId, barObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId, barObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · have hmod : t.1 % 32 = 0 := beq_iff_eq.mp hl
          cases isOdd
          · by_cases hke : k % 2 = 0
            · refine Or.inr (Or.inr (Or.inr ⟨by omega, h384, hmod, k / 2, by dsimp [ph]; omega, ?_⟩))
              simp only [cRk, Bool.false_eq_true, ↓reduceIte, show 2 * (k / 2) = k by omega, hkn, o, b, hke]
              exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
          · by_cases hke : k % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
            · refine Or.inr (Or.inr (Or.inr ⟨by omega, h384, hmod, k / 2, by dsimp [ph]; omega, ?_⟩))
              simp only [cRk, ↓reduceIte, show 2 * (k / 2) + 1 = k by omega, hkn, o, b, hke]
              exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · rcases consEpilogue_mem hn1 hep with ⟨_, rfl⟩ | rfl | ⟨hl, rfl⟩ | hs | rfl | ⟨_, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · have hmod : t.1 % 32 = 0 := beq_iff_eq.mp hl
          cases isOdd
          · by_cases hne : (n - 1) % 2 = 0
            · refine Or.inr (Or.inr (Or.inr ⟨by omega, h384, hmod, (n - 1) / 2, by dsimp [ph]; omega, ?_⟩))
              simp only [cRk, Bool.false_eq_true, ↓reduceIte, show 2 * ((n - 1) / 2) = n - 1 by omega,
                show ¬(n - 1 < n - 1) by omega, o, b, hne]
              exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
            · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
          · by_cases hne : (n - 1) % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
            · refine Or.inr (Or.inr (Or.inr ⟨by omega, h384, hmod, (n - 1) / 2, by dsimp [ph]; omega, ?_⟩))
              simp only [cRk, ↓reduceIte, show 2 * ((n - 1) / 2) + 1 = n - 1 by omega,
                show ¬(n - 1 < n - 1) by omega, o, b, hne]
              exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
    · exfalso; have ho := copyProg_obj hp; rw [hobj] at ho
      cases isOdd <;> (simp only [o, b, mbarObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; decide, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, _, _, hp⟩ | ⟨_, hwp, _, _⟩ | ⟨_, hwp, _, _⟩ | ⟨_, _, _, J, hJ, hp⟩
      · rw [hp] at hact; cases hact
      · rw [hwp] at hact; cases hact
      · rw [hwp] at hact; cases hact
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]; omega
    · rw [hph] at hJ
      rw [sum_contrib_eq hn1 hths finLeads (fun _ => 1) (fun t => cRk t.1 J)
        (fun t ht => by obtain ⟨h1, h2, hmod⟩ := mem_finLeads.mp ht; exact (hmem_c t J h1 h2 hmod hJ).1)
        (fun t p hp ⟨a, ha⟩ hnum => by
          rcases honly t p hp (by rw [ha]; rfl) with ⟨_, _, _, _, hpeq⟩ | ⟨_, hwp, _, _⟩ | ⟨_, hwp, _, _⟩ | ⟨h1, h2, hmod, J', _, hpeq⟩
          · rw [hpeq] at ha; cases ha
          · rw [hwp] at ha; cases ha
          · rw [hwp] at ha; cases ha
          · have hJJ : J' = J := by rw [hpeq] at hnum; dsimp only at hnum; omega
            subst hJJ; exact ⟨mem_finLeads.mpr ⟨h1, h2, hmod⟩, hpeq⟩)]
      rw [Finset.sum_const, smul_eq_mul, mul_one, card_finLeads hT, hneed J]
    · rw [Finset.sum_eq_zero]
      · rw [hneed]; decide
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths hc
        rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, _, _, _, hp⟩ | ⟨_, hwp, _, _⟩ | ⟨_, hwp, _, _⟩ | ⟨_, _, _, J, hJ, hp⟩
        · rw [hp] at hact; cases hact
        · rw [hwp] at hact; cases hact
        · rw [hwp] at hact; cases hact
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; omega
  · intro e hw
    obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_wait hths hw
    rcases honly e.1 p (List.mem_of_getElem? hget) hobj with ⟨_, q, hqn, hqmod, hp⟩ | ⟨_, _, hnum, hnm⟩ | ⟨_, _, hnum, hnm⟩ | ⟨_, _, _, J, hJ, hp⟩
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]
      cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hqmod ⊢; omega)
    · rw [hpnum, hnum, hph]
      cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hnm ⊢; split_ifs <;> omega)
    · rw [hpnum, hnum, hph]
      cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hnm ⊢; omega)
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; omega
  · rintro x ⟨ty, jy⟩ hx hy hxy
    try dsimp only [P] at hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    have hJx : ∃ Jx < ph, (summary.syncPlan L cid M₀ cuts).num x = (Jx : ℤ) := by
      rcases honly x.1 px (List.mem_of_getElem? hgx) hobx with ⟨_, _, _, _, hp⟩ | ⟨_, hwp, _, _⟩ | ⟨_, hwp, _, _⟩ | ⟨_, _, _, J, hJ, hp⟩
      · rw [hp] at hax; cases hax
      · rw [hwp] at hax; cases hax
      · rw [hwp] at hax; cases hax
      · exact ⟨J, hJ, by rw [hnx, hp]⟩
    obtain ⟨Jx, hJx, hJxeq⟩ := hJx
    rcases honly ty py (List.mem_of_getElem? hgy) hoby with ⟨_, _, _, _, hpy⟩ | ⟨_, hwp, _, _⟩ | ⟨_, hwp, _, _⟩ | ⟨h1, h2, hmod, Jy, hJy, hpy⟩
    · rw [hpy] at hay; cases hay
    · rw [hwp] at hay; cases hay
    · rw [hwp] at hay; cases hay
    · have hJy_eq : Jy = Jx + 1 := by rw [hpy] at hny; dsimp only at hny; omega
      let q := if isOdd then 2 * Jy + 1 else 2 * Jy
      have hqn : q < n := by cases isOdd <;> (dsimp only [ph, q] at hJy ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hJy ⊢; omega)
      have hqmod : q % 2 = (if isOdd then 1 else 0) := by cases isOdd <;> (dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      have hq2 : (q / 2 : ℤ) = (Jy : ℤ) := by cases isOdd <;> (dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
      have hp0 := hmem_p t0 q (by dsimp [t0]; omega) hqn hqmod
      have hcy := hmem_c ty Jy h1 h2 hmod hJy
      obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp hp0.1
      obtain ⟨ic0, hic0⟩ := List.mem_iff_getElem?.mp (hp0.2.2.2 rfl)
      obtain ⟨iwy, hiwy⟩ := List.mem_iff_getElem?.mp hcy.2
      obtain ⟨_, hww0, hnw0⟩ := waitParity_of_getElem? (t := t0) hths hiw0
      obtain ⟨hc0, _, hnc0⟩ := contrib_of_getElem? (t := t0) hths hic0
      obtain ⟨_, hwwy, hnwy⟩ := waitParity_of_getElem? hths hiwy
      have e1 : M.Before P x (t0, iw0) := SyncModel.before_of_edge (.phase hx hww0 (by rw [hJxeq, hnw0, hq2]; omega))
      have e2 : M.Before P (t0, iw0) (t0, ic0) := before_of_rank_lt hn1 hths hiw0 hic0 (by dsimp [pWaitRk, pFullRk]; split_ifs <;> omega)
      have e3 : M.Before P (t0, ic0) (ty, iwy) := SyncModel.before_of_edge (.phase hc0 hwwy (by rw [hnc0, hnwy, hq2]))
      have e4 : M.Before P (ty, iwy) (ty, jy) := before_of_rank_lt hn1 hths hiwy hgy (by rw [hpy]; dsimp [cFullRk, cRk]; split_ifs <;> omega)
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 e4))
  · rintro ⟨tw, iw⟩ hw hlt
    try dsimp only [P] at hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
    let t128 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨128, by omega⟩
    rcases honly tw pw (List.mem_of_getElem? hgw) hobw with ⟨ht32, q, hqn, hqmod, hpw⟩ | ⟨_, _, hnum, hnm⟩ | ⟨_, _, hnum, hnm⟩ | ⟨_, _, _, _, _, hpw⟩
    · have hJ : q / 2 < ph := by
        cases isOdd <;> (dsimp only [ph]; simp only [Bool.false_eq_true, ↓reduceIte] at hqmod ⊢; omega)
      have hpw_t := hmem_p tw q ht32 hqn hqmod
      have hpw_0 := hmem_p t0 q (by dsimp [t0]; omega) hqn hqmod
      have hmc := hmem_c t128 (q / 2) (by dsimp [t128]; omega) (by dsimp [t128]; omega) (by dsimp [t128]) hJ
      obtain ⟨icw, hicw⟩ := List.mem_iff_getElem?.mp hpw_t.2.1
      obtain ⟨iww0, hiww0⟩ := List.mem_iff_getElem?.mp hpw_0.2.2.1
      obtain ⟨ic0, hic0⟩ := List.mem_iff_getElem?.mp (hpw_0.2.2.2 rfl)
      obtain ⟨iwc, hiwc⟩ := List.mem_iff_getElem?.mp hmc.2
      obtain ⟨icc, hicc⟩ := List.mem_iff_getElem?.mp hmc.1
      obtain ⟨hcw, _, hncw⟩ := contrib_of_getElem? hths hicw
      obtain ⟨hww0, hnww0⟩ := waitRound_of_getElem? hths hiww0
      obtain ⟨hc0, _, hnc0⟩ := contrib_of_getElem? (t := t0) hths hic0
      obtain ⟨_, hwwc, hnwc⟩ := waitParity_of_getElem? hths hiwc
      obtain ⟨hcc, _, hncc⟩ := contrib_of_getElem? hths hicc
      refine ⟨(t128, icc), hcc, by rw [hncc, hnw, hpw]; dsimp only; omega, ?_⟩
      have e1 : M.Before P (tw, iw) (tw, icw) := before_of_rank_lt hn1 hths hgw hicw (by rw [hpw]; dsimp [pWaitRk, pW1Mid]; split_ifs <;> omega)
      have e2 : M.Before P (tw, icw) (t0, iww0) := SyncModel.before_of_edge (.phase hcw hww0 (by rw [hncw, hnww0]))
      have e3 : M.Before P (t0, iww0) (t0, ic0) := before_of_rank_lt hn1 hths hiww0 hic0 (by dsimp [pW1Mid, pFullRk]; split_ifs <;> omega)
      have e4 : M.Before P (t0, ic0) (t128, iwc) := SyncModel.before_of_edge (.phase hc0 hwwc (by rw [hnc0, hnwc]; omega))
      have e5 : M.Before P (t128, iwc) (t128, icc) := before_of_rank_lt hn1 hths hiwc hicc (by dsimp [cFullRk, cRk]; split_ifs <;> omega)
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 (SyncModel.before_trans e4 e5)))
    · exfalso; rw [hnw, hnum, hph] at hlt
      cases isOdd <;> (dsimp only [ph] at hlt; simp only [Bool.false_eq_true, ↓reduceIte] at hnm hlt; split_ifs at hlt <;> omega)
    · exfalso; rw [hnw, hnum, hph] at hlt
      cases isOdd <;> (dsimp only [ph] at hlt; simp only [Bool.false_eq_true, ↓reduceIte] at hnm hlt; omega)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)

private theorem objCond_mbarV_full {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (ho : OuterVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    (isOdd : Bool) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    let b := if isOdd then 56 else 48
    M.ExactAt P (mbarObjId b) ∧ M.EnoughAt P (mbarObjId b) ∧
    M.NoEarlyArrivalAt P (mbarObjId b) ∧ M.NoLappingAt P (mbarObjId b) := by
  let M := summary.syncModel L cid M₀ cuts
  let P := summary.syncPlan L cid M₀ cuts
  let b := if isOdd then 56 else 48
  let bEmpty := if isOdd then 72 else 64
  let o := mbarObjId b
  let oEmpty := mbarObjId bEmpty
  let ph : Nat := if isOdd then n / 2 else (n + 1) / 2
  have hn1 := ho.hn1
  have hT : summary.numSyncThreads L cid M₀ cuts = 384 + numCopies n := hsz
  have hfind : summary.objects.find? (·.objId == o) =
      some { objId := o, need := .const 32769,
             phases := if isOdd then SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t62) (t54)
                       else SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t61) (t50),
             symmetric := false } := by
    cases isOdd <;> rfl
  have hm2 : o % 5 ≠ 2 := by cases isOdd <;> decide
  have hm3 : o % 5 ≠ 3 := by cases isOdd <;> decide
  have hneed : ∀ J, M.need o J = 32769 := fun J => by
    rw [syncModel_need_of_find? hm2 hm3 hfind]; cases isOdd <;> rfl
  have hph : P.phases o = ph := by
    rw [syncPlan_phases_of_find? hm2 hm3 hfind]
    cases isOdd
    · dsimp only [ph]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hadd := evalInt_zadd ho.ht61 ho.ht50
      rw [hadd]; dsimp only [Option.getD]; split_ifs <;> omega
    · dsimp only [ph]; simp only [↓reduceIte]
      have hadd := evalInt_zadd ho.ht62 ho.ht54
      rw [hadd]; dsimp only [Option.getD]; split_ifs <;> omega
  let pWaitRk : Nat → Nat := fun q => if q < n - 1 then lBase q + 110 else eBase n + 10
  let pFullRk : Nat → Nat := fun q => if q < n - 1 then lBase q + 130 else eBase n + 30
  let baseC : Nat → Nat := fun q => if q < n - 1 then 4 + 4 * q + 2 else 4 * n
  let cpSendRk : Nat → Nat → Nat := fun q j => if q < n - 1 then lBase q + 150 + 30 * j else eBase n + 50 + 30 * j
  let cpWaitRk : Nat → Nat → Nat := fun q j => if q < n - 1 then lBase q + 154 + 30 * j else eBase n + 54 + 30 * j
  let cpContribRk : Nat → Nat → Nat := fun q j => if q < n - 1 then lBase q + 156 + 30 * j else eBase n + 56 + 30 * j
  have hmem_p : ∀ (q : Nat), q < n → q % 2 = (if isOdd then 1 else 0) →
      (.waitParity oEmpty (if (q % 4) / 2 = 0 then 1 else 0), (q / 2 : ℤ) - 1, pWaitRk q) ∈ threadProg n 0 ∧
      (.contrib o 1, (q / 2 : ℤ), pFullRk q) ∈ threadProg n 0 ∧
      ∀ j < 2,
        (.contrib (copyObjId (Nat.pair 0 (baseC q + j))) 1, 0, cpSendRk q j) ∈ threadProg n 0 ∧
        (.waitParity (copyObjId (Nat.pair 0 (baseC q + j))) 0, 0, cpWaitRk q j) ∈ threadProg n (384 + (baseC q + j)) ∧
        (.contrib o 16384, (q / 2 : ℤ), cpContribRk q j) ∈ threadProg n (384 + (baseC q + j)) := by
    intro q hqn hqmod
    by_cases hql : q < n - 1
    · have hp_it :
          (.waitParity oEmpty (if (q % 4) / 2 = 0 then 1 else 0), (q / 2 : ℤ) - 1, lBase q + 110) ∈ prodIter true q ∧
          (.contrib o 1, (q / 2 : ℤ), lBase q + 130) ∈ prodIter true q ∧
          ∀ j < 2, (.contrib (copyObjId (Nat.pair 0 (4 + 4 * q + 2 + j))) 1, 0, lBase q + 150 + 30 * j) ∈ prodIter true q := by
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · cases isOdd
          · have hqe : q % 2 = 0 := by simpa using hqmod
            unfold prodIter; simp [List.mem_flatten, oEmpty, bEmpty, hqe]
          · have hqo : ¬(q % 2 = 0) := by simp at hqmod; omega
            unfold prodIter; simp [List.mem_flatten, oEmpty, bEmpty, hqo]
        · cases isOdd
          · have hqe : q % 2 = 0 := by simpa using hqmod
            unfold prodIter; simp [List.mem_flatten, optL, o, b, hqe]
          · have hqo : ¬(q % 2 = 0) := by simp at hqmod; omega
            unfold prodIter; simp [List.mem_flatten, optL, o, b, hqo]
        · have hj01 : j = 0 ∨ j = 1 := by omega
          rcases hj01 with rfl | rfl <;> (unfold prodIter; simp [List.mem_flatten, optL, Nat.add_assoc])
      simp only [pWaitRk, pFullRk, baseC, cpSendRk, cpWaitRk, cpContribRk, hql, ↓reduceIte]
      refine ⟨?_, ?_, fun j hj => ⟨?_, ?_, ?_⟩⟩
      · unfold threadProg prodProg; simp only [↓reduceIte]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, hp_it.1⟩))
      · unfold threadProg prodProg; simp only [↓reduceIte]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, hp_it.2.1⟩))
      · unfold threadProg prodProg; simp only [↓reduceIte]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, hp_it.2.2 j hj⟩))
      · unfold threadProg
        simp only [show ¬(384 + (4 + 4 * q + 2 + j) = 0) by omega, show ¬(384 + (4 + 4 * q + 2 + j) < 32) by omega,
          show ¬(384 + (4 + 4 * q + 2 + j) < 128) by omega, show ¬(384 + (4 + 4 * q + 2 + j) < 384) by omega,
          show 384 + (4 + 4 * q + 2 + j) - 384 = 4 + 4 * q + 2 + j by omega, ↓reduceIte]
        unfold copyProg
        simp only [show ¬(4 + 4 * q + 2 + j < 2) by omega, show ¬(4 + 4 * q + 2 + j < 4) by omega,
          show 4 + 4 * q + 2 + j < 4 * n by omega, show (4 + 4 * q + 2 + j - 4) / 4 = q by omega,
          show (4 + 4 * q + 2 + j - 4) % 4 = 2 + j by omega, show ¬(2 + j < 2) by omega,
          show 2 + j - 2 = j by omega, ↓reduceIte, List.mem_cons, true_or]
      · unfold threadProg
        simp only [show ¬(384 + (4 + 4 * q + 2 + j) = 0) by omega, show ¬(384 + (4 + 4 * q + 2 + j) < 32) by omega,
          show ¬(384 + (4 + 4 * q + 2 + j) < 128) by omega, show ¬(384 + (4 + 4 * q + 2 + j) < 384) by omega,
          show 384 + (4 + 4 * q + 2 + j) - 384 = 4 + 4 * q + 2 + j by omega, ↓reduceIte]
        unfold copyProg
        simp only [show ¬(4 + 4 * q + 2 + j < 2) by omega, show ¬(4 + 4 * q + 2 + j < 4) by omega,
          show 4 + 4 * q + 2 + j < 4 * n by omega, show (4 + 4 * q + 2 + j - 4) / 4 = q by omega,
          show (4 + 4 * q + 2 + j - 4) % 4 = 2 + j by omega, show ¬(2 + j < 2) by omega,
          show 2 + j - 2 = j by omega, ↓reduceIte]
        cases isOdd
        · have hqe : q % 2 = 0 := by simpa using hqmod
          simp [o, b, hqe]
        · have hqo : ¬(q % 2 = 0) := by simp at hqmod; omega
          simp [o, b, hqo]
    · have hqeq : q = n - 1 := by omega
      subst hqeq
      have hn1z : ((((n - 1 : Nat) : ℤ) / 2)) = ((n - 1) / 2 : ℤ) := by omega
      have hp_ep :
          (.waitParity oEmpty (if ((n - 1) % 4) / 2 = 0 then 1 else 0), (((n - 1 : Nat) : ℤ) / 2) - 1, eBase n + 10) ∈ prodEpilogue true n ∧
          (.contrib o 1, (((n - 1 : Nat) : ℤ) / 2), eBase n + 30) ∈ prodEpilogue true n ∧
          ∀ j < 2, (.contrib (copyObjId (Nat.pair 0 (4 * n + j))) 1, 0, eBase n + 50 + 30 * j) ∈ prodEpilogue true n := by
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · cases isOdd
          · have hqe : (n - 1) % 2 = 0 := by simpa using hqmod
            rw [hn1z]; unfold prodEpilogue; simp [List.mem_flatten, oEmpty, bEmpty, hqe]
          · have hqo : ¬((n - 1) % 2 = 0) := by simp at hqmod; omega
            rw [hn1z]; unfold prodEpilogue; simp [List.mem_flatten, oEmpty, bEmpty, hqo]
        · cases isOdd
          · have hqe : (n - 1) % 2 = 0 := by simpa using hqmod
            rw [hn1z]; unfold prodEpilogue; simp [List.mem_flatten, optL, o, b, hqe]
          · have hqo : ¬((n - 1) % 2 = 0) := by simp at hqmod; omega
            rw [hn1z]; unfold prodEpilogue; simp [List.mem_flatten, optL, o, b, hqo]
        · have hj01 : j = 0 ∨ j = 1 := by omega
          rcases hj01 with rfl | rfl <;> (unfold prodEpilogue; simp [List.mem_flatten, optL])
      simp only [pWaitRk, pFullRk, baseC, cpSendRk, cpWaitRk, cpContribRk, hql, ↓reduceIte]
      refine ⟨?_, ?_, fun j hj => ⟨?_, ?_, ?_⟩⟩
      · unfold threadProg prodProg; simp only [↓reduceIte]; exact List.mem_append_right _ hp_ep.1
      · unfold threadProg prodProg; simp only [↓reduceIte]; exact List.mem_append_right _ hp_ep.2.1
      · unfold threadProg prodProg; simp only [↓reduceIte]; exact List.mem_append_right _ (hp_ep.2.2 j hj)
      · unfold threadProg
        simp only [show ¬(384 + (4 * n + j) = 0) by omega, show ¬(384 + (4 * n + j) < 32) by omega,
          show ¬(384 + (4 * n + j) < 128) by omega, show ¬(384 + (4 * n + j) < 384) by omega,
          show 384 + (4 * n + j) - 384 = 4 * n + j by omega, ↓reduceIte]
        unfold copyProg
        simp only [show ¬(4 * n + j < 2) by omega, show ¬(4 * n + j < 4) by omega,
          show ¬(4 * n + j < 4 * n) by omega, show 4 * n + j - 4 * n = j by omega, ↓reduceIte, List.mem_cons, true_or]
      · unfold threadProg
        simp only [show ¬(384 + (4 * n + j) = 0) by omega, show ¬(384 + (4 * n + j) < 32) by omega,
          show ¬(384 + (4 * n + j) < 128) by omega, show ¬(384 + (4 * n + j) < 384) by omega,
          show 384 + (4 * n + j) - 384 = 4 * n + j by omega, ↓reduceIte]
        unfold copyProg
        simp only [show ¬(4 * n + j < 2) by omega, show ¬(4 * n + j < 4) by omega,
          show ¬(4 * n + j < 4 * n) by omega, show 4 * n + j - 4 * n = j by omega, ↓reduceIte]
        rw [hn1z]
        cases isOdd
        · have hqe : (n - 1) % 2 = 0 := by simpa using hqmod
          simp [o, b, hqe]
        · have hqo : ¬((n - 1) % 2 = 0) := by simp at hqmod; omega
          simp [o, b, hqo]
  let cWaitRk : Nat → Nat → Nat := fun t q =>
    if q < n - 1 then lBase q + wgOff (if t < 256 then 1 else 2) + 240 else eBase n + 230
  let cW2Mid : Nat → Nat → Nat := fun t q =>
    if q < n - 1 then lBase q + wgOff (if t < 256 then 1 else 2) + 620 else eBase n + 450
  let cW2Num : Nat → Nat := fun q => if q < n - 1 then 20 * q + 29 else 20 * (n - 1) + 19
  let cEmptyRk : Nat → Nat → Nat := fun t q =>
    if q < n - 1 then lBase q + wgOff (if t < 256 then 1 else 2) + 640 else eBase n + 470
  have hmem_c : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (q : Nat),
      128 ≤ t.1 → t.1 < 384 → q < n → q % 2 = (if isOdd then 1 else 0) →
      (.waitParity o ((q % 4) / 2), (q / 2 : ℤ), cWaitRk t.1 q) ∈ threadProg n t.1 ∧
      (.contrib (warpObjId (t.1 / 32) 2) 1, (cW2Num q : ℤ), cW2Mid t.1 q - 2) ∈ threadProg n t.1 ∧
      (.waitRound (warpObjId (t.1 / 32) 2), (cW2Num q : ℤ), cW2Mid t.1 q + 2) ∈ threadProg n t.1 ∧
      (t.1 % 32 = 0 → (.contrib oEmpty 1, (q / 2 : ℤ), cEmptyRk t.1 q) ∈ threadProg n t.1) := by
    intro t q h1 h2 hqn hqmod
    unfold threadProg
    simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega, h2, ↓reduceIte]
    by_cases hql : q < n - 1
    · simp only [cWaitRk, cW2Mid, cW2Num, cEmptyRk, hql, ↓reduceIte]
      have hit : ∀ w wg isLead,
          (.waitParity o ((q % 4) / 2), (q / 2 : ℤ), lBase q + wgOff wg + 240) ∈ consIter w wg isLead q ∧
          (.contrib (warpObjId w 2) 1, ((20 * q + 29 : Nat) : ℤ), lBase q + wgOff wg + 620 - 2) ∈ consIter w wg isLead q ∧
          (.waitRound (warpObjId w 2), ((20 * q + 29 : Nat) : ℤ), lBase q + wgOff wg + 620 + 2) ∈ consIter w wg isLead q := fun w wg isLead => by
        cases isOdd
        · have hqe : q % 2 = 0 := by simpa using hqmod
          refine ⟨?_, ?_, ?_⟩ <;> (unfold consIter; simp [List.mem_flatten, symPair, o, b, hqe])
        · have hqo : ¬(q % 2 = 0) := by simp at hqmod; omega
          refine ⟨?_, ?_, ?_⟩ <;> (unfold consIter; simp [List.mem_flatten, symPair, o, b, hqo])
      have hitL : ∀ w wg, (.contrib oEmpty 1, (q / 2 : ℤ), lBase q + wgOff wg + 640) ∈ consIter w wg true q := fun w wg => by
        cases isOdd
        · have hqe : q % 2 = 0 := by simpa using hqmod
          unfold consIter; simp [List.mem_flatten, optL, oEmpty, bEmpty, hqe]
        · have hqo : ¬(q % 2 = 0) := by simp at hqmod; omega
          unfold consIter; simp [List.mem_flatten, optL, oEmpty, bEmpty, hqo]
      exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, (hit _ _ _).1⟩)),
             List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, (hit _ _ _).2.1⟩)),
             List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, (hit _ _ _).2.2⟩)),
             fun hmod => by
               have hbm : (t.1 % 32 == 0) = true := beq_iff_eq.mpr hmod
               rw [hbm]
               exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hql, hitL _ _⟩))⟩
    · have hqeq : q = n - 1 := by omega
      subst hqeq
      simp only [cWaitRk, cW2Mid, cW2Num, cEmptyRk, hql, ↓reduceIte]
      have hn1z : ((((n - 1 : Nat) : ℤ) / 2)) = ((n - 1) / 2 : ℤ) := by omega
      have hep : ∀ w wg isLead isW4,
          (.waitParity o (((n - 1) % 4) / 2), (((n - 1 : Nat) : ℤ) / 2), eBase n + 230) ∈ consEpilogue w wg isLead isW4 n ∧
          (.contrib (warpObjId w 2) 1, ((20 * (n - 1) + 19 : Nat) : ℤ), eBase n + 450 - 2) ∈ consEpilogue w wg isLead isW4 n ∧
          (.waitRound (warpObjId w 2), ((20 * (n - 1) + 19 : Nat) : ℤ), eBase n + 450 + 2) ∈ consEpilogue w wg isLead isW4 n := fun w wg isLead isW4 => by
        cases isOdd
        · have hqe : (n - 1) % 2 = 0 := by simpa using hqmod
          rw [hn1z]; refine ⟨?_, ?_, ?_⟩ <;> (unfold consEpilogue; simp [List.mem_flatten, symPair, o, b, hqe])
        · have hqo : ¬((n - 1) % 2 = 0) := by simp at hqmod; omega
          rw [hn1z]; refine ⟨?_, ?_, ?_⟩ <;> (unfold consEpilogue; simp [List.mem_flatten, symPair, o, b, hqo])
      have hepL : ∀ w wg isW4, (.contrib oEmpty 1, (((n - 1 : Nat) : ℤ) / 2), eBase n + 470) ∈ consEpilogue w wg true isW4 n := fun w wg isW4 => by
        rw [hn1z]
        cases isOdd
        · have hqe : (n - 1) % 2 = 0 := by simpa using hqmod
          unfold consEpilogue; simp [List.mem_flatten, optL, oEmpty, bEmpty, hqe]
        · have hqo : ¬((n - 1) % 2 = 0) := by simp at hqmod; omega
          unfold consEpilogue; simp [List.mem_flatten, optL, oEmpty, bEmpty, hqo]
      exact ⟨List.mem_append_right _ (hep _ _ _ _).1, List.mem_append_right _ (hep _ _ _ _).2.1,
             List.mem_append_right _ (hep _ _ _ _).2.2,
             fun hmod => by
               have hbm : (t.1 % 32 == 0) = true := beq_iff_eq.mpr hmod
               rw [hbm]; exact List.mem_append_right _ (hepL _ _ _)⟩
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      (t.1 = 0 ∧ ∃ q < n, q % 2 = (if isOdd then 1 else 0) ∧ p = (.contrib o 1, (q / 2 : ℤ), pFullRk q)) ∨
      (∃ q < n, q % 2 = (if isOdd then 1 else 0) ∧ ∃ j < 2,
        t.1 = 384 + (baseC q + j) ∧ p = (.contrib o 16384, (q / 2 : ℤ), cpContribRk q j)) ∨
      (128 ≤ t.1 ∧ t.1 < 384 ∧ ∃ q < n, q % 2 = (if isOdd then 1 else 0) ∧
        p = (.waitParity o ((q % 4) / 2), (q / 2 : ℤ), cWaitRk t.1 q)) := by
    intro t p hp hobj
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · exfalso; have ho := prodPrologue_obj hpr; rw [hobj] at ho
        cases isOdd <;> (simp only [o, b, mbarObjId, barObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases prodIter_mem hkn hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · cases isOdd
          · by_cases hke : k % 2 = 0
            · exact Or.inl ⟨h0, k, by omega, by simpa using hke, by simp [o, b, pFullRk, hke, hkn]⟩
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
          · by_cases hke : k % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
            · exact Or.inl ⟨h0, k, by omega, by simp only [↓reduceIte]; omega, by simp [o, b, pFullRk, hke, hkn]⟩
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · rcases prodEpilogue_mem hn1 hep with rfl | rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · cases isOdd
          · by_cases hne : (n - 1) % 2 = 0
            · exact Or.inl ⟨h0, n - 1, by omega, by simpa using hne, by simp [o, b, pFullRk, hne]; omega⟩
            · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
          · by_cases hne : (n - 1) % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
            · exact Or.inl ⟨h0, n - 1, by omega, by simp only [↓reduceIte]; omega, by simp [o, b, pFullRk, hne]; omega⟩
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho
        cases isOdd <;> (simp only [o, b, mbarObjId, barObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        rcases prodIter_mem (List.mem_range.mp hk) hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
        · dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · cases hf
        · cases hf
        · cases hf
      · rcases prodEpilogue_mem hn1 hep with rfl | rfl | rfl | ⟨_, _, hs⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
        · dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, warpObjId] at hobj
        · cases hf
        · cases hf
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte]; omega)) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · exfalso; have ho := consPrologue_obj hpr; rw [hobj] at ho
        cases isOdd <;> (simp only [o, b, mbarObjId, barObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at ho; omega)
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases consIter_mem hkn hpk with rfl | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | (rfl | rfl)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId, barObjId] at hobj)
        · cases isOdd
          · by_cases hke : k % 2 = 0
            · exact Or.inr (Or.inr ⟨by omega, h384, k, by omega, by simpa using hke, by simp [o, b, cWaitRk, hke, hkn]⟩)
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
          · by_cases hke : k % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
            · exact Or.inr (Or.inr ⟨by omega, h384, k, by omega, by simp only [↓reduceIte]; omega, by simp [o, b, cWaitRk, hke, hkn]⟩)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId, barObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · rcases consEpilogue_mem hn1 hep with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | hs | rfl | ⟨_, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, rfl⟩ | rfl
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId] at hobj
        · cases isOdd
          · by_cases hne : (n - 1) % 2 = 0
            · exact Or.inr (Or.inr ⟨by omega, h384, n - 1, by omega, by simpa using hne, by simp [o, b, cWaitRk, hne]; omega⟩)
            · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
          · by_cases hne : (n - 1) % 2 = 0
            · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
            · exact Or.inr (Or.inr ⟨by omega, h384, n - 1, by omega, by simp only [↓reduceIte]; omega, by simp [o, b, cWaitRk, hne]; omega⟩)
        · exfalso; dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · exfalso; cases isOdd <;> simp [objOfAct, o, b, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> simp [o, b, mbarObjId, barObjId] at hobj
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; cases isOdd <;> (simp only [o, b, mbarObjId, warpObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, wgObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
    · set c := t.1 - 384
      have hc_lt : c < numCopies n := by have ht : t.1 < 384 + numCopies n := (by rw [← hT]; exact t.2); omega
      unfold copyProg at hp
      by_cases h2 : c < 2
      · exfalso; simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
      · by_cases h4 : c < 4
        · exfalso; simp only [h2, h4, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
        · by_cases h4n : c < 4 * n
          · set k := (c - 4) / 4
            set j := (c - 4) % 4
            have hkn : k < n - 1 := by omega
            by_cases hj : j < 2
            · exfalso; simp only [h2, h4, h4n, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
              · dsimp [objOfAct] at hobj; cases isOdd <;> (split_ifs at hobj <;> simp [o, b, mbarObjId] at hobj)
            · simp only [h2, h4, h4n, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
              · cases isOdd
                · by_cases hke : k % 2 = 0
                  · exact Or.inr (Or.inl ⟨k, by omega, by simpa using hke, j - 2, by omega, by dsimp [baseC]; simp only [hkn, ↓reduceIte]; omega, by simp [o, b, cpContribRk, hkn, hke]⟩)
                  · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
                · by_cases hke : k % 2 = 0
                  · exfalso; simp [objOfAct, o, b, mbarObjId, hke] at hobj
                  · exact Or.inr (Or.inl ⟨k, by omega, by simp only [↓reduceIte]; omega, j - 2, by omega, by dsimp [baseC]; simp only [hkn, ↓reduceIte]; omega, by simp [o, b, cpContribRk, hkn, hke]⟩)
          · simp only [h2, h4, h4n, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exfalso; cases isOdd <;> (simp only [objOfAct, o, b, mbarObjId, copyObjId, Bool.false_eq_true, ↓reduceIte] at hobj; omega)
            · cases isOdd
              · by_cases hne : (n - 1) % 2 = 0
                · exact Or.inr (Or.inl ⟨n - 1, by omega, by simpa using hne, c - 4 * n, by unfold numCopies at hc_lt; omega, by dsimp [baseC]; simp only [show ¬(n - 1 < n - 1) by omega, ↓reduceIte]; omega, by simp [o, b, cpContribRk, hne]; omega⟩)
                · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
              · by_cases hne : (n - 1) % 2 = 0
                · exfalso; simp [objOfAct, o, b, mbarObjId, hne] at hobj
                · exact Or.inr (Or.inl ⟨n - 1, by omega, by simp only [↓reduceIte]; omega, c - 4 * n, by unfold numCopies at hc_lt; omega, by dsimp [baseC]; simp only [show ¬(n - 1 < n - 1) by omega, ↓reduceIte]; omega, by simp [o, b, cpContribRk, hne]; omega⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun J => by rw [hneed J]; decide, fun e he => ?_, fun J hJ => ?_, ?_⟩
    · obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths he
      rcases honly e.1 p (List.mem_of_getElem? hget) hobj with
        ⟨_, q, hqn, hqmod, hp⟩ | ⟨q, hqn, hqmod, _, _, _, hp⟩ | ⟨_, _, _, _, _, hp⟩
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 1 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]
        cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hqmod ⊢; omega)
      · rw [hp] at hact hpnum; dsimp only at hact hpnum; have ha : M.amount e = 16384 := (SyncAct.contrib.inj hact).2.symm; rw [ha, hpnum, hph]
        cases isOdd <;> (dsimp only [ph] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hqmod ⊢; omega)
      · rw [hp] at hact; cases hact
    · rw [hph] at hJ
      let q := if isOdd then 2 * J + 1 else 2 * J
      have hqn : q < n := by cases isOdd <;> (dsimp only [ph, q] at hJ ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hJ ⊢; omega)
      have hqmod : q % 2 = (if isOdd then 1 else 0) := by cases isOdd <;> (dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      have hq2 : (q / 2 : ℤ) = (J : ℤ) := by cases isOdd <;> (dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      have hbc_lt : 384 + (baseC q + 1) < summary.numSyncThreads L cid M₀ cuts := by
        rw [hT]; unfold numCopies; dsimp [baseC]; split_ifs <;> omega
      let f0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by omega⟩
      let f1 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + (baseC q + 0), by omega⟩
      let f2 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨384 + (baseC q + 1), by omega⟩
      let Sq : Finset (Fin (summary.numSyncThreads L cid M₀ cuts)) := {f0, f1, f2}
      let amtq : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat := fun t => if t.1 = 0 then 1 else 16384
      let rkq : Fin (summary.numSyncThreads L cid M₀ cuts) → Nat := fun t => if t.1 = 0 then pFullRk q else cpContribRk q (t.1 - (384 + baseC q))
      have hmp := hmem_p q hqn hqmod
      rw [sum_contrib_eq hn1 hths Sq amtq rkq
        (fun t ht => by
          simp only [Sq, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · dsimp only [amtq, rkq, f0]; simp only [↓reduceIte]; rw [← hq2]; exact hmp.2.1
          · simpa only [amtq, rkq, f1, show 384 + (baseC q + 0) - (384 + baseC q) = 0 by omega, show ¬(384 + (baseC q + 0) = 0) by omega, ← hq2, ↓reduceIte] using (hmp.2.2 0 (by decide)).2.2
          · simpa only [amtq, rkq, f2, show 384 + (baseC q + 1) - (384 + baseC q) = 1 by omega, show ¬(384 + (baseC q + 1) = 0) by omega, ← hq2, ↓reduceIte] using (hmp.2.2 1 (by decide)).2.2)
        (fun t p hp ⟨a, ha⟩ hnum => by
          rcases honly t p hp (by rw [ha]; rfl) with
            ⟨ht0, q', _, hq'm, hpeq⟩ | ⟨q', _, hq'm, j, hj, hteq, hpeq⟩ | ⟨_, _, _, _, _, hpeq⟩
          · have hq_eq : q' = q := by
              rw [hpeq] at hnum; dsimp only at hnum; cases isOdd <;> (dsimp only [q] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hq'm hnum ⊢; omega)
            subst hq_eq; rw [show t = f0 from Fin.ext ht0]
            exact ⟨by simp [Sq], by dsimp only [amtq, rkq, f0]; simp only [↓reduceIte]; rw [← hq2]; exact hpeq⟩
          · have hq_eq : q' = q := by
              rw [hpeq] at hnum; dsimp only at hnum; cases isOdd <;> (dsimp only [q] at *; simp only [Bool.false_eq_true, ↓reduceIte] at hq'm hnum ⊢; omega)
            subst hq_eq
            have hj01 : j = 0 ∨ j = 1 := by omega
            rcases hj01 with rfl | rfl
            · rw [show t = f1 from Fin.ext hteq]
              exact ⟨by simp [Sq], by simpa only [amtq, rkq, f1, show 384 + (baseC q + 0) - (384 + baseC q) = 0 by omega, show ¬(384 + (baseC q + 0) = 0) by omega, ← hq2, ↓reduceIte] using hpeq⟩
            · rw [show t = f2 from Fin.ext hteq]
              exact ⟨by simp [Sq], by simpa only [amtq, rkq, f2, show 384 + (baseC q + 1) - (384 + baseC q) = 1 by omega, show ¬(384 + (baseC q + 1) = 0) by omega, ← hq2, ↓reduceIte] using hpeq⟩
          · rw [hpeq] at ha; cases ha)]
      have hne01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
      have hne02 : f0 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f0, f2] at this; omega
      have hne12 : f1 ≠ f2 := fun h => by have := congrArg Fin.val h; dsimp [f1, f2] at this; omega
      rw [show (summary.syncModel L cid M₀ cuts).need o J = 32769 from hneed J]
      simp only [Sq, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hne01, hne02, hne12, or_self, not_false_eq_true]
      dsimp only [amtq, f0, f1, f2]
      simp only [show 384 + (baseC q + 0) ≠ 0 by omega, show 384 + (baseC q + 1) ≠ 0 by omega, ↓reduceIte]
      decide
    · rw [Finset.sum_eq_zero]
      · rw [hneed]; decide
      · intro e he
        obtain ⟨_, hc, hnum⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hget, hact, hpnum, hobj⟩ := mem_of_contrib hths hc
        rcases honly e.1 p (List.mem_of_getElem? hget) hobj with
          ⟨_, q, hqn, hqmod, hp⟩ | ⟨q, hqn, hqmod, _, _, _, hp⟩ | ⟨_, _, _, _, _, hp⟩
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; cases isOdd <;> (dsimp only [ph] at hnum; simp only [Bool.false_eq_true, ↓reduceIte] at hqmod hnum; omega)
        · rw [hp] at hpnum; dsimp only at hpnum; rw [hph] at hnum; cases isOdd <;> (dsimp only [ph] at hnum; simp only [Bool.false_eq_true, ↓reduceIte] at hqmod hnum; omega)
        · rw [hp] at hact; cases hact
  · intro e hw
    obtain ⟨p, hget, _, hpnum, hobj⟩ := mem_of_wait hths hw
    rcases honly e.1 p (List.mem_of_getElem? hget) hobj with
      ⟨_, q, hqn, hqmod, hp⟩ | ⟨q, hqn, hqmod, _, _, _, hp⟩ | ⟨_, _, q, hqn, hqmod, hp⟩
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; cases isOdd <;> (dsimp only [ph]; simp only [Bool.false_eq_true, ↓reduceIte] at hqmod ⊢; omega)
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; cases isOdd <;> (dsimp only [ph]; simp only [Bool.false_eq_true, ↓reduceIte] at hqmod ⊢; omega)
    · rw [hp] at hpnum; dsimp only at hpnum; rw [hpnum, hph]; cases isOdd <;> (dsimp only [ph]; simp only [Bool.false_eq_true, ↓reduceIte] at hqmod ⊢; omega)
  · rintro x ⟨ty, jy⟩ hx hy hxy
    try dsimp only [P] at hxy
    obtain ⟨px, hgx, hax, hnx, hobx⟩ := mem_of_contrib hths hx
    obtain ⟨py, hgy, hay, hny, hoby⟩ := mem_of_contrib hths hy
    have hqx : ∃ qx < n, qx % 2 = (if isOdd then 1 else 0) ∧ (summary.syncPlan L cid M₀ cuts).num x = (qx / 2 : ℤ) := by
      rcases honly x.1 px (List.mem_of_getElem? hgx) hobx with
        ⟨_, q, hqn, hqmod, hp⟩ | ⟨q, hqn, hqmod, _, _, _, hp⟩ | ⟨_, _, _, _, _, hp⟩
      · exact ⟨q, hqn, hqmod, by rw [hnx, hp]⟩
      · exact ⟨q, hqn, hqmod, by rw [hnx, hp]⟩
      · rw [hp] at hax; cases hax
    obtain ⟨qx, hqxn, hqxm, hqxeq⟩ := hqx
    let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by rw [hT]; omega⟩
    let t128 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨128, by rw [hT]; omega⟩
    have hX_to_t0w : ∀ (qy : Nat) (hqyn : qy < n) (hqym : qy % 2 = (if isOdd then 1 else 0)) (hstep : qy = qx + 2),
        ∃ iw0, (threadProg n 0)[iw0]? = some (.waitParity oEmpty (if (qy % 4) / 2 = 0 then 1 else 0), (qy / 2 : ℤ) - 1, pWaitRk qy) ∧
          M.Before P x (t0, iw0) := fun qy hqyn hqym hstep => by
      have hmc := hmem_c t128 qx (by dsimp [t128]; omega) (by dsimp [t128]; omega) hqxn hqxm
      have hmp := hmem_p qy hqyn hqym
      obtain ⟨iwc, hiwc⟩ := List.mem_iff_getElem?.mp hmc.1
      obtain ⟨icc, hicc⟩ := List.mem_iff_getElem?.mp (hmc.2.2.2 (by dsimp [t128]))
      obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp hmp.1
      obtain ⟨_, hwwc, hnwc⟩ := waitParity_of_getElem? hths hiwc
      obtain ⟨hcc, _, hncc⟩ := contrib_of_getElem? hths hicc
      obtain ⟨_, hww0, hnw0⟩ := waitParity_of_getElem? (t := t0) hths hiw0
      refine ⟨iw0, hiw0, ?_⟩
      exact SyncModel.before_trans
        (SyncModel.before_of_edge (.phase hx hwwc (by rw [hqxeq, hnwc])))
        (SyncModel.before_trans
          (before_of_rank_lt hn1 hths hiwc hicc (by dsimp [cWaitRk, cEmptyRk]; split_ifs <;> omega))
          (SyncModel.before_of_edge (.phase hcc hww0 (by rw [hncc, hnw0, hstep]; omega))))
    rcases honly ty py (List.mem_of_getElem? hgy) hoby with
      ⟨hty0, qy, hqyn, hqym, hpy⟩ | ⟨qy, hqyn, hqym, j, hj, hty, hpy⟩ | ⟨_, _, _, _, _, hpy⟩
    · have hstep : qy = qx + 2 := by rw [hpy] at hny; dsimp only at hny; cases isOdd <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hqxm hqym; omega)
      obtain ⟨iw0, hiw0, hbf⟩ := hX_to_t0w qy hqyn hqym hstep
      have hty_eq : t0 = ty := Fin.ext hty0.symm
      rw [hty_eq] at hbf
      exact SyncModel.before_trans hbf (before_of_rank_lt hn1 hths (by rw [hty0]; exact hiw0) hgy (by rw [hpy]; dsimp [pWaitRk, pFullRk]; split_ifs <;> omega))
    · have hstep : qy = qx + 2 := by rw [hpy] at hny; dsimp only at hny; cases isOdd <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hqxm hqym; omega)
      obtain ⟨iw0, hiw0, hbf⟩ := hX_to_t0w qy hqyn hqym hstep
      have hmp := (hmem_p qy hqyn hqym).2.2 j hj
      obtain ⟨icp0, hicp0⟩ := List.mem_iff_getElem?.mp hmp.1
      obtain ⟨iwcp, hiwcp⟩ := List.mem_iff_getElem?.mp (by have h := hmp.2.1; rwa [← hty] at h)
      obtain ⟨hcp0, _, hncp0⟩ := contrib_of_getElem? (t := t0) hths hicp0
      obtain ⟨_, hwwcp, hnwcp⟩ := waitParity_of_getElem? hths hiwcp
      exact SyncModel.before_trans hbf
        (SyncModel.before_trans
          (before_of_rank_lt hn1 hths hiw0 hicp0 (by dsimp [pWaitRk, cpSendRk]; split_ifs <;> omega))
          (SyncModel.before_trans
            (SyncModel.before_of_edge (.phase hcp0 hwwcp (by rw [hncp0, hnwcp])))
            (before_of_rank_lt hn1 hths hiwcp hgy (by rw [hpy]; dsimp [cpWaitRk, cpContribRk]; split_ifs <;> omega))))
    · rw [hpy] at hay; cases hay
  · rintro ⟨tw, iw⟩ hw hlt
    try dsimp only [P] at hlt
    obtain ⟨pw, hgw, haw, hnw, hobw⟩ := mem_of_wait hths hw
    let t0 : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨0, by rw [hT]; omega⟩
    rcases honly tw pw (List.mem_of_getElem? hgw) hobw with
      ⟨_, _, _, _, hpw⟩ | ⟨_, _, _, _, _, _, hpw⟩ | ⟨h1, h2, q, hqn, hqmod, hpw⟩
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · rcases haw with ⟨_, h⟩ | h <;> (rw [hpw] at h; cases h)
    · have hq2n : q + 2 < n := by
        rw [hpw] at hnw; dsimp only at hnw; rw [hnw, hph] at hlt
        cases isOdd <;> (dsimp only [ph] at hlt; simp only [Bool.false_eq_true, ↓reduceIte] at hqmod hlt; omega)
      have hq2m : (q + 2) % 2 = (if isOdd then 1 else 0) := by cases isOdd <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hqmod ⊢; omega)
      let tl : Fin (summary.numSyncThreads L cid M₀ cuts) := ⟨(tw.1 / 32) * 32, by have := tw.2; omega⟩
      have hdiv_eq : tl.1 / 32 = tw.1 / 32 := by dsimp [tl]; omega
      have hmc_w := hmem_c tw q h1 h2 hqn hqmod
      have hmc_l := hmem_c tl q (by dsimp [tl]; omega) (by dsimp [tl]; omega) hqn hqmod
      have hmp := hmem_p (q + 2) hq2n hq2m
      obtain ⟨icw, hicw⟩ := List.mem_iff_getElem?.mp hmc_w.2.1
      obtain ⟨iwwl, hiwwl⟩ := List.mem_iff_getElem?.mp (by rw [hdiv_eq] at hmc_l; exact hmc_l.2.2.1)
      obtain ⟨icl, hicl⟩ := List.mem_iff_getElem?.mp (hmc_l.2.2.2 (by dsimp [tl]; omega))
      obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp hmp.1
      obtain ⟨ic0, hic0⟩ := List.mem_iff_getElem?.mp hmp.2.1
      obtain ⟨hcw, _, hncw⟩ := contrib_of_getElem? hths hicw
      obtain ⟨hwwl, hnwwl⟩ := waitRound_of_getElem? hths hiwwl
      obtain ⟨hcl, _, hncl⟩ := contrib_of_getElem? hths hicl
      obtain ⟨_, hww0, hnw0⟩ := waitParity_of_getElem? (t := t0) hths hiw0
      obtain ⟨hc0, _, hnc0⟩ := contrib_of_getElem? (t := t0) hths hic0
      refine ⟨(t0, ic0), hc0, by rw [hnc0, hnw, hpw]; dsimp only; omega, ?_⟩
      have e1 : M.Before P (tw, iw) (tw, icw) := before_of_rank_lt hn1 hths hgw hicw (by rw [hpw]; dsimp [cWaitRk, cW2Mid]; split_ifs <;> omega)
      have e2 : M.Before P (tw, icw) (tl, iwwl) := SyncModel.before_of_edge (.phase hcw hwwl (by rw [hncw, hnwwl]))
      have e3 : M.Before P (tl, iwwl) (tl, icl) := before_of_rank_lt hn1 hths hiwwl hicl (by dsimp [cW2Mid, cEmptyRk]; split_ifs <;> omega)
      have e4 : M.Before P (tl, icl) (t0, iw0) := SyncModel.before_of_edge (.phase hcl hww0 (by rw [hncl, hnw0]; omega))
      have e5 : M.Before P (t0, iw0) (t0, ic0) := before_of_rank_lt hn1 hths hiw0 hic0 (by dsimp [pWaitRk, pFullRk]; split_ifs <;> omega)
      exact SyncModel.before_trans e1 (SyncModel.before_trans e2 (SyncModel.before_trans e3 (SyncModel.before_trans e4 e5)))

/-! ### Dynamic Copy Objects (`o % 5 = 2`), WGMMA Objects (`o % 5 = 3`), Unused Objects & Master Dispatch -/

private theorem objCond_copy {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hn1 : 1 ≤ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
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
    unfold M syncModel
    simp [show summary.dynamicCopyWg = true from rfl, beq_iff_eq, ho]
  have honly : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 = o →
      tid = 0 ∧ c < numCopies n ∧
        ((t.1 = 0 ∧ p = (.contrib o 1, 0, copyContribRank n c)) ∨
         (t.1 = 384 + c ∧ p.1 = .waitParity o 0 ∧ p.2.1 = 0)) := by
    intro t p hp hobj
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, c', hc', rfl⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · rw [ho_eq] at hobj; simp only [objOfAct, copyObjId] at hobj
          obtain ⟨htid, hc_eq⟩ := Nat.pair_eq_pair.mp (show Nat.pair 0 c' = Nat.pair tid c by omega)
          subst htid hc_eq
          exact ⟨rfl, by unfold numCopies; omega, Or.inl ⟨h0, by rw [ho_eq]⟩⟩
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases prodIter_mem hkn hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, j, hj, rfl⟩
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · rw [ho_eq] at hobj; simp only [objOfAct, copyObjId] at hobj
          obtain ⟨htid, hc_eq⟩ := Nat.pair_eq_pair.mp (show Nat.pair 0 (4 + 4 * k + j) = Nat.pair tid c by omega)
          subst htid hc_eq
          exact ⟨rfl, by unfold numCopies; omega, Or.inl ⟨h0, by rw [ho_eq]⟩⟩
      · rcases prodEpilogue_mem hn1 hep with rfl | rfl | rfl | ⟨_, _, hs⟩ | ⟨_, rfl⟩ | ⟨_, j, hj, rfl⟩
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · rw [ho_eq] at hobj; simp only [objOfAct, copyObjId] at hobj
          obtain ⟨htid, hc_eq⟩ := Nat.pair_eq_pair.mp (show Nat.pair 0 (4 * n + j) = Nat.pair tid c by omega)
          subst htid hc_eq
          exact ⟨rfl, by unfold numCopies; omega, Or.inl ⟨h0, by rw [ho_eq]⟩⟩
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases prodPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | hs | rfl | rfl | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
        · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
        · simp only [objOfAct, mbarObjId] at hobj; omega
        · simp only [objOfAct, mbarObjId] at hobj; omega
        · cases hf
        · cases hf
        · cases hf
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        rcases prodIter_mem (List.mem_range.mp hk) hpk with rfl | rfl | ⟨_, _, hs⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
        · dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · cases hf
        · cases hf
        · cases hf
      · rcases prodEpilogue_mem hn1 hep with rfl | rfl | rfl | ⟨_, _, hs⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
        · dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · cases hf
        · cases hf
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
    · exfalso; unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have hoo := consPrologue_obj hpr; rw [hobj] at hoo; simp only [barObjId, mbarObjId, warpObjId] at hoo; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have hoo := consIter_obj hpk; rw [hobj] at hoo; simp only [barObjId, mbarObjId, warpObjId] at hoo; omega
      · have hoo := consEpilogue_obj hn1 hep; rw [hobj] at hoo; simp only [barObjId, mbarObjId, warpObjId] at hoo; omega
    · set c' := t.1 - 384
      have hc'_lt : c' < numCopies n := by have ht : t.1 < 384 + numCopies n := (by rw [← hT]; exact t.2); omega
      unfold copyProg at hp
      have hcp_case : p.1 = .waitParity (copyObjId (Nat.pair 0 c')) 0 ∧ p.2.1 = 0 := by
        by_cases h2 : c' < 2
        · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl; exact ⟨rfl, rfl⟩; exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · by_cases h4 : c' < 4
          · simp only [h2, h4, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl; exact ⟨rfl, rfl⟩; exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
          · by_cases h4n : c' < 4 * n
            · by_cases hj : (c' - 4) % 4 < 2
              · simp only [h2, h4, h4n, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl; exact ⟨rfl, rfl⟩; exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
              · simp only [h2, h4, h4n, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl; exact ⟨rfl, rfl⟩; exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
            · simp only [h2, h4, h4n, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl; exact ⟨rfl, rfl⟩; exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
      rw [hcp_case.1, ho_eq] at hobj; simp only [objOfAct, copyObjId] at hobj
      obtain ⟨htid, hc_eq⟩ := Nat.pair_eq_pair.mp (show Nat.pair 0 c' = Nat.pair tid c by omega)
      subst htid hc_eq
      exact ⟨rfl, hc'_lt, Or.inr ⟨by omega, by rw [ho_eq]; exact hcp_case.1, hcp_case.2⟩⟩
  by_cases hact : tid = 0 ∧ c < numCopies n
  · obtain ⟨htid, hc_lt⟩ := hact
    have hmem0 : (.contrib o 1, 0, copyContribRank n c) ∈ threadProg n 0 := by
      rw [ho_eq, htid]
      unfold threadProg prodProg; simp only [↓reduceIte]
      by_cases h4 : c < 4
      · apply List.mem_append_left; apply List.mem_append_left
        interval_cases c <;> (unfold prodPrologue copyContribRank; simp [List.mem_flatten, optL])
      · by_cases h4n : c < 4 * n
        · apply List.mem_append_left; apply List.mem_append_right
          set k := (c - 4) / 4
          set j := (c - 4) % 4
          have hkn : k < n - 1 := by omega
          have hc_eq : c = 4 + 4 * k + j := by omega
          refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, ?_⟩
          have hj4 : j < 4 := by omega
          unfold copyContribRank
          simp only [show ¬(c < 2) by omega, h4, h4n, ↓reduceIte]
          change (.contrib (copyObjId (Nat.pair 0 c)) 1, 0,
            if j < 2 then lBase k + 50 + 30 * j else lBase k + 150 + 30 * (j - 2)) ∈ prodIter true k
          rw [hc_eq]
          interval_cases j <;> (unfold prodIter; simp [List.mem_flatten, optL, Nat.add_assoc])
        · apply List.mem_append_right
          set j := c - 4 * n
          have hj2 : j < 2 := by unfold numCopies at hc_lt; omega
          have hc_eq : c = 4 * n + j := by omega
          unfold copyContribRank
          simp only [show ¬(c < 2) by omega, h4, h4n, ↓reduceIte]
          change (.contrib (copyObjId (Nat.pair 0 c)) 1, 0, eBase n + 50 + 30 * j) ∈ prodEpilogue true n
          rw [hc_eq]
          interval_cases j <;> (unfold prodEpilogue; simp [List.mem_flatten, optL])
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
        rw [sum_contrib_eq hn1 hths ({t0} : Finset _) (fun _ => 1) (fun _ => copyContribRank n c)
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

private theorem wgBatch8_mem_wg {w wg rk0 wOff gOff u : Nat} (hu : u < 8) :
    (.contrib (wgObjId wg (gOff + u)) 1, 0, rk0 + 20 * u + 10) ∈
      wgBatch8 w wg rk0 wOff gOff := by
  unfold wgBatch8
  exact List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, by simp⟩

private theorem objCond_wg {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {n : Nat}
    (hn1 : 1 ≤ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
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
      (wg = 1 ∨ wg = 2) ∧ idx < 16 * n ∧
        (if wg = 1 then 128 ≤ t.1 ∧ t.1 < 256 else 256 ≤ t.1 ∧ t.1 < 384) ∧
        (p = (.contrib o 1, 0, consWgRank n wg idx) ∨ (p.1 = .waitParity o 0 ∧ p.2.1 = 0)) := by
    intro t p hp hobj
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have hoo := prodPrologue_obj hpr; rw [hobj] at hoo; simp only [barObjId, mbarObjId, warpObjId] at hoo; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have hoo := prodIter_obj hpk; rw [hobj] at hoo; simp only [mbarObjId, warpObjId] at hoo; omega
      · have hoo := prodEpilogue_obj hn1 hep; rw [hobj] at hoo; simp only [mbarObjId, warpObjId] at hoo; omega
    · exfalso; unfold prodProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have hoo := prodPrologue_obj hpr; rw [hobj] at hoo; simp only [barObjId, mbarObjId, warpObjId] at hoo; omega
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have hoo := prodIter_obj hpk; rw [hobj] at hoo; simp only [mbarObjId, warpObjId] at hoo; omega
      · have hoo := prodEpilogue_obj hn1 hep; rw [hobj] at hoo; simp only [mbarObjId, warpObjId] at hoo; omega
    · exfalso; unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · exact objOfAct_ne_of_commonPrefix hcp (by simp only [warpObjId]; omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
    · set wg' := if t.1 < 256 then 1 else 2
      have hwg' : wg' = 1 ∨ wg' = 2 := by dsimp [wg']; split_ifs <;> simp
      have htr : if wg' = 1 then 128 ≤ t.1 ∧ t.1 < 256 else 256 ≤ t.1 ∧ t.1 < 384 := by
        dsimp [wg']; split_ifs <;> omega
      unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · rcases consPrologue_mem (n := n) hpr with ⟨_, _, hs⟩ | hs | hs | ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, hs⟩ | ⟨g, hg, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, _, hs⟩
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; simp only [objOfAct, barObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · rw [ho_eq] at hobj; simp only [objOfAct, wgObjId] at hobj
          obtain ⟨hwg_eq, hidx_eq⟩ := Nat.pair_eq_pair.mp (show Nat.pair wg' g = Nat.pair wg idx by omega)
          subst hwg_eq hidx_eq
          exact ⟨hwg', by omega, htr, Or.inl (by rw [ho_eq])⟩
        · rw [ho_eq] at hobj; simp only [objOfAct, wgObjId] at hobj
          obtain ⟨hwg_eq, hidx_eq⟩ := Nat.pair_eq_pair.mp (show Nat.pair wg' 7 = Nat.pair wg idx by omega)
          subst hwg_eq hidx_eq
          exact ⟨hwg', by omega, htr, Or.inr ⟨by rw [ho_eq], rfl⟩⟩
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
      · obtain ⟨k, hk, hpk⟩ := List.mem_flatMap.mp hlp
        have hkn := List.mem_range.mp hk
        rcases consIter_mem hkn hpk with rfl | hs | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨u, hu, rfl⟩ | (rfl | rfl)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; split_ifs at hobj <;> (simp only [barObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [barObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · rw [ho_eq] at hobj; simp only [objOfAct, wgObjId] at hobj
          obtain ⟨hwg_eq, hidx_eq⟩ := Nat.pair_eq_pair.mp (show Nat.pair wg' (8 + 16 * k + u) = Nat.pair wg idx by omega)
          subst hwg_eq hidx_eq
          exact ⟨hwg', by omega, htr, Or.inl (by rw [ho_eq])⟩
        · rw [ho_eq] at hobj; simp only [objOfAct, wgObjId] at hobj
          obtain ⟨hwg_eq, hidx_eq⟩ := Nat.pair_eq_pair.mp (show Nat.pair wg' (8 + 16 * k + 7) = Nat.pair wg idx by omega)
          subst hwg_eq hidx_eq
          exact ⟨hwg', by omega, htr, Or.inr ⟨by rw [ho_eq], rfl⟩⟩
        · rw [ho_eq] at hobj; simp only [objOfAct, wgObjId] at hobj
          obtain ⟨hwg_eq, hidx_eq⟩ := Nat.pair_eq_pair.mp (show Nat.pair wg' (8 + 16 * k + 15) = Nat.pair wg idx by omega)
          subst hwg_eq hidx_eq
          exact ⟨hwg', by omega, htr, Or.inr ⟨by rw [ho_eq], rfl⟩⟩
      · rcases consEpilogue_mem hn1 hep with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | hs | rfl | ⟨_, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨u, hu, rfl⟩ | rfl
        · exfalso; simp only [objOfAct, mbarObjId] at hobj; omega
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · exfalso; dsimp [objOfAct] at hobj; split_ifs at hobj <;> (simp only [mbarObjId] at hobj; omega)
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
        · exfalso; simp only [objOfAct, barObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [barObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · exfalso; rw [objOfAct_of_mem_symPair hs] at hobj; simp only [warpObjId] at hobj; omega
        · rw [ho_eq] at hobj; simp only [objOfAct, wgObjId] at hobj
          obtain ⟨hwg_eq, hidx_eq⟩ := Nat.pair_eq_pair.mp (show Nat.pair wg' (8 + 16 * (n - 1) + u) = Nat.pair wg idx by omega)
          subst hwg_eq hidx_eq
          exact ⟨hwg', by omega, htr, Or.inl (by rw [ho_eq])⟩
        · rw [ho_eq] at hobj; simp only [objOfAct, wgObjId] at hobj
          obtain ⟨hwg_eq, hidx_eq⟩ := Nat.pair_eq_pair.mp (show Nat.pair wg' (8 + 16 * (n - 1) + 7) = Nat.pair wg idx by omega)
          subst hwg_eq hidx_eq
          exact ⟨hwg', by omega, htr, Or.inr ⟨by rw [ho_eq], rfl⟩⟩
    · exfalso; have hoo := copyProg_obj hp; rw [hobj] at hoo; simp only [mbarObjId] at hoo; omega
  by_cases hact : (wg = 1 ∨ wg = 2) ∧ idx < 16 * n
  · obtain ⟨hwg, hidx⟩ := hact
    let cLo := if wg = 1 then 128 else 256
    let cHi := if wg = 1 then 256 else 384
    have hmem_t : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)), cLo ≤ t.1 → t.1 < cHi →
        (.contrib o 1, 0, consWgRank n wg idx) ∈ threadProg n t.1 := by
      intro t h1 h2
      have hwg_t : (if t.1 < 256 then 1 else 2) = wg := by
        rcases hwg with rfl | rfl <;> (dsimp only [cLo, cHi] at h1 h2; simp at h1 h2; split_ifs <;> omega)
      have ht384 : t.1 < 384 := by rcases hwg with rfl | rfl <;> (dsimp [cHi] at h2; omega)
      have ht128 : 128 ≤ t.1 := by rcases hwg with rfl | rfl <;> (dsimp [cLo] at h1; omega)
      rw [ho_eq]
      unfold threadProg
      simp only [show ¬(t.1 = 0) by omega, show ¬(t.1 < 32) by omega, show ¬(t.1 < 128) by omega, ht384, hwg_t, ↓reduceIte]
      unfold consProg
      by_cases h8 : idx < 8
      · apply List.mem_append_left; apply List.mem_append_left
        unfold consPrologue consWgRank
        simp only [h8, ↓reduceIte]
        have hm := wgBatch8_mem_wg (w := t.1 / 32) (wg := wg) (rk0 := 1240) (wOff := 0) (gOff := 0) h8
        simp only [Nat.zero_add] at hm
        simp [List.mem_flatten, hm]
      · by_cases hmid : idx < 8 + 16 * (n - 1)
        · apply List.mem_append_left; apply List.mem_append_right
          set k := (idx - 8) / 16
          set u := (idx - 8) % 16
          have hkn : k < n - 1 := by omega
          have hi_eq : idx = 8 + 16 * k + u := by omega
          refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hkn, ?_⟩
          unfold consWgRank
          simp only [h8, hmid, ↓reduceIte]
          change (.contrib (wgObjId wg idx) 1, 0,
            if u < 8 then lBase k + wgOff wg + 50 + 20 * u + 10 else lBase k + wgOff wg + 260 + 20 * (u - 8) + 10) ∈ consIter (t.1 / 32) wg _ k
          by_cases hu8 : u < 8
          · simp only [hu8, ↓reduceIte]
            have hm := wgBatch8_mem_wg (w := t.1 / 32) (wg := wg) (rk0 := lBase k + wgOff wg + 50) (wOff := 20 * k + 10) (gOff := 8 + 16 * k) hu8
            rw [← hi_eq] at hm
            unfold consIter; simp [List.mem_flatten, hm]
          · simp only [hu8, ↓reduceIte]
            have hm := wgBatch8_mem_wg (w := t.1 / 32) (wg := wg) (rk0 := lBase k + wgOff wg + 260) (wOff := 20 * k + 19) (gOff := 8 + 16 * k + 8) (u := u - 8) (by omega)
            rw [show 8 + 16 * k + 8 + (u - 8) = idx by omega] at hm
            unfold consIter; simp [List.mem_flatten, hm]
        · apply List.mem_append_right
          set u := idx - (8 + 16 * (n - 1))
          have hu8 : u < 8 := by omega
          unfold consEpilogue consWgRank
          simp only [h8, hmid, ↓reduceIte]
          have hm := wgBatch8_mem_wg (w := t.1 / 32) (wg := wg) (rk0 := eBase n + 250) (wOff := 20 * (n - 1) + 10) (gOff := 8 + 16 * (n - 1)) hu8
          rw [show 8 + 16 * (n - 1) + u = idx by omega] at hm
          exact List.mem_flatten.mpr ⟨_, by simp, hm⟩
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
        rw [sum_contrib_eq hn1 hths (finIco cLo cHi) (fun _ => 1) (fun _ => consWgRank n wg idx)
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
    (hn1 : 1 ≤ n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    (o : Nat) (h2 : o % 5 ≠ 2) (h3 : o % 5 ≠ 3)
    (hnot : ∀ ob ∈ summary.objects, ob.objId ≠ o) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o := by
  have hfind : summary.objects.find? (·.objId == o) = none := find?_objects_none hnot
  have hmem_obj : ∀ x ∈ ([160, 80, 40, 0, 200, 120, 320, 360, 240, 280,
      1, 11, 16, 6,
      4, 83886084, 167772164, 251658244, 335544324, 419430404, 503316484, 587202564,
      671088644, 754974724, 838860804, 922746884, 9,
      335544334, 419430414, 503316494, 587202574, 671088654, 754974734, 838860814, 922746894,
      335544339, 419430419, 503316499, 587202579, 671088659, 754974739, 838860819, 922746899] : List Nat),
      x ≠ o := by
    intro x hx
    have hmap : summary.objects.map (·.objId) =
        [160, 80, 40, 0, 200, 120, 320, 360, 240, 280,
         1, 11, 16, 6,
         4, 83886084, 167772164, 251658244, 335544324, 419430404, 503316484, 587202564,
         671088644, 754974724, 838860804, 922746884, 9,
         335544334, 419430414, 503316494, 587202574, 671088654, 754974734, 838860814, 922746894,
         335544339, 419430419, 503316499, 587202579, 671088659, 754974739, 838860819, 922746899] := rfl
    rw [← hmap, List.mem_map] at hx
    obtain ⟨ob, hob, rfl⟩ := hx
    exact hnot ob hob
  have hne_w0 : ∀ w < 12, warpObjId w 0 ≠ o := fun w hw => by interval_cases w <;> exact hmem_obj _ (by decide)
  have hne_w2 : ∀ w, 4 ≤ w → w < 12 → warpObjId w 2 ≠ o := fun w hw4 hw12 => by interval_cases w <;> exact hmem_obj _ (by decide)
  have hne_w3 : ∀ w, 4 ≤ w → w < 12 → warpObjId w 3 ≠ o := fun w hw4 hw12 => by interval_cases w <;> exact hmem_obj _ (by decide)
  have hno : ∀ (t : Fin (summary.numSyncThreads L cid M₀ cuts)) (p : RankedAct),
      p ∈ threadProg n t.1 → objOfAct p.1 ≠ o := by
    intro t p hp hobj
    have hprod_no : ∀ isLead, p ∈ prodProg isLead n → False := fun isLead hpp => by
      unfold prodProg at hpp; simp only [List.mem_append] at hpp
      rcases hpp with (hpr | hlp) | hep
      · have ho := prodPrologue_obj hpr; rw [hobj] at ho
        rcases ho with h | h | h | h | h | h | h | h
        · exact hmem_obj 4 (by decide) h.symm
        · exact hmem_obj 9 (by decide) h.symm
        · exact hmem_obj 1 (by decide) h.symm
        · exact hmem_obj 160 (by decide) h.symm
        · exact hmem_obj 40 (by decide) h.symm
        · exact hmem_obj 80 (by decide) h.symm
        · exact hmem_obj 0 (by decide) h.symm
        · exact h2 h
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := prodIter_obj hpk; rw [hobj] at ho
        rcases ho with h | h | h | h | h | h | h | h | h | h
        · exact hmem_obj 200 (by decide) h.symm
        · exact hmem_obj 160 (by decide) h.symm
        · exact hmem_obj 320 (by decide) h.symm
        · exact hmem_obj 360 (by decide) h.symm
        · exact hmem_obj 9 (by decide) h.symm
        · exact hmem_obj 120 (by decide) h.symm
        · exact hmem_obj 80 (by decide) h.symm
        · exact hmem_obj 240 (by decide) h.symm
        · exact hmem_obj 280 (by decide) h.symm
        · exact h2 h
      · have ho := prodEpilogue_obj hn1 hep; rw [hobj] at ho
        rcases ho with h | h | h | h | h | h
        · exact hmem_obj 320 (by decide) h.symm
        · exact hmem_obj 360 (by decide) h.symm
        · exact hmem_obj 9 (by decide) h.symm
        · exact hmem_obj 240 (by decide) h.symm
        · exact hmem_obj 280 (by decide) h.symm
        · exact h2 h
    rcases threadProg_mem hp with ⟨h0, hp⟩ | ⟨h0, h32, hp⟩ | ⟨h32, h128, hp⟩ | ⟨h128, h384, hp⟩ | ⟨h384, hp⟩
    · exact hprod_no true hp
    · exact hprod_no false hp
    · unfold idleProg at hp
      rcases List.mem_append.mp hp with hcp | hs
      · obtain ⟨_, _, hs⟩ := commonPrefix_mem hcp; rw [objOfAct_of_mem_symPair hs] at hobj
        exact hne_w0 (t.1 / 32) (by omega) hobj
      · rw [objOfAct_of_mem_symPair hs] at hobj; exact hmem_obj 1 (by decide) hobj
    · unfold consProg at hp; simp only [List.mem_append] at hp
      rcases hp with (hpr | hlp) | hep
      · have ho := consPrologue_obj hpr; rw [hobj] at ho
        rcases ho with h | h | h | h | h | h | h | h | h
        · exact hne_w0 (t.1 / 32) (by omega) h.symm
        · exact hmem_obj 1 (by decide) h.symm
        · exact hmem_obj 11 (by decide) h.symm
        · exact hmem_obj 0 (by decide) h.symm
        · exact hmem_obj 80 (by decide) h.symm
        · exact hmem_obj 160 (by decide) h.symm
        · exact hne_w2 (t.1 / 32) (by omega) (by omega) h.symm
        · exact hne_w3 (t.1 / 32) (by omega) (by omega) h.symm
        · exact h3 h
      · obtain ⟨_, _, hpk⟩ := List.mem_flatMap.mp hlp
        have ho := consIter_obj hpk; rw [hobj] at ho
        rcases ho with h | h | h | h | h | h | h | h | h | h | h | h | h
        · exact hmem_obj 120 (by decide) h.symm
        · exact hmem_obj 80 (by decide) h.symm
        · exact hmem_obj 240 (by decide) h.symm
        · exact hmem_obj 280 (by decide) h.symm
        · exact hmem_obj 200 (by decide) h.symm
        · exact hmem_obj 160 (by decide) h.symm
        · exact hmem_obj 320 (by decide) h.symm
        · exact hmem_obj 360 (by decide) h.symm
        · exact hmem_obj 11 (by decide) h.symm
        · exact hmem_obj 16 (by decide) h.symm
        · exact hne_w2 (t.1 / 32) (by omega) (by omega) h.symm
        · exact hne_w3 (t.1 / 32) (by omega) (by omega) h.symm
        · exact h3 h
      · have ho := consEpilogue_obj hn1 hep; rw [hobj] at ho
        rcases ho with h | h | h | h | h | h | h | h | h
        · exact hmem_obj 40 (by decide) h.symm
        · exact hmem_obj 240 (by decide) h.symm
        · exact hmem_obj 280 (by decide) h.symm
        · exact hmem_obj 320 (by decide) h.symm
        · exact hmem_obj 360 (by decide) h.symm
        · exact hmem_obj 6 (by decide) h.symm
        · exact hne_w2 (t.1 / 32) (by omega) (by omega) h.symm
        · exact hne_w3 (t.1 / 32) (by omega) (by omega) h.symm
        · exact h3 h
    · have ho := copyProg_obj hp; rw [hobj] at ho
      rcases ho with h | h | h | h | h | h
      · exact hmem_obj 80 (by decide) h.symm
      · exact hmem_obj 0 (by decide) h.symm
      · exact hmem_obj 120 (by decide) h.symm
      · exact hmem_obj 240 (by decide) h.symm
      · exact hmem_obj 280 (by decide) h.symm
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
    (ho : OuterVals (cutThreadEnv cuts L cid 0) M₀ n)
    (hsz : (summary.allEvaluatedThreads L cid M₀ cuts).size = 384 + numCopies n)
    (hths : ∀ t : Fin (summary.numSyncThreads L cid M₀ cuts),
      (summary.allEvaluatedThreads L cid M₀ cuts)[t.1]'t.2 = stripRank (threadProg n t.1))
    (o : Nat) :
    let M := summary.syncModel L cid M₀ cuts
    let P := summary.syncPlan L cid M₀ cuts
    M.ExactAt P o ∧ M.EnoughAt P o ∧ M.NoEarlyArrivalAt P o ∧ M.NoLappingAt P o := by
  have hn1 := ho.hn1
  by_cases h2 : o % 5 = 2
  · exact objCond_copy hn1 hsz hths o h2
  · by_cases h3 : o % 5 = 3
    · exact objCond_wg hn1 hsz hths o h3
    · by_cases hmem : ∃ ob ∈ summary.objects, ob.objId = o
      · obtain ⟨ob, hob, rfl⟩ := hmem
        have hids : ob.objId ∈
            [160, 80, 40, 0, 200, 120, 320, 360, 240, 280,
             1, 11, 16, 6,
             4, 83886084, 167772164, 251658244, 335544324, 419430404, 503316484, 587202564,
             671088644, 754974724, 838860804, 922746884, 9,
             335544334, 419430414, 503316494, 587202574, 671088654, 754974734, 838860814, 922746894,
             335544339, 419430419, 503316499, 587202579, 671088659, 754974739, 838860819, 922746899] := by
          change ob.objId ∈ summary.objects.map (·.objId)
          exact List.mem_map.mpr ⟨ob, hob, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hids
        rcases hids with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h |
          h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h
        · rw [h]; exact objCond_mbarK_empty ho hsz hths false
        · rw [h]; exact objCond_mbarK_full ho hsz hths false
        · rw [h]; exact objCond_mbarQ8 hn1 hsz hths
        · rw [h]; exact objCond_mbarQ0 hn1 hsz hths
        · rw [h]; exact objCond_mbarK_empty ho hsz hths true
        · rw [h]; exact objCond_mbarK_full ho hsz hths true
        · rw [h]; exact objCond_mbarV_empty ho hsz hths false
        · rw [h]; exact objCond_mbarV_empty ho hsz hths true
        · rw [h]; exact objCond_mbarV_full ho hsz hths false
        · rw [h]; exact objCond_mbarV_full ho hsz hths true
        · rw [h]; exact objCond_bar0 hn1 hsz hths
        · rw [h]; exact objCond_bar2 ho hsz hths
        · rw [h]; exact objCond_bar3 ho hsz hths
        · rw [h]; exact objCond_bar1 hn1 hsz hths
        · rw [h]; exact objCond_warp0 hn1 hsz hths 0 (by decide)
        · rw [h]; exact objCond_warp0 hn1 hsz hths 1 (by decide)
        · rw [h]; exact objCond_warp0 hn1 hsz hths 2 (by decide)
        · rw [h]; exact objCond_warp0 hn1 hsz hths 3 (by decide)
        · rw [h]; exact objCond_warp0 hn1 hsz hths 4 (by decide)
        · rw [h]; exact objCond_warp0 hn1 hsz hths 5 (by decide)
        · rw [h]; exact objCond_warp0 hn1 hsz hths 6 (by decide)
        · rw [h]; exact objCond_warp0 hn1 hsz hths 7 (by decide)
        · rw [h]; exact objCond_warp0 hn1 hsz hths 8 (by decide)
        · rw [h]; exact objCond_warp0 hn1 hsz hths 9 (by decide)
        · rw [h]; exact objCond_warp0 hn1 hsz hths 10 (by decide)
        · rw [h]; exact objCond_warp0 hn1 hsz hths 11 (by decide)
        · rw [h]; exact objCond_warp01 ho hsz hths
        · rw [h]; exact objCond_warp2 ho hsz hths 4 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 ho hsz hths 5 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 ho hsz hths 6 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 ho hsz hths 7 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 ho hsz hths 8 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 ho hsz hths 9 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 ho hsz hths 10 (by decide) (by decide)
        · rw [h]; exact objCond_warp2 ho hsz hths 11 (by decide) (by decide)
        · rw [h]; exact objCond_warp3 ho hsz hths 4 (by decide) (by decide)
        · rw [h]; exact objCond_warp3 ho hsz hths 5 (by decide) (by decide)
        · rw [h]; exact objCond_warp3 ho hsz hths 6 (by decide) (by decide)
        · rw [h]; exact objCond_warp3 ho hsz hths 7 (by decide) (by decide)
        · rw [h]; exact objCond_warp3 ho hsz hths 8 (by decide) (by decide)
        · rw [h]; exact objCond_warp3 ho hsz hths 9 (by decide) (by decide)
        · rw [h]; exact objCond_warp3 ho hsz hths 10 (by decide) (by decide)
        · rw [h]; exact objCond_warp3 ho hsz hths 11 (by decide) (by decide)
      · push Not at hmem
        exact objCond_unused hn1 hths o h2 h3 hmem

/-! ## 5. Param Extraction & Master Hopper DLF Theorems -/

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

private theorem eval_eq_toInt_nz {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Spec.Layout.Expr} {z : ℤ}
    (h : (Spec.Lowering.eval binding params L M₀ (.eq a b)).bind Spec.Lowering.SrcValue.toInt = some z)
    (hz : z ≠ 0) :
    ∃ x : ℤ,
      (Spec.Lowering.eval binding params L M₀ a).bind Spec.Lowering.SrcValue.toInt = some x ∧
      (Spec.Lowering.eval binding params L M₀ b).bind Spec.Lowering.SrcValue.toInt = some x := by
  unfold Spec.Lowering.eval Spec.Lowering.intOp at h
  cases ha0 : Spec.Lowering.eval binding params L M₀ a with
  | none => simp [ha0, Bind.bind, Option.bind_eq_bind] at h
  | some va =>
    cases ha : va.toInt with
    | none => simp [ha0, ha, Bind.bind, Option.bind_eq_bind] at h
    | some x =>
      cases hb0 : Spec.Lowering.eval binding params L M₀ b with
      | none => simp [ha0, ha, hb0, Bind.bind, Option.bind_eq_bind] at h
      | some vb =>
        cases hb : vb.toInt with
        | none => simp [ha0, ha, hb0, hb, Bind.bind, Option.bind_eq_bind] at h
        | some y =>
          simp only [ha0, hb0, Bind.bind, Option.bind_eq_bind, Option.bind_some] at h
          rw [ha, hb] at h
          simp only [Option.bind_some, pure, Option.pure_def, Spec.Lowering.SrcValue.toInt, Option.some.injEq] at h
          by_cases hxy : x = y
          · exact ⟨x, by rw [Option.bind_some, ha], by rw [Option.bind_some, hb, hxy]⟩
          · simp [hxy] at h; exact absurd h.symm hz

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

theorem extract_param16 {L : Launch ℝ} {M₀ : Mem ℝ} {sz : (memSpec (𝕜 := ℝ)).Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀) :
    ∃ z16 : ℤ, MemRead.load L.param 16 .w32 = some (.int z16) ∧ 1 ≤ z16 ∧ z16 < 2 ^ 31 := by
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec,
    CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_sm90.FlashAttentionForwardSm90_spec,
    Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq', hPos', _⟩
  have hEq1 : (Spec.Lowering.eval binding params L M₀
      (.and (.eq (.get (.var "mK.shape") (.lit 1)) (.get (.var "mQ.shape") (.lit 1)))
        (.and (.eq (.get (.var "mK.shape") (.lit 0)) (.get (.var "mV.shape") (.lit 0)))
          (.and (.eq (.get (.var "mK.shape") (.lit 2)) (.get (.var "mV.shape") (.lit 2)))
            (.ite (.var "mCuSeqlensK") (.eq (.lit 0) (.lit 0))
              (.ite (.var "mPageTable") (.eq (.get (.var "mK.shape") (.lit 3)) (.get (.var "mV.shape") (.lit 3)))
                (.and (.eq (.get (.var "mK.shape") (.lit 3))
                        (.ite (.var "mCuSeqlensQ") ((.get (.var "mCuSeqlensQ.shape") (.lit 0)) - (.lit 1))
                          (.get (.var "mQ.shape") (.lit 3))))
                  (.eq (.get (.var "mV.shape") (.lit 3)) (.get (.var "mK.shape") (.lit 3)))))))))).bind Spec.Lowering.SrcValue.toInt = some 1 := by
    apply same_one_toInt_and
    simpa only [Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil,
      Spec.Layout.Expr.getElem_eq, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Lowering.absent_bool, Bool.false_eq_true, ↓reduceIte,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Spec.Lowering.srcValue_bool] using hEq' ()
  have hPos1 : (Spec.Lowering.eval binding params L M₀
      (.and (.ite (.var "mPageTable")
              (.and (.lt (.lit 0) (.get (.var "mV.shape") (.lit 0))) (.lt (.lit 0) (.get (.var "mV.shape") (.lit 3))))
              (.lt (.lit 0) (.get (.var "mV.shape") (.lit 0))))
        (.ite (.var "mCuSeqlensQ")
          (.lt (.lit 0) (.get (.var "mQ.shape") (.lit 0)))
          (.and (.lt (.lit 0) (.get (.var "mQ.shape") (.lit 0))) (.lt (.lit 0) (.get (.var "mQ.shape") (.lit 3))))))).bind Spec.Lowering.SrcValue.toInt = some 1 := by
    apply same_one_toInt_and
    simpa only [Spec.Lowering.Tolerance.holds_none, Spec.Lowering.Tolerance.elemHolds_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil,
      Spec.Layout.Expr.getElem_eq, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Lowering.absent_bool, Bool.false_eq_true, ↓reduceIte,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Nat.cast_zero, Nat.cast_ofNat,
      Spec.Lowering.srcValue_bool] using hPos' ()
  obtain ⟨_, ⟨y1, hy1, hy1_nz⟩⟩ := eval_and_toInt_nz hEq1 (by decide)
  obtain ⟨⟨zEq, hzEq, hzEq_nz⟩, _⟩ := eval_and_toInt_nz hy1 hy1_nz
  obtain ⟨xk, hxk, hxv⟩ := eval_eq_toInt_nz hzEq hzEq_nz
  obtain ⟨⟨zp, hzp, hzp_nz⟩, _⟩ := eval_and_toInt_nz hPos1 (by decide)
  have hPage : Spec.Lowering.eval binding params L M₀ (.var "mPageTable") = some (.int 0) := rfl
  have hPosV : (Spec.Lowering.eval binding params L M₀ (.lt (.lit 0) (.get (.var "mV.shape") (.lit 0)))).bind Spec.Lowering.SrcValue.toInt = some zp := by
    have hite : Spec.Lowering.eval binding params L M₀
        (.ite (.var "mPageTable")
          (.and (.lt (.lit 0) (.get (.var "mV.shape") (.lit 0))) (.lt (.lit 0) (.get (.var "mV.shape") (.lit 3))))
          (.lt (.lit 0) (.get (.var "mV.shape") (.lit 0)))) =
        Spec.Lowering.eval binding params L M₀ (.lt (.lit 0) (.get (.var "mV.shape") (.lit 0))) := by
      conv_lhs => unfold Spec.Lowering.eval
      rw [hPage]; rfl
    rwa [hite] at hzp
  have hV_str : ((Spec.Layout.Expr.var "mV.shape").get (.lit 0)).toString = "mV.shape[0]" := rfl
  have hV_val : binding "mV.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_2" 0 (.int .w32 true)) := rfl
  have hV_eval : Spec.Lowering.eval binding params L M₀ (.get (.var "mV.shape") (.lit 0)) =
      (MemRead.load L.param 32 .w32).bind (Spec.Lowering.SrcType.decode (.int .w32 true)) := by
    simp only [Spec.Lowering.eval, hV_str, hV_val, Option.isSome_some, ↓reduceIte,
      Spec.Lowering.srcVar, Spec.Lowering.read_eq,
      kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0.params,
      List.find?, Frontend.Param.name, Frontend.Param.offset, String.reduceBEq,
      Int.reduceAdd, Int.reduceLT, Int.toNat_zero, Nat.add_zero,
      Option.bind_eq_bind, Option.bind_some, Spec.Lowering.SrcType.ptxWidth]
    norm_num
  have hxk_pos : 0 < xk := by
    cases hload32 : MemRead.load L.param 32 .w32 with
    | none => rw [hV_eval, hload32] at hxv; simp at hxv
    | some v32 =>
      cases v32 with
      | int z32 =>
        have hv_eq : Spec.Lowering.eval binding params L M₀ (.get (.var "mV.shape") (.lit 0)) =
            some (.int (if z32 < 2 ^ (32 - 1) then z32 else z32 - 2 ^ 32)) := by
          rw [hV_eval, hload32]; rfl
        rw [hv_eq] at hxv
        simp only [Option.bind_some, Spec.Lowering.SrcValue.toInt, Option.some.injEq] at hxv
        have hlit0 : Spec.Lowering.eval binding params L M₀ (.lit 0) = some (.int 0) := rfl
        unfold Spec.Lowering.eval Spec.Lowering.cmpOp Spec.Lowering.intOp at hPosV
        simp only [hlit0, hv_eq, hxv, Bind.bind, Option.bind_eq_bind, Option.bind_some,
          Spec.Lowering.SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at hPosV
        by_cases h0 : (0 : ℤ) < xk
        · exact h0
        · simp [h0] at hPosV; exact absurd hPosV.symm hzp_nz
      | num _ _ => rw [hV_eval, hload32] at hxv; simp [Spec.Lowering.SrcType.decode] at hxv
      | pair _ _ => rw [hV_eval, hload32] at hxv; simp [Spec.Lowering.SrcType.decode] at hxv
  have hK_str : ((Spec.Layout.Expr.var "mK.shape").get (.lit 0)).toString = "mK.shape[0]" := rfl
  have hK_val : binding "mK.shape[0]" =
      some (.param "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0_param_1" 0 (.int .w32 true)) := rfl
  have hK_eval : Spec.Lowering.eval binding params L M₀ (.get (.var "mK.shape") (.lit 0)) =
      (MemRead.load L.param 16 .w32).bind (Spec.Lowering.SrcType.decode (.int .w32 true)) := by
    simp only [Spec.Lowering.eval, hK_str, hK_val, Option.isSome_some, ↓reduceIte,
      Spec.Lowering.srcVar, Spec.Lowering.read_eq,
      kernel_cutlass_kernel_flash_attncuteflash_fwd_sm90FlashAttentionForwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensorptrf32_gmem_o__0.params,
      List.find?, Frontend.Param.name, Frontend.Param.offset, String.reduceBEq,
      Int.reduceAdd, Int.reduceLT, Int.toNat_zero, Nat.add_zero,
      Option.bind_eq_bind, Option.bind_some, Spec.Lowering.SrcType.ptxWidth]
    norm_num
  cases hload : MemRead.load L.param 16 .w32 with
  | none => rw [hK_eval, hload] at hxk; simp at hxk
  | some v =>
    cases v with
    | int z16 =>
      have ⟨hlo, hhi⟩ := hL.2.2.2.2.2 16 .w32 z16 hload
      simp only [Width.bits] at hlo hhi
      rw [hK_eval, hload] at hxk
      simp only [Option.bind_some, Spec.Lowering.SrcType.decode, Width.bits,
        Spec.Lowering.SrcValue.toInt, Option.some.injEq] at hxk
      exact ⟨z16, rfl, by split_ifs at hxk <;> omega, by split_ifs at hxk <;> omega⟩
    | num _ _ => rw [hK_eval, hload] at hxk; simp [Spec.Lowering.SrcType.decode] at hxk
    | pair _ _ => rw [hK_eval, hload] at hxk; simp [Spec.Lowering.SrcType.decode] at hxk

end Helpers

/-- All six `SyncModel` conditions hold on `FlashAttentionForwardSm90`'s concrete `syncModel`
and `syncPlan` across every valid Hopper CTA launch satisfying `SafeTmaLaunch`. -/
theorem dlf_six_conditions :
    summary.AllCtasConditionsHold (memSpec (𝕜 := ℝ)) params binding SafeTmaLaunch := by
  intro L M₀ sz s i cuts cid hSafe hL _ _ hpre _ _
  obtain ⟨z16, hload16, hz_lo, hz_hi⟩ := extract_param16 hL hpre
  have hp16 : ∀ t, cutThreadEnv cuts L cid t (.param 16 .w32) = some (.int z16) := fun t => by
    simp [cutThreadEnv, withCutVal, threadEnv, hload16]
  have ho : OuterVals (cutThreadEnv cuts L cid 0) M₀ ((z16 + 127) / 128).toNat :=
    eval_outerVals (hp16 0) hz_lo hz_hi
  obtain ⟨hsz, hths⟩ := ths_spec hSafe hp16 hz_lo hz_hi
  have hper := fun o => perObj_conditions ho hsz hths o
  exact ⟨SyncModel.exact_of_at (fun o => (hper o).1),
    fun o => (hper o).2.1,
    fun o => (hper o).2.2.1,
    fun o => (hper o).2.2.2,
    noCircularWait_of_ths ho.hn1 hsz hths,
    summary.wellNumbered_of_dynamicCopyWg rfl L cid M₀ cuts⟩

/-- Concrete kernel-instantiated Deadlock-Freedom & Termination theorem for Hopper
`FlashAttentionForwardSm90` (`19ccf74341`): proves all six `SyncModel` conditions,
`DeadlockFree`, `Terminates`, and operational `SCTADeadlockFree` across all valid CTAs. -/
theorem dlf_all_ctas :
    summary.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding SafeTmaLaunch :=
  summary.allCtasDeadlockFree_of_conditions dlf_six_conditions

#print axioms dlf_six_conditions
#print axioms dlf_all_ctas

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm.«19ccf74341».DLF

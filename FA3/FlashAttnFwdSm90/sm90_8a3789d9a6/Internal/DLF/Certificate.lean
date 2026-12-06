import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DLF.Summary
import Reconstruct.DlfDrf.FwdPipe2D
import Reconstruct.DlfDrf.PipeBridge

/-! Standalone, `ProofCore`-only Deadlock-Freedom proof instantiating this kernel's
concrete `summary.syncModel` and `summary.syncPlan` across all valid launches
(zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf PtxSem.Symbolic.Reconstruct.DlfDrf.DlfSummary
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnFwdSm90INS1_25CollectiveMainloopFwdSm90ILi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi128EEENS7_ILi224EEESA_EEELi128ENS_12float_e4m3_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEENS1_21CollectiveEpilogueFwdINS6_IJSA_SA_SB_EEES9_NS_10bfloat16_tESF_Li256ELb0ELb0ELb0ELb1EEENS1_29StaticPersistentTileSchedulerILb0EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90 (FlashAttnFwdSm90_spec)

namespace FA_3.FlashAttnFwdSm90.«8a3789d9a6».DLF

/-- Launch safety precondition for `FlashAttnFwdSm90` (`8a3789d9a6`): standard `memSpec.pre`
together with `CudaLaunchFits` (giving 64-bit parameter load fit for `mainloop.ptr_pagetable`). -/
def FwdSafe (L : Launch ℝ) (M₀ : Mem ℝ) (_ : (memSpec (𝕜 := ℝ)).Sizes) : Prop :=
  (memSpec (𝕜 := ℝ)).pre L M₀ ∧ CudaLaunchFits (memSpec (𝕜 := ℝ)) L

/-! ## 1. Used-Object `SyncModel` 6-Condition Transport (`WellNumberedHB`) -/

theorem syncModel_conditionsHB_transport_used {T₁ T₂ : Nat}
    {M₁ : SyncModel T₁} {P₁ : SyncPlan T₁}
    {M₂ : SyncModel T₂} {P₂ : SyncPlan T₂}
    (hT : T₁ = T₂)
    (hprog : ∀ (t : Fin T₁), M₁.prog t = M₂.prog ⟨t.1, hT ▸ t.2⟩)
    (hnum : ∀ (t : Fin T₁) (i : Nat), P₁.num (t, i) = P₂.num (⟨t.1, hT ▸ t.2⟩, i))
    (hph : ∀ o, P₁.phases o = P₂.phases o)
    (hneed_pos : ∀ o J, 0 < M₁.need o J)
    (hneed_eq : ∀ o J, (∃ e, M₂.contribObj? e = some o) ∨ J < P₂.phases o → M₁.need o J = M₂.need o J)
    (hcond : M₂.Exact P₂ ∧ M₂.Enough P₂ ∧ M₂.NoEarlyArrival P₂ ∧
             M₂.NoLapping P₂ ∧ M₂.NoCircularWait P₂ ∧ M₂.WellNumberedHB P₂) :
    M₁.Exact P₁ ∧ M₁.Enough P₁ ∧ M₁.NoEarlyArrival P₁ ∧
    M₁.NoLapping P₁ ∧ M₁.NoCircularWait P₁ ∧ M₁.WellNumberedHB P₁ := by
  subst hT
  have hprogEq : M₁.prog = M₂.prog := funext hprog
  have hPEq : P₁ = P₂ := by
    cases P₁; cases P₂; congr 1
    · funext ⟨t, i⟩; exact hnum t i
    · funext o; exact hph o
  subst hPEq
  have hevEq : M₁.events = M₂.events := by simp [SyncModel.events, hprogEq]
  have hactEq : ∀ t i, M₁.act t i = M₂.act t i := fun t i => by simp [SyncModel.act, hprogEq]
  have hactAtEq : ∀ e, M₁.actAt e = M₂.actAt e := fun e => by simp [SyncModel.actAt, hactEq]
  have hcontribEq : ∀ e, M₁.contribObj? e = M₂.contribObj? e := fun e => by simp [SyncModel.contribObj?, hactAtEq]
  have hwaitEq : ∀ e, M₁.waitObj? e = M₂.waitObj? e := fun e => by simp [SyncModel.waitObj?, hactAtEq]
  have hamtEq : ∀ e, M₁.amount e = M₂.amount e := fun e => by simp [SyncModel.amount, hactAtEq]
  have hedgeEq : M₁.Edge P₁ = M₂.Edge P₁ := by
    funext x y; apply propext; constructor <;> intro h <;> cases h with
    | prog hlt => exact .prog (hprogEq ▸ hlt)
    | phase hc hw hn => exact .phase (hcontribEq _ ▸ hc) (hwaitEq _ ▸ hw) hn
  have haxEq : ∀ ts, M₁.Axioms P₁ ts ↔ M₂.Axioms P₁ ts := by
    intro ts; simp [SyncModel.Axioms, hedgeEq]
  have hbefEq : ∀ x y, M₁.Before P₁ x y ↔ M₂.Before P₁ x y := by
    intro x y; simp [SyncModel.Before, haxEq]
  obtain ⟨hE, hEn, hNEA, hNL, hNCW, hWN⟩ := hcond
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact
    { need_pos := hneed_pos
      contrib := fun o e hc => by
        rw [hamtEq]; exact hE.contrib o e (hcontribEq e ▸ hc)
      sum := fun o J hJ => by
        rw [hneed_eq o J (Or.inr hJ)]
        simpa only [hevEq, hcontribEq, hamtEq] using hE.sum o J hJ
      rest := fun o => by
        by_cases hc : ∃ e, M₂.contribObj? e = some o
        · rw [hneed_eq o (P₁.phases o) (Or.inl hc)]
          simpa only [hevEq, hcontribEq, hamtEq] using hE.rest o
        · have hemp : M₁.events.filter (fun e => M₁.contribObj? e = some o ∧ P₁.num e = P₁.phases o) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro e _ ⟨hce, _⟩; exact hc ⟨e, hcontribEq e ▸ hce⟩
          rw [hemp, Finset.sum_empty]; exact hneed_pos o (P₁.phases o) }
  · intro o e hw; exact hEn o e (hwaitEq e ▸ hw)
  · intro o x y hx hy hn
    rw [hbefEq]; exact hNEA o x y (hcontribEq x ▸ hx) (hcontribEq y ▸ hy) hn
  · intro o w hw hlt
    obtain ⟨y, hyc, hyn, hyb⟩ := hNL o w (hwaitEq w ▸ hw) hlt
    exact ⟨y, (hcontribEq y).symm ▸ hyc, hyn, (hbefEq _ _).mpr hyb⟩
  · obtain ⟨rk, hrk⟩ := hNCW
    exact ⟨rk, fun a b he => hrk a b (hedgeEq ▸ he)⟩
  · exact
    { parity := fun t i o p ha => by
        obtain ⟨hp, hprev⟩ := hWN.parity t i o p (hactEq t i ▸ ha)
        refine ⟨hp, hprev.imp id ?_⟩
        rintro ⟨j, hj, e, hwe, hle, hrt⟩
        exact ⟨j, hj, e, (hwaitEq e).symm ▸ hwe, hle, hedgeEq ▸ hrt⟩
      round := fun t i o ha => by
        obtain ⟨a, hi, ha', hn'⟩ := hWN.round t i o (hactEq t i ▸ ha)
        exact ⟨a, hi, (hactEq t (i - 1)).symm ▸ ha', hn'⟩ }

/-! ## 2. Concrete Launch Parameters & Core Arithmetic Lemmas -/

structure FwdParams where
  ctaidX     : Nat
  nctaidX    : Nat
  totalTiles : Nat
  p376       : ℤ
  p388       : ℤ
  p96        : ℤ
  klen       : Nat
  T          : Nat
  N          : Nat
  hcid_lt    : ctaidX < nctaidX
  hncta_lt   : nctaidX < 2147483648
  htot_lt    : totalTiles < 2147483648
  hsum_le    : (totalTiles : ℤ) + (nctaidX : ℤ) ≤ 2147483648
  hp376_r    : 0 ≤ p376 ∧ p376 < 2 ^ 64
  hp388_r    : 0 ≤ p388 ∧ p388 < 2147483648
  hp96_r     : 0 ≤ p96 ∧ p96 < 2147483648
  hklen_eq   : (klen : ℤ) = if p376 = 0 then p96 else p388 * p96
  hklen_pos  : 1 ≤ klen
  hklen_lt   : klen + 223 < 2147483648
  hT_def     : T = if ctaidX < totalTiles then (totalTiles - ctaidX + nctaidX - 1) / nctaidX else 0
  hN_def     : N = (klen + 223) / 224

theorem FwdParams.hT_lt (P : FwdParams) : P.T < 2147483648 := by
  have htot := P.htot_lt
  rw [P.hT_def]; split_ifs with h
  · have hpos : 0 < P.nctaidX := Nat.lt_of_le_of_lt (Nat.zero_le _) P.hcid_lt
    have h1 : (P.totalTiles - P.ctaidX + P.nctaidX - 1) / P.nctaidX ≤ P.totalTiles - P.ctaidX := by
      rw [Nat.div_le_iff_le_mul_add_pred hpos]
      have hmul : P.totalTiles - P.ctaidX ≤ P.nctaidX * (P.totalTiles - P.ctaidX) :=
        Nat.le_mul_of_pos_left _ hpos
      omega
    omega
  · omega

theorem FwdParams.hN_pos (P : FwdParams) : 1 ≤ P.N := by
  have := P.hklen_pos; rw [P.hN_def]; omega

theorem FwdParams.hN_small (P : FwdParams) : P.N < 9586981 := by
  have := P.hklen_lt; rw [P.hN_def]; omega

theorem FwdParams.hT_zero_iff (P : FwdParams) : P.T = 0 ↔ P.totalTiles ≤ P.ctaidX := by
  rw [P.hT_def]; split_ifs with h
  · have hpos : 0 < P.nctaidX := Nat.lt_of_le_of_lt (Nat.zero_le _) P.hcid_lt
    have hge : 1 ≤ (P.totalTiles - P.ctaidX + P.nctaidX - 1) / P.nctaidX := by
      rw [Nat.le_div_iff_mul_le hpos]; omega
    omega
  · constructor <;> intro _ <;> omega

theorem FwdParams.hN_one_iff (P : FwdParams) : P.N = 1 ↔ P.klen < 225 := by
  have := P.hklen_pos; rw [P.hN_def]; omega

theorem toSigned_w32_eq {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2147483648) : toSigned .w32 z = z := by
  unfold toSigned Width.bits; norm_num; omega

theorem toSigned_w64_eq {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ 63) : toSigned .w64 z = z := by
  unfold toSigned Width.bits; norm_num; omega

theorem toSigned_w32_mod {z : ℤ} (h0 : -2147483648 ≤ z) (h1 : z < 2147483648) :
    toSigned .w32 (z % 2 ^ 32) = z := by
  unfold toSigned Width.bits; norm_num
  by_cases hz : 0 ≤ z
  · have hm : z % 4294967296 = z := Int.emod_eq_of_lt hz (by omega)
    rw [hm]; split_ifs <;> omega
  · have hm : z % 4294967296 = z + 4294967296 := by omega
    rw [hm]; split_ifs <;> omega

theorem toSigned_w64_mod {z : ℤ} (h0 : -(2 ^ 63) ≤ z) (h1 : z < 2 ^ 63) :
    toSigned .w64 (z % 2 ^ 64) = z := by
  unfold toSigned Width.bits; norm_num
  by_cases hz : 0 ≤ z
  · have hm : z % 18446744073709551616 = z := Int.emod_eq_of_lt hz (by omega)
    rw [hm]; split_ifs <;> omega
  · have hm : z % 18446744073709551616 = z + 18446744073709551616 := by omega
    rw [hm]; split_ifs <;> omega

theorem magic_div224_steps {x : ℤ} (hx0 : 224 ≤ x) (hx1 : x < 2147483648) :
    let mh := (x * (-1840700269) / 2 ^ 32) % 2 ^ 32;
    let t29 := (toSigned .w32 mh + toSigned .w32 x) % 2 ^ 32;
    t29 = (x * 2454267027 / 2 ^ 32) % 2 ^ 32 ∧
    (toSigned .w32 t29 / 2 ^ 7) % 2 ^ 32 = x / 224 ∧
    ((t29 % 2 ^ 32) / 2 ^ 31) % 2 ^ 32 = 0 := by
  dsimp only
  have hp32 : (2 : ℤ) ^ 32 = 4294967296 := by norm_num
  have hp31 : (2 : ℤ) ^ 31 = 2147483648 := by norm_num
  have hp7  : (2 : ℤ) ^ 7 = 128 := by norm_num
  rw [hp32, hp31, hp7]
  have hts_x : toSigned .w32 x = x := toSigned_w32_eq (by omega) hx1
  have hq1_lo : -2147483648 < x * (-1840700269) / 4294967296 := by omega
  have hq1_hi : x * (-1840700269) / 4294967296 < 0 := by omega
  have hmh_ts : toSigned .w32 ((x * (-1840700269) / 4294967296) % 4294967296) =
      x * (-1840700269) / 4294967296 := by
    have := toSigned_w32_mod (z := x * (-1840700269) / 4294967296) (by omega) (by omega)
    simpa [hp32] using this
  have ht29_eq : x * (-1840700269) / 4294967296 + x = x * 2454267027 / 4294967296 := by
    have h1 : x * 2454267027 = x * (-1840700269) + x * 4294967296 := by ring
    rw [h1, Int.add_mul_ediv_right _ _ (by norm_num)]
  have ht29_0 : 0 ≤ x * 2454267027 / 4294967296 := by omega
  have ht29_hi : x * 2454267027 / 4294967296 < 2147483648 := by omega
  have ht29_mod : (x * 2454267027 / 4294967296) % 4294967296 = x * 2454267027 / 4294967296 :=
    Int.emod_eq_of_lt ht29_0 (by omega)
  have ht29_ts : toSigned .w32 (x * 2454267027 / 4294967296) = x * 2454267027 / 4294967296 :=
    toSigned_w32_eq ht29_0 ht29_hi
  have hdiv : (x * 2454267027 / 4294967296) / 128 = x / 224 := by
    rw [Int.ediv_ediv_of_nonneg (by norm_num)]
    have hmul : (4294967296 : ℤ) * 128 = 549755813888 := by norm_num
    rw [hmul]; omega
  rw [hts_x, hmh_ts, ht29_eq]
  refine ⟨rfl, ?_, ?_⟩
  · rw [ht29_mod, ht29_ts, hdiv]; exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [ht29_mod, ht29_mod, Int.ediv_eq_zero_of_lt ht29_0 ht29_hi]; rfl

theorem sum_stagePhases (N K : Nat) (s : Nat) (hs : s < 2) :
    (List.range K).foldl (init := (0 : ℤ))
      (fun acc j => acc + (if (j * N) % 2 = s then ((N : ℤ) + 1) / 2 else (N : ℤ) / 2)) =
    ((K * N + (1 - s) : Nat) : ℤ) / 2 := by
  have hgo : ∀ (init : ℤ) (K : Nat),
      (List.range K).foldl (init := init)
        (fun acc j => acc + (if (j * N) % 2 = s then ((N : ℤ) + 1) / 2 else (N : ℤ) / 2)) =
      init + ((K * N + (1 - s) : Nat) : ℤ) / 2 := by
    intro init K
    induction K generalizing init with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      have : s = 0 ∨ s = 1 := by omega
      rcases this with rfl | rfl <;> omega
    | succ K ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      have hmul : ((K + 1) * N : Nat) = K * N + N := by ring
      rw [hmul]; push_cast
      have : s = 0 ∨ s = 1 := by omega
      rcases this with rfl | rfl <;> split_ifs <;> omega
  simpa using hgo 0 K

/-! ## 3. Abstract Evaluator `AVal` / `ACtx` / `evalA` -/

inductive AVal where
  | const (z : ℤ)
  | anyInt
  | ctaidX | nctaidX | totalTiles | ctaPlusNcta32 | ctaPlusNcta64 | remTiles | nctaMinus1 | t3Term | quotTiles
  | klen | klen223 | mulHiRaw | t29Val | shrS7 | shrU31 | nMinus2 | nMinus2_64
  | le0K | le0T | bitNot (p : Nat)
  | lin (aT aN aK aM aB aB0 c : ℤ)
  | half (cB cB0 cM cN d : ℤ)
  deriving DecidableEq, Repr

structure ACtx where
  isT0     : Bool := false
  isN1     : Bool := false
  hasNMod4 : Bool := true
  hasKMod2 : Bool := true
  hasEnd   : Bool := true
  hasIter0 : Bool := false
  hasIter1 : Bool := false
  carMode  : Nat := 0
  hasBound : Bool := false
  nMod4    : Nat := 0
  kMod2    : Nat := 0
  b0Mod4   : Nat := 0
  mMod4    : Nat := 0
  bEndMod4 : Nat := 0
  tMod2    : Nat := 0
  tidZero  : Bool := true
  jNMod2   : Nat := 0
  deriving DecidableEq, Repr

def mkLin (ctx : ACtx) (aT aN aK aM aB aB0 c : ℤ) : AVal :=
  let (aT, aB) := if ctx.isT0 then (0, 0) else (aT, aB)
  let (aT, aN, aK, aB, aB0, c) :=
    if ctx.isN1 then (aT + aB, 0, aK + aB0, 0, 0, c + aN)
    else (aT, aN, aK, aB, aB0, c)
  if aT == 0 && aN == 0 && aK == 0 && aM == 0 && aB == 0 && aB0 == 0 then .const c
  else .lin aT aN aK aM aB aB0 c

def mkHalf (ctx : ACtx) (cB cB0 cM cN cOff d : ℤ) : AVal :=
  let p : ℤ := (cB * ctx.bEndMod4 + cB0 * ctx.b0Mod4 + cM * ctx.mMod4 + cN * ctx.nMod4) % 2
  let shift : ℤ := (p + cOff) / 2
  if cB == 0 && cB0 == 0 && cM == 0 && cN == 0 then .const (cOff / 2 + d)
  else if cB == 0 && cB0 == 0 && cM == 0 && cN == 1 && ctx.isN1 then .const (shift + d)
  else if cB == 1 && cB0 == 0 && cM == 0 && cN == 0 && ctx.isT0 then .const (cOff / 2 + d)
  else .half cB cB0 cM cN (d + shift)

def AVal.toLin? : AVal → Option (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
  | .const c => some (0, 0, 0, 0, 0, 0, c)
  | .lin aT aN aK aM aB aB0 c => some (aT, aN, aK, aM, aB, aB0, c)
  | _ => none

def AVal.toConst? : AVal → Option ℤ
  | .const c => some c
  | _ => none

def AVal.toHalf? : AVal → Option (ℤ × ℤ × ℤ × ℤ × ℤ)
  | .half cB cB0 cM cN d => some (cB, cB0, cM, cN, d)
  | _ => none

def AVal.mod2? (ctx : ACtx) : AVal → Option Nat
  | .const z => some (z % 2).toNat
  | .lin aT aN aK aM aB aB0 c =>
    if ((aT != 0 || aB != 0) && !ctx.hasEnd) || (aK != 0 && !ctx.hasKMod2) then none
    else
      let v : ℤ := aT * ctx.tMod2 + aN * ctx.nMod4 + aK * ctx.kMod2 + aM * ctx.mMod4 +
                   aB * ctx.bEndMod4 + aB0 * ctx.b0Mod4 + c
      some (v % 2).toNat
  | _ => none

def AVal.mod4? (ctx : ACtx) : AVal → Option Nat
  | .const z => some (z % 4).toNat
  | .lin aT aN aK aM aB aB0 c =>
    if aT != 0 || aK != 0 || (aN != 0 && !ctx.hasNMod4) || (aB != 0 && !ctx.hasEnd) then none
    else
      let v : ℤ := aN * ctx.nMod4 + aM * ctx.mMod4 + aB * ctx.bEndMod4 + aB0 * ctx.b0Mod4 + c
      some (v % 4).toNat
  | _ => none

def AVal.ediv2? (ctx : ACtx) : AVal → Option AVal
  | .const z => some (.const (z / 2))
  | .lin aT aN aK aM aB aB0 c =>
    if aT == 0 && aK == 0 && (aB == 0 || ctx.hasEnd) &&
       (aN == 0 || aN == 1) && (aM == 0 || aM == 1) && (aB == 0 || aB == 1) && (aB0 == 0 || aB0 == 1) then
      some (mkHalf ctx aB aB0 aM aN c 0)
    else none
  | _ => none

def AVal.add? (ctx : ACtx) (a b : AVal) : Option AVal :=
  match a.toHalf?, b.toHalf? with
  | some (cB, cB0, cM, cN, d), none =>
    match b.toConst? with
    | some y => some (.half cB cB0 cM cN (d + y))
    | none => none
  | none, some (cB, cB0, cM, cN, d) =>
    match a.toConst? with
    | some x => some (.half cB cB0 cM cN (d + x))
    | none => none
  | some (cB1, cB01, cM1, cN1, d1), some (cB2, cB02, cM2, cN2, d2) =>
    if cB1 == 0 && cB01 == 1 && cM1 == 0 && cN1 == 0 && cB2 == 0 && cB02 == 0 && cM2 == 1 && cN2 == 0 then
      let corr : ℤ := if ctx.b0Mod4 % 2 == 1 && ctx.mMod4 % 2 == 1 then -1 else 0
      some (.half 0 1 1 0 (d1 + d2 + corr))
    else if cB1 == 0 && cB01 == 1 && cM1 == 0 && cN1 == 0 && cB2 == 0 && cB02 == 0 && cM2 == 0 && cN2 == 1 then
      let corr : ℤ := if ctx.b0Mod4 % 2 == 1 && ctx.nMod4 % 2 == 1 then -1 else 0
      some (.half 0 1 0 1 (d1 + d2 + corr))
    else none
  | none, none =>
    match a.toLin?, b.toLin? with
    | some (a1,a2,a3,a4,a5,a6,a7), some (b1,b2,b3,b4,b5,b6,b7) =>
      some (mkLin ctx (a1+b1) (a2+b2) (a3+b3) (a4+b4) (a5+b5) (a6+b6) (a7+b7))
    | _, _ => none

def AVal.sub? (ctx : ACtx) (a b : AVal) : Option AVal :=
  match b.toLin? with
  | some (b1, b2, b3, b4, b5, b6, b7) => a.add? ctx (mkLin ctx (-b1) (-b2) (-b3) (-b4) (-b5) (-b6) (-b7))
  | none => none

def AVal.isSmallU31 (ctx : ACtx) : AVal → Bool
  | .const z => decide (0 ≤ z ∧ z < 1073741824)
  | .lin aT aN aK aM aB aB0 c =>
    decide (aB = 0 ∧ aB0 = 0 ∧
      0 ≤ aT ∧ aT ≤ 1 ∧ 0 ≤ aN ∧ aN ≤ 2 ∧ 0 ≤ aK ∧ aK ≤ 1 ∧ 0 ≤ aM ∧ aM ≤ 2 ∧
      ((aT = 0 ∧ aK = 0) ∨ (aN = 0 ∧ aM = 0 ∧ aT + aK ≤ 1 ∧ c = 0)) ∧
      (0 ≤ c ∨ (aN ≥ 1 ∧ -1 ≤ c) ∨ (aN ≥ 1 ∧ !ctx.isN1 ∧ -2 ≤ c)) ∧ c ≤ 16)
  | _ => false

def AVal.isSmallU63 (ctx : ACtx) : AVal → Bool
  | .const z => decide (0 ≤ z ∧ z < 1073741824)
  | .lin aT aN aK aM aB aB0 c =>
    decide (0 ≤ aT ∧ aT ≤ 2 ∧ 0 ≤ aN ∧ aN ≤ 2 ∧ 0 ≤ aK ∧ aK ≤ 2 ∧ 0 ≤ aM ∧ aM ≤ 2 ∧
      0 ≤ aB ∧ aB ≤ 2 ∧ 0 ≤ aB0 ∧ aB0 ≤ 2 ∧
      (0 ≤ c ∨ (aN ≥ 1 ∧ -1 ≤ c) ∨ (aN ≥ 1 ∧ !ctx.isN1 ∧ -2 ≤ c)) ∧ c ≤ 16)
  | _ => false

def klenSelpTerm : SymTerm :=
  .app3 .selp (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 376 .w64)) (.const 0))
    (.const 1) (.var (.param 388 .w32))

def evalA1 (ctx : ACtx) (f : Fn1) (va : AVal) : Option AVal :=
  match f with
  | .pnot =>
    if va == .const 0 then some (.const 1)
    else if va == .const 1 then some (.const 0)
    else none
  | .iun .not ty =>
    if ty == { basic := .b, width := .w32 } && va.isSmallU31 ctx then
      (va.mod2? ctx).map fun p => .bitNot p
    else none
  | .cvt ss st sd dt dw =>
    if ss && st == .w32 && !sd && dt == .w64 && dw == .w64 then
      if va == .ctaPlusNcta32 then some .ctaPlusNcta64
      else if va == .totalTiles then some .totalTiles
      else if va == .nMinus2 then some .nMinus2_64
      else none
    else none
  | _ => none

def evalA2IBin (ctx : ACtx) (op : IBin) (ty : ITy) (va vb : AVal) : Option AVal :=
  match op with
  | .add =>
    if ty.width == .w32 && va == .ctaidX && vb == .nctaidX then some .ctaPlusNcta32
    else if ty.width == .w64 && va == .remTiles && vb == .nctaMinus1 then some .t3Term
    else if ty.width == .w32 && va == .klen && vb == .const 223 then some .klen223
    else if ty.width == .w32 && va == .mulHiRaw && vb == .klen223 then some .t29Val
    else if ty.width == .w32 && va == .shrS7 && vb == .shrU31 then some (mkLin ctx 0 1 0 0 0 0 0)
    else if ty.width == .w32 && va == .lin 0 1 0 0 0 0 0 && vb == .const 4294967294 then some .nMinus2
    else if ty.width == .w32 && ctx.isN1 && va == .const 1 && vb == .const 4294967294 then some .nMinus2
    else if ty.width == .w64 && va == .quotTiles && vb == .const 1 then
      if ctx.isT0 then some .anyInt else some (mkLin ctx 1 0 0 0 0 0 0)
    else if ty.width == .w32 && va.isSmallU31 ctx && vb.isSmallU31 ctx then
      match va.add? ctx vb with
      | some vr => if vr.isSmallU31 ctx then some vr else none
      | none => none
    else if ty.width == .w64 && va.isSmallU63 ctx && vb.isSmallU63 ctx then
      match va.add? ctx vb with
      | some vr => if vr.isSmallU63 ctx then some vr else none
      | none => none
    else none
  | .sub =>
    if ty.width == .w64 && va == .totalTiles && vb == .ctaPlusNcta64 then some .remTiles
    else if ty.width == .w64 && va == .nctaidX && vb == .const 1 then some .nctaMinus1
    else if ty.width == .w64 && va.isSmallU63 ctx && (vb == .const 1 || vb == .const 2) then
      match va.sub? ctx vb with
      | some vr => if vr.isSmallU63 ctx then some vr else none
      | none => none
    else none
  | .div =>
    if ty == { basic := .s, width := .w64 } && va == .t3Term && vb == .nctaidX then some .quotTiles
    else if ty == { basic := .u, width := .w32 } then
      match va.toConst?, vb.toConst? with
      | some x, some y => if y > 0 && x ≥ 0 && x < 256 then some (.const (x / y)) else none
      | _, _ => none
    else none
  | .max =>
    if ty == { basic := .s, width := .w64 } && va == .const 0 then
      if vb == .quotTiles then some .quotTiles
      else if vb == .nMinus2_64 then
        if ctx.isN1 then some (.const 0) else some (mkLin ctx 0 1 0 0 0 0 (-2))
      else none
    else none
  | .mulHi =>
    if ty == { basic := .s, width := .w32 } && va == .klen223 && vb == .const 2454267027 then some .mulHiRaw
    else none
  | .mulLo =>
    if ty == { basic := .s, width := .w32 } && vb == .const 1 && va.isSmallU31 ctx then some va
    else none
  | .rem =>
    if ty == { basic := .u, width := .w32 } && va.isSmallU31 ctx then
      if vb == .const 2 then (va.mod2? ctx).map fun r => .const r
      else if vb == .const 4 then (va.mod4? ctx).map fun r => .const r
      else none
    else none
  | .and =>
    if vb == .const 1 then
      match va with
      | .bitNot p => if ty == { basic := .b, width := .w32 } then some (.const (if p % 2 == 0 then 1 else 0)) else none
      | _ => if (ty.width == .w32 || ty.width == .w64) && va.isSmallU31 ctx then (va.mod2? ctx).map fun r => .const r else none
    else none
  | .xor =>
    if ty == { basic := .b, width := .w32 } then
      match va.toConst?, vb.toConst? with
      | some x, some y =>
        if (x == 0 || x == 1) && (y == 0 || y == 1) then some (.const (if x == y then 0 else 1)) else none
      | _, _ => none
    else none
  | _ => none

def evalA2 (ctx : ACtx) (f : Fn2) (va vb : AVal) : Option AVal :=
  match f with
  | .ibin op ty => evalA2IBin ctx op ty va vb
  | .setp cmp ty =>
    if cmp == .ge && ty == { basic := .s, width := .w32 } && va == .ctaidX && vb == .totalTiles then
      some (.const (if ctx.isT0 then 1 else 0))
    else if cmp == .lt && ty == { basic := .s, width := .w32 } && va == .klen && vb == .const 225 then
      some (.const (if ctx.isN1 then 1 else 0))
    else if cmp == .le && ty == { basic := .s, width := .w64 } && va == .const 0 && vb == .lin 0 0 1 0 0 0 0 then
      some (.const 1)
    else if cmp == .lt && ty == { basic := .s, width := .w64 } && va == .const 0 && vb == .lin 1 0 0 0 0 0 0 then
      some (.const (if ctx.isT0 then 0 else 1))
    else if cmp == .lt && ty == { basic := .s, width := .w64 } && va == .const 0 && vb == .anyInt then
      some .anyInt
    else if cmp == .eq && (ty.width == .w32 || ty.width == .w64) then
      match va.toConst?, vb.toConst? with
      | some x, some y =>
        if decide (0 ≤ x ∧ x < 256 ∧ 0 ≤ y ∧ y < 256) then some (.const (if x == y then 1 else 0)) else none
      | _, _ => none
    else none
  | .zcmp cmp =>
    if cmp == .le then
      if va == .lin 0 0 1 0 0 0 0 && vb == .const 0 then some .le0K
      else if va == .lin 1 0 0 0 0 0 0 && vb == .const 0 then some .le0T
      else
        match va.toConst?, vb.toConst? with
        | some x, some y => some (.const (if x ≤ y then 1 else 0))
        | _, _ => none
    else none
  | .pbin op =>
    if op == .and then
      if va == .const 0 && vb == .anyInt then some (.const 0)
      else
        match va.toConst?, vb.toConst? with
        | some x, some y =>
          if (x == 0 || x == 1) && (y == 0 || y == 1) then some (.const (if x == 1 && y == 1 then 1 else 0)) else none
        | _, _ => none
    else none
  | .shr ty =>
    if ty == { basic := .s, width := .w32 } && va == .t29Val && vb == .const 7 then some .shrS7
    else if ty == { basic := .u, width := .w32 } && va == .t29Val && vb == .const 31 then some .shrU31
    else none
  | .shl ty =>
    if ty == { basic := .b, width := .w32 } && vb == .const 3 then
      match va.toConst? with
      | some x => if 0 ≤ x && x < 16 then some (.const (x * 8)) else none
      | none => none
    else none
  | .zbin op zty =>
    if zty != .int then none
    else match op with
    | .add => va.add? ctx vb
    | .sub => va.sub? ctx vb
    | .mul =>
      match va.toLin?, vb.toLin? with
      | some (a1, a2, a3, a4, a5, a6, a7), some (b1, b2, b3, b4, b5, b6, b7) =>
        if a1 == 0 && a2 == 0 && a3 == 0 && a4 == 0 && a5 == 0 && a6 == 0 then
          some (mkLin ctx (a7*b1) (a7*b2) (a7*b3) (a7*b4) (a7*b5) (a7*b6) (a7*b7))
        else if b1 == 0 && b2 == 0 && b3 == 0 && b4 == 0 && b5 == 0 && b6 == 0 then
          some (mkLin ctx (b7*a1) (b7*a2) (b7*a3) (b7*a4) (b7*a5) (b7*a6) (b7*a7))
        else if a1 == 1 && a2 == 0 && a3 == 0 && a4 == 0 && a5 == 0 && a6 == 0 && a7 == 0 &&
                b1 == 0 && b2 == 1 && b3 == 0 && b4 == 0 && b5 == 0 && b6 == 0 then
          some (mkLin ctx b7 0 0 0 1 0 0)
        else if b1 == 1 && b2 == 0 && b3 == 0 && b4 == 0 && b5 == 0 && b6 == 0 && b7 == 0 &&
                a1 == 0 && a2 == 1 && a3 == 0 && a4 == 0 && a5 == 0 && a6 == 0 then
          some (mkLin ctx a7 0 0 0 1 0 0)
        else if a1 == 0 && a3 == 0 && a4 == 0 && a5 == 0 && a6 == 0 &&
                b1 == 0 && b2 == 0 && b3 == 1 && b4 == 0 && b5 == 0 && b6 == 0 && b7 == 0 then
          some (mkLin ctx 0 0 a7 0 0 a2 0)
        else if b1 == 0 && b3 == 0 && b4 == 0 && b5 == 0 && b6 == 0 &&
                a1 == 0 && a2 == 0 && a3 == 1 && a4 == 0 && a5 == 0 && a6 == 0 && a7 == 0 then
          some (mkLin ctx 0 0 b7 0 0 b2 0)
        else none
      | _, _ => none
    | .ediv => if vb == .const 2 then va.ediv2? ctx else none
    | _ => none
  | _ => none

def evalA : SymTerm → ACtx → Option AVal
  | .const z, _ => some (.const z)
  | .var v, ctx =>
    match v with
    | .sreg .ctaidX => some .ctaidX
    | .sreg .nctaidX => some .nctaidX
    | .param off w => if off == 2276 && w == .w32 then some .totalTiles else none
    | .tmapBytes off =>
      if off == 448 then some (.const 16384)
      else if off == 640 then some (.const 28672)
      else if off == 832 then some (.const 28672)
      else none
    | .tid => if ctx.tidZero then some (.const 0) else none
    | .iter d =>
      if d == 0 && ctx.hasIter0 then some (mkLin ctx 0 0 1 0 0 0 0)
      else if d == 1 && ctx.hasIter1 then some (mkLin ctx 0 0 0 1 0 0 0)
      else none
    | _ => none
  | .unknown, _ => none
  | .app1 f a, ctx =>
    match evalA a ctx with
    | some va => evalA1 ctx f va
    | none => none
  | .app2 f a b, ctx =>
    match f with
    | .carried s c idx =>
      if symTermEq a (.const 0) && symTermEq b (.const 0) then
        if ctx.carMode != 0 then none
        else if s == 2988 && c == 3 && idx == 9010 then some (.const 0)
        else if s == 2988 && c == 3 && idx == 9011 then some (.const 1)
        else if s == 285 && c == 3 && idx == 8987 then some (.const 0)
        else if s == 285 && c == 3 && idx == 8988 then some (.const 0)
        else none
      else if symTermEq a (.const 0) && symTermEq b (.var (.iter 0)) then
        if !ctx.hasIter0 then none
        else if s == 2988 && c == 3 && idx == 9010 && (ctx.carMode == 0 || ctx.carMode == 1) then
          some (.const (ctx.b0Mod4 % 2))
        else if s == 2988 && c == 3 && idx == 9011 && (ctx.carMode == 0 || ctx.carMode == 1) then
          some (.const ((1 + ctx.b0Mod4 / 2) % 2))
        else if s == 285 && c == 3 && idx == 8987 && (ctx.carMode == 0 || ctx.carMode == 2) then
          some (.const (ctx.b0Mod4 % 2))
        else if s == 285 && c == 3 && idx == 8988 && (ctx.carMode == 0 || ctx.carMode == 2) then
          some (.const ((ctx.b0Mod4 / 2) % 2))
        else none
      else if symTermEq a (.const 0) && symTermEq b (.var (.bound 900000)) then
        if ctx.carMode == 0 && ctx.hasBound then
          if s == 2988 && c == 3 && idx == 9010 then some (.const (ctx.jNMod2 % 2))
          else if s == 285 && c == 3 && idx == 8987 then some (.const (ctx.jNMod2 % 2))
          else none
        else none
      else
        match evalA a ctx, evalA b ctx with
        | some va, some vb =>
          if va == .const 0 && vb == .lin 1 0 0 0 0 0 0 && ctx.carMode == 0 && ctx.hasEnd then
            if s == 2988 && c == 3 && idx == 9010 then some (.const (ctx.bEndMod4 % 2))
            else if s == 2988 && c == 3 && idx == 9011 then some (.const ((1 + ctx.bEndMod4 / 2) % 2))
            else none
          else none
        | _, _ => none
    | .ibin .mulLo { basic := .s, width := .w32 } =>
      if symTermEq a klenSelpTerm && symTermEq b (.var (.param 96 .w32)) then some .klen
      else
        match evalA a ctx, evalA b ctx with
        | some va, some vb => evalA2IBin ctx .mulLo { basic := .s, width := .w32 } va vb
        | _, _ => none
    | _ =>
      match evalA a ctx, evalA b ctx with
      | some va, some vb => evalA2 ctx f va vb
      | _, _ => none
  | .app3 f a b c, ctx =>
    match f with
    | .selp =>
      match evalA a ctx with
      | some va =>
        if va == .const 1 then evalA b ctx
        else if va == .const 0 then evalA c ctx
        else if va == .le0K then
          if evalA b ctx == some (.const 0) then
            match (evalA c ctx).bind AVal.toLin? with
            | some (c1, c2, aK, c4, c5, aB0, c7) =>
              if c1 == 0 && c2 == 0 && c4 == 0 && c5 == 0 && c7 == 0 then some (mkLin ctx 0 0 aK 0 0 aB0 0) else none
            | none => none
          else none
        else if va == .le0T then
          if evalA b ctx == some (.const 0) then
            match (evalA c ctx).bind AVal.toLin? with
            | some (aT, c2, c3, c4, aB, c6, c7) =>
              if c2 == 0 && c3 == 0 && c4 == 0 && c6 == 0 && c7 == 0 then some (mkLin ctx aT 0 0 0 aB 0 0) else none
            | none => none
          else none
        else none
      | none => none
    | .reduce .iadd 900000 =>
      if ctx.carMode != 0 then none
      else if evalA a ctx == some (.const 0) then
        match evalA b ctx with
        | some vHi =>
          let r0 := evalA c { ctx with hasBound := true, jNMod2 := 0 }
          let r1 := evalA c { ctx with hasBound := true, jNMod2 := 1 }
          let exp0 := mkHalf ctx 0 0 0 1 1 0
          let exp1 := mkHalf ctx 0 0 0 1 0 0
          if r0 == some exp0 && r1 == some exp1 then
            if vHi == .lin 0 0 1 0 0 0 0 then some (mkHalf ctx 0 1 0 0 1 0)
            else if vHi == .lin 1 0 0 0 0 0 0 && ctx.hasEnd then some (mkHalf ctx 1 0 0 0 1 0)
            else none
          else if r0 == some exp1 && r1 == some exp0 then
            if vHi == .lin 0 0 1 0 0 0 0 then some (mkHalf ctx 0 1 0 0 0 0)
            else if vHi == .lin 1 0 0 0 0 0 0 && ctx.hasEnd then some (mkHalf ctx 1 0 0 0 0 0)
            else none
          else none
        | none => none
      else none
    | _ => none

def AVal.Satisfies (P : FwdParams) (k m : Nat) : AVal → ℤ → Prop
  | .const c, z => z = c
  | .anyInt, _ => True
  | .ctaidX, z => z = (P.ctaidX : ℤ)
  | .nctaidX, z => z = (P.nctaidX : ℤ)
  | .totalTiles, z => z = (P.totalTiles : ℤ)
  | .ctaPlusNcta32, z => z = ((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32
  | .ctaPlusNcta64, z => z = (toSigned .w32 (((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32)) % 2 ^ 64
  | .remTiles, z => z = ((P.totalTiles : ℤ) - toSigned .w32 (((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32)) % 2 ^ 64
  | .nctaMinus1, z => z = (P.nctaidX : ℤ) - 1
  | .t3Term, z => z = ((P.totalTiles : ℤ) - toSigned .w32 (((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32) + ((P.nctaidX : ℤ) - 1)) % 2 ^ 64
  | .quotTiles, z => if P.T = 0 then True else z = (P.T : ℤ) - 1
  | .klen, z => z = (P.klen : ℤ)
  | .klen223, z => z = (P.klen : ℤ) + 223
  | .mulHiRaw, z => z = (((P.klen : ℤ) + 223) * (-1840700269) / 2 ^ 32) % 2 ^ 32
  | .t29Val, z => z = (((P.klen : ℤ) + 223) * 2454267027 / 2 ^ 32) % 2 ^ 32
  | .shrS7, z => z = (P.N : ℤ)
  | .shrU31, z => z = 0
  | .nMinus2, z => z = ((P.N : ℤ) - 2) % 2 ^ 32
  | .nMinus2_64, z => z = ((P.N : ℤ) - 2) % 2 ^ 64
  | .le0K, z => z = if (k : ℤ) ≤ 0 then 1 else 0
  | .le0T, z => z = if (P.T : ℤ) ≤ 0 then 1 else 0
  | .bitNot p, z => 0 ≤ z ∧ z < 4294967296 ∧ z % 2 = if p % 2 = 0 then 1 else 0
  | .lin aT aN aK aM aB aB0 c, z =>
      z = aT * (P.T : ℤ) + aN * (P.N : ℤ) + aK * (k : ℤ) + aM * (m : ℤ) +
          aB * ((P.T * P.N : Nat) : ℤ) + aB0 * ((k * P.N : Nat) : ℤ) + c
  | .half cB cB0 cM cN d, z =>
      z = (cB * ((P.T * P.N : Nat) : ℤ) + cB0 * ((k * P.N : Nat) : ℤ) +
           cM * (m : ℤ) + cN * (P.N : ℤ)) / 2 + d

structure ACtxMatches (P : FwdParams) (k m tid : Nat) (ctx : ACtx) : Prop where
  hisT0     : ctx.isT0 = decide (P.T = 0)
  hisN1     : ctx.isN1 = decide (P.N = 1)
  hnMod2    : ctx.nMod4 % 2 = P.N % 2
  hnMod4    : ctx.hasNMod4 = true → ctx.nMod4 % 4 = P.N % 4
  hkMod2    : ctx.hasKMod2 = true → ctx.kMod2 % 2 = k % 2
  hb0Mod4   : ctx.b0Mod4 % 4 = (k * P.N) % 4
  hmMod4    : ctx.mMod4 % 4 = m % 4
  hbEndMod4 : ctx.hasEnd = true → ctx.bEndMod4 % 4 = (P.T * P.N) % 4
  htMod2    : ctx.hasEnd = true → ctx.tMod2 % 2 = P.T % 2
  htidZero  : ctx.tidZero = true → tid = 0
  hk_lt     : k < 2147483648
  hm_le     : m ≤ P.N

structure EnvMatches (P : FwdParams) (k m tid : Nat) (ctx : ACtx)
    (env : Var → Option (Val ℝ))
    (onCarried : Nat → Nat → Nat → ℤ → ℤ → Option (Val ℝ)) (allowRed : Bool) : Prop where
  hctaid  : env (.sreg .ctaidX) = some (.int (P.ctaidX : ℤ))
  hncta   : env (.sreg .nctaidX) = some (.int (P.nctaidX : ℤ))
  htot    : env (.param 2276 .w32) = some (.int (P.totalTiles : ℤ))
  hp376   : env (.param 376 .w64) = some (.int P.p376)
  hp388   : env (.param 388 .w32) = some (.int P.p388)
  hp96    : env (.param 96 .w32) = some (.int P.p96)
  htm448  : env (.tmapBytes 448) = some (.int 16384)
  htm640  : env (.tmapBytes 640) = some (.int 28672)
  htm832  : env (.tmapBytes 832) = some (.int 28672)
  htid    : env .tid = some (.int (tid : ℤ))
  hiter0  : ctx.hasIter0 = true → env (.iter 0) = some (.int (k : ℤ))
  hiter1  : ctx.hasIter1 = true → env (.iter 1) = some (.int (m : ℤ))
  hred    : ctx.carMode = 0 → allowRed = true
  hcar0   : ctx.carMode = 0 →
            onCarried 2988 3 9010 0 0 = some (.int 0) ∧
            onCarried 2988 3 9011 0 0 = some (.int 1) ∧
            onCarried 285  3 8987 0 0 = some (.int 0) ∧
            onCarried 285  3 8988 0 0 = some (.int 0)
  hcar2988k : ctx.hasIter0 = true ∧ (ctx.carMode = 0 ∨ ctx.carMode = 1) →
            onCarried 2988 3 9010 0 (k : ℤ) = some (.int (((k * P.N) % 2 : Nat) : ℤ)) ∧
            onCarried 2988 3 9011 0 (k : ℤ) = some (.int (((1 + (k * P.N) / 2) % 2 : Nat) : ℤ))
  hcar285k : ctx.hasIter0 = true ∧ (ctx.carMode = 0 ∨ ctx.carMode = 2) →
            onCarried 285  3 8987 0 (k : ℤ) = some (.int (((k * P.N) % 2 : Nat) : ℤ)) ∧
            onCarried 285  3 8988 0 (k : ℤ) = some (.int ((((k * P.N) / 2) % 2 : Nat) : ℤ))
  hcarT   : ctx.carMode = 0 →
            onCarried 2988 3 9010 0 (P.T : ℤ) = some (.int (((P.T * P.N) % 2 : Nat) : ℤ)) ∧
            onCarried 2988 3 9011 0 (P.T : ℤ) = some (.int (((1 + (P.T * P.N) / 2) % 2 : Nat) : ℤ))
  hcarAll : ctx.carMode = 0 → ∀ j : Nat, j < 2147483648 →
            onCarried 2988 3 9010 0 (j : ℤ) = some (.int (((j * P.N) % 2 : Nat) : ℤ)) ∧
            onCarried 285  3 8987 0 (j : ℤ) = some (.int (((j * P.N) % 2 : Nat) : ℤ))
  hbound  : ctx.hasBound = true → ∃ j : Nat, j < 2147483648 ∧
            env (.bound 900000) = some (.int (j : ℤ)) ∧ ctx.jNMod2 % 2 = (j * P.N) % 2

/-! ### Helper Lemmas -/

private theorem toConst_sat {P : FwdParams} {k m : Nat} {v : AVal} {z c : ℤ}
    (hv : v.Satisfies P k m z) (ht : v.toConst? = some c) : z = c := by
  cases v <;> simp [AVal.toConst?] at ht
  subst ht; exact hv

private theorem toHalf_sat {P : FwdParams} {k m : Nat} {v : AVal} {z cB cB0 cM cN d : ℤ}
    (hv : v.Satisfies P k m z) (ht : v.toHalf? = some (cB, cB0, cM, cN, d)) :
    z = (cB * ((P.T * P.N : Nat) : ℤ) + cB0 * ((k * P.N : Nat) : ℤ) +
         cM * (m : ℤ) + cN * (P.N : ℤ)) / 2 + d := by
  cases v <;> simp [AVal.toHalf?] at ht
  rcases ht with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact hv

private theorem toLin_sat {P : FwdParams} {k m : Nat} {v : AVal} {z a1 a2 a3 a4 a5 a6 a7 : ℤ}
    (hv : v.Satisfies P k m z) (ht : v.toLin? = some (a1, a2, a3, a4, a5, a6, a7)) :
    z = a1 * (P.T : ℤ) + a2 * (P.N : ℤ) + a3 * (k : ℤ) + a4 * (m : ℤ) +
        a5 * ((P.T * P.N : Nat) : ℤ) + a6 * ((k * P.N : Nat) : ℤ) + a7 := by
  cases v <;> simp [AVal.toLin?] at ht
  · rcases ht with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩; simp [AVal.Satisfies] at hv; omega
  · rcases ht with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩; exact hv

private theorem mkLin_sat {P : FwdParams} {k m tid : Nat} {ctx : ACtx}
    (hc : ACtxMatches P k m tid ctx) (aT aN aK aM aB aB0 c : ℤ) :
    (mkLin ctx aT aN aK aM aB aB0 c).Satisfies P k m
      (aT * (P.T : ℤ) + aN * (P.N : ℤ) + aK * (k : ℤ) + aM * (m : ℤ) +
       aB * ((P.T * P.N : Nat) : ℤ) + aB0 * ((k * P.N : Nat) : ℤ) + c) := by
  have hT0 : ctx.isT0 = true → P.T = 0 := fun h => by rw [hc.hisT0, decide_eq_true_eq] at h; exact h
  have hN1 : ctx.isN1 = true → P.N = 1 := fun h => by rw [hc.hisN1, decide_eq_true_eq] at h; exact h
  cases ht0 : ctx.isT0 <;> cases hn1 : ctx.isN1
  · simp only [mkLin, ht0, hn1, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      simp [AVal.Satisfies]
    · simp [AVal.Satisfies]
  · have hNv := hN1 hn1
    simp only [mkLin, ht0, hn1, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨h1, _⟩, h3⟩, rfl⟩, _⟩, _⟩
      simp only [AVal.Satisfies, hNv, mul_one, Nat.cast_one, zero_mul, add_zero]
      linear_combination (P.T : ℤ) * h1 + (k : ℤ) * h3
    · simp only [AVal.Satisfies, hNv, mul_one, Nat.cast_one]; ring
  · have hTv := hT0 ht0
    simp only [mkLin, ht0, hn1, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, _⟩, rfl⟩
      simp [AVal.Satisfies, hTv]
    · simp only [AVal.Satisfies, hTv, zero_mul, Nat.cast_zero]; ring
  · have hTv := hT0 ht0; have hNv := hN1 hn1
    simp only [mkLin, ht0, hn1, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨_, _⟩, h3⟩, rfl⟩, _⟩, _⟩
      simp only [AVal.Satisfies, hTv, hNv, zero_mul, mul_one, Nat.cast_zero, Nat.cast_one, add_zero, zero_add]
      linear_combination (k : ℤ) * h3
    · simp only [AVal.Satisfies, hTv, hNv, zero_mul, mul_one, Nat.cast_zero, Nat.cast_one]; ring

private theorem mkHalf_sat {P : FwdParams} {k m tid : Nat} {ctx : ACtx}
    (hc : ACtxMatches P k m tid ctx) (cB cB0 cM cN cOff d : ℤ)
    (hcB : cB = 0 ∨ ctx.hasEnd = true) :
    (mkHalf ctx cB cB0 cM cN cOff d).Satisfies P k m
      ((cB * ((P.T * P.N : Nat) : ℤ) + cB0 * ((k * P.N : Nat) : ℤ) +
        cM * (m : ℤ) + cN * (P.N : ℤ) + cOff) / 2 + d) := by
  unfold mkHalf
  set S : ℤ := cB * ((P.T * P.N : Nat) : ℤ) + cB0 * ((k * P.N : Nat) : ℤ) + cM * (m : ℤ) + cN * (P.N : ℤ)
  have hpar : (cB * (ctx.bEndMod4 : ℤ) + cB0 * (ctx.b0Mod4 : ℤ) + cM * (ctx.mMod4 : ℤ) + cN * (ctx.nMod4 : ℤ)) % 2 = S % 2 := by
    have hmul : ∀ a b : ℤ, (a * b) % 2 = (a * (b % 2)) % 2 := fun a b => by
      rw [Int.mul_emod a b, Int.mul_emod a (b % 2), Int.emod_emod]
    have h1 : (cB * (ctx.bEndMod4 : ℤ)) % 2 = (cB * ((P.T * P.N : Nat) : ℤ)) % 2 := by
      rcases hcB with rfl | hend
      · simp
      · have := hc.hbEndMod4 hend
        rw [hmul cB ctx.bEndMod4, show (ctx.bEndMod4 : ℤ) % 2 = ((P.T * P.N : Nat) : ℤ) % 2 by omega, ← hmul cB _]
    have h2 : (ctx.b0Mod4 : ℤ) % 2 = ((k * P.N : Nat) : ℤ) % 2 := by have := hc.hb0Mod4; omega
    have h3 : (ctx.mMod4 : ℤ) % 2 = (m : ℤ) % 2 := by have := hc.hmMod4; omega
    have h4 : (ctx.nMod4 : ℤ) % 2 = (P.N : ℤ) % 2 := by have := hc.hnMod2; omega
    calc (cB * ctx.bEndMod4 + cB0 * ctx.b0Mod4 + cM * ctx.mMod4 + cN * ctx.nMod4) % 2
        = ((cB * ctx.bEndMod4) % 2 + (cB0 * ctx.b0Mod4) % 2 + (cM * ctx.mMod4) % 2 + (cN * ctx.nMod4) % 2) % 2 := by omega
      _ = ((cB * ((P.T * P.N : Nat) : ℤ)) % 2 + (cB0 * ((k * P.N : Nat) : ℤ)) % 2 + (cM * (m : ℤ)) % 2 + (cN * (P.N : ℤ)) % 2) % 2 := by
          rw [h1,
              hmul cB0 ctx.b0Mod4, h2, ← hmul cB0 _,
              hmul cM ctx.mMod4, h3, ← hmul cM _,
              hmul cN ctx.nMod4, h4, ← hmul cN _]
      _ = S % 2 := by omega
  have hshift : (S + cOff) / 2 = S / 2 + (S % 2 + cOff) / 2 := by omega
  dsimp only
  split_ifs with h1 h2 h3
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; simp [AVal.Satisfies, S]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    rcases h2 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hn1⟩
    have hN1 : P.N = 1 := by rw [hc.hisN1, decide_eq_true_eq] at hn1; exact hn1
    simp only [AVal.Satisfies, hpar, hshift]
    have hS : S = 1 := by simp [S, hN1]
    rw [hS]; omega
  · simp only [Bool.and_eq_true, beq_iff_eq] at h3
    rcases h3 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ht0⟩
    have hT0 : P.T = 0 := by rw [hc.hisT0, decide_eq_true_eq] at ht0; exact ht0
    simp only [AVal.Satisfies]
    have hS : S = 0 := by simp [S, hT0]
    rw [hS]; omega
  · simp only [AVal.Satisfies, hpar, hshift]
    change S / 2 + (S % 2 + cOff) / 2 + d = S / 2 + (d + (S % 2 + cOff) / 2); omega

private theorem mod2_sat {P : FwdParams} {k m tid : Nat} {ctx : ACtx} {v : AVal} {z : ℤ} {r : Nat}
    (hc : ACtxMatches P k m tid ctx) (hv : v.Satisfies P k m z) (hm : v.mod2? ctx = some r) :
    (r : ℤ) = z % 2 := by
  cases v with
  | const c => simp only [AVal.mod2?, Option.some.injEq] at hm; simp only [AVal.Satisfies] at hv; subst hv; subst hm; omega
  | lin aT aN aK aM aB aB0 c =>
    simp only [AVal.mod2?] at hm
    split_ifs at hm with hguard
    simp only [Option.some.injEq] at hm; simp only [AVal.Satisfies] at hv; subst hv; subst hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, not_and, not_not] at hguard
    have hmul : ∀ a b : ℤ, (a * b) % 2 = (a * (b % 2)) % 2 := fun a b => by
      rw [Int.mul_emod a b, Int.mul_emod a (b % 2), Int.emod_emod]
    have h1 : (aT * (ctx.tMod2 : ℤ)) % 2 = (aT * (P.T : ℤ)) % 2 := by
      by_cases haT : aT = 0
      · simp [haT]
      · have hend : ctx.hasEnd = true := by cases h : ctx.hasEnd with | false => exact absurd h (hguard.1 (Or.inl haT)) | true => rfl
        have := hc.htMod2 hend; rw [hmul aT _, show (ctx.tMod2 : ℤ) % 2 = (P.T : ℤ) % 2 by omega, ← hmul aT _]
    have h2 : (ctx.nMod4 : ℤ) % 2 = (P.N : ℤ) % 2 := by have := hc.hnMod2; omega
    have h3 : (aK * (ctx.kMod2 : ℤ)) % 2 = (aK * (k : ℤ)) % 2 := by
      by_cases haK : aK = 0
      · simp [haK]
      · have hk2 : ctx.hasKMod2 = true := by cases h : ctx.hasKMod2 with | false => exact absurd h (hguard.2 haK) | true => rfl
        have := hc.hkMod2 hk2; rw [hmul aK _, show (ctx.kMod2 : ℤ) % 2 = (k : ℤ) % 2 by omega, ← hmul aK _]
    have h4 : (ctx.mMod4 : ℤ) % 2 = (m : ℤ) % 2 := by have := hc.hmMod4; omega
    have h5 : (aB * (ctx.bEndMod4 : ℤ)) % 2 = (aB * ((P.T * P.N : Nat) : ℤ)) % 2 := by
      by_cases haB : aB = 0
      · simp [haB]
      · have hend : ctx.hasEnd = true := by cases h : ctx.hasEnd with | false => exact absurd h (hguard.1 (Or.inr haB)) | true => rfl
        have := hc.hbEndMod4 hend; rw [hmul aB _, show (ctx.bEndMod4 : ℤ) % 2 = ((P.T * P.N : Nat) : ℤ) % 2 by omega, ← hmul aB _]
    have h6 : (ctx.b0Mod4 : ℤ) % 2 = ((k * P.N : Nat) : ℤ) % 2 := by have := hc.hb0Mod4; omega
    have heq : (aT * ctx.tMod2 + aN * ctx.nMod4 + aK * ctx.kMod2 + aM * ctx.mMod4 + aB * ctx.bEndMod4 + aB0 * ctx.b0Mod4 + c) % 2 =
               (aT * P.T + aN * P.N + aK * k + aM * m + aB * ((P.T * P.N : Nat) : ℤ) + aB0 * ((k * P.N : Nat) : ℤ) + c) % 2 := by
      have lhs_s : (aT * ctx.tMod2 + aN * ctx.nMod4 + aK * ctx.kMod2 + aM * ctx.mMod4 + aB * ctx.bEndMod4 + aB0 * ctx.b0Mod4 + c) % 2 =
          ((aT * ctx.tMod2) % 2 + (aN * ctx.nMod4) % 2 + (aK * ctx.kMod2) % 2 + (aM * ctx.mMod4) % 2 + (aB * ctx.bEndMod4) % 2 + (aB0 * ctx.b0Mod4) % 2 + c) % 2 := by omega
      rw [lhs_s, h1, hmul aN _, h2, ← hmul aN _, h3, hmul aM _, h4, ← hmul aM _, h5, hmul aB0 _, h6, ← hmul aB0 _]; omega
    omega
  | _ => simp [AVal.mod2?] at hm

private theorem mod4_sat {P : FwdParams} {k m tid : Nat} {ctx : ACtx} {v : AVal} {z : ℤ} {r : Nat}
    (hc : ACtxMatches P k m tid ctx) (hv : v.Satisfies P k m z) (hm : v.mod4? ctx = some r) :
    (r : ℤ) = z % 4 := by
  cases v with
  | const c => simp only [AVal.mod4?, Option.some.injEq] at hm; simp only [AVal.Satisfies] at hv; subst hv; subst hm; omega
  | lin aT aN aK aM aB aB0 c =>
    simp only [AVal.mod4?] at hm
    split_ifs at hm with hguard
    simp only [Option.some.injEq] at hm; subst hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, not_and, not_not] at hguard
    rcases hguard with ⟨⟨⟨haT, haK⟩, hNguard⟩, hBguard⟩
    subst haT; subst haK
    simp only [AVal.Satisfies, zero_mul, zero_add, add_zero] at hv; subst hv
    have hmul : ∀ a b : ℤ, (a * b) % 4 = (a * (b % 4)) % 4 := fun a b => by
      rw [Int.mul_emod a b, Int.mul_emod a (b % 4), Int.emod_emod]
    have hN : (aN * (ctx.nMod4 : ℤ)) % 4 = (aN * (P.N : ℤ)) % 4 := by
      by_cases haN : aN = 0
      · simp [haN]
      · have hhas : ctx.hasNMod4 = true := by
          cases h : ctx.hasNMod4
          · exfalso; exact hNguard haN h
          · rfl
        have h4 := hc.hnMod4 hhas
        rw [hmul aN _, show (ctx.nMod4 : ℤ) % 4 = (P.N : ℤ) % 4 by omega, ← hmul aN _]
    have h4B : (aB * (ctx.bEndMod4 : ℤ)) % 4 = (aB * ((P.T * P.N : Nat) : ℤ)) % 4 := by
      by_cases haB : aB = 0
      · simp [haB]
      · have hend : ctx.hasEnd = true := by
          cases h : ctx.hasEnd
          · exfalso; exact hBguard haB h
          · rfl
        have h4 := hc.hbEndMod4 hend
        rw [hmul aB _, show (ctx.bEndMod4 : ℤ) % 4 = ((P.T * P.N : Nat) : ℤ) % 4 by omega, ← hmul aB _]
    have h4m : (ctx.mMod4 : ℤ) % 4 = (m : ℤ) % 4 := by have := hc.hmMod4; omega
    have h4b0 : (ctx.b0Mod4 : ℤ) % 4 = ((k * P.N : Nat) : ℤ) % 4 := by have := hc.hb0Mod4; omega
    have heq : (aN * ctx.nMod4 + aM * ctx.mMod4 + aB * ctx.bEndMod4 + aB0 * ctx.b0Mod4 + c) % 4 =
        (aN * P.N + aM * m + aB * ((P.T * P.N : Nat) : ℤ) + aB0 * ((k * P.N : Nat) : ℤ) + c) % 4 := by
      have lhs_s : (aN * ctx.nMod4 + aM * ctx.mMod4 + aB * ctx.bEndMod4 + aB0 * ctx.b0Mod4 + c) % 4 =
          ((aN * ctx.nMod4) % 4 + (aM * ctx.mMod4) % 4 + (aB * ctx.bEndMod4) % 4 + (aB0 * ctx.b0Mod4) % 4 + c) % 4 := by omega
      rw [lhs_s, hN, hmul aM _, h4m, ← hmul aM _, h4B, hmul aB0 _, h4b0, ← hmul aB0 _]; omega
    omega
  | _ => simp [AVal.mod4?] at hm

private theorem ediv2_sat {P : FwdParams} {k m tid : Nat} {ctx : ACtx} {v vr : AVal} {z : ℤ}
    (hc : ACtxMatches P k m tid ctx) (hv : v.Satisfies P k m z) (hd : v.ediv2? ctx = some vr) :
    vr.Satisfies P k m (z / 2) := by
  cases v with
  | const c => simp only [AVal.ediv2?, Option.some.injEq] at hd; subst hd; simp only [AVal.Satisfies] at hv ⊢; subst hv; rfl
  | lin aT aN aK aM aB aB0 c =>
    simp only [AVal.ediv2?] at hd
    split_ifs at hd with hg
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
    rcases hg with ⟨⟨⟨⟨⟨⟨haT, haK⟩, hBend⟩, _⟩, _⟩, _⟩, _⟩
    subst haT; subst haK
    simp only [AVal.Satisfies, zero_mul, zero_add, add_zero] at hv
    have hm := mkHalf_sat hc aB aB0 aM aN c 0 hBend
    have hz : z / 2 = (aB * ((P.T * P.N : Nat) : ℤ) + aB0 * ((k * P.N : Nat) : ℤ) +
        aM * (m : ℤ) + aN * (P.N : ℤ) + c) / 2 + 0 := by rw [hv]; ring_nf
    rwa [hz]
  | _ => simp [AVal.ediv2?] at hd

private theorem add?_sat {P : FwdParams} {k m tid : Nat} {ctx : ACtx} {a b r : AVal} {x y : ℤ}
    (hc : ACtxMatches P k m tid ctx) (ha : a.Satisfies P k m x) (hb : b.Satisfies P k m y)
    (hadd : a.add? ctx b = some r) :
    r.Satisfies P k m (x + y) := by
  unfold AVal.add? at hadd
  rcases haH : a.toHalf? with _ | ⟨cB1, cB01, cM1, cN1, d1⟩ <;>
  rcases hbH : b.toHalf? with _ | ⟨cB2, cB02, cM2, cN2, d2⟩ <;>
  rw [haH, hbH] at hadd <;> dsimp only at hadd
  · rcases haL : a.toLin? with _ | ⟨a1,a2,a3,a4,a5,a6,a7⟩
    · rw [haL] at hadd; cases hadd
    rcases hbL : b.toLin? with _ | ⟨b1,b2,b3,b4,b5,b6,b7⟩
    · rw [haL, hbL] at hadd; cases hadd
    rw [haL, hbL] at hadd; simp only [Option.some.injEq] at hadd; subst hadd
    have hx := toLin_sat ha haL; have hy := toLin_sat hb hbL
    have hlin := mkLin_sat hc (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7)
    have hxy : x + y = (a1 + b1)*(P.T : ℤ) + (a2 + b2)*(P.N : ℤ) + (a3 + b3)*(k : ℤ) + (a4 + b4)*(m : ℤ) +
        (a5 + b5)*((P.T * P.N : Nat) : ℤ) + (a6 + b6)*((k * P.N : Nat) : ℤ) + (a7 + b7) := by rw [hx, hy]; ring
    rwa [hxy]
  · rcases haC : a.toConst? with _ | cx
    · rw [haC] at hadd; cases hadd
    rw [haC] at hadd; simp only [Option.some.injEq] at hadd; subst hadd
    have hx := toConst_sat ha haC; have hy := toHalf_sat hb hbH
    simp only [AVal.Satisfies]; omega
  · rcases hbC : b.toConst? with _ | cy
    · rw [hbC] at hadd; cases hadd
    rw [hbC] at hadd; simp only [Option.some.injEq] at hadd; subst hadd
    have hx := toHalf_sat ha haH; have hy := toConst_sat hb hbC
    simp only [AVal.Satisfies]; omega
  · have hx := toHalf_sat ha haH; have hy := toHalf_sat hb hbH
    by_cases h1 : (cB1 == 0 && cB01 == 1 && cM1 == 0 && cN1 == 0 && cB2 == 0 && cB02 == 0 && cM2 == 1 && cN2 == 0) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hadd; subst hadd
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have hm1 : (ctx.b0Mod4 : ℤ) % 2 = ((k * P.N : Nat) : ℤ) % 2 := by have := hc.hb0Mod4; omega
      have hm2 : (ctx.mMod4 : ℤ) % 2 = (m : ℤ) % 2 := by have := hc.hmMod4; omega
      simp only [AVal.Satisfies]
      split_ifs with hp <;> simp only [Bool.and_eq_true, beq_iff_eq] at hp <;> omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hadd
      by_cases h2 : (cB1 == 0 && cB01 == 1 && cM1 == 0 && cN1 == 0 && cB2 == 0 && cB02 == 0 && cM2 == 0 && cN2 == 1) = true
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hadd; subst hadd
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        rcases h2 with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        have hm1 : (ctx.b0Mod4 : ℤ) % 2 = ((k * P.N : Nat) : ℤ) % 2 := by have := hc.hb0Mod4; omega
        have hm2 : (ctx.nMod4 : ℤ) % 2 = (P.N : ℤ) % 2 := by have := hc.hnMod2; omega
        simp only [AVal.Satisfies]
        split_ifs with hp <;> simp only [Bool.and_eq_true, beq_iff_eq] at hp <;> omega
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hadd; cases hadd

private theorem sub?_sat {P : FwdParams} {k m tid : Nat} {ctx : ACtx} {a b r : AVal} {x y : ℤ}
    (hc : ACtxMatches P k m tid ctx) (ha : a.Satisfies P k m x) (hb : b.Satisfies P k m y)
    (hsub : a.sub? ctx b = some r) :
    r.Satisfies P k m (x - y) := by
  unfold AVal.sub? at hsub
  rcases hbL : b.toLin? with _ | ⟨b1, b2, b3, b4, b5, b6, b7⟩
  · rw [hbL] at hsub; cases hsub
  rw [hbL] at hsub; dsimp only at hsub
  have hy := toLin_sat hb hbL
  have hneg : (mkLin ctx (-b1) (-b2) (-b3) (-b4) (-b5) (-b6) (-b7)).Satisfies P k m (-y) := by
    have hm := mkLin_sat hc (-b1) (-b2) (-b3) (-b4) (-b5) (-b6) (-b7)
    have heq : -y = (-b1)*(P.T : ℤ) + (-b2)*(P.N : ℤ) + (-b3)*(k : ℤ) + (-b4)*(m : ℤ) +
        (-b5)*((P.T * P.N : Nat) : ℤ) + (-b6)*((k * P.N : Nat) : ℤ) + (-b7) := by rw [hy]; ring
    rwa [heq]
  simpa [sub_eq_add_neg] using add?_sat hc ha hneg hsub

private theorem isSmallU31_bound {P : FwdParams} {k m tid : Nat} {ctx : ACtx} {v : AVal} {z : ℤ}
    (hc : ACtxMatches P k m tid ctx) (hv : v.Satisfies P k m z) (hs : v.isSmallU31 ctx = true) :
    0 ≤ z ∧ z < 2147483648 := by
  have hTlt := P.hT_lt; have hNpos := P.hN_pos; have hNsm := P.hN_small
  have hklt := hc.hk_lt; have hmle := hc.hm_le
  cases v with
  | const c => simp [AVal.isSmallU31, AVal.Satisfies] at hs hv; omega
  | lin aT aN aK aM aB aB0 c =>
    simp only [AVal.isSmallU31, decide_eq_true_eq] at hs
    rcases hs with ⟨rfl, rfl, haT0, haT1, haN0, haN2, haK0, haK1, haM0, haM2, hshape, hcLo, hcHi⟩
    simp only [AVal.Satisfies, zero_mul, add_zero] at hv
    have hN2 : ctx.isN1 = false → 2 ≤ P.N := fun h => by
      rw [hc.hisN1, decide_eq_false_iff_not] at h; omega
    have h0 : 0 ≤ z := by
      rcases hcLo with hc0 | ⟨haN1, hc1⟩ | ⟨haN1, hn1, hc2⟩
      · nlinarith
      · nlinarith
      · have := hN2 (by simpa using hn1); nlinarith
    have hhi : z < 2147483648 := by
      rcases hshape with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hTK, rfl⟩
      · nlinarith
      · nlinarith
    exact ⟨h0, hhi⟩
  | _ => simp [AVal.isSmallU31] at hs

private theorem isSmallU63_bound {P : FwdParams} {k m tid : Nat} {ctx : ACtx} {v : AVal} {z : ℤ}
    (hc : ACtxMatches P k m tid ctx) (hv : v.Satisfies P k m z) (hs : v.isSmallU63 ctx = true) :
    0 ≤ z ∧ z < 2 ^ 63 := by
  have hTlt := P.hT_lt; have hNpos := P.hN_pos; have hNsm := P.hN_small
  have hklt := hc.hk_lt; have hmle := hc.hm_le
  cases v with
  | const c => simp [AVal.isSmallU63, AVal.Satisfies] at hs hv; omega
  | lin aT aN aK aM aB aB0 c =>
    simp only [AVal.isSmallU63, decide_eq_true_eq] at hs
    simp only [AVal.Satisfies] at hv
    have hN2 : ctx.isN1 = false → 2 ≤ P.N := fun h => by
      rw [hc.hisN1, decide_eq_false_iff_not] at h; omega
    have hB : ((P.T * P.N : Nat) : ℤ) < 2147483648 * 9586981 := by push_cast; nlinarith
    have hb0 : ((k * P.N : Nat) : ℤ) < 2147483648 * 9586981 := by push_cast; nlinarith
    rcases hs with ⟨haT0, haT2, haN0, haN2, haK0, haK2, haM0, haM2, haB0, haB2, haB00, haB02, hcLo, hcHi⟩
    have h0 : 0 ≤ z := by
      rcases hcLo with hc0 | ⟨haN1, hc1⟩ | ⟨haN1, hn1, hc2⟩
      · nlinarith
      · nlinarith
      · have := hN2 (by simpa using hn1); nlinarith
    have hhi : z < 2 ^ 63 := by
      have hp63 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
      nlinarith
    exact ⟨h0, hhi⟩
  | _ => simp [AVal.isSmallU63] at hs

private theorem ity_read_eq_of_u31 (ty : ITy) (hw : ty.width = .w32) {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2147483648) :
    ty.read z = z := by
  unfold ITy.read; split_ifs
  · rw [hw]; exact toSigned_w32_eq h0 h1
  · rfl

private theorem ity_read_eq_of_u63 (ty : ITy) (hw : ty.width = .w64) {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ 63) :
    ty.read z = z := by
  unfold ITy.read; split_ifs
  · rw [hw]; exact toSigned_w64_eq h0 h1
  · rfl

private theorem nat_and_one (n : Nat) : n &&& 1 = n % 2 := by
  rw [show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

/-! ### Modular Soundness Lemmas: `evalA1_sound`, `evalA2IBin_sound`, `evalA2_sound`, `evalA_sound` -/

private theorem evalA1_sound {P : FwdParams} {k m tid : Nat} {M₀ : Mem ℝ}
    {ctx : ACtx} {f : Fn1} {va av : AVal} {za : ℤ}
    (hc : ACtxMatches P k m tid ctx)
    (hsatA : va.Satisfies P k m za)
    (h : evalA1 ctx f va = some av) :
    ∃ z : ℤ, f.evalVal M₀ (.int za) = some (.int z) ∧ av.Satisfies P k m z := by
  cases f with
  | pnot =>
    unfold evalA1 at h; dsimp only at h
    split_ifs at h with h0 h1
    · simp only [beq_iff_eq] at h0; subst h0; simp only [Option.some.injEq] at h; subst h
      simp only [AVal.Satisfies] at hsatA; rw [hsatA]
      exact ⟨1, by simp [Fn1.evalVal, Fn1.isData, Fn1.eval], rfl⟩
    · simp only [beq_iff_eq] at h1; subst h1; simp only [Option.some.injEq] at h; subst h
      simp only [AVal.Satisfies] at hsatA; rw [hsatA]
      exact ⟨0, by simp [Fn1.evalVal, Fn1.isData, Fn1.eval], rfl⟩
  | iun op ty =>
    cases op with
    | not =>
      unfold evalA1 at h; dsimp only at h
      split_ifs at h with hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, hsm⟩
      rcases hm2 : va.mod2? ctx with _ | p
      · rw [hm2] at h; cases h
      · rw [hm2] at h; simp at h; subst h
        have hp := mod2_sat hc hsatA hm2
        refine ⟨(-za - 1) % 2 ^ 32, by simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits], ?_⟩
        simp only [AVal.Satisfies]
        have hp32 : (2 : ℤ) ^ 32 = 4294967296 := by norm_num
        rw [hp32]; split_ifs <;> omega
    | _ => simp [evalA1] at h
  | cvt ss st sd dt dw =>
    unfold evalA1 at h; dsimp only at h
    split_ifs at h with hcv h1 h2 h3
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcv h1
      rcases hcv with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; subst h1
      simp only [Option.some.injEq] at h; subst h
      simp only [AVal.Satisfies] at hsatA; rw [hsatA]
      refine ⟨(toSigned .w32 (((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32)) % 2 ^ 64, ?_, rfl⟩
      simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits]
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcv h2
      rcases hcv with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; subst h2
      simp only [Option.some.injEq] at h; subst h
      simp only [AVal.Satisfies] at hsatA; rw [hsatA]
      have htot := P.htot_lt
      refine ⟨P.totalTiles, ?_, rfl⟩
      simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte,
        Fn1.eval, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      have hmod32 : (P.totalTiles : ℤ) % 2 ^ 32 = P.totalTiles := Int.emod_eq_of_lt (by omega) (by norm_num; omega)
      rw [hmod32, toSigned_w32_eq (by omega) (by omega)]
      simp only [false_and, ↓reduceIte, Int.emod_emod]; exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcv h3
      rcases hcv with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; subst h3
      simp only [Option.some.injEq] at h; subst h
      simp only [AVal.Satisfies] at hsatA; rw [hsatA]
      have hNpos := P.hN_pos; have hNsm := P.hN_small
      refine ⟨((P.N : ℤ) - 2) % 2 ^ 64, ?_, rfl⟩
      simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte,
        Fn1.eval, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [Int.emod_emod, toSigned_w32_mod (by omega) (by omega)]; simp
  | _ => simp [evalA1] at h

private theorem evalA2IBin_add_sound {P : FwdParams} {k m tid : Nat} {M₀ : Mem ℝ}
    {env : Var → Option (Val ℝ)} {ctx : ACtx} {ty : ITy} {va vb av : AVal} {za zb : ℤ}
    (hc : ACtxMatches P k m tid ctx)
    (hsatA : va.Satisfies P k m za) (hsatB : vb.Satisfies P k m zb)
    (h : evalA2IBin ctx .add ty va vb = some av) :
    ∃ z : ℤ, (Fn2.ibin .add ty).evalVal env M₀ (.int za) (.int zb) = some (.int z) ∧ av.Satisfies P k m z := by
  unfold evalA2IBin at h; dsimp only at h
  by_cases h1 : (ty.width == .w32 && va == .ctaidX && vb == .nctaidX) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
    have hcid_lt : P.ctaidX < 2147483648 := Nat.lt_trans P.hcid_lt P.hncta_lt
    have hncta := P.hncta_lt
    refine ⟨((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32, ?_, rfl⟩
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
      Option.map_some, Option.some.injEq, Val.int.injEq]
    rw [ity_read_eq_of_u31 ty hw (by omega) (by omega), ity_read_eq_of_u31 ty hw (by omega) (by omega)]
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (ty.width == .w64 && va == .remTiles && vb == .nctaMinus1) = true
  · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at h2; rcases h2 with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
    have hncta := P.hncta_lt; have hpos : 0 < P.nctaidX := Nat.lt_of_le_of_lt (Nat.zero_le _) P.hcid_lt
    refine ⟨((P.totalTiles : ℤ) - toSigned .w32 (((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32) + ((P.nctaidX : ℤ) - 1)) % 2 ^ 64, ?_, rfl⟩
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
      Option.map_some, Option.some.injEq, Val.int.injEq]
    have hreadB := ity_read_eq_of_u63 ty hw (z := (P.nctaidX : ℤ) - 1) (by omega) (by norm_num; omega)
    rw [hreadB]
    set X : ℤ := (P.totalTiles : ℤ) - toSigned .w32 (((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32)
    have hX_lo : -(2 ^ 63) ≤ X := by unfold X toSigned Width.bits; norm_num; have := P.htot_lt; split_ifs <;> omega
    have hX_hi : X < 2 ^ 63 := by unfold X toSigned Width.bits; norm_num; have := P.htot_lt; split_ifs <;> omega
    unfold ITy.read; split_ifs
    · rw [hw, toSigned_w64_mod hX_lo hX_hi]
    · rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (ty.width == .w32 && va == .klen && vb == .const 223) = true
  · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at h3; rcases h3 with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
    have hklt := P.hklen_lt
    refine ⟨(P.klen : ℤ) + 223, ?_, rfl⟩
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
      Option.map_some, Option.some.injEq, Val.int.injEq]
    rw [ity_read_eq_of_u31 ty hw (by omega) (by omega), ity_read_eq_of_u31 ty hw (by omega) (by omega)]
    exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h4 : (ty.width == .w32 && va == .mulHiRaw && vb == .klen223) = true
  · simp only [h4, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at h4; rcases h4 with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
    have hkpos := P.hklen_pos; have hklt := P.hklen_lt
    have hstep := (magic_div224_steps (x := (P.klen : ℤ) + 223) (by omega) (by omega)).1
    refine ⟨(((P.klen : ℤ) + 223) * 2454267027 / 2 ^ 32) % 2 ^ 32, ?_, rfl⟩
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
      Option.map_some, Option.some.injEq, Val.int.injEq]
    unfold ITy.read; split_ifs
    · rw [hw]; exact hstep
    · have hq : (((P.klen : ℤ) + 223) * (-1840700269) / 2 ^ 32 + ((P.klen : ℤ) + 223)) % 2 ^ 32 =
          (((P.klen : ℤ) + 223) * 2454267027 / 2 ^ 32) % 2 ^ 32 := by
        have h1 : ((P.klen : ℤ) + 223) * 2454267027 =
            ((P.klen : ℤ) + 223) * (-1840700269) + ((P.klen : ℤ) + 223) * 2 ^ 32 := by ring
        rw [h1, Int.add_mul_ediv_right _ _ (by norm_num)]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; exact hq
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h5 : (ty.width == .w32 && va == .shrS7 && vb == .shrU31) = true
  · simp only [h5, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at h5; rcases h5 with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
    have hNsm := P.hN_small
    refine ⟨(P.N : ℤ), ?_, by simpa using mkLin_sat hc 0 1 0 0 0 0 0⟩
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
      Option.map_some, Option.some.injEq, Val.int.injEq]
    rw [ity_read_eq_of_u31 ty hw (by omega) (by omega), ity_read_eq_of_u31 ty hw (by omega) (by omega), add_zero]
    exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h6 : (ty.width == .w32 && va == .lin 0 1 0 0 0 0 0 && vb == .const 4294967294) = true
  · simp only [h6, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at h6; rcases h6 with ⟨⟨hw, rfl⟩, rfl⟩
    simp only [AVal.Satisfies] at hsatA hsatB
    have hza : za = P.N := by omega
    have hNsm := P.hN_small
    refine ⟨((P.N : ℤ) - 2) % 2 ^ 32, ?_, rfl⟩
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
      hza, hsatB, Option.map_some, Option.some.injEq, Val.int.injEq]
    rw [ity_read_eq_of_u31 ty hw (by omega) (by omega)]
    unfold ITy.read; split_ifs
    · rw [hw]; unfold toSigned Width.bits; norm_num; omega
    · omega
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h7 : (ty.width == .w32 && ctx.isN1 && va == .const 1 && vb == .const 4294967294) = true
  · simp only [h7, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at h7; rcases h7 with ⟨⟨⟨hw, hn1⟩, rfl⟩, rfl⟩
    simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
    have hN1 : P.N = 1 := by rw [hc.hisN1, decide_eq_true_eq] at hn1; exact hn1
    refine ⟨((P.N : ℤ) - 2) % 2 ^ 32, ?_, rfl⟩
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
      Option.map_some, Option.some.injEq, Val.int.injEq, hN1]
    unfold ITy.read; split_ifs
    · rw [hw]; unfold toSigned Width.bits; norm_num
    · norm_num
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h8 : (ty.width == .w64 && va == .quotTiles && vb == .const 1) = true
  · simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h8; rcases h8 with ⟨⟨hw, rfl⟩, rfl⟩
    by_cases ht0 : ctx.isT0 = true
    · simp only [ht0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨(ty.read za + ty.read zb) % 2 ^ 64, by
        simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, hw, Width.bits], trivial⟩
    · simp only [ht0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
      have hTne : P.T ≠ 0 := by rw [hc.hisT0, decide_eq_true_eq] at ht0; exact ht0
      simp only [AVal.Satisfies, hTne, ↓reduceIte] at hsatA hsatB
      have hTlt := P.hT_lt
      refine ⟨(P.T : ℤ), ?_, by simpa using mkLin_sat hc 1 0 0 0 0 0 0⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
        hsatA, hsatB, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [ity_read_eq_of_u63 ty hw (by omega) (by norm_num; omega),
          ity_read_eq_of_u63 ty hw (by omega) (by norm_num)]
      have : (P.T : ℤ) - 1 + 1 = P.T := by omega
      rw [this]; exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h9 : (ty.width == .w32 && va.isSmallU31 ctx && vb.isSmallU31 ctx) = true
  · simp only [h9, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h9; rcases h9 with ⟨⟨hw, hsmA⟩, hsmB⟩
    rcases hadd : va.add? ctx vb with _ | vr
    · rw [hadd] at h; cases h
    · rw [hadd] at h; dsimp only at h
      split_ifs at h with hsmR
      simp only [Option.some.injEq] at h; subst h
      have hbdA := isSmallU31_bound hc hsatA hsmA
      have hbdB := isSmallU31_bound hc hsatB hsmB
      have hsatR := add?_sat hc hsatA hsatB hadd
      have hbdR := isSmallU31_bound hc hsatR hsmR
      refine ⟨za + zb, ?_, hsatR⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
        Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [ity_read_eq_of_u31 ty hw hbdA.1 hbdA.2, ity_read_eq_of_u31 ty hw hbdB.1 hbdB.2]
      exact Int.emod_eq_of_lt hbdR.1 (by norm_num; omega)
  simp only [h9, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h10 : (ty.width == .w64 && va.isSmallU63 ctx && vb.isSmallU63 ctx) = true
  · simp only [h10, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h10; rcases h10 with ⟨⟨hw, hsmA⟩, hsmB⟩
    rcases hadd : va.add? ctx vb with _ | vr
    · rw [hadd] at h; cases h
    · rw [hadd] at h; dsimp only at h
      split_ifs at h with hsmR
      simp only [Option.some.injEq] at h; subst h
      have hbdA := isSmallU63_bound hc hsatA hsmA
      have hbdB := isSmallU63_bound hc hsatB hsmB
      have hsatR := add?_sat hc hsatA hsatB hadd
      have hbdR := isSmallU63_bound hc hsatR hsmR
      refine ⟨za + zb, ?_, hsatR⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
        Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [ity_read_eq_of_u63 ty hw hbdA.1 hbdA.2, ity_read_eq_of_u63 ty hw hbdB.1 hbdB.2]
      exact Int.emod_eq_of_lt hbdR.1 (by norm_num at *; omega)
  · simp only [h10, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem evalA2IBin_sound {P : FwdParams} {k m tid : Nat} {M₀ : Mem ℝ}
    {env : Var → Option (Val ℝ)} {ctx : ACtx} {op : IBin} {ty : ITy} {va vb av : AVal} {za zb : ℤ}
    (hc : ACtxMatches P k m tid ctx)
    (hsatA : va.Satisfies P k m za) (hsatB : vb.Satisfies P k m zb)
    (h : evalA2IBin ctx op ty va vb = some av) :
    ∃ z : ℤ, (Fn2.ibin op ty).evalVal env M₀ (.int za) (.int zb) = some (.int z) ∧ av.Satisfies P k m z := by
  cases op with
  | add => exact evalA2IBin_add_sound hc hsatA hsatB h
  | sub =>
    unfold evalA2IBin at h; dsimp only at h
    by_cases h1 : (ty.width == .w64 && va == .totalTiles && vb == .ctaPlusNcta64) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨⟨hw, rfl⟩, rfl⟩
      simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
      have htot := P.htot_lt
      refine ⟨((P.totalTiles : ℤ) - toSigned .w32 (((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32)) % 2 ^ 64, ?_, rfl⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
        Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [ity_read_eq_of_u63 ty hw (z := (P.totalTiles : ℤ)) (by omega) (by norm_num; omega)]
      set Y : ℤ := toSigned .w32 (((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32)
      have hY_lo : -(2 ^ 63) ≤ Y := by unfold Y toSigned Width.bits; norm_num; split_ifs <;> omega
      have hY_hi : Y < 2 ^ 63 := by unfold Y toSigned Width.bits; norm_num; split_ifs <;> omega
      unfold ITy.read; split_ifs
      · rw [hw, toSigned_w64_mod hY_lo hY_hi]
      · rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (ty.width == .w64 && va == .nctaidX && vb == .const 1) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at h2; rcases h2 with ⟨⟨hw, rfl⟩, rfl⟩
      simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
      have hncta := P.hncta_lt; have hpos : 0 < P.nctaidX := Nat.lt_of_le_of_lt (Nat.zero_le _) P.hcid_lt
      refine ⟨(P.nctaidX : ℤ) - 1, ?_, rfl⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
        Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [ity_read_eq_of_u63 ty hw (by omega) (by norm_num; omega),
          ity_read_eq_of_u63 ty hw (by omega) (by norm_num)]
      exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : (ty.width == .w64 && va.isSmallU63 ctx && (vb == .const 1 || vb == .const 2)) = true
    · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h3
      rcases h3 with ⟨⟨hw, hsmA⟩, hvb12⟩
      rcases hsub : va.sub? ctx vb with _ | vr
      · rw [hsub] at h; cases h
      · rw [hsub] at h; dsimp only at h; split_ifs at h with hsmR
        simp only [Option.some.injEq] at h; subst h
        have hbdA := isSmallU63_bound hc hsatA hsmA
        have hsatR := sub?_sat hc hsatA hsatB hsub
        have hbdR := isSmallU63_bound hc hsatR hsmR
        have hzb12 : zb = 1 ∨ zb = 2 := by rcases hvb12 with rfl | rfl <;> simp [AVal.Satisfies] at hsatB <;> omega
        refine ⟨za - zb, ?_, hsatR⟩
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, hw, Width.bits,
          Option.map_some, Option.some.injEq, Val.int.injEq]
        rw [ity_read_eq_of_u63 ty hw hbdA.1 hbdA.2, ity_read_eq_of_u63 ty hw (by omega) (by norm_num; omega)]
        exact Int.emod_eq_of_lt hbdR.1 (by norm_num at *; omega)
    · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | div =>
    unfold evalA2IBin at h; dsimp only at h
    by_cases h1 : (ty == { basic := .s, width := .w64 } && va == .t3Term && vb == .nctaidX) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
      simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
      have hpos : 0 < P.nctaidX := Nat.lt_of_le_of_lt (Nat.zero_le _) P.hcid_lt
      have hncta := P.hncta_lt
      have hts_n : toSigned .w64 (P.nctaidX : ℤ) = P.nctaidX := toSigned_w64_eq (by omega) (by norm_num; omega)
      have hne0 : (P.nctaidX : ℤ) ≠ 0 := by omega
      have hnem1 : (P.nctaidX : ℤ) ≠ -1 := by omega
      by_cases hT0 : P.T = 0
      · refine ⟨(toSigned .w64 (((P.totalTiles : ℤ) - toSigned .w32 (((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32) + ((P.nctaidX : ℤ) - 1)) % 2 ^ 64)).tdiv (P.nctaidX : ℤ) % 2 ^ 64, ?_, by simp [AVal.Satisfies, hT0]⟩
        simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, IBin.eval, Width.bits, hts_n, hne0, hnem1, show P.nctaidX ≠ 0 by omega]
      · have hcid_lt_tot : P.ctaidX < P.totalTiles := by have := P.hT_zero_iff; omega
        have hsum_lt : (P.ctaidX : ℤ) + (P.nctaidX : ℤ) < 2147483648 := by have := P.hsum_le; omega
        have hts_cn : toSigned .w32 (((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32) = (P.ctaidX : ℤ) + (P.nctaidX : ℤ) := by
          rw [Int.emod_eq_of_lt (by omega) (by norm_num; omega)]; exact toSigned_w32_eq (by omega) hsum_lt
        have ht3 : ((P.totalTiles : ℤ) - toSigned .w32 (((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) % 2 ^ 32) + ((P.nctaidX : ℤ) - 1)) % 2 ^ 64 =
            (P.totalTiles : ℤ) - (P.ctaidX : ℤ) - 1 := by
          rw [hts_cn]
          have h1 : (P.totalTiles : ℤ) - ((P.ctaidX : ℤ) + (P.nctaidX : ℤ)) + ((P.nctaidX : ℤ) - 1) =
              (P.totalTiles : ℤ) - (P.ctaidX : ℤ) - 1 := by ring
          rw [h1]; have := P.htot_lt; exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
        have hts_t3 : toSigned .w64 ((P.totalTiles : ℤ) - (P.ctaidX : ℤ) - 1) = (P.totalTiles : ℤ) - (P.ctaidX : ℤ) - 1 :=
          toSigned_w64_eq (by omega) (by have := P.htot_lt; norm_num; omega)
        have hT_eq : ((P.totalTiles : ℤ) - (P.ctaidX : ℤ) - 1) / (P.nctaidX : ℤ) = (P.T : ℤ) - 1 := by
          have hTd := P.hT_def; simp only [hcid_lt_tot, Bool.false_eq_true, ↓reduceIte] at hTd
          have hdiv1 : (P.totalTiles - P.ctaidX + P.nctaidX - 1) / P.nctaidX =
              (P.totalTiles - P.ctaidX - 1) / P.nctaidX + 1 := by
            have hrew : P.totalTiles - P.ctaidX + P.nctaidX - 1 = (P.totalTiles - P.ctaidX - 1) + P.nctaidX := by omega
            rw [hrew, Nat.add_div_right _ hpos]
          have hnat : ((P.totalTiles - P.ctaidX - 1 : Nat) : ℤ) = (P.totalTiles : ℤ) - (P.ctaidX : ℤ) - 1 := by omega
          rw [← hnat, ← Int.natCast_ediv, hTd, hdiv1]; push_cast; omega
        have hTlt := P.hT_lt
        refine ⟨(P.T : ℤ) - 1, ?_, by simp [AVal.Satisfies, hT0]⟩
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, IBin.eval, Width.bits,
          ht3, hts_t3, hts_n, hne0, hnem1, and_false, or_self, Option.map_some, Option.some.injEq, Val.int.injEq]
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega), hT_eq]
        exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (ty == { basic := .u, width := .w32 }) = true
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      simp only [beq_iff_eq] at h2; subst h2
      rcases haC : va.toConst? with _ | x
      · rw [haC] at h; cases h
      rcases hbC : vb.toConst? with _ | y
      · rw [haC, hbC] at h; cases h
      rw [haC, hbC] at h; dsimp only at h
      split_ifs at h with hcond
      simp only [Option.some.injEq] at h; subst h
      have hzx := toConst_sat hsatA haC; have hzy := toConst_sat hsatB hbC; rw [hzx, hzy]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hy, hx0⟩, hx1⟩
      refine ⟨x / y, ?_, rfl⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, Fn2.eval, ITy.read, IBin.eval, Width.bits,
        show y ≠ 0 by omega, false_and, or_self, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [Int.tdiv_eq_ediv_of_nonneg hx0]
      exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by omega)) (lt_of_le_of_lt (Int.ediv_le_self y hx0) (show x < 2 ^ 32 by norm_num; omega))
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | max =>
    unfold evalA2IBin at h; dsimp only at h
    by_cases h1 : (ty == { basic := .s, width := .w64 } && va == .const 0) = true
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨rfl, rfl⟩
      simp only [AVal.Satisfies] at hsatA; rw [hsatA]
      by_cases h2 : (vb == .quotTiles) = true
      · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [beq_iff_eq] at h2; subst h2
        by_cases hT0 : P.T = 0
        · refine ⟨Max.max (toSigned .w64 0) (toSigned .w64 zb) % 2 ^ 64, ?_, by simp [AVal.Satisfies, hT0]⟩
          simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, IBin.eval, Width.bits]
        · simp only [AVal.Satisfies, hT0, ↓reduceIte] at hsatB; rw [hsatB]
          have hTlt := P.hT_lt
          refine ⟨(P.T : ℤ) - 1, ?_, by simp [AVal.Satisfies, hT0]⟩
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, IBin.eval, Width.bits,
            Option.map_some, Option.some.injEq, Val.int.injEq]
          rw [toSigned_w64_eq (by omega) (by norm_num), toSigned_w64_eq (by omega) (by norm_num; omega),
              max_eq_right (by omega)]
          exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (vb == .nMinus2_64) = true
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        simp only [beq_iff_eq] at h3; subst h3
        simp only [AVal.Satisfies] at hsatB; rw [hsatB]
        have hNpos := P.hN_pos; have hNsm := P.hN_small
        by_cases hn1 : ctx.isN1 = true
        · simp only [hn1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          have hN1 : P.N = 1 := by rw [hc.hisN1, decide_eq_true_eq] at hn1; exact hn1
          refine ⟨0, ?_, rfl⟩
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, IBin.eval, Width.bits,
            Option.map_some, Option.some.injEq, Val.int.injEq, hN1]
          rw [toSigned_w64_eq (by omega) (by norm_num), toSigned_w64_mod (by norm_num) (by norm_num)]; norm_num
        · simp only [hn1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          have hN2 : 2 ≤ P.N := by rw [hc.hisN1, decide_eq_true_eq] at hn1; omega
          refine ⟨(P.N : ℤ) - 2, ?_, by simpa [sub_eq_add_neg] using mkLin_sat hc 0 1 0 0 0 0 (-2)⟩
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, IBin.eval, Width.bits,
            Option.map_some, Option.some.injEq, Val.int.injEq]
          rw [toSigned_w64_eq (by omega) (by norm_num), toSigned_w64_mod (by norm_num; omega) (by norm_num; omega),
              max_eq_right (by omega)]
          exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | mulHi =>
    unfold evalA2IBin at h; dsimp only at h
    split_ifs at h with h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [Option.some.injEq] at h; subst h; simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
    have hklt := P.hklen_lt
    refine ⟨(((P.klen : ℤ) + 223) * (-1840700269) / 2 ^ 32) % 2 ^ 32, ?_, rfl⟩
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, IBin.eval, Width.bits,
      Option.map_some, Option.some.injEq, Val.int.injEq]
    rw [toSigned_w32_eq (by omega) (by omega), show toSigned .w32 2454267027 = -1840700269 by unfold toSigned Width.bits; norm_num]
  | mulLo =>
    unfold evalA2IBin at h; dsimp only at h
    split_ifs at h with h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨⟨rfl, rfl⟩, hsm⟩
    simp only [Option.some.injEq] at h; subst h; simp only [AVal.Satisfies] at hsatB; rw [hsatB]
    have hbd := isSmallU31_bound hc hsatA hsm
    refine ⟨za, ?_, hsatA⟩
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, IBin.eval, Width.bits,
      Option.map_some, Option.some.injEq, Val.int.injEq]
    rw [toSigned_w32_eq hbd.1 hbd.2, toSigned_w32_eq (by omega) (by omega), mul_one]
    exact Int.emod_eq_of_lt hbd.1 (by norm_num; omega)
  | rem =>
    unfold evalA2IBin at h; dsimp only at h
    by_cases hcond : (ty == { basic := .u, width := .w32 } && va.isSmallU31 ctx) = true
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨rfl, hsm⟩
      by_cases h2 : (vb == .const 2) = true
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; simp only [beq_iff_eq] at h2; subst h2
        rcases hm2 : va.mod2? ctx with _ | r
        · rw [hm2] at h; cases h
        · rw [hm2] at h; simp at h; subst h
          simp only [AVal.Satisfies] at hsatB; rw [hsatB]
          have hbd := isSmallU31_bound hc hsatA hsm; have hr := mod2_sat hc hsatA hm2
          refine ⟨(r : ℤ), ?_, rfl⟩
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, Fn2.eval, ITy.read, IBin.eval, Width.bits,
            Option.map_some, Option.some.injEq, Val.int.injEq]
          simp only [false_and, or_false, show (2 : ℤ) ≠ 0 by omega, show (IBin.rem = IBin.div) = false by decide, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq]
          rw [Int.tmod_eq_emod_of_nonneg hbd.1, ← hr]
          exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h4 : (vb == .const 4) = true
      · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h; simp only [beq_iff_eq] at h4; subst h4
        rcases hm4 : va.mod4? ctx with _ | r
        · rw [hm4] at h; cases h
        · rw [hm4] at h; simp at h; subst h
          simp only [AVal.Satisfies] at hsatB; rw [hsatB]
          have hbd := isSmallU31_bound hc hsatA hsm; have hr := mod4_sat hc hsatA hm4
          refine ⟨(r : ℤ), ?_, rfl⟩
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, Fn2.eval, ITy.read, IBin.eval, Width.bits,
            Option.map_some, Option.some.injEq, Val.int.injEq]
          simp only [false_and, or_false, show (4 : ℤ) ≠ 0 by omega, show (IBin.rem = IBin.div) = false by decide, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq]
          rw [Int.tmod_eq_emod_of_nonneg hbd.1, ← hr]
          exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
      · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | and =>
    unfold evalA2IBin at h; dsimp only at h
    by_cases h1 : (vb == .const 1) = true
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      simp only [beq_iff_eq] at h1; subst h1
      simp only [AVal.Satisfies] at hsatB; rw [hsatB]
      have hgen : (if (ty.width == .w32 || ty.width == .w64) && va.isSmallU31 ctx then (va.mod2? ctx).map fun r => AVal.const r else none) = some av →
          ∃ z : ℤ, (Fn2.ibin .and ty).evalVal env M₀ (.int za) (.int 1) = some (.int z) ∧ av.Satisfies P k m z := by
        intro hg; split_ifs at hg with hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨hw, hsm⟩
        rcases hm2 : va.mod2? ctx with _ | r
        · rw [hm2] at hg; cases hg
        · rw [hm2] at hg; simp at hg; subst hg
          have hbd := isSmallU31_bound hc hsatA hsm; have hr := mod2_sat hc hsatA hm2
          refine ⟨(r : ℤ), ?_, rfl⟩
          rcases hw with hw | hw
          · simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
              bitsOf, hw, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
            rw [ity_read_eq_of_u31 ty hw hbd.1 hbd.2, ity_read_eq_of_u31 ty hw (by omega) (by omega)]
            have hmodA : za % 2 ^ 32 = za := Int.emod_eq_of_lt hbd.1 (by norm_num; omega)
            have hmod1 : (1 : ℤ) % 2 ^ 32 = 1 := by norm_num
            rw [hmodA, hmod1, show (1 : ℤ).toNat = 1 by rfl, nat_and_one]
            have hlt : ((za.toNat % 2 : Nat) : ℤ) % 2 ^ 32 = (za.toNat % 2 : Nat) :=
              Int.emod_eq_of_lt (by omega) (by norm_num; omega)
            rw [hlt]; omega
          · simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
              bitsOf, hw, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
            rw [ity_read_eq_of_u63 ty hw hbd.1 (by omega), ity_read_eq_of_u63 ty hw (by omega) (by omega)]
            have hmodA : za % 2 ^ 64 = za := Int.emod_eq_of_lt hbd.1 (by norm_num; omega)
            have hmod1 : (1 : ℤ) % 2 ^ 64 = 1 := by norm_num
            rw [hmodA, hmod1, show (1 : ℤ).toNat = 1 by rfl, nat_and_one]
            have hlt : ((za.toNat % 2 : Nat) : ℤ) % 2 ^ 64 = (za.toNat % 2 : Nat) :=
              Int.emod_eq_of_lt (by omega) (by norm_num; omega)
            rw [hlt]; omega
      cases va with
      | bitNot p =>
        dsimp only at h
        by_cases hty : (ty == { basic := .b, width := .w32 }) = true
        · simp only [hty, ↓reduceIte, Option.some.injEq] at h; subst h
          simp only [beq_iff_eq] at hty; subst hty
          simp only [AVal.Satisfies] at hsatA; rcases hsatA with ⟨hza0, hza1, hzap⟩
          refine ⟨if p % 2 == 0 then 1 else 0, ?_, rfl⟩
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, Fn2.eval, ITy.read, IBin.eval,
            bitsOf, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
          have hmodA : za % 2 ^ 32 = za := Int.emod_eq_of_lt hza0 (by norm_num; omega)
          have hmod1 : (1 : ℤ) % 2 ^ 32 = 1 := by norm_num
          rw [hmodA, hmod1, show (1 : ℤ).toNat = 1 by rfl, nat_and_one]
          have hlt : ((za.toNat % 2 : Nat) : ℤ) % 2 ^ 32 = (za.toNat % 2 : Nat) :=
            Int.emod_eq_of_lt (by omega) (by norm_num; omega)
          rw [hlt]; split_ifs <;> simp_all <;> omega
        · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | _ => exact hgen h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | xor =>
    unfold evalA2IBin at h; dsimp only at h
    by_cases hty : (ty == { basic := .b, width := .w32 }) = true
    · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h; simp only [beq_iff_eq] at hty; subst hty
      rcases haC : va.toConst? with _ | x
      · rw [haC] at h; cases h
      rcases hbC : vb.toConst? with _ | y
      · rw [haC, hbC] at h; cases h
      rw [haC, hbC] at h; dsimp only at h
      by_cases hxy : ((x == 0 || x == 1) && (y == 0 || y == 1)) = true
      · simp only [hxy, ↓reduceIte, Option.some.injEq] at h; subst h
        have hzx := toConst_sat hsatA haC; have hzy := toConst_sat hsatB hbC; rw [hzx, hzy]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hxy
        refine ⟨if x == y then 0 else 1, ?_, rfl⟩
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, IBin.eval,
          bitsOf, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
        rcases hxy with ⟨rfl | rfl, rfl | rfl⟩ <;> decide
      · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | _ => simp [evalA2IBin] at h

private theorem evalA2_sound {P : FwdParams} {k m tid : Nat} {M₀ : Mem ℝ}
    {env : Var → Option (Val ℝ)} {ctx : ACtx} {f : Fn2} {va vb av : AVal} {za zb : ℤ}
    (hc : ACtxMatches P k m tid ctx)
    (hsatA : va.Satisfies P k m za) (hsatB : vb.Satisfies P k m zb)
    (h : evalA2 ctx f va vb = some av) :
    ∃ z : ℤ, f.evalVal env M₀ (.int za) (.int zb) = some (.int z) ∧ av.Satisfies P k m z := by
  cases f with
  | ibin op ty => exact evalA2IBin_sound hc hsatA hsatB h
  | setp cmp ty =>
    unfold evalA2 at h; dsimp only at h
    by_cases h1 : (cmp == .ge && ty == { basic := .s, width := .w32 } && va == .ctaidX && vb == .totalTiles) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
      have hcid_lt : P.ctaidX < 2147483648 := Nat.lt_trans P.hcid_lt P.hncta_lt
      have htot_lt := P.htot_lt; have hT0 := P.hT_zero_iff
      refine ⟨if ctx.isT0 then 1 else 0, ?_, rfl⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval,
        Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [toSigned_w32_eq (by omega) (by omega), toSigned_w32_eq (by omega) (by omega), hc.hisT0]
      split_ifs <;> simp_all <;> omega
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (cmp == .lt && ty == { basic := .s, width := .w32 } && va == .klen && vb == .const 225) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at h2; rcases h2 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
      have hklt := P.hklen_lt; have hN1 := P.hN_one_iff
      refine ⟨if ctx.isN1 then 1 else 0, ?_, rfl⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval,
        Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [toSigned_w32_eq (by omega) (by omega), toSigned_w32_eq (by omega) (by omega), hc.hisN1]
      split_ifs <;> simp_all <;> omega
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : (cmp == .le && ty == { basic := .s, width := .w64 } && va == .const 0 && vb == .lin 0 0 1 0 0 0 0) = true
    · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at h3; rcases h3 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      simp only [AVal.Satisfies] at hsatA hsatB
      have hzb : zb = k := by omega
      have hklt := hc.hk_lt
      refine ⟨1, ?_, rfl⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        hsatA, hzb, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [toSigned_w64_eq (by omega) (by norm_num), toSigned_w64_eq (by omega) (by norm_num; omega)]; simp
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h4 : (cmp == .lt && ty == { basic := .s, width := .w64 } && va == .const 0 && vb == .lin 1 0 0 0 0 0 0) = true
    · simp only [h4, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at h4; rcases h4 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      simp only [AVal.Satisfies] at hsatA hsatB
      have hzb : zb = P.T := by omega
      have hTlt := P.hT_lt
      refine ⟨if ctx.isT0 then 0 else 1, ?_, rfl⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        hsatA, hzb, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [toSigned_w64_eq (by omega) (by norm_num), toSigned_w64_eq (by omega) (by norm_num; omega), hc.hisT0]
      split_ifs <;> simp_all <;> omega
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h5 : (cmp == .lt && ty == { basic := .s, width := .w64 } && va == .const 0 && vb == .anyInt) = true
    · simp only [h5, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at h5; rcases h5 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      exact ⟨if Cmp.eval .lt (toSigned .w64 za) (toSigned .w64 zb) then 1 else 0, by
        simp [Fn2.evalVal, Fn2.isData, Fn2.eval], trivial⟩
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h6 : (cmp == .eq && (ty.width == .w32 || ty.width == .w64)) = true
    · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h6; rcases h6 with ⟨rfl, hw⟩
      rcases haC : va.toConst? with _ | x
      · rw [haC] at h; cases h
      rcases hbC : vb.toConst? with _ | y
      · rw [haC, hbC] at h; cases h
      rw [haC, hbC] at h; dsimp only at h
      by_cases hxy : decide (0 ≤ x ∧ x < 256 ∧ 0 ≤ y ∧ y < 256) = true
      · simp only [hxy, ↓reduceIte, Option.some.injEq] at h; subst h
        have hzx := toConst_sat hsatA haC; have hzy := toConst_sat hsatB hbC; rw [hzx, hzy]
        simp only [decide_eq_true_eq] at hxy; rcases hxy with ⟨hx0, hx1, hy0, hy1⟩
        refine ⟨if x == y then 1 else 0, ?_, rfl⟩
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval,
          Option.map_some, Option.some.injEq, Val.int.injEq]
        rcases hw with hw32 | hw64
        · rw [hw32]; by_cases hs : ty.basic = .s
          · simp only [hs, ↓reduceIte, toSigned_w32_eq hx0 (by omega), toSigned_w32_eq hy0 (by omega)]; split_ifs <;> simp_all
          · simp only [hs, ↓reduceIte]; split_ifs <;> simp_all
        · rw [hw64]; by_cases hs : ty.basic = .s
          · simp only [hs, ↓reduceIte, toSigned_w64_eq hx0 (by norm_num; omega), toSigned_w64_eq hy0 (by norm_num; omega)]; split_ifs <;> simp_all
          · simp only [hs, ↓reduceIte]; split_ifs <;> simp_all
      · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | zcmp cmp =>
    unfold evalA2 at h; dsimp only at h
    by_cases hcmp : (cmp == .le) = true
    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at h; simp only [beq_iff_eq] at hcmp; subst hcmp
      by_cases h1 : (va == .lin 0 0 1 0 0 0 0 && vb == .const 0) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨rfl, rfl⟩
        simp only [AVal.Satisfies] at hsatA hsatB
        have hza : za = k := by omega
        exact ⟨if (k : ℤ) ≤ 0 then 1 else 0, by simp [Fn2.evalVal, Cmp.eval, hza, hsatB], rfl⟩
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (va == .lin 1 0 0 0 0 0 0 && vb == .const 0) = true
      · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at h2; rcases h2 with ⟨rfl, rfl⟩
        simp only [AVal.Satisfies] at hsatA hsatB
        have hza : za = P.T := by omega
        exact ⟨if (P.T : ℤ) ≤ 0 then 1 else 0, by simp [Fn2.evalVal, Cmp.eval, hza, hsatB], rfl⟩
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      rcases haC : va.toConst? with _ | x
      · rw [haC] at h; cases h
      rcases hbC : vb.toConst? with _ | y
      · rw [haC, hbC] at h; cases h
      rw [haC, hbC] at h; simp only [Option.some.injEq] at h; subst h
      have hzx := toConst_sat hsatA haC; have hzy := toConst_sat hsatB hbC; rw [hzx, hzy]
      exact ⟨if x ≤ y then 1 else 0, by simp [Fn2.evalVal, Cmp.eval], rfl⟩
    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | pbin op =>
    unfold evalA2 at h; dsimp only at h
    by_cases hop : (op == .and) = true
    · simp only [hop, Bool.false_eq_true, ↓reduceIte] at h; simp only [beq_iff_eq] at hop; subst hop
      by_cases h1 : (va == .const 0 && vb == .anyInt) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨rfl, rfl⟩
        simp only [AVal.Satisfies] at hsatA; rw [hsatA]
        exact ⟨0, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval], rfl⟩
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      rcases haC : va.toConst? with _ | x
      · rw [haC] at h; cases h
      rcases hbC : vb.toConst? with _ | y
      · rw [haC, hbC] at h; cases h
      rw [haC, hbC] at h; dsimp only at h
      by_cases hxy : ((x == 0 || x == 1) && (y == 0 || y == 1)) = true
      · simp only [hxy, ↓reduceIte, Option.some.injEq] at h; subst h
        have hzx := toConst_sat hsatA haC; have hzy := toConst_sat hsatB hbC; rw [hzx, hzy]
        exact ⟨if x == 1 && y == 1 then 1 else 0, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval], rfl⟩
      · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hop, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | shr ty =>
    unfold evalA2 at h; dsimp only at h
    by_cases h1 : (ty == { basic := .s, width := .w32 } && va == .t29Val && vb == .const 7) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
      simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
      have hkpos := P.hklen_pos; have hklt := P.hklen_lt
      have hstep := (magic_div224_steps (x := (P.klen : ℤ) + 223) (by omega) (by omega)).2.1
      have h1 := (magic_div224_steps (x := (P.klen : ℤ) + 223) (by omega) (by omega)).1
      refine ⟨(P.N : ℤ), ?_, rfl⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Width.bits,
        Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [show min (7 : ℤ).toNat 32 = 7 by decide, ← h1, hstep, P.hN_def]; omega
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (ty == { basic := .u, width := .w32 } && va == .t29Val && vb == .const 31) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at h2; rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
      simp only [AVal.Satisfies] at hsatA hsatB; rw [hsatA, hsatB]
      have hkpos := P.hklen_pos; have hklt := P.hklen_lt
      have hstep := (magic_div224_steps (x := (P.klen : ℤ) + 223) (by omega) (by omega)).2.2
      have h1 := (magic_div224_steps (x := (P.klen : ℤ) + 223) (by omega) (by omega)).1
      refine ⟨0, ?_, rfl⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, Fn2.eval, ITy.read, Width.bits,
        Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [show min (31 : ℤ).toNat 32 = 31 by decide]
      rw [h1, Int.emod_emod] at hstep
      exact hstep
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | shl ty =>
    unfold evalA2 at h; dsimp only at h
    by_cases h1 : (ty == { basic := .b, width := .w32 } && vb == .const 3) = true
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨rfl, rfl⟩
      rcases haC : va.toConst? with _ | x
      · rw [haC] at h; cases h
      rw [haC] at h; dsimp only at h
      split_ifs at h with hx
      simp only [Option.some.injEq] at h; subst h
      have hzx := toConst_sat hsatA haC; rw [hzx]
      simp only [AVal.Satisfies] at hsatB; rw [hsatB]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      refine ⟨x * 8, ?_, rfl⟩
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
        Option.map_some, Option.some.injEq, Val.int.injEq]
      rw [show min (3 : ℤ).toNat 32 = 3 by decide]
      exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | zbin op zty =>
    unfold evalA2 at h; dsimp only at h
    by_cases hzty : (zty != .int) = true
    · simp only [hzty, Bool.false_eq_true, ↓reduceIte] at h; cases h
    simp only [hzty, Bool.false_eq_true, ↓reduceIte] at h
    have hzi : zty = .int := by cases zty <;> simp_all
    subst hzi
    cases op with
    | add => exact ⟨za + zb, by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds], add?_sat hc hsatA hsatB h⟩
    | sub => exact ⟨za - zb, by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds], sub?_sat hc hsatA hsatB h⟩
    | ediv =>
      dsimp only at h; split_ifs at h with hb2
      simp only [beq_iff_eq] at hb2; subst hb2
      simp only [AVal.Satisfies] at hsatB; rw [hsatB]
      exact ⟨za / 2, by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds], ediv2_sat hc hsatA h⟩
    | mul =>
      dsimp only at h
      rcases haL : va.toLin? with _ | ⟨a1,a2,a3,a4,a5,a6,a7⟩
      · rw [haL] at h; cases h
      rcases hbL : vb.toLin? with _ | ⟨b1,b2,b3,b4,b5,b6,b7⟩
      · rw [haL, hbL] at h; cases h
      rw [haL, hbL] at h; dsimp only at h
      have hza := toLin_sat hsatA haL; have hzb := toLin_sat hsatB hbL
      refine ⟨za * zb, by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds], ?_⟩
      split_ifs at h with hm1 hm2 hm3 hm4 hm5 hm6
      · simp only [Bool.and_eq_true, beq_iff_eq] at hm1
        rcases hm1 with ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
        simp only [Option.some.injEq] at h; subst h
        have hm := mkLin_sat hc (a7*b1) (a7*b2) (a7*b3) (a7*b4) (a7*b5) (a7*b6) (a7*b7)
        have heq : za * zb = (a7*b1)*P.T + (a7*b2)*P.N + (a7*b3)*k + (a7*b4)*m +
            (a7*b5)*((P.T*P.N : Nat) : ℤ) + (a7*b6)*((k*P.N : Nat) : ℤ) + (a7*b7) := by rw [hza, hzb]; ring
        rwa [heq]
      · simp only [Bool.and_eq_true, beq_iff_eq] at hm2
        rcases hm2 with ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
        simp only [Option.some.injEq] at h; subst h
        have hm := mkLin_sat hc (b7*a1) (b7*a2) (b7*a3) (b7*a4) (b7*a5) (b7*a6) (b7*a7)
        have heq : za * zb = (b7*a1)*P.T + (b7*a2)*P.N + (b7*a3)*k + (b7*a4)*m +
            (b7*a5)*((P.T*P.N : Nat) : ℤ) + (b7*a6)*((k*P.N : Nat) : ℤ) + (b7*a7) := by rw [hza, hzb]; ring
        rwa [heq]
      · simp only [Bool.and_eq_true, beq_iff_eq] at hm3
        rcases hm3 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
        simp only [Option.some.injEq] at h; subst h
        have hm := mkLin_sat hc b7 0 0 0 1 0 0
        have heq : za * zb = b7*P.T + 0*P.N + 0*k + 0*m + 1*((P.T*P.N : Nat) : ℤ) + 0*((k*P.N : Nat) : ℤ) + 0 := by
          rw [hza, hzb]; push_cast; ring
        rwa [heq]
      · simp only [Bool.and_eq_true, beq_iff_eq] at hm4
        rcases hm4 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
        simp only [Option.some.injEq] at h; subst h
        have hm := mkLin_sat hc a7 0 0 0 1 0 0
        have heq : za * zb = a7*P.T + 0*P.N + 0*k + 0*m + 1*((P.T*P.N : Nat) : ℤ) + 0*((k*P.N : Nat) : ℤ) + 0 := by
          rw [hza, hzb]; push_cast; ring
        rwa [heq]
      · simp only [Bool.and_eq_true, beq_iff_eq] at hm5
        rcases hm5 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
        simp only [Option.some.injEq] at h; subst h
        have hm := mkLin_sat hc 0 0 a7 0 0 a2 0
        have heq : za * zb = 0*P.T + 0*P.N + a7*k + 0*m + 0*((P.T*P.N : Nat) : ℤ) + a2*((k*P.N : Nat) : ℤ) + 0 := by
          rw [hza, hzb]; push_cast; ring
        rwa [heq]
      · simp only [Bool.and_eq_true, beq_iff_eq] at hm6
        rcases hm6 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
        simp only [Option.some.injEq] at h; subst h
        have hm := mkLin_sat hc 0 0 b7 0 0 b2 0
        have heq : za * zb = 0*P.T + 0*P.N + b7*k + 0*m + 0*((P.T*P.N : Nat) : ℤ) + b2*((k*P.N : Nat) : ℤ) + 0 := by
          rw [hza, hzb]; push_cast; ring
        rwa [heq]
    | _ => simp at h
  | _ => simp [evalA2] at h

private theorem eval_klen_sound {P : FwdParams} {k m tid : Nat} {M₀ : Mem ℝ}
    {ctx : ACtx} {env : Var → Option (Val ℝ)}
    {onCarried : Nat → Nat → Nat → ℤ → ℤ → Option (Val ℝ)} {allowRed : Bool}
    (he : EnvMatches P k m tid ctx env onCarried allowRed) :
    evalValWith onCarried allowRed env M₀
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) klenSelpTerm (.var (.param 96 .w32))) =
    some (.int (P.klen : ℤ)) := by
  have hp376 := P.hp376_r; have hp388 := P.hp388_r; have hp96 := P.hp96_r
  have hkpos := P.hklen_pos; have hklt := P.hklen_lt; have hkeq := P.hklen_eq
  simp only [klenSelpTerm, evalValWith, he.hp376, he.hp388, he.hp96, bind, Option.bind,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Cmp.eval, Option.map_some]
  have hts0 : toSigned .w64 0 = 0 := by unfold toSigned Width.bits; norm_num
  have hts376 : (toSigned .w64 P.p376 = 0) ↔ (P.p376 = 0) := by
    unfold toSigned Width.bits; norm_num; split_ifs <;> omega
  by_cases h0 : P.p376 = 0
  · have hd : decide (toSigned .w64 P.p376 = toSigned .w64 0) = true := by
      rw [decide_eq_true_eq, hts0, hts376]; exact h0
    simp only [hd, Bool.false_eq_true, ↓reduceIte, ITy.read, Width.bits, IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq, true_and]
    rw [toSigned_w32_eq (by omega) (by omega), toSigned_w32_eq hp96.1 hp96.2, one_mul]
    have : P.p96 = P.klen := by simp [h0] at hkeq; omega
    rw [this]; exact Int.emod_eq_of_lt (a := (P.klen : ℤ)) (b := 2 ^ 32) (by omega) (by norm_num; omega)
  · have hd : decide (toSigned .w64 P.p376 = toSigned .w64 0) = false := by
      rw [decide_eq_false_iff_not, hts0, hts376]; exact h0
    simp only [hd, Bool.false_eq_true, ↓reduceIte, Val.int.injEq, zero_ne_one,
      ITy.read, Width.bits, IBin.eval, Option.map_some, Option.some.injEq]
    rw [toSigned_w32_eq hp388.1 hp388.2, toSigned_w32_eq hp96.1 hp96.2]
    have : P.p388 * P.p96 = P.klen := by simp [h0] at hkeq; exact hkeq.symm
    rw [this]; exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)

/-! ### Top-Level Structural Soundness `evalA_sound` -/

theorem evalA_sound {P : FwdParams} {k m tid : Nat} {M₀ : Mem ℝ}
    {onCarried : Nat → Nat → Nat → ℤ → ℤ → Option (Val ℝ)} {allowRed : Bool} :
    ∀ (t : SymTerm) (ctx : ACtx) (env : Var → Option (Val ℝ)) (av : AVal),
      ACtxMatches P k m tid ctx →
      EnvMatches P k m tid ctx env onCarried allowRed →
      evalA t ctx = some av →
      ∃ z : ℤ, evalValWith onCarried allowRed env M₀ t = some (.int z) ∧ av.Satisfies P k m z
  | .const z, ctx, env, av, _, _, h => by
    simp only [evalA, Option.some.injEq] at h; subst h; exact ⟨z, rfl, rfl⟩
  | .unknown, ctx, env, av, _, _, h => by simp [evalA] at h
  | .var v, ctx, env, av, hc, he, h => by
    simp only [evalA] at h
    cases v with
    | sreg sr =>
      cases sr with
      | ctaidX => simp only [Option.some.injEq] at h; subst h; exact ⟨P.ctaidX, by simp [evalValWith, he.hctaid], rfl⟩
      | nctaidX => simp only [Option.some.injEq] at h; subst h; exact ⟨P.nctaidX, by simp [evalValWith, he.hncta], rfl⟩
      | _ => simp at h
    | param off w =>
      dsimp only at h
      by_cases hp : (off == 2276 && w == .w32) = true
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hp; rcases hp with ⟨rfl, rfl⟩
        exact ⟨P.totalTiles, by simp [evalValWith, he.htot], rfl⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | tmapBytes off =>
      dsimp only at h
      by_cases h1 : (off == 448) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [beq_iff_eq] at h1; subst h1
        exact ⟨16384, by simp [evalValWith, he.htm448], rfl⟩
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (off == 640) = true
      · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [beq_iff_eq] at h2; subst h2
        exact ⟨28672, by simp [evalValWith, he.htm640], rfl⟩
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (off == 832) = true
      · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [beq_iff_eq] at h3; subst h3
        exact ⟨28672, by simp [evalValWith, he.htm832], rfl⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | tid =>
      dsimp only at h; split_ifs at h with htz; simp only [Option.some.injEq] at h; subst h
      exact ⟨0, by simp [evalValWith, he.htid, hc.htidZero htz], rfl⟩
    | iter d =>
      dsimp only at h
      by_cases h0 : (d == 0 && ctx.hasIter0) = true
      · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at h0; rcases h0 with ⟨rfl, hi0⟩
        exact ⟨k, by simp [evalValWith, he.hiter0 hi0], by simpa using mkLin_sat hc 0 0 1 0 0 0 0⟩
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : (d == 1 && ctx.hasIter1) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨rfl, hi1⟩
        exact ⟨m, by simp [evalValWith, he.hiter1 hi1], by simpa using mkLin_sat hc 0 0 0 1 0 0 0⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | _ => simp at h
  | .app1 f a, ctx, env, av, hc, he, h => by
    simp only [evalA] at h
    rcases hva : evalA a ctx with _ | va
    · rw [hva] at h; cases h
    · rw [hva] at h
      obtain ⟨za, heva, hsatA⟩ := evalA_sound (M₀ := M₀) a ctx env va hc he hva
      obtain ⟨z, hevz, hsatZ⟩ := evalA1_sound (M₀ := M₀) hc hsatA h
      exact ⟨z, by simp [evalValWith, heva, hevz], hsatZ⟩
  | .app2 f a b, ctx, env, av, hc, he, h => by
    cases f with
    | carried s c idx =>
      unfold evalA at h; dsimp only at h
      by_cases hp1 : (symTermEq a (.const 0) && symTermEq b (.const 0)) = true
      · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.and_eq_true, symTermEq_iff] at hp1; rcases hp1 with ⟨rfl, rfl⟩
        split_ifs at h with hcm h1 h2 h3 h4
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
          simp only [Option.some.injEq] at h; subst h
          exact ⟨0, by simp [evalValWith, (he.hcar0 (by simpa using hcm)).1], rfl⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at h2; rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
          simp only [Option.some.injEq] at h; subst h
          exact ⟨1, by simp [evalValWith, (he.hcar0 (by simpa using hcm)).2.1], rfl⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at h3; rcases h3 with ⟨⟨rfl, rfl⟩, rfl⟩
          simp only [Option.some.injEq] at h; subst h
          exact ⟨0, by simp [evalValWith, (he.hcar0 (by simpa using hcm)).2.2.1], rfl⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at h4; rcases h4 with ⟨⟨rfl, rfl⟩, rfl⟩
          simp only [Option.some.injEq] at h; subst h
          exact ⟨0, by simp [evalValWith, (he.hcar0 (by simpa using hcm)).2.2.2], rfl⟩
      simp only [hp1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hp2 : (symTermEq a (.const 0) && symTermEq b (.var (.iter 0))) = true
      · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.and_eq_true, symTermEq_iff] at hp2; rcases hp2 with ⟨rfl, rfl⟩
        have hb0 := hc.hb0Mod4
        split_ifs at h with hni0 h5 h6 h7 h8
        · have hi0 : ctx.hasIter0 = true := by cases hx : ctx.hasIter0 <;> simp [hx] at hni0 ⊢
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h5
          rcases h5 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hcm⟩; simp only [Option.some.injEq] at h; subst h
          exact ⟨((k * P.N) % 2 : Nat), by simp [evalValWith, he.hiter0 hi0, (he.hcar2988k ⟨hi0, hcm⟩).1], by simp [AVal.Satisfies]; omega⟩
        · have hi0 : ctx.hasIter0 = true := by cases hx : ctx.hasIter0 <;> simp [hx] at hni0 ⊢
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h6
          rcases h6 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hcm⟩; simp only [Option.some.injEq] at h; subst h
          exact ⟨((1 + (k * P.N) / 2) % 2 : Nat), by simp [evalValWith, he.hiter0 hi0, (he.hcar2988k ⟨hi0, hcm⟩).2], by simp [AVal.Satisfies]; omega⟩
        · have hi0 : ctx.hasIter0 = true := by cases hx : ctx.hasIter0 <;> simp [hx] at hni0 ⊢
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h7
          rcases h7 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hcm⟩; simp only [Option.some.injEq] at h; subst h
          exact ⟨((k * P.N) % 2 : Nat), by simp [evalValWith, he.hiter0 hi0, (he.hcar285k ⟨hi0, hcm⟩).1], by simp [AVal.Satisfies]; omega⟩
        · have hi0 : ctx.hasIter0 = true := by cases hx : ctx.hasIter0 <;> simp [hx] at hni0 ⊢
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h8
          rcases h8 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hcm⟩; simp only [Option.some.injEq] at h; subst h
          exact ⟨(((k * P.N) / 2) % 2 : Nat), by simp [evalValWith, he.hiter0 hi0, (he.hcar285k ⟨hi0, hcm⟩).2], by simp [AVal.Satisfies]; omega⟩
      simp only [hp2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hp3 : (symTermEq a (.const 0) && symTermEq b (.var (.bound 900000))) = true
      · simp only [hp3, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.and_eq_true, symTermEq_iff] at hp3; rcases hp3 with ⟨rfl, rfl⟩
        split_ifs at h with hgb h9 h10
        · simp only [Bool.and_eq_true, beq_iff_eq] at hgb h9
          rcases hgb with ⟨hcm0, hbd⟩; rcases h9 with ⟨⟨rfl, rfl⟩, rfl⟩
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨j, hjLt, hjEnv, hjMod⟩ := he.hbound hbd
          exact ⟨((j * P.N) % 2 : Nat), by simp [evalValWith, hjEnv, (he.hcarAll hcm0 j hjLt).1], by simp [AVal.Satisfies]; omega⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at hgb h10
          rcases hgb with ⟨hcm0, hbd⟩; rcases h10 with ⟨⟨rfl, rfl⟩, rfl⟩
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨j, hjLt, hjEnv, hjMod⟩ := he.hbound hbd
          exact ⟨((j * P.N) % 2 : Nat), by simp [evalValWith, hjEnv, (he.hcarAll hcm0 j hjLt).2], by simp [AVal.Satisfies]; omega⟩
      simp only [hp3, Bool.false_eq_true, ↓reduceIte] at h
      rcases hva : evalA a ctx with _ | va
      · rw [hva] at h; cases h
      rcases hvb : evalA b ctx with _ | vb
      · rw [hva, hvb] at h; cases h
      rw [hva, hvb] at h; dsimp only at h
      obtain ⟨za, heva, hsatA⟩ := evalA_sound (M₀ := M₀) a ctx env va hc he hva
      obtain ⟨zb, hevb, hsatB⟩ := evalA_sound (M₀ := M₀) b ctx env vb hc he hvb
      split_ifs at h with hT ht1 ht2
      · simp only [Bool.and_eq_true, beq_iff_eq] at hT ht1
        rcases hT with ⟨⟨⟨rfl, rfl⟩, hcm0⟩, hend⟩; rcases ht1 with ⟨⟨rfl, rfl⟩, rfl⟩
        simp only [Option.some.injEq] at h; subst h
        simp only [AVal.Satisfies] at hsatA hsatB
        have hzb : zb = P.T := by omega
        have hbE := hc.hbEndMod4 hend
        exact ⟨((P.T * P.N) % 2 : Nat), by simp [evalValWith, heva, hevb, hsatA, hzb, (he.hcarT hcm0).1], by simp [AVal.Satisfies]; omega⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hT ht2
        rcases hT with ⟨⟨⟨rfl, rfl⟩, hcm0⟩, hend⟩; rcases ht2 with ⟨⟨rfl, rfl⟩, rfl⟩
        simp only [Option.some.injEq] at h; subst h
        simp only [AVal.Satisfies] at hsatA hsatB
        have hzb : zb = P.T := by omega
        have hbE := hc.hbEndMod4 hend
        exact ⟨((1 + (P.T * P.N) / 2) % 2 : Nat), by simp [evalValWith, heva, hevb, hsatA, hzb, (he.hcarT hcm0).2], by simp [AVal.Satisfies]; omega⟩
    | ibin op ty =>
      by_cases hml : op = .mulLo ∧ ty = { basic := .s, width := .w32 }
      · rcases hml with ⟨rfl, rfl⟩
        unfold evalA at h; dsimp only at h
        split_ifs at h with hk
        · simp only [Bool.and_eq_true, symTermEq_iff] at hk; rcases hk with ⟨rfl, rfl⟩
          simp only [Option.some.injEq] at h; subst h
          exact ⟨P.klen, eval_klen_sound he, rfl⟩
        · rcases hva : evalA a ctx with _ | va
          · rw [hva] at h; cases h
          rcases hvb : evalA b ctx with _ | vb
          · rw [hva, hvb] at h; cases h
          rw [hva, hvb] at h
          obtain ⟨za, heva, hsatA⟩ := evalA_sound (M₀ := M₀) a ctx env va hc he hva
          obtain ⟨zb, hevb, hsatB⟩ := evalA_sound (M₀ := M₀) b ctx env vb hc he hvb
          obtain ⟨z, hevz, hsatZ⟩ := evalA2IBin_sound (M₀ := M₀) (env := env) hc hsatA hsatB h
          exact ⟨z, by simp [evalValWith, heva, hevb, hevz], hsatZ⟩
      · have hne : evalA (.app2 (.ibin op ty) a b) ctx =
            match evalA a ctx, evalA b ctx with
            | some va, some vb => evalA2 ctx (.ibin op ty) va vb
            | _, _ => none := by
          cases op <;> try rfl
          by_cases hty : ty = { basic := .s, width := .w32 }
          · exact absurd ⟨rfl, hty⟩ hml
          · cases ty with
            | mk bas wid => cases bas <;> cases wid <;> first | exact absurd rfl hty | rfl
        rw [hne] at h
        rcases hva : evalA a ctx with _ | va
        · rw [hva] at h; cases h
        rcases hvb : evalA b ctx with _ | vb
        · rw [hva, hvb] at h; cases h
        rw [hva, hvb] at h
        obtain ⟨za, heva, hsatA⟩ := evalA_sound (M₀ := M₀) a ctx env va hc he hva
        obtain ⟨zb, hevb, hsatB⟩ := evalA_sound (M₀ := M₀) b ctx env vb hc he hvb
        obtain ⟨z, hevz, hsatZ⟩ := evalA2_sound (M₀ := M₀) (env := env) hc hsatA hsatB h
        exact ⟨z, by simp [evalValWith, heva, hevb, hevz], hsatZ⟩
    | _ =>
      simp only [evalA] at h
      rcases hva : evalA a ctx with _ | va
      · rw [hva] at h; cases h
      rcases hvb : evalA b ctx with _ | vb
      · rw [hva, hvb] at h; cases h
      rw [hva, hvb] at h
      obtain ⟨za, heva, hsatA⟩ := evalA_sound (M₀ := M₀) a ctx env va hc he hva
      obtain ⟨zb, hevb, hsatB⟩ := evalA_sound (M₀ := M₀) b ctx env vb hc he hvb
      obtain ⟨z, hevz, hsatZ⟩ := evalA2_sound (M₀ := M₀) (env := env) hc hsatA hsatB h
      exact ⟨z, by simp [evalValWith, heva, hevb, hevz], hsatZ⟩
  | .app3 f a b c, ctx, env, av, hc, he, h => by
    cases f with
    | selp =>
      unfold evalA at h; dsimp only at h
      rcases hva : evalA a ctx with _ | va
      · rw [hva] at h; cases h
      rw [hva] at h; dsimp only at h
      obtain ⟨za, heva, hsatA⟩ := evalA_sound (M₀ := M₀) a ctx env va hc he hva
      by_cases h1 : (va == .const 1) = true
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; simp only [beq_iff_eq] at h1; subst h1
        simp only [AVal.Satisfies] at hsatA; rw [hsatA] at heva
        obtain ⟨zb, hevb, hsatB⟩ := evalA_sound (M₀ := M₀) b ctx env av hc he h
        exact ⟨zb, by simp [evalValWith, heva, hevb], hsatB⟩
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h0 : (va == .const 0) = true
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h; simp only [beq_iff_eq] at h0; subst h0
        simp only [AVal.Satisfies] at hsatA; rw [hsatA] at heva
        obtain ⟨zc, hevc, hsatC⟩ := evalA_sound (M₀ := M₀) c ctx env av hc he h
        exact ⟨zc, by simp [evalValWith, heva, hevc], hsatC⟩
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlk : (va == .le0K) = true
      · simp only [hlk, Bool.false_eq_true, ↓reduceIte] at h; simp only [beq_iff_eq] at hlk; subst hlk
        simp only [AVal.Satisfies] at hsatA; rw [hsatA] at heva
        by_cases hlkB : (evalA b ctx == some (.const 0)) = true
        · simp only [hlkB, Bool.false_eq_true, ↓reduceIte] at h; simp only [beq_iff_eq] at hlkB
          obtain ⟨zb, hevb, hsatB⟩ := evalA_sound (M₀ := M₀) b ctx env (.const 0) hc he hlkB
          simp only [AVal.Satisfies] at hsatB
          rcases hvc : evalA c ctx with _ | vc
          · rw [hvc] at h; cases h
          rw [hvc] at h; dsimp only [Option.bind] at h
          obtain ⟨zc, hevc, hsatC⟩ := evalA_sound (M₀ := M₀) c ctx env vc hc he hvc
          rcases hvL : vc.toLin? with _ | ⟨c1,c2,c3,c4,c5,c6,c7⟩
          · rw [hvL] at h; cases h
          rw [hvL] at h; dsimp only at h
          split_ifs at h with hcz
          simp only [Bool.and_eq_true, beq_iff_eq] at hcz
          rcases hcz with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          simp only [Option.some.injEq] at h; subst h
          have hzc := toLin_sat hsatC hvL
          by_cases hk0 : k = 0
          · refine ⟨0, by simp [evalValWith, heva, hevb, hk0, hsatB, bind, Option.bind], ?_⟩
            simpa [hk0] using mkLin_sat hc 0 0 c3 0 0 c6 0
          · refine ⟨zc, by simp [evalValWith, heva, hevc, hk0, show ¬((k : ℤ) ≤ 0) by omega, bind, Option.bind], ?_⟩
            have hm := mkLin_sat hc 0 0 c3 0 0 c6 0
            have heq : zc = 0*P.T + 0*P.N + c3*k + 0*m + 0*((P.T*P.N : Nat) : ℤ) + c6*((k*P.N : Nat) : ℤ) + 0 := by omega
            rwa [heq]
        · simp only [hlkB, Bool.false_eq_true, ↓reduceIte] at h; cases h
      simp only [hlk, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : (va == .le0T) = true
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h; simp only [beq_iff_eq] at hlt; subst hlt
        simp only [AVal.Satisfies] at hsatA; rw [hsatA] at heva
        by_cases hltB : (evalA b ctx == some (.const 0)) = true
        · simp only [hltB, Bool.false_eq_true, ↓reduceIte] at h; simp only [beq_iff_eq] at hltB
          obtain ⟨zb, hevb, hsatB⟩ := evalA_sound (M₀ := M₀) b ctx env (.const 0) hc he hltB
          simp only [AVal.Satisfies] at hsatB
          rcases hvc : evalA c ctx with _ | vc
          · rw [hvc] at h; cases h
          rw [hvc] at h; dsimp only [Option.bind] at h
          obtain ⟨zc, hevc, hsatC⟩ := evalA_sound (M₀ := M₀) c ctx env vc hc he hvc
          rcases hvL : vc.toLin? with _ | ⟨c1,c2,c3,c4,c5,c6,c7⟩
          · rw [hvL] at h; cases h
          rw [hvL] at h; dsimp only at h
          split_ifs at h with hcz
          simp only [Bool.and_eq_true, beq_iff_eq] at hcz
          rcases hcz with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          simp only [Option.some.injEq] at h; subst h
          have hzc := toLin_sat hsatC hvL
          by_cases hT0 : P.T = 0
          · refine ⟨0, by simp [evalValWith, heva, hevb, hT0, hsatB, bind, Option.bind], ?_⟩
            simpa [hT0] using mkLin_sat hc c1 0 0 0 c5 0 0
          · refine ⟨zc, by simp [evalValWith, heva, hevc, hT0, show ¬((P.T : ℤ) ≤ 0) by omega, bind, Option.bind], ?_⟩
            have hm := mkLin_sat hc c1 0 0 0 c5 0 0
            have heq : zc = c1*P.T + 0*P.N + 0*k + 0*m + c5*((P.T*P.N : Nat) : ℤ) + 0*((k*P.N : Nat) : ℤ) + 0 := by omega
            rwa [heq]
        · simp only [hltB, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | reduce op bv =>
      cases op with
      | iadd =>
        by_cases hbv : bv = 900000
        · subst hbv
          unfold evalA at h; dsimp only at h
          by_cases hcm : (ctx.carMode != 0) = true
          · simp only [hcm, Bool.false_eq_true, ↓reduceIte] at h; cases h
          simp only [hcm, Bool.false_eq_true, ↓reduceIte] at h
          have hcm0 : ctx.carMode = 0 := by simpa using hcm
          have hred := he.hred hcm0; subst hred
          by_cases ha0 : (evalA a ctx == some (.const 0)) = true
          · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h; simp only [beq_iff_eq] at ha0
            obtain ⟨za, heva, hsatA⟩ := evalA_sound (M₀ := M₀) a ctx env (.const 0) hc he ha0
            simp only [AVal.Satisfies] at hsatA; rw [hsatA] at heva
            rcases hvb : evalA b ctx with _ | vHi
            · rw [hvb] at h; cases h
            rw [hvb] at h; dsimp only at h
            obtain ⟨zb, hevb, hsatB⟩ := evalA_sound (M₀ := M₀) b ctx env vHi hc he hvb
            set exp0 := mkHalf ctx 0 0 0 1 1 0
            set exp1 := mkHalf ctx 0 0 0 1 0 0
            have hbody : ∀ (s : Nat) (hs : s < 2),
                evalA c { ctx with hasBound := true, jNMod2 := s } = some exp0 →
                evalA c { ctx with hasBound := true, jNMod2 := 1 - s } = some exp1 →
                ∀ (j : Nat), j < 2147483648 →
                  evalValWith onCarried true (fun v => if v == .bound 900000 then some (.int (j : ℤ)) else env v) M₀ c =
                    some (.int (if (j * P.N) % 2 = s then ((P.N : ℤ) + 1) / 2 else (P.N : ℤ) / 2)) := by
              intro s hs hrS hrO j hjLt
              set ctxJ : ACtx := { ctx with hasBound := true, jNMod2 := (j * P.N) % 2 }
              have hcJ : ACtxMatches P k m tid ctxJ :=
                { hisT0 := hc.hisT0, hisN1 := hc.hisN1, hnMod2 := hc.hnMod2, hnMod4 := hc.hnMod4,
                  hkMod2 := hc.hkMod2, hb0Mod4 := hc.hb0Mod4, hmMod4 := hc.hmMod4,
                  hbEndMod4 := hc.hbEndMod4, htMod2 := hc.htMod2, htidZero := hc.htidZero,
                  hk_lt := hc.hk_lt, hm_le := hc.hm_le }
              have heJ : EnvMatches P k m tid ctxJ
                  (fun v => if v == .bound 900000 then some (.int (j : ℤ)) else env v) onCarried true :=
                { hctaid := by simpa using he.hctaid, hncta := by simpa using he.hncta,
                  htot := by simpa using he.htot, hp376 := by simpa using he.hp376,
                  hp388 := by simpa using he.hp388, hp96 := by simpa using he.hp96,
                  htm448 := by simpa using he.htm448, htm640 := by simpa using he.htm640,
                  htm832 := by simpa using he.htm832, htid := by simpa using he.htid,
                  hiter0 := fun h => by simpa using he.hiter0 h, hiter1 := fun h => by simpa using he.hiter1 h,
                  hred := he.hred, hcar0 := he.hcar0, hcar2988k := he.hcar2988k,
                  hcar285k := he.hcar285k, hcarT := he.hcarT, hcarAll := he.hcarAll,
                  hbound := fun _ => ⟨j, hjLt, by simp, by simp [ctxJ]⟩ }
              by_cases hj : (j * P.N) % 2 = s
              · have hctxEq : ctxJ = { ctx with hasBound := true, jNMod2 := s } := by simp [ctxJ, hj]
                rw [hctxEq] at hcJ heJ
                obtain ⟨zv, hevv, hsatv⟩ := evalA_sound (M₀ := M₀) c _ _ exp0 hcJ heJ hrS
                have hm := mkHalf_sat hc 0 0 0 1 1 0 (Or.inl rfl)
                have hvEq : zv = ((P.N : ℤ) + 1) / 2 := by
                  have h1 : exp0.Satisfies P k m (((P.N : ℤ) + 1) / 2) := by
                    simpa [exp0, zero_mul, zero_add, one_mul, add_zero] using hm
                  have hch : (∃ x, exp0 = .const x) ∨ (∃ a b c d e, exp0 = .half a b c d e) := by
                    unfold exp0 mkHalf; split_ifs <;> simp
                  rcases hch with ⟨x, hex⟩ | ⟨a, b, c, d, e, hex⟩ <;>
                  · rw [hex] at hsatv h1; simp [AVal.Satisfies] at hsatv h1; omega
                simp only [hj, ↓reduceIte, hevv, hvEq]
              · have hj' : (j * P.N) % 2 = 1 - s := by omega
                have hctxEq : ctxJ = { ctx with hasBound := true, jNMod2 := 1 - s } := by simp [ctxJ, hj']
                rw [hctxEq] at hcJ heJ
                obtain ⟨zv, hevv, hsatv⟩ := evalA_sound (M₀ := M₀) c _ _ exp1 hcJ heJ hrO
                have hm := mkHalf_sat hc 0 0 0 1 0 0 (Or.inl rfl)
                have hvEq : zv = (P.N : ℤ) / 2 := by
                  have h1 : exp1.Satisfies P k m ((P.N : ℤ) / 2) := by
                    simpa [exp1, zero_mul, zero_add, one_mul, add_zero] using hm
                  have hch : (∃ x, exp1 = .const x) ∨ (∃ a b c d e, exp1 = .half a b c d e) := by
                    unfold exp1 mkHalf; split_ifs <;> simp
                  rcases hch with ⟨x, hex⟩ | ⟨a, b, c, d, e, hex⟩ <;>
                  · rw [hex] at hsatv h1; simp [AVal.Satisfies] at hsatv h1; omega
                simp only [hj, ↓reduceIte, hevv, hvEq]
            have hfold_opt : ∀ (s K : Nat) (hs : s < 2) (step : Option ℤ → Nat → Option ℤ),
                (∀ (sv : ℤ) (j : Nat), j < K → step (some sv) j =
                  some (sv + (if (j * P.N) % 2 = s then ((P.N : ℤ) + 1) / 2 else (P.N : ℤ) / 2))) →
                (List.range K).foldl step (some (0 : ℤ)) = some (((K * P.N + (1 - s) : Nat) : ℤ) / 2) := by
              intro s K hs step hstep
              have hgo : ∀ (init : ℤ) (M : Nat), M ≤ K →
                  (List.range M).foldl step (some init) =
                  some ((List.range M).foldl (init := init) (fun acc j =>
                    acc + (if (j * P.N) % 2 = s then ((P.N : ℤ) + 1) / 2 else (P.N : ℤ) / 2))) := by
                intro init M hM
                induction M generalizing init with
                | zero => simp
                | succ M ih =>
                  rw [List.range_succ, List.foldl_append, List.foldl_append, ih init (by omega)]
                  simp only [List.foldl_cons, List.foldl_nil, hstep _ M (by omega)]
              rw [hgo 0 K (le_refl K), sum_stagePhases P.N K s hs]
            by_cases hcase0 : (evalA c { ctx with hasBound := true, jNMod2 := 0 } == some exp0 &&
                               evalA c { ctx with hasBound := true, jNMod2 := 1 } == some exp1) = true
            · simp only [hcase0, Bool.false_eq_true, ↓reduceIte] at h
              simp only [Bool.and_eq_true, beq_iff_eq] at hcase0
              have hb := hbody 0 (by omega) hcase0.1 hcase0.2
              split_ifs at h with hk0 hT0
              · simp only [beq_iff_eq] at hk0; subst hk0; simp only [Option.some.injEq] at h; subst h
                simp only [AVal.Satisfies] at hsatB; have hzb : zb = k := by omega
                refine ⟨((k * P.N + 1 : Nat) : ℤ) / 2, ?_, by simpa [zero_mul, zero_add, one_mul, add_zero] using mkHalf_sat hc 0 1 0 0 1 0 (Or.inl rfl)⟩
                simp only [evalValWith, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heva, hevb, hzb, Option.bind_eq_bind, Option.bind_some]
                by_cases hk : k = 0
                · simp [hk]
                · simp only [show ¬((k : ℤ) ≤ 0) by omega, ↓reduceIte, sub_zero, Int.toNat_natCast]
                  rw [hfold_opt 0 k (by omega) _ (fun sv j hj => by simp only [Option.bind_some, zero_add, hb j (Nat.lt_trans hj hc.hk_lt)])]; rfl
              · simp only [Bool.and_eq_true, beq_iff_eq] at hT0; rcases hT0 with ⟨rfl, hend⟩; simp only [Option.some.injEq] at h; subst h
                simp only [AVal.Satisfies] at hsatB; have hzb : zb = P.T := by omega
                refine ⟨((P.T * P.N + 1 : Nat) : ℤ) / 2, ?_, by simpa [zero_mul, zero_add, one_mul, add_zero] using mkHalf_sat hc 1 0 0 0 1 0 (Or.inr hend)⟩
                simp only [evalValWith, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heva, hevb, hzb, Option.bind_eq_bind, Option.bind_some]
                by_cases hT : P.T = 0
                · simp [hT]
                · simp only [show ¬((P.T : ℤ) ≤ 0) by omega, ↓reduceIte, sub_zero, Int.toNat_natCast]
                  rw [hfold_opt 0 P.T (by omega) _ (fun sv j hj => by simp only [Option.bind_some, zero_add, hb j (Nat.lt_trans hj P.hT_lt)])]; rfl
            simp only [hcase0, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hcase1 : (evalA c { ctx with hasBound := true, jNMod2 := 0 } == some exp1 &&
                               evalA c { ctx with hasBound := true, jNMod2 := 1 } == some exp0) = true
            · simp only [hcase1, Bool.false_eq_true, ↓reduceIte] at h
              simp only [Bool.and_eq_true, beq_iff_eq] at hcase1
              have hb := hbody 1 (by omega) hcase1.2 hcase1.1
              split_ifs at h with hk1 hT1
              · simp only [beq_iff_eq] at hk1; subst hk1; simp only [Option.some.injEq] at h; subst h
                simp only [AVal.Satisfies] at hsatB; have hzb : zb = k := by omega
                refine ⟨((k * P.N : Nat) : ℤ) / 2, ?_, by simpa [zero_mul, zero_add, one_mul, add_zero] using mkHalf_sat hc 0 1 0 0 0 0 (Or.inl rfl)⟩
                simp only [evalValWith, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heva, hevb, hzb, Option.bind_eq_bind, Option.bind_some]
                by_cases hk : k = 0
                · simp [hk]
                · simp only [show ¬((k : ℤ) ≤ 0) by omega, ↓reduceIte, sub_zero, Int.toNat_natCast]
                  rw [hfold_opt 1 k (by omega) _ (fun sv j hj => by simp only [Option.bind_some, zero_add, hb j (Nat.lt_trans hj hc.hk_lt)])]; simp
              · simp only [Bool.and_eq_true, beq_iff_eq] at hT1; rcases hT1 with ⟨rfl, hend⟩; simp only [Option.some.injEq] at h; subst h
                simp only [AVal.Satisfies] at hsatB; have hzb : zb = P.T := by omega
                refine ⟨((P.T * P.N : Nat) : ℤ) / 2, ?_, by simpa [zero_mul, zero_add, one_mul, add_zero] using mkHalf_sat hc 1 0 0 0 0 0 (Or.inr hend)⟩
                simp only [evalValWith, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heva, hevb, hzb, Option.bind_eq_bind, Option.bind_some]
                by_cases hT : P.T = 0
                · simp [hT]
                · simp only [show ¬((P.T : ℤ) ≤ 0) by omega, ↓reduceIte, sub_zero, Int.toNat_natCast]
                  rw [hfold_opt 1 P.T (by omega) _ (fun sv j hj => by simp only [Option.bind_some, zero_add, hb j (Nat.lt_trans hj P.hT_lt)])]; simp
            · simp only [hcase1, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp [evalA, hbv] at h
      | _ => simp [evalA] at h
    | _ => simp [evalA] at h



/-! ## 4. Reflective Checkers & Complete DLF Bridge to `Fwd2D` -/

abbrev evalAC (ctx : ACtx) (t : SymTerm) : Option AVal := evalA t ctx

def AVal.isExact : AVal → Bool
  | .const _ | .lin _ _ _ _ _ _ _ | .half _ _ _ _ _ => true
  | _ => false

def AVal.evalZ (P : FwdParams) (k m : Nat) : AVal → ℤ
  | .const c => c
  | .lin aT aN aK aM aB aB0 c =>
      aT * (P.T : ℤ) + aN * (P.N : ℤ) + aK * (k : ℤ) + aM * (m : ℤ) +
      aB * ((P.T * P.N : Nat) : ℤ) + aB0 * ((k * P.N : Nat) : ℤ) + c
  | .half cB cB0 cM cN d =>
      (cB * ((P.T * P.N : Nat) : ℤ) + cB0 * ((k * P.N : Nat) : ℤ) +
       cM * (m : ℤ) + cN * (P.N : ℤ)) / 2 + d
  | _ => 0

theorem AVal.satisfies_eq_evalZ {P : FwdParams} {k m : Nat} {v : AVal} {z : ℤ}
    (hex : v.isExact = true) (hs : v.Satisfies P k m z) : z = v.evalZ P k m := by
  cases v <;> simp [AVal.isExact] at hex
  all_goals exact hs

theorem mkLin_isExact (ctx : ACtx) (aT aN aK aM aB aB0 c : ℤ) :
    (mkLin ctx aT aN aK aM aB aB0 c).isExact = true := by
  unfold mkLin; cases ctx.isT0 <;> cases ctx.isN1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> rfl

theorem mkHalf_isExact (ctx : ACtx) (cB cB0 cM cN cOff d : ℤ) :
    (mkHalf ctx cB cB0 cM cN cOff d).isExact = true := by
  unfold mkHalf; split_ifs <;> rfl

theorem mkLin_evalZ {P : FwdParams} {k m tid : Nat} {ctx : ACtx}
    (hc : ACtxMatches P k m tid ctx) (aT aN aK aM aB aB0 c : ℤ) :
    (mkLin ctx aT aN aK aM aB aB0 c).evalZ P k m =
      aT * (P.T : ℤ) + aN * (P.N : ℤ) + aK * (k : ℤ) + aM * (m : ℤ) +
      aB * ((P.T * P.N : Nat) : ℤ) + aB0 * ((k * P.N : Nat) : ℤ) + c :=
  (AVal.satisfies_eq_evalZ (mkLin_isExact ctx aT aN aK aM aB aB0 c) (mkLin_sat hc aT aN aK aM aB aB0 c)).symm

theorem mkHalf_evalZ {P : FwdParams} {k m tid : Nat} {ctx : ACtx}
    (hc : ACtxMatches P k m tid ctx) (cB cB0 cM cN cOff d : ℤ)
    (hcB : cB = 0 ∨ ctx.hasEnd = true) :
    (mkHalf ctx cB cB0 cM cN cOff d).evalZ P k m =
      (cB * ((P.T * P.N : Nat) : ℤ) + cB0 * ((k * P.N : Nat) : ℤ) +
       cM * (m : ℤ) + cN * (P.N : ℤ) + cOff) / 2 + d :=
  (AVal.satisfies_eq_evalZ (mkHalf_isExact ctx cB cB0 cM cN cOff d) (mkHalf_sat hc cB cB0 cM cN cOff d hcB)).symm

-- Action templates matching `Fwd2D`
inductive ActTpl where
  | barSync (id : Nat) (num : AVal)
  | barArrive (id : Nat) (num : AVal)
  | mbarArrive (b amt : Nat) (num : AVal)
  | mbarWaitP (b par : Nat) (num : AVal)
  | tmaLoad (b : Nat) (slot : AVal) (bytes : Nat) (num : AVal)
  | wgIssue (w : Nat) (idx : AVal)
  | wgWait (w : Nat) (idx : AVal)
  deriving DecidableEq, Repr

def ActTpl.evalActs (P : FwdParams) (k m : Nat) : ActTpl → List (SyncAct × ℤ × Bool)
  | .barSync id num =>
      let z := num.evalZ P k m
      [(.contrib (barObjId id) 1, z, false), (.waitRound (barObjId id), z, false)]
  | .barArrive id num => [(.contrib (barObjId id) 1, num.evalZ P k m, false)]
  | .mbarArrive b amt num => [(.contrib (mbarObjId b) amt, num.evalZ P k m, false)]
  | .mbarWaitP b par num => [(.waitParity (mbarObjId b) par, num.evalZ P k m, false)]
  | .tmaLoad _ slot _ _ => [(.contrib (copyObjId (2 * (slot.evalZ P k m).toNat)) 1, 0, false)]
  | .wgIssue w idx => [(.contrib (wgObjId w (idx.evalZ P k m).toNat) 1, 0, false)]
  | .wgWait w idx => [(.waitParity (wgObjId w (idx.evalZ P k m).toNat) 0, 0, false)]

def ActTpl.evalCopies (P : FwdParams) (k m : Nat) : ActTpl → List (List (SyncAct × ℤ))
  | .tmaLoad b slot bytes num =>
      [[(.waitParity (copyObjId (2 * (slot.evalZ P k m).toNat)) 0, 0),
        (.contrib (mbarObjId b) bytes, num.evalZ P k m)]]
  | _ => []

def isNoopOp : SyncOpSym → Bool
  | .warpCollective _ _ | .wgCommit _ | .mbarExpectTx _ _ | .warpSyncNum _ _ => true
  | _ => false

def matchOp (ctx : ACtx) (op : SyncOpSym) (numT : SymTerm) (tpl : ActTpl) : Bool :=
  match op, tpl with
  | .barSyncAt id _, .barSync id' num => id == id' && num.isExact && evalAC ctx numT == some num
  | .barArrive id _, .barArrive id' num => id == id' && num.isExact && evalAC ctx numT == some num
  | .mbarArrive b c _ _, .mbarArrive b' amt num =>
    b == b' && amt ≥ 1 && num.isExact && evalAC ctx c == some (.const amt) && evalAC ctx numT == some num
  | .mbarWaitParity b parT, .mbarWaitP b' par num =>
    b == b' && num.isExact &&
    (match evalAC ctx parT with | some (.const pv) => (pv % 2).toNat == par | _ => false) &&
    evalAC ctx numT == some num
  | .tmaLoadAt b slotT bytesT, .tmaLoad b' slot bytes num =>
    b == b' && bytes ≥ 1 && slot.isExact && num.isExact &&
    evalAC ctx slotT == some slot && evalAC ctx bytesT == some (.const bytes) &&
    evalAC ctx numT == some num
  | .wgIssue w, .wgIssue w' idx => w == w' && idx.isExact && evalAC ctx numT == some idx
  | .wgWait w _, .wgWait w' idx => w == w' && idx.isExact && evalAC ctx numT == some idx
  | _, _ => false

def checkOpsMatch (ctx : ACtx) : List SyncItemSummary → List ActTpl → Bool
  | [], [] => true
  | .op _ _ grd op num :: rest, tpls =>
    if isNoopOp op then checkOpsMatch ctx rest tpls
    else
      match evalAC ctx grd with
      | some (.const 0) => checkOpsMatch ctx rest tpls
      | some (.const 1) =>
        match tpls with
        | t :: trests => matchOp ctx op num t && checkOpsMatch ctx rest trests
        | [] => false
      | _ => false
  | _, _ => false

def splitAtLoop : List SyncItemSummary → Option (List SyncItemSummary × Nat × SymTerm × SymTerm × List SyncItemSummary × List SyncItemSummary)
  | [] => none
  | .loop depth _ _ grd trp _ body :: rest => some ([], depth, grd, trp, body, rest)
  | it :: rest =>
    match splitAtLoop rest with
    | some (pre, d, g, t, b, post) => some (it :: pre, d, g, t, b, post)
    | none => none

def bAddr (base s : Nat) : Nat := base + 8 * s

def tplPre (gi : Nat) : List ActTpl :=
  let b0 := [ActTpl.barSync 0 (.const 0)]
  if gi == 3 || gi == 4 then b0 ++ [.barArrive 8 (.const 0), .barArrive 9 (.const 0)]
  else if gi ≥ 5 then b0 ++ [.barArrive 8 (.const 0)]
  else b0

def tplHead (gi : Nat) (ctx : ACtx) : List ActTpl :=
  let s0 := ctx.b0Mod4 % 2
  let r0 := mkHalf ctx 0 1 0 0 0 0
  let r0m1 := mkHalf ctx 0 1 0 0 0 (-1)
  let p0 := (ctx.b0Mod4 / 2) % 2
  let p0m1 := (p0 + 1) % 2
  let kLin := mkLin ctx 0 0 1 0 0 0 0
  let km1 := mkLin ctx 0 0 1 0 0 0 (-1)
  let pK := ctx.kMod2
  let pKm1 := (ctx.kMod2 + 1) % 2
  let b2 := mkLin ctx 0 0 0 0 0 2 0
  let slV0 := mkLin ctx 0 0 67108864 0 0 0 (3099 * 1024)
  let slK0 := mkLin ctx 0 0 67108864 0 0 0 (3111 * 1024)
  let slQ  := mkLin ctx 0 0 67108864 0 0 0 (3131 * 1024)
  if gi == 0 then
    [ .mbarWaitP (bAddr 190592 s0) p0m1 r0m1
    , .mbarArrive (bAddr 190576 s0) 1 r0
    , .tmaLoad (bAddr 190576 s0) slV0 28672 r0
    , .mbarWaitP (bAddr 190528 s0) p0m1 r0m1
    , .mbarArrive (bAddr 190512 s0) 1 r0
    , .tmaLoad (bAddr 190512 s0) slK0 28672 r0
    , .barSync 8 kLin
    , .mbarArrive 190464 1 kLin
    , .tmaLoad 190464 slQ 16384 kLin
    , .mbarWaitP 190496 pKm1 km1 ]
  else if gi == 1 then [ .barSync 8 kLin, .mbarWaitP 190496 pKm1 km1 ]
  else if gi == 2 then [ .mbarWaitP 190496 pKm1 km1 ]
  else if gi == 3 then
    [ .mbarWaitP 190464 pK kLin, .mbarWaitP (bAddr 190512 s0) p0 r0
    , .wgIssue 1 b2, .wgWait 1 b2, .mbarArrive (bAddr 190528 s0) 1 r0 ]
  else if gi == 4 then
    [ .mbarWaitP 190464 pK kLin, .mbarWaitP (bAddr 190512 s0) p0 r0
    , .wgIssue 1 b2, .wgWait 1 b2 ]
  else if gi == 5 then
    [ .mbarWaitP 190464 pK kLin, .mbarWaitP (bAddr 190512 s0) p0 r0
    , .wgIssue 2 b2, .wgWait 2 b2, .mbarArrive (bAddr 190528 s0) 1 r0 ]
  else
    [ .mbarWaitP 190464 pK kLin, .mbarWaitP (bAddr 190512 s0) p0 r0
    , .wgIssue 2 b2, .wgWait 2 b2 ]

def tplInner (gi : Nat) (ctx : ACtx) : List ActTpl :=
  let bm := (ctx.b0Mod4 + ctx.mMod4) % 4
  let bn := (bm + 1) % 4
  let sb := bm % 2; let sn := bn % 2
  let pb := (bm / 2) % 2; let pbm1 := (pb + 1) % 2
  let pn := (bn / 2) % 2; let pnm1 := (pn + 1) % 2
  let rb := mkHalf ctx 0 1 1 0 0 0
  let rbm1 := mkHalf ctx 0 1 1 0 0 (-1)
  let rn := mkHalf ctx 0 1 1 0 1 0
  let rnm1 := mkHalf ctx 0 1 1 0 1 (-1)
  let bLin := mkLin ctx 0 0 0 1 0 1 0
  let rBar := mkLin ctx 0 0 (-1) 1 0 1 0
  let rBar1 := mkLin ctx 0 0 (-1) 1 0 1 1
  let w1 := mkLin ctx 0 0 0 2 0 2 1
  let w2 := mkLin ctx 0 0 0 2 0 2 2
  let slV1 := mkLin ctx 0 0 (67108864 * 4294967296) 67108864 0 0 (3188 * 1024)
  let slK1 := mkLin ctx 0 0 (67108864 * 4294967296) 67108864 0 0 (3200 * 1024)
  if gi == 0 then
    [ .mbarWaitP (bAddr 190592 sn) pnm1 rnm1, .mbarArrive (bAddr 190576 sn) 1 rn
    , .tmaLoad (bAddr 190576 sn) slV1 28672 rn
    , .mbarWaitP (bAddr 190528 sn) pnm1 rnm1, .mbarArrive (bAddr 190512 sn) 1 rn
    , .tmaLoad (bAddr 190512 sn) slK1 28672 rn
    , .mbarWaitP (bAddr 190576 sb) pb rb, .mbarWaitP (bAddr 190560 sb) pbm1 rbm1
    , .mbarArrive (bAddr 190544 sb) 1 rb, .barSync 2 bLin, .mbarArrive (bAddr 190592 sb) 1 rb ]
  else if gi == 1 || gi == 2 then
    [ .mbarWaitP (bAddr 190576 sb) pb rb, .mbarWaitP (bAddr 190560 sb) pbm1 rbm1
    , .mbarArrive (bAddr 190544 sb) 1 rb, .barSync 2 bLin ]
  else if gi == 3 then
    [ .mbarWaitP (bAddr 190512 sn) pn rn, .barSync 9 rBar, .wgIssue 1 w1
    , .mbarWaitP (bAddr 190544 sb) pb rb, .wgIssue 1 w2, .barArrive 10 rBar
    , .wgWait 1 w1, .mbarArrive (bAddr 190528 sn) 1 rn, .wgWait 1 w2, .mbarArrive (bAddr 190560 sb) 1 rb ]
  else if gi == 4 then
    [ .mbarWaitP (bAddr 190512 sn) pn rn, .barSync 9 rBar, .wgIssue 1 w1
    , .mbarWaitP (bAddr 190544 sb) pb rb, .wgIssue 1 w2, .barArrive 10 rBar
    , .wgWait 1 w1, .wgWait 1 w2, .mbarArrive (bAddr 190560 sb) 1 rb ]
  else if gi == 5 then
    [ .barSync 10 rBar, .wgIssue 2 w1, .wgIssue 2 w2, .barArrive 9 rBar1
    , .wgWait 2 w1, .mbarArrive (bAddr 190528 sn) 1 rn, .wgWait 2 w2, .mbarArrive (bAddr 190560 sb) 1 rb ]
  else
    [ .barSync 10 rBar, .wgIssue 2 w1, .wgIssue 2 w2, .barArrive 9 rBar1
    , .wgWait 2 w1, .wgWait 2 w2, .mbarArrive (bAddr 190560 sb) 1 rb ]

def tplTail (gi : Nat) (ctx : ACtx) : List ActTpl :=
  let bL := (ctx.b0Mod4 + ctx.nMod4 + 3) % 4
  let sL := bL % 2
  let pL := (bL / 2) % 2; let pLm1 := (pL + 1) % 2
  let rL := if ctx.isN1 then mkHalf ctx 0 1 0 0 0 0 else mkHalf ctx 0 1 0 1 (-1) 0
  let rLm1 := if ctx.isN1 then mkHalf ctx 0 1 0 0 0 (-1) else mkHalf ctx 0 1 0 1 (-1) (-1)
  let bLLin := if ctx.isN1 then mkLin ctx 0 0 0 0 0 1 0 else mkLin ctx 0 1 0 0 0 1 (-1)
  let kLin := mkLin ctx 0 0 1 0 0 0 0
  let kp1 := mkLin ctx 0 0 1 0 0 0 1
  let k2 := mkLin ctx 0 0 2 0 0 0 0
  let k2p1 := mkLin ctx 0 0 2 0 0 0 1
  let wL := if ctx.isN1 then mkLin ctx 0 0 0 0 0 2 1 else mkLin ctx 0 2 0 0 0 2 (-1)
  if gi == 0 then
    [ .mbarWaitP (bAddr 190576 sL) pL rL, .mbarWaitP (bAddr 190560 sL) pLm1 rLm1
    , .mbarArrive (bAddr 190544 sL) 1 rL, .barSync 2 bLLin, .mbarArrive (bAddr 190592 sL) 1 rL ]
  else if gi == 1 || gi == 2 then
    [ .mbarWaitP (bAddr 190576 sL) pL rL, .mbarWaitP (bAddr 190560 sL) pLm1 rLm1
    , .mbarArrive (bAddr 190544 sL) 1 rL, .barSync 2 bLLin ]
  else if gi == 3 || gi == 4 then
    [ .barArrive 8 kp1, .mbarWaitP (bAddr 190544 sL) pL rL
    , .wgIssue 1 wL, .wgWait 1 wL, .mbarArrive (bAddr 190560 sL) 1 rL
    , .barSync 1 k2, .barArrive 1 k2p1 ]
  else if gi == 5 || gi == 6 then
    [ .barArrive 8 kp1, .mbarWaitP (bAddr 190544 sL) pL rL
    , .wgIssue 2 wL, .wgWait 2 wL, .mbarArrive (bAddr 190560 sL) 1 rL
    , .barSync 1 k2, .barArrive 1 k2p1 ]
  else if gi == 7 then
    [ .barArrive 8 kp1, .mbarWaitP (bAddr 190544 sL) pL rL
    , .wgIssue 2 wL, .wgWait 2 wL, .mbarArrive (bAddr 190560 sL) 1 rL
    , .barSync 1 k2, .barArrive 1 k2p1, .barSync 1 k2p1, .mbarArrive 190496 1 kLin ]
  else
    [ .barArrive 8 kp1, .mbarWaitP (bAddr 190544 sL) pL rL
    , .wgIssue 2 wL, .wgWait 2 wL, .mbarArrive (bAddr 190560 sL) 1 rL
    , .barSync 1 k2, .barArrive 1 k2p1, .barSync 1 k2p1 ]

def tplPost (gi : Nat) (ctx : ACtx) : List ActTpl :=
  let tm1 := if ctx.isT0 then .const (-1) else mkLin ctx 1 0 0 0 0 0 (-1)
  let pTm1 := if ctx.isT0 then 1 else (ctx.tMod2 + 1) % 2
  let sEnd := ctx.bEndMod4 % 2
  let sOth := 1 - sEnd
  let rEnd := mkHalf ctx 1 0 0 0 0 (-1)
  let rOth := mkHalf ctx 1 0 0 0 1 (-1)
  let pEnd := ((ctx.bEndMod4 / 2) + 1) % 2
  let pOth := (((ctx.bEndMod4 + 1) / 2) + 1) % 2
  if gi == 0 then
    [ .mbarWaitP 190496 pTm1 tm1
    , .mbarWaitP (bAddr 190528 sEnd) pEnd rEnd, .mbarWaitP (bAddr 190528 sOth) pOth rOth
    , .mbarWaitP (bAddr 190560 sEnd) pEnd rEnd, .mbarWaitP (bAddr 190560 sOth) pOth rOth
    , .mbarWaitP (bAddr 190592 sEnd) pEnd rEnd, .mbarWaitP (bAddr 190592 sOth) pOth rOth ]
  else if gi == 1 || gi == 2 then [ .mbarWaitP 190496 pTm1 tm1 ]
  else []

def checkPreConst (gi : Nat) (items : List SyncItemSummary) : Bool :=
  let rec go : List SyncItemSummary → List ActTpl → Bool
    | [], [] => true
    | .op _ _ grd op num :: rest, tpls =>
      if isNoopOp op then go rest tpls
      else if symTermEq grd (.const 0) then go rest tpls
      else if symTermEq grd (.const 1) then
        match op, tpls with
        | .barSyncAt id _, .barSync id' (.const z) :: trests =>
          id == id' && symTermEq num (.const z) && go rest trests
        | .barArrive id _, .barArrive id' (.const z) :: trests =>
          id == id' && symTermEq num (.const z) && go rest trests
        | _, _ => false
      else false
    | _, _ => false
  go items (tplPre gi)

def checkFolds : Bool :=
  let fs := summary.carriedFolds
  match fs with
  | [f0, f1, f2, f3] =>
    f0.site == 2988 && f0.regClass == 3 && f0.regIdx == 9010 && f0.depth == 0 && symTermEq f0.init (.const 0) &&
    f1.site == 2988 && f1.regClass == 3 && f1.regIdx == 9011 && f1.depth == 0 && symTermEq f1.init (.const 1) &&
    f2.site == 285  && f2.regClass == 3 && f2.regIdx == 8987 && f2.depth == 0 && symTermEq f2.init (.const 0) &&
    f3.site == 285  && f3.regClass == 3 && f3.regIdx == 8988 && f3.depth == 0 && symTermEq f3.init (.const 0) &&
    [false, true].all fun isT0 =>
    [false, true].all fun isN1 =>
    [0, 1, 2, 3].all fun nMod4 =>
      if isN1 && nMod4 != 1 then true
      else
        [0, 1, 2, 3].all fun b0Mod4 =>
          let nextB := (b0Mod4 + nMod4) % 4
          let ctx1 : ACtx := { isT0 := isT0, isN1 := isN1, hasNMod4 := true, hasKMod2 := false, hasEnd := false,
                               hasIter0 := true, hasIter1 := false,
                               carMode := 1, nMod4 := nMod4, b0Mod4 := b0Mod4, tidZero := true }
          let ctx2 : ACtx := { ctx1 with carMode := 2 }
          evalAC ctx1 f0.update == some (.const (nextB % 2 : Nat)) &&
          evalAC ctx1 f1.update == some (.const ((1 + nextB / 2) % 2 : Nat)) &&
          evalAC ctx2 f2.update == some (.const (nextB % 2 : Nat)) &&
          evalAC ctx2 f3.update == some (.const ((nextB / 2) % 2 : Nat))
  | _ => false

def checkGroup (gi : Nat) (g : SyncGroupSummary) : Bool :=
  match splitAtLoop g.items with
  | none => false
  | some (pre, d0, grd0, trp0, body0, post) =>
    d0 == 0 &&
    match splitAtLoop body0 with
    | none => false
    | some (head, d1, grd1, trp1, inner, tail) =>
      d1 == 1 &&
      checkPreConst gi pre &&
      -- Outer loop guard & trips (uses only isT0, isN1, nMod2)
      ([false, true].all fun isT0 =>
       [false, true].all fun isN1 =>
       [0, 1].all fun nMod2 =>
         if isN1 && nMod2 != 1 then true
         else
           let ctx : ACtx := { isT0 := isT0, isN1 := isN1, hasNMod4 := false, hasKMod2 := false, hasEnd := false,
                               hasIter0 := false, hasIter1 := false,
                               nMod4 := nMod2, tidZero := (gi == 0) }
           evalAC ctx grd0 == some (.const (if isT0 then 0 else 1)) &&
           (isT0 || evalAC ctx trp0 == some (mkLin ctx 1 0 0 0 0 0 0))) &&
      -- Head + inner guard/trips + tail
      ([false, true].all fun isN1 =>
       [0, 1, 2, 3].all fun nMod4 =>
         if isN1 && nMod4 != 1 then true
         else
           [0, 1].all fun kMod2 =>
           [0, 1, 2, 3].all fun b0Mod4 =>
             if b0Mod4 % 2 != (kMod2 * nMod4) % 2 then true
             else
               let ctx : ACtx := { isT0 := false, isN1 := isN1, hasNMod4 := true, hasKMod2 := true, hasEnd := false,
                                   hasIter0 := true, hasIter1 := false,
                                   nMod4 := nMod4, kMod2 := kMod2, b0Mod4 := b0Mod4, tidZero := (gi == 0) }
               checkOpsMatch ctx head (tplHead gi ctx) &&
               evalAC ctx grd1 == some (.const (if isN1 then 0 else 1)) &&
               (isN1 || evalAC ctx trp1 == some (mkLin ctx 0 1 0 0 0 0 (-1))) &&
               checkOpsMatch ctx tail (tplTail gi ctx)) &&
      -- Inner ops (isN1 = false, hasNMod4 = false, hasKMod2 = false, hasEnd = false)
      ([0, 1].all fun nMod2 =>
       [0, 1, 2, 3].all fun b0Mod4 =>
         if nMod2 == 0 && b0Mod4 % 2 != 0 then true
         else
           [0, 1, 2, 3].all fun mMod4 =>
             let ctx : ACtx := { isT0 := false, isN1 := false, hasNMod4 := false, hasKMod2 := false, hasEnd := false,
                                 hasIter0 := true, hasIter1 := true,
                                 nMod4 := nMod2, b0Mod4 := b0Mod4, mMod4 := mMod4, tidZero := (gi == 0) }
             checkOpsMatch ctx inner (tplInner gi ctx)) &&
      -- Post ops (hasNMod4 = false, hasKMod2 = true, hasEnd = true, k = m = 0)
      ([false, true].all fun isT0 =>
       [false, true].all fun isN1 =>
       [0, 1].all fun nMod2 =>
         if isN1 && nMod2 != 1 then true
         else
           [0, 1].all fun tMod2 =>
             if isT0 && tMod2 != 0 then true
             else
               [0, 1, 2, 3].all fun bEndMod4 =>
                 if (isT0 && bEndMod4 != 0) || (bEndMod4 % 2 != (tMod2 * nMod2) % 2) then true
                 else
                   let ctx : ACtx := { isT0 := isT0, isN1 := isN1, hasNMod4 := false, hasKMod2 := true, hasEnd := true,
                                       hasIter0 := false, hasIter1 := false,
                                       nMod4 := nMod2, tMod2 := tMod2, bEndMod4 := bEndMod4, tidZero := (gi == 0) }
                   checkOpsMatch ctx post (tplPost gi ctx))

def expObjPhases (ctx : ACtx) (o : Nat) : AVal :=
  if o == Fwd2D.oBar0 then .const 1
  else if ctx.isT0 then .const 0
  else if o == Fwd2D.oBar1 then mkLin ctx 2 0 0 0 0 0 0
  else if o == Fwd2D.oBar2 then mkLin ctx 0 0 0 0 1 0 0
  else if o == Fwd2D.oBar8 then mkLin ctx 1 0 0 0 0 0 0
  else if o == Fwd2D.oBar9 || o == Fwd2D.oBar10 then
    if ctx.isN1 then .const 0 else mkLin ctx (-1) 0 0 0 1 0 0
  else if o == Fwd2D.oQFull || o == Fwd2D.oBarO then mkLin ctx 1 0 0 0 0 0 0
  else if o == Fwd2D.oKFull 0 || o == Fwd2D.oKEmpty 0 || o == Fwd2D.oVFull 0 || o == Fwd2D.oVEmpty 0 || o == Fwd2D.oVtFull 0 || o == Fwd2D.oVtEmpty 0 then
    mkHalf ctx 1 0 0 0 1 0
  else if o == Fwd2D.oKFull 1 || o == Fwd2D.oKEmpty 1 || o == Fwd2D.oVFull 1 || o == Fwd2D.oVEmpty 1 || o == Fwd2D.oVtFull 1 || o == Fwd2D.oVtEmpty 1 then
    mkHalf ctx 1 0 0 0 0 0
  else .const (-999)

def staticObjIds : List Nat :=
  [952960, 953000, 952880, 952920, 952640, 952680, 952560, 952600, 952320, 952480,
   952800, 952840, 952720, 952760, 1, 41, 11, 46, 6, 51]

def checkAllObjects : Bool :=
  summary.objects.map (·.objId) == staticObjIds &&
  summary.objects.all fun ob =>
    ob.symmetric == false &&
    ob.roundNeeds.isEmpty &&
    (if ob.objId == Fwd2D.oBar1 then
      match ob.periodicNeeds with
      | [.const 256, .const 288] => true
      | _ => false
     else
      ob.periodicNeeds.isEmpty &&
      match ob.need with
      | .const z => z == (Fwd2D.fwd2DNeed ob.objId 0 : ℤ)
      | _ => false) &&
    ([false, true].all fun isT0 =>
     [false, true].all fun isN1 =>
     [0, 1].all fun nMod2 =>
       if isN1 && nMod2 != 1 then true
       else
         [0, 1].all fun tMod2 =>
           if isT0 && tMod2 != 0 then true
           else
             [0, 1, 2, 3].all fun bEndMod4 =>
               if (isT0 && bEndMod4 != 0) || (bEndMod4 % 2 != (tMod2 * nMod2) % 2) then true
               else
                 let ctx : ACtx := { isT0 := isT0, isN1 := isN1, hasNMod4 := false, hasKMod2 := true, hasEnd := true,
                                     hasIter0 := false, hasIter1 := false,
                                     nMod4 := nMod2, tMod2 := tMod2, bEndMod4 := bEndMod4, tidZero := true }
                 evalAC ctx ob.phases == some (expObjPhases ctx ob.objId))

def groupIdxOfTid (t : Nat) : Nat :=
  if t == 0 then 0
  else if t < 32 then 1
  else if t < 128 then 2
  else if t == 128 then 3
  else if t < 256 then 4
  else if t == 256 then 5
  else if t < 352 then 6
  else if t == 352 then 7
  else 8

def checkGroupIdx (gi : Nat) : Bool :=
  match summary.groups[gi]? with
  | some g => checkGroup gi g
  | none => false

theorem thm_folds : checkFolds = true := by decide +kernel
theorem thm_objects : checkAllObjects = true := by decide +kernel
theorem thm_groups_find :
    (summary.groups.length == 9 &&
     (List.range 384).all fun t => summary.groups.findIdx? (fun g => g.threads.contains t) == some (groupIdxOfTid t)) = true := by
  decide +kernel

/-! ### 4.1 `evalCarried` Closed-Form Proof from `thm_folds` + `evalA_sound` -/

structure BaseEnv (P : FwdParams) (env : Var → Option (Val ℝ)) : Prop where
  hctaid : env (.sreg .ctaidX) = some (.int (P.ctaidX : ℤ))
  hncta  : env (.sreg .nctaidX) = some (.int (P.nctaidX : ℤ))
  htot   : env (.param 2276 .w32) = some (.int (P.totalTiles : ℤ))
  hp376  : env (.param 376 .w64) = some (.int P.p376)
  hp388  : env (.param 388 .w32) = some (.int P.p388)
  hp96   : env (.param 96 .w32) = some (.int P.p96)
  htm448 : env (.tmapBytes 448) = some (.int 16384)
  htm640 : env (.tmapBytes 640) = some (.int 28672)
  htm832 : env (.tmapBytes 832) = some (.int 28672)

theorem evalCarried_summary_eq {P : FwdParams} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (hb : BaseEnv P env) :
    ∀ k : Nat, k < 2147483648 →
      evalCarried summary.carriedFolds env M₀ 2988 3 9010 0 (k : ℤ) = some (.int (((k * P.N) % 2 : Nat) : ℤ)) ∧
      evalCarried summary.carriedFolds env M₀ 2988 3 9011 0 (k : ℤ) = some (.int (((1 + (k * P.N) / 2) % 2 : Nat) : ℤ)) ∧
      evalCarried summary.carriedFolds env M₀ 285  3 8987 0 (k : ℤ) = some (.int (((k * P.N) % 2 : Nat) : ℤ)) ∧
      evalCarried summary.carriedFolds env M₀ 285  3 8988 0 (k : ℤ) = some (.int ((((k * P.N) / 2) % 2 : Nat) : ℤ)) := by
  have hcf := thm_folds
  unfold checkFolds at hcf
  rcases hfs : summary.carriedFolds with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | _⟩⟩⟩⟩
  all_goals (try (rw [hfs] at hcf; cases hcf))
  rw [hfs] at hcf
  simp only [Bool.and_eq_true, beq_iff_eq, symTermEq_iff] at hcf
  rcases hcf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf0s, hf0c⟩, hf0i⟩, hf0d⟩, hf0in⟩,
    hf1s⟩, hf1c⟩, hf1i⟩, hf1d⟩, hf1in⟩, hf2s⟩, hf2c⟩, hf2i⟩, hf2d⟩, hf2in⟩,
    hf3s⟩, hf3c⟩, hf3i⟩, hf3d⟩, hf3in⟩, hstep⟩
  have hfilt2988 : summary.carriedFolds.filter (·.site == 2988) = [f0, f1] := by
    rw [hfs]; simp [hf0s, hf1s, hf2s, hf3s]
  have hfilt285 : summary.carriedFolds.filter (·.site == 285) = [f2, f3] := by
    rw [hfs]; simp [hf0s, hf1s, hf2s, hf3s]
  have hstepAt : ∀ (k : Nat),
      let ctx1 : ACtx := { isT0 := decide (P.T = 0), isN1 := decide (P.N = 1), hasNMod4 := true, hasKMod2 := false, hasEnd := false,
                           hasIter0 := true, hasIter1 := false,
                           carMode := 1, nMod4 := P.N % 4, b0Mod4 := (k * P.N) % 4, tidZero := true }
      let ctx2 : ACtx := { ctx1 with carMode := 2 }
      let nextB := ((k * P.N) % 4 + P.N % 4) % 4
      evalA f0.update ctx1 = some (.const (nextB % 2 : Nat)) ∧
      evalA f1.update ctx1 = some (.const ((1 + nextB / 2) % 2 : Nat)) ∧
      evalA f2.update ctx2 = some (.const (nextB % 2 : Nat)) ∧
      evalA f3.update ctx2 = some (.const ((nextB / 2) % 2 : Nat)) := by
    intro k
    have h1 := List.all_eq_true.mp hstep (decide (P.T = 0)) (by cases decide (P.T = 0) <;> decide)
    have h2 := List.all_eq_true.mp h1 (decide (P.N = 1)) (by cases decide (P.N = 1) <;> decide)
    have h3 := List.all_eq_true.mp h2 (P.N % 4) (by have : P.N % 4 < 4 := Nat.mod_lt _ (by omega); revert this; generalize P.N % 4 = r; intro hr; interval_cases r <;> decide)
    have hnot : ¬(decide (P.N = 1) = true ∧ (P.N % 4 != 1) = true) := by
      intro ⟨hn1, hne⟩; rw [decide_eq_true_eq] at hn1; simp [hn1] at hne
    simp only [Bool.and_eq_true, hnot, ↓reduceIte] at h3
    have h4 := List.all_eq_true.mp h3 ((k * P.N) % 4) (by have : (k * P.N) % 4 < 4 := Nat.mod_lt _ (by omega); revert this; generalize (k * P.N) % 4 = r; intro hr; interval_cases r <;> decide)
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    exact ⟨h4.1.1.1, h4.1.1.2, h4.1.2, h4.2⟩
  have hind2988 : ∀ k : Nat, k < 2147483648 →
      stepSiteFolds [f0, f1] env M₀ 2988 0 k =
        [((3, 9010), some (.int (((k * P.N) % 2 : Nat) : ℤ))),
         ((3, 9011), some (.int (((1 + (k * P.N) / 2) % 2 : Nat) : ℤ)))] := by
    intro k hk
    induction k with
    | zero =>
      simp [stepSiteFolds, hf0c, hf0i, hf0in, hf1c, hf1i, hf1in, evalValWith]
    | succ k ih =>
      have hk' : k < 2147483648 := by omega
      have hprev := ih hk'
      obtain ⟨hu0, hu1, _, _⟩ := hstepAt k
      set ctx1 : ACtx := { isT0 := decide (P.T = 0), isN1 := decide (P.N = 1), hasNMod4 := true, hasKMod2 := false, hasEnd := false,
                           hasIter0 := true, hasIter1 := false,
                           carMode := 1, nMod4 := P.N % 4, b0Mod4 := (k * P.N) % 4, tidZero := true }
      have hc : ACtxMatches P k 0 0 ctx1 :=
        { hisT0 := rfl, hisN1 := rfl, hnMod2 := by dsimp [ctx1]; omega, hnMod4 := fun _ => by dsimp [ctx1]; omega,
          hkMod2 := fun h => by simp [ctx1] at h, hb0Mod4 := by dsimp [ctx1]; omega, hmMod4 := rfl,
          hbEndMod4 := fun h => by simp [ctx1] at h, htMod2 := fun h => by simp [ctx1] at h,
          htidZero := fun _ => rfl, hk_lt := hk', hm_le := Nat.zero_le _ }
      set envF : Var → Option (Val ℝ) := fun v => if v == .iter 0 then some (.int (k : ℤ)) else if v == .tid then some (.int 0) else env v
      set onPrev : Nat → Nat → Nat → ℤ → ℤ → Option (Val ℝ) := fun s c i _ zb =>
        if s == 2988 && zb == (k : ℤ) then ((stepSiteFolds [f0, f1] env M₀ 2988 0 k).lookup (c, i)).join else none
      have he : EnvMatches P k 0 0 ctx1 envF onPrev false :=
        { hctaid := by simpa [envF] using hb.hctaid, hncta := by simpa [envF] using hb.hncta,
          htot := by simpa [envF] using hb.htot, hp376 := by simpa [envF] using hb.hp376,
          hp388 := by simpa [envF] using hb.hp388, hp96 := by simpa [envF] using hb.hp96,
          htm448 := by simpa [envF] using hb.htm448, htm640 := by simpa [envF] using hb.htm640,
          htm832 := by simpa [envF] using hb.htm832, htid := by simp [envF],
          hiter0 := fun _ => by simp [envF], hiter1 := fun h => by simp [ctx1] at h,
          hred := fun h => by simp [ctx1] at h, hcar0 := fun h => by simp [ctx1] at h,
          hcar2988k := fun _ => by simp only [onPrev, hprev, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.lookup]; constructor <;> rfl,
          hcar285k := fun h => by simp [ctx1] at h,
          hcarT := fun h => by simp [ctx1] at h, hcarAll := fun h => by simp [ctx1] at h,
          hbound := fun h => by simp [ctx1] at h }
      obtain ⟨z0, hev0, hsat0⟩ := evalA_sound (M₀ := M₀) f0.update ctx1 envF _ hc he hu0
      obtain ⟨z1, hev1, hsat1⟩ := evalA_sound (M₀ := M₀) f1.update ctx1 envF _ hc he hu1
      simp only [AVal.Satisfies] at hsat0 hsat1
      have hmul : (k + 1) * P.N = k * P.N + P.N := by ring
      have hmod2 : ((k * P.N % 4 + P.N % 4) % 4) % 2 = ((k + 1) * P.N) % 2 := by rw [hmul]; omega
      have hdiv2 : (1 + ((k * P.N % 4 + P.N % 4) % 4) / 2) % 2 = (1 + ((k + 1) * P.N) / 2) % 2 := by rw [hmul]; omega
      simp only [stepSiteFolds, List.map_cons, List.map_nil, hf0c, hf0i, hf0d, hf1c, hf1i, hf1d]
      change [((3, 9010), evalValWith onPrev false envF M₀ f0.update),
              ((3, 9011), evalValWith onPrev false envF M₀ f1.update)] = _
      rw [hev0, hev1, hsat0, hsat1, hmod2, hdiv2]
  have hind285 : ∀ k : Nat, k < 2147483648 →
      stepSiteFolds [f2, f3] env M₀ 285 0 k =
        [((3, 8987), some (.int (((k * P.N) % 2 : Nat) : ℤ))),
         ((3, 8988), some (.int ((((k * P.N) / 2) % 2 : Nat) : ℤ)))] := by
    intro k hk
    induction k with
    | zero =>
      simp [stepSiteFolds, hf2c, hf2i, hf2in, hf3c, hf3i, hf3in, evalValWith]
    | succ k ih =>
      have hk' : k < 2147483648 := by omega
      have hprev := ih hk'
      obtain ⟨_, _, hu2, hu3⟩ := hstepAt k
      set ctx2 : ACtx := { isT0 := decide (P.T = 0), isN1 := decide (P.N = 1), hasNMod4 := true, hasKMod2 := false, hasEnd := false,
                           hasIter0 := true, hasIter1 := false,
                           carMode := 2, nMod4 := P.N % 4, b0Mod4 := (k * P.N) % 4, tidZero := true }
      have hc : ACtxMatches P k 0 0 ctx2 :=
        { hisT0 := rfl, hisN1 := rfl, hnMod2 := by dsimp [ctx2]; omega, hnMod4 := fun _ => by dsimp [ctx2]; omega,
          hkMod2 := fun h => by simp [ctx2] at h, hb0Mod4 := by dsimp [ctx2]; omega, hmMod4 := rfl,
          hbEndMod4 := fun h => by simp [ctx2] at h, htMod2 := fun h => by simp [ctx2] at h,
          htidZero := fun _ => rfl, hk_lt := hk', hm_le := Nat.zero_le _ }
      set envF : Var → Option (Val ℝ) := fun v => if v == .iter 0 then some (.int (k : ℤ)) else if v == .tid then some (.int 0) else env v
      set onPrev : Nat → Nat → Nat → ℤ → ℤ → Option (Val ℝ) := fun s c i _ zb =>
        if s == 285 && zb == (k : ℤ) then ((stepSiteFolds [f2, f3] env M₀ 285 0 k).lookup (c, i)).join else none
      have he : EnvMatches P k 0 0 ctx2 envF onPrev false :=
        { hctaid := by simpa [envF] using hb.hctaid, hncta := by simpa [envF] using hb.hncta,
          htot := by simpa [envF] using hb.htot, hp376 := by simpa [envF] using hb.hp376,
          hp388 := by simpa [envF] using hb.hp388, hp96 := by simpa [envF] using hb.hp96,
          htm448 := by simpa [envF] using hb.htm448, htm640 := by simpa [envF] using hb.htm640,
          htm832 := by simpa [envF] using hb.htm832, htid := by simp [envF],
          hiter0 := fun _ => by simp [envF], hiter1 := fun h => by simp [ctx2] at h,
          hred := fun h => by simp [ctx2] at h, hcar0 := fun h => by simp [ctx2] at h,
          hcar2988k := fun h => by simp [ctx2] at h,
          hcar285k := fun _ => by simp only [onPrev, hprev, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.lookup]; constructor <;> rfl,
          hcarT := fun h => by simp [ctx2] at h, hcarAll := fun h => by simp [ctx2] at h,
          hbound := fun h => by simp [ctx2] at h }
      obtain ⟨z2, hev2, hsat2⟩ := evalA_sound (M₀ := M₀) f2.update ctx2 envF _ hc he hu2
      obtain ⟨z3, hev3, hsat3⟩ := evalA_sound (M₀ := M₀) f3.update ctx2 envF _ hc he hu3
      simp only [AVal.Satisfies] at hsat2 hsat3
      have hmul : (k + 1) * P.N = k * P.N + P.N := by ring
      have hmod2 : ((k * P.N % 4 + P.N % 4) % 4) % 2 = ((k + 1) * P.N) % 2 := by rw [hmul]; omega
      have hdiv2 : (((k * P.N % 4 + P.N % 4) % 4) / 2) % 2 = (((k + 1) * P.N) / 2) % 2 := by rw [hmul]; omega
      simp only [stepSiteFolds, List.map_cons, List.map_nil, hf2c, hf2i, hf2d, hf3c, hf3i, hf3d]
      change [((3, 8987), evalValWith onPrev false envF M₀ f2.update),
              ((3, 8988), evalValWith onPrev false envF M₀ f3.update)] = _
      rw [hev2, hev3, hsat2, hsat3, hmod2, hdiv2]
  intro k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold evalCarried
    simp only [hfs, hf0s, hf1s, hf2s, hf3s, List.any_cons, List.any_nil, List.filter_cons, List.filter_nil,
      beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Int.not_lt.mpr (Int.natCast_nonneg k),
      Int.toNat_natCast, List.isEmpty_cons, hind2988 k hk, List.lookup]; rfl
  · unfold evalCarried
    simp only [hfs, hf0s, hf1s, hf2s, hf3s, List.any_cons, List.any_nil, List.filter_cons, List.filter_nil,
      beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Int.not_lt.mpr (Int.natCast_nonneg k),
      Int.toNat_natCast, List.isEmpty_cons, hind2988 k hk, List.lookup]; rfl
  · unfold evalCarried
    simp only [hfs, hf0s, hf1s, hf2s, hf3s, List.any_cons, List.any_nil, List.filter_cons, List.filter_nil,
      beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Int.not_lt.mpr (Int.natCast_nonneg k),
      Int.toNat_natCast, List.isEmpty_cons, hind285 k hk, List.lookup]; rfl
  · unfold evalCarried
    simp only [hfs, hf0s, hf1s, hf2s, hf3s, List.any_cons, List.any_nil, List.filter_cons, List.filter_nil,
      beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Int.not_lt.mpr (Int.natCast_nonneg k),
      Int.toNat_natCast, List.isEmpty_cons, hind285 k hk, List.lookup]; rfl



/-! ### 4.2 `evalItemsExt` Structural Lemmas & `checkOpsMatch_sound` -/

theorem evalItemsExt_cons (folds : List CarriedFoldSpec) (hasRed : Bool)
    (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (iters : List (Nat × Nat))
    (x : SyncItemSummary) (xs : List SyncItemSummary) :
    evalItemsExt folds hasRed env M₀ iters (x :: xs) =
      let p := evalItemsExt folds hasRed env M₀ iters [x]
      let q := evalItemsExt folds hasRed env M₀ iters xs
      (p.1 ++ q.1, p.2 ++ q.2) := by
  cases x <;> simp [evalItemsExt]

theorem evalItemsExt_append (folds : List CarriedFoldSpec) (hasRed : Bool)
    (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (iters : List (Nat × Nat))
    (xs ys : List SyncItemSummary) :
    evalItemsExt folds hasRed env M₀ iters (xs ++ ys) =
      let (a1, c1) := evalItemsExt folds hasRed env M₀ iters xs
      let (a2, c2) := evalItemsExt folds hasRed env M₀ iters ys
      (a1 ++ a2, c1 ++ c2) := by
  induction xs with
  | nil => simp [evalItemsExt]
  | cons x rest ih =>
    rw [List.cons_append, evalItemsExt_cons _ _ _ _ _ x (rest ++ ys), evalItemsExt_cons _ _ _ _ _ x rest, ih]
    simp [List.append_assoc]

theorem splitAtLoop_sound {xs pre body post : List SyncItemSummary} {d : Nat} {g t : SymTerm}
    (h : splitAtLoop xs = some (pre, d, g, t, body, post)) :
    ∃ (site lb : Nat) (hint : SymTerm), xs = pre ++ [.loop d site lb g t hint body] ++ post := by
  induction xs generalizing pre with
  | nil => simp [splitAtLoop] at h
  | cons x rest ih =>
    cases x with
    | loop depth site lb grd trp hint b =>
      simp only [splitAtLoop, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨site, lb, hint, rfl⟩
    | op site lb grd op num =>
      simp only [splitAtLoop] at h
      rcases hs : splitAtLoop rest with _ | ⟨pre', d', g', t', b', post'⟩
      · rw [hs] at h; cases h
      · rw [hs] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨site', lb', hint', hr⟩ := ih hs
        exact ⟨site', lb', hint', by simp [hr]⟩

theorem numberRawActs_noSym (raw : List (SyncAct × ℤ × Bool))
    (h : ∀ x ∈ raw, x.2.2 = false) :
    numberRawActs raw = (raw.map (fun x => (x.1, x.2.1)), []) := by
  have hgo : ∀ (step : (List (SyncAct × ℤ) × List (Nat × Nat)) → (SyncAct × ℤ × Bool) → (List (SyncAct × ℤ) × List (Nat × Nat)))
      (hstep : ∀ acc act num, step (acc, []) (act, num, false) = (acc ++ [(act, num)], []))
      (acc : List (SyncAct × ℤ)) (xs : List (SyncAct × ℤ × Bool)),
      (∀ x ∈ xs, x.2.2 = false) →
      xs.foldl step (acc, []) = (acc ++ xs.map (fun x => (x.1, x.2.1)), []) := by
    intro step hstep acc xs hxs
    induction xs generalizing acc with
    | nil => simp
    | cons x rest ih =>
      rcases x with ⟨act, num, isSym⟩
      have hf : isSym = false := hxs (act, num, isSym) (by simp)
      subst hf
      simp only [List.foldl_cons, hstep, List.map_cons]
      rw [ih (acc ++ [(act, num)]) (fun y hy => hxs y (by simp [hy]))]
      simp [List.append_assoc]
  unfold numberRawActs
  simpa using hgo _ (fun acc act num => rfl) [] raw h

theorem evalIntExt_of_evalA {P : FwdParams} {k m tid : Nat} {M₀ : Mem ℝ}
    {ctx : ACtx} {env : Var → Option (Val ℝ)} {t : SymTerm} {av : AVal}
    (hc : ACtxMatches P k m tid ctx)
    (he : EnvMatches P k m tid ctx env (evalCarried summary.carriedFolds env M₀) true)
    (hev : evalA t ctx = some av) :
    ∃ z : ℤ, evalIntExt summary.carriedFolds true env M₀ t = some z ∧ av.Satisfies P k m z := by
  obtain ⟨z, hv, hsat⟩ := evalA_sound (M₀ := M₀) t ctx env av hc he hev
  refine ⟨z, ?_, hsat⟩
  unfold evalIntExt evalValExt
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hv]

theorem checkPreConst_sound {gi : Nat} {items : List SyncItemSummary}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {P : FwdParams}
    (hchk : checkPreConst gi items = true) :
    evalItemsExt summary.carriedFolds true env M₀ [] items =
      ((tplPre gi).flatMap (·.evalActs P 0 0), (tplPre gi).flatMap (·.evalCopies P 0 0)) := by
  have hgo : ∀ (xs : List SyncItemSummary) (tpls : List ActTpl),
      checkPreConst.go xs tpls = true →
      evalItemsExt summary.carriedFolds true env M₀ [] xs =
        (tpls.flatMap (·.evalActs P 0 0), tpls.flatMap (·.evalCopies P 0 0)) := by
    intro xs
    induction xs with
    | nil =>
      intro tpls h; cases tpls with
      | nil => simp [evalItemsExt]
      | cons _ _ => simp [checkPreConst.go] at h
    | cons x rest ih =>
      intro tpls h
      cases x with
      | loop _ _ _ _ _ _ _ => simp [checkPreConst.go] at h
      | op site lb grd op num =>
        unfold checkPreConst.go at h
        by_cases hno : isNoopOp op = true
        · simp only [hno, ↓reduceIte] at h
          have hrest := ih tpls h
          cases op <;> simp [isNoopOp] at hno
          all_goals simp [evalItemsExt, hrest]
        simp only [hno, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hg0 : symTermEq grd (.const 0) = true
        · simp only [hg0, ↓reduceIte] at h
          rw [symTermEq_iff] at hg0; subst hg0
          have hrest := ih tpls h
          have he0 : evalIntExt summary.carriedFolds true (iterListEnv env []) M₀ (.const 0) = some 0 := by
            simp [evalIntExt, evalValExt, evalValWith]
          simp [evalItemsExt, he0, hrest]
        simp only [hg0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hg1 : symTermEq grd (.const 1) = true
        · simp only [hg1, ↓reduceIte] at h
          rw [symTermEq_iff] at hg1; subst hg1
          have he1 : evalIntExt summary.carriedFolds true (iterListEnv env []) M₀ (.const 1) = some 1 := by
            simp [evalIntExt, evalValExt, evalValWith]
          cases op <;> cases tpls <;> try (simp at h)
          · rename_i id _ t trests
            cases t <;> try (simp at h)
            rename_i id' numA; cases numA <;> try (simp at h)
            rename_i zval
            rcases h with ⟨⟨rfl, hnum⟩, hrest⟩
            rw [symTermEq_iff] at hnum; subst hnum
            have hih := ih trests hrest
            have hen : evalIntExt summary.carriedFolds true (iterListEnv env []) M₀ (.const zval) = some zval := by
              simp [evalIntExt, evalValExt, evalValWith]
            simp [evalItemsExt, he1, hen, hih, ActTpl.evalActs, ActTpl.evalCopies, AVal.evalZ]
          · rename_i id _ t trests
            cases t <;> try (simp at h)
            rename_i id' numA; cases numA <;> try (simp at h)
            rename_i zval
            rcases h with ⟨⟨rfl, hnum⟩, hrest⟩
            rw [symTermEq_iff] at hnum; subst hnum
            have hih := ih trests hrest
            have hen : evalIntExt summary.carriedFolds true (iterListEnv env []) M₀ (.const zval) = some zval := by
              simp [evalIntExt, evalValExt, evalValWith]
            simp [evalItemsExt, he1, hen, hih, ActTpl.evalActs, ActTpl.evalCopies, AVal.evalZ]
        · simp only [hg1, Bool.false_eq_true, ↓reduceIte] at h
  exact hgo items (tplPre gi) hchk

theorem matchOp_sound {P : FwdParams} {k m tid : Nat} {M₀ : Mem ℝ} {ctx : ACtx}
    {env : Var → Option (Val ℝ)} {op : SyncOpSym} {numT : SymTerm} {t : ActTpl} {site lb : Nat}
    (hc : ACtxMatches P k m tid ctx)
    (he : EnvMatches P k m tid ctx env (evalCarried summary.carriedFolds env M₀) true)
    (hm : matchOp ctx op numT t = true) :
    let ev := evalIntExt summary.carriedFolds true
    let nVal := (ev env M₀ numT).getD 0
    (match op with
      | .barSync id _ => ([(.contrib (barObjId id) 1, 0, true)], [])
      | .barArrive id _ => ([(.contrib (barObjId id) 1, nVal, false)], [])
      | .mbarArrive b c _ _ => ([(.contrib (mbarObjId b) (max 1 ((ev env M₀ c).getD 1).toNat), nVal, false)], [])
      | .mbarExpectTx _ _ => ([], [])
      | .mbarWaitParity b par => ([(.waitParity (mbarObjId b) ((((ev env M₀ par).getD 0) % 2).toNat), nVal, false)], [])
      | .tmaLoad b bytesTerm =>
        ([(.contrib (copyObjId site) 1, 0, false)],
         [[(.waitParity (copyObjId site) 0, 0), (.contrib (mbarObjId b) (max 1 ((ev env M₀ bytesTerm).getD 1).toNat), nVal)]])
      | .wgIssue w => ([(.contrib (wgObjId w nVal.toNat) 1, 0, false)], [])
      | .wgCommit _ => ([], [])
      | .wgWait w _ => ([(.waitParity (wgObjId w nVal.toNat) 0, 0, false)], [])
      | .warpCollective _ _ => ([], [])
      | .barSyncAt id _ => ([(.contrib (barObjId id) 1, nVal, false), (.waitRound (barObjId id), nVal, false)], [])
      | .cpIssue slotTerm grpTerm =>
        let sl := ((ev env M₀ slotTerm).getD 0).toNat
        let gr := ((ev env M₀ grpTerm).getD 0).toNat
        ([(.contrib (copyObjId (2 * sl)) 1, 0, false)],
         [[(.waitParity (copyObjId (2 * sl)) 0, 0), (.contrib (copyObjId (2 * gr + 1)) 1, 0)]])
      | .cpWait grpTerm => ([(.waitParity (copyObjId (2 * ((ev env M₀ grpTerm).getD 0).toNat + 1)) 0, 0, false)], [])
      | .tmaLoadAt b slotTerm bytesTerm =>
        let sl := ((ev env M₀ slotTerm).getD 0).toNat
        let bytes := max 1 ((ev env M₀ bytesTerm).getD 1).toNat
        ([(.contrib (copyObjId (2 * sl)) 1, 0, false)],
         [[(.waitParity (copyObjId (2 * sl)) 0, 0), (.contrib (mbarObjId b) bytes, nVal)]])
      | .mbarArriveDyn mTerm c _ _ => ([(.contrib (mbarObjId ((ev env M₀ mTerm).getD 0).toNat) (max 1 ((ev env M₀ c).getD 1).toNat), nVal, false)], [])
      | .mbarWaitParityDyn mTerm par => ([(.waitParity (mbarObjId ((ev env M₀ mTerm).getD 0).toNat) ((((ev env M₀ par).getD 0) % 2).toNat), nVal, false)], [])
      | .tmaLoadDyn mTerm slotTerm bytesTerm =>
        let b := ((ev env M₀ mTerm).getD 0).toNat
        let sl := ((ev env M₀ slotTerm).getD 0).toNat
        let bytes := max 1 ((ev env M₀ bytesTerm).getD 1).toNat
        ([(.contrib (copyObjId (2 * sl)) 1, 0, false)],
         [[(.waitParity (copyObjId (2 * sl)) 0, 0), (.contrib (mbarObjId b) bytes, nVal)]])
      | .barSyncNum id _ => ([(.contrib (barObjId id) 1, nVal, false), (.waitRound (barObjId id), nVal, false)], [])
      | .warpSyncNum _ _ => ([], [])) =
    (t.evalActs P k m, t.evalCopies P k m) := by
  cases op <;> cases t <;> simp [matchOp] at hm
  · -- barArrive
    rcases hm with ⟨⟨rfl, hex⟩, hnum⟩
    obtain ⟨zn, hzn, hsn⟩ := evalIntExt_of_evalA hc he hnum
    have hz := AVal.satisfies_eq_evalZ hex hsn
    simp [hzn, hz, ActTpl.evalActs, ActTpl.evalCopies]
  · -- mbarArrive
    rcases hm with ⟨⟨⟨⟨rfl, hamt⟩, hex⟩, hce⟩, hnum⟩
    obtain ⟨zc, hzc, hsc⟩ := evalIntExt_of_evalA hc he hce
    obtain ⟨zn, hzn, hsn⟩ := evalIntExt_of_evalA hc he hnum
    simp only [AVal.Satisfies] at hsc
    have hz := AVal.satisfies_eq_evalZ hex hsn
    simp [hzc, hsc, hzn, hz, ActTpl.evalActs, ActTpl.evalCopies, Nat.max_eq_right hamt]
  · -- mbarWaitParity
    rcases hm with ⟨⟨⟨rfl, hex⟩, hpar⟩, hnum⟩
    rcases hpe : evalAC ctx _ with _ | pv
    · rw [hpe] at hpar; cases hpar
    cases pv with
    | const pval =>
      rw [hpe] at hpar; simp only [beq_iff_eq] at hpar
      obtain ⟨zp, hzp, hsp⟩ := evalIntExt_of_evalA hc he hpe
      obtain ⟨zn, hzn, hsn⟩ := evalIntExt_of_evalA hc he hnum
      simp only [AVal.Satisfies] at hsp
      have hz := AVal.satisfies_eq_evalZ hex hsn
      simp [hzp, hsp, hpar, hzn, hz, ActTpl.evalActs, ActTpl.evalCopies]
    | _ => rw [hpe] at hpar; cases hpar
  · -- wgIssue
    rcases hm with ⟨⟨rfl, hex⟩, hnum⟩
    obtain ⟨zn, hzn, hsn⟩ := evalIntExt_of_evalA hc he hnum
    have hz := AVal.satisfies_eq_evalZ hex hsn
    simp [hzn, hz, ActTpl.evalActs, ActTpl.evalCopies]
  · -- wgWait
    rcases hm with ⟨⟨rfl, hex⟩, hnum⟩
    obtain ⟨zn, hzn, hsn⟩ := evalIntExt_of_evalA hc he hnum
    have hz := AVal.satisfies_eq_evalZ hex hsn
    simp [hzn, hz, ActTpl.evalActs, ActTpl.evalCopies]
  · -- barSyncAt
    rcases hm with ⟨⟨rfl, hex⟩, hnum⟩
    obtain ⟨zn, hzn, hsn⟩ := evalIntExt_of_evalA hc he hnum
    have hz := AVal.satisfies_eq_evalZ hex hsn
    simp [hzn, hz, ActTpl.evalActs, ActTpl.evalCopies]
  · -- tmaLoadAt
    rcases hm with ⟨⟨⟨⟨⟨⟨rfl, hby⟩, hexS⟩, hexN⟩, hsl⟩, hbe⟩, hnum⟩
    obtain ⟨zs, hzs, hss⟩ := evalIntExt_of_evalA hc he hsl
    obtain ⟨zb, hzb, hsb⟩ := evalIntExt_of_evalA hc he hbe
    obtain ⟨zn, hzn, hsn⟩ := evalIntExt_of_evalA hc he hnum
    simp only [AVal.Satisfies] at hsb
    have hzS := AVal.satisfies_eq_evalZ hexS hss
    have hzN := AVal.satisfies_eq_evalZ hexN hsn
    simp [hzs, hzS, hzb, hsb, hzn, hzN, ActTpl.evalActs, ActTpl.evalCopies, Nat.max_eq_right hby]

theorem checkOpsMatch_sound {P : FwdParams} {k m tid : Nat} {M₀ : Mem ℝ} {ctx : ACtx}
    {env : Var → Option (Val ℝ)} {iters : List (Nat × Nat)}
    {items : List SyncItemSummary} {tpls : List ActTpl}
    (hc : ACtxMatches P k m tid ctx)
    (he : EnvMatches P k m tid ctx (iterListEnv env iters) (evalCarried summary.carriedFolds (iterListEnv env iters) M₀) true)
    (hchk : checkOpsMatch ctx items tpls = true) :
    evalItemsExt summary.carriedFolds true env M₀ iters items =
      (tpls.flatMap (·.evalActs P k m), tpls.flatMap (·.evalCopies P k m)) := by
  induction items generalizing tpls with
  | nil =>
    cases tpls with
    | nil => simp [evalItemsExt]
    | cons _ _ => simp [checkOpsMatch] at hchk
  | cons x rest ih =>
    cases x with
    | loop _ _ _ _ _ _ _ => simp [checkOpsMatch] at hchk
    | op site lb grd op num =>
      unfold checkOpsMatch at hchk
      by_cases hno : isNoopOp op = true
      · simp only [hno, ↓reduceIte] at hchk
        have hrest := ih hchk
        cases op <;> simp [isNoopOp] at hno
        all_goals simp [evalItemsExt, hrest]
      simp only [hno, Bool.false_eq_true, ↓reduceIte] at hchk
      rcases hg : evalAC ctx grd with _ | vg
      · rw [hg] at hchk; cases hchk
      cases vg with
      | const cg =>
        rw [hg] at hchk
        by_cases hcg0 : cg = 0
        · subst hcg0
          obtain ⟨zg, hzg, hsg⟩ := evalIntExt_of_evalA hc he hg
          simp only [AVal.Satisfies] at hsg; subst hsg
          have hrest := ih hchk
          simp [evalItemsExt, hzg, hrest]
        · by_cases hcg1 : cg = 1
          · subst hcg1
            cases tpls with
            | nil => cases hchk
            | cons t trests =>
              simp only [Bool.and_eq_true] at hchk
              obtain ⟨zg, hzg, hsg⟩ := evalIntExt_of_evalA hc he hg
              simp only [AVal.Satisfies] at hsg; subst hsg
              have hcur := matchOp_sound (site := site) (lb := lb) hc he hchk.1
              have hrest := ih hchk.2
              have hcurP : (evalItemsExt summary.carriedFolds true env M₀ iters [.op site lb grd op num]) =
                  (t.evalActs P k m, t.evalCopies P k m) := by
                cases op <;> (
                  simp only [evalItemsExt, hzg, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
                  simpa using hcur)
              rw [evalItemsExt_cons, hcurP, hrest]; simp [List.flatMap_cons]
          · cases cg with
            | ofNat n =>
              cases n with
              | zero => exact absurd rfl hcg0
              | succ n' =>
                cases n' with
                | zero => exact absurd rfl hcg1
                | succ _ => cases hchk
            | negSucc _ => cases hchk
      | _ => rw [hg] at hchk; cases hchk



/-! ### 4.3 `ActTpl` to `Fwd2D` Concrete Equivalence & `eval_threads_eq` -/

theorem actTpl_noSym (P : FwdParams) (k m : Nat) (t : ActTpl) :
    ∀ x ∈ t.evalActs P k m, x.2.2 = false := by
  cases t <;> simp [ActTpl.evalActs]

def stripR (xs : List Fwd2D.RAct) : List (SyncAct × ℤ) :=
  xs.map fun r => (r.1, r.2.1)

def stripR3 (xs : List Fwd2D.RAct) : List (SyncAct × ℤ × Bool) :=
  xs.map fun r => (r.1, r.2.1, false)

theorem stripR_append (xs ys : List Fwd2D.RAct) :
    stripR (xs ++ ys) = stripR xs ++ stripR ys := List.map_append

theorem stripR3_append (xs ys : List Fwd2D.RAct) :
    stripR3 (xs ++ ys) = stripR3 xs ++ stripR3 ys := List.map_append

theorem stripR_of_stripR3 (xs : List Fwd2D.RAct) :
    (stripR3 xs).map (fun x => (x.1, x.2.1)) = stripR xs := by
  simp [stripR, stripR3]

theorem foldl_append_pairs {α β γ : Type} (xs : List α) (f : α → List β × List γ) :
    xs.foldl (init := ([], [])) (fun (aAcc, cAcc) k =>
      let (bA, bC) := f k
      (aAcc ++ bA, cAcc ++ bC)) = (xs.flatMap (fun k => (f k).1), xs.flatMap (fun k => (f k).2)) := by
  have hgo : ∀ (a0 : List β) (c0 : List γ) (xs : List α),
      xs.foldl (init := (a0, c0)) (fun (aAcc, cAcc) k =>
        let (bA, bC) := f k
        (aAcc ++ bA, cAcc ++ bC)) =
      (a0 ++ xs.flatMap (fun k => (f k).1), c0 ++ xs.flatMap (fun k => (f k).2)) := by
    intro a0 c0 xs
    induction xs generalizing a0 c0 with
    | nil => simp
    | cons x rest ih =>
      simp only [List.foldl_cons, List.flatMap_cons]
      rw [ih (a0 ++ (f x).1) (c0 ++ (f x).2)]
      simp [List.append_assoc]
  simpa using hgo [] [] xs

-- Helper arithmetic equalities for `Fwd2D` parities, phases, and slots
theorem parNat_eq_mod4 (n : Nat) : Fwd2D.parNat ((n / 2 : Nat) : ℤ) = ((n % 4) / 2) % 2 := by
  unfold Fwd2D.parNat; omega

theorem parNat_sub1_eq_mod4 (n : Nat) : Fwd2D.parNat (((n / 2 : Nat) : ℤ) - 1) = (((n % 4) / 2) % 2 + 1) % 2 := by
  unfold Fwd2D.parNat; omega

theorem parNat_nat (n : Nat) : Fwd2D.parNat (n : ℤ) = n % 2 := by
  unfold Fwd2D.parNat; omega

theorem parNat_nat_sub1 (n : Nat) : Fwd2D.parNat ((n : ℤ) - 1) = (n % 2 + 1) % 2 := by
  unfold Fwd2D.parNat; omega

theorem parNat_neg1 : Fwd2D.parNat (-1) = 1 := by
  unfold Fwd2D.parNat; decide

theorem oBar_eq (id : Nat) : barObjId id = 5 * id + 1 := rfl
theorem oMbar_eq (a : Nat) : mbarObjId a = 5 * a := rfl
theorem oCopy_eq (s : Nat) : Fwd2D.oCopy s = copyObjId (2 * s) := rfl
theorem oWg_eq (w idx : Nat) : Fwd2D.oWg w idx = wgObjId w idx := rfl

theorem bAddr_vEmpty (s : Nat) : mbarObjId (bAddr 190592 s) = Fwd2D.oVEmpty s := by
  simp [bAddr, mbarObjId, Fwd2D.oVEmpty]
theorem bAddr_vFull (s : Nat) : mbarObjId (bAddr 190576 s) = Fwd2D.oVFull s := by
  simp [bAddr, mbarObjId, Fwd2D.oVFull]
theorem bAddr_vtEmpty (s : Nat) : mbarObjId (bAddr 190560 s) = Fwd2D.oVtEmpty s := by
  simp [bAddr, mbarObjId, Fwd2D.oVtEmpty]
theorem bAddr_vtFull (s : Nat) : mbarObjId (bAddr 190544 s) = Fwd2D.oVtFull s := by
  simp [bAddr, mbarObjId, Fwd2D.oVtFull]
theorem bAddr_kEmpty (s : Nat) : mbarObjId (bAddr 190528 s) = Fwd2D.oKEmpty s := by
  simp [bAddr, mbarObjId, Fwd2D.oKEmpty]
theorem bAddr_kFull (s : Nat) : mbarObjId (bAddr 190512 s) = Fwd2D.oKFull s := by
  simp [bAddr, mbarObjId, Fwd2D.oKFull]

theorem baseEnv_iterListEnv {P : FwdParams} {env : Var → Option (Val ℝ)}
    (hb : BaseEnv P env) (iters : List (Nat × Nat)) :
    BaseEnv P (iterListEnv env iters) :=
  { hctaid := hb.hctaid, hncta := hb.hncta, htot := hb.htot, hp376 := hb.hp376,
    hp388 := hb.hp388, hp96 := hb.hp96, htm448 := hb.htm448, htm640 := hb.htm640, htm832 := hb.htm832 }

theorem envMatches_of_base {P : FwdParams} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {k m tid : Nat} {ctx : ACtx}
    (hb : BaseEnv P env)
    (htid : env .tid = some (.int (tid : ℤ)))
    (hiter0 : ctx.hasIter0 = true → env (.iter 0) = some (.int (k : ℤ)))
    (hiter1 : ctx.hasIter1 = true → env (.iter 1) = some (.int (m : ℤ)))
    (hcm : ctx.carMode = 0) (hbd : ctx.hasBound = false)
    (hk : k < 2147483648) :
    EnvMatches P k m tid ctx env (evalCarried summary.carriedFolds env M₀) true := by
  have hc0 := evalCarried_summary_eq (M₀ := M₀) hb 0 (by omega)
  have hck := evalCarried_summary_eq (M₀ := M₀) hb k hk
  have hcT := evalCarried_summary_eq (M₀ := M₀) hb P.T P.hT_lt
  exact
    { hctaid := hb.hctaid, hncta := hb.hncta, htot := hb.htot, hp376 := hb.hp376,
      hp388 := hb.hp388, hp96 := hb.hp96, htm448 := hb.htm448, htm640 := hb.htm640, htm832 := hb.htm832,
      htid := htid, hiter0 := hiter0, hiter1 := hiter1, hred := fun _ => rfl,
      hcar0 := fun _ => by simpa using hc0,
      hcar2988k := fun _ => ⟨hck.1, hck.2.1⟩,
      hcar285k := fun _ => ⟨hck.2.2.1, hck.2.2.2⟩,
      hcarT := fun _ => ⟨hcT.1, hcT.2.1⟩,
      hcarAll := fun _ j hj =>
        let hcj := evalCarried_summary_eq (M₀ := M₀) hb j hj
        ⟨hcj.1, hcj.2.2.1⟩,
      hbound := fun h => by rw [hbd] at h; cases h }

/-! ### 4.4 `ActTpl` Evaluators Match `Fwd2D` Programs -/

def preR (gi : Nat) : List Fwd2D.RAct :=
  if gi == 3 || gi == 4 then
    Fwd2D.actBarSync Fwd2D.oBar0 0 10 20 ++ [Fwd2D.actContrib Fwd2D.oBar8 1 0 30, Fwd2D.actContrib Fwd2D.oBar9 1 0 40]
  else if gi == 5 || gi == 6 || gi == 7 || gi == 8 then
    Fwd2D.actBarSync Fwd2D.oBar0 0 10 20 ++ [Fwd2D.actContrib Fwd2D.oBar8 1 0 30]
  else
    Fwd2D.actBarSync Fwd2D.oBar0 0 10 20

def headR (gi N k : Nat) : List Fwd2D.RAct :=
  let b0 := k * N; let s0 := b0 % 2; let r0 : ℤ := (b0 / 2 : Nat)
  if gi == 0 then
    [ Fwd2D.actWaitP (Fwd2D.oVEmpty s0) (r0 - 1) (Fwd2D.R b0 + 10)
    , Fwd2D.actContrib (Fwd2D.oVFull s0) 1 r0 (Fwd2D.R b0 + 20)
    , Fwd2D.actContrib (Fwd2D.oCopy (Fwd2D.slotV0 k)) 1 0 (Fwd2D.R b0 + 25)
    , Fwd2D.actWaitP (Fwd2D.oKEmpty s0) (r0 - 1) (Fwd2D.R b0 + 40)
    , Fwd2D.actContrib (Fwd2D.oKFull s0) 1 r0 (Fwd2D.R b0 + 50)
    , Fwd2D.actContrib (Fwd2D.oCopy (Fwd2D.slotK0 k)) 1 0 (Fwd2D.R b0 + 55) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar8 (k : ℤ) (Fwd2D.R b0 + 70) (Fwd2D.R b0 + 80)
    ++ [ Fwd2D.actContrib Fwd2D.oQFull 1 (k : ℤ) (Fwd2D.R b0 + 90)
       , Fwd2D.actContrib (Fwd2D.oCopy (Fwd2D.slotQ k)) 1 0 (Fwd2D.R b0 + 95)
       , Fwd2D.actWaitP Fwd2D.oBarO ((k : ℤ) - 1) (Fwd2D.R b0 + 120) ]
  else if gi == 1 then
    Fwd2D.actBarSync Fwd2D.oBar8 (k : ℤ) (Fwd2D.R b0 + 70) (Fwd2D.R b0 + 80)
    ++ [ Fwd2D.actWaitP Fwd2D.oBarO ((k : ℤ) - 1) (Fwd2D.R b0 + 120) ]
  else if gi == 2 then
    [ Fwd2D.actWaitP Fwd2D.oBarO ((k : ℤ) - 1) (Fwd2D.R b0 + 120) ]
  else if gi == 3 then
    [ Fwd2D.actWaitP Fwd2D.oQFull (k : ℤ) (Fwd2D.R b0 + 510)
    , Fwd2D.actWaitP (Fwd2D.oKFull s0) r0 (Fwd2D.R b0 + 520)
    , Fwd2D.actContrib (Fwd2D.oWg 1 (2 * b0)) 1 0 (Fwd2D.R b0 + 535)
    , Fwd2D.actWaitP (Fwd2D.oWg 1 (2 * b0)) 0 (Fwd2D.R b0 + 545)
    , Fwd2D.actContrib (Fwd2D.oKEmpty s0) 1 r0 (Fwd2D.R b0 + 570) ]
  else if gi == 4 then
    [ Fwd2D.actWaitP Fwd2D.oQFull (k : ℤ) (Fwd2D.R b0 + 510)
    , Fwd2D.actWaitP (Fwd2D.oKFull s0) r0 (Fwd2D.R b0 + 520)
    , Fwd2D.actContrib (Fwd2D.oWg 1 (2 * b0)) 1 0 (Fwd2D.R b0 + 535)
    , Fwd2D.actWaitP (Fwd2D.oWg 1 (2 * b0)) 0 (Fwd2D.R b0 + 545) ]
  else if gi == 5 then
    [ Fwd2D.actWaitP Fwd2D.oQFull (k : ℤ) (Fwd2D.R b0 + 510)
    , Fwd2D.actWaitP (Fwd2D.oKFull s0) r0 (Fwd2D.R b0 + 520)
    , Fwd2D.actContrib (Fwd2D.oWg 2 (2 * b0)) 1 0 (Fwd2D.R b0 + 535)
    , Fwd2D.actWaitP (Fwd2D.oWg 2 (2 * b0)) 0 (Fwd2D.R b0 + 545)
    , Fwd2D.actContrib (Fwd2D.oKEmpty s0) 1 r0 (Fwd2D.R b0 + 570) ]
  else
    [ Fwd2D.actWaitP Fwd2D.oQFull (k : ℤ) (Fwd2D.R b0 + 510)
    , Fwd2D.actWaitP (Fwd2D.oKFull s0) r0 (Fwd2D.R b0 + 520)
    , Fwd2D.actContrib (Fwd2D.oWg 2 (2 * b0)) 1 0 (Fwd2D.R b0 + 535)
    , Fwd2D.actWaitP (Fwd2D.oWg 2 (2 * b0)) 0 (Fwd2D.R b0 + 545) ]

def copyHeadR (N k : Nat) : List (List Fwd2D.RAct) :=
  let b0 := k * N; let s0 := b0 % 2; let r0 : ℤ := (b0 / 2 : Nat)
  [ [ Fwd2D.actWaitP (Fwd2D.oCopy (Fwd2D.slotV0 k)) 0 (Fwd2D.R b0 + 30), Fwd2D.actContrib (Fwd2D.oVFull s0) 28672 r0 (Fwd2D.R b0 + 35) ]
  , [ Fwd2D.actWaitP (Fwd2D.oCopy (Fwd2D.slotK0 k)) 0 (Fwd2D.R b0 + 60), Fwd2D.actContrib (Fwd2D.oKFull s0) 28672 r0 (Fwd2D.R b0 + 65) ]
  , [ Fwd2D.actWaitP (Fwd2D.oCopy (Fwd2D.slotQ k)) 0 (Fwd2D.R b0 + 100), Fwd2D.actContrib Fwd2D.oQFull 16384 (k : ℤ) (Fwd2D.R b0 + 105) ] ]

def innerR (gi N k m : Nat) : List Fwd2D.RAct :=
  let b0 := k * N; let b := b0 + m; let sb := b % 2; let rb : ℤ := (b / 2 : Nat)
  let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
  let rBar : ℤ := (k * (N - 1) + m : Nat)
  if gi == 0 then
    [ Fwd2D.actWaitP (Fwd2D.oVEmpty sn) (rn - 1) (Fwd2D.R b + 150)
    , Fwd2D.actContrib (Fwd2D.oVFull sn) 1 rn (Fwd2D.R b + 160)
    , Fwd2D.actContrib (Fwd2D.oCopy (Fwd2D.slotV1 k m)) 1 0 (Fwd2D.R b + 165)
    , Fwd2D.actWaitP (Fwd2D.oKEmpty sn) (rn - 1) (Fwd2D.R b + 180)
    , Fwd2D.actContrib (Fwd2D.oKFull sn) 1 rn (Fwd2D.R b + 190)
    , Fwd2D.actContrib (Fwd2D.oCopy (Fwd2D.slotK1 k m)) 1 0 (Fwd2D.R b + 195)
    , Fwd2D.actWaitP (Fwd2D.oVFull sb) rb (Fwd2D.R b + 300)
    , Fwd2D.actWaitP (Fwd2D.oVtEmpty sb) (rb - 1) (Fwd2D.R b + 320)
    , Fwd2D.actContrib (Fwd2D.oVtFull sb) 1 rb (Fwd2D.R b + 450) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar2 (b : ℤ) (Fwd2D.R b + 460) (Fwd2D.R b + 470)
    ++ [ Fwd2D.actContrib (Fwd2D.oVEmpty sb) 1 rb (Fwd2D.R b + 490) ]
  else if gi == 1 || gi == 2 then
    [ Fwd2D.actWaitP (Fwd2D.oVFull sb) rb (Fwd2D.R b + 300)
    , Fwd2D.actWaitP (Fwd2D.oVtEmpty sb) (rb - 1) (Fwd2D.R b + 320)
    , Fwd2D.actContrib (Fwd2D.oVtFull sb) 1 rb (Fwd2D.R b + 450) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar2 (b : ℤ) (Fwd2D.R b + 460) (Fwd2D.R b + 470)
  else if gi == 3 then
    [ Fwd2D.actWaitP (Fwd2D.oKFull sn) rn (Fwd2D.R b + 610) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar9 rBar (Fwd2D.R b + 620) (Fwd2D.R b + 630)
    ++ [ Fwd2D.actContrib (Fwd2D.oWg 1 (2 * b + 1)) 1 0 (Fwd2D.R b + 645)
       , Fwd2D.actWaitP (Fwd2D.oVtFull sb) rb (Fwd2D.R b + 670)
       , Fwd2D.actContrib (Fwd2D.oWg 1 (2 * b + 2)) 1 0 (Fwd2D.R b + 690)
       , Fwd2D.actContrib Fwd2D.oBar10 1 rBar (Fwd2D.R b + 720)
       , Fwd2D.actWaitP (Fwd2D.oWg 1 (2 * b + 1)) 0 (Fwd2D.R b + 730)
       , Fwd2D.actContrib (Fwd2D.oKEmpty sn) 1 rn (Fwd2D.R b + 740)
       , Fwd2D.actWaitP (Fwd2D.oWg 1 (2 * b + 2)) 0 (Fwd2D.R b + 750)
       , Fwd2D.actContrib (Fwd2D.oVtEmpty sb) 1 rb (Fwd2D.R b + 760) ]
  else if gi == 4 then
    [ Fwd2D.actWaitP (Fwd2D.oKFull sn) rn (Fwd2D.R b + 610) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar9 rBar (Fwd2D.R b + 620) (Fwd2D.R b + 630)
    ++ [ Fwd2D.actContrib (Fwd2D.oWg 1 (2 * b + 1)) 1 0 (Fwd2D.R b + 645)
       , Fwd2D.actWaitP (Fwd2D.oVtFull sb) rb (Fwd2D.R b + 670)
       , Fwd2D.actContrib (Fwd2D.oWg 1 (2 * b + 2)) 1 0 (Fwd2D.R b + 690)
       , Fwd2D.actContrib Fwd2D.oBar10 1 rBar (Fwd2D.R b + 720)
       , Fwd2D.actWaitP (Fwd2D.oWg 1 (2 * b + 1)) 0 (Fwd2D.R b + 730)
       , Fwd2D.actWaitP (Fwd2D.oWg 1 (2 * b + 2)) 0 (Fwd2D.R b + 750)
       , Fwd2D.actContrib (Fwd2D.oVtEmpty sb) 1 rb (Fwd2D.R b + 760) ]
  else if gi == 5 then
    Fwd2D.actBarSync Fwd2D.oBar10 rBar (Fwd2D.R b + 725) (Fwd2D.R b + 735)
    ++ [ Fwd2D.actContrib (Fwd2D.oWg 2 (2 * b + 1)) 1 0 (Fwd2D.R b + 745)
       , Fwd2D.actContrib (Fwd2D.oWg 2 (2 * b + 2)) 1 0 (Fwd2D.R b + 780)
       , Fwd2D.actContrib Fwd2D.oBar9 1 (rBar + 1) (Fwd2D.R b + 810)
       , Fwd2D.actWaitP (Fwd2D.oWg 2 (2 * b + 1)) 0 (Fwd2D.R b + 820)
       , Fwd2D.actContrib (Fwd2D.oKEmpty sn) 1 rn (Fwd2D.R b + 830)
       , Fwd2D.actWaitP (Fwd2D.oWg 2 (2 * b + 2)) 0 (Fwd2D.R b + 840)
       , Fwd2D.actContrib (Fwd2D.oVtEmpty sb) 1 rb (Fwd2D.R b + 850) ]
  else
    Fwd2D.actBarSync Fwd2D.oBar10 rBar (Fwd2D.R b + 725) (Fwd2D.R b + 735)
    ++ [ Fwd2D.actContrib (Fwd2D.oWg 2 (2 * b + 1)) 1 0 (Fwd2D.R b + 745)
       , Fwd2D.actContrib (Fwd2D.oWg 2 (2 * b + 2)) 1 0 (Fwd2D.R b + 780)
       , Fwd2D.actContrib Fwd2D.oBar9 1 (rBar + 1) (Fwd2D.R b + 810)
       , Fwd2D.actWaitP (Fwd2D.oWg 2 (2 * b + 1)) 0 (Fwd2D.R b + 820)
       , Fwd2D.actWaitP (Fwd2D.oWg 2 (2 * b + 2)) 0 (Fwd2D.R b + 840)
       , Fwd2D.actContrib (Fwd2D.oVtEmpty sb) 1 rb (Fwd2D.R b + 850) ]

def copyInnerR (N k m : Nat) : List (List Fwd2D.RAct) :=
  let b := k * N + m; let bn := b + 1; let sn := bn % 2; let rn : ℤ := (bn / 2 : Nat)
  [ [ Fwd2D.actWaitP (Fwd2D.oCopy (Fwd2D.slotV1 k m)) 0 (Fwd2D.R b + 170), Fwd2D.actContrib (Fwd2D.oVFull sn) 28672 rn (Fwd2D.R b + 175) ]
  , [ Fwd2D.actWaitP (Fwd2D.oCopy (Fwd2D.slotK1 k m)) 0 (Fwd2D.R b + 200), Fwd2D.actContrib (Fwd2D.oKFull sn) 28672 rn (Fwd2D.R b + 205) ] ]

def tailR (gi N k : Nat) : List Fwd2D.RAct :=
  let bL := k * N + (N - 1); let sL := bL % 2; let rL : ℤ := (bL / 2 : Nat)
  if gi == 0 then
    [ Fwd2D.actWaitP (Fwd2D.oVFull sL) rL (Fwd2D.R bL + 300)
    , Fwd2D.actWaitP (Fwd2D.oVtEmpty sL) (rL - 1) (Fwd2D.R bL + 320)
    , Fwd2D.actContrib (Fwd2D.oVtFull sL) 1 rL (Fwd2D.R bL + 450) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar2 (bL : ℤ) (Fwd2D.R bL + 460) (Fwd2D.R bL + 470)
    ++ [ Fwd2D.actContrib (Fwd2D.oVEmpty sL) 1 rL (Fwd2D.R bL + 490) ]
  else if gi == 1 || gi == 2 then
    [ Fwd2D.actWaitP (Fwd2D.oVFull sL) rL (Fwd2D.R bL + 300)
    , Fwd2D.actWaitP (Fwd2D.oVtEmpty sL) (rL - 1) (Fwd2D.R bL + 320)
    , Fwd2D.actContrib (Fwd2D.oVtFull sL) 1 rL (Fwd2D.R bL + 450) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar2 (bL : ℤ) (Fwd2D.R bL + 460) (Fwd2D.R bL + 470)
  else if gi == 3 || gi == 4 then
    [ Fwd2D.actContrib Fwd2D.oBar8 1 ((k + 1 : Nat) : ℤ) (Fwd2D.R bL + 600)
    , Fwd2D.actWaitP (Fwd2D.oVtFull sL) rL (Fwd2D.R bL + 620)
    , Fwd2D.actContrib (Fwd2D.oWg 1 (2 * bL + 1)) 1 0 (Fwd2D.R bL + 650)
    , Fwd2D.actWaitP (Fwd2D.oWg 1 (2 * bL + 1)) 0 (Fwd2D.R bL + 700)
    , Fwd2D.actContrib (Fwd2D.oVtEmpty sL) 1 rL (Fwd2D.R bL + 720) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar1 ((2 * k : Nat) : ℤ) (Fwd2D.R bL + 750) (Fwd2D.R bL + 760)
    ++ [ Fwd2D.actContrib Fwd2D.oBar1 1 ((2 * k + 1 : Nat) : ℤ) (Fwd2D.R bL + 780) ]
  else if gi == 5 || gi == 6 then
    [ Fwd2D.actContrib Fwd2D.oBar8 1 ((k + 1 : Nat) : ℤ) (Fwd2D.R bL + 600)
    , Fwd2D.actWaitP (Fwd2D.oVtFull sL) rL (Fwd2D.R bL + 620)
    , Fwd2D.actContrib (Fwd2D.oWg 2 (2 * bL + 1)) 1 0 (Fwd2D.R bL + 650)
    , Fwd2D.actWaitP (Fwd2D.oWg 2 (2 * bL + 1)) 0 (Fwd2D.R bL + 700)
    , Fwd2D.actContrib (Fwd2D.oVtEmpty sL) 1 rL (Fwd2D.R bL + 720) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar1 ((2 * k : Nat) : ℤ) (Fwd2D.R bL + 750) (Fwd2D.R bL + 760)
    ++ [ Fwd2D.actContrib Fwd2D.oBar1 1 ((2 * k + 1 : Nat) : ℤ) (Fwd2D.R bL + 780) ]
  else if gi == 7 then
    [ Fwd2D.actContrib Fwd2D.oBar8 1 ((k + 1 : Nat) : ℤ) (Fwd2D.R bL + 600)
    , Fwd2D.actWaitP (Fwd2D.oVtFull sL) rL (Fwd2D.R bL + 620)
    , Fwd2D.actContrib (Fwd2D.oWg 2 (2 * bL + 1)) 1 0 (Fwd2D.R bL + 650)
    , Fwd2D.actWaitP (Fwd2D.oWg 2 (2 * bL + 1)) 0 (Fwd2D.R bL + 700)
    , Fwd2D.actContrib (Fwd2D.oVtEmpty sL) 1 rL (Fwd2D.R bL + 720) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar1 ((2 * k : Nat) : ℤ) (Fwd2D.R bL + 750) (Fwd2D.R bL + 760)
    ++ [ Fwd2D.actContrib Fwd2D.oBar1 1 ((2 * k + 1 : Nat) : ℤ) (Fwd2D.R bL + 780) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar1 ((2 * k + 1 : Nat) : ℤ) (Fwd2D.R bL + 790) (Fwd2D.R bL + 810)
    ++ [ Fwd2D.actContrib Fwd2D.oBarO 1 (k : ℤ) (Fwd2D.R bL + 830) ]
  else
    [ Fwd2D.actContrib Fwd2D.oBar8 1 ((k + 1 : Nat) : ℤ) (Fwd2D.R bL + 600)
    , Fwd2D.actWaitP (Fwd2D.oVtFull sL) rL (Fwd2D.R bL + 620)
    , Fwd2D.actContrib (Fwd2D.oWg 2 (2 * bL + 1)) 1 0 (Fwd2D.R bL + 650)
    , Fwd2D.actWaitP (Fwd2D.oWg 2 (2 * bL + 1)) 0 (Fwd2D.R bL + 700)
    , Fwd2D.actContrib (Fwd2D.oVtEmpty sL) 1 rL (Fwd2D.R bL + 720) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar1 ((2 * k : Nat) : ℤ) (Fwd2D.R bL + 750) (Fwd2D.R bL + 760)
    ++ [ Fwd2D.actContrib Fwd2D.oBar1 1 ((2 * k + 1 : Nat) : ℤ) (Fwd2D.R bL + 780) ]
    ++ Fwd2D.actBarSync Fwd2D.oBar1 ((2 * k + 1 : Nat) : ℤ) (Fwd2D.R bL + 790) (Fwd2D.R bL + 810)

def postR (gi T N : Nat) : List Fwd2D.RAct :=
  let B := T * N; let sEnd := B % 2; let sOth := 1 - sEnd
  let rEnd : ℤ := (B / 2 : Nat) - 1; let rOth : ℤ := ((B + 1) / 2 : Nat) - 1
  if gi == 0 then
    [ Fwd2D.actWaitP Fwd2D.oBarO ((T : ℤ) - 1) (Fwd2D.R B + 510)
    , Fwd2D.actWaitP (Fwd2D.oKEmpty sEnd) rEnd (Fwd2D.R B + 520)
    , Fwd2D.actWaitP (Fwd2D.oKEmpty sOth) rOth (Fwd2D.R B + 530)
    , Fwd2D.actWaitP (Fwd2D.oVtEmpty sEnd) rEnd (Fwd2D.R B + 540)
    , Fwd2D.actWaitP (Fwd2D.oVtEmpty sOth) rOth (Fwd2D.R B + 550)
    , Fwd2D.actWaitP (Fwd2D.oVEmpty sEnd) rEnd (Fwd2D.R B + 560)
    , Fwd2D.actWaitP (Fwd2D.oVEmpty sOth) rOth (Fwd2D.R B + 570) ]
  else if gi == 1 || gi == 2 then
    [ Fwd2D.actWaitP Fwd2D.oBarO ((T : ℤ) - 1) (Fwd2D.R B + 510) ]
  else []

def progOfGi (gi T N : Nat) : List Fwd2D.RAct :=
  if gi == 0 then Fwd2D.prod0Prog T N
  else if gi == 1 then Fwd2D.prodW0Prog T N
  else if gi == 2 then Fwd2D.prodRestProg T N
  else if gi == 3 then Fwd2D.wg1Prog true T N
  else if gi == 4 then Fwd2D.wg1Prog false T N
  else if gi == 5 then Fwd2D.wg2Prog true false false T N
  else if gi == 6 then Fwd2D.wg2Prog false false false T N
  else if gi == 7 then Fwd2D.wg2Prog false true true T N
  else Fwd2D.wg2Prog false true false T N

private theorem tile_eq_parts {gi N k : Nat} (hgi : gi < 9) :
    (if gi == 0 then Fwd2D.prod0Tile N k
     else if gi == 1 then Fwd2D.prodW0Tile N k
     else if gi == 2 then Fwd2D.prodRestTile N k
     else if gi == 3 then Fwd2D.wg1Tile true N k
     else if gi == 4 then Fwd2D.wg1Tile false N k
     else if gi == 5 then Fwd2D.wg2Tile true false false N k
     else if gi == 6 then Fwd2D.wg2Tile false false false N k
     else if gi == 7 then Fwd2D.wg2Tile false true true N k
     else Fwd2D.wg2Tile false true false N k) =
    headR gi N k ++ (List.range (N - 1)).flatMap (innerR gi N k) ++ tailR gi N k := by
  interval_cases gi <;>
    (simp only [Fwd2D.prod0Tile, Fwd2D.prodW0Tile, Fwd2D.prodRestTile, Fwd2D.wg1Tile, Fwd2D.wg2Tile,
       headR, tailR, List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
       beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
       Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]
     repeat (apply congrArg (List.cons _))
     try (apply congrArg (_ ++ ·))
     repeat (apply congrArg (List.cons _))
     try (apply congrArg (· ++ _))
     try rfl
     all_goals (apply List.flatMap_congr; intro m _; simp only [innerR, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]))

theorem progOfGi_eq_parts {gi T N : Nat} (hgi : gi < 9) :
    progOfGi gi T N =
      preR gi ++
      (List.range T).flatMap (fun k => headR gi N k ++ (List.range (N - 1)).flatMap (innerR gi N k) ++ tailR gi N k) ++
      postR gi T N := by
  have ht : ∀ k, (if gi == 0 then Fwd2D.prod0Tile N k
     else if gi == 1 then Fwd2D.prodW0Tile N k
     else if gi == 2 then Fwd2D.prodRestTile N k
     else if gi == 3 then Fwd2D.wg1Tile true N k
     else if gi == 4 then Fwd2D.wg1Tile false N k
     else if gi == 5 then Fwd2D.wg2Tile true false false N k
     else if gi == 6 then Fwd2D.wg2Tile false false false N k
     else if gi == 7 then Fwd2D.wg2Tile false true true N k
     else Fwd2D.wg2Tile false true false N k) =
    headR gi N k ++ (List.range (N - 1)).flatMap (innerR gi N k) ++ tailR gi N k := fun k => tile_eq_parts hgi
  interval_cases gi <;>
    (simp only [progOfGi, preR, postR, Fwd2D.prod0Prog, Fwd2D.prodW0Prog, Fwd2D.prodRestProg,
       Fwd2D.wg1Prog, Fwd2D.wg2Prog, List.append_nil, List.append_assoc,
       beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
       Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq]
     congr 1; all_goals (try congr 1); all_goals (try (apply List.flatMap_congr; intro k _; simpa using ht k)))

theorem progOfGi_groupIdxOfTid (T N t : Nat) :
    progOfGi (groupIdxOfTid t) T N = Fwd2D.ctaThreadProg T N t := by
  unfold groupIdxOfTid Fwd2D.ctaThreadProg
  by_cases h0 : (t == 0) = true; · simp only [h0, ↓reduceIte]; rfl
  simp only [h0, ↓reduceIte]
  by_cases h1 : t < 32; · simp only [h1, ↓reduceIte]; rfl
  simp only [h1, ↓reduceIte]
  by_cases h2 : t < 128; · simp only [h2, ↓reduceIte]; rfl
  simp only [h2, ↓reduceIte]
  by_cases h3 : (t == 128) = true; · simp only [h3, ↓reduceIte]; rfl
  simp only [h3, ↓reduceIte]
  by_cases h4 : t < 256; · simp only [h4, ↓reduceIte]; rfl
  simp only [h4, ↓reduceIte]
  by_cases h5 : (t == 256) = true; · simp only [h5, ↓reduceIte]; rfl
  simp only [h5, ↓reduceIte]
  by_cases h6 : t < 352; · simp only [h6, ↓reduceIte]; rfl
  simp only [h6, ↓reduceIte]
  by_cases h7 : (t == 352) = true; · simp only [h7, ↓reduceIte]; rfl
  simp only [h7, ↓reduceIte]; rfl

theorem eval_tplPre_eq {P : FwdParams} {gi : Nat} (hgi : gi < 9) :
    ((tplPre gi).flatMap (·.evalActs P 0 0), (tplPre gi).flatMap (·.evalCopies P 0 0)) =
      (stripR3 (preR gi), []) := by
  interval_cases gi <;> rfl

theorem eval_tplHead_eq {P : FwdParams} {gi k tid : Nat} {ctx : ACtx}
    (hgi : gi < 9) (hc : ACtxMatches P k 0 tid ctx)
    (hk2 : ctx.hasKMod2 = true) (hkm : ctx.kMod2 = k % 2) (hb0 : ctx.b0Mod4 = (k * P.N) % 4) :
    ((tplHead gi ctx).flatMap (·.evalActs P k 0), (tplHead gi ctx).flatMap (·.evalCopies P k 0)) =
      (stripR3 (headR gi P.N k), if gi = 0 then (copyHeadR P.N k).map stripR else []) := by
  have hr0 : (mkHalf ctx 0 1 0 0 0 0).evalZ P k 0 = (((k * P.N) / 2 : Nat) : ℤ) := by
    rw [mkHalf_evalZ hc 0 1 0 0 0 0 (Or.inl rfl)]; clear hk2 hkm hb0; omega
  have hr0m1 : (mkHalf ctx 0 1 0 0 0 (-1)).evalZ P k 0 = (((k * P.N) / 2 : Nat) : ℤ) - 1 := by
    rw [mkHalf_evalZ hc 0 1 0 0 0 (-1) (Or.inl rfl)]; clear hk2 hkm hb0 hr0; omega
  have hkL : (mkLin ctx 0 0 1 0 0 0 0).evalZ P k 0 = (k : ℤ) := by
    rw [mkLin_evalZ hc]; simp
  have hkm1 : (mkLin ctx 0 0 1 0 0 0 (-1)).evalZ P k 0 = (k : ℤ) - 1 := by
    rw [mkLin_evalZ hc]; simp [sub_eq_add_neg]
  have hb2 : ((mkLin ctx 0 0 0 0 0 2 0).evalZ P k 0).toNat = 2 * (k * P.N) := by
    rw [mkLin_evalZ hc]; simp only [zero_mul, zero_add, add_zero]
    rw [show (2 : ℤ) * ((k * P.N : Nat) : ℤ) = ((2 * (k * P.N) : Nat) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hslV0 : ((mkLin ctx 0 0 67108864 0 0 0 (3099 * 1024)).evalZ P k 0).toNat = Fwd2D.slotV0 k := by
    rw [mkLin_evalZ hc]; unfold Fwd2D.slotV0; simp only [zero_mul, zero_add, add_zero]
    rw [show (67108864 : ℤ) * (k : ℤ) + 3099 * 1024 = ((3099 * 1024 + 67108864 * k : Nat) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hslK0 : ((mkLin ctx 0 0 67108864 0 0 0 (3111 * 1024)).evalZ P k 0).toNat = Fwd2D.slotK0 k := by
    rw [mkLin_evalZ hc]; unfold Fwd2D.slotK0; simp only [zero_mul, zero_add, add_zero]
    rw [show (67108864 : ℤ) * (k : ℤ) + 3111 * 1024 = ((3111 * 1024 + 67108864 * k : Nat) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hslQ : ((mkLin ctx 0 0 67108864 0 0 0 (3131 * 1024)).evalZ P k 0).toNat = Fwd2D.slotQ k := by
    rw [mkLin_evalZ hc]; unfold Fwd2D.slotQ; simp only [zero_mul, zero_add, add_zero]
    rw [show (67108864 : ℤ) * (k : ℤ) + 3131 * 1024 = ((3131 * 1024 + 67108864 * k : Nat) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hs0 : ctx.b0Mod4 % 2 = (k * P.N) % 2 := by rw [hb0]; exact Nat.mod_mod_of_dvd _ (by decide)
  have hp0 : (ctx.b0Mod4 / 2) % 2 = Fwd2D.parNat (((k * P.N) / 2 : Nat) : ℤ) := by
    rw [parNat_eq_mod4, hb0]
  have hp0m1 : ((ctx.b0Mod4 / 2) % 2 + 1) % 2 = Fwd2D.parNat ((((k * P.N) / 2 : Nat) : ℤ) - 1) := by
    rw [parNat_sub1_eq_mod4, hb0]
  have hpK : ctx.kMod2 = Fwd2D.parNat (k : ℤ) := by rw [parNat_nat, hkm]
  have hpKm1 : (ctx.kMod2 + 1) % 2 = Fwd2D.parNat ((k : ℤ) - 1) := by rw [parNat_nat_sub1, hkm]
  interval_cases gi
  · simp only [tplHead, headR, copyHeadR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hp0m1, hpKm1, hs0, hr0, hr0m1, hkL, hkm1, hslV0, hslK0, hslQ,
      bAddr_vEmpty, bAddr_vFull, bAddr_kEmpty, bAddr_kFull]; rfl
  · simp only [tplHead, headR, copyHeadR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, show ¬(1 = 0) by decide,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpKm1, hkL, hkm1]; rfl
  · simp only [tplHead, headR, copyHeadR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, show ¬(2 = 0) by decide,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    rw [hpKm1, hkm1]; rfl
  · simp only [tplHead, headR, copyHeadR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, show ¬(3 = 0) by decide,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hp0, hpK, hs0, hr0, hkL, hb2, bAddr_kFull, bAddr_kEmpty]; rfl
  · simp only [tplHead, headR, copyHeadR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, show ¬(4 = 0) by decide,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hp0, hpK, hs0, hr0, hkL, hb2, bAddr_kFull]; rfl
  · simp only [tplHead, headR, copyHeadR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, show ¬(5 = 0) by decide,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hp0, hpK, hs0, hr0, hkL, hb2, bAddr_kFull, bAddr_kEmpty]; rfl
  all_goals
    (simp only [tplHead, headR, copyHeadR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
       show ¬(6 = 0) by decide, show ¬(7 = 0) by decide, show ¬(8 = 0) by decide,
       List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
     dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
     simp only [List.cons_append, List.nil_append, List.append_nil]
     rw [hp0, hpK, hs0, hr0, hkL, hb2, bAddr_kFull]; rfl)

theorem eval_tplInner_eq {P : FwdParams} {gi k m tid : Nat} {ctx : ACtx}
    (hgi : gi < 9) (hc : ACtxMatches P k m tid ctx)
    (hb0 : ctx.b0Mod4 = (k * P.N) % 4) (hm4 : ctx.mMod4 = m % 4) :
    ((tplInner gi ctx).flatMap (·.evalActs P k m), (tplInner gi ctx).flatMap (·.evalCopies P k m)) =
      (stripR3 (innerR gi P.N k m), if gi = 0 then (copyInnerR P.N k m).map stripR else []) := by
  have hNpos := P.hN_pos
  have hrb : (mkHalf ctx 0 1 1 0 0 0).evalZ P k m = (((k * P.N + m) / 2 : Nat) : ℤ) := by
    rw [mkHalf_evalZ hc 0 1 1 0 0 0 (Or.inl rfl)]; clear hb0 hm4; omega
  have hrbm1 : (mkHalf ctx 0 1 1 0 0 (-1)).evalZ P k m = (((k * P.N + m) / 2 : Nat) : ℤ) - 1 := by
    rw [mkHalf_evalZ hc 0 1 1 0 0 (-1) (Or.inl rfl)]; clear hb0 hm4 hrb; omega
  have hrn : (mkHalf ctx 0 1 1 0 1 0).evalZ P k m = (((k * P.N + m + 1) / 2 : Nat) : ℤ) := by
    rw [mkHalf_evalZ hc 0 1 1 0 1 0 (Or.inl rfl)]; clear hb0 hm4 hrb hrbm1; omega
  have hrnm1 : (mkHalf ctx 0 1 1 0 1 (-1)).evalZ P k m = (((k * P.N + m + 1) / 2 : Nat) : ℤ) - 1 := by
    rw [mkHalf_evalZ hc 0 1 1 0 1 (-1) (Or.inl rfl)]; clear hb0 hm4 hrb hrbm1 hrn; omega
  have hbL : (mkLin ctx 0 0 0 1 0 1 0).evalZ P k m = ((k * P.N + m : Nat) : ℤ) := by
    rw [mkLin_evalZ hc]; simp only [zero_mul, zero_add, add_zero, one_mul, Nat.cast_add]; ring
  have hkn : k * (P.N - 1) + k = k * P.N := by
    have : P.N - 1 + 1 = P.N := by omega
    calc k * (P.N - 1) + k = k * (P.N - 1 + 1) := by ring
      _ = k * P.N := by rw [this]
  have hrBar : (mkLin ctx 0 0 (-1) 1 0 1 0).evalZ P k m = ((k * (P.N - 1) + m : Nat) : ℤ) := by
    rw [mkLin_evalZ hc]; simp only [zero_mul, zero_add, add_zero, one_mul, neg_mul, Nat.cast_add]
    have : ((k * (P.N - 1) : Nat) : ℤ) + (k : ℤ) = ((k * P.N : Nat) : ℤ) := by exact_mod_cast hkn
    linarith
  have hrBar1 : (mkLin ctx 0 0 (-1) 1 0 1 1).evalZ P k m = ((k * (P.N - 1) + m : Nat) : ℤ) + 1 := by
    rw [mkLin_evalZ hc]; simp only [zero_mul, zero_add, add_zero, one_mul, neg_mul, Nat.cast_add]
    have : ((k * (P.N - 1) : Nat) : ℤ) + (k : ℤ) = ((k * P.N : Nat) : ℤ) := by exact_mod_cast hkn
    linarith
  have hw1 : ((mkLin ctx 0 0 0 2 0 2 1).evalZ P k m).toNat = 2 * (k * P.N + m) + 1 := by
    rw [mkLin_evalZ hc]; simp only [zero_mul, zero_add, add_zero]
    rw [show 2 * (m : ℤ) + 2 * ((k * P.N : Nat) : ℤ) + 1 = ((2 * (k * P.N + m) + 1 : Nat) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hw2 : ((mkLin ctx 0 0 0 2 0 2 2).evalZ P k m).toNat = 2 * (k * P.N + m) + 2 := by
    rw [mkLin_evalZ hc]; simp only [zero_mul, zero_add, add_zero]
    rw [show 2 * (m : ℤ) + 2 * ((k * P.N : Nat) : ℤ) + 2 = ((2 * (k * P.N + m) + 2 : Nat) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hslV1 : ((mkLin ctx 0 0 (67108864 * 4294967296) 67108864 0 0 (3188 * 1024)).evalZ P k m).toNat = Fwd2D.slotV1 k m := by
    rw [mkLin_evalZ hc]; unfold Fwd2D.slotV1; simp only [zero_mul, zero_add, add_zero]
    rw [show (67108864 * 4294967296 : ℤ) * (k : ℤ) + 67108864 * (m : ℤ) + 3188 * 1024 =
          ((3188 * 1024 + 67108864 * m + (67108864 * 4294967296) * k : Nat) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hslK1 : ((mkLin ctx 0 0 (67108864 * 4294967296) 67108864 0 0 (3200 * 1024)).evalZ P k m).toNat = Fwd2D.slotK1 k m := by
    rw [mkLin_evalZ hc]; unfold Fwd2D.slotK1; simp only [zero_mul, zero_add, add_zero]
    rw [show (67108864 * 4294967296 : ℤ) * (k : ℤ) + 67108864 * (m : ℤ) + 3200 * 1024 =
          ((3200 * 1024 + 67108864 * m + (67108864 * 4294967296) * k : Nat) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hbm : (ctx.b0Mod4 + ctx.mMod4) % 4 = (k * P.N + m) % 4 := by rw [hb0, hm4, ← Nat.add_mod]
  have hbn : ((ctx.b0Mod4 + ctx.mMod4) % 4 + 1) % 4 = (k * P.N + m + 1) % 4 := by rw [hbm]; exact Nat.mod_add_mod _ 4 1
  have hsb : ((ctx.b0Mod4 + ctx.mMod4) % 4) % 2 = (k * P.N + m) % 2 := by rw [hbm]; exact Nat.mod_mod_of_dvd _ (by decide)
  have hsn : (((ctx.b0Mod4 + ctx.mMod4) % 4 + 1) % 4) % 2 = (k * P.N + m + 1) % 2 := by rw [hbn]; exact Nat.mod_mod_of_dvd _ (by decide)
  have hpb : (((ctx.b0Mod4 + ctx.mMod4) % 4) / 2) % 2 = Fwd2D.parNat (((k * P.N + m) / 2 : Nat) : ℤ) := by
    rw [parNat_eq_mod4, hbm]
  have hpbm1 : ((((ctx.b0Mod4 + ctx.mMod4) % 4) / 2) % 2 + 1) % 2 = Fwd2D.parNat ((((k * P.N + m) / 2 : Nat) : ℤ) - 1) := by
    rw [parNat_sub1_eq_mod4, hbm]
  have hpn : ((((ctx.b0Mod4 + ctx.mMod4) % 4 + 1) % 4) / 2) % 2 = Fwd2D.parNat (((k * P.N + m + 1) / 2 : Nat) : ℤ) := by
    rw [parNat_eq_mod4, hbn]
  have hpnm1 : (((((ctx.b0Mod4 + ctx.mMod4) % 4 + 1) % 4) / 2) % 2 + 1) % 2 = Fwd2D.parNat ((((k * P.N + m + 1) / 2 : Nat) : ℤ) - 1) := by
    rw [parNat_sub1_eq_mod4, hbn]
  interval_cases gi
  · simp only [tplInner, innerR, copyInnerR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpnm1, hpbm1, hpb, hsn, hsb, hrnm1, hrn, hrbm1, hrb, hbL, hslV1, hslK1,
      bAddr_vEmpty, bAddr_vFull, bAddr_vtEmpty, bAddr_vtFull, bAddr_kEmpty, bAddr_kFull]; rfl
  · simp only [tplInner, innerR, copyInnerR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, show ¬(1 = 0) by decide,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpbm1, hpb, hsb, hrbm1, hrb, hbL, bAddr_vFull, bAddr_vtEmpty, bAddr_vtFull]; rfl
  · simp only [tplInner, innerR, copyInnerR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.false_or, Bool.or_true, ↓reduceIte, show ¬(2 = 0) by decide,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpbm1, hpb, hsb, hrbm1, hrb, hbL, bAddr_vFull, bAddr_vtEmpty, bAddr_vtFull]; rfl
  · simp only [tplInner, innerR, copyInnerR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.false_or, ↓reduceIte, show ¬(3 = 0) by decide,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpn, hpb, hsn, hsb, hrn, hrb, hrBar, hw1, hw2, bAddr_kFull, bAddr_vtFull, bAddr_kEmpty, bAddr_vtEmpty]; rfl
  · simp only [tplInner, innerR, copyInnerR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.false_or, ↓reduceIte, show ¬(4 = 0) by decide,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpn, hpb, hsn, hsb, hrn, hrb, hrBar, hw1, hw2, bAddr_kFull, bAddr_vtFull, bAddr_vtEmpty]; rfl
  · simp only [tplInner, innerR, copyInnerR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.false_or, ↓reduceIte, show ¬(5 = 0) by decide,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hsn, hsb, hrn, hrb, hrBar1, hrBar, hw1, hw2, bAddr_kEmpty, bAddr_vtEmpty]; rfl
  all_goals
    (simp only [tplInner, innerR, copyInnerR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.false_or, ↓reduceIte,
       show ¬(6 = 0) by decide, show ¬(7 = 0) by decide, show ¬(8 = 0) by decide,
       List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
     dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
     simp only [List.cons_append, List.nil_append, List.append_nil]
     rw [hsb, hrb, hrBar1, hrBar, hw1, hw2, bAddr_vtEmpty]; rfl)

theorem eval_tplTail_eq {P : FwdParams} {gi k tid : Nat} {ctx : ACtx}
    (hgi : gi < 9) (hc : ACtxMatches P k 0 tid ctx)
    (hn4 : ctx.nMod4 = P.N % 4) (hb0 : ctx.b0Mod4 = (k * P.N) % 4) :
    ((tplTail gi ctx).flatMap (·.evalActs P k 0), (tplTail gi ctx).flatMap (·.evalCopies P k 0)) =
      (stripR3 (tailR gi P.N k), []) := by
  have hNpos := P.hN_pos
  have hrL : (if ctx.isN1 = true then mkHalf ctx 0 1 0 0 0 0 else mkHalf ctx 0 1 0 1 (-1) 0).evalZ P k 0 =
      (((k * P.N + (P.N - 1)) / 2 : Nat) : ℤ) := by
    split_ifs with hn1
    · have hN1 : P.N = 1 := by rw [hc.hisN1, decide_eq_true_eq] at hn1; exact hn1
      rw [mkHalf_evalZ hc 0 1 0 0 0 0 (Or.inl rfl), hN1]; clear hn4 hb0; omega
    · rw [mkHalf_evalZ hc 0 1 0 1 (-1) 0 (Or.inl rfl)]; clear hn4 hb0; omega
  have hrLm1 : (if ctx.isN1 = true then mkHalf ctx 0 1 0 0 0 (-1) else mkHalf ctx 0 1 0 1 (-1) (-1)).evalZ P k 0 =
      (((k * P.N + (P.N - 1)) / 2 : Nat) : ℤ) - 1 := by
    split_ifs with hn1
    · have hN1 : P.N = 1 := by rw [hc.hisN1, decide_eq_true_eq] at hn1; exact hn1
      rw [mkHalf_evalZ hc 0 1 0 0 0 (-1) (Or.inl rfl), hN1]; clear hn4 hb0 hrL; omega
    · rw [mkHalf_evalZ hc 0 1 0 1 (-1) (-1) (Or.inl rfl)]; clear hn4 hb0 hrL; omega
  have hbLL : (if ctx.isN1 = true then mkLin ctx 0 0 0 0 0 1 0 else mkLin ctx 0 1 0 0 0 1 (-1)).evalZ P k 0 =
      ((k * P.N + (P.N - 1) : Nat) : ℤ) := by
    split_ifs with hn1
    · have hN1 : P.N = 1 := by rw [hc.hisN1, decide_eq_true_eq] at hn1; exact hn1
      rw [mkLin_evalZ hc, hN1]; clear hn4 hb0 hrL hrLm1; omega
    · rw [mkLin_evalZ hc]; clear hn4 hb0 hrL hrLm1; omega
  have hwL : ((if ctx.isN1 = true then mkLin ctx 0 0 0 0 0 2 1 else mkLin ctx 0 2 0 0 0 2 (-1)).evalZ P k 0).toNat =
      2 * (k * P.N + (P.N - 1)) + 1 := by
    split_ifs with hn1
    · have hN1 : P.N = 1 := by rw [hc.hisN1, decide_eq_true_eq] at hn1; exact hn1
      rw [mkLin_evalZ hc, hN1]; clear hn4 hb0 hrL hrLm1 hbLL; omega
    · rw [mkLin_evalZ hc]; clear hn4 hb0 hrL hrLm1 hbLL; omega
  have hkL : (mkLin ctx 0 0 1 0 0 0 0).evalZ P k 0 = (k : ℤ) := by rw [mkLin_evalZ hc]; simp
  have hkp1 : (mkLin ctx 0 0 1 0 0 0 1).evalZ P k 0 = ((k + 1 : Nat) : ℤ) := by rw [mkLin_evalZ hc]; simp
  have hk2 : (mkLin ctx 0 0 2 0 0 0 0).evalZ P k 0 = ((2 * k : Nat) : ℤ) := by rw [mkLin_evalZ hc]; simp
  have hk2p1 : (mkLin ctx 0 0 2 0 0 0 1).evalZ P k 0 = ((2 * k + 1 : Nat) : ℤ) := by rw [mkLin_evalZ hc]; simp
  have hbL4 : (ctx.b0Mod4 + ctx.nMod4 + 3) % 4 = (k * P.N + (P.N - 1)) % 4 := by
    rw [hb0, hn4]; clear hrL hrLm1 hbLL hwL hkL hkp1 hk2 hk2p1; omega
  have hsL : ((ctx.b0Mod4 + ctx.nMod4 + 3) % 4) % 2 = (k * P.N + (P.N - 1)) % 2 := by
    rw [hbL4]; exact Nat.mod_mod_of_dvd _ (by decide)
  have hpL : (((ctx.b0Mod4 + ctx.nMod4 + 3) % 4) / 2) % 2 = Fwd2D.parNat (((k * P.N + (P.N - 1)) / 2 : Nat) : ℤ) := by
    rw [parNat_eq_mod4, hbL4]
  have hpLm1 : ((((ctx.b0Mod4 + ctx.nMod4 + 3) % 4) / 2) % 2 + 1) % 2 = Fwd2D.parNat ((((k * P.N + (P.N - 1)) / 2 : Nat) : ℤ) - 1) := by
    rw [parNat_sub1_eq_mod4, hbL4]
  interval_cases gi
  · simp only [tplTail, tailR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpLm1, hpL, hsL, hrLm1, hrL, hbLL, bAddr_vEmpty, bAddr_vFull, bAddr_vtEmpty, bAddr_vtFull]; rfl
  · simp only [tplTail, tailR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.true_or, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpLm1, hpL, hsL, hrLm1, hrL, hbLL, bAddr_vFull, bAddr_vtEmpty, bAddr_vtFull]; rfl
  · simp only [tplTail, tailR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.false_or, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpLm1, hpL, hsL, hrLm1, hrL, hbLL, bAddr_vFull, bAddr_vtEmpty, bAddr_vtFull]; rfl
  · simp only [tplTail, tailR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.true_or, Bool.false_or, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpL, hsL, hrL, hwL, hkp1, hk2p1, hk2, bAddr_vtFull, bAddr_vtEmpty]; rfl
  · simp only [tplTail, tailR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.true_or, Bool.false_or, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpL, hsL, hrL, hwL, hkp1, hk2p1, hk2, bAddr_vtFull, bAddr_vtEmpty]; rfl
  · simp only [tplTail, tailR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.true_or, Bool.false_or, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpL, hsL, hrL, hwL, hkp1, hk2p1, hk2, bAddr_vtFull, bAddr_vtEmpty]; rfl
  · simp only [tplTail, tailR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.true_or, Bool.false_or, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpL, hsL, hrL, hwL, hkp1, hk2p1, hk2, bAddr_vtFull, bAddr_vtEmpty]; rfl
  · simp only [tplTail, tailR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.false_or, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpL, hsL, hrL, hwL, hkp1, hk2p1, hk2, hkL, bAddr_vtFull, bAddr_vtEmpty]; rfl
  · simp only [tplTail, tailR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.false_or, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpL, hsL, hrL, hwL, hkp1, hk2p1, hk2, bAddr_vtFull, bAddr_vtEmpty]; rfl

theorem eval_tplPost_eq {P : FwdParams} {gi tid : Nat} {ctx : ACtx}
    (hgi : gi < 9) (hc : ACtxMatches P 0 0 tid ctx)
    (hend : ctx.hasEnd = true) (ht2 : ctx.tMod2 = P.T % 2) (hbE : ctx.bEndMod4 = (P.T * P.N) % 4) :
    ((tplPost gi ctx).flatMap (·.evalActs P 0 0), (tplPost gi ctx).flatMap (·.evalCopies P 0 0)) =
      (stripR3 (postR gi P.T P.N), []) := by
  have htm1 : (if ctx.isT0 = true then AVal.const (-1) else mkLin ctx 1 0 0 0 0 0 (-1)).evalZ P 0 0 = (P.T : ℤ) - 1 := by
    split_ifs with ht0
    · have hT0 : P.T = 0 := by rw [hc.hisT0, decide_eq_true_eq] at ht0; exact ht0
      simp [AVal.evalZ, hT0]
    · rw [mkLin_evalZ hc]; clear ht2 hbE; omega
  have hrEnd : (mkHalf ctx 1 0 0 0 0 (-1)).evalZ P 0 0 = (((P.T * P.N) / 2 : Nat) : ℤ) - 1 := by
    rw [mkHalf_evalZ hc 1 0 0 0 0 (-1) (Or.inr hend)]; clear ht2 hbE htm1; omega
  have hrOth : (mkHalf ctx 1 0 0 0 1 (-1)).evalZ P 0 0 = (((P.T * P.N + 1) / 2 : Nat) : ℤ) - 1 := by
    rw [mkHalf_evalZ hc 1 0 0 0 1 (-1) (Or.inr hend)]; clear ht2 hbE htm1 hrEnd; omega
  have hpTm1 : (if ctx.isT0 = true then 1 else (ctx.tMod2 + 1) % 2) = Fwd2D.parNat ((P.T : ℤ) - 1) := by
    split_ifs with ht0
    · have hT0 : P.T = 0 := by rw [hc.hisT0, decide_eq_true_eq] at ht0; exact ht0
      rw [hT0]; simp [parNat_neg1]
    · rw [parNat_nat_sub1, ht2]
  have hsEnd : ctx.bEndMod4 % 2 = (P.T * P.N) % 2 := by rw [hbE]; exact Nat.mod_mod_of_dvd _ (by decide)
  have hpEnd : (ctx.bEndMod4 / 2 + 1) % 2 = Fwd2D.parNat ((((P.T * P.N) / 2 : Nat) : ℤ) - 1) := by
    rw [hbE]; unfold Fwd2D.parNat; clear ht2 htm1 hrEnd hrOth hpTm1 hsEnd; omega
  have hpOth : ((ctx.bEndMod4 + 1) / 2 + 1) % 2 = Fwd2D.parNat ((((P.T * P.N + 1) / 2 : Nat) : ℤ) - 1) := by
    rw [hbE]; unfold Fwd2D.parNat; clear ht2 htm1 hrEnd hrOth hpTm1 hsEnd hpEnd; omega
  interval_cases gi
  · simp only [tplPost, postR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [hpTm1, htm1, hpEnd, hpOth, hsEnd, hrEnd, hrOth, bAddr_vEmpty, bAddr_vtEmpty, bAddr_kEmpty]; rfl
  · simp only [tplPost, postR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.true_or, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    rw [hpTm1, htm1]; rfl
  · simp only [tplPost, postR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.false_or, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    dsimp only [ActTpl.evalActs, ActTpl.evalCopies, stripR, stripR3, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync]
    rw [hpTm1, htm1]; rfl
  all_goals
    (simp only [tplPost, postR, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, Bool.false_or, ↓reduceIte]; rfl)

/-! ### 4.5 Group & Thread Evaluation Bridge (`eval_group_eq`, `eval_threads_eq`) -/

private theorem find?_of_findIdx?_go {α : Type} {p : α → Bool} {xs : List α} {acc i : Nat}
    (h : List.findIdx?.go p xs acc = some i) : acc ≤ i ∧ xs.find? p = xs[i - acc]? := by
  induction xs generalizing acc with
  | nil => simp [List.findIdx?.go] at h
  | cons x rest ih =>
    unfold List.findIdx?.go at h
    split_ifs at h with hp
    · simp only [Option.some.injEq] at h; subst h; simp [hp]
    · obtain ⟨hle, hres⟩ := ih h
      refine ⟨by omega, ?_⟩
      have hp' : p x = false := by cases hx : p x <;> simp [hx] at hp ⊢
      have hsub : i - acc = (i - (acc + 1)) + 1 := by omega
      simp [hp', hsub, hres]

private theorem find?_of_findIdx? {α : Type} {p : α → Bool} {xs : List α} {i : Nat}
    (h : xs.findIdx? p = some i) : xs.find? p = xs[i]? := by
  have := (find?_of_findIdx?_go h).2
  simpa using this

theorem eval_group_eq {P : FwdParams} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {gi tid : Nat} {g : SyncGroupSummary}
    (hgi : gi < 9) (hg : summary.groups[gi]? = some g)
    (hchk : checkGroupIdx gi = true)
    (hb : BaseEnv P env) (htid : env .tid = some (.int (tid : ℤ)))
    (ht0 : gi = 0 → tid = 0) :
    evalItemsExt summary.carriedFolds true env M₀ [] g.items =
      (stripR3 (progOfGi gi P.T P.N),
       if gi = 0 then ((List.range P.T).flatMap (Fwd2D.copyThreadsTile P.N)).map stripR else []) := by
  unfold checkGroupIdx at hchk; rw [hg] at hchk; dsimp only at hchk; unfold checkGroup at hchk
  rcases hsp0 : splitAtLoop g.items with _ | ⟨pre, d0, grd0, trp0, body0, post⟩
  · rw [hsp0] at hchk; cases hchk
  rw [hsp0] at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨rfl, hchk⟩
  rcases hsp1 : splitAtLoop body0 with _ | ⟨head, d1, grd1, trp1, inner, tail⟩
  · rw [hsp1] at hchk; cases hchk
  rw [hsp1] at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨rfl, hpreChk⟩, houtChk⟩, hmidChk⟩, hinnChk⟩, hpostChk⟩
  obtain ⟨site0, lb0, hint0, hgEq⟩ := splitAtLoop_sound hsp0
  obtain ⟨site1, lb1, hint1, hbEq⟩ := splitAtLoop_sound hsp1
  have hPre : evalItemsExt summary.carriedFolds true env M₀ [] pre = (stripR3 (preR gi), []) := by
    rw [checkPreConst_sound (P := P) hpreChk, eval_tplPre_eq hgi]
  -- Post
  have hPost : evalItemsExt summary.carriedFolds true env M₀ [] post = (stripR3 (postR gi P.T P.N), []) := by
    set ctxP : ACtx :=
      { isT0 := decide (P.T = 0), isN1 := decide (P.N = 1), hasNMod4 := false, hasKMod2 := true, hasEnd := true,
        hasIter0 := false, hasIter1 := false, nMod4 := P.N % 2, tMod2 := P.T % 2,
        bEndMod4 := (P.T * P.N) % 4, tidZero := (gi == 0) }
    have h1 := List.all_eq_true.mp hpostChk (decide (P.T = 0)) (by cases decide (P.T = 0) <;> decide)
    have h2 := List.all_eq_true.mp h1 (decide (P.N = 1)) (by cases decide (P.N = 1) <;> decide)
    have h3 := List.all_eq_true.mp h2 (P.N % 2) (by have : P.N % 2 < 2 := Nat.mod_lt _ (by omega); revert this; generalize P.N % 2 = r; intro hr; interval_cases r <;> decide)
    have hnot1 : ¬(decide (P.N = 1) = true ∧ (P.N % 2 != 1) = true) := by intro ⟨a, b⟩; rw [decide_eq_true_eq] at a; simp [a] at b
    simp only [Bool.and_eq_true, hnot1, ↓reduceIte] at h3
    have h4 := List.all_eq_true.mp h3 (P.T % 2) (by have : P.T % 2 < 2 := Nat.mod_lt _ (by omega); revert this; generalize P.T % 2 = r; intro hr; interval_cases r <;> decide)
    have hnot2 : ¬(decide (P.T = 0) = true ∧ (P.T % 2 != 0) = true) := by intro ⟨a, b⟩; rw [decide_eq_true_eq] at a; simp [a] at b
    simp only [Bool.and_eq_true, hnot2, ↓reduceIte] at h4
    have h5 := List.all_eq_true.mp h4 ((P.T * P.N) % 4) (by have : (P.T * P.N) % 4 < 4 := Nat.mod_lt _ (by omega); revert this; generalize (P.T * P.N) % 4 = r; intro hr; interval_cases r <;> decide)
    have hnot3 : ¬((decide (P.T = 0) = true ∧ ((P.T * P.N) % 4 != 0) = true) ∨ (((P.T * P.N) % 4 % 2 != P.T % 2 * (P.N % 2) % 2) = true)) := by
      rintro (⟨a, b⟩ | hne)
      · rw [decide_eq_true_eq] at a; simp [a] at b
      · have hmod : (P.T * P.N) % 4 % 2 = (P.T % 2 * (P.N % 2)) % 2 := by
          rw [show (P.T * P.N) % 4 % 2 = (P.T * P.N) % 2 by omega, Nat.mul_mod]
        simp [hmod] at hne
    simp only [Bool.or_eq_true, Bool.and_eq_true, hnot3, ↓reduceIte] at h5
    have hcP : ACtxMatches P 0 0 tid ctxP :=
      { hisT0 := rfl, hisN1 := rfl, hnMod2 := by dsimp [ctxP]; omega, hnMod4 := fun h => by simp [ctxP] at h,
        hkMod2 := fun _ => rfl, hb0Mod4 := by simp [ctxP], hmMod4 := rfl, hbEndMod4 := fun _ => by dsimp [ctxP]; omega,
        htMod2 := fun _ => by dsimp [ctxP]; omega,
        htidZero := fun h => ht0 (by simpa [ctxP] using h), hk_lt := by omega, hm_le := Nat.zero_le _ }
    have heP : EnvMatches P 0 0 tid ctxP (iterListEnv env []) (evalCarried summary.carriedFolds (iterListEnv env []) M₀) true :=
      envMatches_of_base (baseEnv_iterListEnv hb []) htid (fun h => by simp [ctxP] at h) (fun h => by simp [ctxP] at h) rfl rfl (by omega)
    rw [checkOpsMatch_sound hcP heP h5, eval_tplPost_eq hgi hcP rfl rfl rfl]
  -- Outer loop
  have hOuter :
      evalItemsExt summary.carriedFolds true env M₀ [] [.loop 0 site0 lb0 grd0 trp0 hint0 body0] =
        (stripR3 ((List.range P.T).flatMap (fun k => headR gi P.N k ++ (List.range (P.N - 1)).flatMap (innerR gi P.N k) ++ tailR gi P.N k)),
         if gi = 0 then ((List.range P.T).flatMap (Fwd2D.copyThreadsTile P.N)).map stripR else []) := by
    set ctxO : ACtx :=
      { isT0 := decide (P.T = 0), isN1 := decide (P.N = 1), hasNMod4 := false, hasKMod2 := false, hasEnd := false,
        hasIter0 := false, hasIter1 := false, nMod4 := P.N % 2, tidZero := (gi == 0) }
    have ho1 := List.all_eq_true.mp houtChk (decide (P.T = 0)) (by cases decide (P.T = 0) <;> decide)
    have ho2 := List.all_eq_true.mp ho1 (decide (P.N = 1)) (by cases decide (P.N = 1) <;> decide)
    have ho3 := List.all_eq_true.mp ho2 (P.N % 2) (by have : P.N % 2 < 2 := Nat.mod_lt _ (by omega); revert this; generalize P.N % 2 = r; intro hr; interval_cases r <;> decide)
    have hnotN : ¬(decide (P.N = 1) = true ∧ (P.N % 2 != 1) = true) := by intro ⟨a, b⟩; rw [decide_eq_true_eq] at a; simp [a] at b
    simp only [Bool.and_eq_true, hnotN, ↓reduceIte] at ho3
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ho3
    have hcO : ACtxMatches P 0 0 tid ctxO :=
      { hisT0 := rfl, hisN1 := rfl, hnMod2 := by dsimp [ctxO]; omega, hnMod4 := fun h => by simp [ctxO] at h,
        hkMod2 := fun h => by simp [ctxO] at h, hb0Mod4 := by simp [ctxO], hmMod4 := rfl,
        hbEndMod4 := fun h => by simp [ctxO] at h, htMod2 := fun h => by simp [ctxO] at h,
        htidZero := fun h => ht0 (by simpa [ctxO] using h), hk_lt := by omega, hm_le := Nat.zero_le _ }
    have heO : EnvMatches P 0 0 tid ctxO (iterListEnv env []) (evalCarried summary.carriedFolds (iterListEnv env []) M₀) true :=
      envMatches_of_base (baseEnv_iterListEnv hb []) htid (fun h => by simp [ctxO] at h) (fun h => by simp [ctxO] at h) rfl rfl (by omega)
    obtain ⟨zg0, hzg0, hsg0⟩ := evalIntExt_of_evalA hcO heO ho3.1
    simp only [AVal.Satisfies] at hsg0
    by_cases hT0 : P.T = 0
    · have hzg0_eq : zg0 = 0 := by simp [hT0] at hsg0; exact hsg0
      simp [evalItemsExt, hzg0, hzg0_eq, hT0, stripR3]
    · have hT0f : decide (P.T = 0) = false := decide_eq_false hT0
      have hzg0_eq : zg0 = 1 := by simp [hT0] at hsg0; exact hsg0
      have htrpA : evalAC ctxO trp0 = some (mkLin ctxO 1 0 0 0 0 0 0) := by
        rcases ho3.2 with h | h
        · rw [hT0f] at h; cases h
        · exact h
      obtain ⟨zt0, hzt0, hst0⟩ := evalIntExt_of_evalA hcO heO htrpA
      have hzt0_eq : zt0 = (P.T : ℤ) := by
        have h1 := AVal.satisfies_eq_evalZ (mkLin_isExact ctxO 1 0 0 0 0 0 0) hst0
        rw [mkLin_evalZ hcO] at h1; omega
      -- Evaluate body0 at each k < P.T
      have hBodyK : ∀ k < P.T,
          evalItemsExt summary.carriedFolds true env M₀ [(0, k)] body0 =
            (stripR3 (headR gi P.N k ++ (List.range (P.N - 1)).flatMap (innerR gi P.N k) ++ tailR gi P.N k),
             if gi = 0 then (Fwd2D.copyThreadsTile P.N k).map stripR else []) := by
        intro k hk
        have hklt : k < 2147483648 := Nat.lt_trans hk P.hT_lt
        set ctxM : ACtx :=
          { isT0 := false, isN1 := decide (P.N = 1), hasNMod4 := true, hasKMod2 := true, hasEnd := false,
            hasIter0 := true, hasIter1 := false, nMod4 := P.N % 4, kMod2 := k % 2, b0Mod4 := (k * P.N) % 4,
            tidZero := (gi == 0) }
        have hm1 := List.all_eq_true.mp hmidChk (decide (P.N = 1)) (by cases decide (P.N = 1) <;> decide)
        have hm2 := List.all_eq_true.mp hm1 (P.N % 4) (by have : P.N % 4 < 4 := Nat.mod_lt _ (by omega); revert this; generalize P.N % 4 = r; intro hr; interval_cases r <;> decide)
        have hnotN4 : ¬(decide (P.N = 1) = true ∧ (P.N % 4 != 1) = true) := by intro ⟨a, b⟩; rw [decide_eq_true_eq] at a; simp [a] at b
        simp only [Bool.and_eq_true, hnotN4, ↓reduceIte] at hm2
        have hm3 := List.all_eq_true.mp hm2 (k % 2) (by have : k % 2 < 2 := Nat.mod_lt _ (by omega); revert this; generalize k % 2 = r; intro hr; interval_cases r <;> decide)
        have hm4 := List.all_eq_true.mp hm3 ((k * P.N) % 4) (by have : (k * P.N) % 4 < 4 := Nat.mod_lt _ (by omega); revert this; generalize (k * P.N) % 4 = r; intro hr; interval_cases r <;> decide)
        have hnotB0 : ¬(((k * P.N) % 4 % 2 != k % 2 * (P.N % 4) % 2) = true) := by
          intro hne
          have hmod : (k * P.N) % 4 % 2 = (k % 2 * (P.N % 4)) % 2 := by
            have h1 : (k * P.N) % 4 % 2 = (k * P.N) % 2 := Nat.mod_mod_of_dvd _ (by decide)
            have h2 : (P.N % 4) % 2 = P.N % 2 := Nat.mod_mod_of_dvd _ (by decide)
            have h3 : (k % 2) % 2 = k % 2 := Nat.mod_mod _ _
            rw [h1, Nat.mul_mod, ← h2]
            conv_rhs => rw [Nat.mul_mod, h3]
          simp [hmod] at hne
        simp only [hnotB0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm4
        have hcM : ACtxMatches P k 0 tid ctxM :=
          { hisT0 := hT0f.symm, hisN1 := rfl, hnMod2 := by dsimp [ctxM]; omega, hnMod4 := fun _ => by dsimp [ctxM]; omega,
            hkMod2 := fun _ => by dsimp [ctxM]; omega, hb0Mod4 := by dsimp [ctxM]; omega, hmMod4 := rfl,
            hbEndMod4 := fun h => by simp [ctxM] at h, htMod2 := fun h => by simp [ctxM] at h,
            htidZero := fun h => ht0 (by simpa [ctxM] using h), hk_lt := hklt, hm_le := Nat.zero_le _ }
        have heM : EnvMatches P k 0 tid ctxM (iterListEnv env [(0, k)]) (evalCarried summary.carriedFolds (iterListEnv env [(0, k)]) M₀) true :=
          envMatches_of_base (baseEnv_iterListEnv hb [(0, k)]) htid
            (fun _ => by simp [iterListEnv, List.lookup]) (fun h => by simp [ctxM] at h) rfl rfl hklt
        have hHead : evalItemsExt summary.carriedFolds true env M₀ [(0, k)] head =
            (stripR3 (headR gi P.N k), if gi = 0 then (copyHeadR P.N k).map stripR else []) := by
          rw [checkOpsMatch_sound hcM heM hm4.1.1.1, eval_tplHead_eq hgi hcM rfl rfl rfl]
        have hTail : evalItemsExt summary.carriedFolds true env M₀ [(0, k)] tail =
            (stripR3 (tailR gi P.N k), []) := by
          rw [checkOpsMatch_sound hcM heM hm4.2, eval_tplTail_eq hgi hcM rfl rfl]
        have hInner : evalItemsExt summary.carriedFolds true env M₀ [(0, k)] [.loop 1 site1 lb1 grd1 trp1 hint1 inner] =
            (stripR3 ((List.range (P.N - 1)).flatMap (innerR gi P.N k)),
             if gi = 0 then ((List.range (P.N - 1)).flatMap (copyInnerR P.N k)).map stripR else []) := by
          obtain ⟨zg1, hzg1, hsg1⟩ := evalIntExt_of_evalA hcM heM hm4.1.1.2
          simp only [AVal.Satisfies] at hsg1
          by_cases hN1 : P.N = 1
          · have hzg1_eq : zg1 = 0 := by simp [hN1] at hsg1; exact hsg1
            simp [evalItemsExt, hzg1, hzg1_eq, hN1, stripR3]
          · have hN1f : decide (P.N = 1) = false := decide_eq_false hN1
            have hzg1_eq : zg1 = 1 := by simp [hN1] at hsg1; exact hsg1
            have htrp1A : evalAC ctxM trp1 = some (mkLin ctxM 0 1 0 0 0 0 (-1)) := by
              rcases hm4.1.2 with h | h
              · rw [hN1f] at h; cases h
              · exact h
            obtain ⟨zt1, hzt1, hst1⟩ := evalIntExt_of_evalA hcM heM htrp1A
            have hzt1_eq : zt1 = ((P.N - 1 : Nat) : ℤ) := by
              have h1 := AVal.satisfies_eq_evalZ (mkLin_isExact ctxM 0 1 0 0 0 0 (-1)) hst1
              rw [mkLin_evalZ hcM] at h1; have := P.hN_pos; omega
            have hInnM : ∀ m < P.N - 1,
                evalItemsExt summary.carriedFolds true env M₀ [(1, m), (0, k)] inner =
                  (stripR3 (innerR gi P.N k m), if gi = 0 then (copyInnerR P.N k m).map stripR else []) := by
              intro m hm
              set ctxI : ACtx :=
                { isT0 := false, isN1 := false, hasNMod4 := false, hasKMod2 := false, hasEnd := false,
                  hasIter0 := true, hasIter1 := true, nMod4 := P.N % 2, b0Mod4 := (k * P.N) % 4,
                  mMod4 := m % 4, tidZero := (gi == 0) }
              have hi1 := List.all_eq_true.mp hinnChk (P.N % 2) (by have : P.N % 2 < 2 := Nat.mod_lt _ (by omega); revert this; generalize P.N % 2 = r; intro hr; interval_cases r <;> decide)
              have hi2 := List.all_eq_true.mp hi1 ((k * P.N) % 4) (by have : (k * P.N) % 4 < 4 := Nat.mod_lt _ (by omega); revert this; generalize (k * P.N) % 4 = r; intro hr; interval_cases r <;> decide)
              have hnotEv : ¬(P.N % 2 = 0 ∧ ((k * P.N) % 4 % 2 != 0) = true) := by
                intro ⟨a, b⟩
                have : (k * P.N) % 4 % 2 = 0 := by rw [show (k * P.N) % 4 % 2 = (k * P.N) % 2 by omega, Nat.mul_mod, a]; simp
                simp [this] at b
              simp only [Bool.and_eq_true, beq_iff_eq, hnotEv, ↓reduceIte] at hi2
              have hi3 := List.all_eq_true.mp hi2 (m % 4) (by have : m % 4 < 4 := Nat.mod_lt _ (by omega); revert this; generalize m % 4 = r; intro hr; interval_cases r <;> decide)
              have hcI : ACtxMatches P k m tid ctxI :=
                { hisT0 := hT0f.symm, hisN1 := hN1f.symm, hnMod2 := by dsimp [ctxI]; omega,
                  hnMod4 := fun h => by simp [ctxI] at h, hkMod2 := fun h => by simp [ctxI] at h,
                  hb0Mod4 := by dsimp [ctxI]; omega, hmMod4 := by dsimp [ctxI]; omega,
                  hbEndMod4 := fun h => by simp [ctxI] at h, htMod2 := fun h => by simp [ctxI] at h,
                  htidZero := fun h => ht0 (by simpa [ctxI] using h), hk_lt := hklt, hm_le := by omega }
              have heI : EnvMatches P k m tid ctxI (iterListEnv env [(1, m), (0, k)])
                  (evalCarried summary.carriedFolds (iterListEnv env [(1, m), (0, k)]) M₀) true :=
                envMatches_of_base (baseEnv_iterListEnv hb [(1, m), (0, k)]) htid
                  (fun _ => by simp [iterListEnv, List.lookup]) (fun _ => by simp [iterListEnv, List.lookup]) rfl rfl hklt
              rw [checkOpsMatch_sound hcI heI hi3, eval_tplInner_eq hgi hcI rfl rfl]
            simp only [evalItemsExt, hzg1, hzg1_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              hzt1, hzt1_eq, Option.getD_some, Int.toNat_natCast, List.append_nil,
              foldl_append_pairs]
            refine Prod.ext ?_ ?_
            · rw [show stripR3 ((List.range (P.N - 1)).flatMap (innerR gi P.N k)) =
                  (List.range (P.N - 1)).flatMap (fun m => stripR3 (innerR gi P.N k m)) by simp [stripR3, List.map_flatMap]]
              exact List.flatMap_congr fun m hm => by rw [List.mem_range] at hm; simp [hInnM m hm]
            · by_cases hgi0 : gi = 0
              · subst hgi0
                rw [show ((List.range (P.N - 1)).flatMap (copyInnerR P.N k)).map stripR =
                    (List.range (P.N - 1)).flatMap (fun m => (copyInnerR P.N k m).map stripR) by simp [List.map_flatMap]]
                exact List.flatMap_congr fun m hm => by rw [List.mem_range] at hm; simp [hInnM m hm]
              · simp only [hgi0, ↓reduceIte]
                exact List.flatMap_eq_nil_iff.mpr fun m hm => by rw [List.mem_range] at hm; simp [hInnM m hm, hgi0]
        rw [hbEq, evalItemsExt_append, evalItemsExt_append, hHead, hInner, hTail]
        simp only [stripR3_append, List.append_nil]
        refine Prod.ext rfl ?_
        by_cases hgi0 : gi = 0
        · subst hgi0
          simp only [↓reduceIte, Fwd2D.copyThreadsTile, copyHeadR, copyInnerR, List.map_append]
          congr 1
        · simp [hgi0]
      simp only [evalItemsExt, hzg0, hzg0_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        hzt0, hzt0_eq, Option.getD_some, Int.toNat_natCast, List.append_nil, foldl_append_pairs]
      refine Prod.ext ?_ ?_
      · rw [show stripR3 ((List.range P.T).flatMap (fun k => headR gi P.N k ++ (List.range (P.N - 1)).flatMap (innerR gi P.N k) ++ tailR gi P.N k)) =
            (List.range P.T).flatMap (fun k => stripR3 (headR gi P.N k ++ (List.range (P.N - 1)).flatMap (innerR gi P.N k) ++ tailR gi P.N k)) by simp [stripR3, List.map_flatMap]]
        exact List.flatMap_congr fun k hk => by rw [List.mem_range] at hk; simp [hBodyK k hk]
      · by_cases hgi0 : gi = 0
        · subst hgi0
          rw [show ((List.range P.T).flatMap (Fwd2D.copyThreadsTile P.N)).map stripR =
              (List.range P.T).flatMap (fun k => (Fwd2D.copyThreadsTile P.N k).map stripR) by simp [List.map_flatMap]]
          exact List.flatMap_congr fun k hk => by rw [List.mem_range] at hk; simp [hBodyK k hk]
        · simp only [hgi0, ↓reduceIte]
          exact List.flatMap_eq_nil_iff.mpr fun k hk => by rw [List.mem_range] at hk; simp [hBodyK k hk, hgi0]
  rw [hgEq, evalItemsExt_append, evalItemsExt_append, hPre, hOuter, hPost, progOfGi_eq_parts hgi]
  simp [stripR3_append]

theorem eval_ctaThread_eq {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hchkAll : ∀ gi < 9, checkGroupIdx gi = true)
    (hbAll : ∀ t < 384, BaseEnv P (cutThreadEnv cuts L cid t))
    (htidAll : ∀ t < 384, cutThreadEnv cuts L cid t .tid = some (.int (t : ℤ)))
    {t : Nat} (ht : t < 384) :
    evalCtaThread summary L cid M₀ cuts t =
      ((stripR (Fwd2D.ctaThreadProg P.T P.N t), []),
       if t = 0 then ((List.range P.T).flatMap (Fwd2D.copyThreadsTile P.N)).map stripR else []) := by
  have hgf := thm_groups_find
  simp only [Bool.and_eq_true, beq_iff_eq] at hgf
  have hlen : summary.groups.length = 9 := hgf.1
  have hfi : summary.groups.findIdx? (fun g => g.threads.contains t) = some (groupIdxOfTid t) := by
    have := List.all_eq_true.mp hgf.2 t (List.mem_range.mpr ht)
    simpa [beq_iff_eq] using this
  have hgiLt : groupIdxOfTid t < 9 := by unfold groupIdxOfTid; split_ifs <;> omega
  have hget : ∃ g, summary.groups[groupIdxOfTid t]? = some g := by
    have hlt : groupIdxOfTid t < summary.groups.length := by omega
    exact ⟨summary.groups[groupIdxOfTid t], List.getElem?_eq_getElem hlt⟩
  obtain ⟨g, hg⟩ := hget
  have hfind : summary.groups.find? (fun g => g.threads.contains t) = some g := by
    rw [find?_of_findIdx? hfi, hg]
  have hgi0_iff : groupIdxOfTid t = 0 ↔ t = 0 := by
    unfold groupIdxOfTid
    by_cases h0 : t = 0
    · subst h0; simp
    · have hb : (t == 0) = false := beq_false_of_ne h0
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [h0]
  have hev := eval_group_eq (M₀ := M₀) hgiLt hg (hchkAll _ hgiLt) (hbAll t ht) (htidAll t ht) (fun h => hgi0_iff.mp h)
  have hnoSym : ∀ x ∈ stripR3 (progOfGi (groupIdxOfTid t) P.T P.N), x.2.2 = false := by
    intro x hx; simp only [stripR3, List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  have hdynF : summary.dynamicCopyWg = false := rfl
  have hextT : summary.usesExtEval = true := rfl
  have hredT : summary.hasIntReduce = true := rfl
  unfold evalCtaThread
  simp only [hdynF, Bool.false_eq_true, ↓reduceIte, hfind, hextT, hredT]
  rw [hev, numberRawActs_noSym _ hnoSym, stripR_of_stripR3, progOfGi_groupIdxOfTid]
  simp [hgi0_iff]

theorem eval_threads_eq {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hchkAll : ∀ gi < 9, checkGroupIdx gi = true)
    (hbAll : ∀ t < 384, BaseEnv P (cutThreadEnv cuts L cid t))
    (htidAll : ∀ t < 384, cutThreadEnv cuts L cid t .tid = some (.int (t : ℤ))) :
    summary.allEvaluatedThreads L cid M₀ cuts = (Fwd2D.allThreadsR P.T P.N).map stripR ∧
    (evalCtaThread summary L cid M₀ cuts 0).1.2 = [] := by
  have h0 := eval_ctaThread_eq (M₀ := M₀) hchkAll hbAll htidAll (t := 0) (by omega)
  refine ⟨?_, by rw [h0]⟩
  have hntid : summary.ntid = 384 := rfl
  unfold allEvaluatedThreads Fwd2D.allThreadsR
  rw [hntid]
  have hcta : ((List.range 384).map (evalCtaThread summary L cid M₀ cuts)).map (·.1.1) =
      ((List.range 384).map (Fwd2D.ctaThreadProg P.T P.N)).map stripR := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro t ht; rw [List.mem_range] at ht
    simp [eval_ctaThread_eq hchkAll hbAll htidAll ht]
  have hcopy : ((List.range 384).map (evalCtaThread summary L cid M₀ cuts)).flatMap (·.2) =
      ((List.range P.T).flatMap (Fwd2D.copyThreadsTile P.N)).map stripR := by
    rw [List.flatMap_map]
    have hcongr : (List.range 384).flatMap (fun t => (evalCtaThread summary L cid M₀ cuts t).2) =
        (List.range 384).flatMap (fun t => if t = 0 then ((List.range P.T).flatMap (Fwd2D.copyThreadsTile P.N)).map stripR else []) :=
      List.flatMap_congr fun t ht => by rw [List.mem_range] at ht; simp [eval_ctaThread_eq hchkAll hbAll htidAll ht]
    rw [hcongr]
    have h384 : List.range 384 = 0 :: (List.range 383).map (· + 1) := by
      simpa using (List.range_succ_eq_map (n := 383))
    rw [h384, List.flatMap_cons]
    simp [List.flatMap_map]
  dsimp only
  rw [hcta, hcopy, ← List.map_append]
  apply Array.ext
  · simp
  · intro i h1 h2; simp

/-! ### 4.6 Dynamic Object Contributions, `need`/`phases` Match, and 6-Condition Theorem -/

private theorem hasContribTo_map_stripR_iff (ths : Array (List Fwd2D.RAct)) (o : Nat) :
    hasContribTo (ths.map stripR) o = true ↔
      ∃ th ∈ ths.toList, ∃ r ∈ th, ∃ amt, r.1 = .contrib o amt := by
  unfold hasContribTo
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hacts⟩
    rw [Array.size_map] at hi
    rw [Array.getElem_map] at hacts
    obtain ⟨p, hp, hok⟩ := List.any_eq_true.mp hacts
    simp only [stripR, List.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    cases ha : r.1 with
    | contrib o' amt =>
      rw [ha] at hok; simp only [beq_iff_eq] at hok; subst hok
      exact ⟨ths[i], Array.getElem_mem_toList hi, r, hr, amt, ha⟩
    | waitParity _ _ => rw [ha] at hok; cases hok
    | waitRound _ => rw [ha] at hok; cases hok
  · rintro ⟨th, hth, r, hr, amt, hact⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hth
    refine ⟨i, by simpa using hi, ?_⟩
    rw [Array.getElem_map, List.any_eq_true]
    refine ⟨(r.1, r.2.1), ?_, by simp [hact]⟩
    simp only [stripR, List.mem_map]; exact ⟨r, hr, rfl⟩

private theorem mem_contrib_mod5_ne {o : Nat} (h2 : o % 5 = 2 ∨ o % 5 = 3) :
    o ≠ Fwd2D.oBar0 ∧ o ≠ Fwd2D.oBar1 ∧ o ≠ Fwd2D.oBar2 ∧ o ≠ Fwd2D.oBar8 ∧
    o ≠ Fwd2D.oBar9 ∧ o ≠ Fwd2D.oBar10 ∧ o ≠ Fwd2D.oQFull ∧ o ≠ Fwd2D.oBarO ∧
    (∀ s, o ≠ Fwd2D.oKFull s ∧ o ≠ Fwd2D.oKEmpty s ∧ o ≠ Fwd2D.oVFull s ∧
          o ≠ Fwd2D.oVEmpty s ∧ o ≠ Fwd2D.oVtFull s ∧ o ≠ Fwd2D.oVtEmpty s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun s => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (simp [Fwd2D.oBar0, Fwd2D.oBar1, Fwd2D.oBar2, Fwd2D.oBar8, Fwd2D.oBar9, Fwd2D.oBar10,
      Fwd2D.oQFull, Fwd2D.oBarO, Fwd2D.oKFull, Fwd2D.oKEmpty, Fwd2D.oVFull, Fwd2D.oVEmpty,
      Fwd2D.oVtFull, Fwd2D.oVtEmpty]; omega)

private theorem hasContribTo_of_phases_pos {T N o : Nat}
    (hExact : (Fwd2D.fwd2DModel T N).Exact (Fwd2D.fwd2DPlan T N))
    (hpos : 0 < Fwd2D.fwd2DPhases T N o) :
    hasContribTo ((Fwd2D.allThreadsR T N).map stripR) o = true := by
  have hsum := hExact.sum o 0 hpos
  simp only [Nat.cast_zero] at hsum
  have hnp := hExact.need_pos o 0
  have hne : ((Fwd2D.fwd2DModel T N).events.filter
      (fun e => (Fwd2D.fwd2DModel T N).contribObj? e = some o ∧ (Fwd2D.fwd2DPlan T N).num e = 0)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum; omega
  obtain ⟨⟨t, i⟩, he⟩ := hne
  have hc := (Finset.mem_filter.mp he).2.1
  rw [hasContribTo_map_stripR_iff]
  rcases SyncModel.contribObj?_eq.mp hc with ⟨amt, hact⟩
  simp only [SyncModel.actAt, SyncModel.act, Fwd2D.fwd2DModel, List.getElem?_map] at hact
  cases hgi : ((Fwd2D.allThreadsR T N)[t.1]'t.2)[i]? with
  | none => rw [hgi] at hact; cases hact
  | some r =>
    rw [hgi] at hact; simp only [Option.map_some, Option.some.injEq] at hact
    exact ⟨(Fwd2D.allThreadsR T N)[t.1]'t.2, Array.getElem_mem_toList t.2, r, List.mem_of_getElem? hgi, amt, hact⟩

private theorem hasContribTo_copy_imp_phases_pos {T N o : Nat}
    (hExact : (Fwd2D.fwd2DModel T N).Exact (Fwd2D.fwd2DPlan T N))
    (hmod : o % 5 = 2)
    (hhc : hasContribTo ((Fwd2D.allThreadsR T N).map stripR) o = true) :
    0 < Fwd2D.fwd2DPhases T N o := by
  by_contra h0
  have hph0 : (Fwd2D.fwd2DPlan T N).phases o = 0 := by dsimp [Fwd2D.fwd2DPlan]; omega
  rw [hasContribTo_map_stripR_iff] at hhc
  obtain ⟨th, hth, r, hr, amt, hact⟩ := hhc
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hth
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  let e : SyncEv (Fwd2D.allThreadsR T N).size := (⟨t, by simpa using ht⟩, i)
  have heMem : e ∈ (Fwd2D.fwd2DModel T N).events := by
    simp only [SyncModel.events, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    exact ⟨e.1, i, by simpa [Fwd2D.fwd2DModel] using hi, rfl⟩
  have hco : (Fwd2D.fwd2DModel T N).contribObj? e = some o := by
    have hget : ((Fwd2D.allThreadsR T N)[t]'(by simpa using ht))[i]? = some (((Fwd2D.allThreadsR T N)[t]'(by simpa using ht))[i]'(by simpa using hi)) :=
      List.getElem?_eq_getElem (by simpa using hi)
    have hact' : (((Fwd2D.allThreadsR T N)[t]'(by simpa using ht))[i]'(by simpa using hi)).1 = .contrib o amt := hact
    simp [SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, Fwd2D.fwd2DModel, e, hget, hact']
  have ⟨hamt, hge, hle⟩ := hExact.contrib o e hco
  have hnum0 : (Fwd2D.fwd2DPlan T N).num e = 0 := by rw [hph0] at hle; omega
  have hrest := hExact.rest o
  rw [hph0] at hrest
  simp only [Nat.cast_zero] at hrest
  have hneed1 : (Fwd2D.fwd2DModel T N).need o 0 = 1 := by
    have hne := mem_contrib_mod5_ne (Or.inl hmod)
    unfold Fwd2D.fwd2DModel Fwd2D.fwd2DNeed
    simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1,
      (hne.2.2.2.2.2.2.2.2 0).1, (hne.2.2.2.2.2.2.2.2 1).1,
      (hne.2.2.2.2.2.2.2.2 0).2.1, (hne.2.2.2.2.2.2.2.2 1).2.1,
      (hne.2.2.2.2.2.2.2.2 0).2.2.1, (hne.2.2.2.2.2.2.2.2 1).2.2.1,
      (hne.2.2.2.2.2.2.2.2 0).2.2.2.1, (hne.2.2.2.2.2.2.2.2 1).2.2.2.1,
      (hne.2.2.2.2.2.2.2.2 0).2.2.2.2.1, (hne.2.2.2.2.2.2.2.2 1).2.2.2.2.1,
      (hne.2.2.2.2.2.2.2.2 0).2.2.2.2.2, (hne.2.2.2.2.2.2.2.2 1).2.2.2.2.2, hmod]
  rw [hneed1] at hrest
  have hgeSum : (Fwd2D.fwd2DModel T N).amount e ≤
      ∑ x ∈ (Fwd2D.fwd2DModel T N).events.filter
        (fun x => (Fwd2D.fwd2DModel T N).contribObj? x = some o ∧ (Fwd2D.fwd2DPlan T N).num x = 0),
        (Fwd2D.fwd2DModel T N).amount x :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨heMem, hco, hnum0⟩)
  omega

private theorem mem_headR_wg {gi N k o amt : Nat} {r : Fwd2D.RAct}
    (hmod : o % 5 = 3) (hr : r ∈ headR gi N k) (hact : r.1 = .contrib o amt) :
    o = Fwd2D.oWg 1 (2 * (k * N)) ∨ o = Fwd2D.oWg 2 (2 * (k * N)) := by
  have hne := mem_contrib_mod5_ne (Or.inr hmod)
  have hneCp : ∀ s, o ≠ Fwd2D.oCopy s := fun s => by simp [Fwd2D.oCopy]; omega
  unfold headR at hr
  by_cases h0 : (gi == 0) = true
  · simp only [h0, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl)) <;> simp [hact] at *
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.1
    · exact absurd hact.1.symm (hneCp _)
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).1
    · exact absurd hact.1.symm (hneCp _)
    · exact absurd hact.1.symm hne.2.2.2.1
    · exact absurd hact.1.symm hne.2.2.2.2.2.2.1
    · exact absurd hact.1.symm (hneCp _)
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h1 : (gi == 1) = true
  · simp only [h1, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl <;> simp [hact] at *
    exact absurd hact.1.symm hne.2.2.2.1
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h2 : (gi == 2) = true
  · simp only [h2, ↓reduceIte, Fwd2D.actWaitP, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; simp at hact
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h3 : (gi == 3) = true
  · simp only [h3, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [hact] at *
    · exact Or.inl hact.1.symm
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.1
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h4 : (gi == 4) = true
  · simp only [h4, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [hact] at *
    exact Or.inl hact.1.symm
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h5 : (gi == 5) = true
  · simp only [h5, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [hact] at *
    · exact Or.inr hact.1.symm
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.1
  · simp only [h5, Bool.false_eq_true, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [hact] at *
    exact Or.inr hact.1.symm

private theorem mem_innerR_wg {gi N k m o amt : Nat} {r : Fwd2D.RAct}
    (hmod : o % 5 = 3) (hr : r ∈ innerR gi N k m) (hact : r.1 = .contrib o amt) :
    o = Fwd2D.oWg 1 (2 * (k * N + m) + 1) ∨ o = Fwd2D.oWg 1 (2 * (k * N + m) + 2) ∨
    o = Fwd2D.oWg 2 (2 * (k * N + m) + 1) ∨ o = Fwd2D.oWg 2 (2 * (k * N + m) + 2) := by
  have hne := mem_contrib_mod5_ne (Or.inr hmod)
  have hneCp : ∀ s, o ≠ Fwd2D.oCopy s := fun s => by simp [Fwd2D.oCopy]; omega
  unfold innerR at hr
  by_cases h0 : (gi == 0) = true
  · simp only [h0, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | rfl) <;> simp [hact] at *
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.1
    · exact absurd hact.1.symm (hneCp _)
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).1
    · exact absurd hact.1.symm (hneCp _)
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.2.1
    · exact absurd hact.1.symm hne.2.2.1
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.1
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h12 : (gi == 1 || gi == 2) = true
  · simp only [h12, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | (rfl | rfl) <;> simp [hact] at *
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.2.1
    · exact absurd hact.1.symm hne.2.2.1
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h3 : (gi == 3) = true
  · simp only [h3, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | (rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) <;> simp [hact] at *
    · exact absurd hact.1.symm hne.2.2.2.2.1
    · exact Or.inl hact.1.symm
    · exact Or.inr (Or.inl hact.1.symm)
    · exact absurd hact.1.symm hne.2.2.2.2.2.1
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.1
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.2.2
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h4 : (gi == 4) = true
  · simp only [h4, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | (rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) <;> simp [hact] at *
    · exact absurd hact.1.symm hne.2.2.2.2.1
    · exact Or.inl hact.1.symm
    · exact Or.inr (Or.inl hact.1.symm)
    · exact absurd hact.1.symm hne.2.2.2.2.2.1
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.2.2
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h5 : (gi == 5) = true
  · simp only [h5, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) <;> simp [hact] at *
    · exact absurd hact.1.symm hne.2.2.2.2.2.1
    · exact Or.inr (Or.inr (Or.inl hact.1.symm))
    · exact Or.inr (Or.inr (Or.inr hact.1.symm))
    · exact absurd hact.1.symm hne.2.2.2.2.1
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.1
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.2.2
  · simp only [h5, Bool.false_eq_true, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)) <;> simp [hact] at *
    · exact absurd hact.1.symm hne.2.2.2.2.2.1
    · exact Or.inr (Or.inr (Or.inl hact.1.symm))
    · exact Or.inr (Or.inr (Or.inr hact.1.symm))
    · exact absurd hact.1.symm hne.2.2.2.2.1
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.2.2

private theorem mem_tailR_wg {gi N k o amt : Nat} {r : Fwd2D.RAct}
    (hmod : o % 5 = 3) (hr : r ∈ tailR gi N k) (hact : r.1 = .contrib o amt) :
    o = Fwd2D.oWg 1 (2 * (k * N + (N - 1)) + 1) ∨ o = Fwd2D.oWg 2 (2 * (k * N + (N - 1)) + 1) := by
  have hne := mem_contrib_mod5_ne (Or.inr hmod)
  unfold tailR at hr
  by_cases h0 : (gi == 0) = true
  · simp only [h0, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (((rfl | rfl | rfl) | (rfl | rfl)) | rfl) <;> simp [hact] at *
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.2.1
    · exact absurd hact.1.symm hne.2.2.1
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.1
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h12 : (gi == 1 || gi == 2) = true
  · simp only [h12, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | (rfl | rfl) <;> simp [hact] at *
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.2.1
    · exact absurd hact.1.symm hne.2.2.1
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h34 : (gi == 3 || gi == 4) = true
  · simp only [h34, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | rfl) <;> simp [hact] at *
    · exact absurd hact.1.symm hne.2.2.2.1
    · exact Or.inl hact.1.symm
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.2.2
    · exact absurd hact.1.symm hne.2.1
    · exact absurd hact.1.symm hne.2.1
  simp only [h34, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h56 : (gi == 5 || gi == 6) = true
  · simp only [h56, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | rfl) <;> simp [hact] at *
    · exact absurd hact.1.symm hne.2.2.2.1
    · exact Or.inr hact.1.symm
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.2.2
    · exact absurd hact.1.symm hne.2.1
    · exact absurd hact.1.symm hne.2.1
  simp only [h56, Bool.false_eq_true, ↓reduceIte] at hr
  by_cases h7 : (gi == 7) = true
  · simp only [h7, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (((((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | rfl) | (rfl | rfl)) | rfl) <;> simp [hact] at *
    · exact absurd hact.1.symm hne.2.2.2.1
    · exact Or.inr hact.1.symm
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.2.2
    · exact absurd hact.1.symm hne.2.1
    · exact absurd hact.1.symm hne.2.1
    · exact absurd hact.1.symm hne.2.1
    · exact absurd hact.1.symm hne.2.2.2.2.2.2.2.1
  · simp only [h7, Bool.false_eq_true, ↓reduceIte, Fwd2D.actWaitP, Fwd2D.actContrib, Fwd2D.actBarSync, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | rfl) | (rfl | rfl)) <;> simp [hact] at *
    · exact absurd hact.1.symm hne.2.2.2.1
    · exact Or.inr hact.1.symm
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.2.2.2
    · exact absurd hact.1.symm hne.2.1
    · exact absurd hact.1.symm hne.2.1
    · exact absurd hact.1.symm hne.2.1

private theorem hasContribTo_wg_imp_phases_pos {T N o : Nat} (hN : 1 ≤ N) (hmod : o % 5 = 3)
    (hhc : hasContribTo ((Fwd2D.allThreadsR T N).map stripR) o = true) :
    ∃ idx < 2 * (T * N), o = Fwd2D.oWg 1 idx ∨ o = Fwd2D.oWg 2 idx := by
  have hne := mem_contrib_mod5_ne (Or.inr hmod)
  rw [hasContribTo_map_stripR_iff] at hhc
  obtain ⟨th, hth, r, hr, amt, hact⟩ := hhc
  simp only [Fwd2D.allThreadsR, List.toList_toArray, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hth
  rcases hth with ⟨t, _, rfl⟩ | ⟨k, hk, hct⟩
  · have hgiLt : groupIdxOfTid t < 9 := by unfold groupIdxOfTid; split_ifs <;> omega
    rw [← progOfGi_groupIdxOfTid, progOfGi_eq_parts hgiLt] at hr
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hr
    rcases hr with (hpre | ⟨k, hk, (hhead | ⟨m, hm, hinner⟩) | htail⟩) | hpost
    · unfold preR at hpre
      split_ifs at hpre <;>
        simp only [Fwd2D.actBarSync, Fwd2D.actContrib, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpre
      · rcases hpre with (rfl | rfl) | (rfl | rfl) <;> simp [hact] at *
        · exact absurd hact.1.symm hne.1
        · exact absurd hact.1.symm hne.2.2.2.1
        · exact absurd hact.1.symm hne.2.2.2.2.1
      · rcases hpre with (rfl | rfl) | rfl <;> simp [hact] at *
        · exact absurd hact.1.symm hne.1
        · exact absurd hact.1.symm hne.2.2.2.1
      · rcases hpre with rfl | rfl <;> simp [hact] at *
        exact absurd hact.1.symm hne.1
    · have hlt : 2 * (k * N) < 2 * (T * N) := by
        have : k * N + N ≤ T * N := by have := Nat.mul_le_mul_right N (show k + 1 ≤ T by omega); linarith
        omega
      exact ⟨2 * (k * N), hlt, mem_headR_wg hmod hhead hact⟩
    · have hlt1 : 2 * (k * N + m) + 1 < 2 * (T * N) := by
        have : k * N + N ≤ T * N := by have := Nat.mul_le_mul_right N (show k + 1 ≤ T by omega); linarith
        omega
      have hlt2 : 2 * (k * N + m) + 2 < 2 * (T * N) := by
        have : k * N + N ≤ T * N := by have := Nat.mul_le_mul_right N (show k + 1 ≤ T by omega); linarith
        omega
      rcases mem_innerR_wg hmod hinner hact with h | h | h | h
      · exact ⟨_, hlt1, Or.inl h⟩
      · exact ⟨_, hlt2, Or.inl h⟩
      · exact ⟨_, hlt1, Or.inr h⟩
      · exact ⟨_, hlt2, Or.inr h⟩
    · have hlt : 2 * (k * N + (N - 1)) + 1 < 2 * (T * N) := by
        have : k * N + N ≤ T * N := by have := Nat.mul_le_mul_right N (show k + 1 ≤ T by omega); linarith
        omega
      exact ⟨_, hlt, mem_tailR_wg hmod htail hact⟩
    · unfold postR at hpost
      split_ifs at hpost <;>
        simp only [Fwd2D.actWaitP, List.mem_cons, List.not_mem_nil, or_false] at hpost
      · rcases hpost with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hact
      · subst hpost; simp at hact
  · simp only [Fwd2D.copyThreadsTile, Fwd2D.actWaitP, Fwd2D.actContrib,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hct
    rcases hct with (rfl | rfl | rfl) | ⟨m, _, rfl | rfl⟩ <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp [hact] at *)
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.1
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).1
    · exact absurd hact.1.symm hne.2.2.2.2.2.2.1
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).2.2.1
    · exact absurd hact.1.symm (hne.2.2.2.2.2.2.2.2 _).1

private theorem expObjPhases_evalZ_eq {P : FwdParams} {ctx : ACtx} {o : Nat}
    (hc : ACtxMatches P 0 0 0 ctx) (hend : ctx.hasEnd = true) (ho : o ∈ staticObjIds) :
    ((expObjPhases ctx o).evalZ P 0 0).toNat = Fwd2D.fwd2DPhases P.T P.N o ∧
    (expObjPhases ctx o).isExact = true := by
  have hT0 : ctx.isT0 = decide (P.T = 0) := hc.hisT0
  have hN1 : ctx.isN1 = decide (P.N = 1) := hc.hisN1
  simp only [staticObjIds, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold expObjPhases Fwd2D.fwd2DPhases Fwd2D.stagePhases
    simp only [Fwd2D.oBar0, Fwd2D.oBar1, Fwd2D.oBar2, Fwd2D.oBar8, Fwd2D.oBar9, Fwd2D.oBar10,
      Fwd2D.oQFull, Fwd2D.oBarO, Fwd2D.oKFull, Fwd2D.oKEmpty, Fwd2D.oVFull, Fwd2D.oVEmpty,
      Fwd2D.oVtFull, Fwd2D.oVtEmpty, beq_self_eq_true, Nat.reduceBEq, Nat.reduceMul, Nat.reduceAdd,
      Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
    first
    | exact ⟨rfl, rfl⟩
    | (by_cases hT : P.T = 0
       · have htT : ctx.isT0 = true := by rw [hT0, hT]; rfl
         simp [htT, hT, AVal.evalZ, AVal.isExact]
       · have htF : ctx.isT0 = false := by rw [hT0]; exact decide_eq_false hT
         simp only [htF, Bool.false_eq_true, ↓reduceIte]
         first
         | exact ⟨by rw [mkLin_evalZ hc]; omega, mkLin_isExact _ _ _ _ _ _ _ _⟩
         | exact ⟨by rw [mkHalf_evalZ hc _ _ _ _ _ _ (Or.inr hend)]; omega, mkHalf_isExact _ _ _ _ _ _ _⟩
         | (by_cases hN : P.N = 1
            · have hnT : ctx.isN1 = true := by rw [hN1, hN]; rfl
              simp [hnT, hN, AVal.evalZ, AVal.isExact]
            · have hnF : ctx.isN1 = false := by rw [hN1]; exact decide_eq_false hN
              simp only [hnF, Bool.false_eq_true, ↓reduceIte]
              have hTN : P.T * (P.N - 1) + P.T = P.T * P.N := by
                have := P.hN_pos
                calc P.T * (P.N - 1) + P.T = P.T * (P.N - 1 + 1) := by ring
                  _ = P.T * P.N := by rw [show P.N - 1 + 1 = P.N by omega]
              exact ⟨by rw [mkLin_evalZ hc]; omega, mkLin_isExact _ _ _ _ _ _ _ _⟩))

theorem dlf_conditions_of_params {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hchkAll : ∀ gi < 9, checkGroupIdx gi = true)
    (hbAll : ∀ t < 384, BaseEnv P (cutThreadEnv cuts L cid t))
    (htidAll : ∀ t < 384, cutThreadEnv cuts L cid t .tid = some (.int (t : ℤ))) :
    let M := summary.syncModel L cid M₀ cuts
    let Pl := summary.syncPlan L cid M₀ cuts
    M.Exact Pl ∧ M.Enough Pl ∧ M.NoEarlyArrival Pl ∧ M.NoLapping Pl ∧ M.NoCircularWait Pl ∧ M.WellNumberedHB Pl := by
  obtain ⟨hths, hnoSym0⟩ := eval_threads_eq (M₀ := M₀) hchkAll hbAll htidAll
  have hT : summary.numSyncThreads L cid M₀ cuts = (Fwd2D.allThreadsR P.T P.N).size := by
    simp [numSyncThreads, hths]
  have hdynF : summary.dynamicCopyWg = false := rfl
  have hextT : summary.usesExtEval = true := rfl
  have hredT : summary.hasIntReduce = true := rfl
  have hhasDyn : summary.hasDynamicObjects = true := rfl
  have hobjChk := thm_objects
  unfold checkAllObjects at hobjChk
  simp only [Bool.and_eq_true, beq_iff_eq] at hobjChk
  obtain ⟨hobjIds, hobjAll⟩ := hobjChk
  set ctx0 : ACtx :=
    { isT0 := decide (P.T = 0), isN1 := decide (P.N = 1), hasNMod4 := false, hasKMod2 := true, hasEnd := true,
      hasIter0 := false, hasIter1 := false, nMod4 := P.N % 2, tMod2 := P.T % 2,
      bEndMod4 := (P.T * P.N) % 4, tidZero := true }
  have hc0 : ACtxMatches P 0 0 0 ctx0 :=
    { hisT0 := rfl, hisN1 := rfl, hnMod2 := by dsimp [ctx0]; omega, hnMod4 := fun h => by simp [ctx0] at h,
      hkMod2 := fun _ => rfl, hb0Mod4 := by simp [ctx0], hmMod4 := rfl, hbEndMod4 := fun _ => by dsimp [ctx0]; omega,
      htMod2 := fun _ => by dsimp [ctx0]; omega, htidZero := fun _ => rfl, hk_lt := by omega, hm_le := Nat.zero_le _ }
  have he0 : EnvMatches P 0 0 0 ctx0 (cutThreadEnv cuts L cid 0) (evalCarried summary.carriedFolds (cutThreadEnv cuts L cid 0) M₀) true :=
    envMatches_of_base (hbAll 0 (by omega)) (htidAll 0 (by omega)) (fun h => by simp [ctx0] at h) (fun h => by simp [ctx0] at h) rfl rfl (by omega)
  have hmemObj : ∀ ob ∈ summary.objects,
      ob.objId ∈ staticObjIds ∧ ob.roundNeeds = [] ∧
      (if ob.objId = Fwd2D.oBar1 then ob.periodicNeeds = [.const 256, .const 288]
       else ob.periodicNeeds = [] ∧ ob.need = .const (Fwd2D.fwd2DNeed ob.objId 0 : ℤ)) ∧
      evalAC ctx0 ob.phases = some (expObjPhases ctx0 ob.objId) := by
    intro ob hob
    have hidMem : ob.objId ∈ staticObjIds := by
      rw [← hobjIds]; exact List.mem_map.mpr ⟨ob, hob, rfl⟩
    have hobP := List.all_eq_true.mp hobjAll ob hob
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hobP
    rcases hobP with ⟨⟨⟨_, hrn⟩, hnd⟩, hph⟩
    have h1 := List.all_eq_true.mp hph (decide (P.T = 0)) (by cases decide (P.T = 0) <;> decide)
    have h2 := List.all_eq_true.mp h1 (decide (P.N = 1)) (by cases decide (P.N = 1) <;> decide)
    have h3 := List.all_eq_true.mp h2 (P.N % 2) (by have : P.N % 2 < 2 := Nat.mod_lt _ (by omega); revert this; generalize P.N % 2 = r; intro hr; interval_cases r <;> decide)
    have hnot1 : ¬(decide (P.N = 1) = true ∧ (P.N % 2 != 1) = true) := by intro ⟨a, b⟩; rw [decide_eq_true_eq] at a; simp [a] at b
    simp only [Bool.and_eq_true, hnot1, ↓reduceIte] at h3
    have h4 := List.all_eq_true.mp h3 (P.T % 2) (by have : P.T % 2 < 2 := Nat.mod_lt _ (by omega); revert this; generalize P.T % 2 = r; intro hr; interval_cases r <;> decide)
    have hnot2 : ¬(decide (P.T = 0) = true ∧ (P.T % 2 != 0) = true) := by intro ⟨a, b⟩; rw [decide_eq_true_eq] at a; simp [a] at b
    simp only [Bool.and_eq_true, hnot2, ↓reduceIte] at h4
    have h5 := List.all_eq_true.mp h4 ((P.T * P.N) % 4) (by have : (P.T * P.N) % 4 < 4 := Nat.mod_lt _ (by omega); revert this; generalize (P.T * P.N) % 4 = r; intro hr; interval_cases r <;> decide)
    have hnot3 : ¬((decide (P.T = 0) = true ∧ ((P.T * P.N) % 4 != 0) = true) ∨ (((P.T * P.N) % 4 % 2 != P.T % 2 * (P.N % 2) % 2) = true)) := by
      rintro (⟨a, b⟩ | hne)
      · rw [decide_eq_true_eq] at a; simp [a] at b
      · have hmod : (P.T * P.N) % 4 % 2 = (P.T % 2 * (P.N % 2)) % 2 := by
          rw [show (P.T * P.N) % 4 % 2 = (P.T * P.N) % 2 by omega, Nat.mul_mod]
        simp [hmod] at hne
    simp only [Bool.or_eq_true, Bool.and_eq_true, hnot3, ↓reduceIte, beq_iff_eq] at h5
    refine ⟨hidMem, hrn, ?_, h5⟩
    by_cases hb1 : ob.objId = Fwd2D.oBar1
    · rw [if_pos hb1]
      simp only [hb1, ↓reduceIte] at hnd
      have hpnEq : ∀ l : List SymTerm,
          (match l with | [.const 256, .const 288] => true | _ => false) = true →
          l = [.const 256, .const 288] := by
        intro l h; split at h <;> simp_all
      exact hpnEq _ hnd
    · rw [if_neg hb1]
      simp only [hb1, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hnd
      have hndEq : ∀ t : SymTerm,
          (match t with | .const z => z == (Fwd2D.fwd2DNeed ob.objId 0 : ℤ) | _ => false) = true →
          t = .const (Fwd2D.fwd2DNeed ob.objId 0 : ℤ) := by
        intro t h; split at h <;> simp_all
      exact ⟨hnd.1, hndEq _ hnd.2⟩
  have hnotStatic_ne : ∀ o, summary.objects.find? (·.objId == o) = none → o ∉ staticObjIds := by
    intro o hnone hmem
    rw [← hobjIds, List.mem_map] at hmem
    obtain ⟨ob, hob, rfl⟩ := hmem
    have := List.find?_eq_none.mp hnone ob hob
    simp at this
  have hcond2 := Fwd2D.fwd2D_six_conditions (T := P.T) P.hN_pos (by have := P.hT_lt; omega) (by have := P.hN_small; omega)
  apply syncModel_conditionsHB_transport_used (M₂ := Fwd2D.fwd2DModel P.T P.N) (P₂ := Fwd2D.fwd2DPlan P.T P.N) hT
  · intro t
    unfold syncModel Fwd2D.fwd2DModel; dsimp only
    simp [hths, stripR, Function.comp]
  · intro t i
    unfold syncPlan Fwd2D.fwd2DPlan; dsimp only
    simp only [hths, Array.getElem_map, stripR, List.getElem?_map, Option.map_map]
    rfl
  · intro o
    unfold syncPlan Fwd2D.fwd2DPlan; dsimp only
    rw [hdynF, hextT, hredT, hhasDyn, hnoSym0, hths]
    simp only [Bool.false_eq_true, ↓reduceIte, List.lookup_nil]
    cases hf : summary.objects.find? (·.objId == o) with
    | some ob =>
      dsimp only
      have hobMem := List.mem_of_find?_eq_some hf
      have hobId : ob.objId = o := by simpa using List.find?_some hf
      obtain ⟨hidMem, _, _, hphA⟩ := hmemObj ob hobMem
      obtain ⟨zp, hzp, hsp⟩ := evalIntExt_of_evalA hc0 he0 hphA
      obtain ⟨hevalZ, hex⟩ := expObjPhases_evalZ_eq hc0 rfl hidMem
      have hzeq := AVal.satisfies_eq_evalZ hex hsp
      rw [hzp, Option.getD_some, hzeq, hevalZ, hobId]
    | none =>
      dsimp only
      have hns := hnotStatic_ne o hf
      have hne : ∀ x ∈ staticObjIds, o ≠ x := fun x hx h => hns (h ▸ hx)
      have hneB0 : o ≠ Fwd2D.oBar0 := hne Fwd2D.oBar0 (by decide)
      have hneB1 : o ≠ Fwd2D.oBar1 := hne Fwd2D.oBar1 (by decide)
      have hneB2 : o ≠ Fwd2D.oBar2 := hne Fwd2D.oBar2 (by decide)
      have hneB8 : o ≠ Fwd2D.oBar8 := hne Fwd2D.oBar8 (by decide)
      have hneB9 : o ≠ Fwd2D.oBar9 := hne Fwd2D.oBar9 (by decide)
      have hneB10 : o ≠ Fwd2D.oBar10 := hne Fwd2D.oBar10 (by decide)
      have hneQ : o ≠ Fwd2D.oQFull := hne Fwd2D.oQFull (by decide)
      have hneO : o ≠ Fwd2D.oBarO := hne Fwd2D.oBarO (by decide)
      have hneK0 : o ≠ Fwd2D.oKFull 0 := hne (Fwd2D.oKFull 0) (by decide)
      have hneK1 : o ≠ Fwd2D.oKFull 1 := hne (Fwd2D.oKFull 1) (by decide)
      have hneKE0 : o ≠ Fwd2D.oKEmpty 0 := hne (Fwd2D.oKEmpty 0) (by decide)
      have hneKE1 : o ≠ Fwd2D.oKEmpty 1 := hne (Fwd2D.oKEmpty 1) (by decide)
      have hneVt0 : o ≠ Fwd2D.oVtFull 0 := hne (Fwd2D.oVtFull 0) (by decide)
      have hneVt1 : o ≠ Fwd2D.oVtFull 1 := hne (Fwd2D.oVtFull 1) (by decide)
      have hneVtE0 : o ≠ Fwd2D.oVtEmpty 0 := hne (Fwd2D.oVtEmpty 0) (by decide)
      have hneVtE1 : o ≠ Fwd2D.oVtEmpty 1 := hne (Fwd2D.oVtEmpty 1) (by decide)
      have hneV0 : o ≠ Fwd2D.oVFull 0 := hne (Fwd2D.oVFull 0) (by decide)
      have hneV1 : o ≠ Fwd2D.oVFull 1 := hne (Fwd2D.oVFull 1) (by decide)
      have hneVE0 : o ≠ Fwd2D.oVEmpty 0 := hne (Fwd2D.oVEmpty 0) (by decide)
      have hneVE1 : o ≠ Fwd2D.oVEmpty 1 := hne (Fwd2D.oVEmpty 1) (by decide)
      have hphNonStatic : Fwd2D.fwd2DPhases P.T P.N o =
          if o % 5 == 2 then
            if (∃ k < P.T, o = Fwd2D.oCopy (Fwd2D.slotV0 k) ∨ o = Fwd2D.oCopy (Fwd2D.slotK0 k) ∨ o = Fwd2D.oCopy (Fwd2D.slotQ k)) ∨
               (∃ k < P.T, ∃ m < P.N - 1, o = Fwd2D.oCopy (Fwd2D.slotV1 k m) ∨ o = Fwd2D.oCopy (Fwd2D.slotK1 k m)) then 1 else 0
          else if o % 5 == 3 then
            if (∃ idx < 2 * (P.T * P.N), o = Fwd2D.oWg 1 idx ∨ o = Fwd2D.oWg 2 idx) then 1 else 0
          else 0 := by
        unfold Fwd2D.fwd2DPhases
        simp [hneB0, hneB1, hneB2, hneB8, hneB9, hneB10, hneQ, hneO,
          hneK0, hneK1, hneKE0, hneKE1, hneVt0, hneVt1, hneVtE0, hneVtE1, hneV0, hneV1, hneVE0, hneVE1]
      by_cases h2 : o % 5 = 2
      · simp only [h2, beq_self_eq_true, Bool.true_or, Bool.true_and, ↓reduceIte]
        have hphLe1 : Fwd2D.fwd2DPhases P.T P.N o ≤ 1 := by rw [hphNonStatic]; simp [h2]; split_ifs <;> omega
        by_cases hc : hasContribTo ((Fwd2D.allThreadsR P.T P.N).map stripR) o = true
        · have hpos := hasContribTo_copy_imp_phases_pos hcond2.1 h2 hc
          rw [if_pos hc]; omega
        · rw [if_neg hc]
          by_contra hne0
          exact hc (hasContribTo_of_phases_pos hcond2.1 (by omega))
      · by_cases h3 : o % 5 = 3
        · simp only [h3, Nat.reduceBEq, Bool.false_or, Bool.true_and, ↓reduceIte]
          rw [hphNonStatic]; simp only [h3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          by_cases hc : hasContribTo ((Fwd2D.allThreadsR P.T P.N).map stripR) o = true
          · rw [if_pos hc, if_pos (hasContribTo_wg_imp_phases_pos P.hN_pos h3 hc)]
          · rw [if_neg hc, if_neg (fun hex => hc (hasContribTo_of_phases_pos hcond2.1 (by rw [hphNonStatic]; simp [h2, h3, hex])))]
        · rw [hphNonStatic]; simp [h2, h3]
  · intro o J
    unfold syncModel; dsimp only
    rw [hdynF, hextT, hredT, hhasDyn, hnoSym0]
    simp only [Bool.false_eq_true, ↓reduceIte, List.lookup_nil]
    cases summary.objects.find? (·.objId == o) with
    | some ob => dsimp only; omega
    | none => dsimp only; split_ifs <;> omega
  · intro o J hused
    unfold syncModel Fwd2D.fwd2DModel; dsimp only
    rw [hdynF, hextT, hredT, hhasDyn, hnoSym0, hths]
    simp only [Bool.false_eq_true, ↓reduceIte, List.lookup_nil]
    cases hf : summary.objects.find? (·.objId == o) with
    | some ob =>
      dsimp only
      have hobMem := List.mem_of_find?_eq_some hf
      have hobId : ob.objId = o := by simpa using List.find?_some hf
      obtain ⟨_, hrn, hnd, _⟩ := hmemObj ob hobMem
      rw [hobId] at hnd
      by_cases hb1 : o = Fwd2D.oBar1
      · subst hb1
        rw [if_pos rfl] at hnd
        rw [hnd]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
        unfold Fwd2D.fwd2DNeed
        have hmod2 : J % 2 = 0 ∨ J % 2 = 1 := by omega
        rcases hmod2 with hm | hm <;> simp [hm, evalIntExt, evalValExt, evalValWith, Fwd2D.oBar1, Fwd2D.oBar0]
      · rw [if_neg hb1] at hnd
        rw [hnd.1, hrn, hnd.2]
        simp only [List.isEmpty_nil, ↓reduceIte, List.lookup_nil, Option.getD_none,
          evalIntExt, evalValExt, evalValWith, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          Option.getD_some, Int.toNat_natCast]
        have hne : Fwd2D.fwd2DNeed o 0 = Fwd2D.fwd2DNeed o J := by
          unfold Fwd2D.fwd2DNeed; simp [hb1]
        have hpos : 0 < Fwd2D.fwd2DNeed o J := Fwd2D.fwd2D_need_pos P.T P.N o J
        omega
    | none =>
      dsimp only
      have hns := hnotStatic_ne o hf
      have hne : ∀ x ∈ staticObjIds, o ≠ x := fun x hx h => hns (h ▸ hx)
      have hneB0 : o ≠ Fwd2D.oBar0 := hne Fwd2D.oBar0 (by decide)
      have hneB1 : o ≠ Fwd2D.oBar1 := hne Fwd2D.oBar1 (by decide)
      have hneB2 : o ≠ Fwd2D.oBar2 := hne Fwd2D.oBar2 (by decide)
      have hneB8 : o ≠ Fwd2D.oBar8 := hne Fwd2D.oBar8 (by decide)
      have hneB9 : o ≠ Fwd2D.oBar9 := hne Fwd2D.oBar9 (by decide)
      have hneB10 : o ≠ Fwd2D.oBar10 := hne Fwd2D.oBar10 (by decide)
      have hneQ : o ≠ Fwd2D.oQFull := hne Fwd2D.oQFull (by decide)
      have hneO : o ≠ Fwd2D.oBarO := hne Fwd2D.oBarO (by decide)
      have hneK0 : o ≠ Fwd2D.oKFull 0 := hne (Fwd2D.oKFull 0) (by decide)
      have hneK1 : o ≠ Fwd2D.oKFull 1 := hne (Fwd2D.oKFull 1) (by decide)
      have hneKE0 : o ≠ Fwd2D.oKEmpty 0 := hne (Fwd2D.oKEmpty 0) (by decide)
      have hneKE1 : o ≠ Fwd2D.oKEmpty 1 := hne (Fwd2D.oKEmpty 1) (by decide)
      have hneVt0 : o ≠ Fwd2D.oVtFull 0 := hne (Fwd2D.oVtFull 0) (by decide)
      have hneVt1 : o ≠ Fwd2D.oVtFull 1 := hne (Fwd2D.oVtFull 1) (by decide)
      have hneVtE0 : o ≠ Fwd2D.oVtEmpty 0 := hne (Fwd2D.oVtEmpty 0) (by decide)
      have hneVtE1 : o ≠ Fwd2D.oVtEmpty 1 := hne (Fwd2D.oVtEmpty 1) (by decide)
      have hneV0 : o ≠ Fwd2D.oVFull 0 := hne (Fwd2D.oVFull 0) (by decide)
      have hneV1 : o ≠ Fwd2D.oVFull 1 := hne (Fwd2D.oVFull 1) (by decide)
      have hneVE0 : o ≠ Fwd2D.oVEmpty 0 := hne (Fwd2D.oVEmpty 0) (by decide)
      have hneVE1 : o ≠ Fwd2D.oVEmpty 1 := hne (Fwd2D.oVEmpty 1) (by decide)
      have hhc : hasContribTo ((Fwd2D.allThreadsR P.T P.N).map stripR) o = true := by
        rcases hused with ⟨⟨t, i⟩, hc⟩ | hJlt
        · rw [hasContribTo_map_stripR_iff]
          rcases SyncModel.contribObj?_eq.mp hc with ⟨amt, hact⟩
          simp only [SyncModel.actAt, SyncModel.act, Fwd2D.fwd2DModel, List.getElem?_map] at hact
          cases hgi : ((Fwd2D.allThreadsR P.T P.N)[t.1]'t.2)[i]? with
          | none => rw [hgi] at hact; cases hact
          | some r =>
            rw [hgi] at hact; simp only [Option.map_some, Option.some.injEq] at hact
            exact ⟨(Fwd2D.allThreadsR P.T P.N)[t.1]'t.2, Array.getElem_mem_toList t.2, r, List.mem_of_getElem? hgi, amt, hact⟩
        · exact hasContribTo_of_phases_pos hcond2.1 (by dsimp [Fwd2D.fwd2DPlan] at hJlt; omega)
      simp only [hhc, Bool.and_self, ↓reduceIte]
      unfold Fwd2D.fwd2DNeed
      simp [hneB0, hneB1, hneB2, hneB8, hneB9, hneB10, hneQ, hneO,
        hneK0, hneK1, hneKE0, hneKE1, hneVt0, hneVt1, hneVtE0, hneVtE1, hneV0, hneV1, hneVE0, hneVE1]
  · exact hcond2


/-! ## 5. Group-Check Discharge (`decide +kernel`) & Parameter Extraction -/

theorem thm_g0 : checkGroupIdx 0 = true := by decide +kernel
theorem thm_g1 : checkGroupIdx 1 = true := by decide +kernel
theorem thm_g2 : checkGroupIdx 2 = true := by decide +kernel
theorem thm_g3 : checkGroupIdx 3 = true := by decide +kernel
theorem thm_g4 : checkGroupIdx 4 = true := by decide +kernel
theorem thm_g5 : checkGroupIdx 5 = true := by decide +kernel
theorem thm_g6 : checkGroupIdx 6 = true := by decide +kernel
theorem thm_g7 : checkGroupIdx 7 = true := by decide +kernel
theorem thm_g8 : checkGroupIdx 8 = true := by decide +kernel

theorem thm_groups_all : ∀ gi < 9, checkGroupIdx gi = true := by
  intro gi hgi; interval_cases gi
  · exact thm_g0
  · exact thm_g1
  · exact thm_g2
  · exact thm_g3
  · exact thm_g4
  · exact thm_g5
  · exact thm_g6
  · exact thm_g7
  · exact thm_g8

private def tmapVals : List (Nat × ℤ) := [(448, 16384), (640, 28672), (832, 28672)]

private theorem tmap_vals_laid :
    checkTmapValsLaid params binding tensorDescs tmapVals = true := by decide +kernel

private abbrev kParams : List Param := _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnFwdSm90INS1_25CollectiveMainloopFwdSm90ILi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi128EEENS7_ILi224EEESA_EEELi128ENS_12float_e4m3_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEENS1_21CollectiveEpilogueFwdINS6_IJSA_SA_SB_EEES9_NS_10bfloat16_tESF_Li256ELb0ELb0ELb0ELb1EEENS1_29StaticPersistentTileSchedulerILb0EEEEEEEEEvNT_6ParamsE.params
private theorem hp0_ne : kParams ≠ [] := by
  unfold kParams _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnFwdSm90INS1_25CollectiveMainloopFwdSm90ILi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi128EEENS7_ILi224EEESA_EEELi128ENS_12float_e4m3_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEENS1_21CollectiveEpilogueFwdINS6_IJSA_SA_SB_EEES9_NS_10bfloat16_tESF_Li256ELb0ELb0ELb0ELb1EEENS1_29StaticPersistentTileSchedulerILb0EEEEEEEEEvNT_6ParamsE.params
  simp
private abbrev ptxParam0 : Param := kParams.head hp0_ne
private theorem hp0_mem : ptxParam0 ∈ kParams := List.head_mem hp0_ne
private theorem hp0_find : kParams.find? (fun q => q.name == ptxParam0.name) = some ptxParam0 := by
  cases hp : kParams with | nil => exact absurd hp hp0_ne | cons p ps => simp [ptxParam0, hp, List.find?]
private theorem hp0_off : ptxParam0.offset = 0 := rfl

private theorem eval_compile_int {L : Launch ℝ} {M₀ : Mem ℝ} {name : String} {z : ℤ}
    (hb : binding name = some (.compileTime z)) :
    Spec.Lowering.eval binding params L M₀ (.var name) = some (.int z) := by
  simp only [Spec.Lowering.eval, Spec.Lowering.srcVar, hb]

private theorem eval_get_compile {L : Launch ℝ} {M₀ : Mem ℝ} {arr full : String} {k : ℤ} {z : ℤ}
    (hstr : (Layout.Expr.get (.var arr) (.lit k)).toString = full)
    (hb : binding full = some (.compileTime z)) :
    Spec.Lowering.eval binding params L M₀ (Layout.Expr.get (.var arr) (.lit k)) = some (.int z) := by
  unfold Spec.Lowering.eval; dsimp only; rw [hstr]
  have hs : (binding full).isSome = true := by rw [hb]; rfl
  rw [if_pos hs]; simp [Spec.Lowering.srcVar, hb]

private theorem eval_get_srcVar {L : Launch ℝ} {M₀ : Mem ℝ} {arr full : String} {k : ℤ}
    (hstr : (Layout.Expr.get (.var arr) (.lit k)).toString = full)
    (hs : (binding full).isSome = true) :
    Spec.Lowering.eval binding params L M₀ (Layout.Expr.get (.var arr) (.lit k)) =
      Spec.Lowering.srcVar binding params L full := by
  unfold Spec.Lowering.eval; dsimp only; rw [hstr, if_pos hs]

private theorem eval_param_s32_of_eval {L : Launch ℝ} {M₀ : Mem ℝ} {e : Layout.Expr} {name : String} {off : Nat} {v : SrcValue ℝ}
    (hfit : MemIntFits L.param)
    (heq : Spec.Lowering.eval binding params L M₀ e = Spec.Lowering.srcVar binding params L name)
    (hb : binding name = some (.param ptxParam0.name off (.int .w32 true)))
    (hev : Spec.Lowering.eval binding params L M₀ e = some v) :
    ∃ bits, MemRead.load L.param off .w32 = some (.int bits) ∧
      0 ≤ bits ∧ bits < 4294967296 ∧
      v = .int (if bits < 2147483648 then bits else bits - 4294967296) := by
  rw [heq] at hev
  unfold Spec.Lowering.srcVar at hev
  rw [hb] at hev; dsimp only at hev
  rw [Option.bind_eq_bind, hp0_find] at hev
  simp only [Option.bind_some, Spec.Lowering.read] at hev
  have hnn : ¬ ((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by rw [hp0_off]; omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  rw [if_neg hnn, htn] at hev
  simp only [SrcType.ptxWidth, Option.bind_some] at hev
  cases hl : MemRead.load L.param off .w32 with
  | none => rw [hl] at hev; cases hev
  | some vl =>
    rw [hl] at hev; simp only [Option.bind_some] at hev
    cases vl with
    | int bits =>
      have hfb := hfit off .w32 bits hl
      simp only [Width.bits] at hfb
      simp only [SrcType.decode, Width.bits, Nat.reduceSub, Int.reducePow, Option.some.injEq] at hev
      exact ⟨bits, rfl, hfb.1, by omega, hev.symm⟩
    | _ => cases hev

private theorem eval_param_ptr_of_eval {L : Launch ℝ} {M₀ : Mem ℝ} {name : String} {off : Nat} {ty : SrcType} {v : SrcValue ℝ}
    (hfit : MemIntFits L.param)
    (hb : binding name = some (.param ptxParam0.name off (.pointer ty)))
    (hev : Spec.Lowering.eval binding params L M₀ (.var name) = some v) :
    ∃ bits, MemRead.load L.param off .w64 = some (.int bits) ∧
      0 ≤ bits ∧ bits < 2 ^ 64 ∧ v = .pointer bits ty := by
  unfold Spec.Lowering.eval Spec.Lowering.srcVar at hev
  rw [hb] at hev; dsimp only at hev
  rw [Option.bind_eq_bind, hp0_find] at hev
  simp only [Option.bind_some, Spec.Lowering.read] at hev
  have hnn : ¬ ((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by rw [hp0_off]; omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  rw [if_neg hnn, htn] at hev
  simp only [SrcType.ptxWidth, Option.bind_some] at hev
  cases hl : MemRead.load L.param off .w64 with
  | none => rw [hl] at hev; cases hev
  | some vl =>
    rw [hl] at hev; simp only [Option.bind_some] at hev
    cases vl with
    | int bits =>
      have hfb := hfit off .w64 bits hl
      simp only [Width.bits] at hfb
      simp only [SrcType.decode, Option.some.injEq] at hev
      exact ⟨bits, rfl, hfb.1, hfb.2, hev.symm⟩
    | _ => cases hev

private theorem eval_ite_zero {L : Launch ℝ} {M₀ : Mem ℝ} {c e1 e2 : Layout.Expr}
    (hc : Spec.Lowering.eval binding params L M₀ c = some (.int 0)) :
    Spec.Lowering.eval binding params L M₀ (.ite c e1 e2) = Spec.Lowering.eval binding params L M₀ e2 := by
  simp only [Spec.Lowering.eval, hc, Option.bind_eq_bind, Option.bind_some, SrcValue.toInt, ne_eq, not_true_eq_false, ↓reduceIte]

private theorem eval_ite_ptr {L : Launch ℝ} {M₀ : Mem ℝ} {c e1 e2 : Layout.Expr} {z : ℤ} {ty : SrcType}
    (hc : Spec.Lowering.eval binding params L M₀ c = some (.pointer z ty)) :
    Spec.Lowering.eval binding params L M₀ (.ite c e1 e2) =
      if z = 0 then Spec.Lowering.eval binding params L M₀ e2 else Spec.Lowering.eval binding params L M₀ e1 := by
  conv_lhs => unfold Spec.Lowering.eval
  rw [hc]; dsimp only [SrcValue.toInt, Option.bind_eq_bind, Option.bind_some]
  by_cases h : z = 0 <;> simp [h]

private theorem eval_add_ints {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} {za zb : ℤ}
    (ha : Spec.Lowering.eval binding params L M₀ a = some (.int za))
    (hb : Spec.Lowering.eval binding params L M₀ b = some (.int zb)) :
    Spec.Lowering.eval binding params L M₀ (.add a b) = some (.int (za + zb)) := by
  conv_lhs => unfold Spec.Lowering.eval
  rw [ha, hb]; rfl

private theorem eval_sub_ints {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} {za zb : ℤ}
    (ha : Spec.Lowering.eval binding params L M₀ a = some (.int za))
    (hb : Spec.Lowering.eval binding params L M₀ b = some (.int zb)) :
    Spec.Lowering.eval binding params L M₀ (.sub a b) = some (.int (za - zb)) := by
  conv_lhs => unfold Spec.Lowering.eval
  rw [ha, hb]; rfl

private theorem eval_mul_ints {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} {za zb : ℤ}
    (ha : Spec.Lowering.eval binding params L M₀ a = some (.int za))
    (hb : Spec.Lowering.eval binding params L M₀ b = some (.int zb)) :
    Spec.Lowering.eval binding params L M₀ (.mul a b) = some (.int (za * zb)) := by
  conv_lhs => unfold Spec.Lowering.eval
  rw [ha, hb]; rfl

private theorem eval_div_ints {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} {za zb : ℤ}
    (ha : Spec.Lowering.eval binding params L M₀ a = some (.int za))
    (hb : Spec.Lowering.eval binding params L M₀ b = some (.int zb)) (hz : zb ≠ 0) :
    Spec.Lowering.eval binding params L M₀ (.div a b) = some (.int (za.tdiv zb)) := by
  conv_lhs => unfold Spec.Lowering.eval
  rw [ha, hb]; simp [Spec.Lowering.intOp, SrcValue.toInt, hz]

private theorem eval_and_extract {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} {v : SrcValue ℝ}
    (h : Spec.Lowering.eval binding params L M₀ (.and a b) = some v) (hne : v ≠ .int 0) :
    (∃ va, Spec.Lowering.eval binding params L M₀ a = some va ∧ va ≠ .int 0) ∧
    (∃ vb, Spec.Lowering.eval binding params L M₀ b = some vb ∧ vb ≠ .int 0) := by
  unfold Spec.Lowering.eval at h
  cases ha : Spec.Lowering.eval binding params L M₀ a with
  | none => rw [ha] at h; simp at h
  | some va =>
    rw [ha] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
    cases hia : va.toInt with
    | none => rw [hia] at h; simp at h
    | some za =>
      rw [hia] at h; simp only [Option.bind_some] at h
      by_cases hza : za = 0
      · rw [if_pos hza] at h; simp at h; exact absurd h.symm hne
      · rw [if_neg hza] at h
        have hva0 : va ≠ .int 0 := by intro he; subst he; simp [SrcValue.toInt] at hia; exact hza hia.symm
        cases hb : Spec.Lowering.eval binding params L M₀ b with
        | none => rw [hb] at h; simp at h
        | some vb =>
          rw [hb] at h; simp only [Option.bind_some] at h
          cases hib : vb.toInt with
          | none => rw [hib] at h; simp at h
          | some zb =>
            rw [hib] at h; simp only [Option.bind_some, pure, Option.pure_def, Option.some.injEq] at h
            have hzb : zb ≠ 0 := by intro hz; subst hz; simp at h; exact hne h.symm
            have hvb0 : vb ≠ .int 0 := by intro he; subst he; simp [SrcValue.toInt] at hib; exact hzb hib.symm
            exact ⟨⟨va, rfl, hva0⟩, ⟨vb, rfl, hvb0⟩⟩

-- A `Layout.Expr` that evaluates to a non-real value (true for all integer/pointer params & ops)
private theorem eval_cmp_lt_of_nr {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} {v : SrcValue ℝ}
    (hnrA : ∀ r, Spec.Lowering.eval binding params L M₀ a ≠ some (.real r))
    (hnrB : ∀ r, Spec.Lowering.eval binding params L M₀ b ≠ some (.real r))
    (h : Spec.Lowering.eval binding params L M₀ (.lt a b) = some v) (hne : v ≠ .int 0) :
    ∃ za zb, (Spec.Lowering.eval binding params L M₀ a).bind SrcValue.toInt = some za ∧
             (Spec.Lowering.eval binding params L M₀ b).bind SrcValue.toInt = some zb ∧ za < zb := by
  simp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Option.bind_eq_bind] at h
  cases ha : Spec.Lowering.eval binding params L M₀ a with
  | none => rw [ha] at h; simp at h
  | some va =>
    rw [ha] at h
    cases hb : Spec.Lowering.eval binding params L M₀ b with
    | none => rw [hb] at h; simp at h
    | some vb =>
      rw [hb] at h
      cases va with
      | real r => exact absurd ha (hnrA r)
      | str _ => cases vb <;> simp [SrcValue.toInt, SrcValue.toReal?] at h
      | int za =>
        cases vb with
        | real r => exact absurd hb (hnrB r)
        | str _ => simp [SrcValue.toInt, SrcValue.toReal?] at h
        | int zb =>
          simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
          split_ifs at h with hlt
          · exact ⟨za, zb, by simp [SrcValue.toInt], by simp [SrcValue.toInt], hlt⟩
          · exact absurd h.symm hne
        | pointer zb _ =>
          simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
          split_ifs at h with hlt
          · exact ⟨za, zb, by simp [SrcValue.toInt], by simp [SrcValue.toInt], hlt⟩
          · exact absurd h.symm hne
      | pointer za _ =>
        cases vb with
        | real r => exact absurd hb (hnrB r)
        | str _ => simp [SrcValue.toInt, SrcValue.toReal?] at h
        | int zb =>
          simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
          split_ifs at h with hlt
          · exact ⟨za, zb, by simp [SrcValue.toInt], by simp [SrcValue.toInt], hlt⟩
          · exact absurd h.symm hne
        | pointer zb _ =>
          simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
          split_ifs at h with hlt
          · exact ⟨za, zb, by simp [SrcValue.toInt], by simp [SrcValue.toInt], hlt⟩
          · exact absurd h.symm hne

private theorem eval_cmp_le_of_nr {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} {v : SrcValue ℝ}
    (hnrA : ∀ r, Spec.Lowering.eval binding params L M₀ a ≠ some (.real r))
    (hnrB : ∀ r, Spec.Lowering.eval binding params L M₀ b ≠ some (.real r))
    (h : Spec.Lowering.eval binding params L M₀ (.le a b) = some v) (hne : v ≠ .int 0) :
    ∃ za zb, (Spec.Lowering.eval binding params L M₀ a).bind SrcValue.toInt = some za ∧
             (Spec.Lowering.eval binding params L M₀ b).bind SrcValue.toInt = some zb ∧ za ≤ zb := by
  simp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Option.bind_eq_bind] at h
  cases ha : Spec.Lowering.eval binding params L M₀ a with
  | none => rw [ha] at h; simp at h
  | some va =>
    rw [ha] at h
    cases hb : Spec.Lowering.eval binding params L M₀ b with
    | none => rw [hb] at h; simp at h
    | some vb =>
      rw [hb] at h
      cases va with
      | real r => exact absurd ha (hnrA r)
      | str _ => cases vb <;> simp [SrcValue.toInt, SrcValue.toReal?] at h
      | int za =>
        cases vb with
        | real r => exact absurd hb (hnrB r)
        | str _ => simp [SrcValue.toInt, SrcValue.toReal?] at h
        | int zb =>
          simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
          split_ifs at h with hle
          · exact ⟨za, zb, by simp [SrcValue.toInt], by simp [SrcValue.toInt], hle⟩
          · exact absurd h.symm hne
        | pointer zb _ =>
          simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
          split_ifs at h with hle
          · exact ⟨za, zb, by simp [SrcValue.toInt], by simp [SrcValue.toInt], hle⟩
          · exact absurd h.symm hne
      | pointer za _ =>
        cases vb with
        | real r => exact absurd hb (hnrB r)
        | str _ => simp [SrcValue.toInt, SrcValue.toReal?] at h
        | int zb =>
          simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
          split_ifs at h with hle
          · exact ⟨za, zb, by simp [SrcValue.toInt], by simp [SrcValue.toInt], hle⟩
          · exact absurd h.symm hne
        | pointer zb _ =>
          simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
          split_ifs at h with hle
          · exact ⟨za, zb, by simp [SrcValue.toInt], by simp [SrcValue.toInt], hle⟩
          · exact absurd h.symm hne

private theorem eval_cmp_eq_of_nr {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} {v : SrcValue ℝ}
    (hnrA : ∀ r, Spec.Lowering.eval binding params L M₀ a ≠ some (.real r))
    (hnrB : ∀ r, Spec.Lowering.eval binding params L M₀ b ≠ some (.real r))
    (h : Spec.Lowering.eval binding params L M₀ (.eq a b) = some v) (hne : v ≠ .int 0) :
    ∃ za zb, (Spec.Lowering.eval binding params L M₀ a).bind SrcValue.toInt = some za ∧
             (Spec.Lowering.eval binding params L M₀ b).bind SrcValue.toInt = some zb ∧ za = zb := by
  simp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Option.bind_eq_bind] at h
  cases ha : Spec.Lowering.eval binding params L M₀ a with
  | none => rw [ha] at h; simp at h
  | some va =>
    rw [ha] at h
    cases hb : Spec.Lowering.eval binding params L M₀ b with
    | none => rw [hb] at h; simp at h
    | some vb =>
      rw [hb] at h
      cases va with
      | real r => exact absurd ha (hnrA r)
      | str _ => cases vb <;> simp [SrcValue.toInt, SrcValue.toReal?] at h
      | int za =>
        cases vb with
        | real r => exact absurd hb (hnrB r)
        | str _ => simp [SrcValue.toInt, SrcValue.toReal?] at h
        | int zb =>
          simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
          split_ifs at h with heq
          · exact ⟨za, zb, by simp [SrcValue.toInt], by simp [SrcValue.toInt], heq⟩
          · exact absurd h.symm hne
        | pointer zb _ =>
          simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
          split_ifs at h with heq
          · exact ⟨za, zb, by simp [SrcValue.toInt], by simp [SrcValue.toInt], heq⟩
          · exact absurd h.symm hne
      | pointer za _ =>
        cases vb with
        | real r => exact absurd hb (hnrB r)
        | str _ => simp [SrcValue.toInt, SrcValue.toReal?] at h
        | int zb =>
          simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
          split_ifs at h with heq
          · exact ⟨za, zb, by simp [SrcValue.toInt], by simp [SrcValue.toInt], heq⟩
          · exact absurd h.symm hne
        | pointer zb _ =>
          simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
          split_ifs at h with heq
          · exact ⟨za, zb, by simp [SrcValue.toInt], by simp [SrcValue.toInt], heq⟩
          · exact absurd h.symm hne

-- `toInt` of add/sub/mul/div
private theorem eval_add_toInt {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} {z : ℤ}
    (h : (Spec.Lowering.eval binding params L M₀ (.add a b)).bind SrcValue.toInt = some z) :
    ∃ za zb, (Spec.Lowering.eval binding params L M₀ a).bind SrcValue.toInt = some za ∧
             (Spec.Lowering.eval binding params L M₀ b).bind SrcValue.toInt = some zb ∧
             (Spec.Lowering.eval binding params L M₀ a = some (.int za) ∧
              Spec.Lowering.eval binding params L M₀ b = some (.int zb) → z = za + zb) := by
  simp only [Spec.Lowering.eval, Option.bind_eq_bind] at h
  cases ha : Spec.Lowering.eval binding params L M₀ a with
  | none => rw [ha] at h; simp at h
  | some va =>
    rw [ha] at h; simp only [Option.bind_some] at h
    cases hb : Spec.Lowering.eval binding params L M₀ b with
    | none => rw [hb] at h; simp at h
    | some vb =>
      rw [hb] at h; simp only [Option.bind_some] at h
      cases va <;> cases vb <;> simp [SrcValue.add, SrcValue.toInt, SrcValue.toReal?] at h
      · exact ⟨_, _, rfl, rfl, fun _ => h.symm⟩
      · exact ⟨_, _, rfl, rfl, fun ⟨_, hc⟩ => by injection hc with h1; cases h1⟩
      · exact ⟨_, _, rfl, rfl, fun ⟨hc, _⟩ => by injection hc with h1; cases h1⟩

private theorem bind_real_toInt {α : Type} (o : Option α) (f : α → ExtReal ℝ) :
    (o.bind fun x => some (SrcValue.real (f x))).bind SrcValue.toInt = none := by
  cases o <;> rfl

private theorem eval_sub_toInt {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} {z : ℤ}
    (hnpA : ∀ addr ty, Spec.Lowering.eval binding params L M₀ a ≠ some (.pointer addr ty))
    (h : (Spec.Lowering.eval binding params L M₀ (.sub a b)).bind SrcValue.toInt = some z) :
    ∃ za zb, Spec.Lowering.eval binding params L M₀ a = some (.int za) ∧
             Spec.Lowering.eval binding params L M₀ b = some (.int zb) ∧ z = za - zb := by
  simp only [Spec.Lowering.eval, Option.bind_eq_bind] at h
  cases ha : Spec.Lowering.eval binding params L M₀ a with
  | none => rw [ha] at h; simp at h
  | some va =>
    rw [ha] at h; simp only [Option.bind_some] at h
    cases hb : Spec.Lowering.eval binding params L M₀ b with
    | none => rw [hb] at h; simp at h
    | some vb =>
      rw [hb] at h; simp only [Option.bind_some] at h
      cases va with
      | pointer addr ty => exact absurd ha (hnpA addr ty)
      | int za =>
        cases vb with
        | int zb => simp [SrcValue.sub, SrcValue.toInt] at h; exact ⟨za, zb, rfl, rfl, h.symm⟩
        | real rb => simp [SrcValue.sub, SrcValue.toReal?, bind_real_toInt] at h
        | pointer _ _ => simp [SrcValue.sub, SrcValue.toReal?] at h
        | str _ => simp [SrcValue.sub, SrcValue.toReal?] at h
      | real ra =>
        cases vb with
        | int _ => simp [SrcValue.sub, SrcValue.toReal?, bind_real_toInt] at h
        | real rb =>
          simp only [SrcValue.sub, SrcValue.toReal?, Option.bind_eq_bind] at h
          cases ra.toReal? <;> simp [bind_real_toInt] at h
        | pointer _ _ => simp [SrcValue.sub, SrcValue.toReal?] at h
        | str _ => simp [SrcValue.sub, SrcValue.toReal?] at h
      | str _ => cases vb <;> simp [SrcValue.sub, SrcValue.toReal?] at h

private theorem eval_mul_toInt {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} {z : ℤ}
    (h : (Spec.Lowering.eval binding params L M₀ (.mul a b)).bind SrcValue.toInt = some z) :
    ∃ za zb, Spec.Lowering.eval binding params L M₀ a = some (.int za) ∧
             Spec.Lowering.eval binding params L M₀ b = some (.int zb) ∧ z = za * zb := by
  simp only [Spec.Lowering.eval, Option.bind_eq_bind] at h
  cases ha : Spec.Lowering.eval binding params L M₀ a with
  | none => rw [ha] at h; simp at h
  | some va =>
    rw [ha] at h; simp only [Option.bind_some] at h
    cases hb : Spec.Lowering.eval binding params L M₀ b with
    | none => rw [hb] at h; simp at h
    | some vb =>
      rw [hb] at h; simp only [Option.bind_some] at h
      cases va with
      | int za =>
        cases vb with
        | int zb => simp [SrcValue.mul, SrcValue.toInt] at h; exact ⟨za, zb, rfl, rfl, h.symm⟩
        | real rb => simp [SrcValue.mul, SrcValue.toReal?, bind_real_toInt] at h
        | pointer _ _ => simp [SrcValue.mul, SrcValue.toReal?] at h
        | str _ => simp [SrcValue.mul, SrcValue.toReal?] at h
      | real ra =>
        cases vb with
        | int _ => simp [SrcValue.mul, SrcValue.toReal?, bind_real_toInt] at h
        | real rb =>
          simp only [SrcValue.mul, SrcValue.toReal?, Option.bind_eq_bind] at h
          cases h1 : ra.toReal? with
          | none => simp [h1] at h
          | some _ => simp [h1, bind_real_toInt] at h
        | pointer _ _ => simp [SrcValue.mul, SrcValue.toReal?] at h
        | str _ => simp [SrcValue.mul, SrcValue.toReal?] at h
      | pointer _ _ => cases vb <;> simp [SrcValue.mul, SrcValue.toReal?] at h
      | str _ => cases vb <;> simp [SrcValue.mul, SrcValue.toReal?] at h

private theorem eval_div_toInt {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} {z : ℤ}
    (h : (Spec.Lowering.eval binding params L M₀ (.div a b)).bind SrcValue.toInt = some z) :
    ∃ za zb, (Spec.Lowering.eval binding params L M₀ a).bind SrcValue.toInt = some za ∧
             (Spec.Lowering.eval binding params L M₀ b).bind SrcValue.toInt = some zb ∧ zb ≠ 0 ∧ z = za.tdiv zb := by
  simp only [Spec.Lowering.eval, Spec.Lowering.intOp, Option.bind_eq_bind] at h
  cases ha : Spec.Lowering.eval binding params L M₀ a with
  | none => rw [ha] at h; simp at h
  | some va =>
    rw [ha] at h; simp only [Option.bind_some] at h
    cases hb : Spec.Lowering.eval binding params L M₀ b with
    | none => rw [hb] at h; simp at h
    | some vb =>
      rw [hb] at h; simp only [Option.bind_some] at h
      cases hia : va.toInt with
      | none => rw [hia] at h; simp at h
      | some za =>
        rw [hia] at h; simp only [Option.bind_some] at h
        cases hib : vb.toInt with
        | none => rw [hib] at h; simp at h
        | some zb =>
          rw [hib] at h; simp only [Option.bind_some] at h
          split_ifs at h with h0
          · simp at h
          · simp only [Option.bind_some, SrcValue.toInt, pure, Option.pure_def, Option.some.injEq] at h
            exact ⟨za, zb, by simp [hia], by simp [hib], fun hz => h0 (by rw [hz]), h.symm⟩

private theorem nr_of_param_s32 {L : Launch ℝ} {M₀ : Mem ℝ} {e : Layout.Expr} {name : String} {off : Nat}
    (hfit : MemIntFits L.param)
    (heq : Spec.Lowering.eval binding params L M₀ e = Spec.Lowering.srcVar binding params L name)
    (hb : binding name = some (.param ptxParam0.name off (.int .w32 true))) :
    ∀ r, Spec.Lowering.eval binding params L M₀ e ≠ some (.real r) := by
  intro r h
  obtain ⟨_, _, _, _, hv⟩ := eval_param_s32_of_eval hfit heq hb h
  cases hv

private theorem nr_of_lit {L : Launch ℝ} {M₀ : Mem ℝ} (z : ℤ) :
    ∀ r, Spec.Lowering.eval binding params L M₀ (.lit z) ≠ some (.real r) := by
  intro r h; simp [Spec.Lowering.eval] at h

private theorem nr_of_int {L : Launch ℝ} {M₀ : Mem ℝ} {e : Layout.Expr} {z : ℤ}
    (h : Spec.Lowering.eval binding params L M₀ e = some (.int z)) :
    ∀ r, Spec.Lowering.eval binding params L M₀ e ≠ some (.real r) := by
  intro r hr; rw [h] at hr; cases hr

private theorem nr_of_add {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr}
    (ha : ∀ r, Spec.Lowering.eval binding params L M₀ a ≠ some (.real r))
    (hb : ∀ r, Spec.Lowering.eval binding params L M₀ b ≠ some (.real r)) :
    ∀ r, Spec.Lowering.eval binding params L M₀ (.add a b) ≠ some (.real r) := by
  intro r h; simp only [Spec.Lowering.eval, Option.bind_eq_bind] at h
  cases hva : Spec.Lowering.eval binding params L M₀ a with
  | none => rw [hva] at h; simp at h
  | some va =>
    rw [hva] at h; simp only [Option.bind_some] at h
    cases hvb : Spec.Lowering.eval binding params L M₀ b with
    | none => rw [hvb] at h; simp at h
    | some vb =>
      rw [hvb] at h; simp only [Option.bind_some] at h
      cases va with
      | real rr => exact absurd hva (ha rr)
      | pointer _ t =>
        cases vb with
        | real rr => exact absurd hvb (hb rr)
        | int _ => simp only [SrcValue.add, Option.bind_eq_bind] at h; cases htw : t.ptxWidth <;> simp [htw] at h
        | _ => simp [SrcValue.add, SrcValue.toReal?] at h
      | _ =>
        cases vb with
        | real rr => exact absurd hvb (hb rr)
        | pointer _ t => simp only [SrcValue.add, Option.bind_eq_bind] at h; cases htw : t.ptxWidth <;> simp [htw] at h
        | _ => simp [SrcValue.add, SrcValue.toReal?] at h

private theorem nr_of_sub {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr}
    (ha : ∀ r, Spec.Lowering.eval binding params L M₀ a ≠ some (.real r))
    (hb : ∀ r, Spec.Lowering.eval binding params L M₀ b ≠ some (.real r)) :
    ∀ r, Spec.Lowering.eval binding params L M₀ (.sub a b) ≠ some (.real r) := by
  intro r h; simp only [Spec.Lowering.eval, Option.bind_eq_bind] at h
  cases hva : Spec.Lowering.eval binding params L M₀ a with
  | none => rw [hva] at h; simp at h
  | some va =>
    rw [hva] at h; simp only [Option.bind_some] at h
    cases hvb : Spec.Lowering.eval binding params L M₀ b with
    | none => rw [hvb] at h; simp at h
    | some vb =>
      rw [hvb] at h; simp only [Option.bind_some] at h
      cases va with
      | real rr => exact absurd hva (ha rr)
      | pointer _ t =>
        cases vb with
        | real rr => exact absurd hvb (hb rr)
        | int _ => simp only [SrcValue.sub, Option.bind_eq_bind] at h; cases htw : t.ptxWidth <;> simp [htw] at h
        | _ => simp [SrcValue.sub, SrcValue.toReal?] at h
      | _ =>
        cases vb with
        | real rr => exact absurd hvb (hb rr)
        | _ => simp [SrcValue.sub, SrcValue.toReal?] at h

private theorem nr_of_mul {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr}
    (ha : ∀ r, Spec.Lowering.eval binding params L M₀ a ≠ some (.real r))
    (hb : ∀ r, Spec.Lowering.eval binding params L M₀ b ≠ some (.real r)) :
    ∀ r, Spec.Lowering.eval binding params L M₀ (.mul a b) ≠ some (.real r) := by
  intro r h; simp only [Spec.Lowering.eval, Option.bind_eq_bind] at h
  cases hva : Spec.Lowering.eval binding params L M₀ a with
  | none => rw [hva] at h; simp at h
  | some va =>
    rw [hva] at h; simp only [Option.bind_some] at h
    cases hvb : Spec.Lowering.eval binding params L M₀ b with
    | none => rw [hvb] at h; simp at h
    | some vb =>
      rw [hvb] at h; simp only [Option.bind_some] at h
      cases va with
      | real rr => exact absurd hva (ha rr)
      | _ =>
        cases vb with
        | real rr => exact absurd hvb (hb rr)
        | _ => simp [SrcValue.mul, SrcValue.toReal?] at h

private theorem nr_of_div {L : Launch ℝ} {M₀ : Mem ℝ} {a b : Layout.Expr} :
    ∀ r, Spec.Lowering.eval binding params L M₀ (.div a b) ≠ some (.real r) := by
  intro r h; simp only [Spec.Lowering.eval, Spec.Lowering.intOp, Option.bind_eq_bind] at h
  cases ha : Spec.Lowering.eval binding params L M₀ a with
  | none => rw [ha] at h; simp at h
  | some va =>
    rw [ha] at h; simp only [Option.bind_some] at h
    cases hb : Spec.Lowering.eval binding params L M₀ b with
    | none => rw [hb] at h; simp at h
    | some vb =>
      rw [hb] at h; simp only [Option.bind_some] at h
      cases va <;> cases vb <;> simp [SrcValue.toInt] at h

private theorem nr_of_ite {L : Launch ℝ} {M₀ : Mem ℝ} {c a b : Layout.Expr}
    (ha : ∀ r, Spec.Lowering.eval binding params L M₀ a ≠ some (.real r))
    (hb : ∀ r, Spec.Lowering.eval binding params L M₀ b ≠ some (.real r)) :
    ∀ r, Spec.Lowering.eval binding params L M₀ (.ite c a b) ≠ some (.real r) := by
  intro r h; simp only [Spec.Lowering.eval] at h
  cases hc : Spec.Lowering.eval binding params L M₀ c with
  | none => rw [hc] at h; exact hb r h
  | some vc =>
    rw [hc] at h
    cases vc with
    | str s => dsimp only at h; split_ifs at h; exact hb r h; exact ha r h
    | int z => simp only [Option.bind_eq_bind, SrcValue.toInt, Option.bind_some] at h; split_ifs at h; exact ha r h; exact hb r h
    | pointer z _ => simp only [Option.bind_eq_bind, SrcValue.toInt, Option.bind_some] at h; split_ifs at h; exact ha r h; exact hb r h
    | real _ => simp only [Option.bind_eq_bind, SrcValue.toInt, Option.bind_none] at h; cases h

private theorem eval_tmap_dim1 {L : Launch ℝ} {M₀ : Mem ℝ} {m : TensorMap}
    (hm : L.tmaps 1984 = some m) :
    Spec.Lowering.eval binding params L M₀ (.get (.var "epilogue.tma_store_O.dim") (.lit 1)) =
      (m.dims[1]?).map (fun (d : Nat) => SrcValue.int (d : ℤ)) := by
  rw [eval_get_srcVar (arr := "epilogue.tma_store_O.dim") (full := "epilogue.tma_store_O.dim[1]") (k := 1) rfl rfl]
  unfold Spec.Lowering.srcVar
  have hb : binding "epilogue.tma_store_O.dim[1]" = some (.tensorMap ptxParam0.name 1984 (.dim 1) (.int .w32 false)) := rfl
  rw [hb]; dsimp only; rw [Option.bind_eq_bind, hp0_find]
  simp only [Option.bind_some, hp0_off, Nat.zero_add, hm, Option.bind_eq_bind]
  cases m.dims[1]? <;> rfl

private theorem eval_of_getElem?_nat {T : Type}
    {views : List (TensorLayout T)} {values : T}
    {L : Launch ℝ} {M₀ : Mem ℝ}
    (hlow : Spec.Lowering.lower ⟨views, binding⟩ values params L M₀)
    {k : Nat} {f : T → Nat} {e : Layout.Expr}
    (hk : views[k]? = some (@TensorLayout.mk T Nat .scalar inferInstance (fun x => f x) e none none none none none none false none none)) :
    (∀ r, Spec.Lowering.eval binding params L M₀ e ≠ some (.real r)) →
    Spec.Lowering.eval binding params L M₀ e = some (.int (f values : ℤ)) := by
  intro hnr
  have hv := hlow _ (List.mem_of_getElem? hk)
  dsimp only [Tolerance.Holds] at hv
  have h0 := hv ()
  change SrcValue.Same (if Spec.Lowering.absent (𝕜 := ℝ) (f values : Nat) = true then none else Spec.Lowering.eval binding params L M₀ e)
    (Spec.Lowering.srcValue (𝕜 := ℝ) (f values : Nat)) at h0
  simp only [Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false, Spec.Lowering.srcValue_nat, SrcValue.same_int] at h0
  rcases h0 with h1 | ⟨r, hr, _⟩
  · exact h1
  · exact absurd hr (hnr r)

private theorem eval_of_getElem?_grid0 {T : Type}
    {views : List (TensorLayout T)} {values : T}
    {L : Launch ℝ} {M₀ : Mem ℝ}
    (hlow : Spec.Lowering.lower ⟨views, binding⟩ values params L M₀)
    {k : Nat} {e : Fin 3 → Layout.Expr}
    (hk : views[k]? = some (@TensorLayout.mk T Bool (.dim 3 fun _ => .scalar) inferInstance (fun _ _ => true) e none none none none none none false none none)) :
    ∃ val, Spec.Lowering.eval binding params L M₀ (e ⟨0, by decide⟩) = some val ∧ val ≠ .int 0 := by
  have hv := hlow _ (List.mem_of_getElem? hk)
  dsimp only [Tolerance.Holds] at hv
  have h0 := hv ⟨⟨0, by decide⟩, ()⟩
  change SrcValue.Same (if Spec.Lowering.absent (𝕜 := ℝ) (true : Bool) = true then none else Spec.Lowering.eval binding params L M₀ (e ⟨0, by decide⟩))
    (Spec.Lowering.srcValue (𝕜 := ℝ) (true : Bool)) at h0
  simp only [Spec.Lowering.absent_bool, Bool.false_eq_true, ite_false, Spec.Lowering.srcValue_bool] at h0
  cases he : Spec.Lowering.eval binding params L M₀ (e ⟨0, by decide⟩) with
  | none => rw [he] at h0; cases h0
  | some val =>
    rw [he] at h0
    cases val with
    | int z => simp [SrcValue.Same] at h0; subst h0; exact ⟨.int 1, rfl, by decide⟩
    | real r => exact ⟨.real r, rfl, by intro h; cases h⟩
    | _ => cases h0

private theorem toInt_eq_of_s32 {L : Launch ℝ} {M₀ : Mem ℝ} {e : Layout.Expr} {name : String} {off : Nat} {z : ℤ}
    (hfit : MemIntFits L.param)
    (heq : Spec.Lowering.eval binding params L M₀ e = Spec.Lowering.srcVar binding params L name)
    (hb : binding name = some (.param ptxParam0.name off (.int .w32 true)))
    (h : (Spec.Lowering.eval binding params L M₀ e).bind SrcValue.toInt = some z) :
    Spec.Lowering.eval binding params L M₀ e = some (.int z) := by
  cases he : Spec.Lowering.eval binding params L M₀ e with
  | none => rw [he] at h; cases h
  | some v =>
    obtain ⟨_, _, _, _, hv⟩ := eval_param_s32_of_eval hfit heq hb he
    rw [he, hv] at h; simp [SrcValue.toInt] at h; rw [hv, h]

private theorem extract_params_raw
    (L : Launch ℝ) (M₀ : Mem ℝ) (sz : (memSpec (𝕜 := ℝ)).Sizes)
    (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz)
    (hSafe : (memSpec (𝕜 := ℝ)).pre L M₀ ∧ CudaLaunchFits (memSpec (𝕜 := ℝ)) L)
    (hL : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀) :
    ∃ (tot p376 p388 p96 klen : ℤ),
      MemRead.load L.param 2276 .w32 = some (.int tot) ∧
      0 ≤ tot ∧ tot < 2147483648 ∧ tot + (L.nctaid.x : ℤ) ≤ 2147483648 ∧
      MemRead.load L.param 376 .w64 = some (.int p376) ∧ 0 ≤ p376 ∧ p376 < 2 ^ 64 ∧
      MemRead.load L.param 388 .w32 = some (.int p388) ∧ 0 ≤ p388 ∧ p388 < 2147483648 ∧
      MemRead.load L.param 96 .w32 = some (.int p96) ∧ 0 ≤ p96 ∧ p96 < 2147483648 ∧
      klen = (if p376 = 0 then p96 else p388 * p96) ∧
      1 ≤ klen ∧ klen + 223 < 2147483648 := by
  have hfit : MemIntFits L.param := hL.2.2.2.2.2
  have hdescs : DescsLaid params binding tensorDescs L := hSafe.1.2.2.2.1
  have hcuda : CudaLaunchFits (memSpec (𝕜 := ℝ)) L := hSafe.2
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttnFwdSm90_spec] at hpre
  have hVarlen0 := eval_compile_int (L := L) (M₀ := M₀) (name := "Varlen") (z := 0) rfl
  have hSplit0  := eval_compile_int (L := L) (M₀ := M₀) (name := "Split") (z := 0) rfl
  have hPack0   := eval_compile_int (L := L) (M₀ := M₀) (name := "PackGQA") (z := 0) rfl
  have hApp0    := eval_compile_int (L := L) (M₀ := M₀) (name := "AppendKV") (z := 0) rfl
  have hCaus0   := eval_compile_int (L := L) (M₀ := M₀) (name := "Is_causal") (z := 0) rfl
  have hLoc0    := eval_compile_int (L := L) (M₀ := M₀) (name := "Is_local") (z := 0) rfl
  have hKbm128  := eval_compile_int (L := L) (M₀ := M₀) (name := "kBlockM") (z := 128) rfl
  have hCs0     := eval_get_compile (L := L) (M₀ := M₀) (arr := "CollectiveMainloop.ClusterShape") (full := "CollectiveMainloop.ClusterShape[0]") (k := 0) (z := 1) rfl rfl
  have hTile1   := eval_get_compile (L := L) (M₀ := M₀) (arr := "CollectiveMainloop.TileShape_MNK") (full := "CollectiveMainloop.TileShape_MNK[1]") (k := 1) (z := 224) rfl rfl
  have hlow := hpre.2
  -- Basic non-real facts for the s32 params we use
  have nr_Q0 := nr_of_param_s32 (L := L) (M₀ := M₀) hfit (eval_get_srcVar (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[0]") (k := 0) rfl rfl) (off := 8) rfl
  have nr_Q2 := nr_of_param_s32 (L := L) (M₀ := M₀) hfit (eval_get_srcVar (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[2]") (k := 2) rfl rfl) (off := 16) rfl
  have nr_Q3 := nr_of_param_s32 (L := L) (M₀ := M₀) hfit (eval_get_srcVar (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[3]") (k := 3) rfl rfl) (off := 20) rfl
  have nr_O0 := nr_of_param_s32 (L := L) (M₀ := M₀) hfit (eval_get_srcVar (arr := "epilogue.shape_O") (full := "epilogue.shape_O[0]") (k := 0) rfl rfl) (off := 1608) rfl
  have nr_K0 := nr_of_param_s32 (L := L) (M₀ := M₀) hfit (eval_get_srcVar (arr := "mainloop.shape_K") (full := "mainloop.shape_K[0]") (k := 0) rfl rfl) (off := 96) rfl
  have nr_pt1 := nr_of_param_s32 (L := L) (M₀ := M₀) hfit (eval_get_srcVar (arr := "mainloop.shape_pagetable") (full := "mainloop.shape_pagetable[1]") (k := 1) rfl rfl) (off := 388) rfl
  have nr_ns := nr_of_param_s32 (L := L) (M₀ := M₀) (e := .var "mainloop.num_splits") hfit rfl (off := 1520) rfl
  have nr_mb := nr_of_param_s32 (L := L) (M₀ := M₀) (e := .var "scheduler.m_block_divmod.divisor") hfit rfl (off := 2280) rfl
  have nr_hd := nr_of_param_s32 (L := L) (M₀ := M₀) (e := .var "scheduler.head_divmod.divisor") hfit rfl (off := 2292) rfl
  have nr_tot := nr_of_param_s32 (L := L) (M₀ := M₀) (e := .var "scheduler.total_blocks") hfit rfl (off := 2276) rfl
  have nr_sm := nr_of_param_s32 (L := L) (M₀ := M₀) (e := .var "hw_info.sm_count") hfit rfl (off := 2244) rfl
  -- 1. B = shape_Q[3] ≥ 0, H = shape_Q[2] ≥ 0 from views 24, 25
  have hQ3_ev : Spec.Lowering.eval binding params L M₀ (.get (.var "mainloop.shape_Q") (.lit 3)) = some (.int (sz.B : ℤ)) := by
    have h := eval_of_getElem?_nat hlow (k := 24) rfl (by rw [eval_ite_zero hVarlen0]; exact nr_Q3)
    rw [eval_ite_zero hVarlen0] at h; exact h
  have hQ2_ev : Spec.Lowering.eval binding params L M₀ (.get (.var "mainloop.shape_Q") (.lit 2)) = some (.int ((sz.Hk * sz.G : Nat) : ℤ)) :=
    eval_of_getElem?_nat hlow (k := 25) rfl nr_Q2
  -- 2. num_splits = 1 from view 62
  have ⟨v62, hv62, hv62ne⟩ := eval_of_getElem?_holds hlow (k := 62) rfl
  rw [eval_ite_zero hSplit0] at hv62
  obtain ⟨ns, one, hns_ti, hone_ti, hns_eq⟩ := eval_cmp_eq_of_nr nr_ns (nr_of_lit 1) hv62 hv62ne
  simp only [Spec.Lowering.eval, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hone_ti
  subst hone_ti; subst hns_eq
  have hns_ev := toInt_eq_of_s32 hfit (name := "mainloop.num_splits") (off := 1520) rfl rfl hns_ti
  -- 3. shape_Q[0] = shape_O[0] = tma_store_O.dim[1] ≥ 0 from views 44, 49
  have ⟨v44, hv44, hv44ne⟩ := eval_of_getElem?_holds hlow (k := 44) rfl
  have ⟨⟨v44a, hv44a, hv44ane⟩, _⟩ := eval_and_extract hv44 hv44ne
  obtain ⟨o0, q0, ho0_ti, hq0_ti, ho0_eq⟩ := eval_cmp_eq_of_nr nr_O0 nr_Q0 hv44a hv44ane
  have ho0_ev := toInt_eq_of_s32 hfit (eval_get_srcVar (arr := "epilogue.shape_O") (full := "epilogue.shape_O[0]") (k := 0) rfl rfl) (off := 1608) rfl ho0_ti
  have hq0_ev := toInt_eq_of_s32 hfit (eval_get_srcVar (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[0]") (k := 0) rfl rfl) (off := 8) rfl hq0_ti
  have ⟨v49, hv49, hv49ne⟩ := eval_of_getElem?_holds hlow (k := 49) rfl
  rw [eval_ite_zero hVarlen0, eval_ite_zero hSplit0, eval_ite_zero hPack0] at hv49
  have ⟨vd1, hvd1, hvd1ne⟩ := eval_mem_extractConjs _ v49 hv49 hv49ne
    (.eq (.get (.var "epilogue.tma_store_O.dim") (.lit 1)) (.get (.var "epilogue.shape_O") (.lit 0)))
    (by simp [extractConjs, Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq])
  have hmO : ∃ m, L.tmaps 1984 = some m := by
    have hmem : ∃ td, ("epilogue.tma_store_O", td) ∈ tensorDescs := by simp [tensorDescs]
    obtain ⟨td, htd⟩ := hmem
    have hb : binding "epilogue.tma_store_O" = some (.tensorMap ptxParam0.name 1984 .base (.pointer (.float .bf16))) := rfl
    obtain ⟨m, hm, _⟩ := hdescs ("epilogue.tma_store_O", td) htd ptxParam0.name 1984 (.float .bf16) hb ptxParam0 hp0_mem rfl
    rw [hp0_off, Nat.zero_add] at hm; exact ⟨m, hm⟩
  obtain ⟨mO, hmO⟩ := hmO
  have nr_d1 : ∀ r, Spec.Lowering.eval binding params L M₀ (.get (.var "epilogue.tma_store_O.dim") (.lit 1)) ≠ some (.real r) := by
    intro r h; rw [eval_tmap_dim1 hmO] at h; cases mO.dims[1]? <;> simp at h
  obtain ⟨d1, o0', hd1_ti, ho0'_ti, hd1_eq⟩ := eval_cmp_eq_of_nr nr_d1 nr_O0 hvd1 hvd1ne
  rw [eval_tmap_dim1 hmO] at hd1_ti
  have hq0_nn : 0 ≤ q0 := by
    cases hdm : mO.dims[1]? with
    | none => rw [hdm] at hd1_ti; cases hd1_ti
    | some d =>
      rw [hdm] at hd1_ti; simp only [Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hd1_ti
      rw [ho0_ev] at ho0'_ti; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ho0'_ti
      omega
  -- 4. gridDim.x = hw_info.sm_count from view 73
  have ⟨vgx, hvgx, hvgxne⟩ := eval_of_getElem?_grid0 hlow (k := 73) rfl
  have hgx_val : Spec.Lowering.eval binding params L M₀ (.var "gridDim.x") = some (.int (L.nctaid.x : ℤ)) := by
    have hb : binding "gridDim.x" = some (.sreg .nctaidX) := rfl
    simp only [Spec.Lowering.eval, Spec.Lowering.srcVar, hb]; rfl
  obtain ⟨gx, smc, hgx_ti, hsmc_ti, hgx_eq_smc⟩ := eval_cmp_eq_of_nr (nr_of_int hgx_val)
    (by rw [eval_ite_zero hVarlen0, eval_ite_zero hSplit0]; exact nr_sm) hvgx hvgxne
  rw [hgx_val] at hgx_ti; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at hgx_ti
  rw [eval_ite_zero hVarlen0, eval_ite_zero hSplit0] at hsmc_ti
  have hsmc_ev := toInt_eq_of_s32 hfit (name := "hw_info.sm_count") (off := 2244) rfl rfl hsmc_ti
  have hsmc_eq : Spec.Lowering.eval binding params L M₀ (.var "hw_info.sm_count") = some (.int (L.nctaid.x : ℤ)) := by
    rw [hsmc_ev, ← hgx_eq_smc, hgx_ti]
  -- 5. Scheduler total_blocks ≥ 0 and total_blocks + sm_count ≤ 2^31 from views 66, 71
  have ⟨v66, hv66, hv66ne⟩ := eval_of_getElem?_holds hlow (k := 66) rfl
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq, Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.div_eq,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hv66
  rw [eval_ite_zero hVarlen0, eval_ite_zero hSplit0] at hv66
  have ⟨⟨v66a, hv66a, hv66ane⟩, ⟨v66b, hv66b, hv66bne⟩⟩ := eval_and_extract hv66 hv66ne
  rw [eval_ite_zero hCaus0, eval_ite_zero hLoc0] at hv66b
  have ⟨⟨v66h, hv66h, hv66hne⟩, ⟨v66r, hv66r, hv66rne⟩⟩ := eval_and_extract hv66b hv66bne
  have ⟨_, ⟨v66t, hv66t, hv66tne⟩⟩ := eval_and_extract hv66r hv66rne
  obtain ⟨mb, mbRhs, hmb_ti, hmbR_ti, hmb_eq⟩ := eval_cmp_eq_of_nr nr_mb (nr_of_mul nr_of_div (nr_of_int hCs0)) hv66a hv66ane
  have hmb_ev := toInt_eq_of_s32 hfit (name := "scheduler.m_block_divmod.divisor") (off := 2280) rfl rfl hmb_ti
  have hmb_nn : 0 ≤ mb := by
    have hpack1 : Spec.Lowering.eval binding params L M₀ (.ite (.var "PackGQA")
        (.div (.sub (.add (.get (.var "mainloop.shape_Q") (.lit 2)) (.get (.var "mainloop.shape_K") (.lit 2))) (.lit 1))
          (.get (.var "mainloop.shape_K") (.lit 2))) (.lit 1)) = some (.int 1) := by
      rw [eval_ite_zero hPack0]; rfl
    have h1 := eval_mul_ints hq0_ev hpack1
    have h2 := eval_add_ints h1 hKbm128
    have h3 := eval_sub_ints h2 (show Spec.Lowering.eval binding params L M₀ (.lit 1) = some (.int 1) from rfl)
    have h4 := eval_div_ints h3 hKbm128 (by decide)
    have h5 := eval_add_ints h4 hCs0
    have h6 := eval_sub_ints h5 (show Spec.Lowering.eval binding params L M₀ (.lit 1) = some (.int 1) from rfl)
    have h7 := eval_div_ints h6 hCs0 (by decide)
    have h8 := eval_mul_ints h7 hCs0
    rw [h8] at hmbR_ti; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at hmbR_ti
    have htd1 : (q0 * 1 + 128 - 1).tdiv 128 ≥ 0 := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    have htd2 : ((q0 * 1 + 128 - 1).tdiv 128 + 1 - 1).tdiv 1 ≥ 0 := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  obtain ⟨hd, hdRhs, hhd_ti, hhdR_ti, hhd_eq⟩ := eval_cmp_eq_of_nr nr_hd (nr_of_mul (by rw [eval_ite_zero hPack0]; exact nr_Q2) nr_ns) hv66h hv66hne
  have hhd_ev := toInt_eq_of_s32 hfit (name := "scheduler.head_divmod.divisor") (off := 2292) rfl rfl hhd_ti
  have hhd_nn : 0 ≤ hd := by
    obtain ⟨a1, a2, ha1, ha2, haeq⟩ := eval_mul_toInt hhdR_ti
    rw [eval_ite_zero hPack0, hQ2_ev] at ha1; injection ha1 with h1; injection h1 with h1; subst h1
    rw [hns_ev] at ha2; injection ha2 with h2; injection h2 with h2; subst h2
    omega
  obtain ⟨totS, totRhs, htot_ti, htotR_ti, htot_eq⟩ := eval_cmp_eq_of_nr nr_tot (nr_of_mul (nr_of_mul nr_mb nr_hd) nr_Q3) hv66t hv66tne
  have htot_ev := toInt_eq_of_s32 hfit (name := "scheduler.total_blocks") (off := 2276) rfl rfl htot_ti
  have htotS_nn : 0 ≤ totS := by
    obtain ⟨a1, a2, ha1, ha2, haeq⟩ := eval_mul_toInt htotR_ti
    obtain ⟨b1, b2, hb1, hb2, hbeq⟩ := eval_mul_toInt (by rw [ha1]; rfl)
    rw [hmb_ev] at hb1; injection hb1 with h1; injection h1 with h1; subst h1
    rw [hhd_ev] at hb2; injection hb2 with h2; injection h2 with h2; subst h2
    rw [hQ3_ev] at ha2; injection ha2 with h3; injection h3 with h3; subst h3
    rw [htot_eq, haeq, hbeq]; exact mul_nonneg (mul_nonneg hmb_nn hhd_nn) (Nat.cast_nonneg _)
  obtain ⟨tot, hload_tot, htot0, htot32, htot_val⟩ :=
    eval_param_s32_of_eval hfit (name := "scheduler.total_blocks") (off := 2276) rfl rfl htot_ev
  injection htot_val with htot_s
  have htot_lt31 : tot < 2147483648 := by split_ifs at htot_s <;> omega
  have htot_eq_totS : tot = totS := by split_ifs at htot_s <;> omega
  have ⟨v71, hv71, hv71ne⟩ := eval_of_getElem?_holds hlow (k := 71) rfl
  rw [eval_ite_zero hVarlen0, eval_ite_zero hSplit0] at hv71
  obtain ⟨lhs71, rhs71, hlhs71, hrhs71, hle71⟩ := eval_cmp_le_of_nr (nr_of_add nr_tot nr_sm) (nr_of_lit 2147483648) hv71 hv71ne
  obtain ⟨t71, s71, ht71, hs71, hadd71⟩ := eval_add_toInt hlhs71
  rw [htot_ev] at ht71; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ht71; subst ht71
  rw [hsmc_eq] at hs71; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at hs71; subst hs71
  simp only [Spec.Lowering.eval, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hrhs71; subst hrhs71
  have htot_sm : tot + (L.nctaid.x : ℤ) ≤ 2147483648 := by
    have := hadd71 ⟨htot_ev, hsmc_eq⟩; omega
  -- 6. p96, p388 nonneg from view 41, and p376 + klen bounds from view 42
  have ⟨v41, hv41, hv41ne⟩ := eval_of_getElem?_holds hlow (k := 41) rfl
  have ⟨⟨v41a, hv41a, hv41ane⟩, ⟨v41b, hv41b, hv41bne⟩⟩ := eval_and_extract hv41 hv41ne
  obtain ⟨z0a, k0S, hz0a, hk0_ti, hk0_nn⟩ := eval_cmp_le_of_nr (nr_of_lit 0) nr_K0 hv41a hv41ane
  simp only [Spec.Lowering.eval, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hz0a; subst hz0a
  have hk0_ev := toInt_eq_of_s32 hfit (eval_get_srcVar (arr := "mainloop.shape_K") (full := "mainloop.shape_K[0]") (k := 0) rfl rfl) (off := 96) rfl hk0_ti
  obtain ⟨p96, hload_96, hp96_0, hp96_32, hp96_v⟩ :=
    eval_param_s32_of_eval hfit (eval_get_srcVar (arr := "mainloop.shape_K") (full := "mainloop.shape_K[0]") (k := 0) rfl rfl) (off := 96) rfl hk0_ev
  injection hp96_v with hp96_s
  have hp96_lt31 : p96 < 2147483648 := by split_ifs at hp96_s <;> omega
  have hp96_eq : p96 = k0S := by split_ifs at hp96_s <;> omega
  obtain ⟨z0b, pt1S, hz0b, hpt1_ti, hpt1_nn⟩ := eval_cmp_le_of_nr (nr_of_lit 0) nr_pt1 hv41b hv41bne
  simp only [Spec.Lowering.eval, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hz0b; subst hz0b
  have hpt1_ev := toInt_eq_of_s32 hfit (eval_get_srcVar (arr := "mainloop.shape_pagetable") (full := "mainloop.shape_pagetable[1]") (k := 1) rfl rfl) (off := 388) rfl hpt1_ti
  obtain ⟨p388, hload_388, hp388_0, hp388_32, hp388_v⟩ :=
    eval_param_s32_of_eval hfit (eval_get_srcVar (arr := "mainloop.shape_pagetable") (full := "mainloop.shape_pagetable[1]") (k := 1) rfl rfl) (off := 388) rfl hpt1_ev
  injection hp388_v with hp388_s
  have hp388_lt31 : p388 < 2147483648 := by split_ifs at hp388_s <;> omega
  have hp388_eq : p388 = pt1S := by split_ifs at hp388_s <;> omega
  -- view 42: 0 < klen ∧ klen + 223 < 2^31
  have ⟨v42, hv42, hv42ne⟩ := eval_of_getElem?_holds hlow (k := 42) rfl
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq, Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.div_eq,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hv42
  rw [eval_ite_zero hVarlen0, eval_ite_zero hSplit0, eval_ite_zero hCaus0, eval_ite_zero hLoc0] at hv42
  have ⟨⟨v42a, hv42a, hv42ane⟩, ⟨v42b, hv42b, hv42bne⟩⟩ := eval_and_extract hv42 hv42ne
  have nr_kl : ∀ r, Spec.Lowering.eval binding params L M₀ (.add
      (.ite (.var "mainloop.ptr_pagetable")
        (.mul (.get (.var "mainloop.shape_K") (.lit 0)) (.get (.var "mainloop.shape_pagetable") (.lit 1)))
        (.get (.var "mainloop.shape_K") (.lit 0)))
      (.ite (.var "AppendKV") (.get (.var "mainloop.shape_K_new") (.lit 0)) (.lit 0))) ≠ some (.real r) :=
    nr_of_add (nr_of_ite (nr_of_mul nr_K0 nr_pt1) nr_K0) (by rw [eval_ite_zero hApp0]; exact nr_of_lit 0)
  obtain ⟨z0c, kl1, hz0c, hkl1_ti, hkl1_pos⟩ := eval_cmp_lt_of_nr (nr_of_lit 0) nr_kl hv42a hv42ane
  simp only [Spec.Lowering.eval, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hz0c; subst hz0c
  obtain ⟨kl2, lim2, hkl2_ti, hlim2_ti, hkl2_lt⟩ := eval_cmp_lt_of_nr
    (nr_of_sub (nr_of_add nr_kl (nr_of_int hTile1)) (nr_of_lit 1)) (nr_of_lit 2147483648) hv42b hv42bne
  simp only [Spec.Lowering.eval, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hlim2_ti; subst hlim2_ti
  -- From `hcuda`, `mainloop.ptr_pagetable` at offset 376 is loaded as `.int p376`!
  obtain ⟨p376, h376_cell, hp376_0, hp376_64⟩ :=
    hcuda.2.2.2.2 "mainloop.ptr_pagetable" ptxParam0.name 376 (.pointer (.int .w32 true)) rfl ptxParam0 hp0_mem rfl .w64 rfl
  rw [hp0_off, Nat.zero_add] at h376_cell
  have hload_376 : MemRead.load L.param 376 .w64 = some (.int p376) := by
    unfold MemRead.load; rw [h376_cell]; rfl
  have hpt_ev : Spec.Lowering.eval binding params L M₀ (.var "mainloop.ptr_pagetable") =
      some (.pointer p376 (.int .w32 true)) := by
    unfold Spec.Lowering.eval Spec.Lowering.srcVar
    have hb : binding "mainloop.ptr_pagetable" = some (.param ptxParam0.name 376 (.pointer (.int .w32 true))) := rfl
    rw [hb]; dsimp only; rw [Option.bind_eq_bind, hp0_find]
    simp only [Option.bind_some, Spec.Lowering.read]
    have hnn : ¬ ((ptxParam0.offset : ℤ) + ((376 : Nat) : ℤ) < 0) := by rw [hp0_off]; omega
    have htn : ((ptxParam0.offset : ℤ) + ((376 : Nat) : ℤ)).toNat = 376 := by rw [hp0_off]; omega
    rw [if_neg hnn, htn]
    simp only [SrcType.ptxWidth, Option.bind_some, hload_376, SrcType.decode]
  have hklBase_ev : Spec.Lowering.eval binding params L M₀ (.ite (.var "mainloop.ptr_pagetable")
      (.mul (.get (.var "mainloop.shape_K") (.lit 0)) (.get (.var "mainloop.shape_pagetable") (.lit 1)))
      (.get (.var "mainloop.shape_K") (.lit 0))) = some (.int (if p376 = 0 then p96 else p388 * p96)) := by
    rw [eval_ite_ptr hpt_ev]
    by_cases hpz : p376 = 0
    · rw [if_pos hpz, if_pos hpz, hk0_ev, hp96_eq]
    · rw [if_neg hpz, if_neg hpz, eval_mul_ints hk0_ev hpt1_ev, hp96_eq, hp388_eq]
      congr 2; ring
  have happ_ev : Spec.Lowering.eval binding params L M₀ (.ite (.var "AppendKV")
      (.get (.var "mainloop.shape_K_new") (.lit 0)) (.lit 0)) = some (.int 0) := by
    rw [eval_ite_zero hApp0]; rfl
  have hkl1_ev_val : Spec.Lowering.eval binding params L M₀ (.add
      (.ite (.var "mainloop.ptr_pagetable")
        (.mul (.get (.var "mainloop.shape_K") (.lit 0)) (.get (.var "mainloop.shape_pagetable") (.lit 1)))
        (.get (.var "mainloop.shape_K") (.lit 0)))
      (.ite (.var "AppendKV") (.get (.var "mainloop.shape_K_new") (.lit 0)) (.lit 0))) =
      some (.int (if p376 = 0 then p96 else p388 * p96)) := by
    have h := eval_add_ints hklBase_ev happ_ev
    simpa only [add_zero] using h
  rw [hkl1_ev_val] at hkl1_ti; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at hkl1_ti
  have hkl2_ev := eval_sub_ints (eval_add_ints hkl1_ev_val hTile1) (show Spec.Lowering.eval binding params L M₀ (.lit 1) = some (.int 1) from rfl)
  rw [hkl2_ev] at hkl2_ti; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at hkl2_ti
  exact ⟨tot, p376, p388, p96, (if p376 = 0 then p96 else p388 * p96),
    hload_tot, htot0, htot_lt31, htot_sm, hload_376, hp376_0, hp376_64,
    hload_388, hp388_0, hp388_lt31, hload_96, hp96_0, hp96_lt31, rfl, by omega, by omega⟩


theorem baseEnv_of_safe
    (L : Launch ℝ) (M₀ : Mem ℝ) (sz : (memSpec (𝕜 := ℝ)).Sizes)
    (s : (memSpec (𝕜 := ℝ)).State sz) (i : (memSpec (𝕜 := ℝ)).In sz)
    (cuts : CutVal) (cid : Dim3)
    (hSafe : FwdSafe L M₀ sz)
    (hL : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hcid : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z) :
    ∃ P : FwdParams,
      (∀ t < 384, BaseEnv P (cutThreadEnv cuts L cid t)) ∧
      (∀ t < 384, cutThreadEnv cuts L cid t .tid = some (.int (t : ℤ))) := by
  obtain ⟨tot, p376, p388, p96, klen,
    hload_tot, htot0, htot31, htot_sm,
    hload_376, hp376_0, hp376_64,
    hload_388, hp388_0, hp388_31,
    hload_96, hp96_0, hp96_31,
    hklen_eq, hklen_pos, hklen_lt⟩ := extract_params_raw L M₀ sz s i hSafe hL hpre
  have htm := htmaps_of_checkTmapValsLaid (cid := cid) (cuts := cuts) hSafe.1.2.2.2.1 tmap_vals_laid
  have htm448 : cutThreadEnv cuts L cid 0 (.tmapBytes 448) = some (.int 16384) := htm (448, 16384) (by simp [tmapVals])
  have htm640 : cutThreadEnv cuts L cid 0 (.tmapBytes 640) = some (.int 28672) := htm (640, 28672) (by simp [tmapVals])
  have htm832 : cutThreadEnv cuts L cid 0 (.tmapBytes 832) = some (.int 28672) := htm (832, 28672) (by simp [tmapVals])
  have hncta31 : L.nctaid.x < 2147483648 := by have := hL.2.2.1; omega
  let P : FwdParams :=
    { ctaidX := cid.x
      nctaidX := L.nctaid.x
      totalTiles := tot.toNat
      p376 := p376
      p388 := p388
      p96 := p96
      klen := klen.toNat
      T := if cid.x < tot.toNat then (tot.toNat - cid.x + L.nctaid.x - 1) / L.nctaid.x else 0
      N := (klen.toNat + 223) / 224
      hcid_lt := hcid.1
      hncta_lt := hncta31
      htot_lt := by omega
      hsum_le := by omega
      hp376_r := ⟨hp376_0, hp376_64⟩
      hp388_r := ⟨hp388_0, hp388_31⟩
      hp96_r := ⟨hp96_0, hp96_31⟩
      hklen_eq := by omega
      hklen_pos := by omega
      hklen_lt := by omega
      hT_def := rfl
      hN_def := rfl }
  refine ⟨P, fun t _ => ?_, fun t _ => rfl⟩
  exact
    { hctaid := rfl
      hncta  := rfl
      htot   := by
        change MemRead.load L.param 2276 .w32 = some (.int (tot.toNat : ℤ))
        rw [hload_tot, Int.toNat_of_nonneg htot0]
      hp376  := hload_376
      hp388  := hload_388
      hp96   := hload_96
      htm448 := htm448
      htm640 := htm640
      htm832 := htm832 }

/-! ## 6. Master Deadlock-Freedom Certificates -/

/-- All six `SyncModel` conditions (`WellNumberedHB`) hold across every valid launch and CTA. -/
theorem dlf_six_conditions :
    summary.AllCtasConditionsHoldHB (memSpec (𝕜 := ℝ)) params binding FwdSafe := by
  intro L M₀ sz s i cuts cid hSafe hL _ _ hpre _ hcid
  obtain ⟨P, hbAll, htidAll⟩ := baseEnv_of_safe L M₀ sz s i cuts cid hSafe hL hpre hcid
  exact dlf_conditions_of_params thm_groups_all hbAll htidAll

/-- Master kernel-instantiated Deadlock-Freedom & Termination certificate. -/
theorem dlf_all_ctas :
    summary.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding FwdSafe :=
  DlfSummary.allCtasDeadlockFree_of_conditionsHB dlf_six_conditions

#print axioms dlf_six_conditions
#print axioms dlf_all_ctas

end FA_3.FlashAttnFwdSm90.«8a3789d9a6».DLF

import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DRF.Summary
import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DLF.Certificate
import Reconstruct.DlfDrf.LoopDrf

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf PtxSem.Symbolic.Reconstruct.DlfDrf.DlfSummary
open FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF
open FA_3.FlashAttnFwdSm90.«8a3789d9a6».DLF (FwdSafe FwdParams BaseEnv ACtx AVal evalA evalAC ACtxMatches EnvMatches
  evalA_sound evalCarried_summary_eq baseEnv_of_safe thm_groups_all eval_threads_eq groupIdxOfTid
  splitAtLoop isNoopOp baseEnv_iterListEnv envMatches_of_base stripR stripR3 foldl_append_pairs
  thm_groups_find headR innerR tailR preR postR copyHeadR copyInnerR progOfGi progOfGi_groupIdxOfTid
  evalIntExt_of_evalA splitAtLoop_sound mkLin mkLin_isExact mkLin_evalZ)

namespace FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF.TaggedHb

private theorem find?_of_findIdx? {α : Type} {p : α → Bool} {xs : List α} {i : Nat}
    (h : xs.findIdx? p = some i) : xs.find? p = xs[i]? := by
  induction xs generalizing i with
  | nil => simp [List.findIdx?_nil] at h
  | cons hd tl ih =>
    rw [List.findIdx?_cons] at h
    cases hp : p hd with
    | true =>
      simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h; simp [List.find?, hp]
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : tl.findIdx? p with
      | none => rw [ht] at h; cases h
      | some j =>
        rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        simp [List.find?, hp, ih ht]

abbrev dSum : DlfSummary := FA_3.FlashAttnFwdSm90.«8a3789d9a6».DLF.summary

def opEmitCount : SyncOpSym → Nat
  | .barSyncAt _ _ => 2
  | .barSyncNum _ _ => 2
  | .mbarExpectTx _ _ => 0
  | .wgCommit _ => 0
  | .warpCollective _ _ => 0
  | .warpSyncNum _ _ => 0
  | _ => 1

def opHasCopy : SyncOpSym → Bool
  | .tmaLoad _ _ => true
  | .cpIssue _ _ => true
  | .tmaLoadAt _ _ _ => true
  | .tmaLoadDyn _ _ _ => true
  | _ => false

def opIsSym : SyncOpSym → Bool
  | .barSync _ _ => true
  | _ => false

def checkPlaces (ctx : ACtx) : List SyncItemSummary → List (Nat × Nat × Bool) → List Nat → Bool
  | [], [], [] => true
  | .op _ place grd op _ :: rest, exP, exC =>
    if isNoopOp op then checkPlaces ctx rest exP exC
    else if opIsSym op then false
    else match evalAC ctx grd with
      | some (.const 0) => checkPlaces ctx rest exP exC
      | some (.const 1) =>
        match exP with
        | (p, c, rel) :: pRest =>
          if place == p && opEmitCount op == c && op.ctaReleasing == rel then
            if opHasCopy op then
              match exC with
              | pc :: cRest => place == pc && checkPlaces ctx rest pRest cRest
              | [] => false
            else checkPlaces ctx rest pRest exC
          else false
        | [] => false
      | _ => false
  | _, _, _ => false

def checkPlacesPre : List SyncItemSummary → List (Nat × Nat) → Bool
  | [], [] => true
  | .op _ place grd op _ :: rest, exP =>
    if isNoopOp op then checkPlacesPre rest exP
    else if opIsSym op || opHasCopy op then false
    else match grd with
      | .const 0 => checkPlacesPre rest exP
      | .const 1 =>
        match exP with
        | (p, c) :: pRest => place == p && opEmitCount op == c && op.ctaReleasing && checkPlacesPre rest pRest
        | [] => false
      | _ => false
  | _, _ => false

def l0Place (gi : Nat) : Nat :=
  if gi == 0 then 53 else if gi == 1 then 31 else if gi == 3 || gi == 4 then 27 else 26

def l1Place (gi : Nat) : Nat :=
  if gi == 0 then 19 else if gi == 1 then 5 else if gi == 2 then 2
  else if gi == 3 || gi == 5 then 22 else 20

def placesPre (gi : Nat) : List (Nat × Nat) :=
  if gi == 0 then [(51, 2)]
  else if gi == 1 then [(29, 2)]
  else if gi == 2 then [(24, 2)]
  else if gi == 3 || gi == 4 then [(24, 2), (25, 1), (26, 1)]
  else [(24, 2), (25, 1)]

def placesHead (gi : Nat) (s0 : Nat) : List (Nat × Nat) :=
  if gi == 0 then
    [(2 + s0, 1), (4 + s0, 1), (6 + s0, 1),
     (8 + s0, 1), (10 + s0, 1), (12 + s0, 1),
     (14, 2), (16, 1), (17, 1), (18, 1)]
  else if gi == 1 then [(2, 2), (4, 1)]
  else if gi == 2 then [(1, 1)]
  else if gi == 3 || gi == 5 then [(1, 1), (2 + s0, 1), (11, 1), (14, 1), (16 + s0, 1)]
  else [(1, 1), (2 + s0, 1), (11, 1), (14, 1)]

def copyPlacesHead (gi : Nat) (s0 : Nat) : List Nat :=
  if gi == 0 then [6 + s0, 12 + s0, 17] else []

def placesInner (gi : Nat) (sCur sNext : Nat) : List (Nat × Nat) :=
  if gi == 0 then
    [(sNext, 1), (2 + sNext, 1), (4 + sNext, 1),
     (6 + sNext, 1), (8 + sNext, 1), (10 + sNext, 1),
     (12 + sCur, 1), (14 + sCur, 1), (16 + sCur, 1), (18, 2), (19 + sCur, 1)]
  else if gi == 1 || gi == 2 then
    [(sCur, 1), (2 + sCur, 1), (4 + sCur, 1), (6, 2)]
  else if gi == 3 then
    [(sNext, 1), (2, 2), (10, 1), (13 + sCur, 1), (28, 1), (31, 1), (32, 1), (34 + sNext, 1), (40, 1), (42 + sCur, 1)]
  else if gi == 4 then
    [(sNext, 1), (2, 2), (10, 1), (13 + sCur, 1), (28, 1), (31, 1), (32, 1), (38, 1), (40 + sCur, 1)]
  else if gi == 5 then
    [(0, 2), (8, 1), (24, 1), (27, 1), (28, 1), (30 + sNext, 1), (36, 1), (38 + sCur, 1)]
  else
    [(0, 2), (8, 1), (24, 1), (27, 1), (28, 1), (34, 1), (36 + sCur, 1)]

def copyPlacesInner (gi : Nat) (sNext : Nat) : List Nat :=
  if gi == 0 then [4 + sNext, 10 + sNext] else []

def placesTail (gi : Nat) (sL : Nat) : List (Nat × Nat) :=
  if gi == 0 then [(20 + sL, 1), (22 + sL, 1), (24 + sL, 1), (26, 2), (27 + sL, 1)]
  else if gi == 1 then [(6 + sL, 1), (8 + sL, 1), (10 + sL, 1), (12, 2)]
  else if gi == 2 then [(3 + sL, 1), (5 + sL, 1), (7 + sL, 1), (9, 2)]
  else if gi == 3 || gi == 5 then [(23, 1), (24 + sL, 1), (39, 1), (46, 1), (48 + sL, 1), (82, 2), (83, 1)]
  else if gi == 4 || gi == 6 then [(21, 1), (22 + sL, 1), (37, 1), (44, 1), (46 + sL, 1), (80, 2), (81, 1)]
  else if gi == 7 then [(21, 1), (22 + sL, 1), (37, 1), (44, 1), (46 + sL, 1), (80, 2), (81, 1), (84, 2), (86, 1)]
  else [(21, 1), (22 + sL, 1), (37, 1), (44, 1), (46 + sL, 1), (80, 2), (81, 1), (84, 2)]

def placesPost (gi : Nat) (sEnd : Nat) : List (Nat × Nat) :=
  let sOth := 1 - sEnd
  if gi == 0 then
    [(54, 1), (57 + sEnd, 1), (59 + sOth, 1), (61 + sEnd, 1), (63 + sOth, 1), (65 + sEnd, 1), (67 + sOth, 1)]
  else if gi == 1 then [(32, 1)]
  else if gi == 2 then [(27, 1)]
  else []

def placesHeadRel (gi : Nat) (s0 : Nat) : List (Nat × Nat × Bool) :=
  if gi == 0 then
    [(2 + s0, 1, true), (4 + s0, 1, true), (6 + s0, 1, false),
     (8 + s0, 1, true), (10 + s0, 1, true), (12 + s0, 1, false),
     (14, 2, true), (16, 1, true), (17, 1, false), (18, 1, true)]
  else if gi == 1 then [(2, 2, true), (4, 1, true)]
  else if gi == 2 then [(1, 1, true)]
  else if gi == 3 || gi == 5 then [(1, 1, true), (2 + s0, 1, true), (11, 1, false), (14, 1, true), (16 + s0, 1, true)]
  else [(1, 1, true), (2 + s0, 1, true), (11, 1, false), (14, 1, true)]

def placesInnerRel (gi : Nat) (sCur sNext : Nat) : List (Nat × Nat × Bool) :=
  if gi == 0 then
    [(sNext, 1, true), (2 + sNext, 1, true), (4 + sNext, 1, false),
     (6 + sNext, 1, true), (8 + sNext, 1, true), (10 + sNext, 1, false),
     (12 + sCur, 1, true), (14 + sCur, 1, true), (16 + sCur, 1, true), (18, 2, true), (19 + sCur, 1, true)]
  else if gi == 1 || gi == 2 then
    [(sCur, 1, true), (2 + sCur, 1, true), (4 + sCur, 1, true), (6, 2, true)]
  else if gi == 3 then
    [(sNext, 1, true), (2, 2, true), (10, 1, false), (13 + sCur, 1, true), (28, 1, false), (31, 1, true), (32, 1, true), (34 + sNext, 1, true), (40, 1, true), (42 + sCur, 1, true)]
  else if gi == 4 then
    [(sNext, 1, true), (2, 2, true), (10, 1, false), (13 + sCur, 1, true), (28, 1, false), (31, 1, true), (32, 1, true), (38, 1, true), (40 + sCur, 1, true)]
  else if gi == 5 then
    [(0, 2, true), (8, 1, false), (24, 1, false), (27, 1, true), (28, 1, true), (30 + sNext, 1, true), (36, 1, true), (38 + sCur, 1, true)]
  else
    [(0, 2, true), (8, 1, false), (24, 1, false), (27, 1, true), (28, 1, true), (34, 1, true), (36 + sCur, 1, true)]

def placesTailRel (gi : Nat) (sL : Nat) : List (Nat × Nat × Bool) :=
  if gi == 0 then [(20 + sL, 1, true), (22 + sL, 1, true), (24 + sL, 1, true), (26, 2, true), (27 + sL, 1, true)]
  else if gi == 1 then [(6 + sL, 1, true), (8 + sL, 1, true), (10 + sL, 1, true), (12, 2, true)]
  else if gi == 2 then [(3 + sL, 1, true), (5 + sL, 1, true), (7 + sL, 1, true), (9, 2, true)]
  else if gi == 3 || gi == 5 then [(23, 1, true), (24 + sL, 1, true), (39, 1, false), (46, 1, true), (48 + sL, 1, true), (82, 2, true), (83, 1, true)]
  else if gi == 4 || gi == 6 then [(21, 1, true), (22 + sL, 1, true), (37, 1, false), (44, 1, true), (46 + sL, 1, true), (80, 2, true), (81, 1, true)]
  else if gi == 7 then [(21, 1, true), (22 + sL, 1, true), (37, 1, false), (44, 1, true), (46 + sL, 1, true), (80, 2, true), (81, 1, true), (84, 2, true), (86, 1, true)]
  else [(21, 1, true), (22 + sL, 1, true), (37, 1, false), (44, 1, true), (46 + sL, 1, true), (80, 2, true), (81, 1, true), (84, 2, true)]

def placesAllRel (ps : List (Nat × Nat)) : List (Nat × Nat × Bool) :=
  ps.map fun (p, c) => (p, c, true)

def checkGroupPlaces (gi : Nat) : Bool :=
  match dSum.groups[gi]? with
  | none => false
  | some g =>
    match splitAtLoop g.items with
    | none => false
    | some (pre, d0, grd0, trp0, body0, post) =>
      let p0ok := match g.items.drop pre.length with
        | .loop 0 _ pl0 _ _ _ _ :: _ => pl0 == l0Place gi
        | _ => false
      d0 == 0 && p0ok &&
      ([false, true].all fun isT0 =>
       [false, true].all fun isN1 =>
       [0, 1].all fun nMod2 =>
         if isN1 && nMod2 != 1 then true
         else
           let ctx : ACtx := { isT0 := isT0, isN1 := isN1, hasNMod4 := false, hasKMod2 := false, hasEnd := false,
                               hasIter0 := false, hasIter1 := false, nMod4 := nMod2, tidZero := (gi == 0) }
           evalAC ctx grd0 == some (.const (if isT0 then 0 else 1)) &&
           (isT0 || evalAC ctx trp0 == some (mkLin ctx 1 0 0 0 0 0 0))) &&
      match splitAtLoop body0 with
      | none => false
      | some (head, d1, grd1, trp1, inner, tail) =>
        let p1ok := match body0.drop head.length with
          | .loop 1 _ pl1 _ _ _ _ :: _ => pl1 == l1Place gi
          | _ => false
        d1 == 1 && p1ok &&
        checkPlacesPre pre (placesPre gi) &&
        ([false, true].all fun isN1 =>
         [0, 1, 2, 3].all fun nMod4 =>
           if isN1 && nMod4 != 1 then true
           else [0, 1].all fun kMod2 => [0, 1, 2, 3].all fun b0Mod4 =>
             if b0Mod4 % 2 != (kMod2 * nMod4) % 2 then true
             else
               let ctx : ACtx := { isT0 := false, isN1 := isN1, hasNMod4 := true, hasKMod2 := true, hasEnd := false,
                                   hasIter0 := true, hasIter1 := false,
                                   nMod4 := nMod4, kMod2 := kMod2, b0Mod4 := b0Mod4, tidZero := (gi == 0) }
               let s0 := b0Mod4 % 2
               let sL := (b0Mod4 + nMod4 + 3) % 2
               checkPlaces ctx head (placesHeadRel gi s0) (copyPlacesHead gi s0) &&
               evalAC ctx grd1 == some (.const (if isN1 then 0 else 1)) &&
               (isN1 || evalAC ctx trp1 == some (mkLin ctx 0 1 0 0 0 0 (-1))) &&
               checkPlaces ctx tail (placesTailRel gi sL) []) &&
        ([0, 1].all fun nMod2 =>
         [0, 1, 2, 3].all fun b0Mod4 =>
           if nMod2 == 0 && b0Mod4 % 2 != 0 then true
           else [0, 1, 2, 3].all fun mMod4 =>
             let ctx : ACtx := { isT0 := false, isN1 := false, hasNMod4 := false, hasKMod2 := false, hasEnd := false,
                                 hasIter0 := true, hasIter1 := true,
                                 nMod4 := nMod2, b0Mod4 := b0Mod4, mMod4 := mMod4, tidZero := (gi == 0) }
             let sCur := (b0Mod4 + mMod4) % 2
             let sNext := (b0Mod4 + mMod4 + 1) % 2
             checkPlaces ctx inner (placesInnerRel gi sCur sNext) (copyPlacesInner gi sNext)) &&
        ([false, true].all fun isT0 =>
         [false, true].all fun isN1 =>
         [0, 1].all fun nMod2 =>
           if isN1 && nMod2 != 1 then true
           else [0, 1].all fun tMod2 =>
             if isT0 && tMod2 != 0 then true
             else [0, 1, 2, 3].all fun bEndMod4 =>
               if (isT0 && bEndMod4 != 0) || (bEndMod4 % 2 != (tMod2 * nMod2) % 2) then true
               else
                 let ctx : ACtx := { isT0 := isT0, isN1 := isN1, hasNMod4 := false, hasKMod2 := true, hasEnd := true,
                                     hasIter0 := false, hasIter1 := false,
                                     nMod4 := nMod2, tMod2 := tMod2, bEndMod4 := bEndMod4, tidZero := (gi == 0) }
                 checkPlaces ctx post (placesAllRel (placesPost gi (bEndMod4 % 2))) [])

theorem thm_places_all : (List.range 9).all checkGroupPlaces = true := by decide +kernel

def expandPlaces (t : Nat) (pfx : List Nat) (iters : List (Nat × Nat)) (ps : List (Nat × Nat)) : List SyncActTag :=
  ps.flatMap fun (pl, c) => List.replicate c ⟨t, pfx ++ [pl], iters, false, true⟩

def expandPlacesRel (t : Nat) (pfx : List Nat) (iters : List (Nat × Nat)) (ps : List (Nat × Nat × Bool)) : List SyncActTag :=
  ps.flatMap fun (pl, c, rel) => List.replicate c ⟨t, pfx ++ [pl], iters, false, rel⟩

theorem expandPlacesRel_allRel (t : Nat) (pfx : List Nat) (iters : List (Nat × Nat)) (ps : List (Nat × Nat)) :
    expandPlacesRel t pfx iters (placesAllRel ps) = expandPlaces t pfx iters ps := by
  induction ps with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨pl, c⟩
    simp only [expandPlacesRel, placesAllRel, expandPlaces, List.map_cons, List.flatMap_cons]
    exact congrArg (List.replicate c ⟨t, pfx ++ [pl], iters, false, true⟩ ++ ·) ih

def expandCopyPlaces (t : Nat) (pfx : List Nat) (iters : List (Nat × Nat)) (cs : List Nat) : List (List SyncActTag) :=
  cs.map fun pl => List.replicate 2 ⟨t, pfx ++ [pl], iters, true, true⟩

theorem evalItemsTaggedExt_cons (folds : List CarriedFoldSpec) (hasRed : Bool)
    (t : Nat) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (pfx : List Nat) (iters : List (Nat × Nat))
    (x : SyncItemSummary) (xs : List SyncItemSummary) :
    evalItemsTaggedExt folds hasRed t env M₀ pfx iters (x :: xs) =
      ((evalItemsTaggedExt folds hasRed t env M₀ pfx iters [x]).1 ++ (evalItemsTaggedExt folds hasRed t env M₀ pfx iters xs).1,
       (evalItemsTaggedExt folds hasRed t env M₀ pfx iters [x]).2 ++ (evalItemsTaggedExt folds hasRed t env M₀ pfx iters xs).2) := by
  conv_lhs => rw [evalItemsTaggedExt.eq_def]
  conv_rhs => rw [evalItemsTaggedExt.eq_def]; simp only [evalItemsTaggedExt, List.append_nil]

theorem evalItemsTaggedExt_append (folds : List CarriedFoldSpec) (hasRed : Bool)
    (t : Nat) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (pfx : List Nat) (iters : List (Nat × Nat))
    (xs ys : List SyncItemSummary) :
    evalItemsTaggedExt folds hasRed t env M₀ pfx iters (xs ++ ys) =
      ((evalItemsTaggedExt folds hasRed t env M₀ pfx iters xs).1 ++ (evalItemsTaggedExt folds hasRed t env M₀ pfx iters ys).1,
       (evalItemsTaggedExt folds hasRed t env M₀ pfx iters xs).2 ++ (evalItemsTaggedExt folds hasRed t env M₀ pfx iters ys).2) := by
  induction xs with
  | nil => simp [evalItemsTaggedExt]
  | cons hd tl ih =>
    rw [List.cons_append, evalItemsTaggedExt_cons, ih]
    conv_rhs => rw [evalItemsTaggedExt_cons]
    simp [List.append_assoc]

theorem numberRawActsTagged_noSym (raw : List (SyncActTag × SyncAct × ℤ × Bool))
    (h : ∀ x ∈ raw, x.2.2.2 = false) :
    (numberRawActsTagged raw).1 = raw.map (fun x => (x.1, x.2.1, x.2.2.1)) := by
  unfold numberRawActsTagged
  suffices ∀ (acc : List (SyncActTag × SyncAct × ℤ)) (cnts : List (Nat × Nat)),
      (raw.foldl (init := (acc, cnts)) fun (acc, cnts) (tag, act, fixedNum, isSym) =>
        if !isSym then (acc ++ [(tag, act, fixedNum)], cnts)
        else match act with
          | .contrib o a =>
            let r := (cnts.lookup o).getD 0
            let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
            (acc ++ [(tag, .contrib o a, (r : ℤ)), (tag, .waitRound o, (r : ℤ))], cnts')
          | _ => (acc, cnts)).1 = acc ++ raw.map (fun x => (x.1, x.2.1, x.2.2.1)) by
    exact this [] []
  induction raw with
  | nil => intro acc cnts; simp
  | cons hd tl ih =>
    intro acc cnts
    rcases hd with ⟨tag, act, num, sym⟩
    have hsym : sym = false := h _ (List.mem_cons_self ..)
    subst hsym
    simp only [List.foldl_cons, Bool.not_false, ↓reduceIte, List.map_cons]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [List.append_assoc]

private theorem op_tagged_shape (t site pl : Nat) (grd : SymTerm) (op : SyncOpSym) (num : SymTerm)
    (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (pfx : List Nat) (iters : List (Nat × Nat))
    (hgrd : evalIntExt dSum.carriedFolds true (iterListEnv env iters) M₀ grd = some 1)
    (hno : isNoopOp op = false) (hns : opIsSym op = false) :
    let res := evalItemsTaggedExt dSum.carriedFolds true t env M₀ pfx iters [.op site pl grd op num]
    res.1.map (·.1) = List.replicate (opEmitCount op) ⟨t, pfx ++ [pl], iters, false, op.ctaReleasing⟩ ∧
    res.2.map (·.map (·.1)) = (if opHasCopy op then [List.replicate 2 ⟨t, pfx ++ [pl], iters, true, true⟩] else []) ∧
    (∀ x ∈ res.1, x.2.2.2 = false) := by
  cases op <;> simp only [isNoopOp, opIsSym, Bool.true_eq_false] at hno hns <;>
    simp [evalItemsTaggedExt, hgrd, opEmitCount, opHasCopy, List.replicate]

theorem checkPlaces_sound {P : FwdParams} {k m t : Nat} {ctx : ACtx}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {pfx : List Nat} {iters : List (Nat × Nat)}
    (hc : ACtxMatches P k m t ctx)
    (he : EnvMatches P k m t ctx (iterListEnv env iters) (evalCarried dSum.carriedFolds (iterListEnv env iters) M₀) true)
    {items : List SyncItemSummary} {exP : List (Nat × Nat × Bool)} {exC : List Nat}
    (hchk : checkPlaces ctx items exP exC = true) :
    let res := evalItemsTaggedExt dSum.carriedFolds true t env M₀ pfx iters items
    res.1.map (·.1) = expandPlacesRel t pfx iters exP ∧
    res.2.map (·.map (·.1)) = expandCopyPlaces t pfx iters exC ∧
    (∀ x ∈ res.1, x.2.2.2 = false) := by
  induction items generalizing exP exC with
  | nil =>
    cases exP <;> cases exC <;> simp [checkPlaces, evalItemsTaggedExt, expandPlacesRel, expandCopyPlaces] at hchk ⊢
  | cons hd tl ih =>
    cases hd with
    | loop _ _ _ _ _ _ _ => simp [checkPlaces] at hchk
    | op site pl grd op num =>
      unfold checkPlaces at hchk
      by_cases hno : isNoopOp op = true
      · simp only [hno, ↓reduceIte] at hchk
        have hcur : evalItemsTaggedExt dSum.carriedFolds true t env M₀ pfx iters [.op site pl grd op num] = ([], []) := by
          cases op <;> simp [isNoopOp] at hno <;> simp [evalItemsTaggedExt]
        rw [evalItemsTaggedExt_cons, hcur]; simpa using ih hchk
      · simp only [hno, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hsym : opIsSym op = true
        · simp only [hsym, ↓reduceIte] at hchk; cases hchk
        · simp only [hsym, Bool.false_eq_true, ↓reduceIte] at hchk
          cases hge : evalAC ctx grd with
          | none => rw [hge] at hchk; cases hchk
          | some vg =>
            rw [hge] at hchk
            cases vg with
            | const zg =>
              by_cases hz0 : zg = 0
              · subst hz0
                obtain ⟨zg', hzg', hsg'⟩ := evalIntExt_of_evalA hc he hge
                simp only [AVal.Satisfies] at hsg'; subst hsg'
                have hcur : evalItemsTaggedExt dSum.carriedFolds true t env M₀ pfx iters [.op site pl grd op num] = ([], []) := by
                  simp [evalItemsTaggedExt, hzg']
                rw [evalItemsTaggedExt_cons, hcur]; simpa using ih hchk
              · by_cases hz1 : zg = 1
                · subst hz1
                  obtain ⟨zg', hzg', hsg'⟩ := evalIntExt_of_evalA hc he hge
                  simp only [AVal.Satisfies] at hsg'; subst hsg'
                  cases exP with
                  | nil => cases hchk
                  | cons pc pRest =>
                    rcases pc with ⟨p, c, rel⟩
                    dsimp only at hchk
                    split_ifs at hchk with hpc hcp
                    · simp only [Bool.and_eq_true, beq_iff_eq] at hpc
                      rcases hpc with ⟨⟨rfl, rfl⟩, rfl⟩
                      cases exC with
                      | nil => cases hchk
                      | cons cpl cRest =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                        rcases hchk with ⟨rfl, hchk2⟩
                        have h1 := op_tagged_shape t site pl grd op num env M₀ pfx iters hzg' (by simp [hno]) (by simp [hsym])
                        have h2 := ih hchk2
                        dsimp only at h1 h2
                        rw [evalItemsTaggedExt_cons]
                        refine ⟨?_, ?_, ?_⟩
                        · simp [List.map_append, h1.1, h2.1, expandPlacesRel]
                        · simp [List.map_append, h1.2.1, h2.2.1, hcp, expandCopyPlaces]
                        · intro x hx; rw [List.mem_append] at hx
                          rcases hx with hxa | hxb; exact h1.2.2 x hxa; exact h2.2.2 x hxb
                    · simp only [Bool.and_eq_true, beq_iff_eq] at hpc
                      rcases hpc with ⟨⟨rfl, rfl⟩, rfl⟩
                      have h1 := op_tagged_shape t site pl grd op num env M₀ pfx iters hzg' (by simp [hno]) (by simp [hsym])
                      have h2 := ih hchk
                      dsimp only at h1 h2
                      rw [evalItemsTaggedExt_cons]
                      refine ⟨?_, ?_, ?_⟩
                      · simp [List.map_append, h1.1, h2.1, expandPlacesRel]
                      · simp [List.map_append, h1.2.1, h2.2.1, hcp, expandCopyPlaces]
                      · intro x hx; rw [List.mem_append] at hx
                        rcases hx with hxa | hxb; exact h1.2.2 x hxa; exact h2.2.2 x hxb
                    · cases hchk
                · have hne0 : zg ≠ 0 := hz0; have hne1 : zg ≠ 1 := hz1
                  cases zg with
                  | ofNat n =>
                    cases n with
                    | zero => exact absurd rfl hne0
                    | succ n =>
                      cases n with
                      | zero => exact absurd rfl hne1
                      | succ _ => cases hchk
                  | negSucc _ => cases hchk
            | _ => cases hchk

theorem checkPlacesPre_sound {t : Nat} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {items : List SyncItemSummary} {exP : List (Nat × Nat)}
    (hchk : checkPlacesPre items exP = true) :
    let res := evalItemsTaggedExt dSum.carriedFolds true t env M₀ [] [] items
    res.1.map (·.1) = expandPlaces t [] [] exP ∧
    res.2 = [] ∧
    (∀ x ∈ res.1, x.2.2.2 = false) := by
  induction items generalizing exP with
  | nil => cases exP <;> simp [checkPlacesPre, evalItemsTaggedExt, expandPlaces] at hchk ⊢
  | cons hd tl ih =>
    cases hd with
    | loop _ _ _ _ _ _ _ => simp [checkPlacesPre] at hchk
    | op site pl grd op num =>
      unfold checkPlacesPre at hchk
      by_cases hno : isNoopOp op = true
      · simp only [hno, ↓reduceIte] at hchk
        have hcur : evalItemsTaggedExt dSum.carriedFolds true t env M₀ [] [] [.op site pl grd op num] = ([], []) := by
          cases op <;> simp [isNoopOp] at hno <;> simp [evalItemsTaggedExt]
        rw [evalItemsTaggedExt_cons, hcur]; simpa using ih hchk
      · simp only [hno, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hbad : (opIsSym op || opHasCopy op) = true
        · simp only [hbad, ↓reduceIte] at hchk; cases hchk
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hchk
          have hns : opIsSym op = false := by cases h : opIsSym op <;> simp [h] at hbad ⊢
          have hnc : opHasCopy op = false := by cases h : opHasCopy op <;> simp [h] at hbad ⊢
          cases grd with
          | const zg =>
            by_cases hz0 : zg = 0
            · subst hz0
              have hcur : evalItemsTaggedExt dSum.carriedFolds true t env M₀ [] [] [.op site pl (.const 0) op num] = ([], []) := by
                simp [evalItemsTaggedExt, evalIntExt, evalValExt, evalValWith]
              rw [evalItemsTaggedExt_cons, hcur]; simpa using ih hchk
            · by_cases hz1 : zg = 1
              · subst hz1
                cases exP with
                | nil => cases hchk
                | cons pc pRest =>
                  rcases pc with ⟨p, c⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                  rcases hchk with ⟨⟨⟨rfl, rfl⟩, hrel⟩, hchk2⟩
                  have hzg1 : evalIntExt dSum.carriedFolds true (iterListEnv env []) M₀ (.const 1) = some 1 := by
                    simp [evalIntExt, evalValExt, evalValWith]
                  have h1 := op_tagged_shape t site pl (.const 1) op num env M₀ [] [] hzg1 (by simp [hno]) hns
                  have h2 := ih hchk2
                  dsimp only at h1 h2
                  rw [evalItemsTaggedExt_cons]
                  refine ⟨?_, ?_, ?_⟩
                  · simp [List.map_append, h1.1, h2.1, hrel, expandPlaces]
                  · have hc2 : (evalItemsTaggedExt dSum.carriedFolds true t env M₀ [] [] [.op site pl (.const 1) op num]).2 = [] := by
                      have hlen := congrArg List.length h1.2.1; simp [hnc] at hlen; exact hlen
                    simp [hc2, h2.2.1]
                  · intro x hx; rw [List.mem_append] at hx
                    rcases hx with hxa | hxb; exact h1.2.2 x hxa; exact h2.2.2 x hxb
              · have hne0 : zg ≠ 0 := hz0; have hne1 : zg ≠ 1 := hz1
                cases zg with
                | ofNat n =>
                  cases n with
                  | zero => exact absurd rfl hne0
                  | succ n =>
                    cases n with
                    | zero => exact absurd rfl hne1
                    | succ _ => cases hchk
                | negSucc _ => cases hchk
          | _ => cases hchk

-- Now define the exact CTA & Copy tag lists per group/thread!
def ctaTileTags (gi t N k : Nat) : List SyncActTag :=
  let p0 := l0Place gi; let p1 := l1Place gi
  let s0 := (k * N) % 2; let sL := (k * N + (N - 1)) % 2
  expandPlacesRel t [p0] [(0, k)] (placesHeadRel gi s0) ++
  (List.range (N - 1)).flatMap (fun m =>
    expandPlacesRel t [p0, p1] [(1, m), (0, k)] (placesInnerRel gi ((k * N + m) % 2) ((k * N + m + 1) % 2))) ++
  expandPlacesRel t [p0] [(0, k)] (placesTailRel gi sL)

def ctaProgTags (gi t T N : Nat) : List SyncActTag :=
  expandPlaces t [] [] (placesPre gi) ++
  (List.range T).flatMap (ctaTileTags gi t N) ++
  expandPlaces t [] [] (placesPost gi ((T * N) % 2))

def copyTileTags (N k : Nat) : List (List SyncActTag) :=
  expandCopyPlaces 0 [53] [(0, k)] (copyPlacesHead 0 ((k * N) % 2)) ++
  (List.range (N - 1)).flatMap (fun m =>
    expandCopyPlaces 0 [53, 19] [(1, m), (0, k)] (copyPlacesInner 0 ((k * N + m + 1) % 2)))

theorem eval_groupTags_eq {P : FwdParams} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {gi tid : Nat} {g : SyncGroupSummary}
    (hgi : gi < 9) (hg : dSum.groups[gi]? = some g)
    (hb : BaseEnv P env) (htid : env .tid = some (.int (tid : ℤ))) (ht0 : gi = 0 → tid = 0) :
    let res := evalItemsTaggedExt dSum.carriedFolds true tid env M₀ [] [] g.items
    res.1.map (·.1) = ctaProgTags gi tid P.T P.N ∧
    res.2.map (·.map (·.1)) = (if gi = 0 then (List.range P.T).flatMap (copyTileTags P.N) else []) ∧
    (∀ x ∈ res.1, x.2.2.2 = false) := by
  have hchk := List.all_eq_true.mp thm_places_all gi (List.mem_range.mpr hgi)
  unfold checkGroupPlaces at hchk
  rw [hg] at hchk; dsimp only at hchk
  cases hsp0 : splitAtLoop g.items with
  | none => rw [hsp0] at hchk; cases hchk
  | some p0 =>
    rcases p0 with ⟨pre, d0, grd0, trp0, body0, post⟩
    rw [hsp0] at hchk; dsimp only at hchk
    cases hsp1 : splitAtLoop body0 with
    | none => rw [hsp1] at hchk; simp at hchk
    | some p1 =>
      rcases p1 with ⟨head, d1, grd1, trp1, inner, tail⟩
      rw [hsp1] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨hd0, hp0ok⟩, houtChk⟩, ⟨⟨⟨⟨⟨hd1, hp1ok⟩, hpreChk⟩, hmidChk⟩, hinnChk⟩, hpostChk⟩⟩
      subst hd0; subst hd1
      obtain ⟨site0, lb0, hint0, hgEq⟩ := splitAtLoop_sound hsp0
      obtain ⟨site1, lb1, hint1, hbEq⟩ := splitAtLoop_sound hsp1
      have hlb0 : lb0 = l0Place gi := by
        rw [hgEq, List.append_assoc, List.drop_left] at hp0ok
        simpa [beq_iff_eq] using hp0ok
      have hlb1 : lb1 = l1Place gi := by
        rw [hbEq, List.append_assoc, List.drop_left] at hp1ok
        simpa [beq_iff_eq] using hp1ok
      subst hlb0; subst hlb1
      have hPre := checkPlacesPre_sound (t := tid) (env := env) (M₀ := M₀) hpreChk
      -- Post
      have hPost :
          (evalItemsTaggedExt dSum.carriedFolds true tid env M₀ [] [] post).1.map (·.1) =
            expandPlaces tid [] [] (placesPost gi ((P.T * P.N) % 2)) ∧
          (evalItemsTaggedExt dSum.carriedFolds true tid env M₀ [] [] post).2 = [] ∧
          (∀ x ∈ (evalItemsTaggedExt dSum.carriedFolds true tid env M₀ [] [] post).1, x.2.2.2 = false) := by
        set ctxP : ACtx :=
          { isT0 := decide (P.T = 0), isN1 := decide (P.N = 1), hasNMod4 := false, hasKMod2 := true, hasEnd := true,
            hasIter0 := false, hasIter1 := false, nMod4 := P.N % 2, tMod2 := P.T % 2, bEndMod4 := (P.T * P.N) % 4,
            tidZero := (gi == 0) }
        have hp1 := List.all_eq_true.mp hpostChk (decide (P.T = 0)) (by cases decide (P.T = 0) <;> decide)
        have hp2 := List.all_eq_true.mp hp1 (decide (P.N = 1)) (by cases decide (P.N = 1) <;> decide)
        have hp3 := List.all_eq_true.mp hp2 (P.N % 2) (by have : P.N % 2 < 2 := Nat.mod_lt _ (by omega); revert this; generalize P.N % 2 = r; intro hr; interval_cases r <;> decide)
        have hnot1 : ¬(decide (P.N = 1) = true ∧ (P.N % 2 != 1) = true) := by intro ⟨a, b⟩; rw [decide_eq_true_eq] at a; simp [a] at b
        simp only [Bool.and_eq_true, hnot1, ↓reduceIte] at hp3
        have hp4 := List.all_eq_true.mp hp3 (P.T % 2) (by have : P.T % 2 < 2 := Nat.mod_lt _ (by omega); revert this; generalize P.T % 2 = r; intro hr; interval_cases r <;> decide)
        have hnot2 : ¬(decide (P.T = 0) = true ∧ (P.T % 2 != 0) = true) := by intro ⟨a, b⟩; rw [decide_eq_true_eq] at a; simp [a] at b
        simp only [Bool.and_eq_true, hnot2, ↓reduceIte] at hp4
        have hp5 := List.all_eq_true.mp hp4 ((P.T * P.N) % 4) (by have : (P.T * P.N) % 4 < 4 := Nat.mod_lt _ (by omega); revert this; generalize (P.T * P.N) % 4 = r; intro hr; interval_cases r <;> decide)
        have hnot3 : ¬((decide (P.T = 0) = true ∧ ((P.T * P.N) % 4 != 0) = true) ∨ (((P.T * P.N) % 4 % 2 != P.T % 2 * (P.N % 2) % 2) = true)) := by
          rintro (⟨a, b⟩ | hne)
          · rw [decide_eq_true_eq] at a; simp [a] at b
          · have hmod : (P.T * P.N) % 4 % 2 = (P.T % 2 * (P.N % 2)) % 2 := by
              rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), Nat.mul_mod]
            simp [hmod] at hne
        simp only [Bool.or_eq_true, Bool.and_eq_true, hnot3, ↓reduceIte] at hp5
        have hcP : ACtxMatches P 0 0 tid ctxP :=
          { hisT0 := rfl, hisN1 := rfl, hnMod2 := by dsimp [ctxP]; omega, hnMod4 := fun h => by simp [ctxP] at h,
            hkMod2 := fun _ => rfl, hb0Mod4 := by simp [ctxP], hmMod4 := rfl,
            hbEndMod4 := fun _ => by dsimp [ctxP]; omega, htMod2 := fun _ => by dsimp [ctxP]; omega,
            htidZero := fun h => ht0 (by simpa [ctxP] using h), hk_lt := by omega, hm_le := Nat.zero_le _ }
        have heP : EnvMatches P 0 0 tid ctxP (iterListEnv env []) (evalCarried dSum.carriedFolds (iterListEnv env []) M₀) true :=
          envMatches_of_base (baseEnv_iterListEnv hb []) htid (fun h => by simp [ctxP] at h) (fun h => by simp [ctxP] at h) rfl rfl (by omega)
        have hS := checkPlaces_sound (pfx := []) hcP heP hp5
        have hm2 : (P.T * P.N) % 4 % 2 = (P.T * P.N) % 2 := Nat.mod_mod_of_dvd _ (by decide)
        refine ⟨by simpa [hm2, expandPlacesRel_allRel] using hS.1, ?_, hS.2.2⟩
        have hlen := congrArg List.length hS.2.1; simp [expandCopyPlaces] at hlen; exact hlen
      -- Outer loop
      have hOuter :
          let res := evalItemsTaggedExt dSum.carriedFolds true tid env M₀ [] [] [.loop 0 site0 (l0Place gi) grd0 trp0 hint0 body0]
          res.1.map (·.1) = (List.range P.T).flatMap (ctaTileTags gi tid P.N) ∧
          res.2.map (·.map (·.1)) = (if gi = 0 then (List.range P.T).flatMap (copyTileTags P.N) else []) ∧
          (∀ x ∈ res.1, x.2.2.2 = false) := by
        set ctxO : ACtx :=
          { isT0 := decide (P.T = 0), isN1 := decide (P.N = 1), hasNMod4 := false, hasKMod2 := false, hasEnd := false,
            hasIter0 := false, hasIter1 := false, nMod4 := P.N % 2, tidZero := (gi == 0) }
        have ho1 := List.all_eq_true.mp houtChk (decide (P.T = 0)) (by cases decide (P.T = 0) <;> decide)
        have ho2 := List.all_eq_true.mp ho1 (decide (P.N = 1)) (by cases decide (P.N = 1) <;> decide)
        have ho3 := List.all_eq_true.mp ho2 (P.N % 2) (by have : P.N % 2 < 2 := Nat.mod_lt _ (by omega); revert this; generalize P.N % 2 = r; intro hr; interval_cases r <;> decide)
        have hnotN : ¬(decide (P.N = 1) = true ∧ (P.N % 2 != 1) = true) := by intro ⟨a, b⟩; rw [decide_eq_true_eq] at a; simp [a] at b
        simp only [Bool.and_eq_true, Bool.or_eq_true, hnotN, ↓reduceIte, beq_iff_eq] at ho3
        have hcO : ACtxMatches P 0 0 tid ctxO :=
          { hisT0 := rfl, hisN1 := rfl, hnMod2 := by dsimp [ctxO]; omega, hnMod4 := fun h => by simp [ctxO] at h,
            hkMod2 := fun h => by simp [ctxO] at h, hb0Mod4 := by simp [ctxO], hmMod4 := rfl,
            hbEndMod4 := fun h => by simp [ctxO] at h, htMod2 := fun h => by simp [ctxO] at h,
            htidZero := fun h => ht0 (by simpa [ctxO] using h), hk_lt := by omega, hm_le := Nat.zero_le _ }
        have heO : EnvMatches P 0 0 tid ctxO (iterListEnv env []) (evalCarried dSum.carriedFolds (iterListEnv env []) M₀) true :=
          envMatches_of_base (baseEnv_iterListEnv hb []) htid (fun h => by simp [ctxO] at h) (fun h => by simp [ctxO] at h) rfl rfl (by omega)
        obtain ⟨zg0, hzg0, hsg0⟩ := evalIntExt_of_evalA hcO heO ho3.1
        simp only [AVal.Satisfies] at hsg0
        by_cases hT0 : P.T = 0
        · have hzg0_eq : zg0 = 0 := by simp [hT0] at hsg0; exact hsg0
          simp [evalItemsTaggedExt, hzg0, hzg0_eq, hT0]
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
          have hBodyK : ∀ k < P.T,
              let res := evalItemsTaggedExt dSum.carriedFolds true tid env M₀ [l0Place gi] [(0, k)] body0
              res.1.map (·.1) = ctaTileTags gi tid P.N k ∧
              res.2.map (·.map (·.1)) = (if gi = 0 then copyTileTags P.N k else []) ∧
              (∀ x ∈ res.1, x.2.2.2 = false) := by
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
                rw [h1, Nat.mul_mod, ← h2]; conv_rhs => rw [Nat.mul_mod, h3]
              simp [hmod] at hne
            simp only [hnotB0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm4
            have hcM : ACtxMatches P k 0 tid ctxM :=
              { hisT0 := hT0f.symm, hisN1 := rfl, hnMod2 := by dsimp [ctxM]; omega, hnMod4 := fun _ => by dsimp [ctxM]; omega,
                hkMod2 := fun _ => by dsimp [ctxM]; omega, hb0Mod4 := by dsimp [ctxM]; omega, hmMod4 := rfl,
                hbEndMod4 := fun h => by simp [ctxM] at h, htMod2 := fun h => by simp [ctxM] at h,
                htidZero := fun h => ht0 (by simpa [ctxM] using h), hk_lt := hklt, hm_le := Nat.zero_le _ }
            have heM : EnvMatches P k 0 tid ctxM (iterListEnv env [(0, k)]) (evalCarried dSum.carriedFolds (iterListEnv env [(0, k)]) M₀) true :=
              envMatches_of_base (baseEnv_iterListEnv hb [(0, k)]) htid (fun _ => by simp [iterListEnv, List.lookup]) (fun h => by simp [ctxM] at h) rfl rfl hklt
            have hs0 : (k * P.N) % 4 % 2 = (k * P.N) % 2 := Nat.mod_mod_of_dvd _ (by decide)
            have hsL : ((k * P.N) % 4 + P.N % 4 + 3) % 2 = (k * P.N + (P.N - 1)) % 2 := by
              have hN := P.hN_pos; omega
            have hHead := checkPlaces_sound (pfx := [l0Place gi]) hcM heM hm4.1.1.1
            have hTail := checkPlaces_sound (pfx := [l0Place gi]) hcM heM hm4.2
            have hInner :
                let res := evalItemsTaggedExt dSum.carriedFolds true tid env M₀ [l0Place gi] [(0, k)] [.loop 1 site1 (l1Place gi) grd1 trp1 hint1 inner]
                res.1.map (·.1) = (List.range (P.N - 1)).flatMap (fun m =>
                  expandPlacesRel tid [l0Place gi, l1Place gi] [(1, m), (0, k)] (placesInnerRel gi ((k * P.N + m) % 2) ((k * P.N + m + 1) % 2))) ∧
                res.2.map (·.map (·.1)) = (if gi = 0 then (List.range (P.N - 1)).flatMap (fun m =>
                  expandCopyPlaces 0 [53, 19] [(1, m), (0, k)] (copyPlacesInner 0 ((k * P.N + m + 1) % 2))) else []) ∧
                (∀ x ∈ res.1, x.2.2.2 = false) := by
              obtain ⟨zg1, hzg1, hsg1⟩ := evalIntExt_of_evalA hcM heM hm4.1.1.2
              simp only [AVal.Satisfies] at hsg1
              by_cases hN1 : P.N = 1
              · have hzg1_eq : zg1 = 0 := by simp [hN1] at hsg1; exact hsg1
                simp [evalItemsTaggedExt, hzg1, hzg1_eq, hN1]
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
                    let res := evalItemsTaggedExt dSum.carriedFolds true tid env M₀ [l0Place gi, l1Place gi] [(1, m), (0, k)] inner
                    res.1.map (·.1) = expandPlacesRel tid [l0Place gi, l1Place gi] [(1, m), (0, k)] (placesInnerRel gi ((k * P.N + m) % 2) ((k * P.N + m + 1) % 2)) ∧
                    res.2.map (·.map (·.1)) = (if gi = 0 then expandCopyPlaces 0 [53, 19] [(1, m), (0, k)] (copyPlacesInner 0 ((k * P.N + m + 1) % 2)) else []) ∧
                    (∀ x ∈ res.1, x.2.2.2 = false) := by
                  intro m hm
                  set ctxI : ACtx :=
                    { isT0 := false, isN1 := false, hasNMod4 := false, hasKMod2 := false, hasEnd := false,
                      hasIter0 := true, hasIter1 := true, nMod4 := P.N % 2, b0Mod4 := (k * P.N) % 4,
                      mMod4 := m % 4, tidZero := (gi == 0) }
                  have hi1 := List.all_eq_true.mp hinnChk (P.N % 2) (by have : P.N % 2 < 2 := Nat.mod_lt _ (by omega); revert this; generalize P.N % 2 = r; intro hr; interval_cases r <;> decide)
                  have hi2 := List.all_eq_true.mp hi1 ((k * P.N) % 4) (by have : (k * P.N) % 4 < 4 := Nat.mod_lt _ (by omega); revert this; generalize (k * P.N) % 4 = r; intro hr; interval_cases r <;> decide)
                  have hnotEv : ¬(P.N % 2 = 0 ∧ ((k * P.N) % 4 % 2 != 0) = true) := by
                    intro ⟨a, b⟩
                    have : (k * P.N) % 4 % 2 = 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), Nat.mul_mod, a]; simp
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
                      (evalCarried dSum.carriedFolds (iterListEnv env [(1, m), (0, k)]) M₀) true :=
                    envMatches_of_base (baseEnv_iterListEnv hb [(1, m), (0, k)]) htid
                      (fun _ => by simp [iterListEnv, List.lookup]) (fun _ => by simp [iterListEnv, List.lookup]) rfl rfl hklt
                  have hS := checkPlaces_sound (pfx := [l0Place gi, l1Place gi]) hcI heI hi3
                  have hsc : ((k * P.N) % 4 + m % 4) % 2 = (k * P.N + m) % 2 := by omega
                  have hsn : ((k * P.N) % 4 + m % 4 + 1) % 2 = (k * P.N + m + 1) % 2 := by omega
                  refine ⟨by simpa [hsc, hsn] using hS.1, ?_, hS.2.2⟩
                  by_cases hgi0 : gi = 0
                  · subst hgi0; have := ht0 rfl; subst this; simpa [hsn, l0Place, l1Place] using hS.2.1
                  · simp [hgi0, copyPlacesInner, expandCopyPlaces] at hS ⊢; exact hS.2.1
                simp only [evalItemsTaggedExt, hzg1, hzg1_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                  hzt1, hzt1_eq, Option.getD_some, Int.toNat_natCast, List.append_nil, foldl_append_pairs]
                refine ⟨?_, ?_, ?_⟩
                · rw [List.map_flatMap]
                  exact List.flatMap_congr fun m hm => by rw [List.mem_range] at hm; exact (hInnM m hm).1
                · rw [List.map_flatMap]
                  by_cases hgi0 : gi = 0
                  · subst hgi0; simp only [↓reduceIte]
                    exact List.flatMap_congr fun m hm => by rw [List.mem_range] at hm; simpa using (hInnM m hm).2.1
                  · simp only [hgi0, ↓reduceIte]
                    exact List.flatMap_eq_nil_iff.mpr fun m hm => by rw [List.mem_range] at hm; simpa [hgi0] using (hInnM m hm).2.1
                · intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨m, hm, hxm⟩ := hx
                  rw [List.mem_range] at hm; exact (hInnM m hm).2.2 x hxm
            rw [hbEq, evalItemsTaggedExt_append, evalItemsTaggedExt_append]
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.map_append, hHead.1, hInner.1, hTail.1, hs0, hsL, ctaTileTags]
            · simp only [List.map_append, hHead.2.1, hInner.2.1, hTail.2.1, List.append_nil]
              by_cases hgi0 : gi = 0
              · subst hgi0; have := ht0 rfl; subst this
                simp [copyTileTags, l0Place, hs0, expandCopyPlaces]
              · simp [hgi0, copyPlacesHead, expandCopyPlaces]
            · intro x hx; rw [List.mem_append, List.mem_append] at hx
              rcases hx with (h1 | h2) | h3
              · exact hHead.2.2 x h1
              · exact hInner.2.2 x h2
              · exact hTail.2.2 x h3
          simp only [evalItemsTaggedExt, hzg0, hzg0_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            hzt0, hzt0_eq, Option.getD_some, Int.toNat_natCast, List.append_nil, foldl_append_pairs]
          refine ⟨?_, ?_, ?_⟩
          · rw [List.map_flatMap]
            exact List.flatMap_congr fun k hk => by rw [List.mem_range] at hk; exact (hBodyK k hk).1
          · rw [List.map_flatMap]
            by_cases hgi0 : gi = 0
            · subst hgi0; simp only [↓reduceIte]
              exact List.flatMap_congr fun k hk => by rw [List.mem_range] at hk; simpa using (hBodyK k hk).2.1
            · simp only [hgi0, ↓reduceIte]
              exact List.flatMap_eq_nil_iff.mpr fun k hk => by rw [List.mem_range] at hk; simpa [hgi0] using (hBodyK k hk).2.1
          · intro x hx; rw [List.mem_flatMap] at hx; obtain ⟨k, hk, hxk⟩ := hx
            rw [List.mem_range] at hk; exact (hBodyK k hk).2.2 x hxk
      rw [hgEq, evalItemsTaggedExt_append, evalItemsTaggedExt_append]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_append, hPre.1, hOuter.1, hPost.1, ctaProgTags]
      · simp only [List.map_append, hPre.2.1, hOuter.2.1, hPost.2.1, List.map_nil, List.nil_append, List.append_nil]
      · intro x hx; rw [List.mem_append, List.mem_append] at hx
        rcases hx with (h1 | h2) | h3
        · exact hPre.2.2 x h1
        · exact hOuter.2.2 x h2
        · exact hPost.2.2 x h3

theorem eval_threadsTagged_eq {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hbAll : ∀ t < 384, BaseEnv P (cutThreadEnv cuts L cid t))
    (htidAll : ∀ t < 384, cutThreadEnv cuts L cid t .tid = some (.int (t : ℤ))) :
    let arr := dSum.allEvaluatedThreadsTagged L cid M₀ cuts
    arr.map (·.map (·.2)) = (Fwd2D.allThreadsR P.T P.N).map stripR ∧
    arr.map (·.map (·.1)) =
      (((List.range 384).map fun t => ctaProgTags (groupIdxOfTid t) t P.T P.N) ++
       (List.range P.T).flatMap (copyTileTags P.N)).toArray := by
  refine ⟨?_, ?_⟩
  · rw [allEvaluatedThreadsTagged_strip]
    exact (eval_threads_eq thm_groups_all hbAll htidAll).1
  · have hgf := thm_groups_find
    simp only [Bool.and_eq_true, beq_iff_eq] at hgf
    have hdynF : dSum.dynamicCopyWg = false := rfl
    have hextT : dSum.usesExtEval = true := rfl
    have hredT : dSum.hasIntReduce = true := rfl
    have hntid : dSum.ntid = 384 := rfl
    have hPerT : ∀ t < 384,
        let g? := dSum.groups.find? (fun g => g.threads.contains t)
        match g? with
        | none => False
        | some g =>
          let res := evalItemsTaggedExt dSum.carriedFolds true t (cutThreadEnv cuts L cid t) M₀ [] [] g.items
          (numberRawActsTagged res.1).1.map (·.1) = ctaProgTags (groupIdxOfTid t) t P.T P.N ∧
          res.2.map (·.map (·.1)) = (if t = 0 then (List.range P.T).flatMap (copyTileTags P.N) else []) := by
      intro t ht
      have hlen : dSum.groups.length = 9 := hgf.1
      have hfi : dSum.groups.findIdx? (fun g => g.threads.contains t) = some (groupIdxOfTid t) := by
        simpa [beq_iff_eq] using List.all_eq_true.mp hgf.2 t (List.mem_range.mpr ht)
      have hgiLt : groupIdxOfTid t < 9 := by unfold groupIdxOfTid; split_ifs <;> omega
      have hg : dSum.groups[groupIdxOfTid t]? = some (dSum.groups[groupIdxOfTid t]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      have hfind : dSum.groups.find? (fun g => g.threads.contains t) = some (dSum.groups[groupIdxOfTid t]'(by omega)) := by
        rw [find?_of_findIdx? hfi, hg]
      have hgi0_iff : groupIdxOfTid t = 0 ↔ t = 0 := by
        unfold groupIdxOfTid; by_cases h0 : t = 0
        · subst h0; simp
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp [h0]
      rw [hfind]; dsimp only
      have hev := eval_groupTags_eq (M₀ := M₀) hgiLt hg (hbAll t ht) (htidAll t ht) (fun h => hgi0_iff.mp h)
      refine ⟨?_, by simpa [hgi0_iff] using hev.2.1⟩
      rw [numberRawActsTagged_noSym _ hev.2.2, List.map_map]
      exact hev.1
    unfold allEvaluatedThreadsTagged
    simp only [hdynF, Bool.false_eq_true, ↓reduceIte, hntid, hextT, hredT]
    let evalT : Nat → (List (SyncActTag × SyncAct × ℤ) × List (Nat × Nat)) × List (List (SyncActTag × SyncAct × ℤ)) :=
      fun t => match dSum.groups.find? (fun g => g.threads.contains t) with
        | none => (([], []), [])
        | some g =>
          let r := evalItemsTaggedExt dSum.carriedFolds true t (cutThreadEnv cuts L cid t) M₀ [] [] g.items
          (numberRawActsTagged r.1, r.2)
    change ((((List.range 384).map evalT).map (·.1.1) ++ ((List.range 384).map evalT).flatMap (·.2)).toArray).map (·.map (·.1)) = _
    have hcta : ((((List.range 384).map evalT).map (·.1.1)).map (·.map (·.1))) =
        (List.range 384).map (fun t => ctaProgTags (groupIdxOfTid t) t P.T P.N) := by
      simp only [List.map_map]
      apply List.map_congr_left; intro t ht; rw [List.mem_range] at ht
      have hpt := hPerT t ht
      dsimp only [Function.comp_apply, evalT]
      cases hf : dSum.groups.find? (fun g => g.threads.contains t) with
      | none => rw [hf] at hpt; exact False.elim hpt
      | some g => rw [hf] at hpt; exact hpt.1
    have hcopy : ((((List.range 384).map evalT).flatMap (·.2)).map (·.map (·.1))) =
        (List.range P.T).flatMap (copyTileTags P.N) := by
      rw [List.flatMap_map, List.map_flatMap]
      have hcongr : (List.range 384).flatMap (fun t => (evalT t).2.map (·.map (·.1))) =
          (List.range 384).flatMap (fun t => if t = 0 then (List.range P.T).flatMap (copyTileTags P.N) else []) := by
        apply List.flatMap_congr; intro t ht; rw [List.mem_range] at ht
        have hpt := hPerT t ht
        dsimp only [evalT]
        cases hf : dSum.groups.find? (fun g => g.threads.contains t) with
        | none => rw [hf] at hpt; exact False.elim hpt
        | some g => rw [hf] at hpt; exact hpt.2
      rw [hcongr]
      have h384 : List.range 384 = 0 :: (List.range 383).map (· + 1) := by simpa using (List.range_succ_eq_map (n := 383))
      rw [h384, List.flatMap_cons]; simp [List.flatMap_map]
    have htot : ((((List.range 384).map evalT).map (·.1.1) ++ ((List.range 384).map evalT).flatMap (·.2)).map (·.map (·.1))) =
        ((List.range 384).map fun t => ctaProgTags (groupIdxOfTid t) t P.T P.N) ++ (List.range P.T).flatMap (copyTileTags P.N) := by
      rw [List.map_append, hcta, hcopy]
    rw [← htot]; simp


/-! ### Generic list indexing helpers -/

theorem flatMap_length_const {α : Type} (n c : Nat) (f : Nat → List α)
    (hlen : ∀ i < n, (f i).length = c) :
    ((List.range n).flatMap f).length = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih (fun i hi => hlen i (Nat.lt_succ_of_lt hi)), hlen n (Nat.lt_succ_self n), Nat.succ_mul]

theorem flatMap_getElem?_const {α : Type} (n c : Nat) (f : Nat → List α)
    (hlen : ∀ i < n, (f i).length = c) {k j : Nat} (hk : k < n) (hj : j < c) :
    ((List.range n).flatMap f)[k * c + j]? = (f k)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hL : ((List.range n).flatMap f).length = n * c :=
      flatMap_length_const n c f (fun i hi => hlen i (Nat.lt_succ_of_lt hi))
    by_cases hkn : k < n
    · have hlt : k * c + j < ((List.range n).flatMap f).length := by
        rw [hL]; nlinarith
      rw [List.getElem?_append_left hlt]
      exact ih (fun i hi => hlen i (Nat.lt_succ_of_lt hi)) hkn
    · have hkeq : k = n := by omega
      subst hkeq
      have hge : ((List.range k).flatMap f).length ≤ k * c + j := by rw [hL]; omega
      rw [List.getElem?_append_right hge, hL, Nat.add_sub_cancel_left]

theorem list_getElem?_of_map_fst_snd {α β : Type} {xs : List (α × β)} {as : List α} {bs : List β}
    (ha : xs.map (·.1) = as) (hb : xs.map (·.2) = bs) {i : Nat} {a : α} {b : β}
    (hia : as[i]? = some a) (hib : bs[i]? = some b) :
    xs[i]? = some (a, b) := by
  have hlt : i < xs.length := by
    have := (List.getElem?_eq_some_iff.mp hia).1
    rw [← ha, List.length_map] at this; exact this
  rw [List.getElem?_eq_getElem hlt]
  have h1 : (xs[i]'hlt).1 = a := by
    have := congrArg (·[i]?) ha
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt, hia] at this
    simpa using this
  have h2 : (xs[i]'hlt).2 = b := by
    have := congrArg (·[i]?) hb
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt, hib] at this
    simpa using this
  cases hx : xs[i]'hlt with
  | mk x y =>
    simp only [hx] at h1 h2; subst h1; subst h2; rfl

theorem array_getElem?_of_map_fst_snd {α β : Type}
    {arr : Array (List (α × β))} {tArr : Array (List α)} {aArr : Array (List β)}
    (ht : arr.map (·.map (·.1)) = tArr) (ha : arr.map (·.map (·.2)) = aArr)
    {tid idx : Nat} {tags : List α} {acts : List β} {tag : α} {act : β}
    (htid_t : tArr[tid]? = some tags) (htid_a : aArr[tid]? = some acts)
    (hi_t : tags[idx]? = some tag) (hi_a : acts[idx]? = some act) :
    ∃ xs, arr[tid]? = some xs ∧ xs[idx]? = some (tag, act) := by
  have hlt : tid < arr.size := by
    have := (Array.getElem?_eq_some_iff.mp htid_t).1
    rw [← ht, Array.size_map] at this; exact this
  refine ⟨arr[tid]'hlt, Array.getElem?_eq_getElem hlt, ?_⟩
  have h1 : (arr[tid]'hlt).map (·.1) = tags := by
    have := congrArg (·[tid]?) ht
    rw [Array.getElem?_map, Array.getElem?_eq_getElem hlt, htid_t] at this
    simpa using this
  have h2 : (arr[tid]'hlt).map (·.2) = acts := by
    have := congrArg (·[tid]?) ha
    rw [Array.getElem?_map, Array.getElem?_eq_getElem hlt, htid_a] at this
    simpa using this
  exact list_getElem?_of_map_fst_snd h1 h2 hi_t hi_a

/-! ### Exact lengths of each group's sections -/

def preLen (gi : Nat) : Nat :=
  if gi == 0 || gi == 1 || gi == 2 then 2 else if gi == 3 || gi == 4 then 4 else 3
def headLen (gi : Nat) : Nat :=
  if gi == 0 then 11 else if gi == 1 then 3 else if gi == 2 then 1
  else if gi == 3 || gi == 5 then 5 else 4
def innerLen (gi : Nat) : Nat :=
  if gi == 0 then 12 else if gi == 1 || gi == 2 then 5
  else if gi == 3 then 11 else if gi == 4 then 10
  else if gi == 5 then 9 else 8
def tailLen (gi : Nat) : Nat :=
  if gi == 0 then 6 else if gi == 1 || gi == 2 then 5
  else if gi == 7 then 11 else if gi == 8 then 10 else 8
def tileLen (gi N : Nat) : Nat :=
  headLen gi + (N - 1) * innerLen gi + tailLen gi

theorem preR_length (gi : Nat) (hgi : gi < 9) : (stripR (preR gi)).length = preLen gi := by
  interval_cases gi <;> rfl
theorem preTags_length (gi t : Nat) (hgi : gi < 9) :
    (expandPlaces t [] [] (placesPre gi)).length = preLen gi := by
  interval_cases gi <;> rfl

theorem headR_length (gi N k : Nat) (hgi : gi < 9) : (stripR (headR gi N k)).length = headLen gi := by
  interval_cases gi <;> rfl
theorem headTags_length (gi t p0 k s0 : Nat) (hgi : gi < 9) :
    (expandPlacesRel t [p0] [(0, k)] (placesHeadRel gi s0)).length = headLen gi := by
  interval_cases gi <;> rfl

theorem innerR_length (gi N k m : Nat) (hgi : gi < 9) : (stripR (innerR gi N k m)).length = innerLen gi := by
  interval_cases gi <;> rfl
theorem innerTags_length (gi t p0 p1 k m sC sN : Nat) (hgi : gi < 9) :
    (expandPlacesRel t [p0, p1] [(1, m), (0, k)] (placesInnerRel gi sC sN)).length = innerLen gi := by
  interval_cases gi <;> rfl

theorem tailR_length (gi N k : Nat) (hgi : gi < 9) : (stripR (tailR gi N k)).length = tailLen gi := by
  interval_cases gi <;> rfl
theorem tailTags_length (gi t p0 k sL : Nat) (hgi : gi < 9) :
    (expandPlacesRel t [p0] [(0, k)] (placesTailRel gi sL)).length = tailLen gi := by
  interval_cases gi <;> rfl

def tileR (gi N k : Nat) : List (SyncAct × ℤ) :=
  stripR (headR gi N k) ++
  (List.range (N - 1)).flatMap (fun m => stripR (innerR gi N k m)) ++
  stripR (tailR gi N k)

theorem tileR_length (gi N k : Nat) (hgi : gi < 9) : (tileR gi N k).length = tileLen gi N := by
  unfold tileR tileLen
  rw [List.length_append, List.length_append, headR_length gi N k hgi, tailR_length gi N k hgi,
      flatMap_length_const (N - 1) (innerLen gi) _ (fun m _ => innerR_length gi N k m hgi)]

theorem ctaTileTags_length (gi t N k : Nat) (hgi : gi < 9) : (ctaTileTags gi t N k).length = tileLen gi N := by
  unfold ctaTileTags tileLen
  rw [List.length_append, List.length_append, headTags_length gi t _ k _ hgi, tailTags_length gi t _ k _ hgi,
      flatMap_length_const (N - 1) (innerLen gi) _ (fun m _ => innerTags_length gi t _ _ k m _ _ hgi)]

theorem progOfGi_eq (gi T N : Nat) (hgi : gi < 9) :
    progOfGi gi T N =
      preR gi ++ (List.range T).flatMap (fun k => headR gi N k ++ (List.range (N - 1)).flatMap (innerR gi N k) ++ tailR gi N k) ++ postR gi T N := by
  have htile : ∀ (f : Nat → List Fwd2D.RAct),
      (∀ k, f k = headR gi N k ++ (List.range (N - 1)).flatMap (innerR gi N k) ++ tailR gi N k) →
      (List.range T).flatMap f = (List.range T).flatMap (fun k => headR gi N k ++ ((List.range (N - 1)).flatMap (innerR gi N k) ++ tailR gi N k)) :=
    fun _ hf => List.flatMap_congr fun k _ => by rw [hf k, List.append_assoc]
  have hInner : ∀ (k : Nat) (g : Nat → List Fwd2D.RAct),
      (∀ m, g m = innerR gi N k m) →
      (List.range (N - 1)).flatMap g = (List.range (N - 1)).flatMap (innerR gi N k) :=
    fun _ _ hg => List.flatMap_congr fun m _ => hg m
  interval_cases gi <;>
    (simp only [progOfGi, preR, postR, Fwd2D.prod0Prog, Fwd2D.prodW0Prog, Fwd2D.prodRestProg, Fwd2D.wg1Prog, Fwd2D.wg2Prog,
                List.append_assoc, List.append_nil, beq_self_eq_true, Bool.true_or, Bool.or_true,
                ↓reduceIte, Nat.reduceBEq, Bool.false_or, Bool.or_false, Bool.false_eq_true];
     rw [htile _ (fun k => by
       simp only [headR, tailR, Fwd2D.prod0Tile, Fwd2D.prodW0Tile, Fwd2D.prodRestTile, Fwd2D.wg1Tile, Fwd2D.wg2Tile,
                  List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
                  beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, Nat.reduceBEq,
                  Bool.false_or, Bool.or_false, Bool.false_eq_true, Bool.true_eq_false]
       rw [hInner k _ (fun m => by
         simp only [innerR, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
                    beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, Nat.reduceBEq,
                    Bool.false_or, Bool.or_false, Bool.false_eq_true])])])

theorem stripR_progOfGi (gi T N : Nat) (hgi : gi < 9) :
    stripR (progOfGi gi T N) =
      stripR (preR gi) ++ (List.range T).flatMap (tileR gi N) ++ stripR (postR gi T N) := by
  rw [progOfGi_eq gi T N hgi]
  simp only [stripR, List.map_append, List.map_flatMap]; rfl

/-! ### Exact event bundle & HB combinators -/

structure EvInfo (L : Launch ℝ) (cid : Dim3) (M₀ : Mem ℝ) (cuts : CutVal)
    (tid idx : Nat) (tag : SyncActTag) (act : SyncAct) (num : ℤ) : Prop where
  htLt : tid < dSum.numSyncThreads L cid M₀ cuts
  htag : dSum.eventTag? L cid M₀ cuts (⟨tid, htLt⟩, idx) = some tag
  hact : (dSum.syncModel L cid M₀ cuts).act ⟨tid, htLt⟩ idx = some act
  hnum : (dSum.syncPlan L cid M₀ cuts).num (⟨tid, htLt⟩, idx) = num

abbrev EvInfo.ev {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    {tid idx : Nat} {tag : SyncActTag} {act : SyncAct} {num : ℤ}
    (e : EvInfo L cid M₀ cuts tid idx tag act num) : SyncEv (dSum.numSyncThreads L cid M₀ cuts) :=
  (⟨tid, e.htLt⟩, idx)

abbrev MemBefore (L : Launch ℝ) (cid : Dim3) (M₀ : Mem ℝ) (cuts : CutVal)
    (e₁ e₂ : SyncEv (dSum.numSyncThreads L cid M₀ cuts)) : Prop :=
  (dSum.syncModel L cid M₀ cuts).BeforeWhen (dSum.syncPlan L cid M₀ cuts)
    (dSum.memPhaseAllow L cid M₀ cuts) e₁ e₂

theorem evInfo_prog_lt {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    {tid idx₁ idx₂ : Nat} {tag₁ tag₂ : SyncActTag} {act₁ act₂ : SyncAct} {n₁ n₂ : ℤ}
    (e₁ : EvInfo L cid M₀ cuts tid idx₁ tag₁ act₁ n₁)
    (e₂ : EvInfo L cid M₀ cuts tid idx₂ tag₂ act₂ n₂)
    (hlt : idx₁ < idx₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have hlen : idx₂ < ((dSum.syncModel L cid M₀ cuts).prog ⟨tid, e₁.htLt⟩).length := by
    have ha := e₂.hact; unfold SyncModel.act at ha
    exact (List.getElem?_eq_some_iff.mp ha).1
  exact SyncModel.BeforeWhen.of_prog hlt hlen

theorem evInfo_prog_le {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    {tid idx₁ idx₂ : Nat} {tag₁ tag₂ : SyncActTag} {act₁ act₂ : SyncAct} {n₁ n₂ : ℤ}
    (e₁ : EvInfo L cid M₀ cuts tid idx₁ tag₁ act₁ n₁)
    (e₂ : EvInfo L cid M₀ cuts tid idx₂ tag₂ act₂ n₂)
    (hle : idx₁ ≤ idx₂) :
    e₁.ev = e₂.ev ∨ MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (evInfo_prog_lt e₁ e₂ hlt)

theorem evInfo_hop_eq {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    {tid₁ idx₁ tid₂ idx₂ o amt : Nat} {tag₁ tag₂ : SyncActTag} {act₂ : SyncAct} {n₁ n₂ : ℤ}
    (e₁ : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib o amt) n₁)
    (e₂ : EvInfo L cid M₀ cuts tid₂ idx₂ tag₂ act₂ n₂)
    (hrel : tag₁.releasing = true) (ht₂ : tid₂ < 384)
    (hw : (∃ p, act₂ = .waitParity o p) ∨ act₂ = .waitRound o)
    (heq : n₁ = n₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have hc : (dSum.syncModel L cid M₀ cuts).contribObj? e₁.ev = some o := by
    unfold SyncModel.contribObj? SyncModel.actAt; rw [e₁.hact]
  have hw' : (dSum.syncModel L cid M₀ cuts).waitObj? e₂.ev = some o := by
    unfold SyncModel.waitObj? SyncModel.actAt; rw [e₂.hact]
    rcases hw with ⟨p, rfl⟩ | rfl <;> rfl
  have hallow : dSum.memPhaseAllow L cid M₀ cuts e₁.ev e₂.ev := by
    refine ⟨fun _ => ht₂, fun tag ht => ?_⟩
    rw [e₁.htag] at ht; cases ht; exact hrel
  exact SyncModel.BeforeWhen.of_contrib_eq_wait hc hw' (by rw [e₁.hnum, e₂.hnum]; exact heq) hallow

/-! ### CTA & Copy event lookup theorems -/

def TaggedEq (P : FwdParams) (L : Launch ℝ) (cid : Dim3) (M₀ : Mem ℝ) (cuts : CutVal) : Prop :=
  let arr := dSum.allEvaluatedThreadsTagged L cid M₀ cuts
  arr.map (·.map (·.2)) = (Fwd2D.allThreadsR P.T P.N).map stripR ∧
  arr.map (·.map (·.1)) =
    (((List.range 384).map fun t => ctaProgTags (groupIdxOfTid t) t P.T P.N) ++
     (List.range P.T).flatMap (copyTileTags P.N)).toArray

theorem mkEvInfo_of_tagged {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts)
    {tid idx : Nat} {tags : List SyncActTag} {acts : List (SyncAct × ℤ)}
    {tag : SyncActTag} {act : SyncAct} {num : ℤ}
    (htid_t : (((List.range 384).map fun t => ctaProgTags (groupIdxOfTid t) t P.T P.N) ++
               (List.range P.T).flatMap (copyTileTags P.N)).toArray[tid]? = some tags)
    (htid_a : ((Fwd2D.allThreadsR P.T P.N).map stripR)[tid]? = some acts)
    (hi_t : tags[idx]? = some tag) (hi_a : acts[idx]? = some (act, num)) :
    EvInfo L cid M₀ cuts tid idx tag act num := by
  obtain ⟨xs, hxs, hxi⟩ := array_getElem?_of_map_fst_snd hT.2 hT.1 htid_t htid_a hi_t hi_a
  obtain ⟨htLt, htag, hact, hnum⟩ := dSum.eventTag?_act_num L cid M₀ cuts hxs hxi
  exact ⟨htLt, htag, hact, hnum⟩

theorem allThreadsR_cta {T N t : Nat} (ht : t < 384) :
    ((Fwd2D.allThreadsR T N).map stripR)[t]? = some (stripR (progOfGi (groupIdxOfTid t) T N)) := by
  unfold Fwd2D.allThreadsR
  rw [Array.getElem?_map, List.getElem?_toArray]
  have hlt : t < ((List.range 384).map (Fwd2D.ctaThreadProg T N)).length := by simp [ht]
  rw [List.getElem?_append_left hlt, List.getElem?_map, List.getElem?_range ht]
  simp [progOfGi_groupIdxOfTid T N t]

theorem allTags_cta {T N t : Nat} (ht : t < 384) :
    (((List.range 384).map fun t => ctaProgTags (groupIdxOfTid t) t T N) ++
     (List.range T).flatMap (copyTileTags N)).toArray[t]? = some (ctaProgTags (groupIdxOfTid t) t T N) := by
  rw [List.getElem?_toArray]
  have hlt : t < ((List.range 384).map fun t => ctaProgTags (groupIdxOfTid t) t T N).length := by simp [ht]
  rw [List.getElem?_append_left hlt, List.getElem?_map, List.getElem?_range ht]; rfl

theorem groupIdxOfTid_lt (t : Nat) : groupIdxOfTid t < 9 := by
  unfold groupIdxOfTid; split_ifs <;> omega

theorem ctaHead_ev {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts) {t k j : Nat} (ht : t < 384) (hk : k < P.T)
    (hj : j < headLen (groupIdxOfTid t))
    {tag : SyncActTag} {act : SyncAct} {num : ℤ}
    (htag : (expandPlacesRel t [l0Place (groupIdxOfTid t)] [(0, k)] (placesHeadRel (groupIdxOfTid t) ((k * P.N) % 2)))[j]? = some tag)
    (hact : (stripR (headR (groupIdxOfTid t) P.N k))[j]? = some (act, num)) :
    EvInfo L cid M₀ cuts t (preLen (groupIdxOfTid t) + k * tileLen (groupIdxOfTid t) P.N + j) tag act num := by
  set gi := groupIdxOfTid t
  have hgi : gi < 9 := groupIdxOfTid_lt t
  have hjT : j < tileLen gi P.N := by unfold tileLen; omega
  have hIdxA : (stripR (progOfGi gi P.T P.N))[preLen gi + k * tileLen gi P.N + j]? = some (act, num) := by
    rw [stripR_progOfGi gi P.T P.N hgi, List.append_assoc]
    have hpre : (stripR (preR gi)).length = preLen gi := preR_length gi hgi
    rw [List.getElem?_append_right (by omega), hpre, Nat.add_assoc, Nat.add_sub_cancel_left]
    have hfl : ((List.range P.T).flatMap (tileR gi P.N)).length = P.T * tileLen gi P.N :=
      flatMap_length_const P.T (tileLen gi P.N) _ (fun i _ => tileR_length gi P.N i hgi)
    rw [List.getElem?_append_left (by rw [hfl]; nlinarith)]
    rw [flatMap_getElem?_const P.T (tileLen gi P.N) _ (fun i _ => tileR_length gi P.N i hgi) hk hjT]
    unfold tileR; rw [List.append_assoc, List.getElem?_append_left (by rw [headR_length gi P.N k hgi]; exact hj)]
    exact hact
  have hIdxT : (ctaProgTags gi t P.T P.N)[preLen gi + k * tileLen gi P.N + j]? = some tag := by
    unfold ctaProgTags; rw [List.append_assoc]
    have hpre : (expandPlaces t [] [] (placesPre gi)).length = preLen gi := preTags_length gi t hgi
    rw [List.getElem?_append_right (by omega), hpre, Nat.add_assoc, Nat.add_sub_cancel_left]
    have hfl : ((List.range P.T).flatMap (ctaTileTags gi t P.N)).length = P.T * tileLen gi P.N :=
      flatMap_length_const P.T (tileLen gi P.N) _ (fun i _ => ctaTileTags_length gi t P.N i hgi)
    rw [List.getElem?_append_left (by rw [hfl]; nlinarith)]
    rw [flatMap_getElem?_const P.T (tileLen gi P.N) _ (fun i _ => ctaTileTags_length gi t P.N i hgi) hk hjT]
    unfold ctaTileTags; rw [List.append_assoc, List.getElem?_append_left (by rw [headTags_length gi t _ k _ hgi]; exact hj)]
    exact htag
  exact mkEvInfo_of_tagged hT (allTags_cta ht) (allThreadsR_cta ht) hIdxT hIdxA

theorem ctaInner_ev {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts) {t k m j : Nat} (ht : t < 384) (hk : k < P.T) (hm : m < P.N - 1)
    (hj : j < innerLen (groupIdxOfTid t))
    {tag : SyncActTag} {act : SyncAct} {num : ℤ}
    (htag : (expandPlacesRel t [l0Place (groupIdxOfTid t), l1Place (groupIdxOfTid t)] [(1, m), (0, k)]
               (placesInnerRel (groupIdxOfTid t) ((k * P.N + m) % 2) ((k * P.N + m + 1) % 2)))[j]? = some tag)
    (hact : (stripR (innerR (groupIdxOfTid t) P.N k m))[j]? = some (act, num)) :
    EvInfo L cid M₀ cuts t
      (preLen (groupIdxOfTid t) + k * tileLen (groupIdxOfTid t) P.N + headLen (groupIdxOfTid t) +
        m * innerLen (groupIdxOfTid t) + j) tag act num := by
  set gi := groupIdxOfTid t
  have hgi : gi < 9 := groupIdxOfTid_lt t
  have hOff : headLen gi + m * innerLen gi + j < tileLen gi P.N := by
    unfold tileLen; nlinarith
  have hEq : preLen gi + k * tileLen gi P.N + headLen gi + m * innerLen gi + j =
             preLen gi + (k * tileLen gi P.N + (headLen gi + m * innerLen gi + j)) := by omega
  rw [hEq]
  have hIdxA : (stripR (progOfGi gi P.T P.N))[preLen gi + (k * tileLen gi P.N + (headLen gi + m * innerLen gi + j))]? = some (act, num) := by
    rw [stripR_progOfGi gi P.T P.N hgi, List.append_assoc]
    have hpre : (stripR (preR gi)).length = preLen gi := preR_length gi hgi
    rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
    have hfl : ((List.range P.T).flatMap (tileR gi P.N)).length = P.T * tileLen gi P.N :=
      flatMap_length_const P.T (tileLen gi P.N) _ (fun i _ => tileR_length gi P.N i hgi)
    rw [List.getElem?_append_left (by rw [hfl]; nlinarith)]
    rw [flatMap_getElem?_const P.T (tileLen gi P.N) _ (fun i _ => tileR_length gi P.N i hgi) hk hOff]
    unfold tileR
    have hhead : (stripR (headR gi P.N k)).length = headLen gi := headR_length gi P.N k hgi
    have hflI : ((List.range (P.N - 1)).flatMap (fun m => stripR (innerR gi P.N k m))).length = (P.N - 1) * innerLen gi :=
      flatMap_length_const (P.N - 1) (innerLen gi) _ (fun i _ => innerR_length gi P.N k i hgi)
    rw [List.getElem?_append_left (by rw [List.length_append, hhead, hflI]; nlinarith)]
    rw [List.getElem?_append_right (by rw [hhead]; omega), hhead, Nat.add_assoc, Nat.add_sub_cancel_left]
    rw [flatMap_getElem?_const (P.N - 1) (innerLen gi) _ (fun i _ => innerR_length gi P.N k i hgi) hm hj]
    exact hact
  have hIdxT : (ctaProgTags gi t P.T P.N)[preLen gi + (k * tileLen gi P.N + (headLen gi + m * innerLen gi + j))]? = some tag := by
    unfold ctaProgTags; rw [List.append_assoc]
    have hpre : (expandPlaces t [] [] (placesPre gi)).length = preLen gi := preTags_length gi t hgi
    rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
    have hfl : ((List.range P.T).flatMap (ctaTileTags gi t P.N)).length = P.T * tileLen gi P.N :=
      flatMap_length_const P.T (tileLen gi P.N) _ (fun i _ => ctaTileTags_length gi t P.N i hgi)
    rw [List.getElem?_append_left (by rw [hfl]; nlinarith)]
    rw [flatMap_getElem?_const P.T (tileLen gi P.N) _ (fun i _ => ctaTileTags_length gi t P.N i hgi) hk hOff]
    unfold ctaTileTags
    have hhead : (expandPlacesRel t [l0Place gi] [(0, k)] (placesHeadRel gi ((k * P.N) % 2))).length = headLen gi :=
      headTags_length gi t _ k _ hgi
    have hflI : ((List.range (P.N - 1)).flatMap fun m =>
        expandPlacesRel t [l0Place gi, l1Place gi] [(1, m), (0, k)]
          (placesInnerRel gi ((k * P.N + m) % 2) ((k * P.N + m + 1) % 2))).length = (P.N - 1) * innerLen gi :=
      flatMap_length_const (P.N - 1) (innerLen gi) _ (fun i _ => innerTags_length gi t _ _ k i _ _ hgi)
    rw [List.getElem?_append_left (by rw [List.length_append, hhead, hflI]; nlinarith)]
    rw [List.getElem?_append_right (by rw [hhead]; omega), hhead, Nat.add_assoc, Nat.add_sub_cancel_left]
    rw [flatMap_getElem?_const (P.N - 1) (innerLen gi) _ (fun i _ => innerTags_length gi t _ _ k i _ _ hgi) hm hj]
    exact htag
  exact mkEvInfo_of_tagged hT (allTags_cta ht) (allThreadsR_cta ht) hIdxT hIdxA

theorem ctaTail_ev {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts) {t k j : Nat} (ht : t < 384) (hk : k < P.T)
    (hj : j < tailLen (groupIdxOfTid t))
    {tag : SyncActTag} {act : SyncAct} {num : ℤ}
    (htag : (expandPlacesRel t [l0Place (groupIdxOfTid t)] [(0, k)]
               (placesTailRel (groupIdxOfTid t) ((k * P.N + (P.N - 1)) % 2)))[j]? = some tag)
    (hact : (stripR (tailR (groupIdxOfTid t) P.N k))[j]? = some (act, num)) :
    EvInfo L cid M₀ cuts t
      (preLen (groupIdxOfTid t) + k * tileLen (groupIdxOfTid t) P.N + headLen (groupIdxOfTid t) +
        (P.N - 1) * innerLen (groupIdxOfTid t) + j) tag act num := by
  set gi := groupIdxOfTid t
  have hgi : gi < 9 := groupIdxOfTid_lt t
  have hOff : headLen gi + (P.N - 1) * innerLen gi + j < tileLen gi P.N := by
    unfold tileLen; omega
  have hEq : preLen gi + k * tileLen gi P.N + headLen gi + (P.N - 1) * innerLen gi + j =
             preLen gi + (k * tileLen gi P.N + (headLen gi + (P.N - 1) * innerLen gi + j)) := by omega
  rw [hEq]
  have hIdxA : (stripR (progOfGi gi P.T P.N))[preLen gi + (k * tileLen gi P.N + (headLen gi + (P.N - 1) * innerLen gi + j))]? = some (act, num) := by
    rw [stripR_progOfGi gi P.T P.N hgi, List.append_assoc]
    have hpre : (stripR (preR gi)).length = preLen gi := preR_length gi hgi
    rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
    have hfl : ((List.range P.T).flatMap (tileR gi P.N)).length = P.T * tileLen gi P.N :=
      flatMap_length_const P.T (tileLen gi P.N) _ (fun i _ => tileR_length gi P.N i hgi)
    rw [List.getElem?_append_left (by rw [hfl]; nlinarith)]
    rw [flatMap_getElem?_const P.T (tileLen gi P.N) _ (fun i _ => tileR_length gi P.N i hgi) hk hOff]
    unfold tileR
    have hhead : (stripR (headR gi P.N k)).length = headLen gi := headR_length gi P.N k hgi
    have hflI : ((List.range (P.N - 1)).flatMap (fun m => stripR (innerR gi P.N k m))).length = (P.N - 1) * innerLen gi :=
      flatMap_length_const (P.N - 1) (innerLen gi) _ (fun i _ => innerR_length gi P.N k i hgi)
    rw [List.getElem?_append_right (by rw [List.length_append, hhead, hflI]; omega)]
    rw [List.length_append, hhead, hflI, Nat.add_sub_cancel_left]
    exact hact
  have hIdxT : (ctaProgTags gi t P.T P.N)[preLen gi + (k * tileLen gi P.N + (headLen gi + (P.N - 1) * innerLen gi + j))]? = some tag := by
    unfold ctaProgTags; rw [List.append_assoc]
    have hpre : (expandPlaces t [] [] (placesPre gi)).length = preLen gi := preTags_length gi t hgi
    rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
    have hfl : ((List.range P.T).flatMap (ctaTileTags gi t P.N)).length = P.T * tileLen gi P.N :=
      flatMap_length_const P.T (tileLen gi P.N) _ (fun i _ => ctaTileTags_length gi t P.N i hgi)
    rw [List.getElem?_append_left (by rw [hfl]; nlinarith)]
    rw [flatMap_getElem?_const P.T (tileLen gi P.N) _ (fun i _ => ctaTileTags_length gi t P.N i hgi) hk hOff]
    unfold ctaTileTags
    have hhead : (expandPlacesRel t [l0Place gi] [(0, k)] (placesHeadRel gi ((k * P.N) % 2))).length = headLen gi :=
      headTags_length gi t _ k _ hgi
    have hflI : ((List.range (P.N - 1)).flatMap fun m =>
        expandPlacesRel t [l0Place gi, l1Place gi] [(1, m), (0, k)]
          (placesInnerRel gi ((k * P.N + m) % 2) ((k * P.N + m + 1) % 2))).length = (P.N - 1) * innerLen gi :=
      flatMap_length_const (P.N - 1) (innerLen gi) _ (fun i _ => innerTags_length gi t _ _ k i _ _ hgi)
    rw [List.getElem?_append_right (by rw [List.length_append, hhead, hflI]; omega)]
    rw [List.length_append, hhead, hflI, Nat.add_sub_cancel_left]
    exact htag
  exact mkEvInfo_of_tagged hT (allTags_cta ht) (allThreadsR_cta ht) hIdxT hIdxA

theorem copyTile_length (N k : Nat) (hN : 1 ≤ N) :
    (Fwd2D.copyThreadsTile N k).length = 2 * N + 1 := by
  unfold Fwd2D.copyThreadsTile
  rw [List.length_append, flatMap_length_const (N - 1) 2 _ (fun _ _ => rfl)]
  simp; omega

theorem copyTileTags_length (N k : Nat) (hN : 1 ≤ N) :
    (copyTileTags N k).length = 2 * N + 1 := by
  unfold copyTileTags copyPlacesHead copyPlacesInner expandCopyPlaces
  rw [List.length_append, flatMap_length_const (N - 1) 2 _ (fun _ _ => rfl)]
  simp; omega

theorem copyHead_ev {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts) {k j : Nat} (hk : k < P.T) (hj : j < 3)
    {pl : Nat} {a0 : SyncAct × ℤ} {act : SyncAct} {num : ℤ}
    (hpl : (copyPlacesHead 0 ((k * P.N) % 2))[j]? = some pl)
    (hact : ((Fwd2D.copyThreadsTile P.N k)[j]?.map stripR) = some [a0, (act, num)]) :
    EvInfo L cid M₀ cuts (384 + k * (2 * P.N + 1) + j) 1
      ⟨0, [53, pl], [(0, k)], true, true⟩ act num := by
  have hN := P.hN_pos
  have hjN : j < 2 * P.N + 1 := by omega
  have hEq : 384 + k * (2 * P.N + 1) + j = 384 + (k * (2 * P.N + 1) + j) := by omega
  have hA : ((Fwd2D.allThreadsR P.T P.N).map stripR)[384 + (k * (2 * P.N + 1) + j)]? =
      some [a0, (act, num)] := by
    unfold Fwd2D.allThreadsR
    rw [Array.getElem?_map, List.getElem?_toArray]
    have hL : ((List.range 384).map (Fwd2D.ctaThreadProg P.T P.N)).length = 384 := by simp
    rw [List.getElem?_append_right (by omega), hL, Nat.add_sub_cancel_left]
    rw [flatMap_getElem?_const P.T (2 * P.N + 1) _ (fun i _ => copyTile_length P.N i hN) hk hjN]
    exact hact
  have hTg : (((List.range 384).map fun t => ctaProgTags (groupIdxOfTid t) t P.T P.N) ++
      (List.range P.T).flatMap (copyTileTags P.N)).toArray[384 + (k * (2 * P.N + 1) + j)]? =
      some (List.replicate 2 ⟨0, [53, pl], [(0, k)], true, true⟩) := by
    rw [List.getElem?_toArray]
    have hL : ((List.range 384).map fun t => ctaProgTags (groupIdxOfTid t) t P.T P.N).length = 384 := by simp
    rw [List.getElem?_append_right (by omega), hL, Nat.add_sub_cancel_left]
    rw [flatMap_getElem?_const P.T (2 * P.N + 1) _ (fun i _ => copyTileTags_length P.N i hN) hk hjN]
    unfold copyTileTags
    have hL3 : (expandCopyPlaces 0 [53] [(0, k)] (copyPlacesHead 0 ((k * P.N) % 2))).length = 3 := rfl
    rw [List.getElem?_append_left (by omega)]
    unfold expandCopyPlaces; rw [List.getElem?_map, hpl]; rfl
  rw [hEq]
  exact mkEvInfo_of_tagged hT hTg hA rfl rfl

theorem copyInner_ev {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hT : TaggedEq P L cid M₀ cuts) {k m j : Nat} (hk : k < P.T) (hm : m < P.N - 1) (hj : j < 2)
    {pl : Nat} {a0 : SyncAct × ℤ} {act : SyncAct} {num : ℤ}
    (hpl : (copyPlacesInner 0 ((k * P.N + m + 1) % 2))[j]? = some pl)
    (hact : (stripR ((copyInnerR P.N k m)[j]'(by unfold copyInnerR; interval_cases j <;> simp))) = [a0, (act, num)]) :
    EvInfo L cid M₀ cuts (384 + k * (2 * P.N + 1) + 3 + 2 * m + j) 1
      ⟨0, [53, 19, pl], [(1, m), (0, k)], true, true⟩ act num := by
  have hN := P.hN_pos
  have hjN : 3 + (2 * m + j) < 2 * P.N + 1 := by omega
  have hEq : 384 + k * (2 * P.N + 1) + 3 + 2 * m + j = 384 + (k * (2 * P.N + 1) + (3 + (2 * m + j))) := by omega
  have hA : ((Fwd2D.allThreadsR P.T P.N).map stripR)[384 + (k * (2 * P.N + 1) + (3 + (2 * m + j)))]? =
      some [a0, (act, num)] := by
    unfold Fwd2D.allThreadsR
    rw [Array.getElem?_map, List.getElem?_toArray]
    have hL : ((List.range 384).map (Fwd2D.ctaThreadProg P.T P.N)).length = 384 := by simp
    rw [List.getElem?_append_right (by omega), hL, Nat.add_sub_cancel_left]
    rw [flatMap_getElem?_const P.T (2 * P.N + 1) _ (fun i _ => copyTile_length P.N i hN) hk hjN]
    unfold Fwd2D.copyThreadsTile
    rw [List.getElem?_append_right (by simp), show ([_, _, _] : List (List Fwd2D.RAct)).length = 3 from rfl,
        Nat.add_sub_cancel_left]
    have hmul : 2 * m + j = m * 2 + j := by omega
    rw [hmul, flatMap_getElem?_const (P.N - 1) 2 _ (fun _ _ => rfl) hm hj]
    have hci : (copyInnerR P.N k m)[j]? = some ((copyInnerR P.N k m)[j]'(by unfold copyInnerR; interval_cases j <;> simp)) :=
      List.getElem?_eq_getElem _
    change Option.map stripR ((copyInnerR P.N k m)[j]?) = some [a0, (act, num)]
    rw [hci]; simp [hact]
  have hTg : (((List.range 384).map fun t => ctaProgTags (groupIdxOfTid t) t P.T P.N) ++
      (List.range P.T).flatMap (copyTileTags P.N)).toArray[384 + (k * (2 * P.N + 1) + (3 + (2 * m + j)))]? =
      some (List.replicate 2 ⟨0, [53, 19, pl], [(1, m), (0, k)], true, true⟩) := by
    rw [List.getElem?_toArray]
    have hL : ((List.range 384).map fun t => ctaProgTags (groupIdxOfTid t) t P.T P.N).length = 384 := by simp
    rw [List.getElem?_append_right (by omega), hL, Nat.add_sub_cancel_left]
    rw [flatMap_getElem?_const P.T (2 * P.N + 1) _ (fun i _ => copyTileTags_length P.N i hN) hk hjN]
    unfold copyTileTags
    have hL3 : (expandCopyPlaces 0 [53] [(0, k)] (copyPlacesHead 0 ((k * P.N) % 2))).length = 3 := rfl
    rw [List.getElem?_append_right (by omega), hL3, Nat.add_sub_cancel_left]
    have hmul : 2 * m + j = m * 2 + j := by omega
    rw [hmul, flatMap_getElem?_const (P.N - 1) 2 _ (fun _ _ => rfl) hm hj]
    unfold expandCopyPlaces; rw [List.getElem?_map, hpl]; rfl
  rw [hEq]
  exact mkEvInfo_of_tagged hT hTg hA rfl rfl

/-! ### Concrete Sync Event Getters for V, K, Q, Vt, O -/

section ConcreteEvs

variable {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}

-- Copy completions
theorem ev_copyV0 (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    EvInfo L cid M₀ cuts (384 + k * (2 * P.N + 1) + 0) 1
      ⟨0, [53, 6 + (k * P.N) % 2], [(0, k)], true, true⟩
      (.contrib (Fwd2D.oVFull ((k * P.N) % 2)) 28672) ((k * P.N / 2 : Nat) : ℤ) :=
  copyHead_ev hT hk (j := 0) (by omega) rfl (by unfold Fwd2D.copyThreadsTile stripR Fwd2D.actWaitP Fwd2D.actContrib; rfl)

theorem ev_copyK0 (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    EvInfo L cid M₀ cuts (384 + k * (2 * P.N + 1) + 1) 1
      ⟨0, [53, 12 + (k * P.N) % 2], [(0, k)], true, true⟩
      (.contrib (Fwd2D.oKFull ((k * P.N) % 2)) 28672) ((k * P.N / 2 : Nat) : ℤ) :=
  copyHead_ev hT hk (j := 1) (by omega) rfl (by unfold Fwd2D.copyThreadsTile stripR Fwd2D.actWaitP Fwd2D.actContrib; rfl)

theorem ev_copyQ0 (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    EvInfo L cid M₀ cuts (384 + k * (2 * P.N + 1) + 2) 1
      ⟨0, [53, 17], [(0, k)], true, true⟩
      (.contrib Fwd2D.oQFull 16384) (k : ℤ) :=
  copyHead_ev hT hk (j := 2) (by omega) rfl (by unfold Fwd2D.copyThreadsTile stripR Fwd2D.actWaitP Fwd2D.actContrib; rfl)

theorem ev_copyV1 (hT : TaggedEq P L cid M₀ cuts) {k m : Nat} (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts (384 + k * (2 * P.N + 1) + 3 + 2 * m + 0) 1
      ⟨0, [53, 19, 4 + (k * P.N + m + 1) % 2], [(1, m), (0, k)], true, true⟩
      (.contrib (Fwd2D.oVFull ((k * P.N + m + 1) % 2)) 28672) (((k * P.N + m + 1) / 2 : Nat) : ℤ) :=
  copyInner_ev hT hk hm (j := 0) (by omega) rfl (by unfold copyInnerR stripR Fwd2D.actWaitP Fwd2D.actContrib; rfl)

theorem ev_copyK1 (hT : TaggedEq P L cid M₀ cuts) {k m : Nat} (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts (384 + k * (2 * P.N + 1) + 3 + 2 * m + 1) 1
      ⟨0, [53, 19, 10 + (k * P.N + m + 1) % 2], [(1, m), (0, k)], true, true⟩
      (.contrib (Fwd2D.oKFull ((k * P.N + m + 1) % 2)) 28672) (((k * P.N + m + 1) / 2 : Nat) : ℤ) :=
  copyInner_ev hT hk hm (j := 1) (by omega) rfl (by unfold copyInnerR stripR Fwd2D.actWaitP Fwd2D.actContrib; rfl)

-- Thread 0 (g=0) key events
abbrev idxHead (gi N k j : Nat) : Nat := preLen gi + k * tileLen gi N + j
abbrev idxInner (gi N k m j : Nat) : Nat := preLen gi + k * tileLen gi N + headLen gi + m * innerLen gi + j
abbrev idxTail (gi N k j : Nat) : Nat := preLen gi + k * tileLen gi N + headLen gi + (N - 1) * innerLen gi + j

theorem ev_t0_head_vEmptyW (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    EvInfo L cid M₀ cuts 0 (idxHead 0 P.N k 0)
      ⟨0, [53, 2 + (k * P.N) % 2], [(0, k)], false, true⟩
      (.waitParity (Fwd2D.oVEmpty ((k * P.N) % 2)) (Fwd2D.parNat ((k * P.N / 2 : Nat) - 1)))
      (((k * P.N / 2 : Nat) : ℤ) - 1) :=
  ctaHead_ev hT (t := 0) (by omega) hk (j := 0) (by decide) rfl rfl

theorem ev_t0_head_kEmptyW (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    EvInfo L cid M₀ cuts 0 (idxHead 0 P.N k 3)
      ⟨0, [53, 8 + (k * P.N) % 2], [(0, k)], false, true⟩
      (.waitParity (Fwd2D.oKEmpty ((k * P.N) % 2)) (Fwd2D.parNat ((k * P.N / 2 : Nat) - 1)))
      (((k * P.N / 2 : Nat) : ℤ) - 1) :=
  ctaHead_ev hT (t := 0) (by omega) hk (j := 3) (by decide) rfl rfl

theorem ev_t0_head_bar8W (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    EvInfo L cid M₀ cuts 0 (idxHead 0 P.N k 7)
      ⟨0, [53, 14], [(0, k)], false, true⟩
      (.waitRound Fwd2D.oBar8) (k : ℤ) :=
  ctaHead_ev hT (t := 0) (by omega) hk (j := 7) (by decide) rfl rfl

theorem ev_t0_inner_vEmptyW (hT : TaggedEq P L cid M₀ cuts) {k m : Nat} (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts 0 (idxInner 0 P.N k m 0)
      ⟨0, [53, 19, (k * P.N + m + 1) % 2], [(1, m), (0, k)], false, true⟩
      (.waitParity (Fwd2D.oVEmpty ((k * P.N + m + 1) % 2)) (Fwd2D.parNat (((k * P.N + m + 1) / 2 : Nat) - 1)))
      ((((k * P.N + m + 1) / 2 : Nat) : ℤ) - 1) :=
  ctaInner_ev hT (t := 0) (by omega) hk hm (j := 0) (by decide) rfl rfl

theorem ev_t0_inner_kEmptyW (hT : TaggedEq P L cid M₀ cuts) {k m : Nat} (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts 0 (idxInner 0 P.N k m 3)
      ⟨0, [53, 19, 6 + (k * P.N + m + 1) % 2], [(1, m), (0, k)], false, true⟩
      (.waitParity (Fwd2D.oKEmpty ((k * P.N + m + 1) % 2)) (Fwd2D.parNat (((k * P.N + m + 1) / 2 : Nat) - 1)))
      ((((k * P.N + m + 1) / 2 : Nat) : ℤ) - 1) :=
  ctaInner_ev hT (t := 0) (by omega) hk hm (j := 3) (by decide) rfl rfl

theorem ev_t0_inner_bar2W (hT : TaggedEq P L cid M₀ cuts) {k m : Nat} (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts 0 (idxInner 0 P.N k m 10)
      ⟨0, [53, 19, 18], [(1, m), (0, k)], false, true⟩
      (.waitRound Fwd2D.oBar2) ((k * P.N + m : Nat) : ℤ) :=
  ctaInner_ev hT (t := 0) (by omega) hk hm (j := 10) (by decide) rfl rfl

theorem ev_t0_inner_vEmptyC (hT : TaggedEq P L cid M₀ cuts) {k m : Nat} (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts 0 (idxInner 0 P.N k m 11)
      ⟨0, [53, 19, 19 + (k * P.N + m) % 2], [(1, m), (0, k)], false, true⟩
      (.contrib (Fwd2D.oVEmpty ((k * P.N + m) % 2)) 1) (((k * P.N + m) / 2 : Nat) : ℤ) :=
  ctaInner_ev hT (t := 0) (by omega) hk hm (j := 11) (by decide) rfl rfl

theorem ev_t0_tail_bar2W (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    EvInfo L cid M₀ cuts 0 (idxTail 0 P.N k 4)
      ⟨0, [53, 26], [(0, k)], false, true⟩
      (.waitRound Fwd2D.oBar2) ((k * P.N + (P.N - 1) : Nat) : ℤ) :=
  ctaTail_ev hT (t := 0) (by omega) hk (j := 4) (by decide) rfl rfl

theorem ev_t0_tail_vEmptyC (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    EvInfo L cid M₀ cuts 0 (idxTail 0 P.N k 5)
      ⟨0, [53, 27 + (k * P.N + (P.N - 1)) % 2], [(0, k)], false, true⟩
      (.contrib (Fwd2D.oVEmpty ((k * P.N + (P.N - 1)) % 2)) 1) (((k * P.N + (P.N - 1)) / 2 : Nat) : ℤ) :=
  ctaTail_ev hT (t := 0) (by omega) hk (j := 5) (by decide) rfl rfl

-- WG0 (t < 128, g = 0..2) uniform events
theorem groupIdxOfTid_wg0 {t : Nat} (ht : t < 128) : groupIdxOfTid t < 3 := by
  unfold groupIdxOfTid; split_ifs <;> omega

def wg0BarOIdx (gi : Nat) : Nat := if gi == 0 then 10 else if gi == 1 then 2 else 0
def wg0BarOPl (gi : Nat) : Nat := if gi == 0 then 18 else if gi == 1 then 4 else 1
def wg0InnerOff (gi : Nat) : Nat := if gi == 0 then 6 else 0
def wg0InnerBasePl (gi : Nat) : Nat := if gi == 0 then 12 else 0
def wg0TailBasePl (gi : Nat) : Nat := if gi == 0 then 20 else if gi == 1 then 6 else 3

theorem ev_wg0_head_barOW (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht : t < 128) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxHead (groupIdxOfTid t) P.N k (wg0BarOIdx (groupIdxOfTid t)))
      ⟨t, [l0Place (groupIdxOfTid t), wg0BarOPl (groupIdxOfTid t)], [(0, k)], false, true⟩
      (.waitParity Fwd2D.oBarO (Fwd2D.parNat ((k : ℤ) - 1))) ((k : ℤ) - 1) := by
  have hgi := groupIdxOfTid_wg0 ht
  apply ctaHead_ev hT (by omega) hk (by generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl

theorem ev_wg0_inner_vFullW (hT : TaggedEq P L cid M₀ cuts) {t k m : Nat} (ht : t < 128) (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts t (idxInner (groupIdxOfTid t) P.N k m (wg0InnerOff (groupIdxOfTid t)))
      ⟨t, [l0Place (groupIdxOfTid t), l1Place (groupIdxOfTid t), wg0InnerBasePl (groupIdxOfTid t) + (k * P.N + m) % 2], [(1, m), (0, k)], false, true⟩
      (.waitParity (Fwd2D.oVFull ((k * P.N + m) % 2)) (Fwd2D.parNat ((k * P.N + m) / 2 : Nat)))
      (((k * P.N + m) / 2 : Nat) : ℤ) := by
  have hgi := groupIdxOfTid_wg0 ht
  apply ctaInner_ev hT (by omega) hk hm (by generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> simp [expandPlacesRel, placesInnerRel, placesInner, wg0InnerOff, wg0InnerBasePl]
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl

theorem ev_wg0_inner_vtEmptyW (hT : TaggedEq P L cid M₀ cuts) {t k m : Nat} (ht : t < 128) (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts t (idxInner (groupIdxOfTid t) P.N k m (wg0InnerOff (groupIdxOfTid t) + 1))
      ⟨t, [l0Place (groupIdxOfTid t), l1Place (groupIdxOfTid t), wg0InnerBasePl (groupIdxOfTid t) + 2 + (k * P.N + m) % 2], [(1, m), (0, k)], false, true⟩
      (.waitParity (Fwd2D.oVtEmpty ((k * P.N + m) % 2)) (Fwd2D.parNat (((k * P.N + m) / 2 : Nat) - 1)))
      ((((k * P.N + m) / 2 : Nat) : ℤ) - 1) := by
  have hgi := groupIdxOfTid_wg0 ht
  apply ctaInner_ev hT (by omega) hk hm (by generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl

theorem ev_wg0_inner_vtFullC (hT : TaggedEq P L cid M₀ cuts) {t k m : Nat} (ht : t < 128) (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts t (idxInner (groupIdxOfTid t) P.N k m (wg0InnerOff (groupIdxOfTid t) + 2))
      ⟨t, [l0Place (groupIdxOfTid t), l1Place (groupIdxOfTid t), wg0InnerBasePl (groupIdxOfTid t) + 4 + (k * P.N + m) % 2], [(1, m), (0, k)], false, true⟩
      (.contrib (Fwd2D.oVtFull ((k * P.N + m) % 2)) 1) (((k * P.N + m) / 2 : Nat) : ℤ) := by
  have hgi := groupIdxOfTid_wg0 ht
  apply ctaInner_ev hT (by omega) hk hm (by generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl

theorem ev_wg0_inner_bar2C (hT : TaggedEq P L cid M₀ cuts) {t k m : Nat} (ht : t < 128) (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts t (idxInner (groupIdxOfTid t) P.N k m (wg0InnerOff (groupIdxOfTid t) + 3))
      ⟨t, [l0Place (groupIdxOfTid t), l1Place (groupIdxOfTid t), wg0InnerBasePl (groupIdxOfTid t) + 6], [(1, m), (0, k)], false, true⟩
      (.contrib Fwd2D.oBar2 1) ((k * P.N + m : Nat) : ℤ) := by
  have hgi := groupIdxOfTid_wg0 ht
  apply ctaInner_ev hT (by omega) hk hm (by generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl

theorem ev_wg0_tail_vFullW (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht : t < 128) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxTail (groupIdxOfTid t) P.N k 0)
      ⟨t, [l0Place (groupIdxOfTid t), wg0TailBasePl (groupIdxOfTid t) + (k * P.N + (P.N - 1)) % 2], [(0, k)], false, true⟩
      (.waitParity (Fwd2D.oVFull ((k * P.N + (P.N - 1)) % 2)) (Fwd2D.parNat ((k * P.N + (P.N - 1)) / 2 : Nat)))
      (((k * P.N + (P.N - 1)) / 2 : Nat) : ℤ) := by
  have hgi := groupIdxOfTid_wg0 ht
  apply ctaTail_ev hT (by omega) hk (by generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl

theorem ev_wg0_tail_vtEmptyW (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht : t < 128) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxTail (groupIdxOfTid t) P.N k 1)
      ⟨t, [l0Place (groupIdxOfTid t), wg0TailBasePl (groupIdxOfTid t) + 2 + (k * P.N + (P.N - 1)) % 2], [(0, k)], false, true⟩
      (.waitParity (Fwd2D.oVtEmpty ((k * P.N + (P.N - 1)) % 2)) (Fwd2D.parNat (((k * P.N + (P.N - 1)) / 2 : Nat) - 1)))
      ((((k * P.N + (P.N - 1)) / 2 : Nat) : ℤ) - 1) := by
  have hgi := groupIdxOfTid_wg0 ht
  apply ctaTail_ev hT (by omega) hk (by generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl

theorem ev_wg0_tail_vtFullC (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht : t < 128) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxTail (groupIdxOfTid t) P.N k 2)
      ⟨t, [l0Place (groupIdxOfTid t), wg0TailBasePl (groupIdxOfTid t) + 4 + (k * P.N + (P.N - 1)) % 2], [(0, k)], false, true⟩
      (.contrib (Fwd2D.oVtFull ((k * P.N + (P.N - 1)) % 2)) 1) (((k * P.N + (P.N - 1)) / 2 : Nat) : ℤ) := by
  have hgi := groupIdxOfTid_wg0 ht
  apply ctaTail_ev hT (by omega) hk (by generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl

theorem ev_wg0_tail_bar2C (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht : t < 128) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxTail (groupIdxOfTid t) P.N k 3)
      ⟨t, [l0Place (groupIdxOfTid t), wg0TailBasePl (groupIdxOfTid t) + 6], [(0, k)], false, true⟩
      (.contrib Fwd2D.oBar2 1) ((k * P.N + (P.N - 1) : Nat) : ℤ) := by
  have hgi := groupIdxOfTid_wg0 ht
  apply ctaTail_ev hT (by omega) hk (by generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at hgi ⊢; interval_cases gi <;> rfl

-- Consumer (128 <= t < 384, g = 3..8) uniform events
theorem groupIdxOfTid_cons {t : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) :
    3 ≤ groupIdxOfTid t ∧ groupIdxOfTid t < 9 := by
  unfold groupIdxOfTid; split_ifs <;> simp_all <;> omega

theorem groupIdxOfTid_wg1 {t : Nat} (ht1 : 128 ≤ t) (ht2 : t < 256) :
    groupIdxOfTid t = 3 ∨ groupIdxOfTid t = 4 := by
  unfold groupIdxOfTid; split_ifs <;> simp_all <;> omega

theorem groupIdxOfTid_wg2 {t : Nat} (ht1 : 256 ≤ t) (ht2 : t < 384) :
    5 ≤ groupIdxOfTid t ∧ groupIdxOfTid t < 9 := by
  unfold groupIdxOfTid; split_ifs <;> simp_all <;> omega

def consWgId (gi : Nat) : Nat := if gi == 3 || gi == 4 then 1 else 2
def consTailBar8Pl (gi : Nat) : Nat := if gi == 3 || gi == 5 then 23 else 21
def consTailVtFullPl (gi : Nat) : Nat := if gi == 3 || gi == 5 then 24 else 22
def consTailVtEmptyPl (gi : Nat) : Nat := if gi == 3 || gi == 5 then 48 else 46
def consTailBar1WPl (gi : Nat) : Nat := if gi == 3 || gi == 5 then 82 else 80
def consTailBar1CPl (gi : Nat) : Nat := if gi == 3 || gi == 5 then 83 else 81
def consInnerWg1Idx (gi : Nat) : Nat := if gi == 3 || gi == 4 then 7 else 5
def consInnerWg1Pl (gi : Nat) : Nat := if gi == 3 || gi == 4 then 32 else 28
def consInnerVtEmptyIdx (gi : Nat) : Nat :=
  if gi == 3 then 10 else if gi == 4 then 9 else if gi == 5 then 8 else 7
def consInnerVtEmptyPl (gi : Nat) : Nat :=
  if gi == 3 then 42 else if gi == 4 then 40 else if gi == 5 then 38 else 36

theorem ev_cons_head_qFullW (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxHead (groupIdxOfTid t) P.N k 0)
      ⟨t, [l0Place (groupIdxOfTid t), 1], [(0, k)], false, true⟩
      (.waitParity Fwd2D.oQFull (Fwd2D.parNat k)) (k : ℤ) := by
  have ⟨h1, h2⟩ := groupIdxOfTid_cons ht1 ht2
  apply ctaHead_ev hT ht2 hk (by generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl

theorem ev_cons_head_kFullW (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxHead (groupIdxOfTid t) P.N k 1)
      ⟨t, [l0Place (groupIdxOfTid t), 2 + (k * P.N) % 2], [(0, k)], false, true⟩
      (.waitParity (Fwd2D.oKFull ((k * P.N) % 2)) (Fwd2D.parNat (k * P.N / 2 : Nat))) ((k * P.N / 2 : Nat) : ℤ) := by
  have ⟨h1, h2⟩ := groupIdxOfTid_cons ht1 ht2
  apply ctaHead_ev hT ht2 hk (by generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl

theorem ev_cons_head_wgWait (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxHead (groupIdxOfTid t) P.N k 3)
      ⟨t, [l0Place (groupIdxOfTid t), 14], [(0, k)], false, true⟩
      (.waitParity (Fwd2D.oWg (consWgId (groupIdxOfTid t)) (2 * (k * P.N))) 0) 0 := by
  have ⟨h1, h2⟩ := groupIdxOfTid_cons ht1 ht2
  apply ctaHead_ev hT ht2 hk (by generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl

theorem ev_t128_head_kEmptyC (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    EvInfo L cid M₀ cuts 128 (idxHead 3 P.N k 4)
      ⟨128, [27, 16 + (k * P.N) % 2], [(0, k)], false, true⟩
      (.contrib (Fwd2D.oKEmpty ((k * P.N) % 2)) 1) ((k * P.N / 2 : Nat) : ℤ) :=
  ctaHead_ev hT (t := 128) (by omega) hk (j := 4) (by decide) rfl rfl

theorem ev_t256_head_kEmptyC (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    EvInfo L cid M₀ cuts 256 (idxHead 5 P.N k 4)
      ⟨256, [26, 16 + (k * P.N) % 2], [(0, k)], false, true⟩
      (.contrib (Fwd2D.oKEmpty ((k * P.N) % 2)) 1) ((k * P.N / 2 : Nat) : ℤ) :=
  ctaHead_ev hT (t := 256) (by omega) hk (j := 4) (by decide) rfl rfl

theorem ev_wg1_inner_kFullW (hT : TaggedEq P L cid M₀ cuts) {t k m : Nat}
    (ht1 : 128 ≤ t) (ht2 : t < 256) (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts t (idxInner (groupIdxOfTid t) P.N k m 0)
      ⟨t, [27, l1Place (groupIdxOfTid t), (k * P.N + m + 1) % 2], [(1, m), (0, k)], false, true⟩
      (.waitParity (Fwd2D.oKFull ((k * P.N + m + 1) % 2)) (Fwd2D.parNat ((k * P.N + m + 1) / 2 : Nat)))
      (((k * P.N + m + 1) / 2 : Nat) : ℤ) := by
  have hgi := groupIdxOfTid_wg1 ht1 ht2
  apply ctaInner_ev hT (by omega) hk hm (by rcases hgi with h | h <;> rw [h] <;> decide)
  · rcases hgi with h | h <;> rw [h] <;> rfl
  · rcases hgi with h | h <;> rw [h] <;> rfl

theorem ev_wg1_inner_vtFullW (hT : TaggedEq P L cid M₀ cuts) {t k m : Nat}
    (ht1 : 128 ≤ t) (ht2 : t < 256) (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts t (idxInner (groupIdxOfTid t) P.N k m 4)
      ⟨t, [27, l1Place (groupIdxOfTid t), 13 + (k * P.N + m) % 2], [(1, m), (0, k)], false, true⟩
      (.waitParity (Fwd2D.oVtFull ((k * P.N + m) % 2)) (Fwd2D.parNat ((k * P.N + m) / 2 : Nat)))
      (((k * P.N + m) / 2 : Nat) : ℤ) := by
  have hgi := groupIdxOfTid_wg1 ht1 ht2
  apply ctaInner_ev hT (by omega) hk hm (by rcases hgi with h | h <;> rw [h] <;> decide)
  · rcases hgi with h | h <;> rw [h] <;> rfl
  · rcases hgi with h | h <;> rw [h] <;> rfl

theorem ev_t128_inner_bar10C (hT : TaggedEq P L cid M₀ cuts) {k m : Nat} (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts 128 (idxInner 3 P.N k m 6)
      ⟨128, [27, 22, 31], [(1, m), (0, k)], false, true⟩
      (.contrib Fwd2D.oBar10 1) ((k * (P.N - 1) + m : Nat) : ℤ) :=
  ctaInner_ev hT (t := 128) (by omega) hk hm (j := 6) (by decide) rfl rfl

theorem ev_wg2_inner_bar10W (hT : TaggedEq P L cid M₀ cuts) {t k m : Nat}
    (ht1 : 256 ≤ t) (ht2 : t < 384) (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts t (idxInner (groupIdxOfTid t) P.N k m 1)
      ⟨t, [26, l1Place (groupIdxOfTid t), 0], [(1, m), (0, k)], false, true⟩
      (.waitRound Fwd2D.oBar10) ((k * (P.N - 1) + m : Nat) : ℤ) := by
  have ⟨h1, h2⟩ := groupIdxOfTid_wg2 ht1 ht2
  apply ctaInner_ev hT ht2 hk hm (by generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl

theorem ev_cons_inner_wg1Wait (hT : TaggedEq P L cid M₀ cuts) {t k m : Nat}
    (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts t (idxInner (groupIdxOfTid t) P.N k m (consInnerWg1Idx (groupIdxOfTid t)))
      ⟨t, [l0Place (groupIdxOfTid t), l1Place (groupIdxOfTid t), consInnerWg1Pl (groupIdxOfTid t)], [(1, m), (0, k)], false, true⟩
      (.waitParity (Fwd2D.oWg (consWgId (groupIdxOfTid t)) (2 * (k * P.N + m) + 1)) 0) 0 := by
  have ⟨h1, h2⟩ := groupIdxOfTid_cons ht1 ht2
  apply ctaInner_ev hT ht2 hk hm (by generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl

theorem ev_t128_inner_kEmptyC (hT : TaggedEq P L cid M₀ cuts) {k m : Nat} (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts 128 (idxInner 3 P.N k m 8)
      ⟨128, [27, 22, 34 + (k * P.N + m + 1) % 2], [(1, m), (0, k)], false, true⟩
      (.contrib (Fwd2D.oKEmpty ((k * P.N + m + 1) % 2)) 1) (((k * P.N + m + 1) / 2 : Nat) : ℤ) :=
  ctaInner_ev hT (t := 128) (by omega) hk hm (j := 8) (by decide) rfl rfl

theorem ev_t256_inner_kEmptyC (hT : TaggedEq P L cid M₀ cuts) {k m : Nat} (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts 256 (idxInner 5 P.N k m 6)
      ⟨256, [26, 22, 30 + (k * P.N + m + 1) % 2], [(1, m), (0, k)], false, true⟩
      (.contrib (Fwd2D.oKEmpty ((k * P.N + m + 1) % 2)) 1) (((k * P.N + m + 1) / 2 : Nat) : ℤ) :=
  ctaInner_ev hT (t := 256) (by omega) hk hm (j := 6) (by decide) rfl rfl

theorem ev_cons_inner_vtEmptyC (hT : TaggedEq P L cid M₀ cuts) {t k m : Nat}
    (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < P.T) (hm : m < P.N - 1) :
    EvInfo L cid M₀ cuts t (idxInner (groupIdxOfTid t) P.N k m (consInnerVtEmptyIdx (groupIdxOfTid t)))
      ⟨t, [l0Place (groupIdxOfTid t), l1Place (groupIdxOfTid t), consInnerVtEmptyPl (groupIdxOfTid t) + (k * P.N + m) % 2], [(1, m), (0, k)], false, true⟩
      (.contrib (Fwd2D.oVtEmpty ((k * P.N + m) % 2)) 1) (((k * P.N + m) / 2 : Nat) : ℤ) := by
  have ⟨h1, h2⟩ := groupIdxOfTid_cons ht1 ht2
  apply ctaInner_ev hT ht2 hk hm (by generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl

theorem ev_cons_tail_bar8C (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxTail (groupIdxOfTid t) P.N k 0)
      ⟨t, [l0Place (groupIdxOfTid t), consTailBar8Pl (groupIdxOfTid t)], [(0, k)], false, true⟩
      (.contrib Fwd2D.oBar8 1) ((k + 1 : Nat) : ℤ) := by
  have ⟨h1, h2⟩ := groupIdxOfTid_cons ht1 ht2
  apply ctaTail_ev hT ht2 hk (by generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl

theorem ev_cons_tail_vtFullW (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxTail (groupIdxOfTid t) P.N k 1)
      ⟨t, [l0Place (groupIdxOfTid t), consTailVtFullPl (groupIdxOfTid t) + (k * P.N + (P.N - 1)) % 2], [(0, k)], false, true⟩
      (.waitParity (Fwd2D.oVtFull ((k * P.N + (P.N - 1)) % 2)) (Fwd2D.parNat ((k * P.N + (P.N - 1)) / 2 : Nat)))
      (((k * P.N + (P.N - 1)) / 2 : Nat) : ℤ) := by
  have ⟨h1, h2⟩ := groupIdxOfTid_cons ht1 ht2
  apply ctaTail_ev hT ht2 hk (by generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl

theorem ev_cons_tail_vtEmptyC (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxTail (groupIdxOfTid t) P.N k 4)
      ⟨t, [l0Place (groupIdxOfTid t), consTailVtEmptyPl (groupIdxOfTid t) + (k * P.N + (P.N - 1)) % 2], [(0, k)], false, true⟩
      (.contrib (Fwd2D.oVtEmpty ((k * P.N + (P.N - 1)) % 2)) 1)
      (((k * P.N + (P.N - 1)) / 2 : Nat) : ℤ) := by
  have ⟨h1, h2⟩ := groupIdxOfTid_cons ht1 ht2
  apply ctaTail_ev hT ht2 hk (by generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl

theorem ev_cons_tail_bar1C_2k (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxTail (groupIdxOfTid t) P.N k 5)
      ⟨t, [l0Place (groupIdxOfTid t), consTailBar1WPl (groupIdxOfTid t)], [(0, k)], false, true⟩
      (.contrib Fwd2D.oBar1 1) ((2 * k : Nat) : ℤ) := by
  have ⟨h1, h2⟩ := groupIdxOfTid_cons ht1 ht2
  apply ctaTail_ev hT ht2 hk (by generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl

theorem ev_cons_tail_bar1W_2k (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxTail (groupIdxOfTid t) P.N k 6)
      ⟨t, [l0Place (groupIdxOfTid t), consTailBar1WPl (groupIdxOfTid t)], [(0, k)], false, true⟩
      (.waitRound Fwd2D.oBar1) ((2 * k : Nat) : ℤ) := by
  have ⟨h1, h2⟩ := groupIdxOfTid_cons ht1 ht2
  apply ctaTail_ev hT ht2 hk (by generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl

theorem ev_cons_tail_bar1C_2k1 (hT : TaggedEq P L cid M₀ cuts) {t k : Nat} (ht1 : 128 ≤ t) (ht2 : t < 384) (hk : k < P.T) :
    EvInfo L cid M₀ cuts t (idxTail (groupIdxOfTid t) P.N k 7)
      ⟨t, [l0Place (groupIdxOfTid t), consTailBar1CPl (groupIdxOfTid t)], [(0, k)], false, true⟩
      (.contrib Fwd2D.oBar1 1) ((2 * k + 1 : Nat) : ℤ) := by
  have ⟨h1, h2⟩ := groupIdxOfTid_cons ht1 ht2
  apply ctaTail_ev hT ht2 hk (by generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> decide)
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl
  · generalize groupIdxOfTid t = gi at h1 h2 ⊢; interval_cases gi <;> rfl

theorem ev_t352_tail_bar1W_2k1 (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    EvInfo L cid M₀ cuts 352 (idxTail 7 P.N k 9)
      ⟨352, [26, 84], [(0, k)], false, true⟩
      (.waitRound Fwd2D.oBar1) ((2 * k + 1 : Nat) : ℤ) :=
  ctaTail_ev hT (t := 352) (by omega) hk (j := 9) (by decide) rfl rfl

theorem ev_t352_tail_barOC (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    EvInfo L cid M₀ cuts 352 (idxTail 7 P.N k 10)
      ⟨352, [26, 86], [(0, k)], false, true⟩
      (.contrib Fwd2D.oBarO 1) (k : ℤ) :=
  ctaTail_ev hT (t := 352) (by omega) hk (j := 10) (by decide) rfl rfl

end ConcreteEvs

/-! ### ProgramPos helpers & EvAtOrAfterDone / EvAtOrBeforeStart bridges -/

theorem shiftDoneIters_zero (iters : List (Nat × Nat)) : shiftDoneIters 0 iters = iters := by
  induction iters with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨d, k⟩
    simp only [shiftDoneIters, ih]
    split_ifs <;> simp

theorem progPosLt_of_outer_lt {l0 p₁ p₂ k₁ k₂ : Nat} {r₁ r₂ : List Nat} {it₁ it₂ : List (Nat × Nat)}
    (h1 : (it₁.lookup 0).getD 0 = k₁) (h2 : (it₂.lookup 0).getD 0 = k₂) (hlt : k₁ < k₂) :
    ProgramPosLt (l0 :: p₁ :: r₁) it₁ (l0 :: p₂ :: r₂) it₂ := by
  unfold ProgramPosLt programPosCmp
  simp [h1, h2, hlt]

theorem progPosLt_of_same_outer_lt {l0 p₁ p₂ k : Nat} {r₁ r₂ : List Nat} {it₁ it₂ : List (Nat × Nat)}
    (h1 : (it₁.lookup 0).getD 0 = k) (h2 : (it₂.lookup 0).getD 0 = k) (hlt : p₁ < p₂) :
    ProgramPosLt (l0 :: p₁ :: r₁) it₁ (l0 :: p₂ :: r₂) it₂ := by
  simp [ProgramPosLt, programPosCmp, h1, h2, hlt]

theorem progPosLe_of_same_outer_le {l0 p₁ p₂ k : Nat} (hle : p₁ ≤ p₂) :
    ProgramPosLe [l0, p₁] [(0, k)] [l0, p₂] [(0, k)] := by
  by_cases hlt : p₁ < p₂
  · left; simp [programPosCmp, hlt]
  · right; have : p₁ = p₂ := by omega
    subst this; simp [programPosCmp]

theorem progPosLt_of_same_inner_lt {l0 l1 p₁ p₂ k m : Nat} (hlt : p₁ < p₂) :
    ProgramPosLt [l0, l1, p₁] [(1, m), (0, k)] [l0, l1, p₂] [(1, m), (0, k)] := by
  simp [ProgramPosLt, programPosCmp, hlt]

theorem progPosLe_of_same_inner_le {l0 l1 p₁ p₂ k m : Nat} (hle : p₁ ≤ p₂) :
    ProgramPosLe [l0, l1, p₁] [(1, m), (0, k)] [l0, l1, p₂] [(1, m), (0, k)] := by
  by_cases hlt : p₁ < p₂
  · left; simp [programPosCmp, hlt]
  · right; have : p₁ = p₂ := by omega
    subst this; simp [programPosCmp]

section SyncBridges

variable {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}

theorem done_of_sync {a : SharedAccessSummary} {t : Nat} {iters : List (Nat × Nat)}
    {tid idx : Nat} {tag : SyncActTag} {act : SyncAct} {num : ℤ}
    (e : EvInfo L cid M₀ cuts tid idx tag act num)
    (heng : a.engine = false) (htid : tag.issuerTid = t) (hcp : tag.isCopy = false)
    (hrel : tag.releasing = true)
    (hle : ProgramPosLe a.syncPath iters tag.path tag.iters) :
    dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev :=
  Or.inl ⟨tag, e.htag, htid, by simp [heng, hcp, hrel, hle]⟩

theorem done_of_copy {a : SharedAccessSummary} {t : Nat} {iters : List (Nat × Nat)}
    {tid idx : Nat} {tag : SyncActTag} {act : SyncAct} {num : ℤ}
    (e : EvInfo L cid M₀ cuts tid idx tag act num)
    (heng : a.engine = true) (htid : tag.issuerTid = t) (hcp : tag.isCopy = true)
    (hpath : tag.path = a.syncPath) (hit : tag.iters = iters) :
    dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev :=
  Or.inl ⟨tag, e.htag, htid, by simp [heng, hcp, hpath, hit]⟩

theorem done_of_eng {a : SharedAccessSummary} {t : Nat} {iters : List (Nat × Nat)}
    {tid idx : Nat} {tag : SyncActTag} {act : SyncAct} {num : ℤ}
    (e : EvInfo L cid M₀ cuts tid idx tag act num)
    (heng : a.engine = true) (hdp : a.donePath ≠ []) (hnc : dSum.hasCopyOpAt a.group a.syncPath = false)
    (hdd : a.doneDelta = 0) (htid : tag.issuerTid = t) (hcp : tag.isCopy = false)
    (hle : ProgramPosLe a.donePath iters tag.path tag.iters) :
    dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev :=
  Or.inl ⟨tag, e.htag, htid, by simp [heng]; right; exact ⟨hdp, hnc, hcp, by rw [hdd, shiftDoneIters_zero]; exact hle⟩⟩

theorem done_of_wgmma {a : SharedAccessSummary} {t : Nat} {iters : List (Nat × Nat)}
    {tid₀ idx₀ tid idx o : Nat} {tag₀ tag : SyncActTag}
    (e₀ : EvInfo L cid M₀ cuts tid₀ idx₀ tag₀ (.waitParity o 0) 0)
    (e : EvInfo L cid M₀ cuts tid idx tag (.waitParity o 0) 0)
    (heng : a.engine = true) (hdp : a.donePath ≠ []) (hnc : dSum.hasCopyOpAt a.group a.syncPath = false)
    (hdd : a.doneDelta = 0) (htid₀ : tag₀.issuerTid = t) (hcp₀ : tag₀.isCopy = false)
    (hpath₀ : tag₀.path = a.donePath) (hit₀ : tag₀.iters = iters)
    (ho : o % 5 = 3) (hcp : tag.isCopy = false) :
    dSum.EvAtOrAfterDone L cid M₀ cuts a t iters e.ev :=
  Or.inr (Or.inl ⟨heng, hdp, hnc, e₀.ev, tag₀, tag, o,
    e₀.htag, htid₀, hcp₀, hpath₀, by rw [hdd, shiftDoneIters_zero]; exact hit₀,
    ho, e₀.hact, e.htag, hcp, e.hact, by rw [e.hnum, e₀.hnum]⟩)

theorem start_of_ev {a : SharedAccessSummary} {t : Nat} {iters : List (Nat × Nat)}
    {tid idx : Nat} {tag : SyncActTag} {act : SyncAct} {num : ℤ}
    (e : EvInfo L cid M₀ cuts tid idx tag act num)
    (htid : tag.issuerTid = t) (hcp : tag.isCopy = false)
    (hlt : ProgramPosLt tag.path tag.iters a.syncPath iters) :
    dSum.EvAtOrBeforeStart L cid M₀ cuts a t iters e.ev :=
  ⟨tag, e.htag, htid, hcp, hlt⟩

def SyncBeforeNoPf (L : Launch ℝ) (cid : Dim3) (M₀ : Mem ℝ) (cuts : CutVal)
    (a₁ : SharedAccessSummary) (t₁ : Nat) (iters₁ : List (Nat × Nat))
    (a₂ : SharedAccessSummary) (t₂ : Nat) (iters₂ : List (Nat × Nat)) : Prop :=
  ∃ c w : SyncEv (dSum.numSyncThreads L cid M₀ cuts),
    dSum.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ iters₁ c ∧
    dSum.EvAtOrBeforeStart L cid M₀ cuts a₂ t₂ iters₂ w ∧
    MemBefore L cid M₀ cuts c w

def SyncHbOrderedNoPf (L : Launch ℝ) (cid : Dim3) (M₀ : Mem ℝ) (cuts : CutVal)
    (a₁ : SharedAccessSummary) (t₁ : Nat) (iters₁ : List (Nat × Nat))
    (a₂ : SharedAccessSummary) (t₂ : Nat) (iters₂ : List (Nat × Nat)) : Prop :=
  SyncBeforeNoPf L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
  SyncBeforeNoPf L cid M₀ cuts a₂ t₂ iters₂ a₁ t₁ iters₁

theorem SyncHbOrderedNoPf.symm {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    (h : SyncHbOrderedNoPf L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂) :
    SyncHbOrderedNoPf L cid M₀ cuts a₂ t₂ iters₂ a₁ t₁ iters₁ :=
  Or.symm h

theorem syncBefore_of_ev {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {c w : SyncEv (dSum.numSyncThreads L cid M₀ cuts)}
    (hc : dSum.EvAtOrAfterDone L cid M₀ cuts a₁ t₁ iters₁ c)
    (hw : dSum.EvAtOrBeforeStart L cid M₀ cuts a₂ t₂ iters₂ w)
    (hb : MemBefore L cid M₀ cuts c w) :
    SyncBeforeNoPf L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ :=
  ⟨c, w, hc, hw, hb⟩

/-! ### Unified Batch/Tile Wait Index Helpers & Exact-Round `MemBefore` Hops -/

-- Helper: any batch b < T * N decomposes into (k, m) with b = k * N + m and m < N,
-- and either m < N - 1 (inner) or m = N - 1 (tail).
theorem batch_decomp {T N b : Nat} (hN : 1 ≤ N) (hb : b < T * N) :
    b / N < T ∧ b % N < N ∧ (b / N) * N + b % N = b :=
  ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb), Nat.mod_lt b (by omega),
   by have := Nat.div_add_mod b N; rw [Nat.mul_comm] at this; exact this⟩

private theorem div_lt_or_eq_of_le {N b₁ b₂ : Nat} (hN : 1 ≤ N) (hle : b₁ ≤ b₂) :
    b₁ / N < b₂ / N ∨ (b₁ / N = b₂ / N ∧ b₁ % N ≤ b₂ % N) := by
  have h1 := Nat.div_add_mod b₁ N
  have h2 := Nat.div_add_mod b₂ N
  have hm1 := Nat.mod_lt b₁ (by omega : 0 < N)
  have hm2 := Nat.mod_lt b₂ (by omega : 0 < N)
  have hdiv : b₁ / N ≤ b₂ / N := Nat.div_le_div_right hle
  rcases Nat.eq_or_lt_of_le hdiv with heq | hlt
  · right; refine ⟨heq, ?_⟩; rw [heq] at h1; omega
  · left; exact hlt

def idxT0VEmptyW (N b : Nat) : Nat :=
  if b % N = 0 then idxHead 0 N (b / N) 0 else idxInner 0 N (b / N) (b % N - 1) 0

def idxT0KEmptyW (N b : Nat) : Nat :=
  if b % N = 0 then idxHead 0 N (b / N) 3 else idxInner 0 N (b / N) (b % N - 1) 3

def idxWg0VFullW (gi N b : Nat) : Nat :=
  if b % N < N - 1 then idxInner gi N (b / N) (b % N) (wg0InnerOff gi) else idxTail gi N (b / N) 0

def idxWg0VtEmptyW (gi N b : Nat) : Nat :=
  if b % N < N - 1 then idxInner gi N (b / N) (b % N) (wg0InnerOff gi + 1) else idxTail gi N (b / N) 1

def idxConsKFullW (gi N b : Nat) : Nat :=
  if b % N = 0 then idxHead gi N (b / N) 1 else idxInner gi N (b / N) (b % N - 1) 0

def idxConsVtFullW (gi N b : Nat) : Nat :=
  if b % N < N - 1 then idxInner gi N (b / N) (b % N) 4 else idxTail gi N (b / N) 1

private theorem mul_le_tile_lt {k₁ k₂ off₁ off₂ tl : Nat}
    (hk : k₁ < k₂) (ho : off₁ < tl) : k₁ * tl + off₁ < k₂ * tl + off₂ := by
  have h1 : (k₁ + 1) * tl ≤ k₂ * tl := Nat.mul_le_mul_right tl hk
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

theorem idxT0VEmptyW_le {N b₁ b₂ : Nat} (hN : 1 ≤ N) (hle : b₁ ≤ b₂) :
    idxT0VEmptyW N b₁ ≤ idxT0VEmptyW N b₂ := by
  have hm1 := Nat.mod_lt b₁ (by omega : 0 < N)
  have hm2 := Nat.mod_lt b₂ (by omega : 0 < N)
  unfold idxT0VEmptyW idxHead idxInner
  rcases div_lt_or_eq_of_le hN hle with hlt | ⟨heq, hmle⟩
  · have htl : tileLen 0 N = 11 + (N - 1) * 12 + 6 := rfl
    have h1 : 0 < tileLen 0 N := by omega
    have h2 : headLen 0 + (b₁ % N - 1) * innerLen 0 + 0 < tileLen 0 N := by
      simp only [tileLen, headLen, innerLen, tailLen, beq_self_eq_true, ↓reduceIte]; omega
    split_ifs
    · have := mul_le_tile_lt (off₁ := 0) (off₂ := 0) hlt h1; omega
    · have := mul_le_tile_lt (off₁ := 0) (off₂ := headLen 0 + (b₂ % N - 1) * innerLen 0 + 0) hlt h1; omega
    · have := mul_le_tile_lt (off₁ := headLen 0 + (b₁ % N - 1) * innerLen 0 + 0) (off₂ := 0) hlt h2; omega
    · have := mul_le_tile_lt (off₁ := headLen 0 + (b₁ % N - 1) * innerLen 0 + 0)
        (off₂ := headLen 0 + (b₂ % N - 1) * innerLen 0 + 0) hlt h2; omega
  · rw [heq]; split_ifs
    · omega
    · omega
    · omega
    · have : (b₁ % N - 1) * innerLen 0 ≤ (b₂ % N - 1) * innerLen 0 := Nat.mul_le_mul_right _ (by omega)
      omega

theorem idxT0KEmptyW_le {N b₁ b₂ : Nat} (hN : 1 ≤ N) (hle : b₁ ≤ b₂) :
    idxT0KEmptyW N b₁ ≤ idxT0KEmptyW N b₂ := by
  have hm1 := Nat.mod_lt b₁ (by omega : 0 < N)
  have hm2 := Nat.mod_lt b₂ (by omega : 0 < N)
  unfold idxT0KEmptyW idxHead idxInner
  rcases div_lt_or_eq_of_le hN hle with hlt | ⟨heq, hmle⟩
  · have h1 : 3 < tileLen 0 N := by simp only [tileLen, headLen, innerLen, tailLen, beq_self_eq_true, ↓reduceIte]; omega
    have h2 : headLen 0 + (b₁ % N - 1) * innerLen 0 + 3 < tileLen 0 N := by
      simp only [tileLen, headLen, innerLen, tailLen, beq_self_eq_true, ↓reduceIte]; omega
    split_ifs
    · have := mul_le_tile_lt (off₁ := 3) (off₂ := 3) hlt h1; omega
    · have := mul_le_tile_lt (off₁ := 3) (off₂ := headLen 0 + (b₂ % N - 1) * innerLen 0 + 3) hlt h1; omega
    · have := mul_le_tile_lt (off₁ := headLen 0 + (b₁ % N - 1) * innerLen 0 + 3) (off₂ := 3) hlt h2; omega
    · have := mul_le_tile_lt (off₁ := headLen 0 + (b₁ % N - 1) * innerLen 0 + 3)
        (off₂ := headLen 0 + (b₂ % N - 1) * innerLen 0 + 3) hlt h2; omega
  · rw [heq]; split_ifs
    · omega
    · simp only [headLen, beq_self_eq_true, ↓reduceIte]; omega
    · omega
    · have : (b₁ % N - 1) * innerLen 0 ≤ (b₂ % N - 1) * innerLen 0 := Nat.mul_le_mul_right _ (by omega)
      omega

theorem idxWg0VFullW_le {gi N b₁ b₂ : Nat} (hgi : gi < 3) (hN : 1 ≤ N) (hle : b₁ ≤ b₂) :
    idxWg0VFullW gi N b₁ ≤ idxWg0VFullW gi N b₂ := by
  have hm1 := Nat.mod_lt b₁ (by omega : 0 < N)
  have hm2 := Nat.mod_lt b₂ (by omega : 0 < N)
  have hoff : wg0InnerOff gi < innerLen gi := by interval_cases gi <;> decide
  have htl0 : 0 < tailLen gi := by interval_cases gi <;> decide
  unfold idxWg0VFullW idxInner idxTail
  rcases div_lt_or_eq_of_le hN hle with hlt | ⟨heq, hmle⟩
  · have h1 : b₁ % N < N - 1 → headLen gi + b₁ % N * innerLen gi + wg0InnerOff gi < tileLen gi N := fun hm => by
      unfold tileLen
      have : (b₁ % N + 1) * innerLen gi ≤ (N - 1) * innerLen gi := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h2 : headLen gi + (N - 1) * innerLen gi + 0 < tileLen gi N := by unfold tileLen; omega
    split_ifs with c1 c2 c2
    · have := mul_le_tile_lt (off₁ := headLen gi + b₁ % N * innerLen gi + wg0InnerOff gi)
        (off₂ := headLen gi + b₂ % N * innerLen gi + wg0InnerOff gi) hlt (h1 c1); omega
    · have := mul_le_tile_lt (off₁ := headLen gi + b₁ % N * innerLen gi + wg0InnerOff gi)
        (off₂ := headLen gi + (N - 1) * innerLen gi + 0) hlt (h1 c1); omega
    · have := mul_le_tile_lt (off₁ := headLen gi + (N - 1) * innerLen gi + 0)
        (off₂ := headLen gi + b₂ % N * innerLen gi + wg0InnerOff gi) hlt h2; omega
    · have := mul_le_tile_lt (off₁ := headLen gi + (N - 1) * innerLen gi + 0)
        (off₂ := headLen gi + (N - 1) * innerLen gi + 0) hlt h2; omega
  · rw [heq]; split_ifs with c1 c2 c2
    · have : b₁ % N * innerLen gi ≤ b₂ % N * innerLen gi := Nat.mul_le_mul_right _ hmle; omega
    · have : (b₁ % N + 1) * innerLen gi ≤ (N - 1) * innerLen gi := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · omega
    · omega

theorem idxWg0VtEmptyW_le {gi N b₁ b₂ : Nat} (hgi : gi < 3) (hN : 1 ≤ N) (hle : b₁ ≤ b₂) :
    idxWg0VtEmptyW gi N b₁ ≤ idxWg0VtEmptyW gi N b₂ := by
  have hm1 := Nat.mod_lt b₁ (by omega : 0 < N)
  have hm2 := Nat.mod_lt b₂ (by omega : 0 < N)
  have hoff : wg0InnerOff gi + 1 < innerLen gi := by interval_cases gi <;> decide
  have htl1 : 1 < tailLen gi := by interval_cases gi <;> decide
  unfold idxWg0VtEmptyW idxInner idxTail
  rcases div_lt_or_eq_of_le hN hle with hlt | ⟨heq, hmle⟩
  · have h1 : b₁ % N < N - 1 → headLen gi + b₁ % N * innerLen gi + (wg0InnerOff gi + 1) < tileLen gi N := fun hm => by
      unfold tileLen
      have : (b₁ % N + 1) * innerLen gi ≤ (N - 1) * innerLen gi := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h2 : headLen gi + (N - 1) * innerLen gi + 1 < tileLen gi N := by unfold tileLen; omega
    split_ifs with c1 c2 c2
    · have := mul_le_tile_lt (off₁ := headLen gi + b₁ % N * innerLen gi + (wg0InnerOff gi + 1))
        (off₂ := headLen gi + b₂ % N * innerLen gi + (wg0InnerOff gi + 1)) hlt (h1 c1); omega
    · have := mul_le_tile_lt (off₁ := headLen gi + b₁ % N * innerLen gi + (wg0InnerOff gi + 1))
        (off₂ := headLen gi + (N - 1) * innerLen gi + 1) hlt (h1 c1); omega
    · have := mul_le_tile_lt (off₁ := headLen gi + (N - 1) * innerLen gi + 1)
        (off₂ := headLen gi + b₂ % N * innerLen gi + (wg0InnerOff gi + 1)) hlt h2; omega
    · have := mul_le_tile_lt (off₁ := headLen gi + (N - 1) * innerLen gi + 1)
        (off₂ := headLen gi + (N - 1) * innerLen gi + 1) hlt h2; omega
  · rw [heq]; split_ifs with c1 c2 c2
    · have : b₁ % N * innerLen gi ≤ b₂ % N * innerLen gi := Nat.mul_le_mul_right _ hmle; omega
    · have : (b₁ % N + 1) * innerLen gi ≤ (N - 1) * innerLen gi := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · omega
    · omega

theorem idxConsKFullW_le {gi N b₁ b₂ : Nat} (hgi1 : 3 ≤ gi) (hgi2 : gi < 9) (hN : 1 ≤ N) (hle : b₁ ≤ b₂) :
    idxConsKFullW gi N b₁ ≤ idxConsKFullW gi N b₂ := by
  have hm1 := Nat.mod_lt b₁ (by omega : 0 < N)
  have hm2 := Nat.mod_lt b₂ (by omega : 0 < N)
  have hhd : 1 < headLen gi := by interval_cases gi <;> decide
  have hin : 0 < innerLen gi := by interval_cases gi <;> decide
  have htl : 0 < tailLen gi := by interval_cases gi <;> decide
  unfold idxConsKFullW idxHead idxInner
  rcases div_lt_or_eq_of_le hN hle with hlt | ⟨heq, hmle⟩
  · have h1 : 1 < tileLen gi N := by unfold tileLen; omega
    have h2 : b₁ % N ≠ 0 → headLen gi + (b₁ % N - 1) * innerLen gi + 0 < tileLen gi N := fun hne => by
      unfold tileLen
      have : (b₁ % N - 1 + 1) * innerLen gi ≤ (N - 1) * innerLen gi := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    split_ifs with c1 c2 c2
    · have := mul_le_tile_lt (off₁ := 1) (off₂ := 1) hlt h1; omega
    · have := mul_le_tile_lt (off₁ := 1) (off₂ := headLen gi + (b₂ % N - 1) * innerLen gi + 0) hlt h1; omega
    · have := mul_le_tile_lt (off₁ := headLen gi + (b₁ % N - 1) * innerLen gi + 0) (off₂ := 1) hlt (h2 c1); omega
    · have := mul_le_tile_lt (off₁ := headLen gi + (b₁ % N - 1) * innerLen gi + 0)
        (off₂ := headLen gi + (b₂ % N - 1) * innerLen gi + 0) hlt (h2 c1); omega
  · rw [heq]; split_ifs
    · omega
    · omega
    · omega
    · have : (b₁ % N - 1) * innerLen gi ≤ (b₂ % N - 1) * innerLen gi := Nat.mul_le_mul_right _ (by omega)
      omega

theorem idxConsVtFullW_le {gi N b₁ b₂ : Nat} (hgi1 : 3 ≤ gi) (hgi2 : gi < 9) (hN : 1 ≤ N) (hle : b₁ ≤ b₂) :
    idxConsVtFullW gi N b₁ ≤ idxConsVtFullW gi N b₂ := by
  have hm1 := Nat.mod_lt b₁ (by omega : 0 < N)
  have hm2 := Nat.mod_lt b₂ (by omega : 0 < N)
  have hin : 4 < innerLen gi := by interval_cases gi <;> decide
  have htl : 1 < tailLen gi := by interval_cases gi <;> decide
  unfold idxConsVtFullW idxInner idxTail
  rcases div_lt_or_eq_of_le hN hle with hlt | ⟨heq, hmle⟩
  · have h1 : b₁ % N < N - 1 → headLen gi + b₁ % N * innerLen gi + 4 < tileLen gi N := fun hm => by
      unfold tileLen
      have : (b₁ % N + 1) * innerLen gi ≤ (N - 1) * innerLen gi := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h2 : headLen gi + (N - 1) * innerLen gi + 1 < tileLen gi N := by unfold tileLen; omega
    split_ifs with c1 c2 c2
    · have := mul_le_tile_lt (off₁ := headLen gi + b₁ % N * innerLen gi + 4)
        (off₂ := headLen gi + b₂ % N * innerLen gi + 4) hlt (h1 c1); omega
    · have := mul_le_tile_lt (off₁ := headLen gi + b₁ % N * innerLen gi + 4)
        (off₂ := headLen gi + (N - 1) * innerLen gi + 1) hlt (h1 c1); omega
    · have := mul_le_tile_lt (off₁ := headLen gi + (N - 1) * innerLen gi + 1)
        (off₂ := headLen gi + b₂ % N * innerLen gi + 4) hlt h2; omega
    · have := mul_le_tile_lt (off₁ := headLen gi + (N - 1) * innerLen gi + 1)
        (off₂ := headLen gi + (N - 1) * innerLen gi + 1) hlt h2; omega
  · rw [heq]; split_ifs with c1 c2 c2
    · have : b₁ % N * innerLen gi ≤ b₂ % N * innerLen gi := Nat.mul_le_mul_right _ hmle; omega
    · have : (b₁ % N + 1) * innerLen gi ≤ (N - 1) * innerLen gi := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · omega
    · omega

-- Exact-round hop lemmas (no WellNumbered/RoundPrev needed!)
theorem hop_vEmpty_le (hT : TaggedEq P L cid M₀ cuts)
    {tid₁ idx₁ amt p₂ b₁ b₂ : Nat} {tag₁ tag₂ : SyncActTag} {n₂ : ℤ}
    (hb₁ : b₁ < P.T * P.N) (hb₂ : b₂ < P.T * P.N) (hlt : b₁ < b₂) (hpar : b₁ % 2 = b₂ % 2)
    (e₁ : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib (Fwd2D.oVEmpty (b₁ % 2)) amt) ((b₁ / 2 : Nat) : ℤ))
    (hrel : tag₁.releasing = true)
    (e₂ : EvInfo L cid M₀ cuts 0 (idxT0VEmptyW P.N b₂) tag₂ (.waitParity (Fwd2D.oVEmpty (b₂ % 2)) p₂) n₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have hb12 : b₁ + 2 ≤ b₂ := by omega
  have hb12Lt : b₁ + 2 < P.T * P.N := by omega
  have ⟨hk, hm, hbm⟩ := batch_decomp P.hN_pos hb12Lt
  have hpar12 : (b₁ + 2) % 2 = b₁ % 2 := by omega
  have hdiv12 : (((b₁ + 2) / 2 : Nat) : ℤ) - 1 = ((b₁ / 2 : Nat) : ℤ) := by omega
  have hidxLe := idxT0VEmptyW_le P.hN_pos hb12
  by_cases hm0 : (b₁ + 2) % P.N = 0
  · have hmul : (b₁ + 2) / P.N * P.N = b₁ + 2 := by omega
    have eM := ev_t0_head_vEmptyW hT hk
    rw [hmul, hpar12] at eM
    have hhop := evInfo_hop_eq e₁ eM hrel (by omega) (Or.inl ⟨_, rfl⟩) (by omega)
    have hidxEq : idxT0VEmptyW P.N (b₁ + 2) = idxHead 0 P.N ((b₁ + 2) / P.N) 0 := by simp [idxT0VEmptyW, hm0]
    rcases evInfo_prog_le eM e₂ (by rw [← hidxEq]; exact hidxLe) with heq | hpr
    · rw [← heq]; exact hhop
    · exact hhop.trans hpr
  · have hm' : (b₁ + 2) % P.N - 1 < P.N - 1 := by omega
    have hmul : (b₁ + 2) / P.N * P.N + ((b₁ + 2) % P.N - 1) + 1 = b₁ + 2 := by omega
    have eM := ev_t0_inner_vEmptyW hT hk hm'
    rw [hmul, hpar12] at eM
    have hhop := evInfo_hop_eq e₁ eM hrel (by omega) (Or.inl ⟨_, rfl⟩) (by omega)
    have hidxEq : idxT0VEmptyW P.N (b₁ + 2) = idxInner 0 P.N ((b₁ + 2) / P.N) ((b₁ + 2) % P.N - 1) 0 := by
      simp [idxT0VEmptyW, hm0]
    rcases evInfo_prog_le eM e₂ (by rw [← hidxEq]; exact hidxLe) with heq | hpr
    · rw [← heq]; exact hhop
    · exact hhop.trans hpr

theorem hop_kEmpty_le (hT : TaggedEq P L cid M₀ cuts)
    {tid₁ idx₁ amt p₂ b₁ b₂ : Nat} {tag₁ tag₂ : SyncActTag} {n₂ : ℤ}
    (hb₁ : b₁ < P.T * P.N) (hb₂ : b₂ < P.T * P.N) (hlt : b₁ < b₂) (hpar : b₁ % 2 = b₂ % 2)
    (e₁ : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib (Fwd2D.oKEmpty (b₁ % 2)) amt) ((b₁ / 2 : Nat) : ℤ))
    (hrel : tag₁.releasing = true)
    (e₂ : EvInfo L cid M₀ cuts 0 (idxT0KEmptyW P.N b₂) tag₂ (.waitParity (Fwd2D.oKEmpty (b₂ % 2)) p₂) n₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have hb12 : b₁ + 2 ≤ b₂ := by omega
  have hb12Lt : b₁ + 2 < P.T * P.N := by omega
  have ⟨hk, hm, hbm⟩ := batch_decomp P.hN_pos hb12Lt
  have hpar12 : (b₁ + 2) % 2 = b₁ % 2 := by omega
  have hidxLe := idxT0KEmptyW_le P.hN_pos hb12
  by_cases hm0 : (b₁ + 2) % P.N = 0
  · have hmul : (b₁ + 2) / P.N * P.N = b₁ + 2 := by omega
    have eM := ev_t0_head_kEmptyW hT hk
    rw [hmul, hpar12] at eM
    have hhop := evInfo_hop_eq e₁ eM hrel (by omega) (Or.inl ⟨_, rfl⟩) (by omega)
    have hidxEq : idxT0KEmptyW P.N (b₁ + 2) = idxHead 0 P.N ((b₁ + 2) / P.N) 3 := by simp [idxT0KEmptyW, hm0]
    rcases evInfo_prog_le eM e₂ (by rw [← hidxEq]; exact hidxLe) with heq | hpr
    · rw [← heq]; exact hhop
    · exact hhop.trans hpr
  · have hm' : (b₁ + 2) % P.N - 1 < P.N - 1 := by omega
    have hmul : (b₁ + 2) / P.N * P.N + ((b₁ + 2) % P.N - 1) + 1 = b₁ + 2 := by omega
    have eM := ev_t0_inner_kEmptyW hT hk hm'
    rw [hmul, hpar12] at eM
    have hhop := evInfo_hop_eq e₁ eM hrel (by omega) (Or.inl ⟨_, rfl⟩) (by omega)
    have hidxEq : idxT0KEmptyW P.N (b₁ + 2) = idxInner 0 P.N ((b₁ + 2) / P.N) ((b₁ + 2) % P.N - 1) 3 := by
      simp [idxT0KEmptyW, hm0]
    rcases evInfo_prog_le eM e₂ (by rw [← hidxEq]; exact hidxLe) with heq | hpr
    · rw [← heq]; exact hhop
    · exact hhop.trans hpr

theorem hop_vFull_le (hT : TaggedEq P L cid M₀ cuts)
    {tid₁ idx₁ t₂ amt p₂ b₁ b₂ : Nat} {tag₁ tag₂ : SyncActTag} {n₂ : ℤ}
    (ht₂ : t₂ < 128) (hb₁ : b₁ < P.T * P.N) (hle : b₁ ≤ b₂)
    (e₁ : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib (Fwd2D.oVFull (b₁ % 2)) amt) ((b₁ / 2 : Nat) : ℤ))
    (hrel : tag₁.releasing = true)
    (e₂ : EvInfo L cid M₀ cuts t₂ (idxWg0VFullW (groupIdxOfTid t₂) P.N b₂) tag₂ (.waitParity (Fwd2D.oVFull (b₂ % 2)) p₂) n₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have ⟨hk, hm, hbm⟩ := batch_decomp P.hN_pos hb₁
  have hgi := groupIdxOfTid_wg0 ht₂
  have hidxLe := idxWg0VFullW_le hgi P.hN_pos hle
  by_cases hlt : b₁ % P.N < P.N - 1
  · have eM := ev_wg0_inner_vFullW hT ht₂ hk hlt
    rw [hbm] at eM
    have hhop := evInfo_hop_eq e₁ eM hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
    have hidxEq : idxWg0VFullW (groupIdxOfTid t₂) P.N b₁ = idxInner (groupIdxOfTid t₂) P.N (b₁ / P.N) (b₁ % P.N) (wg0InnerOff (groupIdxOfTid t₂)) := by
      simp [idxWg0VFullW, hlt]
    rcases evInfo_prog_le eM e₂ (by rw [← hidxEq]; exact hidxLe) with heq | hpr
    · rw [← heq]; exact hhop
    · exact hhop.trans hpr
  · have hmeq : b₁ % P.N = P.N - 1 := by omega
    have hbm' : b₁ / P.N * P.N + (P.N - 1) = b₁ := by omega
    have eM := ev_wg0_tail_vFullW hT ht₂ hk
    rw [hbm'] at eM
    have hhop := evInfo_hop_eq e₁ eM hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
    have hidxEq : idxWg0VFullW (groupIdxOfTid t₂) P.N b₁ = idxTail (groupIdxOfTid t₂) P.N (b₁ / P.N) 0 := by
      simp [idxWg0VFullW, hlt]
    rcases evInfo_prog_le eM e₂ (by rw [← hidxEq]; exact hidxLe) with heq | hpr
    · rw [← heq]; exact hhop
    · exact hhop.trans hpr

theorem hop_vtEmpty_le (hT : TaggedEq P L cid M₀ cuts)
    {tid₁ idx₁ t₂ amt p₂ b₁ b₂ : Nat} {tag₁ tag₂ : SyncActTag} {n₂ : ℤ}
    (ht₂ : t₂ < 128) (hb₁ : b₁ < P.T * P.N) (hb₂ : b₂ < P.T * P.N) (hlt : b₁ < b₂) (hpar : b₁ % 2 = b₂ % 2)
    (e₁ : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib (Fwd2D.oVtEmpty (b₁ % 2)) amt) ((b₁ / 2 : Nat) : ℤ))
    (hrel : tag₁.releasing = true)
    (e₂ : EvInfo L cid M₀ cuts t₂ (idxWg0VtEmptyW (groupIdxOfTid t₂) P.N b₂) tag₂ (.waitParity (Fwd2D.oVtEmpty (b₂ % 2)) p₂) n₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have hb12 : b₁ + 2 ≤ b₂ := by omega
  have hb12Lt : b₁ + 2 < P.T * P.N := by omega
  have ⟨hk, hm, hbm⟩ := batch_decomp P.hN_pos hb12Lt
  have hgi := groupIdxOfTid_wg0 ht₂
  have hpar12 : (b₁ + 2) % 2 = b₁ % 2 := by omega
  have hidxLe := idxWg0VtEmptyW_le hgi P.hN_pos hb12
  by_cases hltN : (b₁ + 2) % P.N < P.N - 1
  · have eM := ev_wg0_inner_vtEmptyW hT ht₂ hk hltN
    rw [hbm, hpar12] at eM
    have hhop := evInfo_hop_eq e₁ eM hrel (by omega) (Or.inl ⟨_, rfl⟩) (by omega)
    have hidxEq : idxWg0VtEmptyW (groupIdxOfTid t₂) P.N (b₁ + 2) =
        idxInner (groupIdxOfTid t₂) P.N ((b₁ + 2) / P.N) ((b₁ + 2) % P.N) (wg0InnerOff (groupIdxOfTid t₂) + 1) := by
      simp [idxWg0VtEmptyW, hltN]
    rcases evInfo_prog_le eM e₂ (by rw [← hidxEq]; exact hidxLe) with heq | hpr
    · rw [← heq]; exact hhop
    · exact hhop.trans hpr
  · have hmeq : (b₁ + 2) % P.N = P.N - 1 := by omega
    have hbm' : (b₁ + 2) / P.N * P.N + (P.N - 1) = b₁ + 2 := by omega
    have eM := ev_wg0_tail_vtEmptyW hT ht₂ hk
    rw [hbm', hpar12] at eM
    have hhop := evInfo_hop_eq e₁ eM hrel (by omega) (Or.inl ⟨_, rfl⟩) (by omega)
    have hidxEq : idxWg0VtEmptyW (groupIdxOfTid t₂) P.N (b₁ + 2) = idxTail (groupIdxOfTid t₂) P.N ((b₁ + 2) / P.N) 1 := by
      simp [idxWg0VtEmptyW, hltN]
    rcases evInfo_prog_le eM e₂ (by rw [← hidxEq]; exact hidxLe) with heq | hpr
    · rw [← heq]; exact hhop
    · exact hhop.trans hpr

theorem hop_kFull_le (hT : TaggedEq P L cid M₀ cuts)
    {tid₁ idx₁ t₂ amt p₂ b₁ b₂ : Nat} {tag₁ tag₂ : SyncActTag} {n₂ : ℤ}
    (ht₂Lo : 128 ≤ t₂) (ht₂Hi : t₂ < 384) (hwg2 : 256 ≤ t₂ → b₂ % P.N = 0)
    (hb₁ : b₁ < P.T * P.N) (hle : b₁ ≤ b₂)
    (e₁ : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib (Fwd2D.oKFull (b₁ % 2)) amt) ((b₁ / 2 : Nat) : ℤ))
    (hrel : tag₁.releasing = true)
    (e₂ : EvInfo L cid M₀ cuts t₂ (idxConsKFullW (groupIdxOfTid t₂) P.N b₂) tag₂ (.waitParity (Fwd2D.oKFull (b₂ % 2)) p₂) n₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have ⟨hk, hm, hbm⟩ := batch_decomp P.hN_pos hb₁
  have ⟨hgi1, hgi2⟩ := groupIdxOfTid_cons ht₂Lo ht₂Hi
  have hidxLe := idxConsKFullW_le hgi1 hgi2 P.hN_pos hle
  by_cases hm0 : b₁ % P.N = 0
  · have hmul : b₁ / P.N * P.N = b₁ := by omega
    have eM := ev_cons_head_kFullW hT ht₂Lo ht₂Hi hk
    rw [hmul] at eM
    have hhop := evInfo_hop_eq e₁ eM hrel ht₂Hi (Or.inl ⟨_, rfl⟩) rfl
    have hidxEq : idxConsKFullW (groupIdxOfTid t₂) P.N b₁ = idxHead (groupIdxOfTid t₂) P.N (b₁ / P.N) 1 := by
      simp [idxConsKFullW, hm0]
    rcases evInfo_prog_le eM e₂ (by rw [← hidxEq]; exact hidxLe) with heq | hpr
    · rw [← heq]; exact hhop
    · exact hhop.trans hpr
  · have hm' : b₁ % P.N - 1 < P.N - 1 := by omega
    have hmul : b₁ / P.N * P.N + (b₁ % P.N - 1) + 1 = b₁ := by omega
    by_cases hwg1 : t₂ < 256
    · have eM := ev_wg1_inner_kFullW hT ht₂Lo hwg1 hk hm'
      rw [hmul] at eM
      have hhop := evInfo_hop_eq e₁ eM hrel ht₂Hi (Or.inl ⟨_, rfl⟩) rfl
      have hidxEq : idxConsKFullW (groupIdxOfTid t₂) P.N b₁ = idxInner (groupIdxOfTid t₂) P.N (b₁ / P.N) (b₁ % P.N - 1) 0 := by
        simp [idxConsKFullW, hm0]
      rcases evInfo_prog_le eM e₂ (by rw [← hidxEq]; exact hidxLe) with heq | hpr
      · rw [← heq]; exact hhop
      · exact hhop.trans hpr
    · have ht₂Wg2 : 256 ≤ t₂ := by omega
      have hb2Mod := hwg2 ht₂Wg2
      have hdivLt : b₁ / P.N < b₂ / P.N := by
        rcases div_lt_or_eq_of_le P.hN_pos hle with h | ⟨_, _⟩
        · exact h
        · omega
      have eW1 := ev_wg1_inner_kFullW hT (t := 128) (by omega) (by omega) hk hm'
      rw [hmul] at eW1
      have eC10 := ev_t128_inner_bar10C hT hk hm'
      have eW10 := ev_wg2_inner_bar10W hT ht₂Wg2 ht₂Hi hk hm'
      have hb1 := evInfo_hop_eq e₁ eW1 hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
      have hb2 := evInfo_prog_lt eW1 eC10 (by unfold groupIdxOfTid; simp)
      have hb3 := evInfo_hop_eq eC10 eW10 rfl ht₂Hi (Or.inr rfl) rfl
      have hidxLt : idxInner (groupIdxOfTid t₂) P.N (b₁ / P.N) (b₁ % P.N - 1) 1 < idxConsKFullW (groupIdxOfTid t₂) P.N b₂ := by
        simp only [idxConsKFullW, hb2Mod, ↓reduceIte, idxInner, idxHead]
        have ⟨g1, g2⟩ := groupIdxOfTid_wg2 ht₂Wg2 ht₂Hi
        have hin : 1 < innerLen (groupIdxOfTid t₂) := by generalize groupIdxOfTid t₂ = g at g1 g2; interval_cases g <;> decide
        have htl : 0 < tailLen (groupIdxOfTid t₂) := by generalize groupIdxOfTid t₂ = g at g1 g2; interval_cases g <;> decide
        have hoff : headLen (groupIdxOfTid t₂) + (b₁ % P.N - 1) * innerLen (groupIdxOfTid t₂) + 1 < tileLen (groupIdxOfTid t₂) P.N := by
          unfold tileLen
          have : (b₁ % P.N - 1 + 1) * innerLen (groupIdxOfTid t₂) ≤ (P.N - 1) * innerLen (groupIdxOfTid t₂) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have := mul_le_tile_lt (off₁ := headLen (groupIdxOfTid t₂) + (b₁ % P.N - 1) * innerLen (groupIdxOfTid t₂) + 1) (off₂ := 1) hdivLt hoff
        omega
      exact ((hb1.trans hb2).trans hb3).trans (evInfo_prog_lt eW10 e₂ hidxLt)

theorem hop_vtFull_le (hT : TaggedEq P L cid M₀ cuts)
    {tid₁ idx₁ t₂ amt p₂ b₁ b₂ : Nat} {tag₁ tag₂ : SyncActTag} {n₂ : ℤ}
    (ht₂Lo : 128 ≤ t₂) (ht₂Hi : t₂ < 384) (hwg2 : 256 ≤ t₂ → b₂ % P.N = P.N - 1)
    (hb₁ : b₁ < P.T * P.N) (hle : b₁ ≤ b₂)
    (e₁ : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib (Fwd2D.oVtFull (b₁ % 2)) amt) ((b₁ / 2 : Nat) : ℤ))
    (hrel : tag₁.releasing = true)
    (e₂ : EvInfo L cid M₀ cuts t₂ (idxConsVtFullW (groupIdxOfTid t₂) P.N b₂) tag₂ (.waitParity (Fwd2D.oVtFull (b₂ % 2)) p₂) n₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have ⟨hk, hm, hbm⟩ := batch_decomp P.hN_pos hb₁
  have ⟨hgi1, hgi2⟩ := groupIdxOfTid_cons ht₂Lo ht₂Hi
  have hidxLe := idxConsVtFullW_le hgi1 hgi2 P.hN_pos hle
  by_cases hlt : b₁ % P.N < P.N - 1
  · by_cases hwg1 : t₂ < 256
    · have eM := ev_wg1_inner_vtFullW hT ht₂Lo hwg1 hk hlt
      rw [hbm] at eM
      have hhop := evInfo_hop_eq e₁ eM hrel ht₂Hi (Or.inl ⟨_, rfl⟩) rfl
      have hidxEq : idxConsVtFullW (groupIdxOfTid t₂) P.N b₁ = idxInner (groupIdxOfTid t₂) P.N (b₁ / P.N) (b₁ % P.N) 4 := by
        simp [idxConsVtFullW, hlt]
      rcases evInfo_prog_le eM e₂ (by rw [← hidxEq]; exact hidxLe) with heq | hpr
      · rw [← heq]; exact hhop
      · exact hhop.trans hpr
    · have ht₂Wg2 : 256 ≤ t₂ := by omega
      have hb2Mod := hwg2 ht₂Wg2
      have hdivLe : b₁ / P.N ≤ b₂ / P.N := Nat.div_le_div_right hle
      have eW1 := ev_wg1_inner_vtFullW hT (t := 128) (by omega) (by omega) hk hlt
      rw [hbm] at eW1
      have eC10 := ev_t128_inner_bar10C hT hk hlt
      have eW10 := ev_wg2_inner_bar10W hT ht₂Wg2 ht₂Hi hk hlt
      have hb1 := evInfo_hop_eq e₁ eW1 hrel (by omega) (Or.inl ⟨_, rfl⟩) rfl
      have hb2 := evInfo_prog_lt eW1 eC10 (by unfold groupIdxOfTid; simp)
      have hb3 := evInfo_hop_eq eC10 eW10 rfl ht₂Hi (Or.inr rfl) rfl
      have hidxLt : idxInner (groupIdxOfTid t₂) P.N (b₁ / P.N) (b₁ % P.N) 1 < idxConsVtFullW (groupIdxOfTid t₂) P.N b₂ := by
        have hnotLt : ¬(b₂ % P.N < P.N - 1) := by omega
        simp only [idxConsVtFullW, hnotLt, ↓reduceIte, idxInner, idxTail]
        have ⟨g1, g2⟩ := groupIdxOfTid_wg2 ht₂Wg2 ht₂Hi
        have hin : 1 < innerLen (groupIdxOfTid t₂) := by generalize groupIdxOfTid t₂ = g at g1 g2; interval_cases g <;> decide
        have h1 : (b₁ / P.N) * tileLen (groupIdxOfTid t₂) P.N ≤ (b₂ / P.N) * tileLen (groupIdxOfTid t₂) P.N :=
          Nat.mul_le_mul_right _ hdivLe
        have h2 : (b₁ % P.N + 1) * innerLen (groupIdxOfTid t₂) ≤ (P.N - 1) * innerLen (groupIdxOfTid t₂) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h2; omega
      exact ((hb1.trans hb2).trans hb3).trans (evInfo_prog_lt eW10 e₂ hidxLt)
  · have hmeq : b₁ % P.N = P.N - 1 := by omega
    have hbm' : b₁ / P.N * P.N + (P.N - 1) = b₁ := by omega
    have eM := ev_cons_tail_vtFullW hT ht₂Lo ht₂Hi hk
    rw [hbm'] at eM
    have hhop := evInfo_hop_eq e₁ eM hrel ht₂Hi (Or.inl ⟨_, rfl⟩) rfl
    have hidxEq : idxConsVtFullW (groupIdxOfTid t₂) P.N b₁ = idxTail (groupIdxOfTid t₂) P.N (b₁ / P.N) 1 := by
      simp [idxConsVtFullW, hlt]
    rcases evInfo_prog_le eM e₂ (by rw [← hidxEq]; exact hidxLe) with heq | hpr
    · rw [← heq]; exact hhop
    · exact hhop.trans hpr

theorem hop_qFull_le (hT : TaggedEq P L cid M₀ cuts)
    {tid₁ idx₁ t₂ amt p₂ k₁ k₂ : Nat} {tag₁ tag₂ : SyncActTag} {n₂ : ℤ}
    (ht₂Lo : 128 ≤ t₂) (ht₂Hi : t₂ < 384) (hk₁ : k₁ < P.T) (hle : k₁ ≤ k₂)
    (e₁ : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib Fwd2D.oQFull amt) (k₁ : ℤ))
    (hrel : tag₁.releasing = true)
    (e₂ : EvInfo L cid M₀ cuts t₂ (idxHead (groupIdxOfTid t₂) P.N k₂ 0) tag₂ (.waitParity Fwd2D.oQFull p₂) n₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have eM := ev_cons_head_qFullW hT ht₂Lo ht₂Hi hk₁
  have hhop := evInfo_hop_eq e₁ eM hrel ht₂Hi (Or.inl ⟨_, rfl⟩) rfl
  have hleIdx : idxHead (groupIdxOfTid t₂) P.N k₁ 0 ≤ idxHead (groupIdxOfTid t₂) P.N k₂ 0 := by
    unfold idxHead; have := Nat.mul_le_mul_right (tileLen (groupIdxOfTid t₂) P.N) hle; omega
  rcases evInfo_prog_le eM e₂ hleIdx with heq | hpr
  · rw [← heq]; exact hhop
  · exact hhop.trans hpr

theorem hop_bar8_le (hT : TaggedEq P L cid M₀ cuts)
    {tid₁ idx₁ amt k₁ k₂ : Nat} {tag₁ tag₂ : SyncActTag} {n₂ : ℤ}
    (hk₂ : k₂ < P.T) (hlt : k₁ < k₂)
    (e₁ : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib Fwd2D.oBar8 amt) ((k₁ + 1 : Nat) : ℤ))
    (hrel : tag₁.releasing = true)
    (e₂ : EvInfo L cid M₀ cuts 0 (idxHead 0 P.N k₂ 7) tag₂ (.waitRound Fwd2D.oBar8) n₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have eM := ev_t0_head_bar8W hT (k := k₁ + 1) (by omega)
  have hhop := evInfo_hop_eq e₁ eM hrel (by omega) (Or.inr rfl) rfl
  have hleIdx : idxHead 0 P.N (k₁ + 1) 7 ≤ idxHead 0 P.N k₂ 7 := by
    unfold idxHead; have := Nat.mul_le_mul_right (tileLen 0 P.N) (show k₁ + 1 ≤ k₂ by omega); omega
  rcases evInfo_prog_le eM e₂ hleIdx with heq | hpr
  · rw [← heq]; exact hhop
  · exact hhop.trans hpr

theorem hop_barO_le (hT : TaggedEq P L cid M₀ cuts)
    {tid₁ idx₁ t₂ amt p₂ k₁ k₂ : Nat} {tag₁ tag₂ : SyncActTag} {n₂ : ℤ}
    (ht₂ : t₂ < 128) (hk₂ : k₂ < P.T) (hlt : k₁ < k₂)
    (e₁ : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib Fwd2D.oBarO amt) (k₁ : ℤ))
    (hrel : tag₁.releasing = true)
    (e₂ : EvInfo L cid M₀ cuts t₂ (idxHead (groupIdxOfTid t₂) P.N k₂ (wg0BarOIdx (groupIdxOfTid t₂))) tag₂ (.waitParity Fwd2D.oBarO p₂) n₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have eM := ev_wg0_head_barOW hT ht₂ (k := k₁ + 1) (by omega)
  have hhop := evInfo_hop_eq e₁ eM hrel (by omega) (Or.inl ⟨_, rfl⟩) (by omega)
  have hleIdx : idxHead (groupIdxOfTid t₂) P.N (k₁ + 1) (wg0BarOIdx (groupIdxOfTid t₂)) ≤
      idxHead (groupIdxOfTid t₂) P.N k₂ (wg0BarOIdx (groupIdxOfTid t₂)) := by
    unfold idxHead; have := Nat.mul_le_mul_right (tileLen (groupIdxOfTid t₂) P.N) (show k₁ + 1 ≤ k₂ by omega); omega
  rcases evInfo_prog_le eM e₂ hleIdx with heq | hpr
  · rw [← heq]; exact hhop
  · exact hhop.trans hpr

theorem hop_bar1_2k_le (hT : TaggedEq P L cid M₀ cuts)
    {tid₁ idx₁ t₂ amt k₁ k₂ : Nat} {tag₁ tag₂ : SyncActTag} {n₂ : ℤ}
    (ht₂Lo : 128 ≤ t₂) (ht₂Hi : t₂ < 384) (hk₁ : k₁ < P.T) (hle : k₁ ≤ k₂)
    (e₁ : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib Fwd2D.oBar1 amt) ((2 * k₁ : Nat) : ℤ))
    (hrel : tag₁.releasing = true)
    (e₂ : EvInfo L cid M₀ cuts t₂ (idxTail (groupIdxOfTid t₂) P.N k₂ 6) tag₂ (.waitRound Fwd2D.oBar1) n₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have eM := ev_cons_tail_bar1W_2k hT ht₂Lo ht₂Hi hk₁
  have hhop := evInfo_hop_eq e₁ eM hrel ht₂Hi (Or.inr rfl) rfl
  have hleIdx : idxTail (groupIdxOfTid t₂) P.N k₁ 6 ≤ idxTail (groupIdxOfTid t₂) P.N k₂ 6 := by
    unfold idxTail; have := Nat.mul_le_mul_right (tileLen (groupIdxOfTid t₂) P.N) hle; omega
  rcases evInfo_prog_le eM e₂ hleIdx with heq | hpr
  · rw [← heq]; exact hhop
  · exact hhop.trans hpr

theorem hop_bar1_2k1_le (hT : TaggedEq P L cid M₀ cuts)
    {tid₁ idx₁ amt k₁ k₂ : Nat} {tag₁ tag₂ : SyncActTag} {n₂ : ℤ}
    (hk₁ : k₁ < P.T) (hle : k₁ ≤ k₂)
    (e₁ : EvInfo L cid M₀ cuts tid₁ idx₁ tag₁ (.contrib Fwd2D.oBar1 amt) ((2 * k₁ + 1 : Nat) : ℤ))
    (hrel : tag₁.releasing = true)
    (e₂ : EvInfo L cid M₀ cuts 352 (idxTail 7 P.N k₂ 9) tag₂ (.waitRound Fwd2D.oBar1) n₂) :
    MemBefore L cid M₀ cuts e₁.ev e₂.ev := by
  have eM := ev_t352_tail_bar1W_2k1 hT hk₁
  have hhop := evInfo_hop_eq e₁ eM hrel (by omega) (Or.inr rfl) rfl
  have hleIdx : idxTail 7 P.N k₁ 9 ≤ idxTail 7 P.N k₂ 9 := by
    unfold idxTail; have := Nat.mul_le_mul_right (tileLen 7 P.N) hle; omega
  rcases evInfo_prog_le eM e₂ hleIdx with heq | hpr
  · rw [← heq]; exact hhop
  · exact hhop.trans hpr

/-! ### Reusable Multi-Hop HB Chain Combinators (All 6 Buffer Families) -/

-- 1. V[s]: t=0 wait oVFull[s](b/2) -> t=0 contrib oVEmpty[s](b/2) for any batch b < T * N
theorem before_vFullW_t0_vEmptyC (hT : TaggedEq P L cid M₀ cuts)
    {k : Nat} (hk : k < P.T) {m : Nat} (hm : m < P.N) :
    let b := k * P.N + m
    ∃ (idx₁ idx₂ : Nat) (tag₁ tag₂ : SyncActTag) (p : Nat),
      tag₂.releasing = true ∧
      ∃ (eW : EvInfo L cid M₀ cuts 0 idx₁ tag₁ (.waitParity (Fwd2D.oVFull (b % 2)) p) ((b / 2 : Nat) : ℤ))
        (eC : EvInfo L cid M₀ cuts 0 idx₂ tag₂ (.contrib (Fwd2D.oVEmpty (b % 2)) 1) ((b / 2 : Nat) : ℤ)),
        MemBefore L cid M₀ cuts eW.ev eC.ev := by
  by_cases hlt : m < P.N - 1
  · refine ⟨_, _, _, _, _, rfl, ev_wg0_inner_vFullW hT (t := 0) (by omega) hk hlt,
            ev_t0_inner_vEmptyC hT hk hlt, ?_⟩
    exact evInfo_prog_lt _ _ (by unfold idxInner groupIdxOfTid wg0InnerOff; simp)
  · have hmeq : m = P.N - 1 := by omega
    subst hmeq
    refine ⟨_, _, _, _, _, rfl, ev_wg0_tail_vFullW hT (t := 0) (by omega) hk,
            ev_t0_tail_vEmptyC hT hk, ?_⟩
    exact evInfo_prog_lt _ _ (by unfold idxTail groupIdxOfTid; simp)

-- 2. K[s]: tid=128 wait oKFull[s](b/2) -> tid=128 contrib oKEmpty[s](b/2) for any batch b < T * N
theorem before_kFullW_t128_kEmptyC (hT : TaggedEq P L cid M₀ cuts)
    {k : Nat} (hk : k < P.T) {m : Nat} (hm : m < P.N) :
    let b := k * P.N + m
    ∃ (idx₁ idx₂ : Nat) (tag₁ tag₂ : SyncActTag) (p : Nat),
      tag₂.releasing = true ∧
      ∃ (eW : EvInfo L cid M₀ cuts 128 idx₁ tag₁ (.waitParity (Fwd2D.oKFull (b % 2)) p) ((b / 2 : Nat) : ℤ))
        (eC : EvInfo L cid M₀ cuts 128 idx₂ tag₂ (.contrib (Fwd2D.oKEmpty (b % 2)) 1) ((b / 2 : Nat) : ℤ)),
        MemBefore L cid M₀ cuts eW.ev eC.ev := by
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : k * P.N + 0 = k * P.N := Nat.add_zero _
    rw [h0]
    refine ⟨_, _, _, _, _, rfl, ev_cons_head_kFullW hT (t := 128) (by omega) (by omega) hk,
            ev_t128_head_kEmptyC hT hk, ?_⟩
    exact evInfo_prog_lt _ _ (by unfold idxHead groupIdxOfTid; simp)
  · have hm1 : m - 1 < P.N - 1 := by omega
    have hbm : k * P.N + m = k * P.N + (m - 1) + 1 := by omega
    rw [hbm]
    refine ⟨_, _, _, _, _, rfl, ev_wg1_inner_kFullW hT (t := 128) (by omega) (by omega) hk hm1,
            ev_t128_inner_kEmptyC hT hk hm1, ?_⟩
    exact evInfo_prog_lt _ _ (by unfold idxInner groupIdxOfTid; simp)

-- 3. Vt[s]: tid=128 wait oVtFull[s](b/2) -> tid=128 contrib oVtEmpty[s](b/2) for any batch b < T * N
theorem before_vtFullW_t128_vtEmptyC (hT : TaggedEq P L cid M₀ cuts)
    {k : Nat} (hk : k < P.T) {m : Nat} (hm : m < P.N) :
    let b := k * P.N + m
    ∃ (idx₁ idx₂ : Nat) (tag₁ tag₂ : SyncActTag) (p : Nat),
      tag₂.releasing = true ∧
      ∃ (eW : EvInfo L cid M₀ cuts 128 idx₁ tag₁ (.waitParity (Fwd2D.oVtFull (b % 2)) p) ((b / 2 : Nat) : ℤ))
        (eC : EvInfo L cid M₀ cuts 128 idx₂ tag₂ (.contrib (Fwd2D.oVtEmpty (b % 2)) 1) ((b / 2 : Nat) : ℤ)),
        MemBefore L cid M₀ cuts eW.ev eC.ev := by
  by_cases hlt : m < P.N - 1
  · refine ⟨_, _, _, _, _, rfl, ev_wg1_inner_vtFullW hT (t := 128) (by omega) (by omega) hk hlt,
            ev_cons_inner_vtEmptyC hT (t := 128) (by omega) (by omega) hk hlt, ?_⟩
    exact evInfo_prog_lt _ _ (by unfold idxInner groupIdxOfTid consInnerVtEmptyIdx; simp)
  · have hmeq : m = P.N - 1 := by omega
    subst hmeq
    refine ⟨_, _, _, _, _, rfl, ev_cons_tail_vtFullW hT (t := 128) (by omega) (by omega) hk,
            ev_cons_tail_vtEmptyC hT (t := 128) (by omega) (by omega) hk, ?_⟩
    exact evInfo_prog_lt _ _ (by unfold idxTail groupIdxOfTid; simp)

-- 4. Q: tid=128 wait oQFull k -> tid=128 contrib oBar8 (k+1)
theorem before_qFullW_t128_bar8C (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    MemBefore L cid M₀ cuts
      (ev_cons_head_qFullW hT (t := 128) (by omega) (by omega) hk).ev
      (ev_cons_tail_bar8C hT (t := 128) (by omega) (by omega) hk).ev :=
  evInfo_prog_lt _ _ (by unfold idxHead idxTail groupIdxOfTid headLen; simp; omega)

-- 5. O -> BarO bridge: t352 wait oBar1 (2*k+1) -> t352 contrib oBarO k
theorem before_bar1W_t352_barOC (hT : TaggedEq P L cid M₀ cuts) {k : Nat} (hk : k < P.T) :
    MemBefore L cid M₀ cuts
      (ev_t352_tail_bar1W_2k1 hT hk).ev
      (ev_t352_tail_barOC hT hk).ev :=
  evInfo_prog_lt _ _ (by unfold idxTail; omega)

-- 6. BarO -> VtFull bridge on t=0: t0 head wait oBarO (k_w-1) -> t0 inner/tail contrib oVtFull (k*N+m) for k_w <= k
theorem before_t0_barOW_vtFullC_le (hT : TaggedEq P L cid M₀ cuts)
    {k_w k : Nat} (hkw : k_w < P.T) (hk : k < P.T) (hle : k_w ≤ k) {m : Nat} (hm : m < P.N) :
    let b := k * P.N + m
    ∃ (idx₂ : Nat) (tag₂ : SyncActTag),
      tag₂.releasing = true ∧
      ∃ (eC : EvInfo L cid M₀ cuts 0 idx₂ tag₂ (.contrib (Fwd2D.oVtFull (b % 2)) 1) ((b / 2 : Nat) : ℤ)),
        MemBefore L cid M₀ cuts
          (ev_wg0_head_barOW hT (t := 0) (by omega) hkw).ev eC.ev := by
  have htk : k_w * tileLen 0 P.N ≤ k * tileLen 0 P.N := Nat.mul_le_mul_right _ hle
  by_cases hlt : m < P.N - 1
  · refine ⟨_, _, rfl, ev_wg0_inner_vtFullC hT (t := 0) (by omega) hk hlt, ?_⟩
    exact evInfo_prog_lt _ _ (by unfold idxHead idxInner groupIdxOfTid wg0BarOIdx headLen wg0InnerOff; simp; omega)
  · have hmeq : m = P.N - 1 := by omega
    subst hmeq
    refine ⟨_, _, rfl, ev_wg0_tail_vtFullC hT (t := 0) (by omega) hk, ?_⟩
    exact evInfo_prog_lt _ _ (by unfold idxHead idxTail groupIdxOfTid wg0BarOIdx headLen; simp; omega)

end SyncBridges


theorem taggedEq_of_base {P : FwdParams} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ} {cuts : CutVal}
    (hbAll : ∀ t < 384, BaseEnv P (cutThreadEnv cuts L cid t))
    (htidAll : ∀ t < 384, cutThreadEnv cuts L cid t .tid = some (.int (t : ℤ))) :
    TaggedEq P L cid M₀ cuts :=
  eval_threadsTagged_eq hbAll htidAll

end FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF.TaggedHb

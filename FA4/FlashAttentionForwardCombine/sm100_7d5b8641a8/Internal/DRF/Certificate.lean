import FA4.FlashAttentionForwardCombine.sm100_7d5b8641a8.Internal.DRF.Summary

/-! Standalone, `ProofCore`-only Data-Race-Freedom & DRF-SC proof for
`FlashAttentionForwardCombine` (sm100, `sm100_7d5b8641a8`) instantiating `summary`
(`sync`, `sharedAccesses`, `globalWrites`, `cutFacts`) and
`PTXGraph.spokernel_ptx_drf_sc_end_to_end` across all valid launches
(zero `Check`, zero `HB`, zero `DRF`, zero SMT, zero `sorryAx`, zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_co.sm100_7d5b8641a8.DRF

/-! ## 1. CTA Synchronization Deadlock-Freedom -/

private theorem sync_checked : summary.sync.checkUniformBarSync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_uniformBarSync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

/-! ## 2. Global `OneWriter` Freedom -/

private theorem global_writes_checked :
    DrfSummary.checkGlobalWritesUniformSpanBytes summary.structuralView = true := by decide

private theorem hbuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ sz layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjoint layout.outputs = true := by
  intro sz layout hlay
  dsimp only [memSpec, MemSpec.of,
    CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_combine.FlashAttentionForwardCombine_spec] at sz hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq
  rfl

/-- Inter-CTA & intra-CTA global `OneWriter` freedom across all `summary.globalWrites`. -/
theorem global_one_writer :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) (fun _ _ _ => True) := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout := by
    intro sz
    dsimp only [memSpec, MemSpec.of,
      CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_combine.FlashAttentionForwardCombine_spec]
    exact ⟨_, rfl⟩
  exact summary.globalOneWriter_of_uniformSpanBytes_distinctBuffers hlayout (hbuf_poly (𝕜 := ℝ)) global_writes_checked

/-! ## 3. Intra-CTA Shared-Memory Data-Race-Freedom (`SharedDataRaceFree`) -/

section SharedDrf

/-! ### 3.1 Elementary `evalInt` / `HoldsIn` Combinators -/

private def isSimpleTerm : SymTerm → Bool
  | .const _ | .unknown | .var _ => true
  | .app1 _ a => isSimpleTerm a
  | .app2 _ a b => isSimpleTerm a && isSimpleTerm b
  | .app3 .selp a b c => isSimpleTerm a && isSimpleTerm b && isSimpleTerm c
  | .app3 .. => false

private theorem evalVal_eq_of_env_agree {env₁ env₂ : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (hnonvar : ∀ v, (match v with | .accessPart | .iter _ => False | _ => True) → env₁ v = env₂ v) :
    ∀ (x : SymTerm), isSimpleTerm x = true →
      (∀ v, x.mentions (· == v) = true → env₁ v = env₂ v) →
      x.evalVal env₁ M₀ = x.evalVal env₂ M₀
  | .const _, _, _ => rfl
  | .unknown, _, _ => rfl
  | .var v, _, h => h v (by simp [SymTerm.mentions])
  | .app1 f a, hs, h => by
    simp only [SymTerm.evalVal]
    rw [evalVal_eq_of_env_agree (M₀ := M₀) hnonvar a hs (fun v hv => h v (by simp [SymTerm.mentions, hv]))]
  | .app2 f a b, hs, h => by
    simp only [isSimpleTerm, Bool.and_eq_true] at hs
    simp only [SymTerm.evalVal]
    rw [evalVal_eq_of_env_agree (M₀ := M₀) hnonvar a hs.1 (fun v hv => h v (by simp [SymTerm.mentions, hv])),
        evalVal_eq_of_env_agree (M₀ := M₀) hnonvar b hs.2 (fun v hv => h v (by simp [SymTerm.mentions, hv]))]
    cases a.evalVal env₂ M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal env₂ M₀ with
      | none => rfl
      | some vb =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        unfold Fn2.evalVal
        cases f with
        | carried s c i => cases va <;> cases vb <;> first | rfl | exact hnonvar _ trivial
        | cutValue s w => cases va <;> cases vb <;> first | rfl | exact hnonvar _ trivial
        | readOf g s j => cases va <;> cases vb <;> first | rfl | exact hnonvar _ trivial
        | initElem t w =>
          cases va <;> cases vb <;> first | rfl | (
            unfold TensorRef.cell
            cases t with
            | tmap a => simp only [hnonvar (.tmapBase a) trivial, hnonvar (.tmapStride a 1) trivial]
            | ptr p ss =>
              rcases ss with _ | ⟨s₁, _ | ⟨s₂, _ | _⟩⟩
              · simp only [hnonvar (.param p .w64) trivial]
              · rfl
              · simp only [hnonvar (.param p .w64) trivial, hnonvar (.param s₁ .w32) trivial, hnonvar (.param s₂ .w32) trivial]
              · rfl)
        | _ => cases va <;> cases vb <;> rfl
  | .app3 f a b c, hs, h => by
    cases f with
    | selp =>
      simp only [isSimpleTerm, Bool.and_eq_true] at hs
      simp only [SymTerm.evalVal]
      rw [evalVal_eq_of_env_agree (M₀ := M₀) hnonvar a hs.1.1 (fun v hv => h v (by simp [SymTerm.mentions, hv])),
          evalVal_eq_of_env_agree (M₀ := M₀) hnonvar b hs.1.2 (fun v hv => h v (by simp [SymTerm.mentions, hv])),
          evalVal_eq_of_env_agree (M₀ := M₀) hnonvar c hs.2 (fun v hv => h v (by simp [SymTerm.mentions, hv]))]
    | _ => simp [isSimpleTerm] at hs

private theorem accessValEnv_eq_iterListEnv_of_ne_part (cuts : CutVal) (L : Launch ℝ) (cid : Dim3)
    (t p : Nat) (iters : List (Nat × Nat)) {v : Var} (hne : v ≠ .accessPart) :
    accessValEnv cuts L cid t p iters v = iterListEnv (cutThreadEnv cuts L cid t) iters v := by
  cases v with
  | accessPart => exact absurd rfl hne
  | iter d =>
    unfold accessValEnv iterListEnv
    cases hlu : iters.lookup d with
    | none => simp [hlu, cutThreadEnv, withCutVal, threadEnv]
    | some k => simp [hlu]
  | _ => rfl

private theorem evalVal_access_eq_iter (cuts : CutVal) (L : Launch ℝ) (cid : Dim3) (M₀ : Mem ℝ)
    (t p : Nat) (iters : List (Nat × Nat)) {x : SymTerm}
    (hs : isSimpleTerm x = true)
    (hnp : x.mentions (· == .accessPart) = false) :
    x.evalVal (accessValEnv cuts L cid t p iters) M₀ =
      x.evalVal (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ := by
  apply evalVal_eq_of_env_agree (fun v hv => by
    apply accessValEnv_eq_iterListEnv_of_ne_part
    intro h; subst h; exact hv) x hs
  intro v hv
  apply accessValEnv_eq_iterListEnv_of_ne_part
  intro h; subst h; simp [hnp] at hv

private theorem mentions_iter_of_eq {d : Nat} : ∀ (y : SymTerm),
    y.mentions (· == .iter d) = true →
    y.mentions (fun w => match w with | .iter _ => true | _ => false) = true
  | .const _, h | .unknown, h => by simp [SymTerm.mentions] at h
  | .var w, h => by simp [SymTerm.mentions] at h; subst h; rfl
  | .app1 _ a, h => mentions_iter_of_eq a h
  | .app2 _ a b, h => by
    simp only [SymTerm.mentions, Bool.or_eq_true] at h ⊢
    rcases h with ha | hb; exact Or.inl (mentions_iter_of_eq a ha); exact Or.inr (mentions_iter_of_eq b hb)
  | .app3 _ a b c, h => by
    simp only [SymTerm.mentions, Bool.or_eq_true] at h ⊢
    rcases h with (ha | hb) | hc
    · exact Or.inl (Or.inl (mentions_iter_of_eq a ha))
    · exact Or.inl (Or.inr (mentions_iter_of_eq b hb))
    · exact Or.inr (mentions_iter_of_eq c hc)

private theorem evalVal_iter_eq_thread (cuts : CutVal) (L : Launch ℝ) (cid : Dim3) (M₀ : Mem ℝ)
    (t : Nat) (iters : List (Nat × Nat)) {x : SymTerm}
    (hs : isSimpleTerm x = true)
    (hni : x.mentions (fun w => match w with | .iter _ => true | _ => false) = false) :
    x.evalVal (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ =
      x.evalVal (cutThreadEnv cuts L cid t) M₀ := by
  apply evalVal_eq_of_env_agree (fun v hv => by cases v <;> first | exact False.elim hv | rfl) x hs
  intro v hv
  cases v with
  | iter d => have := mentions_iter_of_eq x hv; simp [hni] at this
  | _ => rfl

private theorem evalInt_eq_iff {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {x : SymTerm} {z : ℤ} :
    evalInt env M₀ x = some z ↔ x.evalVal env M₀ = some (.int z) := by
  unfold evalInt; cases x.evalVal env M₀ with
  | none => simp | some val => cases val <;> simp

private theorem evalInt_var {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : Var} {z : ℤ}
    (h : env v = some (.int z)) : evalInt env M₀ (.var v) = some z :=
  evalInt_eq_iff.mpr h

private theorem holdsIn_iff_evalInt {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {x : SymTerm} :
    HoldsIn env M₀ x ↔ evalInt env M₀ x = some 1 := by
  unfold HoldsIn; exact evalInt_eq_iff.symm

private theorem evalInt_const (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (c : ℤ) :
    evalInt env M₀ (.const c) = some c := rfl

private theorem holdsIn_and_iff {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm} :
    HoldsIn env M₀ (.app2 (.pbin .and) a b) ↔ HoldsIn env M₀ a ∧ HoldsIn env M₀ b := by
  simp only [holdsIn_iff_evalInt, evalInt_eq_iff, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨va, hva, vb, hvb, hr⟩
    cases va with
    | int za =>
      cases vb with
      | int zb =>
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
          Option.map_some, Option.some.injEq, Val.int.injEq] at hr
        split_ifs at hr with hc
        · simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨hc.1 ▸ hva, hc.2 ▸ hvb⟩
        · omega
      | num _ _ | pair _ _ =>
        simp [Fn2.evalVal, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs, Scratch.r,
          exec, Thread.eval, Thread.set, Thread.next, RegFile.set, RegFile.get, upd, BEq.beq] at hr
    | num _ _ | pair _ _ =>
      simp [Fn2.evalVal, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs, Scratch.r,
        exec, Thread.eval, Thread.set, Thread.next, RegFile.set, RegFile.get, upd, BEq.beq] at hr
  · rintro ⟨ha, hb⟩
    exact ⟨.int 1, ha, .int 1, hb, by simp [Fn2.evalVal, Fn2.isData, Fn2.eval]⟩

private theorem evalInt_pnot {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm} {z : ℤ}
    (ha : evalInt env M₀ a = some z) :
    evalInt env M₀ (.app1 .pnot a) = some (1 - z) := by
  rw [evalInt_eq_iff] at ha ⊢
  simp [SymTerm.evalVal, ha, Option.bind_eq_bind, Fn1.evalVal, Fn1.isData, Fn1.eval]

private theorem holdsIn_pnot_not_one {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm}
    (h : HoldsIn env M₀ (.app1 .pnot a)) : a.evalVal env M₀ ≠ some (.int 1) := by
  intro ha
  have hp := evalInt_pnot (evalInt_eq_iff.mpr ha)
  have h1 := holdsIn_iff_evalInt.mp h
  rw [hp] at h1; simp at h1

private theorem holdsIn_pnot_eq_zero {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm} {z : ℤ}
    (h : HoldsIn env M₀ (.app1 .pnot a)) (ha : evalInt env M₀ a = some z) : z = 0 := by
  have hp := evalInt_pnot ha
  have h1 := holdsIn_iff_evalInt.mp h
  rw [hp] at h1; simp at h1; omega

private theorem evalInt_pbin_and {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.pbin .and) a b) = some (if za = 1 ∧ zb = 1 then 1 else 0) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Fn2.evalVal, Fn2.isData, Fn2.eval]

private theorem evalInt_selp {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c a b : SymTerm} {zc za zb : ℤ}
    (hc : evalInt env M₀ c = some zc) (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app3 .selp c a b) = some (if zc = 1 then za else zb) := by
  rw [evalInt_eq_iff] at hc ha hb ⊢
  simp only [SymTerm.evalVal, hc, ha, hb, Option.bind_eq_bind, Option.bind_some]
  split_ifs <;> simp_all

private theorem evalInt_add_w32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {bt : Basic} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hlo : 0 ≤ za + zb) (hhi : za + zb < 4294967296) :
    evalInt env M₀ (.app2 (.ibin .add ⟨bt, .w32⟩) a b) = some (za + zb) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hmod : (ITy.read ⟨bt, .w32⟩ za + ITy.read ⟨bt, .w32⟩ zb) % 2 ^ Width.w32.bits =
      (za + zb) % 2 ^ Width.w32.bits := by
    rw [Int.add_emod, SymTerm.read_emod ⟨bt, .w32⟩, SymTerm.read_emod ⟨bt, .w32⟩, ← Int.add_emod]
  rw [hmod]; simp only [Width.bits]; exact Int.emod_eq_of_lt hlo (by norm_num; omega)

private theorem evalInt_add_w64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {bt : Basic} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hlo : 0 ≤ za + zb) (hhi : za + zb < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .add ⟨bt, .w64⟩) a b) = some (za + zb) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hmod : (ITy.read ⟨bt, .w64⟩ za + ITy.read ⟨bt, .w64⟩ zb) % 2 ^ Width.w64.bits =
      (za + zb) % 2 ^ Width.w64.bits := by
    rw [Int.add_emod, SymTerm.read_emod ⟨bt, .w64⟩, SymTerm.read_emod ⟨bt, .w64⟩, ← Int.add_emod]
  rw [hmod]; simp only [Width.bits]; exact Int.emod_eq_of_lt hlo hhi

private theorem evalInt_sub_s64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w64⟩) a b) = some ((za - zb) % 2 ^ 64) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hmod : (ITy.read ⟨.s, .w64⟩ za - ITy.read ⟨.s, .w64⟩ zb) % 2 ^ Width.w64.bits =
      (za - zb) % 2 ^ Width.w64.bits := by
    rw [Int.sub_emod, SymTerm.read_emod ⟨.s, .w64⟩, SymTerm.read_emod ⟨.s, .w64⟩, ← Int.sub_emod]
  rw [hmod]; rfl

private theorem evalInt_mulLo_w32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {bt : Basic} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hlo : 0 ≤ za * zb) (hhi : za * zb < 4294967296) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨bt, .w32⟩) a b) = some (za * zb) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hmod : (ITy.read ⟨bt, .w32⟩ za * ITy.read ⟨bt, .w32⟩ zb) % 2 ^ Width.w32.bits =
      (za * zb) % 2 ^ Width.w32.bits := by
    rw [Int.mul_emod, SymTerm.read_emod ⟨bt, .w32⟩, SymTerm.read_emod ⟨bt, .w32⟩, ← Int.mul_emod]
  rw [hmod]; simp only [Width.bits]; exact Int.emod_eq_of_lt hlo (by norm_num; omega)

private theorem evalInt_mulLo_u64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hlo : 0 ≤ za * zb) (hhi : za * zb < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) a b) = some (za * zb) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hmod : (ITy.read ⟨.u, .w64⟩ za * ITy.read ⟨.u, .w64⟩ zb) % 2 ^ Width.w64.bits =
      (za * zb) % 2 ^ Width.w64.bits := by
    rw [Int.mul_emod, SymTerm.read_emod ⟨.u, .w64⟩, SymTerm.read_emod ⟨.u, .w64⟩, ← Int.mul_emod]
  rw [hmod]; simp only [Width.bits]; exact Int.emod_eq_of_lt hlo hhi

private theorem evalInt_div_u64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hza : 0 ≤ za ∧ za < 2 ^ 64) (hzb : 0 < zb ∧ zb < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) a b) = some (za / zb) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, false_and, or_false]
  have hne : zb ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq, Width.bits]
  rw [Int.tdiv_eq_ediv_of_nonneg hza.1]
  have h0 : 0 ≤ za / zb := Int.ediv_nonneg hza.1 (by omega)
  have hle : za / zb ≤ za := Int.ediv_le_self zb hza.1
  exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_div_s64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hza : 0 ≤ za ∧ za < 2 ^ 63) (hzb : 0 < zb ∧ zb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) a b) = some (za / zb) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits]
  have hza_lt : ¬(2 ^ (64 - 1) ≤ za) := by omega
  have hzb_lt : ¬(2 ^ (64 - 1) ≤ zb) := by omega
  simp only [hza_lt, hzb_lt, ↓reduceIte]
  have hne : ¬(zb = 0 ∨ (True ∧ za = -2 ^ (64 - 1) ∧ zb = -1)) := by omega
  simp only [hne, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hza.1]
  have h0 : 0 ≤ za / zb := Int.ediv_nonneg hza.1 (by omega)
  have hle : za / zb ≤ za := Int.ediv_le_self zb hza.1
  exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_rem_u32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hza : 0 ≤ za) (hzb : 0 < zb ∧ zb < 4294967296) :
    evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) a b) = some (za % zb) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, false_and, or_false]
  have hne : zb ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq, Width.bits]
  rw [Int.tmod_eq_emod_of_nonneg hza]
  have h0 : 0 ≤ za % zb := Int.emod_nonneg _ (by omega)
  have hlt : za % zb < zb := Int.emod_lt_of_pos _ (by omega)
  exact Int.emod_eq_of_lt h0 (by norm_num; omega)

private theorem evalInt_and_w32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {bt : Basic} {a b : SymTerm} {za zb : ℕ}
    (ha : evalInt env M₀ a = some (za : ℤ)) (hb : evalInt env M₀ b = some (zb : ℤ))
    (hza : za < 2 ^ 32) (hzb : zb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .and ⟨bt, .w32⟩) a b) = some ((za &&& zb : ℕ) : ℤ) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq,
    SymTerm.bitsOf_read ⟨bt, .w32⟩]
  have hba : bitsOf .w32 (za : ℤ) = za := by
    unfold bitsOf; simp only [Width.bits]; rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hza)]; rfl
  have hbb : bitsOf .w32 (zb : ℤ) = zb := by
    unfold bitsOf; simp only [Width.bits]; rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hzb)]; rfl
  rw [hba, hbb]
  have hlt : za &&& zb < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left hza
  simp only [Width.bits]; exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_or_w32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {bt : Basic} {a b : SymTerm} {za zb : ℕ}
    (ha : evalInt env M₀ a = some (za : ℤ)) (hb : evalInt env M₀ b = some (zb : ℤ))
    (hza : za < 2 ^ 32) (hzb : zb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .or ⟨bt, .w32⟩) a b) = some ((za ||| zb : ℕ) : ℤ) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq,
    SymTerm.bitsOf_read ⟨bt, .w32⟩]
  have hba : bitsOf .w32 (za : ℤ) = za := by
    unfold bitsOf; simp only [Width.bits]; rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hza)]; rfl
  have hbb : bitsOf .w32 (zb : ℤ) = zb := by
    unfold bitsOf; simp only [Width.bits]; rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hzb)]; rfl
  rw [hba, hbb]
  have hlt : za ||| zb < 2 ^ 32 := Nat.or_lt_two_pow hza hzb
  simp only [Width.bits]; exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_xor_w32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {bt : Basic} {a b : SymTerm} {za zb : ℕ}
    (ha : evalInt env M₀ a = some (za : ℤ)) (hb : evalInt env M₀ b = some (zb : ℤ))
    (hza : za < 2 ^ 32) (hzb : zb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .xor ⟨bt, .w32⟩) a b) = some ((za ^^^ zb : ℕ) : ℤ) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq,
    SymTerm.bitsOf_read ⟨bt, .w32⟩]
  have hba : bitsOf .w32 (za : ℤ) = za := by
    unfold bitsOf; simp only [Width.bits]; rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hza)]; rfl
  have hbb : bitsOf .w32 (zb : ℤ) = zb := by
    unfold bitsOf; simp only [Width.bits]; rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hzb)]; rfl
  rw [hba, hbb]
  have hlt : za ^^^ zb < 2 ^ 32 := Nat.xor_lt_two_pow hza hzb
  simp only [Width.bits]; exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_shl_w32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {bt : Basic} {a : SymTerm} {za k : ℕ}
    (ha : evalInt env M₀ a = some (za : ℤ)) (hk : k < 32) (hlt : za * 2 ^ k < 2 ^ 32) :
    evalInt env M₀ (.app2 (.shl ⟨bt, .w32⟩) a (.const (k : ℤ))) = some ((za * 2 ^ k : ℕ) : ℤ) := by
  rw [evalInt_eq_iff] at ha ⊢
  simp only [SymTerm.evalVal, ha, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some, Option.some.injEq, Val.int.injEq, Width.bits]
  have hkm : min ((k : ℤ).toNat) 32 = k := by simp; omega
  rw [hkm]
  push_cast
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)

private theorem evalInt_shr_u32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm} {za k : ℕ}
    (ha : evalInt env M₀ a = some (za : ℤ)) (hza : za < 2 ^ 32) (hk : k < 32) :
    evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const (k : ℤ))) = some ((za / 2 ^ k : ℕ) : ℤ) := by
  rw [evalInt_eq_iff] at ha ⊢
  simp only [SymTerm.evalVal, ha, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, reduceCtorEq, Option.map_some, Option.some.injEq, Val.int.injEq,
    Width.bits]
  have hkm : min ((k : ℤ).toNat) 32 = k := by simp; omega
  rw [hkm]
  have hdiv : ((za : ℤ) / (2 : ℤ) ^ k) = ((za / 2 ^ k : ℕ) : ℤ) := by
    rw [Int.natCast_ediv]; push_cast; rfl
  rw [hdiv]
  have hlt : za / 2 ^ k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self za _) hza
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_cvt_u32_u64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm} {za : ℤ}
    (ha : evalInt env M₀ a = some za) (hlo : 0 ≤ za) (hhi : za < 4294967296) :
    evalInt env M₀ (.app1 (.cvt false .w32 false .w64 .w64) a) = some za := by
  rw [evalInt_eq_iff] at ha ⊢
  simp only [SymTerm.evalVal, ha, Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData,
    Bool.false_eq_true, ↓reduceIte, Fn1.eval, ne_eq, not_true_eq_false, and_false, Option.map_some,
    Option.some.injEq, Val.int.injEq, Width.bits]
  rw [Int.emod_eq_of_lt hlo (by norm_num; omega), Int.emod_eq_of_lt hlo (by norm_num; omega),
      Int.emod_eq_of_lt hlo (by norm_num; omega)]

private theorem evalInt_setp_u32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : Cmp} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.setp c ⟨.u, .w32⟩) a b) = some (if c.eval za zb then 1 else 0) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read]

private theorem evalInt_setp_b32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : Cmp} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.setp c ⟨.b, .w32⟩) a b) = some (if c.eval za zb then 1 else 0) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read]

private theorem evalInt_setp_s32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : Cmp} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb)
    (hza : 0 ≤ za ∧ za < 2 ^ 31) (hzb : 0 ≤ zb ∧ zb < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp c ⟨.s, .w32⟩) a b) = some (if c.eval za zb then 1 else 0) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, toSigned, Width.bits, Option.map_some,
    Option.some.injEq, Val.int.injEq]
  have h3 : ¬(2147483648 ≤ za) := by omega
  have h4 : ¬(2147483648 ≤ zb) := by omega
  simp [h3, h4]

private theorem evalInt_zcmp {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : Cmp} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zcmp c) a b) = some (if c.eval za zb then 1 else 0) := by
  rw [evalInt_eq_iff] at ha hb ⊢
  simp [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Fn2.evalVal, Fn2.isData, Fn2.eval]

private theorem evalInt_zbin {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {op : ZBin} {a b : SymTerm} {za zb : ℤ}
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    evalInt env M₀ (.app2 (.zbin op .int) a b) = op.evalInt .int za zb := by
  unfold evalInt
  rw [evalInt_eq_iff] at ha hb
  simp only [SymTerm.evalVal, ha, hb, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal]
  cases op.evalInt .int za zb <;> rfl

/-! ### 3.2 Concrete Pure Bitwise & Address Lemmas -/

private def sLseAddr0 (t : ℕ) : ℕ := ((t / 32) ^^^ t) * 4

private def sLseAddr0Inv (y : ℕ) : ℕ :=
  let v := y / 4
  (v / 32) ^^^ v

private theorem sLseAddr0_lt (t : ℕ) (ht : t < 256) : sLseAddr0 t < 1024 := by
  have : ∀ x : Fin 256, sLseAddr0 x.1 < 1024 := by decide
  exact this ⟨t, ht⟩

private theorem sLseAddr0_inj {t₁ t₂ : ℕ} (h1 : t₁ < 256) (h2 : t₂ < 256) (hne : t₁ ≠ t₂) :
    sLseAddr0 t₁ ≠ sLseAddr0 t₂ := by
  have hinv : ∀ x : Fin 256, sLseAddr0Inv (sLseAddr0 x.1) = x.1 := by decide
  intro heq
  have := congrArg sLseAddr0Inv heq
  rw [hinv ⟨t₁, h1⟩, hinv ⟨t₂, h2⟩] at this
  exact hne this

private def sLseAddr1 (t : ℕ) : ℕ :=
  let a := (t &&& 31) * 8
  ((a / 32) ^^^ (a ||| (t / 32))) * 4

private def sLseAddr1Inv (y : ℕ) : ℕ :=
  let v := y / 4
  let hi := v / 32
  let a := v ^^^ hi
  (a &&& 7) * 32 + (a / 8)

private theorem sLseAddr1_lt (t : ℕ) (ht : t < 256) : sLseAddr1 t < 1024 := by
  have : ∀ x : Fin 256, sLseAddr1 x.1 < 1024 := by decide
  exact this ⟨t, ht⟩

private theorem sLseAddr1_inj {t₁ t₂ : ℕ} (h1 : t₁ < 256) (h2 : t₂ < 256) (hne : t₁ ≠ t₂) :
    sLseAddr1 t₁ ≠ sLseAddr1 t₂ := by
  have hinv : ∀ x : Fin 256, sLseAddr1Inv (sLseAddr1 x.1) = x.1 := by decide
  intro heq
  have := congrArg sLseAddr1Inv heq
  rw [hinv ⟨t₁, h1⟩, hinv ⟨t₂, h2⟩] at this
  exact hne this

private theorem sO_tid_offset (t : ℕ) (ht : t < 256) :
    ((t / 32) * 512 ||| (t * 16 &&& 496)) = 16 * t := by
  have : ∀ x : Fin 256, ((x.1 / 32) * 512 ||| (x.1 * 16 &&& 496)) = 16 * x.1 := by decide
  exact this ⟨t, ht⟩

private theorem swiz_lt_1024 (w : ℕ) (hw : w < 256) :
    (((w / 32) &&& 31) ^^^ w) * 4 < 1024 := by
  have : ∀ x : Fin 256, (((x.1 / 32) &&& 31) ^^^ x.1) * 4 < 1024 := by decide
  exact this ⟨w, hw⟩

private theorem or_8_lt (a b : ℕ) (ha : a < 8) (hb : b < 8) : (a * 8 ||| b) = a * 8 + b := by
  have : ∀ x y : Fin 8, (x.1 * 8 ||| y.1) = x.1 * 8 + y.1 := by decide
  exact this ⟨a, ha⟩ ⟨b, hb⟩

private theorem and_3_eq_mod (x : ℕ) (hx : x ≤ 32) : (x &&& 3) = x % 4 := by
  have : ∀ n : Fin 33, (n.1 &&& 3) = n.1 % 4 := by decide
  exact this ⟨x, by omega⟩

private theorem and_not3_eq_mul4 (x : ℕ) (hx : x ≤ 32) : (x &&& 4294967292) = 4 * (x / 4) := by
  have : ∀ n : Fin 33, (n.1 &&& 4294967292) = 4 * (n.1 / 4) := by decide
  exact this ⟨x, by omega⟩

private theorem disjoint_aligned4 {a b : ℕ} (ha : a < 1024) (hb : b < 1024)
    (h4a : a % 4 = 0) (h4b : b % 4 = 0) (hne : a ≠ b) :
    DisjointMod 4294967296 (a : ℤ) 4 (b : ℤ) 4 := by
  apply disjointMod_of_nonoverlap <;> omega

private theorem disjoint_lt_sep {a b : ℤ} {la lb : ℕ}
    (ha0 : 0 ≤ a) (hla : 0 < la) (hlb : 0 < lb) (hsep : a + la ≤ b) (hbhi : b + lb < 4294967296) :
    DisjointMod 4294967296 a la b lb := by
  apply disjointMod_of_nonoverlap <;> omega

private theorem disjoint_sO_of_ne {t₁ t₂ s₁ s₂ : ℕ}
    (ht₁ : t₁ < 256) (ht₂ : t₂ < 256) (hs₁ : s₁ < 4) (hs₂ : s₂ < 4)
    (hne : t₁ ≠ t₂ ∨ s₁ ≠ s₂) :
    DisjointMod 4294967296
      ((16 * t₁ + 4096 * s₁ + 1152 : ℕ) : ℤ) 16
      ((16 * t₂ + 4096 * s₂ + 1152 : ℕ) : ℤ) 16 := by
  apply disjointMod_of_nonoverlap <;> omega

/-! ### 3.3 Exact `SymTerm` Mirrors (Definitionally Equal to `Summary.lean`) -/

private def uT6 : SymTerm :=
  SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
    (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
      (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 140737488355328))
    (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 })
      (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 })
        (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 2147483648))
      (SymTerm.var (Var.sreg (SReg.ctaidX))))

private def uT11 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
private def uT12 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (uT11) (SymTerm.var (Var.tid))) (SymTerm.const 2)
private def uT26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (uT11) (SymTerm.const 9)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)) (SymTerm.const 496))
private def uT27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (uT26) (SymTerm.const 1152)
private def uT28 : SymTerm := SymTerm.app2 (Fn2.cutValue 200 (Width.w32)) (uT6) (SymTerm.var (Var.tid))
private def uT29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (uT28) (SymTerm.const 1)
private def uT30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (uT29) (SymTerm.const 3)
private def uT31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (uT30)) (SymTerm.const 1)) (SymTerm.const 1)
private def uT32 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (uT28) (SymTerm.const 2147483646))
private def uT33 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (uT28) (SymTerm.const 3)
private def uT34 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (uT32) (uT33)
private def uT35 : SymTerm := SymTerm.app3 (Fn3.selp) (uT34) (uT31) (SymTerm.const 0)
private def uT36 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.const 0) (uT35)
private def uT37 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (uT36) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.ediv) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (uT36) (SymTerm.const 3)) (SymTerm.const 4))
private def uT38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (uT29) (SymTerm.const 4294967292)
private def uT39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (uT38)) (SymTerm.const 4)) (SymTerm.const 4)
private def uT40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (uT39) (SymTerm.const 1)
private def uT41 : SymTerm := SymTerm.app1 (Fn1.pnot) (uT33)
private def uT42 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (uT37) (uT40)) (uT32)) (uT41)
private def uT51 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const (-4)) (uT39)
private def uT54 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w32 }) (uT30) (SymTerm.const 0))
private def uT56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (uT26) (SymTerm.const 5248)
private def uT62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (uT26) (SymTerm.const 9344)
private def uT66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def uT67 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (uT66) (SymTerm.const 3)
private def uT68 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (uT67) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (uT67) (uT11))) (SymTerm.const 2)
private def uT69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (uT11) (SymTerm.const 2)) (SymTerm.const 1024)
private def uT70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 8)
private def uT71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (uT70) (SymTerm.const 8)) (SymTerm.const 3)) (uT11)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 8)) (SymTerm.const 6))
private def uT72 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (uT71) (SymTerm.const 5)) (SymTerm.const 31)) (uT71)) (SymTerm.const 2)
private def uT73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)
private def uT75 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)
private def uT84 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)
private def uT106 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (uT26) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (uT75) (SymTerm.const 4)) (SymTerm.const 12))) (SymTerm.const 1152)
private def uT107 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (uT32) (uT41)
private def uT108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)) (SymTerm.const 8)
private def uT109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 4)
private def uT110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (uT109) (SymTerm.const 8)
private def uT111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (uT108) (SymTerm.const 3)) (uT11)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (uT110) (SymTerm.const 6))
private def uT112 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (uT111) (SymTerm.const 5)) (SymTerm.const 31)) (uT111)) (SymTerm.const 2)
private def uT114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (uT26) (SymTerm.const 13440)
private def uT117 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.var (Var.iter 0))
private def uT120 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.max) (ZTy.int)) (SymTerm.const 0) (SymTerm.var (Var.iter 0))
private def uT121 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (uT117) (uT51)
private def uT127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (uT108) (SymTerm.const 1)
private def uT128 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w32 }) (uT127) (SymTerm.const 8)
private def uT129 : SymTerm := SymTerm.app3 (Fn3.selp) (uT128) (SymTerm.const 0) (uT127)
private def uT130 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (uT110) (SymTerm.app3 (Fn3.selp) (uT128) (SymTerm.const 1) (SymTerm.const 0))
private def uT131 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (uT129) (SymTerm.const 3)) (uT11)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (uT130) (SymTerm.const 6))
private def uT132 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (uT131) (SymTerm.const 5)) (SymTerm.const 31)) (uT131)) (SymTerm.const 2)
private def uT136 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.max) (ZTy.int)) (SymTerm.const 0) (uT84)
private def uT137 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.lt)) (uT136) (uT40)) (uT32)) (uT41)
private def uT138 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.max) (ZTy.int)) (SymTerm.const 0) (uT121)
private def uT144 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (uT129) (SymTerm.const 1)
private def uT145 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w32 }) (uT144) (SymTerm.const 8)
private def uT146 : SymTerm := SymTerm.app3 (Fn3.selp) (uT145) (SymTerm.const 0) (uT144)
private def uT147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (uT130) (SymTerm.app3 (Fn3.selp) (uT145) (SymTerm.const 1) (SymTerm.const 0))
private def uT148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (uT146) (SymTerm.const 3)) (uT11)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (uT147) (SymTerm.const 6))
private def uT149 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (uT148) (SymTerm.const 5)) (SymTerm.const 31)) (uT148)) (SymTerm.const 2)
private def uT152 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.max) (ZTy.int)) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (uT121) (SymTerm.const 1))
private def uT158 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (uT146) (SymTerm.const 1)
private def uT159 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w32 }) (uT158) (SymTerm.const 8)
private def uT160 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (uT159) (SymTerm.const 0) (uT158)) (SymTerm.const 3)) (uT11)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (uT147) (SymTerm.app3 (Fn3.selp) (uT159) (SymTerm.const 1) (SymTerm.const 0))) (SymTerm.const 6))
private def uT161 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (uT160) (SymTerm.const 5)) (SymTerm.const 31)) (uT160)) (SymTerm.const 2)
private def uT163 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.max) (ZTy.int)) (SymTerm.const 0) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (uT121) (SymTerm.const 2))
private def uT169 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (uT107) (uT54)
private def uT170 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w32 }) (uT40) (SymTerm.const 4)) (SymTerm.const 8)
private def uT171 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (uT40) (SymTerm.const 4)
private def uT172 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (uT171) (SymTerm.const 8)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (uT170) (SymTerm.var (Var.iter 0))) (SymTerm.const 8))) (SymTerm.const 6)
private def uT173 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (uT170) (uT70)) (SymTerm.const 8)) (SymTerm.const 3)) (uT11)) (uT172)
private def uT174 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (uT173) (SymTerm.const 5)) (SymTerm.const 31)) (uT173)) (SymTerm.const 2)

/-! ### 3.4 Extracting `thr_max_valid_split` (`uT28`) Bounds from `summary.sync.cutFacts` -/

private theorem uT28_bounds {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3} {t : Nat}
    (hcuts : summary.sync.CutValSatisfies L M₀ cuts)
    (hcid : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z)
    (ht : t < 256) :
    ∃ v : ℤ, evalInt (cutThreadEnv cuts L cid t) M₀ uT28 = some v ∧
      0 ≤ v ∧ v < 4294967296 ∧ (v = 4294967295 ∨ (0 ≤ v ∧ v < 32)) := by
  have hing : InGrid L summary.sync.ntid cid t := ⟨hcid.1, hcid.2.1, hcid.2.2, ht⟩
  have hf6 : HoldsIn (cutThreadEnv cuts L cid t) M₀ (summary.sync.cutFacts[6]'(by decide)) :=
    hcuts _ (List.getElem_mem _) cid t hing
  have hf7 : HoldsIn (cutThreadEnv cuts L cid t) M₀ (summary.sync.cutFacts[7]'(by decide)) :=
    hcuts _ (List.getElem_mem _) cid t hing
  have ⟨h6a, h6b⟩ := holdsIn_and_iff.mp hf6
  change HoldsIn (cutThreadEnv cuts L cid t) M₀ (.app2 (.zcmp .le) (.const 0) uT28) at h6a
  change HoldsIn (cutThreadEnv cuts L cid t) M₀ (.app2 (.zcmp .lt) uT28 (.const 4294967296)) at h6b
  rw [holdsIn_iff_evalInt, evalInt_eq_iff] at h6a h6b
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h6a h6b
  obtain ⟨_, h0, vv, hvv, hr1⟩ := h6a
  cases vv with
  | int v =>
    have hv : evalInt (cutThreadEnv cuts L cid t) M₀ uT28 = some v := evalInt_eq_iff.mpr hvv
    have hv0 : 0 ≤ v := by
      simp only [Option.some.injEq] at h0; subst h0
      simp only [Fn2.evalVal, Cmp.eval, decide_eq_true_eq, Option.some.injEq, Val.int.injEq] at hr1
      split_ifs at hr1 with hc <;> omega
    have hvhi : v < 4294967296 := by
      obtain ⟨vv', hvv', _, h42, hr2⟩ := h6b
      rw [hvv] at hvv'; injection hvv' with hveq; subst hveq
      simp only [Option.some.injEq] at h42; subst h42
      simp only [Fn2.evalVal, Cmp.eval, decide_eq_true_eq, Option.some.injEq, Val.int.injEq] at hr2
      split_ifs at hr2 with hc <;> omega
    have ⟨h7a, _⟩ := holdsIn_and_iff.mp hf7
    have ⟨h7ge, h7lt⟩ := holdsIn_and_iff.mp h7a
    set sv : ℤ := if 2147483648 ≤ v then v - 4294967296 else v
    have hsv : evalInt (cutThreadEnv cuts L cid t) M₀
        (SymTerm.app3 .selp (SymTerm.app2 (.zcmp .le) (.const 2147483648) uT28)
          (SymTerm.app2 (.zbin .sub .int) uT28 (.const 4294967296)) uT28) = some sv := by
      have hc := evalInt_zcmp (c := .le) (evalInt_const _ M₀ 2147483648) hv
      have hs : evalInt (cutThreadEnv cuts L cid t) M₀ (SymTerm.app2 (.zbin .sub .int) uT28 (.const 4294967296)) = some (v - 4294967296) := by
        simpa [ZBin.evalInt, ZTy.holds] using evalInt_zbin (op := .sub) hv (evalInt_const _ M₀ 4294967296)
      have hsel := evalInt_selp hc hs hv
      simp only [Cmp.eval, decide_eq_true_eq] at hsel
      by_cases hle : 2147483648 ≤ v
      · simp [hle, sv] at hsel ⊢; exact hsel
      · simp [hle, sv] at hsel ⊢; exact hsel
    have hge : -1 ≤ sv := by
      have hcmp := evalInt_zcmp (c := .le) (evalInt_const _ M₀ (-1)) hsv
      have h1 := holdsIn_iff_evalInt.mp h7ge
      change evalInt (cutThreadEnv cuts L cid t) M₀
        (.app2 (.zcmp .le) (.const (-1))
          (SymTerm.app3 .selp (SymTerm.app2 (.zcmp .le) (.const 2147483648) uT28)
            (SymTerm.app2 (.zbin .sub .int) uT28 (.const 4294967296)) uT28)) = some 1 at h1
      rw [hcmp] at h1; simp only [Cmp.eval, decide_eq_true_eq, Option.some.injEq] at h1
      split_ifs at h1 with hc <;> omega
    have hlt : sv < 32 := by
      have hcmp := evalInt_zcmp (c := .lt) hsv (evalInt_const _ M₀ 32)
      have h1 := holdsIn_iff_evalInt.mp h7lt
      change evalInt (cutThreadEnv cuts L cid t) M₀
        (.app2 (.zcmp .lt)
          (SymTerm.app3 .selp (SymTerm.app2 (.zcmp .le) (.const 2147483648) uT28)
            (SymTerm.app2 (.zbin .sub .int) uT28 (.const 4294967296)) uT28)
          (.const 32)) = some 1 at h1
      rw [hcmp] at h1; simp only [Cmp.eval, decide_eq_true_eq, Option.some.injEq] at h1
      split_ifs at h1 with hc <;> omega
    refine ⟨v, hv, hv0, hvhi, ?_⟩
    dsimp only [sv] at hge hlt
    split_ifs at hge hlt <;> omega
  | _ => simp [Fn2.evalVal] at hr1

/-! ### 3.5 Evaluation of Thread-Local Pure Terms & `uT28`-Derived Loop Terms -/

private theorem eval_uT11 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (ht : t < 256) :
    evalInt env M₀ uT11 = some ((t / 32 : ℕ) : ℤ) := by
  have h1 : evalInt env M₀ (.var .tid) = some (t : ℤ) := evalInt_eq_iff.mpr htid
  have h := evalInt_shr_u32 h1 (by omega) (k := 5) (by decide)
  exact h

private theorem eval_uT12 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (ht : t < 256) :
    evalInt env M₀ uT12 = some ((sLseAddr0 t : ℕ) : ℤ) := by
  have h1 : evalInt env M₀ (.var .tid) = some (t : ℤ) := evalInt_eq_iff.mpr htid
  have h11 := eval_uT11 (M₀ := M₀) htid ht
  have hx := evalInt_xor_w32 (bt := .b) h11 h1 (by omega) (by omega)
  have hxlt : (t / 32 ^^^ t) * 4 < 2 ^ 32 := Nat.lt_trans (sLseAddr0_lt t ht) (by decide)
  simpa [uT12, sLseAddr0] using evalInt_shl_w32 (bt := .b) hx (k := 2) (by decide) hxlt

private theorem eval_uT68 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (ht : t < 256) :
    evalInt env M₀ uT68 = some ((sLseAddr1 t : ℕ) : ℤ) := by
  have h1 : evalInt env M₀ (.var .tid) = some (t : ℤ) := evalInt_eq_iff.mpr htid
  have h11 := eval_uT11 (M₀ := M₀) htid ht
  have h66 : evalInt env M₀ uT66 = some ((t &&& 31 : ℕ) : ℤ) :=
    evalInt_and_w32 (bt := .b) h1 (evalInt_const _ M₀ 31) (by omega) (by decide)
  have ha_le : t &&& 31 ≤ 31 := Nat.and_le_right
  have h67 : evalInt env M₀ uT67 = some (((t &&& 31) * 8 : ℕ) : ℤ) :=
    evalInt_shl_w32 (bt := .b) h66 (k := 3) (by decide) (by omega)
  have hshr := evalInt_shr_u32 h67 (by omega) (k := 5) (by decide)
  have hor := evalInt_or_w32 (bt := .b) h67 h11 (by omega) (by omega)
  have hxor := evalInt_xor_w32 (bt := .b) hshr hor
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
    (Nat.or_lt_two_pow (by omega) (by omega))
  have hlt : (((t &&& 31) * 8 / 32) ^^^ ((t &&& 31) * 8 ||| t / 32)) * 4 < 2 ^ 32 :=
    Nat.lt_trans (sLseAddr1_lt t ht) (by decide)
  simpa [uT68, sLseAddr1] using evalInt_shl_w32 (bt := .b) hxor (k := 2) (by decide) hlt

private theorem eval_uT69 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (ht : t < 256) :
    evalInt env M₀ uT69 = some (((t / 32) * 4 + 1024 : ℕ) : ℤ) := by
  have h11 := eval_uT11 (M₀ := M₀) htid ht
  have hsh := evalInt_shl_w32 (bt := .b) h11 (k := 2) (by decide) (by omega)
  simpa [uT69, Nat.cast_add] using evalInt_add_w32 (bt := .b) hsh (evalInt_const _ M₀ 1024) (by omega) (by omega)

private theorem eval_uT26 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (ht : t < 256) :
    evalInt env M₀ uT26 = some ((16 * t : ℕ) : ℤ) := by
  have h1 : evalInt env M₀ (.var .tid) = some (t : ℤ) := evalInt_eq_iff.mpr htid
  have h11 := eval_uT11 (M₀ := M₀) htid ht
  have hl := evalInt_shl_w32 (bt := .b) h11 (k := 9) (by decide) (by omega)
  have hr1 := evalInt_shl_w32 (bt := .b) h1 (k := 4) (by decide) (by omega)
  have hr2 := evalInt_and_w32 (bt := .b) hr1 (evalInt_const _ M₀ 496) (by omega) (by decide)
  have hor := evalInt_or_w32 (bt := .b) hl hr2 (by omega) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  have hpow : (t / 32 * 2 ^ 9 ||| t * 2 ^ 4 &&& 496) = 16 * t := sO_tid_offset t ht
  rw [hpow] at hor
  exact hor

private theorem eval_uT27 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (ht : t < 256) :
    evalInt env M₀ uT27 = some ((16 * t + 4096 * 0 + 1152 : ℕ) : ℤ) := by
  have h26 := eval_uT26 (M₀ := M₀) htid ht
  have h := evalInt_add_w32 (bt := .s) h26 (evalInt_const _ M₀ 1152) (by omega) (by omega)
  simpa [uT27] using h

private theorem eval_uT56 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (ht : t < 256) :
    evalInt env M₀ uT56 = some ((16 * t + 4096 * 1 + 1152 : ℕ) : ℤ) := by
  have h26 := eval_uT26 (M₀ := M₀) htid ht
  have h := evalInt_add_w32 (bt := .b) h26 (evalInt_const _ M₀ 5248) (by omega) (by omega)
  have heq : ((16 * t : ℕ) : ℤ) + 5248 = ((16 * t + 4096 * 1 + 1152 : ℕ) : ℤ) := by omega
  rwa [heq] at h

private theorem eval_uT62 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (ht : t < 256) :
    evalInt env M₀ uT62 = some ((16 * t + 4096 * 2 + 1152 : ℕ) : ℤ) := by
  have h26 := eval_uT26 (M₀ := M₀) htid ht
  have h := evalInt_add_w32 (bt := .b) h26 (evalInt_const _ M₀ 9344) (by omega) (by omega)
  have heq : ((16 * t : ℕ) : ℤ) + 9344 = ((16 * t + 4096 * 2 + 1152 : ℕ) : ℤ) := by omega
  rwa [heq] at h

private theorem eval_uT114 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (ht : t < 256) :
    evalInt env M₀ uT114 = some ((16 * t + 4096 * 3 + 1152 : ℕ) : ℤ) := by
  have h26 := eval_uT26 (M₀ := M₀) htid ht
  have h := evalInt_add_w32 (bt := .b) h26 (evalInt_const _ M₀ 13440) (by omega) (by omega)
  have heq : ((16 * t : ℕ) : ℤ) + 13440 = ((16 * t + 4096 * 3 + 1152 : ℕ) : ℤ) := by omega
  rwa [heq] at h

private theorem eval_uT106 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t k : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (hit : env (.iter 0) = some (.int (k : ℤ)))
    (ht : t < 256) (hk : k < 4) :
    evalInt env M₀ uT106 = some ((16 * t + 4096 * k + 1152 : ℕ) : ℤ) := by
  have h26 := eval_uT26 (M₀ := M₀) htid ht
  have hk_ev : evalInt env M₀ (.var (.iter 0)) = some (k : ℤ) := evalInt_eq_iff.mpr hit
  have h75 : evalInt env M₀ uT75 = some (k : ℤ) := by
    have h := evalInt_rem_u32 hk_ev (evalInt_const _ M₀ 4) (by omega) (by omega)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h; exact h
  have hrem2 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) uT75 (.const 4)) = some (k : ℤ) := by
    have h := evalInt_rem_u32 h75 (evalInt_const _ M₀ 4) (by omega) (by omega)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h; exact h
  have hsh := evalInt_shl_w32 (bt := .b) hrem2 (k := 12) (by decide) (by omega)
  have hadd1 := evalInt_add_w32 (bt := .s) h26 hsh (by omega) (by omega)
  have hadd2 := evalInt_add_w32 (bt := .b) hadd1 (evalInt_const _ M₀ 1152) (by omega) (by omega)
  have heq : ((16 * t : ℕ) : ℤ) + ((k * 2 ^ 12 : ℕ) : ℤ) + 1152 = ((16 * t + 4096 * k + 1152 : ℕ) : ℤ) := by
    push_cast; omega
  rwa [heq] at hadd2

/-- Evaluation of all `uT28`-derived scalar terms when `0 ≤ v ≤ 31`. -/
private structure SplitInfo (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (v : ℕ) : Prop where
  hv_le : v ≤ 31
  h28 : evalInt env M₀ uT28 = some (v : ℤ)
  h30 : evalInt env M₀ uT30 = some (((v + 1) % 4 : ℕ) : ℤ)
  h31 : evalInt env M₀ uT31 = some (((v + 1) % 4 : ℕ) : ℤ)
  h32 : evalInt env M₀ uT32 = some 1
  h33 : evalInt env M₀ uT33 = some (if v < 3 then 1 else 0)
  h41 : evalInt env M₀ uT41 = some (if v < 3 then 0 else 1)
  h34 : evalInt env M₀ uT34 = some (if v < 3 then 1 else 0)
  h38 : evalInt env M₀ uT38 = some ((4 * ((v + 1) / 4) : ℕ) : ℤ)
  h54 : evalInt env M₀ uT54 = some (if (v + 1) % 4 = 0 then 0 else 1)

private theorem mkSplitInfo {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : ℕ}
    (hv_le : v ≤ 31) (h28 : evalInt env M₀ uT28 = some (v : ℤ)) :
    SplitInfo env M₀ v := by
  have h29 : evalInt env M₀ uT29 = some ((v + 1 : ℕ) : ℤ) := by
    simpa [uT29, Nat.cast_add] using evalInt_add_w32 (bt := .s) h28 (evalInt_const _ M₀ 1) (by omega) (by omega)
  have h30 : evalInt env M₀ uT30 = some (((v + 1) % 4 : ℕ) : ℤ) := by
    have h := evalInt_and_w32 (bt := .b) h29 (evalInt_const _ M₀ 3) (by omega) (by decide)
    rw [and_3_eq_mod (v + 1) (by omega)] at h; exact h
  have h31 : evalInt env M₀ uT31 = some (((v + 1) % 4 : ℕ) : ℤ) := by
    have hcv := evalInt_cvt_u32_u64 h30 (by omega) (by omega)
    have hsub := evalInt_sub_s64 hcv (evalInt_const _ M₀ 1)
    rw [evalInt_eq_iff] at hsub ⊢
    change (SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) uT30) (.const 1)) (.const 1)).evalVal env M₀ = _
    rw [SymTerm.evalVal]
    simp only [Option.bind_eq_bind]
    rw [hsub]
    simp only [SymTerm.evalVal, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
      Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
    have hmod : (ITy.read ⟨.s, .w64⟩ (((((v + 1) % 4 : ℕ) : ℤ) - 1) % 2 ^ 64) + ITy.read ⟨.s, .w64⟩ 1) % 2 ^ Width.w64.bits =
        (((((v + 1) % 4 : ℕ) : ℤ) - 1) + 1) % 2 ^ Width.w64.bits := by
      rw [Int.add_emod, SymTerm.read_emod ⟨.s, .w64⟩, SymTerm.read_emod ⟨.s, .w64⟩,
          Width.bits, Int.emod_emod, ← Int.add_emod]
    rw [hmod]; simp only [Width.bits, sub_add_cancel]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have h32 : evalInt env M₀ uT32 = some 1 := by
    have hgt := evalInt_setp_u32 (c := .gt) h28 (evalInt_const _ M₀ 2147483646)
    have hgt0 : evalInt env M₀ (SymTerm.app2 (.setp .gt ⟨.u, .w32⟩) uT28 (.const 2147483646)) = some 0 := by
      rw [hgt]; simp [Cmp.eval]; omega
    simpa [uT32] using evalInt_pnot hgt0
  have h33 : evalInt env M₀ uT33 = some (if v < 3 then 1 else 0) := by
    have h := evalInt_setp_u32 (c := .lt) h28 (evalInt_const _ M₀ 3)
    simp only [Cmp.eval] at h
    by_cases hlt : v < 3
    · simp [hlt] at h ⊢; exact h
    · simp [hlt] at h ⊢; exact h
  have h41 : evalInt env M₀ uT41 = some (if v < 3 then 0 else 1) := by
    have h := evalInt_pnot h33
    by_cases hlt : v < 3 <;> simp [hlt] at h ⊢ <;> exact h
  have h34 : evalInt env M₀ uT34 = some (if v < 3 then 1 else 0) := by
    have h := evalInt_pbin_and h32 h33
    by_cases hlt : v < 3 <;> simp [hlt] at h ⊢ <;> exact h
  have h38 : evalInt env M₀ uT38 = some ((4 * ((v + 1) / 4) : ℕ) : ℤ) := by
    have h := evalInt_and_w32 (bt := .b) h29 (evalInt_const _ M₀ 4294967292) (by omega) (by decide)
    rw [and_not3_eq_mul4 (v + 1) (by omega)] at h; exact h
  have h54 : evalInt env M₀ uT54 = some (if (v + 1) % 4 = 0 then 0 else 1) := by
    have heq := evalInt_setp_b32 (c := .eq) h30 (evalInt_const _ M₀ 0)
    have hp := evalInt_pnot heq
    simp only [Cmp.eval, decide_eq_true_eq] at hp
    by_cases hm : (v + 1) % 4 = 0
    · simp only [hm, Nat.cast_zero, ↓reduceIte] at hp ⊢; exact hp
    · have h0 : ¬((((v + 1) % 4 : ℕ) : ℤ) = 0) := by exact_mod_cast hm
      simp only [hm, h0, ↓reduceIte] at hp ⊢; exact hp
  exact ⟨hv_le, h28, h30, h31, h32, h33, h41, h34, h38, h54⟩

private theorem eval_uT39_uT40_uT37_uT42 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : ℕ}
    (si : SplitInfo env M₀ v) (hv3 : 3 ≤ v) :
    evalInt env M₀ uT39 = some (((v + 1) / 4 - 1 : ℕ) : ℤ) ∧
    evalInt env M₀ uT40 = some (((v + 1) / 4 : ℕ) : ℤ) ∧
    evalInt env M₀ uT37 = some 0 ∧
    evalInt env M₀ uT42 = some 1 := by
  have hv_le := si.hv_le
  have hq_pos : 1 ≤ (v + 1) / 4 := by omega
  have hcv := evalInt_cvt_u32_u64 si.h38 (by omega) (by omega)
  have hsub := evalInt_sub_s64 hcv (evalInt_const _ M₀ 4)
  have hsub' : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w64⟩)
      (.app1 (.cvt false .w32 false .w64 .w64) uT38) (.const 4)) =
      some ((4 * ((v + 1) / 4) - 4 : ℤ)) := by
    rw [hsub, Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; rfl
  have h39 : evalInt env M₀ uT39 = some (((v + 1) / 4 - 1 : ℕ) : ℤ) := by
    have hd := evalInt_div_s64 hsub' (evalInt_const _ M₀ 4) (by omega) (by omega)
    have hdiv : (4 * ((v + 1) / 4 : ℤ) - 4) / 4 = (((v + 1) / 4 - 1 : ℕ) : ℤ) := by omega
    rwa [hdiv] at hd
  have h40 : evalInt env M₀ uT40 = some (((v + 1) / 4 : ℕ) : ℤ) := by
    have ha := evalInt_add_w64 (bt := .s) h39 (evalInt_const _ M₀ 1) (by omega) (by omega)
    have heq : (((v + 1) / 4 - 1 : ℕ) : ℤ) + 1 = (((v + 1) / 4 : ℕ) : ℤ) := by omega
    rwa [heq] at ha
  have h34_0 : evalInt env M₀ uT34 = some 0 := by
    have h := si.h34
    have hnl : ¬(v < 3) := by omega
    simp [hnl] at h; exact h
  have h35 : evalInt env M₀ uT35 = some 0 := by
    simpa [uT35] using evalInt_selp h34_0 si.h31 (evalInt_const _ M₀ 0)
  have h36 : evalInt env M₀ uT36 = some 0 := by
    simpa [uT36, ZBin.evalInt, ZTy.holds] using evalInt_zbin (op := .sub) (evalInt_const _ M₀ 0) h35
  have h37 : evalInt env M₀ uT37 = some 0 := by
    have hle := evalInt_zcmp (c := .le) h36 (evalInt_const _ M₀ 0)
    have hadd := evalInt_zbin (op := .add) h36 (evalInt_const _ M₀ 3)
    have hdiv := evalInt_zbin (op := .ediv) hadd (evalInt_const _ M₀ 4)
    have hsel := evalInt_selp hle (evalInt_const _ M₀ 0) hdiv
    simpa [uT37, Cmp.eval] using hsel
  have h41_1 : evalInt env M₀ uT41 = some 1 := by
    have h := si.h41
    have hnl : ¬(v < 3) := by omega
    simp [hnl] at h; exact h
  have h42 : evalInt env M₀ uT42 = some 1 := by
    have hlt := evalInt_zcmp (c := .lt) h37 h40
    have hlt1 : evalInt env M₀ (.app2 (.zcmp .lt) uT37 uT40) = some 1 := by
      rw [hlt]; simp [Cmp.eval]; omega
    have ha1 := evalInt_pbin_and hlt1 si.h32
    have ha2 := evalInt_pbin_and ha1 h41_1
    simpa [uT42] using ha2
  exact ⟨h39, h40, h37, h42⟩

private theorem uT32_implies_le31 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : ℤ}
    (hv : evalInt env M₀ uT28 = some v)
    (hv_rng : v = 4294967295 ∨ (0 ≤ v ∧ v < 32))
    (h32 : HoldsIn env M₀ uT32) :
    0 ≤ v ∧ v ≤ 31 := by
  have hgt := evalInt_setp_u32 (c := .gt) hv (evalInt_const _ M₀ 2147483646)
  have hgt0 := holdsIn_pnot_eq_zero h32 hgt
  simp only [Cmp.eval, decide_eq_true_eq] at hgt0
  rcases hv_rng with rfl | ⟨h0, h32'⟩
  · simp at hgt0
  · omega

/-! ### 3.6 Upper Bound `< 1024` for Epoch-2 `sLSE` Read Addresses (`id ∈ {9, 12, 15, 18, 21, 24}`) -/

private theorem eval_swiz_lt_1024 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {x : SymTerm} {w : ℕ}
    (hx : evalInt env M₀ x = some (w : ℤ)) (hw : w < 256) :
    ∃ a : ℕ, a < 1024 ∧
      evalInt env M₀ (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 })
        (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 })
          (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 })
            (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) x (SymTerm.const 5))
            (SymTerm.const 31)) x)
        (SymTerm.const 2)) = some (a : ℤ) := by
  have hshr := evalInt_shr_u32 hx (by omega) (k := 5) (by decide)
  have hand := evalInt_and_w32 (bt := .b) hshr (evalInt_const _ M₀ 31)
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) (by decide)
  have hxor := evalInt_xor_w32 (bt := .b) hand hx
    (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by omega)
  have hlt := swiz_lt_1024 w hw
  have hsh := evalInt_shl_w32 (bt := .b) hxor (k := 2) (by decide) (Nat.lt_trans hlt (by decide))
  exact ⟨(((w / 32) &&& 31) ^^^ w) * 4, hlt, hsh⟩

private theorem eval_uT72_lt_1024 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t k : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (hit : env (.iter 0) = some (.int (k : ℤ)))
    (ht : t < 256) (hk : k < 4) :
    ∃ a : ℕ, a < 1024 ∧ evalInt env M₀ uT72 = some (a : ℤ) := by
  have h11 := eval_uT11 (M₀ := M₀) htid ht
  have hk_ev : evalInt env M₀ (.var (.iter 0)) = some (k : ℤ) := evalInt_eq_iff.mpr hit
  have h70 : evalInt env M₀ uT70 = some (k : ℤ) := by
    have h := evalInt_rem_u32 hk_ev (evalInt_const _ M₀ 8) (by omega) (by omega)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h; exact h
  have hrem2 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) uT70 (.const 8)) = some (k : ℤ) := by
    have h := evalInt_rem_u32 h70 (evalInt_const _ M₀ 8) (by omega) (by omega)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h; exact h
  have hsh3 := evalInt_shl_w32 (bt := .b) hrem2 (k := 3) (by decide) (by omega)
  have hor := evalInt_or_w32 (bt := .b) hsh3 h11 (by omega) (by omega)
  rw [show k * 2 ^ 3 = k * 8 by rfl, or_8_lt k (t / 32) (by omega) (by omega)] at hor
  have hdiv : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.iter 0)) (.const 8)) = some (0 : ℤ) := by
    have h := evalInt_div_u64 hk_ev (evalInt_const _ M₀ 8) (by omega) (by omega)
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)] at h; exact h
  have hsh6 := evalInt_shl_w32 (bt := .b) (za := 0) hdiv (k := 6) (by decide) (by decide)
  have h71 : evalInt env M₀ uT71 = some ((k * 8 + t / 32 : ℕ) : ℤ) := by
    simpa [uT71] using evalInt_add_w32 (bt := .s) hor hsh6 (by omega) (by omega)
  exact eval_swiz_lt_1024 h71 (by omega)

private theorem eval_main_lse_lt_1024 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t k : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (hit : env (.iter 0) = some (.int (k : ℤ)))
    (ht : t < 256) (hk : k < 8) :
    (∃ a : ℕ, a < 1024 ∧ evalInt env M₀ uT112 = some (a : ℤ)) ∧
    (∃ a : ℕ, a < 1024 ∧ evalInt env M₀ uT132 = some (a : ℤ)) ∧
    (∃ a : ℕ, a < 1024 ∧ evalInt env M₀ uT149 = some (a : ℤ)) ∧
    (∃ a : ℕ, a < 1024 ∧ evalInt env M₀ uT161 = some (a : ℤ)) := by
  have h11 := eval_uT11 (M₀ := M₀) htid ht
  have hk_ev : evalInt env M₀ (.var (.iter 0)) = some (k : ℤ) := evalInt_eq_iff.mpr hit
  have hm32 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w32⟩) (.var (.iter 0)) (.const 4)) = some ((k * 4 : ℕ) : ℤ) := by
    simpa using evalInt_mulLo_w32 (bt := .u) hk_ev (evalInt_const _ M₀ 4) (by omega) (by omega)
  have h108 : evalInt env M₀ uT108 = some (((k * 4) % 8 : ℕ) : ℤ) := by
    simpa [uT108, Int.natCast_emod] using evalInt_rem_u32 hm32 (evalInt_const _ M₀ 8) (by omega) (by omega)
  have h109 : evalInt env M₀ uT109 = some ((k * 4 : ℕ) : ℤ) := by
    simpa [uT109] using evalInt_mulLo_u64 hk_ev (evalInt_const _ M₀ 4) (by omega) (by omega)
  have h110 : evalInt env M₀ uT110 = some (((k * 4) / 8 : ℕ) : ℤ) := by
    simpa [uT110, Int.natCast_ediv] using evalInt_div_u64 h109 (evalInt_const _ M₀ 8) (by omega) (by omega)
  set r0 := (k * 4) % 8
  set q0 := (k * 4) / 8
  have hr0_vals : r0 = 0 ∨ r0 = 4 := by omega
  have hq0_lt : q0 < 4 := by omega
  have h111 : evalInt env M₀ uT111 = some ((r0 * 8 + t / 32 + q0 * 64 : ℕ) : ℤ) := by
    have hsh3 := evalInt_shl_w32 (bt := .b) h108 (k := 3) (by decide) (by omega)
    have hor := evalInt_or_w32 (bt := .b) hsh3 h11 (by omega) (by omega)
    rw [show r0 * 2 ^ 3 = r0 * 8 by rfl, or_8_lt r0 (t / 32) (by omega) (by omega)] at hor
    have hsh6 := evalInt_shl_w32 (bt := .b) h110 (k := 6) (by decide) (by omega)
    simpa [uT111] using evalInt_add_w32 (bt := .s) hor hsh6 (by omega) (by omega)
  have h127 : evalInt env M₀ uT127 = some ((r0 + 1 : ℕ) : ℤ) := by
    simpa [uT127, Nat.cast_add] using evalInt_add_w32 (bt := .s) h108 (evalInt_const _ M₀ 1) (by omega) (by omega)
  have h128 : evalInt env M₀ uT128 = some 0 := by
    have h := evalInt_setp_b32 (c := .eq) h127 (evalInt_const _ M₀ 8)
    unfold uT128; rw [h]; simp [Cmp.eval]; omega
  have h129 : evalInt env M₀ uT129 = some ((r0 + 1 : ℕ) : ℤ) := by
    simpa [uT129] using evalInt_selp h128 (evalInt_const _ M₀ 0) h127
  have h130 : evalInt env M₀ uT130 = some ((q0 : ℕ) : ℤ) := by
    have hsel := evalInt_selp h128 (evalInt_const _ M₀ 1) (evalInt_const _ M₀ 0)
    simpa [uT130] using evalInt_add_w32 (bt := .s) h110 hsel (by omega) (by omega)
  have h131 : evalInt env M₀ uT131 = some (((r0 + 1) * 8 + t / 32 + q0 * 64 : ℕ) : ℤ) := by
    have hsh3 := evalInt_shl_w32 (bt := .b) h129 (k := 3) (by decide) (by omega)
    have hor := evalInt_or_w32 (bt := .b) hsh3 h11 (by omega) (by omega)
    rw [show (r0 + 1) * 2 ^ 3 = (r0 + 1) * 8 by rfl, or_8_lt (r0 + 1) (t / 32) (by omega) (by omega)] at hor
    have hsh6 := evalInt_shl_w32 (bt := .b) h130 (k := 6) (by decide) (by omega)
    simpa [uT131] using evalInt_add_w32 (bt := .s) hor hsh6 (by omega) (by omega)
  have h144 : evalInt env M₀ uT144 = some ((r0 + 2 : ℕ) : ℤ) := by
    have h := evalInt_add_w32 (bt := .s) h129 (evalInt_const _ M₀ 1) (by omega) (by omega)
    have : ((r0 + 1 : ℕ) : ℤ) + 1 = ((r0 + 2 : ℕ) : ℤ) := by omega
    rwa [this] at h
  have h145 : evalInt env M₀ uT145 = some 0 := by
    have h := evalInt_setp_b32 (c := .eq) h144 (evalInt_const _ M₀ 8)
    unfold uT145; rw [h]; simp [Cmp.eval]; omega
  have h146 : evalInt env M₀ uT146 = some ((r0 + 2 : ℕ) : ℤ) := by
    simpa [uT146] using evalInt_selp h145 (evalInt_const _ M₀ 0) h144
  have h147 : evalInt env M₀ uT147 = some ((q0 : ℕ) : ℤ) := by
    have hsel := evalInt_selp h145 (evalInt_const _ M₀ 1) (evalInt_const _ M₀ 0)
    simpa [uT147] using evalInt_add_w32 (bt := .s) h130 hsel (by omega) (by omega)
  have h148 : evalInt env M₀ uT148 = some (((r0 + 2) * 8 + t / 32 + q0 * 64 : ℕ) : ℤ) := by
    have hsh3 := evalInt_shl_w32 (bt := .b) h146 (k := 3) (by decide) (by omega)
    have hor := evalInt_or_w32 (bt := .b) hsh3 h11 (by omega) (by omega)
    rw [show (r0 + 2) * 2 ^ 3 = (r0 + 2) * 8 by rfl, or_8_lt (r0 + 2) (t / 32) (by omega) (by omega)] at hor
    have hsh6 := evalInt_shl_w32 (bt := .b) h147 (k := 6) (by decide) (by omega)
    simpa [uT148] using evalInt_add_w32 (bt := .s) hor hsh6 (by omega) (by omega)
  have h158 : evalInt env M₀ uT158 = some ((r0 + 3 : ℕ) : ℤ) := by
    have h := evalInt_add_w32 (bt := .s) h146 (evalInt_const _ M₀ 1) (by omega) (by omega)
    have : ((r0 + 2 : ℕ) : ℤ) + 1 = ((r0 + 3 : ℕ) : ℤ) := by omega
    rwa [this] at h
  have h159 : evalInt env M₀ uT159 = some 0 := by
    have h := evalInt_setp_b32 (c := .eq) h158 (evalInt_const _ M₀ 8)
    unfold uT159; rw [h]; simp [Cmp.eval]; omega
  have h160 : evalInt env M₀ uT160 = some (((r0 + 3) * 8 + t / 32 + q0 * 64 : ℕ) : ℤ) := by
    have hsel1 := evalInt_selp h159 (evalInt_const _ M₀ 0) h158
    have hsel2 := evalInt_selp h159 (evalInt_const _ M₀ 1) (evalInt_const _ M₀ 0)
    have hsh3 := evalInt_shl_w32 (bt := .b) (za := r0 + 3) (by simpa using hsel1) (k := 3) (by decide) (by omega)
    have hor := evalInt_or_w32 (bt := .b) hsh3 h11 (by omega) (by omega)
    rw [show (r0 + 3) * 2 ^ 3 = (r0 + 3) * 8 by rfl, or_8_lt (r0 + 3) (t / 32) (by omega) (by omega)] at hor
    have haddq := evalInt_add_w32 (bt := .s) h147 (by simpa using hsel2) (by omega) (by omega)
    have hsh6 := evalInt_shl_w32 (bt := .b) (za := q0) (by simpa using haddq) (k := 6) (by decide) (by omega)
    simpa [uT160] using evalInt_add_w32 (bt := .s) hor hsh6 (by omega) (by omega)
  exact ⟨eval_swiz_lt_1024 h111 (by omega),
         eval_swiz_lt_1024 h131 (by omega),
         eval_swiz_lt_1024 h148 (by omega),
         eval_swiz_lt_1024 h160 (by omega)⟩

private theorem eval_uT174_lt_1024 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t v k : ℕ}
    (htid : env .tid = some (.int (t : ℤ))) (hit : env (.iter 0) = some (.int (k : ℤ)))
    (ht : t < 256) (si : SplitInfo env M₀ v) (hv3 : 3 ≤ v) (hmod : (v + 1) % 4 ≠ 0)
    (hk : k < (v + 1) % 4) :
    ∃ a : ℕ, a < 1024 ∧ evalInt env M₀ uT174 = some (a : ℤ) := by
  have h11 := eval_uT11 (M₀ := M₀) htid ht
  have hk_ev : evalInt env M₀ (.var (.iter 0)) = some (k : ℤ) := evalInt_eq_iff.mpr hit
  have h40 := (eval_uT39_uT40_uT37_uT42 si hv3).2.1
  set q := (v + 1) / 4
  have hq_le : q ≤ 7 := by have := si.hv_le; omega
  have hm32 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w32⟩) uT40 (.const 4)) = some ((q * 4 : ℕ) : ℤ) := by
    simpa using evalInt_mulLo_w32 (bt := .u) h40 (evalInt_const _ M₀ 4) (by omega) (by omega)
  have h170 : evalInt env M₀ uT170 = some (((q * 4) % 8 : ℕ) : ℤ) := by
    simpa [uT170, Int.natCast_emod] using evalInt_rem_u32 hm32 (evalInt_const _ M₀ 8) (by omega) (by omega)
  have h171 : evalInt env M₀ uT171 = some ((q * 4 : ℕ) : ℤ) := by
    simpa [uT171] using evalInt_mulLo_u64 h40 (evalInt_const _ M₀ 4) (by omega) (by omega)
  have h70 : evalInt env M₀ uT70 = some (k : ℤ) := by
    have h := evalInt_rem_u32 hk_ev (evalInt_const _ M₀ 8) (by omega) (by omega)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h; exact h
  set r0 := (q * 4) % 8
  set q0 := (q * 4) / 8
  have hr0_vals : r0 = 0 ∨ r0 = 4 := by omega
  have hq0_lt : q0 < 4 := by omega
  have hsum_lt : r0 + k < 8 := by omega
  have hdiv1 := evalInt_div_u64 h171 (evalInt_const _ M₀ 8) (by omega) (by omega)
  have hdiv1' : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) uT171 (.const 8)) = some ((q0 : ℕ) : ℤ) := by
    simpa [q0, Int.natCast_ediv] using hdiv1
  have hadd64 : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) uT170 (.var (.iter 0))) = some ((r0 + k : ℕ) : ℤ) := by
    simpa [Nat.cast_add] using evalInt_add_w64 (bt := .u) h170 hk_ev (by omega) (by omega)
  have hdiv2 : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) uT170 (.var (.iter 0))) (.const 8)) = some (0 : ℤ) := by
    have h := evalInt_div_u64 hadd64 (evalInt_const _ M₀ 8) (by omega) (by omega)
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)] at h; exact h
  have haddq := evalInt_add_w32 (bt := .s) hdiv1' hdiv2 (by omega) (by omega)
  have h172 : evalInt env M₀ uT172 = some ((q0 * 64 : ℕ) : ℤ) := by
    simpa [uT172] using evalInt_shl_w32 (bt := .b) (za := q0) (by simpa using haddq) (k := 6) (by decide) (by omega)
  have hadd32 : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w32⟩) uT170 uT70) = some ((r0 + k : ℕ) : ℤ) := by
    simpa [Nat.cast_add] using evalInt_add_w32 (bt := .u) h170 h70 (by omega) (by omega)
  have hrem8 : evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.u, .w32⟩) uT170 uT70) (.const 8)) = some ((r0 + k : ℕ) : ℤ) := by
    have h := evalInt_rem_u32 hadd32 (evalInt_const _ M₀ 8) (by omega) (by omega)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h; exact h
  have hsh3 := evalInt_shl_w32 (bt := .b) hrem8 (k := 3) (by decide) (by omega)
  have hor := evalInt_or_w32 (bt := .b) hsh3 h11 (by omega) (by omega)
  rw [show (r0 + k) * 2 ^ 3 = (r0 + k) * 8 by rfl, or_8_lt (r0 + k) (t / 32) (by omega) (by omega)] at hor
  have h173 : evalInt env M₀ uT173 = some (((r0 + k) * 8 + t / 32 + q0 * 64 : ℕ) : ℤ) := by
    simpa [uT173] using evalInt_add_w32 (bt := .s) hor h172 (by omega) (by omega)
  exact eval_swiz_lt_1024 h173 (by omega)

/-! ### 3.7 Guard Decoders & Dead-Site Proofs (`id = 10, 25`) -/

private theorem validIters_nil {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {iters : List (Nat × Nat)}
    (h : DrfSummary.ValidIters env M₀ [] iters) : iters = [] := by
  have hm := h.1; cases iters with | nil => rfl | cons _ _ => simp at hm

private theorem validIters_single {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {trips : SymTerm}
    {iters : List (Nat × Nat)} (h : DrfSummary.ValidIters env M₀ [(0, trips)] iters) :
    ∃ k n, iters = [(0, k)] ∧ evalInt (iterListEnv env [(0, k)]) M₀ trips = some n ∧ (k : ℤ) < n := by
  rcases h with ⟨hm, hb⟩
  cases iters with
  | nil => simp at hm
  | cons p rest =>
    cases rest with
    | cons _ _ => simp at hm
    | nil =>
      rcases p with ⟨d, k⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
      subst hm
      obtain ⟨n, hn, hlt⟩ := hb 0 trips k (List.Mem.head _) (List.Mem.head _)
      exact ⟨k, n, rfl, hn, hlt⟩

private theorem evalInt_uT28_access (cuts : CutVal) (L : Launch ℝ) (cid : Dim3) (M₀ : Mem ℝ)
    (t p : Nat) (iters : List (Nat × Nat)) {v : ℤ}
    (hv : evalInt (cutThreadEnv cuts L cid t) M₀ uT28 = some v) :
    evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ uT28 = some v ∧
    evalInt (accessValEnv cuts L cid t p iters) M₀ uT28 = some v := by
  have h1 : uT28.evalVal (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ =
      uT28.evalVal (cutThreadEnv cuts L cid t) M₀ :=
    evalVal_iter_eq_thread cuts L cid M₀ t iters (by decide) (by decide)
  have h2 : uT28.evalVal (accessValEnv cuts L cid t p iters) M₀ =
      uT28.evalVal (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ :=
    evalVal_access_eq_iter cuts L cid M₀ t p iters (by decide) (by decide)
  simp only [evalInt_eq_iff] at hv ⊢
  exact ⟨by rwa [h1], by rw [h2, h1]; exact hv⟩

private theorem decode_uT34 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : ℤ}
    (hv_rng : v = 4294967295 ∨ (0 ≤ v ∧ v < 32))
    (hv : evalInt env M₀ uT28 = some v) (h34 : HoldsIn env M₀ uT34) :
    0 ≤ v ∧ v < 3 := by
  have ⟨h32, h33⟩ := holdsIn_and_iff.mp h34
  have hv_le := uT32_implies_le31 hv hv_rng h32
  set vn := v.toNat
  have hvn_eq : (vn : ℤ) = v := Int.toNat_of_nonneg hv_le.1
  have si := mkSplitInfo (v := vn) (by omega) (by rwa [hvn_eq])
  have h1 := holdsIn_iff_evalInt.mp h33
  rw [si.h33] at h1; simp only [Option.some.injEq] at h1
  split_ifs at h1 with hc <;> omega

private theorem decode_uT107 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : ℤ}
    (hv_rng : v = 4294967295 ∨ (0 ≤ v ∧ v < 32))
    (hv : evalInt env M₀ uT28 = some v) (h107 : HoldsIn env M₀ uT107) :
    3 ≤ v ∧ v ≤ 31 := by
  have ⟨h32, h41⟩ := holdsIn_and_iff.mp h107
  have hv_le := uT32_implies_le31 hv hv_rng h32
  set vn := v.toNat
  have hvn_eq : (vn : ℤ) = v := Int.toNat_of_nonneg hv_le.1
  have si := mkSplitInfo (v := vn) (by omega) (by rwa [hvn_eq])
  have h1 := holdsIn_iff_evalInt.mp h41
  rw [si.h41] at h1; simp only [Option.some.injEq] at h1
  split_ifs at h1 with hc <;> omega

private theorem decode_uT169 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : ℤ}
    (hv_rng : v = 4294967295 ∨ (0 ≤ v ∧ v < 32))
    (hv : evalInt env M₀ uT28 = some v) (h169 : HoldsIn env M₀ uT169) :
    3 ≤ v ∧ v ≤ 31 ∧ (v.toNat + 1) % 4 ≠ 0 := by
  have ⟨h107, h54⟩ := holdsIn_and_iff.mp h169
  have hb := decode_uT107 hv_rng hv h107
  set vn := v.toNat
  have hvn_eq : (vn : ℤ) = v := Int.toNat_of_nonneg (by omega)
  have si := mkSplitInfo (v := vn) (by omega) (by rwa [hvn_eq])
  have h1 := holdsIn_iff_evalInt.mp h54
  rw [si.h54] at h1; simp only [Option.some.injEq] at h1
  split_ifs at h1 with hc <;> omega

private theorem dead_id10 {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {t p : Nat} {iters : List (Nat × Nat)} {v : ℤ}
    (hv_rng : v = 4294967295 ∨ (0 ≤ v ∧ v < 32))
    (hv : evalInt (cutThreadEnv cuts L cid t) M₀ uT28 = some v)
    (hocc : summary.ActiveSharedOcc L cid M₀ cuts (summary.sharedAccesses[10]'(by decide)) t p iters) :
    False := by
  have ⟨h34, hrest⟩ := holdsIn_and_iff.mp hocc.2.2.2
  have ⟨hng, _⟩ := holdsIn_and_iff.mp hrest
  have hv_a := (evalInt_uT28_access cuts L cid M₀ t p iters hv).2
  have hv3 := decode_uT34 hv_rng hv_a h34
  obtain ⟨k, n, rfl, hn, hk_lt⟩ := validIters_single hocc.2.2.1
  set vn := v.toNat
  have hvn_eq : (vn : ℤ) = v := Int.toNat_of_nonneg hv3.1
  have si_i := mkSplitInfo (v := vn) (by omega) (by rw [hvn_eq]; exact (evalInt_uT28_access cuts L cid M₀ t p [(0, k)] hv).1)
  change evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT31 = some n at hn
  rw [si_i.h31] at hn; simp only [Option.some.injEq] at hn; subst hn
  have si := mkSplitInfo (v := vn) (by omega) (by rw [hvn_eq]; exact (evalInt_uT28_access cuts L cid M₀ t p [(0, k)] hv).2)
  have hit : accessValEnv cuts L cid t p [(0, k)] (.iter 0) = some (.int (k : ℤ)) := rfl
  have h73 : evalInt (accessValEnv cuts L cid t p [(0, k)]) M₀ uT73 = some (k : ℤ) := by
    simpa [uT73] using evalInt_mulLo_w32 (bt := .s) (evalInt_var hit) (evalInt_const _ M₀ 1) (by omega) (by omega)
  have hadd := evalInt_add_w32 (bt := .s) h73 (evalInt_const _ M₀ 3) (by omega) (by omega)
  have hgt := evalInt_setp_s32 (c := .gt) hadd si.h28 (by omega) (by omega)
  change HoldsIn (accessValEnv cuts L cid t p [(0, k)]) M₀
      (.app1 .pnot (.app2 (.setp .gt ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) uT73 (.const 3)) uT28)) at hng
  have hgt0 := holdsIn_pnot_eq_zero hng hgt
  simp only [Cmp.eval, decide_eq_true_eq] at hgt0
  split_ifs at hgt0 with hc <;> omega

private theorem dead_id25 {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {t p : Nat} {iters : List (Nat × Nat)} {v : ℤ}
    (hv_rng : v = 4294967295 ∨ (0 ≤ v ∧ v < 32))
    (hv : evalInt (cutThreadEnv cuts L cid t) M₀ uT28 = some v)
    (hocc : summary.ActiveSharedOcc L cid M₀ cuts (summary.sharedAccesses[25]'(by decide)) t p iters) :
    False := by
  have ⟨h169, hrest⟩ := holdsIn_and_iff.mp hocc.2.2.2
  have ⟨hng, _⟩ := holdsIn_and_iff.mp hrest
  have hv_a := (evalInt_uT28_access cuts L cid M₀ t p iters hv).2
  have hv169 := decode_uT169 hv_rng hv_a h169
  obtain ⟨k, n, rfl, hn, hk_lt⟩ := validIters_single hocc.2.2.1
  set vn := v.toNat
  have hvn_eq : (vn : ℤ) = v := Int.toNat_of_nonneg (by omega)
  have si_i := mkSplitInfo (v := vn) (by omega) (by rw [hvn_eq]; exact (evalInt_uT28_access cuts L cid M₀ t p [(0, k)] hv).1)
  change evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT31 = some n at hn
  rw [si_i.h31] at hn; simp only [Option.some.injEq] at hn; subst hn
  have si := mkSplitInfo (v := vn) (by omega) (by rw [hvn_eq]; exact (evalInt_uT28_access cuts L cid M₀ t p [(0, k)] hv).2)
  have hit : accessValEnv cuts L cid t p [(0, k)] (.iter 0) = some (.int (k : ℤ)) := rfl
  have h73 : evalInt (accessValEnv cuts L cid t p [(0, k)]) M₀ uT73 = some (k : ℤ) := by
    simpa [uT73] using evalInt_mulLo_w32 (bt := .s) (evalInt_var hit) (evalInt_const _ M₀ 1) (by omega) (by omega)
  have hadd1 := evalInt_add_w32 (bt := .s) si.h38 h73 (by omega) (by omega)
  have hadd2 := evalInt_add_w32 (bt := .s) hadd1 (evalInt_const _ M₀ 3) (by omega) (by omega)
  have hgt := evalInt_setp_s32 (c := .gt) hadd2 si.h28 (by omega) (by omega)
  change HoldsIn (accessValEnv cuts L cid t p [(0, k)]) M₀
      (.app1 .pnot (.app2 (.setp .gt ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) uT38 uT73) (.const 3)) uT28)) at hng
  have hgt0 := holdsIn_pnot_eq_zero hng hgt
  simp only [Cmp.eval, decide_eq_true_eq] at hgt0
  split_ifs at hgt0 with hc <;> omega

/-! ### 3.8 Per-Thread `ThreadEndOrdered` Helpers for Same-Thread `sO` Pairs -/

private theorem epochOrdered_of_te_left {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {a₁ a₂ : SharedAccessSummary} {t : Nat} {it₁ it₂ : List (Nat × Nat)}
    (h : DrfSummary.ThreadEndOrdered cuts L cid M₀ a₁ t it₁ a₂ t it₂) :
    DrfSummary.EpochOrderedInCta cuts L cid M₀ a₁ t it₁ a₂ t it₂ :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

private theorem epochOrdered_of_te_right {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {a₁ a₂ : SharedAccessSummary} {t : Nat} {it₁ it₂ : List (Nat × Nat)}
    (h : DrfSummary.ThreadEndOrdered cuts L cid M₀ a₂ t it₂ a₁ t it₁) :
    DrfSummary.EpochOrderedInCta cuts L cid M₀ a₁ t it₁ a₂ t it₂ :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

private theorem sync_loop_te_ordered {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {a₁ a₂ : SharedAccessSummary} {t k₁ k₂ o₁ c₁ o₂ c₂ : Nat}
    (has1 : a₁.async = false) (has2 : a₂.async = false) (hg : a₁.group = a₂.group)
    (hte : { path := [603980305, o₁, c₁], iters := [.var (.iter 0)], cond := .const 1 } ∈ a₁.epoch.threadEnds)
    (hip : a₂.epoch.issuePath = [603980305, o₂, c₂])
    (hord : k₁ < k₂ ∨ (k₁ = k₂ ∧ o₁ < o₂)) :
    DrfSummary.ThreadEndOrdered cuts L cid M₀ a₁ t [(0, k₁)] a₂ t [(0, k₂)] := by
  refine ⟨has1, has2, hg, rfl, by rw [hip]; rfl, _, hte, rfl, [(k₁ : ℤ)], rfl, ?_⟩
  rw [hip]
  simp only [DrfSummary.programPathBefore, List.map_cons, List.map_nil, ne_eq, not_true_eq_false,
    ↓reduceIte, List.isEmpty_cons, Bool.not_false, and_self]
  rcases hord with hlt | ⟨rfl, ho⟩
  · exact Or.inl (by omega)
  · right; refine ⟨rfl, ?_⟩
    have hne : o₁ ≠ o₂ := by omega
    simp [hne, ho]

private theorem prologue_before_branchA {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {t s vn : Nat} {a₁ : SharedAccessSummary}
    (has1 : a₁.async = false) (hg1 : a₁.group = 0)
    (hgd1 : HoldsIn (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ a₁.guard)
    (hte : { path := [603980197, 464, 231], iters := [.const (s : ℤ)],
             cond := .app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and)
               (.app2 (.zcmp .lt) (.const (s : ℤ)) uT31) uT32) uT33) a₁.guard } ∈ a₁.epoch.threadEnds)
    (si : SplitInfo (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ vn)
    (hv_lt3 : vn < 3) (hs_lt : s < (vn + 1) % 4) :
    DrfSummary.ThreadEndOrdered cuts L cid M₀ a₁ t [] (summary.sharedAccesses[11]'(by decide)) t [(0, s)] := by
  refine ⟨has1, rfl, hg1, rfl, by decide, _, hte, ?_, [(s : ℤ)], rfl, ?_⟩
  · have hlt : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ (.app2 (.zcmp .lt) (.const (s : ℤ)) uT31) = some 1 := by
      have h := evalInt_zcmp (c := .lt) (evalInt_const _ M₀ (s : ℤ)) si.h31
      rw [h]; simp [Cmp.eval]; omega
    have h33_1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ uT33 = some 1 := by
      have := si.h33; simp [hv_lt3] at this; exact this
    exact holdsIn_and_iff.mpr ⟨holdsIn_and_iff.mpr ⟨holdsIn_and_iff.mpr
      ⟨holdsIn_iff_evalInt.mpr hlt, holdsIn_iff_evalInt.mpr si.h32⟩,
      holdsIn_iff_evalInt.mpr h33_1⟩, hgd1⟩
  · change DrfSummary.programPathBefore [603980197, 464, 231] [(s : ℤ)] [603980197, 474, 236] [(s : ℤ)]
    simp only [DrfSummary.programPathBefore, ne_eq, not_true_eq_false, ↓reduceIte,
      List.isEmpty_cons, Bool.not_false, and_self]
    right; exact ⟨by simp, by decide⟩

private theorem prologue_before_main {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {t k₂ oW cW o2 c2 vn : Nat} {a₁ a₂ : SharedAccessSummary}
    (has1 : a₁.async = false) (has2 : a₂.async = false) (hg1 : a₁.group = a₂.group)
    (hgd1 : HoldsIn (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ a₁.guard)
    (hte : { path := [603980305, oW, cW], iters := [uT37],
             cond := .app2 (.pbin .and) uT42 a₁.guard } ∈ a₁.epoch.threadEnds)
    (hip2 : a₂.epoch.issuePath = [603980305, o2, c2])
    (ho : oW < o2)
    (si : SplitInfo (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ vn) (hv3 : 3 ≤ vn) :
    DrfSummary.ThreadEndOrdered cuts L cid M₀ a₁ t [] a₂ t [(0, k₂)] := by
  have hm := eval_uT39_uT40_uT37_uT42 si hv3
  refine ⟨has1, has2, hg1, rfl, by rw [hip2]; rfl, _, hte, ?_, [0], ?_, ?_⟩
  · exact holdsIn_and_iff.mpr ⟨holdsIn_iff_evalInt.mpr hm.2.2.2, hgd1⟩
  · simp [hm.2.2.1]
  · rw [hip2]
    simp only [DrfSummary.programPathBefore, List.map_cons, List.map_nil, ne_eq, not_true_eq_false,
      ↓reduceIte, List.isEmpty_cons, Bool.not_false, and_self]
    rcases Nat.eq_zero_or_pos k₂ with rfl | hpos
    · right; refine ⟨rfl, ?_⟩
      have hne : oW ≠ o2 := by omega
      simp [hne, ho]
    · left; omega

private theorem prologue_before_epilogue {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {t k₂ oW cW vn : Nat} {a₁ : SharedAccessSummary}
    (has1 : a₁.async = false) (hg1 : a₁.group = 0)
    (hgd1 : HoldsIn (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ a₁.guard)
    (hte : { path := [603980305, oW, cW], iters := [uT37],
             cond := .app2 (.pbin .and) uT42 a₁.guard } ∈ a₁.epoch.threadEnds)
    (si : SplitInfo (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ vn) (hv3 : 3 ≤ vn) :
    DrfSummary.ThreadEndOrdered cuts L cid M₀ a₁ t [] (summary.sharedAccesses[26]'(by decide)) t [(0, k₂)] := by
  have hm := eval_uT39_uT40_uT37_uT42 si hv3
  refine ⟨has1, rfl, hg1, rfl, by decide, _, hte, ?_, [0], ?_, ?_⟩
  · exact holdsIn_and_iff.mpr ⟨holdsIn_iff_evalInt.mpr hm.2.2.2, hgd1⟩
  · simp [hm.2.2.1]
  · change DrfSummary.programPathBefore [603980305, oW, cW] [0] [603980603, 880, 439] [(k₂ : ℤ)]
    simp only [DrfSummary.programPathBefore]; split_ifs <;> omega

private theorem main_cp_before_main {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {t k₁ k₂ oW cW o2 c2 vn : Nat} {a₁ a₂ : SharedAccessSummary}
    (has1 : a₁.async = false) (has2 : a₂.async = false) (hg1 : a₁.group = a₂.group)
    (hte : { path := [603980305, oW, cW], iters := [uT136], cond := uT137 } ∈ a₁.epoch.threadEnds)
    (hip2 : a₂.epoch.issuePath = [603980305, o2, c2])
    (ho : oW < o2)
    (si : SplitInfo (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ vn) (hv3 : 3 ≤ vn)
    (hk_lt : k₁ < k₂) (hk2_bnd : k₂ < (vn + 1) / 4) :
    DrfSummary.ThreadEndOrdered cuts L cid M₀ a₁ t [(0, k₁)] a₂ t [(0, k₂)] := by
  have hm := eval_uT39_uT40_uT37_uT42 si hv3
  have hit : iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)] (.iter 0) = some (.int (k₁ : ℤ)) := rfl
  have h84 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ uT84 = some ((k₁ + 1 : ℕ) : ℤ) := by
    simpa [uT84, ZBin.evalInt, ZTy.holds, Nat.cast_add] using
      evalInt_zbin (op := .add) (evalInt_var hit) (evalInt_const _ M₀ 1)
  have h136 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ uT136 = some ((k₁ + 1 : ℕ) : ℤ) := by
    have h := evalInt_zbin (op := .max) (evalInt_const _ M₀ 0) h84
    simp only [ZBin.evalInt, ZTy.holds, max_eq_right (by omega : (0 : ℤ) ≤ ((k₁ + 1 : ℕ) : ℤ))] at h
    exact h
  have h41_1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ uT41 = some 1 := by
    have h := si.h41
    have hnl : ¬(vn < 3) := by omega
    simp [hnl] at h; exact h
  have h137 : HoldsIn (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ uT137 := by
    have hlt := evalInt_zcmp (c := .lt) h136 hm.2.1
    have hlt1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ (.app2 (.zcmp .lt) uT136 uT40) = some 1 := by
      rw [hlt]; simp [Cmp.eval]; omega
    exact holdsIn_and_iff.mpr ⟨holdsIn_and_iff.mpr
      ⟨holdsIn_iff_evalInt.mpr hlt1, holdsIn_iff_evalInt.mpr si.h32⟩,
      holdsIn_iff_evalInt.mpr h41_1⟩
  refine ⟨has1, has2, hg1, rfl, by rw [hip2]; rfl, _, hte, h137, [((k₁ + 1 : ℕ) : ℤ)], by simp [h136], ?_⟩
  rw [hip2]
  simp only [DrfSummary.programPathBefore, List.map_cons, List.map_nil, ne_eq, not_true_eq_false,
    ↓reduceIte, List.isEmpty_cons, Bool.not_false, and_self]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk_lt) with hlt' | heq
  · left; omega
  · right; refine ⟨by omega, ?_⟩
    have hne : oW ≠ o2 := by omega
    simp [hne, ho]

private theorem main_cp_before_epilogue {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {t k₁ s oW cW vn : Nat} {a₁ : SharedAccessSummary} {epIt : SymTerm}
    (has1 : a₁.async = false) (hg1 : a₁.group = 0)
    (hteMain : { path := [603980305, oW, cW], iters := [uT136], cond := uT137 } ∈ a₁.epoch.threadEnds)
    (hteEpi : { path := [603980603, 870, 434], iters := [epIt],
                cond := .app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and)
                  (.app2 (.zcmp .lt) epIt uT31) uT32) uT41) uT54 } ∈ a₁.epoch.threadEnds)
    (hepIt : k₁ + 1 = (vn + 1) / 4 →
      evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ epIt = some (s : ℤ))
    (si : SplitInfo (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ vn)
    (hv3 : 3 ≤ vn) (hmod : (vn + 1) % 4 ≠ 0) (hk1_bnd : k₁ < (vn + 1) / 4) (hs_lt : s < (vn + 1) % 4) :
    DrfSummary.ThreadEndOrdered cuts L cid M₀ a₁ t [(0, k₁)] (summary.sharedAccesses[26]'(by decide)) t [(0, s)] := by
  have hm := eval_uT39_uT40_uT37_uT42 si hv3
  have h41_1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ uT41 = some 1 := by
    have h := si.h41
    have hnl : ¬(vn < 3) := by omega
    simp [hnl] at h; exact h
  by_cases hlt : k₁ + 1 < (vn + 1) / 4
  · have hit : iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)] (.iter 0) = some (.int (k₁ : ℤ)) := rfl
    have h84 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ uT84 = some ((k₁ + 1 : ℕ) : ℤ) := by
      simpa [uT84, ZBin.evalInt, ZTy.holds, Nat.cast_add] using
        evalInt_zbin (op := .add) (evalInt_var hit) (evalInt_const _ M₀ 1)
    have h136 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ uT136 = some ((k₁ + 1 : ℕ) : ℤ) := by
      have h := evalInt_zbin (op := .max) (evalInt_const _ M₀ 0) h84
      simp only [ZBin.evalInt, ZTy.holds, max_eq_right (by omega : (0 : ℤ) ≤ ((k₁ + 1 : ℕ) : ℤ))] at h
      exact h
    have h137 : HoldsIn (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ uT137 := by
      have hltc := evalInt_zcmp (c := .lt) h136 hm.2.1
      have hlt1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ (.app2 (.zcmp .lt) uT136 uT40) = some 1 := by
        rw [hltc]; simp [Cmp.eval]; omega
      exact holdsIn_and_iff.mpr ⟨holdsIn_and_iff.mpr
        ⟨holdsIn_iff_evalInt.mpr hlt1, holdsIn_iff_evalInt.mpr si.h32⟩,
        holdsIn_iff_evalInt.mpr h41_1⟩
    refine ⟨has1, rfl, hg1, rfl, by decide, _, hteMain, h137, [((k₁ + 1 : ℕ) : ℤ)], by simp [h136], ?_⟩
    change DrfSummary.programPathBefore [603980305, oW, cW] [((k₁ + 1 : ℕ) : ℤ)] [603980603, 880, 439] [(s : ℤ)]
    simp only [DrfSummary.programPathBefore]; split_ifs <;> omega
  · have heq : k₁ + 1 = (vn + 1) / 4 := by omega
    have hev := hepIt heq
    have h54_1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ uT54 = some 1 := by
      have h := si.h54; simp [hmod] at h; exact h
    have hltc := evalInt_zcmp (c := .lt) hev si.h31
    have hlt1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ (.app2 (.zcmp .lt) epIt uT31) = some 1 := by
      rw [hltc]; simp [Cmp.eval]; omega
    have hcond := holdsIn_and_iff.mpr ⟨holdsIn_and_iff.mpr ⟨holdsIn_and_iff.mpr
      ⟨holdsIn_iff_evalInt.mpr hlt1, holdsIn_iff_evalInt.mpr si.h32⟩,
      holdsIn_iff_evalInt.mpr h41_1⟩, holdsIn_iff_evalInt.mpr h54_1⟩
    refine ⟨has1, rfl, hg1, rfl, by decide, _, hteEpi, hcond, [(s : ℤ)], by simp [hev], ?_⟩
    change DrfSummary.programPathBefore [603980603, 870, 434] [(s : ℤ)] [603980603, 880, 439] [(s : ℤ)]
    simp only [DrfSummary.programPathBefore, ne_eq, not_true_eq_false, ↓reduceIte,
      List.isEmpty_cons, Bool.not_false, and_self]
    right; exact ⟨by simp, by decide⟩

private theorem id13_te_ordered {cuts : CutVal} {L : Launch ℝ} {cid : Dim3} {M₀ : Mem ℝ}
    {t k₁ k₂ o2 c2 vn : Nat} {a₂ : SharedAccessSummary}
    (has2 : a₂.async = false) (hg2 : a₂.group = 0)
    (hip2 : a₂.epoch.issuePath = [603980305, o2, c2])
    (hord : k₁ < k₂ ∨ (k₁ = k₂ ∧ 780 < o2))
    (si : SplitInfo (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ vn)
    (hv3 : 3 ≤ vn) (hk1_bnd : k₁ < (vn + 1) / 4) :
    DrfSummary.ThreadEndOrdered cuts L cid M₀ (summary.sharedAccesses[13]'(by decide)) t [(0, k₁)] a₂ t [(0, k₂)] := by
  have hm := eval_uT39_uT40_uT37_uT42 si hv3
  have hit : iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)] (.iter 0) = some (.int (k₁ : ℤ)) := rfl
  have h120 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ uT120 = some (k₁ : ℤ) := by
    have h := evalInt_zbin (op := .max) (evalInt_const _ M₀ 0) (evalInt_var hit)
    simp only [ZBin.evalInt, ZTy.holds, max_eq_right (by omega : (0 : ℤ) ≤ (k₁ : ℤ))] at h; exact h
  have h41_1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ uT41 = some 1 := by
    have h := si.h41
    have hnl : ¬(vn < 3) := by omega
    simp [hnl] at h; exact h
  have hlt := evalInt_zcmp (c := .lt) h120 hm.2.1
  have hlt1 : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀ (.app2 (.zcmp .lt) uT120 uT40) = some 1 := by
    rw [hlt]; simp [Cmp.eval]; omega
  have hcond := holdsIn_and_iff.mpr ⟨holdsIn_and_iff.mpr
    ⟨holdsIn_iff_evalInt.mpr hlt1, holdsIn_iff_evalInt.mpr si.h32⟩,
    holdsIn_iff_evalInt.mpr h41_1⟩
  have hte : { path := [603980305, 780, 389], iters := [uT120],
               cond := .app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.zcmp .lt) uT120 uT40) uT32) uT41 } ∈
      (summary.sharedAccesses[13]'(by decide)).epoch.threadEnds := by
    change _ ∈ [_, _, _, _]; right; right; left
  refine ⟨rfl, has2, hg2.symm, rfl, by rw [hip2]; rfl, _, hte, hcond, [(k₁ : ℤ)], by simp [h120], ?_⟩
  rw [hip2]
  simp only [DrfSummary.programPathBefore, List.map_cons, List.map_nil, ne_eq, not_true_eq_false,
    ↓reduceIte, List.isEmpty_cons, Bool.not_false, and_self]
  rcases hord with hlt' | ⟨rfl, ho⟩
  · left; omega
  · right; refine ⟨rfl, ?_⟩
    have hne : (780 : Nat) ≠ o2 := by omega
    simp [hne, ho]

private theorem eval_uT121_zero {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {k₁ vn : Nat}
    (hit : env (.iter 0) = some (.int (k₁ : ℤ)))
    (si : SplitInfo env M₀ vn) (hv3 : 3 ≤ vn) (heq : k₁ + 1 = (vn + 1) / 4) :
    evalInt env M₀ uT121 = some 0 := by
  have hm := eval_uT39_uT40_uT37_uT42 si hv3
  have h117 : evalInt env M₀ uT117 = some ((4 * k₁ : ℕ) : ℤ) := by
    have h := evalInt_zbin (op := .mul) (evalInt_const _ M₀ 4) (evalInt_var hit)
    simpa [uT117, ZBin.evalInt, ZTy.holds] using h
  have h51 : evalInt env M₀ uT51 = some (-4 * (((vn + 1) / 4 - 1 : ℕ) : ℤ)) := by
    have h := evalInt_zbin (op := .mul) (evalInt_const _ M₀ (-4)) hm.1
    simpa [uT51, ZBin.evalInt, ZTy.holds] using h
  have h121 := evalInt_zbin (op := .add) h117 h51
  simp only [ZBin.evalInt, ZTy.holds] at h121
  have hz : ((4 * k₁ : ℕ) : ℤ) + -4 * (((vn + 1) / 4 - 1 : ℕ) : ℤ) = 0 := by omega
  rwa [hz] at h121

/-! ### 3.9 Classify Every Active Occurrence `i < 27` -/

private theorem summary_len : summary.sharedAccesses.length = 27 := rfl

private inductive OccClass (cuts : CutVal) (L : Launch ℝ) (cid : Dim3) (M₀ : Mem ℝ)
    (a : SharedAccessSummary) (t : Nat) (iters : List (Nat × Nat)) : Prop
  | lseEp0 (isZero : Bool) (hid : a.id = if isZero then 0 else 1) (hwrite : a.write = true)
      (hbytes : a.bytes = 4) (hdone0 : a.epoch.doneTopEpoch = 0) (hit : iters = [])
      (haddr : ∀ p, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some ((sLseAddr0 t : ℕ) : ℤ))
      (hgd10 : if isZero then HoldsIn (cutThreadEnv cuts L cid t) M₀ (SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3)) (.var (.param 68 .w32)))
               else (SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3)) (.var (.param 68 .w32))).evalVal (cutThreadEnv cuts L cid t) M₀ ≠ some (.int 1))
  | lseEp1 (hid : a.id = 5 ∨ a.id = 6) (hbytes : a.bytes = 4) (heng : a.engine = false) (hgrp : a.group = 0)
      (hstart1 : a.epoch.startTopEpoch = 1) (hdone1 : a.epoch.doneTopEpoch = 1)
      (hchain : a.epoch.loopChain = []) (hit : iters = [])
      (haddr : ∀ p, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some ((sLseAddr1 t : ℕ) : ℤ))
  | maxEp1 (hid : a.id = 7) (hbytes : a.bytes = 4) (hstart1 : a.epoch.startTopEpoch = 1)
      (hdone1 : a.epoch.doneTopEpoch = 1) (hit : iters = []) (hlane0 : t % 32 = 0)
      (haddr : ∀ p, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some (((t / 32) * 4 + 1024 : ℕ) : ℤ))
  | maxEp2 (hrd : a.write = false) (hbytes : a.bytes = 4) (hstart2 : a.epoch.startTopEpoch = 2)
      (haddr : ∀ p, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some (((t / 32) * 4 + 1024 : ℕ) : ℤ))
  | lseEp2Rd (hrd : a.write = false) (hbytes : a.bytes = 4) (hstart2 : a.epoch.startTopEpoch = 2)
      (haddr : ∀ p, ∃ addr : ℕ, addr < 1024 ∧ evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some (addr : ℤ))
  | sO (stage : Nat) (hstage : stage < 4) (hbytes : a.bytes = 16)
      (haddr : ∀ p, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr =
        some ((16 * t + 4096 * stage + 1152 : ℕ) : ℤ))

private theorem classify_occ {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3}
    (hcuts : summary.sync.CutValSatisfies L M₀ cuts)
    (hcid : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z)
    (i : Nat) (hi : i < 27) (t p : Nat) (iters : List (Nat × Nat))
    (hocc : summary.ActiveSharedOcc L cid M₀ cuts (summary.sharedAccesses[i]'(summary_len ▸ hi)) t p iters) :
    OccClass cuts L cid M₀ (summary.sharedAccesses[i]'(summary_len ▸ hi)) t iters := by
  have ht : t < 256 := hocc.1
  have htid : ∀ p' it', accessValEnv cuts L cid t p' it' .tid = some (.int (t : ℤ)) := fun _ _ => rfl
  obtain ⟨v, hv, _, _, hv_rng⟩ := uT28_bounds hcuts hcid ht
  have hv_a : ∀ p' it', evalInt (accessValEnv cuts L cid t p' it') M₀ uT28 = some v :=
    fun p' it' => (evalInt_uT28_access cuts L cid M₀ t p' it' hv).2
  have hv_i : ∀ it', evalInt (iterListEnv (cutThreadEnv cuts L cid t) it') M₀ uT28 = some v :=
    fun it' => (evalInt_uT28_access cuts L cid M₀ t p it' hv).1
  match i with
  | 0 =>
    have hit := validIters_nil hocc.2.2.1
    have hgd := (holdsIn_and_iff.mp hocc.2.2.2).2
    have hni : (SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3)) (.var (.param 68 .w32))).mentions (· == .accessPart) = false := by decide
    have hni2 : (SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3)) (.var (.param 68 .w32))).mentions (fun w => match w with | .iter _ => true | _ => false) = false := by decide
    have hgd' : HoldsIn (cutThreadEnv cuts L cid t) M₀ (SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3)) (.var (.param 68 .w32))) := by
      unfold HoldsIn at hgd ⊢
      change (SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3)) (.var (.param 68 .w32))).evalVal (accessValEnv cuts L cid t p iters) M₀ = some (Val.int 1) at hgd
      rw [evalVal_access_eq_iter cuts L cid M₀ t p iters (by decide) hni, evalVal_iter_eq_thread cuts L cid M₀ t iters (by decide) hni2] at hgd
      exact hgd
    exact OccClass.lseEp0 true rfl rfl rfl rfl hit (fun p' => eval_uT12 (htid p' iters) ht) hgd'
  | 1 =>
    have hit := validIters_nil hocc.2.2.1
    have hnot1 := holdsIn_pnot_not_one (holdsIn_and_iff.mp hocc.2.2.2).2
    have hni : (SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3)) (.var (.param 68 .w32))).mentions (· == .accessPart) = false := by decide
    have hni2 : (SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3)) (.var (.param 68 .w32))).mentions (fun w => match w with | .iter _ => true | _ => false) = false := by decide
    have hz0' : (SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3)) (.var (.param 68 .w32))).evalVal (cutThreadEnv cuts L cid t) M₀ ≠ some (Val.int 1) := by
      change (SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 3)) (.var (.param 68 .w32))).evalVal (accessValEnv cuts L cid t p iters) M₀ ≠ some (Val.int 1) at hnot1
      rw [evalVal_access_eq_iter cuts L cid M₀ t p iters (by decide) hni, evalVal_iter_eq_thread cuts L cid M₀ t iters (by decide) hni2] at hnot1
      exact hnot1
    exact OccClass.lseEp0 false rfl rfl rfl rfl hit (fun p' => eval_uT12 (htid p' iters) ht) hz0'
  | 2 => exact OccClass.sO 0 (by decide) rfl (fun p' => eval_uT27 (htid p' iters) ht)
  | 3 => exact OccClass.sO 1 (by decide) rfl (fun p' => eval_uT56 (htid p' iters) ht)
  | 4 => exact OccClass.sO 2 (by decide) rfl (fun p' => eval_uT62 (htid p' iters) ht)
  | 5 =>
    have hit := validIters_nil hocc.2.2.1
    exact OccClass.lseEp1 (Or.inl rfl) rfl rfl rfl rfl rfl rfl hit (fun p' => eval_uT68 (htid p' iters) ht)
  | 6 =>
    have hit := validIters_nil hocc.2.2.1
    exact OccClass.lseEp1 (Or.inr rfl) rfl rfl rfl rfl rfl rfl hit (fun p' => eval_uT68 (htid p' iters) ht)
  | 7 =>
    have hit := validIters_nil hocc.2.2.1
    have h66 : evalInt (accessValEnv cuts L cid t p iters) M₀ uT66 = some ((t &&& 31 : ℕ) : ℤ) :=
      evalInt_and_w32 (bt := .b) (evalInt_eq_iff.mpr (htid p iters)) (evalInt_const _ M₀ 31) (by omega) (by decide)
    have hne := evalInt_setp_b32 (c := .ne) h66 (evalInt_const _ M₀ 0)
    have hgd := holdsIn_pnot_eq_zero (by exact hocc.2.2.2) hne
    simp only [Cmp.eval, decide_eq_true_eq] at hgd
    have hband : t &&& 31 = 0 := by split_ifs at hgd with hc <;> omega
    have hmod32 : t % 32 = 0 := by
      have : ∀ x : Fin 256, x.1 &&& 31 = 0 → x.1 % 32 = 0 := by decide
      exact this ⟨t, ht⟩ hband
    exact OccClass.maxEp1 rfl rfl rfl rfl hit hmod32 (fun p' => eval_uT69 (htid p' iters) ht)
  | 8 => exact OccClass.maxEp2 rfl rfl rfl (fun p' => eval_uT69 (htid p' iters) ht)
  | 9 =>
    have h34 := decode_uT34 hv_rng (hv_a p iters) hocc.2.2.2
    obtain ⟨k, n, rfl, hn, hk_lt⟩ := validIters_single hocc.2.2.1
    have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg h34.1]; exact hv_i [(0, k)])
    change evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT31 = some n at hn
    rw [si.h31] at hn; simp only [Option.some.injEq] at hn; subst hn
    exact OccClass.lseEp2Rd rfl rfl rfl (fun p' => eval_uT72_lt_1024 (htid p' [(0, k)]) rfl ht (by omega))
  | 10 => exact False.elim (dead_id10 hv_rng hv hocc)
  | 11 =>
    have h34 := decode_uT34 hv_rng (hv_a p iters) (holdsIn_and_iff.mp hocc.2.2.2).1
    obtain ⟨k, n, rfl, hn, hk_lt⟩ := validIters_single hocc.2.2.1
    have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg h34.1]; exact hv_i [(0, k)])
    change evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT31 = some n at hn
    rw [si.h31] at hn; simp only [Option.some.injEq] at hn; subst hn
    exact OccClass.sO k (by omega) rfl (fun p' => eval_uT106 (htid p' [(0, k)]) rfl ht (by omega))
  | 12 =>
    have h107 := decode_uT107 hv_rng (hv_a p iters) hocc.2.2.2
    obtain ⟨k, n, rfl, hn, hk_lt⟩ := validIters_single hocc.2.2.1
    have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k)])
    have hm := eval_uT39_uT40_uT37_uT42 si (by omega)
    change evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT40 = some n at hn
    rw [hm.2.1] at hn; simp only [Option.some.injEq] at hn; subst hn
    exact OccClass.lseEp2Rd rfl rfl rfl (fun p' => (eval_main_lse_lt_1024 (htid p' [(0, k)]) rfl ht (by omega)).1)
  | 13 => exact OccClass.sO 3 (by decide) rfl (fun p' => eval_uT114 (htid p' iters) ht)
  | 14 => exact OccClass.sO 0 (by decide) rfl (fun p' => eval_uT27 (htid p' iters) ht)
  | 15 =>
    have h107 := decode_uT107 hv_rng (hv_a p iters) hocc.2.2.2
    obtain ⟨k, n, rfl, hn, hk_lt⟩ := validIters_single hocc.2.2.1
    have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k)])
    have hm := eval_uT39_uT40_uT37_uT42 si (by omega)
    change evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT40 = some n at hn
    rw [hm.2.1] at hn; simp only [Option.some.injEq] at hn; subst hn
    exact OccClass.lseEp2Rd rfl rfl rfl (fun p' => (eval_main_lse_lt_1024 (htid p' [(0, k)]) rfl ht (by omega)).2.1)
  | 16 => exact OccClass.sO 0 (by decide) rfl (fun p' => eval_uT27 (htid p' iters) ht)
  | 17 => exact OccClass.sO 1 (by decide) rfl (fun p' => eval_uT56 (htid p' iters) ht)
  | 18 =>
    have h107 := decode_uT107 hv_rng (hv_a p iters) hocc.2.2.2
    obtain ⟨k, n, rfl, hn, hk_lt⟩ := validIters_single hocc.2.2.1
    have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k)])
    have hm := eval_uT39_uT40_uT37_uT42 si (by omega)
    change evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT40 = some n at hn
    rw [hm.2.1] at hn; simp only [Option.some.injEq] at hn; subst hn
    exact OccClass.lseEp2Rd rfl rfl rfl (fun p' => (eval_main_lse_lt_1024 (htid p' [(0, k)]) rfl ht (by omega)).2.2.1)
  | 19 => exact OccClass.sO 1 (by decide) rfl (fun p' => eval_uT56 (htid p' iters) ht)
  | 20 => exact OccClass.sO 2 (by decide) rfl (fun p' => eval_uT62 (htid p' iters) ht)
  | 21 =>
    have h107 := decode_uT107 hv_rng (hv_a p iters) hocc.2.2.2
    obtain ⟨k, n, rfl, hn, hk_lt⟩ := validIters_single hocc.2.2.1
    have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k)])
    have hm := eval_uT39_uT40_uT37_uT42 si (by omega)
    change evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT40 = some n at hn
    rw [hm.2.1] at hn; simp only [Option.some.injEq] at hn; subst hn
    exact OccClass.lseEp2Rd rfl rfl rfl (fun p' => (eval_main_lse_lt_1024 (htid p' [(0, k)]) rfl ht (by omega)).2.2.2)
  | 22 => exact OccClass.sO 2 (by decide) rfl (fun p' => eval_uT62 (htid p' iters) ht)
  | 23 => exact OccClass.sO 3 (by decide) rfl (fun p' => eval_uT114 (htid p' iters) ht)
  | 24 =>
    have h169 := decode_uT169 hv_rng (hv_a p iters) hocc.2.2.2
    obtain ⟨k, n, rfl, hn, hk_lt⟩ := validIters_single hocc.2.2.1
    have si_i := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k)])
    change evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT31 = some n at hn
    rw [si_i.h31] at hn; simp only [Option.some.injEq] at hn; subst hn
    exact OccClass.lseEp2Rd rfl rfl rfl (fun p' =>
      eval_uT174_lt_1024 (htid p' [(0, k)]) rfl ht
        (mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_a p' [(0, k)]))
        (by omega) h169.2.2 (by omega))
  | 25 => exact False.elim (dead_id25 hv_rng hv hocc)
  | 26 =>
    have h169 := decode_uT169 hv_rng (hv_a p iters) (holdsIn_and_iff.mp hocc.2.2.2).1
    obtain ⟨k, n, rfl, hn, hk_lt⟩ := validIters_single hocc.2.2.1
    have si_i := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k)])
    change evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT31 = some n at hn
    rw [si_i.h31] at hn; simp only [Option.some.injEq] at hn; subst hn
    exact OccClass.sO k (by omega) rfl (fun p' => eval_uT106 (htid p' [(0, k)]) rfl ht (by omega))
  | _ + 27 => omega

/-! ### 3.10 Same-Thread Same-Stage `sO` Ordering (4 Stages, 25 Live Pairs) -/

private theorem shared_id_eq : ∀ k : Fin 27, (summary.sharedAccesses[k.1]'(by rw [summary_len]; exact k.2)).id = k.1 := by
  intro k; fin_cases k <;> rfl

private theorem shared_parts_eq : ∀ k : Fin 27, (summary.sharedAccesses[k.1]'(by rw [summary_len]; exact k.2)).parts = 1 := by
  intro k; fin_cases k <;> rfl

private theorem shared_async_eq : ∀ k : Fin 27, (summary.sharedAccesses[k.1]'(by rw [summary_len]; exact k.2)).async = false := by
  intro k; fin_cases k <;> rfl

private theorem shared_bytes16_mem : ∀ k : Fin 27,
    (summary.sharedAccesses[k.1]'(by rw [summary_len]; exact k.2)).bytes = 16 →
    k.1 ≠ 10 → k.1 ≠ 25 → k.1 ∈ [2, 3, 4, 11, 13, 14, 16, 17, 19, 20, 22, 23, 26] := by
  intro k hb h10 h25
  fin_cases k <;> first | decide | (exfalso; exact absurd hb (by decide)) | (exfalso; exact h10 rfl) | (exfalso; exact h25 rfl)

private theorem same_thread_same_stage_sO_ordered {L : Launch ℝ} {M₀ : Mem ℝ} {cuts : CutVal} {cid : Dim3}
    (hcuts : summary.sync.CutValSatisfies L M₀ cuts)
    (hcid : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z)
    {i j : Nat} (hi : i < 27) (hj : j < 27) (hij : i ≤ j)
    {t p₁ p₂ s : Nat} (hs : s < 4) {it₁ it₂ : List (Nat × Nat)}
    (hw : (summary.sharedAccesses[i]'(summary_len ▸ hi)).write = true ∨
          (summary.sharedAccesses[j]'(summary_len ▸ hj)).write = true)
    (hocc₁ : summary.ActiveSharedOcc L cid M₀ cuts (summary.sharedAccesses[i]'(summary_len ▸ hi)) t p₁ it₁)
    (hocc₂ : summary.ActiveSharedOcc L cid M₀ cuts (summary.sharedAccesses[j]'(summary_len ▸ hj)) t p₂ it₂)
    (hne : (i, t, p₁, it₁) ≠ (j, t, p₂, it₂))
    (hs1 : evalInt (accessValEnv cuts L cid t p₁ it₁) M₀ (summary.sharedAccesses[i]'(summary_len ▸ hi)).addr =
      some ((16 * t + 4096 * s + 1152 : ℕ) : ℤ))
    (hs2 : evalInt (accessValEnv cuts L cid t p₂ it₂) M₀ (summary.sharedAccesses[j]'(summary_len ▸ hj)).addr =
      some ((16 * t + 4096 * s + 1152 : ℕ) : ℤ))
    (hi_sO : i ∈ [2, 3, 4, 11, 13, 14, 16, 17, 19, 20, 22, 23, 26])
    (hj_sO : j ∈ [2, 3, 4, 11, 13, 14, 16, 17, 19, 20, 22, 23, 26]) :
    DrfSummary.EpochOrderedInCta cuts L cid M₀
      (summary.sharedAccesses[i]'(summary_len ▸ hi)) t it₁
      (summary.sharedAccesses[j]'(summary_len ▸ hj)) t it₂ := by
  have ht : t < 256 := hocc₁.1
  have hp1 : p₁ = 0 := by have := hocc₁.2.1; rw [shared_parts_eq ⟨i, hi⟩] at this; omega
  have hp2 : p₂ = 0 := by have := hocc₂.2.1; rw [shared_parts_eq ⟨j, hj⟩] at this; omega
  obtain ⟨v, hv, _, _, hv_rng⟩ := uT28_bounds hcuts hcid ht
  have hv_a : ∀ p' it', evalInt (accessValEnv cuts L cid t p' it') M₀ uT28 = some v :=
    fun p' it' => (evalInt_uT28_access cuts L cid M₀ t p' it' hv).2
  have hv_i : ∀ it', evalInt (iterListEnv (cutThreadEnv cuts L cid t) it') M₀ uT28 = some v :=
    fun it' => (evalInt_uT28_access cuts L cid M₀ t 0 it' hv).1
  have stage_eq : ∀ (a b : ℕ), some ((16 * t + 4096 * a + 1152 : ℕ) : ℤ) =
      some ((16 * t + 4096 * b + 1152 : ℕ) : ℤ) → a = b := by
    intro a b h; injection h with h'; omega
  have hgd_iter : ∀ (idx : Nat) (hidx : idx < 27),
      isSimpleTerm (summary.sharedAccesses[idx]'(summary_len ▸ hidx)).guard = true →
      (summary.sharedAccesses[idx]'(summary_len ▸ hidx)).guard.mentions (· == .accessPart) = false →
      HoldsIn (accessValEnv cuts L cid t p₁ []) M₀ (summary.sharedAccesses[idx]'(summary_len ▸ hidx)).guard →
      HoldsIn (iterListEnv (cutThreadEnv cuts L cid t) []) M₀ (summary.sharedAccesses[idx]'(summary_len ▸ hidx)).guard := by
    intro idx hidx hs_sim hnp hg
    unfold HoldsIn at hg ⊢
    rwa [← evalVal_access_eq_iter cuts L cid M₀ t p₁ [] hs_sim hnp]
  have branchA_info : ∀ {it' p'},
      summary.ActiveSharedOcc L cid M₀ cuts (summary.sharedAccesses[11]'(by decide)) t p' it' →
      ∃ k, it' = [(0, k)] ∧ 0 ≤ v ∧ v < 3 ∧ k < (v.toNat + 1) % 4 := by
    intro it' p' ho
    have h34 := decode_uT34 hv_rng (hv_a p' it') (holdsIn_and_iff.mp ho.2.2.2).1
    obtain ⟨k, n, rfl, hn, hk_lt⟩ := validIters_single ho.2.2.1
    have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg h34.1]; exact hv_i [(0, k)])
    change evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT31 = some n at hn
    rw [si.h31] at hn; simp only [Option.some.injEq] at hn; subst hn
    exact ⟨k, rfl, h34.1, h34.2, by omega⟩
  have main_info : ∀ (idx : Nat) (hidx : idx < 27) (hmain : idx ∈ [13, 14, 16, 17, 19, 20, 22, 23]) {it' p'},
      summary.ActiveSharedOcc L cid M₀ cuts (summary.sharedAccesses[idx]'(summary_len ▸ hidx)) t p' it' →
      ∃ k, it' = [(0, k)] ∧ 3 ≤ v ∧ v ≤ 31 ∧ k < (v.toNat + 1) / 4 := by
    intro idx hidx hmain it' p' ho
    have h107 : 3 ≤ v ∧ v ≤ 31 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmain
      rcases hmain with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact decode_uT107 hv_rng (hv_a p' it') (holdsIn_and_iff.mp ho.2.2.2).1
    have hvi : ∃ k n, it' = [(0, k)] ∧ evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT40 = some n ∧ (k : ℤ) < n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmain
      rcases hmain with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact validIters_single ho.2.2.1
    obtain ⟨k, n, rfl, hn, hk_lt⟩ := hvi
    have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k)])
    have hm := eval_uT39_uT40_uT37_uT42 si (by omega)
    rw [hm.2.1] at hn; simp only [Option.some.injEq] at hn; subst hn
    exact ⟨k, rfl, h107.1, h107.2, by omega⟩
  have epi_info : ∀ {it' p'},
      summary.ActiveSharedOcc L cid M₀ cuts (summary.sharedAccesses[26]'(by decide)) t p' it' →
      ∃ k, it' = [(0, k)] ∧ 3 ≤ v ∧ v ≤ 31 ∧ (v.toNat + 1) % 4 ≠ 0 ∧ k < (v.toNat + 1) % 4 := by
    intro it' p' ho
    have h169 := decode_uT169 hv_rng (hv_a p' it') (holdsIn_and_iff.mp ho.2.2.2).1
    obtain ⟨k, n, rfl, hn, hk_lt⟩ := validIters_single ho.2.2.1
    have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k)])
    change evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k)]) M₀ uT31 = some n at hn
    rw [si.h31] at hn; simp only [Option.some.injEq] at hn; subst hn
    exact ⟨k, rfl, h169.1, h169.2.1, h169.2.2, by omega⟩
  -- Restrict `i` and `j` to sites that can touch stage `s` (at most 5 sites per stage!):
  have stage_mem : ∀ (idx : Nat) (hidx : idx < 27) {p' it'},
      idx ∈ [2, 3, 4, 11, 13, 14, 16, 17, 19, 20, 22, 23, 26] →
      summary.ActiveSharedOcc L cid M₀ cuts (summary.sharedAccesses[idx]'(summary_len ▸ hidx)) t p' it' →
      evalInt (accessValEnv cuts L cid t p' it') M₀ (summary.sharedAccesses[idx]'(summary_len ▸ hidx)).addr =
        some ((16 * t + 4096 * s + 1152 : ℕ) : ℤ) →
      (s = 0 → idx ∈ [2, 11, 14, 16, 26]) ∧
      (s = 1 → idx ∈ [3, 11, 17, 19, 26]) ∧
      (s = 2 → idx ∈ [4, 11, 20, 22, 26]) ∧
      (s = 3 → idx ∈ [13, 23]) := by
    intro idx hidx p' it' hmem ho haddr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := stage_eq 0 s ((eval_uT27 rfl ht).symm.trans haddr); refine ⟨fun _ => by decide, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have := stage_eq 1 s ((eval_uT56 rfl ht).symm.trans haddr); refine ⟨fun _ => by omega, fun _ => by decide, fun _ => by omega, fun _ => by omega⟩
    · have := stage_eq 2 s ((eval_uT62 rfl ht).symm.trans haddr); refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by decide, fun _ => by omega⟩
    · obtain ⟨k, rfl, _, _, hk⟩ := branchA_info ho
      have := stage_eq k s ((eval_uT106 rfl rfl ht (by omega)).symm.trans haddr)
      refine ⟨fun _ => by decide, fun _ => by decide, fun _ => by decide, fun _ => by omega⟩
    · have := stage_eq 3 s ((eval_uT114 rfl ht).symm.trans haddr); refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by decide⟩
    · have := stage_eq 0 s ((eval_uT27 rfl ht).symm.trans haddr); refine ⟨fun _ => by decide, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have := stage_eq 0 s ((eval_uT27 rfl ht).symm.trans haddr); refine ⟨fun _ => by decide, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have := stage_eq 1 s ((eval_uT56 rfl ht).symm.trans haddr); refine ⟨fun _ => by omega, fun _ => by decide, fun _ => by omega, fun _ => by omega⟩
    · have := stage_eq 1 s ((eval_uT56 rfl ht).symm.trans haddr); refine ⟨fun _ => by omega, fun _ => by decide, fun _ => by omega, fun _ => by omega⟩
    · have := stage_eq 2 s ((eval_uT62 rfl ht).symm.trans haddr); refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by decide, fun _ => by omega⟩
    · have := stage_eq 2 s ((eval_uT62 rfl ht).symm.trans haddr); refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by decide, fun _ => by omega⟩
    · have := stage_eq 3 s ((eval_uT114 rfl ht).symm.trans haddr); refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by decide⟩
    · obtain ⟨k, rfl, _, _, _, hk⟩ := epi_info ho
      have := stage_eq k s ((eval_uT106 rfl rfl ht (by omega)).symm.trans haddr)
      refine ⟨fun _ => by decide, fun _ => by decide, fun _ => by decide, fun _ => by omega⟩
  have hmi := stage_mem i hi hi_sO hocc₁ hs1
  have hmj := stage_mem j hj hj_sO hocc₂ hs2
  -- Split by stage `s ∈ {0, 1, 2, 3}` (at most 8 live pairs per stage!):
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs_cases with rfl | rfl | rfl | rfl
  · -- Stage 0: `i, j ∈ [2, 11, 14, 16, 26]`
    have hi0 := hmi.1 rfl; have hj0 := hmj.1 rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi0 hj0
    rcases hi0 with rfl | rfl | rfl | rfl | rfl <;> rcases hj0 with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; omega)
      | (exfalso; rcases hw with h | h <;> (change false = true at h; cases h))
      | (exfalso; have := validIters_nil hocc₁.2.2.1; have := validIters_nil hocc₂.2.2.1; subst hp1 hp2; simp_all)
      | skip
    · -- (2, 11)
      have hnil := validIters_nil hocc₁.2.2.1; subst hnil
      obtain ⟨k₂, rfl, hv0, hv3, hk₂⟩ := branchA_info hocc₂
      have hk0 : k₂ = 0 := stage_eq k₂ 0 ((eval_uT106 rfl rfl ht (by omega)).symm.trans hs2)
      subst hk0
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg hv0]; exact hv_i [])
      exact epochOrdered_of_te_left (prologue_before_branchA rfl rfl (hgd_iter 2 (by decide) (by decide) (by decide) hocc₁.2.2.2)
        (by change _ ∈ [_, _, _, _, _, _, _]; right; left) si (by omega) (by omega))
    · -- (2, 14)
      have hnil := validIters_nil hocc₁.2.2.1; subst hnil
      obtain ⟨k₂, rfl, hv3, hv31, _⟩ := main_info 14 (by decide) (by decide) hocc₂
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [])
      exact epochOrdered_of_te_left (prologue_before_main rfl rfl rfl (hgd_iter 2 (by decide) (by decide) (by decide) hocc₁.2.2.2)
        (by change _ ∈ [_, _, _, _, _, _, _]; right; right; left) rfl (by decide) si (by omega))
    · -- (2, 16)
      have hnil := validIters_nil hocc₁.2.2.1; subst hnil
      obtain ⟨k₂, rfl, hv3, hv31, _⟩ := main_info 16 (by decide) (by decide) hocc₂
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [])
      exact epochOrdered_of_te_left (prologue_before_main rfl rfl rfl (hgd_iter 2 (by decide) (by decide) (by decide) hocc₁.2.2.2)
        (by change _ ∈ [_, _, _, _, _, _, _]; right; right; left) rfl (by decide) si (by omega))
    · -- (2, 26)
      have hnil := validIters_nil hocc₁.2.2.1; subst hnil
      obtain ⟨k₂, rfl, hv3, hv31, _, _⟩ := epi_info hocc₂
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [])
      exact epochOrdered_of_te_left (prologue_before_epilogue rfl rfl (hgd_iter 2 (by decide) (by decide) (by decide) hocc₁.2.2.2)
        (by change _ ∈ [_, _, _, _, _, _, _]; right; right; left) si (by omega))
    · -- (11, 16)
      obtain ⟨_, _, _, hv3, _⟩ := branchA_info hocc₁
      obtain ⟨_, _, hv3', _, _⟩ := main_info 16 (by decide) (by decide) hocc₂
      omega
    · -- (14, 16)
      obtain ⟨k₁, rfl, hv3, hv31, hk₁⟩ := main_info 14 (by decide) (by decide) hocc₁
      obtain ⟨k₂, rfl, _, _, hk₂⟩ := main_info 16 (by decide) (by decide) hocc₂
      rcases Nat.lt_or_ge k₂ k₁ with hlt | hge
      · have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₂)])
        exact epochOrdered_of_te_right (main_cp_before_main rfl rfl rfl
          (by change _ ∈ [_, _, _, _]; right; right; left) rfl (by decide) si (by omega) hlt hk₁)
      · have hord : k₁ < k₂ ∨ (k₁ = k₂ ∧ 576 < 634) := by omega
        exact epochOrdered_of_te_left (sync_loop_te_ordered rfl rfl rfl (List.Mem.head _) rfl hord)
    · -- (16, 16)
      obtain ⟨k₁, rfl, hv3, hv31, hk₁⟩ := main_info 16 (by decide) (by decide) hocc₁
      obtain ⟨k₂, rfl, _, _, hk₂⟩ := main_info 16 (by decide) (by decide) hocc₂
      have hkne : k₁ ≠ k₂ := by intro heq; subst heq hp1 hp2; exact hne rfl
      rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
      · have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₁)])
        exact epochOrdered_of_te_left (main_cp_before_main rfl rfl rfl
          (by change _ ∈ [_, _, _, _]; right; right; left) rfl (by decide) si (by omega) hlt hk₂)
      · have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₂)])
        exact epochOrdered_of_te_right (main_cp_before_main rfl rfl rfl
          (by change _ ∈ [_, _, _, _]; right; right; left) rfl (by decide) si (by omega) hgt hk₁)
    · -- (16, 26)
      obtain ⟨k₁, rfl, hv3, hv31, hk₁⟩ := main_info 16 (by decide) (by decide) hocc₁
      obtain ⟨k₂, rfl, _, _, hmod, hk₂⟩ := epi_info hocc₂
      have hk0 : k₂ = 0 := stage_eq k₂ 0 ((eval_uT106 rfl rfl ht (by omega)).symm.trans hs2)
      subst hk0
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₁)])
      exact epochOrdered_of_te_left (main_cp_before_epilogue (epIt := uT138) rfl rfl
        (by change _ ∈ [_, _, _, _]; right; right; left)
        (by change _ ∈ [_, _, _, _]; right; right; right; left)
        (fun heq => by
          have h121 := eval_uT121_zero rfl si (by omega) heq
          simpa [uT138, ZBin.evalInt, ZTy.holds] using evalInt_zbin (op := .max) (evalInt_const _ M₀ 0) h121)
        si (by omega) hmod hk₁ hk₂)
  · -- Stage 1: `i, j ∈ [3, 11, 17, 19, 26]`
    have hi1 := hmi.2.1 rfl; have hj1 := hmj.2.1 rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi1 hj1
    rcases hi1 with rfl | rfl | rfl | rfl | rfl <;> rcases hj1 with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; omega)
      | (exfalso; rcases hw with h | h <;> (change false = true at h; cases h))
      | (exfalso; have := validIters_nil hocc₁.2.2.1; have := validIters_nil hocc₂.2.2.1; subst hp1 hp2; simp_all)
      | skip
    · -- (3, 11)
      have hnil := validIters_nil hocc₁.2.2.1; subst hnil
      obtain ⟨k₂, rfl, hv0, hv3, hk₂⟩ := branchA_info hocc₂
      have hk1 : k₂ = 1 := stage_eq k₂ 1 ((eval_uT106 rfl rfl ht (by omega)).symm.trans hs2)
      subst hk1
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg hv0]; exact hv_i [])
      exact epochOrdered_of_te_left (prologue_before_branchA rfl rfl (hgd_iter 3 (by decide) (by decide) (by decide) hocc₁.2.2.2)
        (by change _ ∈ [_, _, _, _, _, _, _]; right; left) si (by omega) (by omega))
    · -- (3, 17)
      have hnil := validIters_nil hocc₁.2.2.1; subst hnil
      obtain ⟨k₂, rfl, hv3, hv31, _⟩ := main_info 17 (by decide) (by decide) hocc₂
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [])
      exact epochOrdered_of_te_left (prologue_before_main rfl rfl rfl (hgd_iter 3 (by decide) (by decide) (by decide) hocc₁.2.2.2)
        (by change _ ∈ [_, _, _, _, _, _, _]; right; right; right; left) rfl (by decide) si (by omega))
    · -- (3, 19)
      have hnil := validIters_nil hocc₁.2.2.1; subst hnil
      obtain ⟨k₂, rfl, hv3, hv31, _⟩ := main_info 19 (by decide) (by decide) hocc₂
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [])
      exact epochOrdered_of_te_left (prologue_before_main rfl rfl rfl (hgd_iter 3 (by decide) (by decide) (by decide) hocc₁.2.2.2)
        (by change _ ∈ [_, _, _, _, _, _, _]; right; right; right; left) rfl (by decide) si (by omega))
    · -- (3, 26)
      have hnil := validIters_nil hocc₁.2.2.1; subst hnil
      obtain ⟨k₂, rfl, hv3, hv31, _, _⟩ := epi_info hocc₂
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [])
      exact epochOrdered_of_te_left (prologue_before_epilogue rfl rfl (hgd_iter 3 (by decide) (by decide) (by decide) hocc₁.2.2.2)
        (by change _ ∈ [_, _, _, _, _, _, _]; right; right; right; left) si (by omega))
    · -- (11, 19)
      obtain ⟨_, _, _, hv3, _⟩ := branchA_info hocc₁
      obtain ⟨_, _, hv3', _, _⟩ := main_info 19 (by decide) (by decide) hocc₂
      omega
    · -- (17, 19)
      obtain ⟨k₁, rfl, hv3, hv31, hk₁⟩ := main_info 17 (by decide) (by decide) hocc₁
      obtain ⟨k₂, rfl, _, _, hk₂⟩ := main_info 19 (by decide) (by decide) hocc₂
      rcases Nat.lt_or_ge k₂ k₁ with hlt | hge
      · have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₂)])
        exact epochOrdered_of_te_right (main_cp_before_main rfl rfl rfl
          (by change _ ∈ [_, _, _, _]; right; right; left) rfl (by decide) si (by omega) hlt hk₁)
      · have hord : k₁ < k₂ ∨ (k₁ = k₂ ∧ 646 < 704) := by omega
        exact epochOrdered_of_te_left (sync_loop_te_ordered rfl rfl rfl (List.Mem.head _) rfl hord)
    · -- (19, 19)
      obtain ⟨k₁, rfl, hv3, hv31, hk₁⟩ := main_info 19 (by decide) (by decide) hocc₁
      obtain ⟨k₂, rfl, _, _, hk₂⟩ := main_info 19 (by decide) (by decide) hocc₂
      have hkne : k₁ ≠ k₂ := by intro heq; subst heq hp1 hp2; exact hne rfl
      rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
      · have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₁)])
        exact epochOrdered_of_te_left (main_cp_before_main rfl rfl rfl
          (by change _ ∈ [_, _, _, _]; right; right; left) rfl (by decide) si (by omega) hlt hk₂)
      · have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₂)])
        exact epochOrdered_of_te_right (main_cp_before_main rfl rfl rfl
          (by change _ ∈ [_, _, _, _]; right; right; left) rfl (by decide) si (by omega) hgt hk₁)
    · -- (19, 26)
      obtain ⟨k₁, rfl, hv3, hv31, hk₁⟩ := main_info 19 (by decide) (by decide) hocc₁
      obtain ⟨k₂, rfl, _, _, hmod, hk₂⟩ := epi_info hocc₂
      have hk1' : k₂ = 1 := stage_eq k₂ 1 ((eval_uT106 rfl rfl ht (by omega)).symm.trans hs2)
      subst hk1'
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₁)])
      exact epochOrdered_of_te_left (main_cp_before_epilogue (epIt := uT152) rfl rfl
        (by change _ ∈ [_, _, _, _]; right; right; left)
        (by change _ ∈ [_, _, _, _]; right; right; right; left)
        (fun heq => by
          have h121 := eval_uT121_zero rfl si (by omega) heq
          have hadd : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀
              (.app2 (.zbin .add .int) uT121 (.const 1)) = some 1 := by
            simpa [ZBin.evalInt, ZTy.holds] using evalInt_zbin (op := .add) h121 (evalInt_const _ M₀ 1)
          simpa [uT152, ZBin.evalInt, ZTy.holds] using evalInt_zbin (op := .max) (evalInt_const _ M₀ 0) hadd)
        si (by omega) hmod hk₁ hk₂)
  · -- Stage 2: `i, j ∈ [4, 11, 20, 22, 26]`
    have hi2 := hmi.2.2.1 rfl; have hj2 := hmj.2.2.1 rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi2 hj2
    rcases hi2 with rfl | rfl | rfl | rfl | rfl <;> rcases hj2 with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; omega)
      | (exfalso; rcases hw with h | h <;> (change false = true at h; cases h))
      | (exfalso; have := validIters_nil hocc₁.2.2.1; have := validIters_nil hocc₂.2.2.1; subst hp1 hp2; simp_all)
      | skip
    · -- (4, 11)
      have hnil := validIters_nil hocc₁.2.2.1; subst hnil
      obtain ⟨k₂, rfl, hv0, hv3, hk₂⟩ := branchA_info hocc₂
      have hk2 : k₂ = 2 := stage_eq k₂ 2 ((eval_uT106 rfl rfl ht (by omega)).symm.trans hs2)
      subst hk2
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg hv0]; exact hv_i [])
      exact epochOrdered_of_te_left (prologue_before_branchA rfl rfl (hgd_iter 4 (by decide) (by decide) (by decide) hocc₁.2.2.2)
        (by change _ ∈ [_, _, _, _, _, _, _]; right; left) si (by omega) (by omega))
    · -- (4, 20)
      have hnil := validIters_nil hocc₁.2.2.1; subst hnil
      obtain ⟨k₂, rfl, hv3, hv31, _⟩ := main_info 20 (by decide) (by decide) hocc₂
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [])
      exact epochOrdered_of_te_left (prologue_before_main rfl rfl rfl (hgd_iter 4 (by decide) (by decide) (by decide) hocc₁.2.2.2)
        (by change _ ∈ [_, _, _, _, _, _, _]; right; right; right; right; left) rfl (by decide) si (by omega))
    · -- (4, 22)
      have hnil := validIters_nil hocc₁.2.2.1; subst hnil
      obtain ⟨k₂, rfl, hv3, hv31, _⟩ := main_info 22 (by decide) (by decide) hocc₂
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [])
      exact epochOrdered_of_te_left (prologue_before_main rfl rfl rfl (hgd_iter 4 (by decide) (by decide) (by decide) hocc₁.2.2.2)
        (by change _ ∈ [_, _, _, _, _, _, _]; right; right; right; right; left) rfl (by decide) si (by omega))
    · -- (4, 26)
      have hnil := validIters_nil hocc₁.2.2.1; subst hnil
      obtain ⟨k₂, rfl, hv3, hv31, _, _⟩ := epi_info hocc₂
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [])
      exact epochOrdered_of_te_left (prologue_before_epilogue rfl rfl (hgd_iter 4 (by decide) (by decide) (by decide) hocc₁.2.2.2)
        (by change _ ∈ [_, _, _, _, _, _, _]; right; right; right; right; left) si (by omega))
    · -- (11, 22)
      obtain ⟨_, _, _, hv3, _⟩ := branchA_info hocc₁
      obtain ⟨_, _, hv3', _, _⟩ := main_info 22 (by decide) (by decide) hocc₂
      omega
    · -- (20, 22)
      obtain ⟨k₁, rfl, hv3, hv31, hk₁⟩ := main_info 20 (by decide) (by decide) hocc₁
      obtain ⟨k₂, rfl, _, _, hk₂⟩ := main_info 22 (by decide) (by decide) hocc₂
      rcases Nat.lt_or_ge k₂ k₁ with hlt | hge
      · have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₂)])
        exact epochOrdered_of_te_right (main_cp_before_main rfl rfl rfl
          (by change _ ∈ [_, _, _, _]; right; right; left) rfl (by decide) si (by omega) hlt hk₁)
      · have hord : k₁ < k₂ ∨ (k₁ = k₂ ∧ 716 < 774) := by omega
        exact epochOrdered_of_te_left (sync_loop_te_ordered rfl rfl rfl (List.Mem.head _) rfl hord)
    · -- (22, 22)
      obtain ⟨k₁, rfl, hv3, hv31, hk₁⟩ := main_info 22 (by decide) (by decide) hocc₁
      obtain ⟨k₂, rfl, _, _, hk₂⟩ := main_info 22 (by decide) (by decide) hocc₂
      have hkne : k₁ ≠ k₂ := by intro heq; subst heq hp1 hp2; exact hne rfl
      rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
      · have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₁)])
        exact epochOrdered_of_te_left (main_cp_before_main rfl rfl rfl
          (by change _ ∈ [_, _, _, _]; right; right; left) rfl (by decide) si (by omega) hlt hk₂)
      · have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₂)])
        exact epochOrdered_of_te_right (main_cp_before_main rfl rfl rfl
          (by change _ ∈ [_, _, _, _]; right; right; left) rfl (by decide) si (by omega) hgt hk₁)
    · -- (22, 26)
      obtain ⟨k₁, rfl, hv3, hv31, hk₁⟩ := main_info 22 (by decide) (by decide) hocc₁
      obtain ⟨k₂, rfl, _, _, hmod, hk₂⟩ := epi_info hocc₂
      have hk2' : k₂ = 2 := stage_eq k₂ 2 ((eval_uT106 rfl rfl ht (by omega)).symm.trans hs2)
      subst hk2'
      have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₁)])
      exact epochOrdered_of_te_left (main_cp_before_epilogue (epIt := uT163) rfl rfl
        (by change _ ∈ [_, _, _, _]; right; right; left)
        (by change _ ∈ [_, _, _, _]; right; right; right; left)
        (fun heq => by
          have h121 := eval_uT121_zero rfl si (by omega) heq
          have hadd : evalInt (iterListEnv (cutThreadEnv cuts L cid t) [(0, k₁)]) M₀
              (.app2 (.zbin .add .int) uT121 (.const 2)) = some 2 := by
            simpa [ZBin.evalInt, ZTy.holds] using evalInt_zbin (op := .add) h121 (evalInt_const _ M₀ 2)
          simpa [uT163, ZBin.evalInt, ZTy.holds] using evalInt_zbin (op := .max) (evalInt_const _ M₀ 0) hadd)
        si (by omega) hmod hk₁ hk₂)
  · -- Stage 3: `i, j ∈ [13, 23]`
    have hi3 := hmi.2.2.2 rfl; have hj3 := hmj.2.2.2 rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi3 hj3
    rcases hi3 with rfl | rfl <;> rcases hj3 with rfl | rfl
    · -- (13, 13)
      obtain ⟨k₁, rfl, hv3, hv31, hk₁⟩ := main_info 13 (by decide) (by decide) hocc₁
      obtain ⟨k₂, rfl, _, _, hk₂⟩ := main_info 13 (by decide) (by decide) hocc₂
      have hkne : k₁ ≠ k₂ := by intro heq; subst heq hp1 hp2; exact hne rfl
      rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
      · have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₁)])
        exact epochOrdered_of_te_left (id13_te_ordered rfl rfl rfl (Or.inl hlt) si (by omega) hk₁)
      · have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₂)])
        exact epochOrdered_of_te_right (id13_te_ordered rfl rfl rfl (Or.inl hgt) si (by omega) hk₂)
    · -- (13, 23)
      obtain ⟨k₁, rfl, hv3, hv31, hk₁⟩ := main_info 13 (by decide) (by decide) hocc₁
      obtain ⟨k₂, rfl, _, _, hk₂⟩ := main_info 23 (by decide) (by decide) hocc₂
      rcases Nat.lt_or_ge k₂ k₁ with hlt | hge
      · exact epochOrdered_of_te_right (sync_loop_te_ordered rfl rfl rfl (List.Mem.head _) rfl (Or.inl hlt))
      · have si := mkSplitInfo (v := v.toNat) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; exact hv_i [(0, k₁)])
        have hord : k₁ < k₂ ∨ (k₁ = k₂ ∧ 780 < 786) := by omega
        exact epochOrdered_of_te_left (id13_te_ordered rfl rfl rfl hord si (by omega) hk₁)
    · omega
    · exfalso; rcases hw with h | h <;> (change false = true at h; cases h)

/-! ### 3.11 Master Pairwise Shared DRF Proof (`shared_drf`) -/

private theorem shared_pair_safe_le (i j : Nat) (hi : i < 27) (hj : j < 27) (hij : i ≤ j) :
    summary.SharedPairSafe (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) i j := by
  unfold DrfSummary.SharedPairSafe
  have hgi : summary.sharedAccesses[i]? = some (summary.sharedAccesses[i]'(summary_len ▸ hi)) :=
    List.getElem?_eq_getElem (summary_len ▸ hi)
  have hgj : summary.sharedAccesses[j]? = some (summary.sharedAccesses[j]'(summary_len ▸ hj)) :=
    List.getElem?_eq_getElem (summary_len ▸ hj)
  rw [hgi, hgj]
  intro hw L M₀ sz s inp cuts cid _ _ _ _ _ hcuts hcid t₁ p₁ it₁ t₂ p₂ it₂ hocc₁ hocc₂ hne
  suffices h : DrfSummary.EpochOrderedInCta cuts L cid M₀ (summary.sharedAccesses[i]'(summary_len ▸ hi)) t₁ it₁
      (summary.sharedAccesses[j]'(summary_len ▸ hj)) t₂ it₂ ∨
      ∀ addr₁ addr₂,
        evalInt (accessValEnv cuts L cid t₁ p₁ it₁) M₀ (summary.sharedAccesses[i]'(summary_len ▸ hi)).addr = some addr₁ →
        evalInt (accessValEnv cuts L cid t₂ p₂ it₂) M₀ (summary.sharedAccesses[j]'(summary_len ▸ hj)).addr = some addr₂ →
        (DisjointMod 4294967296 addr₁ (summary.sharedAccesses[i]'(summary_len ▸ hi)).bytes
          addr₂ (summary.sharedAccesses[j]'(summary_len ▸ hj)).bytes ∨
         DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ it₁)
          (summary.sharedAccesses[i]'(summary_len ▸ hi)) addr₁
          (accessValEnv cuts L cid t₂ p₂ it₂) (summary.sharedAccesses[j]'(summary_len ▸ hj)) addr₂) from
    h.imp Or.inl id
  have ht₁ : t₁ < 256 := hocc₁.1
  have ht₂ : t₂ < 256 := hocc₂.1
  have id_eq_idx : ∀ k (hk : k < 27), (summary.sharedAccesses[k]'(summary_len ▸ hk)).id = k :=
    fun k hk => shared_id_eq ⟨k, hk⟩
  have hp1 : p₁ = 0 := by have := hocc₁.2.1; rw [shared_parts_eq ⟨i, hi⟩] at this; omega
  have hp2 : p₂ = 0 := by have := hocc₂.2.1; rw [shared_parts_eq ⟨j, hj⟩] at this; omega
  have has₁ : (summary.sharedAccesses[i]'(summary_len ▸ hi)).async = false := shared_async_eq ⟨i, hi⟩
  have has₂ : (summary.sharedAccesses[j]'(summary_len ▸ hj)).async = false := shared_async_eq ⟨j, hj⟩
  have c₁ := classify_occ hcuts hcid i hi t₁ p₁ it₁ hocc₁
  have c₂ := classify_occ hcuts hcid j hj t₂ p₂ it₂ hocc₂
  cases c₁ with
  | lseEp0 b₁ hid₁ _ hb₁ hd₁ hit₁ ha₁ hg₁ =>
    cases c₂ with
    | lseEp0 b₂ hid₂ _ hb₂ _ hit₂ ha₂ hg₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      by_cases hteq : t₁ = t₂
      · subst hteq
        cases b₁ <;> cases b₂
        · exfalso
          have hi1 : i = 1 := by rw [id_eq_idx i hi] at hid₁; exact hid₁
          have hj1 : j = 1 := by rw [id_eq_idx j hj] at hid₂; exact hid₂
          subst hi1 hj1 hp1 hp2 hit₁ hit₂; exact hne rfl
        · exfalso; exact hg₁ hg₂
        · exfalso; exact hg₂ hg₁
        · exfalso
          have hi0 : i = 0 := by rw [id_eq_idx i hi] at hid₁; exact hid₁
          have hj0 : j = 0 := by rw [id_eq_idx j hj] at hid₂; exact hid₂
          subst hi0 hj0 hp1 hp2 hit₁ hit₂; exact hne rfl
      · left; rw [hb₁, hb₂]
        exact disjoint_aligned4 (sLseAddr0_lt t₁ ht₁) (sLseAddr0_lt t₂ ht₂)
          (by simp [sLseAddr0]) (by simp [sLseAddr0]) (sLseAddr0_inj ht₁ ht₂ hteq)
    | lseEp1 _ _ _ _ hs₂ _ _ _ _ => left; exact Or.inl ⟨has₁, has₂, by omega⟩
    | maxEp1 _ _ hs₂ _ _ _ _ => left; exact Or.inl ⟨has₁, has₂, by omega⟩
    | maxEp2 _ _ hs₂ _ => left; exact Or.inl ⟨has₁, has₂, by omega⟩
    | lseEp2Rd _ _ hs₂ _ => left; exact Or.inl ⟨has₁, has₂, by omega⟩
    | sO s₂ hs₂ hb₂ ha₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      left; rw [hb₁, hb₂]
      have hlt1 := sLseAddr0_lt t₁ ht₁
      exact disjoint_lt_sep (by omega) (by decide) (by decide) (by omega) (by omega)
  | lseEp1 hid₁ hb₁ heng₁ hgrp₁ hs₁ hd₁ hch₁ hit₁ ha₁ =>
    cases c₂ with
    | lseEp0 _ _ _ _ hd₂ _ _ _ => left; exact Or.inr (Or.inl ⟨has₁, has₂, by omega⟩)
    | lseEp1 hid₂ hb₂ heng₂ hgrp₂ _ _ hch₂ hit₂ ha₂ =>
      by_cases hteq : t₁ = t₂
      · subst hteq
        have hij_ne : i ≠ j := by
          intro h; subst h hp1 hp2 hit₁ hit₂; exact hne rfl
        rw [id_eq_idx i hi] at hid₁; rw [id_eq_idx j hj] at hid₂
        have hi5 : i = 5 := by omega
        have hj6 : j = 6 := by omega
        subst hi5 hj6
        left; right; right; left
        refine ⟨has₁, has₂, ?_⟩
        rw [hch₁, hch₂]
        exact ⟨heng₁, heng₂, hgrp₁.trans hgrp₂.symm, rfl, by change (127 : Nat) ≠ 176; decide⟩
      · right; intro addr₁ addr₂ hev₁ hev₂
        rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
        injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
        left; rw [hb₁, hb₂]
        exact disjoint_aligned4 (sLseAddr1_lt t₁ ht₁) (sLseAddr1_lt t₂ ht₂)
          (by simp [sLseAddr1]) (by simp [sLseAddr1]) (sLseAddr1_inj ht₁ ht₂ hteq)
    | maxEp1 _ hb₂ _ _ _ _ ha₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      left; rw [hb₁, hb₂]
      have hlt1 := sLseAddr1_lt t₁ ht₁
      have h4_1 : sLseAddr1 t₁ % 4 = 0 := by simp [sLseAddr1]
      exact disjoint_lt_sep (by omega) (by decide) (by decide) (by omega) (by omega)
    | maxEp2 _ _ hs₂ _ => left; exact Or.inl ⟨has₁, has₂, by omega⟩
    | lseEp2Rd _ _ hs₂ _ => left; exact Or.inl ⟨has₁, has₂, by omega⟩
    | sO s₂ hs₂ hb₂ ha₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      left; rw [hb₁, hb₂]
      have hlt1 := sLseAddr1_lt t₁ ht₁
      exact disjoint_lt_sep (by omega) (by decide) (by decide) (by omega) (by omega)
  | maxEp1 hid₁ hb₁ hs₁ hd₁ hit₁ hl₁ ha₁ =>
    cases c₂ with
    | lseEp0 _ _ _ _ hd₂ _ _ _ => left; exact Or.inr (Or.inl ⟨has₁, has₂, by omega⟩)
    | lseEp1 _ hb₂ _ _ _ _ _ _ ha₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      left; rw [hb₁, hb₂]
      have hlt2 := sLseAddr1_lt t₂ ht₂
      have h4_2 : sLseAddr1 t₂ % 4 = 0 := by simp [sLseAddr1]
      exact disjointMod_symm (disjoint_lt_sep (by omega) (by decide) (by decide) (by omega) (by omega))
    | maxEp1 hid₂ hb₂ _ _ hit₂ hl₂ ha₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      have hne_t : t₁ ≠ t₂ := by
        intro hteq; subst hteq
        rw [id_eq_idx i hi] at hid₁; rw [id_eq_idx j hj] at hid₂
        subst hid₁ hid₂ hp1 hp2 hit₁ hit₂; exact hne rfl
      left; rw [hb₁, hb₂]
      apply disjointMod_of_nonoverlap <;> omega
    | maxEp2 _ _ hs₂ _ => left; exact Or.inl ⟨has₁, has₂, by omega⟩
    | lseEp2Rd _ _ hs₂ _ => left; exact Or.inl ⟨has₁, has₂, by omega⟩
    | sO s₂ hs₂ hb₂ ha₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      left; rw [hb₁, hb₂]
      exact disjoint_lt_sep (by omega) (by decide) (by decide) (by omega) (by omega)
  | maxEp2 hrd₁ hb₁ hs₁ ha₁ =>
    cases c₂ with
    | lseEp0 _ _ _ _ hd₂ _ _ _ => left; exact Or.inr (Or.inl ⟨has₁, has₂, by omega⟩)
    | lseEp1 _ _ _ _ _ hd₂ _ _ _ => left; exact Or.inr (Or.inl ⟨has₁, has₂, by omega⟩)
    | maxEp1 _ _ _ hd₂ _ _ _ => left; exact Or.inr (Or.inl ⟨has₁, has₂, by omega⟩)
    | maxEp2 hrd₂ _ _ _ => exfalso; rcases hw with h | h <;> [rw [hrd₁] at h; rw [hrd₂] at h] <;> cases h
    | lseEp2Rd hrd₂ _ _ _ => exfalso; rcases hw with h | h <;> [rw [hrd₁] at h; rw [hrd₂] at h] <;> cases h
    | sO s₂ hs₂ hb₂ ha₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      left; rw [hb₁, hb₂]
      exact disjoint_lt_sep (by omega) (by decide) (by decide) (by omega) (by omega)
  | lseEp2Rd hrd₁ hb₁ hs₁ ha₁ =>
    cases c₂ with
    | lseEp0 _ _ _ _ hd₂ _ _ _ => left; exact Or.inr (Or.inl ⟨has₁, has₂, by omega⟩)
    | lseEp1 _ _ _ _ _ hd₂ _ _ _ => left; exact Or.inr (Or.inl ⟨has₁, has₂, by omega⟩)
    | maxEp1 _ _ _ hd₂ _ _ _ => left; exact Or.inr (Or.inl ⟨has₁, has₂, by omega⟩)
    | maxEp2 hrd₂ _ _ _ => exfalso; rcases hw with h | h <;> [rw [hrd₁] at h; rw [hrd₂] at h] <;> cases h
    | lseEp2Rd hrd₂ _ _ _ => exfalso; rcases hw with h | h <;> [rw [hrd₁] at h; rw [hrd₂] at h] <;> cases h
    | sO s₂ hs₂ hb₂ ha₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      obtain ⟨a₁, ha₁_lt, ha₁_ev⟩ := ha₁ p₁
      rw [ha₁_ev] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      left; rw [hb₁, hb₂]
      exact disjoint_lt_sep (by omega) (by decide) (by decide) (by omega) (by omega)
  | sO s₁ hs₁ hb₁ ha₁ =>
    cases c₂ with
    | lseEp0 _ _ _ hb₂ _ _ ha₂ _ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      left; rw [hb₁, hb₂]
      have hlt2 := sLseAddr0_lt t₂ ht₂
      exact disjointMod_symm (disjoint_lt_sep (by omega) (by decide) (by decide) (by omega) (by omega))
    | lseEp1 _ hb₂ _ _ _ _ _ _ ha₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      left; rw [hb₁, hb₂]
      have hlt2 := sLseAddr1_lt t₂ ht₂
      exact disjointMod_symm (disjoint_lt_sep (by omega) (by decide) (by decide) (by omega) (by omega))
    | maxEp1 _ hb₂ _ _ _ _ ha₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      left; rw [hb₁, hb₂]
      exact disjointMod_symm (disjoint_lt_sep (by omega) (by decide) (by decide) (by omega) (by omega))
    | maxEp2 _ hb₂ _ ha₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      left; rw [hb₁, hb₂]
      exact disjointMod_symm (disjoint_lt_sep (by omega) (by decide) (by decide) (by omega) (by omega))
    | lseEp2Rd _ hb₂ _ ha₂ =>
      right; intro addr₁ addr₂ hev₁ hev₂
      obtain ⟨a₂, ha₂_lt, ha₂_ev⟩ := ha₂ p₂
      rw [ha₁ p₁] at hev₁; rw [ha₂_ev] at hev₂
      injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
      left; rw [hb₁, hb₂]
      exact disjointMod_symm (disjoint_lt_sep (by omega) (by decide) (by decide) (by omega) (by omega))
    | sO s₂ hs₂ hb₂ ha₂ =>
      by_cases hts : t₁ = t₂ ∧ s₁ = s₂
      · obtain ⟨rfl, rfl⟩ := hts
        have hi_sO : i ∈ [2, 3, 4, 11, 13, 14, 16, 17, 19, 20, 22, 23, 26] := by
          have h10 : i ≠ 10 := by
            intro h; subst h; obtain ⟨v, hv, _, _, hvr⟩ := uT28_bounds hcuts hcid ht₁; exact dead_id10 hvr hv hocc₁
          have h25 : i ≠ 25 := by
            intro h; subst h; obtain ⟨v, hv, _, _, hvr⟩ := uT28_bounds hcuts hcid ht₁; exact dead_id25 hvr hv hocc₁
          exact shared_bytes16_mem ⟨i, hi⟩ hb₁ h10 h25
        have hj_sO : j ∈ [2, 3, 4, 11, 13, 14, 16, 17, 19, 20, 22, 23, 26] := by
          have h10 : j ≠ 10 := by
            intro h; subst h; obtain ⟨v, hv, _, _, hvr⟩ := uT28_bounds hcuts hcid ht₁; exact dead_id10 hvr hv hocc₂
          have h25 : j ≠ 25 := by
            intro h; subst h; obtain ⟨v, hv, _, _, hvr⟩ := uT28_bounds hcuts hcid ht₁; exact dead_id25 hvr hv hocc₂
          exact shared_bytes16_mem ⟨j, hj⟩ hb₂ h10 h25
        left
        exact same_thread_same_stage_sO_ordered hcuts hcid hi hj hij hs₁ hw hocc₁ hocc₂ hne (ha₁ p₁) (ha₂ p₂) hi_sO hj_sO
      · right; intro addr₁ addr₂ hev₁ hev₂
        rw [ha₁ p₁] at hev₁; rw [ha₂ p₂] at hev₂
        injection hev₁ with e1; injection hev₂ with e2; subst e1 e2
        left; rw [hb₁, hb₂]
        have hne_ts : t₁ ≠ t₂ ∨ s₁ ≠ s₂ := by tauto
        exact disjoint_sO_of_ne ht₁ ht₂ hs₁ hs₂ hne_ts

end SharedDrf

/-- Intra-CTA shared-memory Data-Race-Freedom across all 27 × 27 pairs in `summary.sharedAccesses`. -/
theorem shared_drf :
    summary.SharedDataRaceFree (memSpec (𝕜 := ℝ)) params binding := by
  intro i hi j hj
  have hi' : i < 27 := hi
  have hj' : j < 27 := hj
  rcases Nat.le_total i j with hij | hji
  · exact shared_pair_safe_le i j hi' hj' hij
  · exact DrfSummary.sharedPairSafe_symm (shared_pair_safe_le j i hj' hi' hji)

/-- Master kernel-instantiated Data-Race-Freedom & Sequential-Consistency (`DRF-SC`) theorem. -/
theorem drf_holds :
    summary.DataRaceFree (memSpec (𝕜 := ℝ)) params binding :=
  summary.dataRaceFreeUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

#print axioms cta_sync_deadlock_free
#print axioms shared_drf
#print axioms global_one_writer
#print axioms drf_holds

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_co.sm100_7d5b8641a8.DRF

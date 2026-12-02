/-
**Soundness of a validation's report** (for `JustInv`, l. 65/70/74; helper h142's design): every
entry `(q, i, st)` of the `inv` a `validated x b c s D inv` event reports names an instance
`y = (q, i) ≠ x` with `y ∉ D`, and, if `st ≥ COMMITTED`, a commit of `y` with a non-Nop payload
conflicting with `c` and `x ∉` its deps; otherwise `y`'s initial triple `(c', s', d')` with `c'`
conflicting with `c` and `x ∉ d'`.

`invalidating` reads the validating replica's state at the step's start off `x` (`VF.Fx`), where
A-commitEv (`commitEv_reachable`), `VF.ISInv`, A-init (`initRec_reachable`) and `ownInit_of` give the
history facts; the step structure is ValidateFinds' `VO`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.ValidateFinds

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace VSd

open VF

/-- An entry `k` of a validation of `x` with payload `c` and deps `D` is sound. -/
def KS (S : Sys C) (x : InstId) (c : List C) (D : List Int) (k : Nat × Nat × Nat) : Prop :=
  (⟨k.1, k.2.1⟩ : InstId) ≠ x ∧ inDeps D ⟨k.1, k.2.1⟩ = false ∧
  (stCOMMITTED ≤ k.2.2 → ∃ b vy, commitIssued S ⟨k.1, k.2.1⟩ b vy ∧ isNop vy.cmds = false ∧
      conflictBatch vy.cmds c = true ∧ inDeps vy.deps x = false) ∧
  (k.2.2 < stCOMMITTED → ∃ c' s' d', initOf S ⟨k.1, k.2.1⟩ c' s' d' ∧
      conflictBatch c' c = true ∧ inDeps d' x = false)

/-- Every validation's report is sound. -/
def VSInv (S : Sys C) : Prop :=
  ∀ p x b c s D inv, (p, Ev.validated x b c s D inv) ∈ S.evs → ∀ k ∈ inv, KS S x c D k

theorem KS.mono {S S' : Sys C} (he : ∀ a ∈ S.evs, a ∈ S'.evs) (hs : ∀ a ∈ S.sent, a ∈ S'.sent)
    {x : InstId} {c : List C} {D : List Int} {k : Nat × Nat × Nat} (h : KS S x c D k) :
    KS S' x c D k := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨b, vy, hci, a1, a2, a3⟩ := h3 hc
    refine ⟨b, vy, ?_, a1, a2, a3⟩
    rcases hci with ⟨l, fr, to, hm⟩ | ⟨p, hp⟩
    · exact Or.inl ⟨l, fr, to, hs _ hm⟩
    · exact Or.inr ⟨p, he _ hp⟩
  · obtain ⟨c', s', d', ⟨p, v, b, hp⟩, a2, a3⟩ := h4 hc
    exact ⟨c', s', d', ⟨p, v, b, he _ hp⟩, a2, a3⟩

theorem inDeps_false_of {D : List Int} {y : InstId} (h : D.getD y.q (-1) + 1 ≤ (y.i : Int)) :
    inDeps D y = false := by
  unfold inDeps
  have e : D.getD y.q (-1) = (D[y.q]?).getD (-1) := by
    first | rfl | exact List.getD_eq_getElem?_getD ..
  rw [e] at h
  cases hd : D[y.q]? with
  | none => rfl
  | some d =>
    rw [hd] at h
    simp only [Option.getD_some] at h
    simp only [decide_eq_false_iff_not, Int.not_le]
    omega

/-- What membership in `invalidating` says. -/
theorem inv_mem {σ : RState C} {x : InstId} {cmds : List C} {deps : List Int}
    {k : Nat × Nat × Nat} (h : k ∈ invalidating σ x cmds deps) :
    ∃ o, σ.inst ⟨k.1, k.2.1⟩ = some o ∧ k.2.2 = o.status ∧ ¬ (k.1 = x.q ∧ k.2.1 = x.i) ∧
      deps.getD k.1 (-1) + 1 ≤ (k.2.1 : Int) ∧
      ((stCOMMITTED ≤ o.status ∧ ∃ oc, o.cmds = some oc ∧ isNop oc = false ∧
          conflictBatch oc cmds = true ∧ inDeps o.deps x = false) ∨
        (¬ stCOMMITTED ≤ o.status ∧ ∃ ic, o.initCmds = some ic ∧ conflictBatch ic cmds = true ∧
          inDeps (o.initDeps.getD []) x = false)) := by
  unfold invalidating at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, List.mem_filter,
    decide_eq_true_eq] at h
  obtain ⟨q, -, i, ⟨-, hi⟩, hk⟩ := h
  split at hk
  · cases hk
  next hne =>
  split at hk
  · cases hk
  next o ho =>
  by_cases hs : stCOMMITTED ≤ o.status
  · simp only [ge_iff_le, hs, ↓reduceIte] at hk
    cases hoc : o.cmds with
    | none => simp [hoc] at hk
    | some oc =>
      simp only [hoc] at hk
      split at hk
      · next hadd =>
        cases hk
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hadd
        exact ⟨o, ho, rfl, hne, hi, Or.inl ⟨hs, oc, hoc, hadd.1.1, hadd.1.2, hadd.2⟩⟩
      · cases hk
  · simp only [ge_iff_le, hs, ↓reduceIte] at hk
    cases hic : o.initCmds with
    | none => simp [hic] at hk
    | some ic =>
      simp only [hic] at hk
      split at hk
      · next hadd =>
        cases hk
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hadd
        exact ⟨o, ho, rfl, hne, hi, Or.inr ⟨hs, ic, hic, hadd.1, hadd.2⟩⟩
      · cases hk

/-- **The core**: a validation from a state agreeing with `p`'s off `x` reports sound entries. -/
theorem core {S : Sys C} (hR : Reachable S) {p : Nat} {x : InstId} {σ0 : RState C}
    (hF : Fx x (S.rs p) σ0) (c : List C) (D : List Int) :
    ∀ k ∈ invalidating σ0 x c D, KS S x c D k := by
  intro k hk
  obtain ⟨o, ho, hst, hne, hge, hadd⟩ := inv_mem hk
  have hyx : (⟨k.1, k.2.1⟩ : InstId) ≠ x := fun h => by subst h; exact hne ⟨rfl, rfl⟩
  have ho' : (S.rs p).inst ⟨k.1, k.2.1⟩ = some o := by rw [← hF.1 _ hyx]; exact ho
  refine ⟨hyx, inDeps_false_of hge, fun hc => ?_, fun hc => ?_⟩
  · rcases hadd with ⟨hs, oc, hoc, h1, h2, h3⟩ | ⟨hs, -⟩
    · have hcom := (commitEv_reachable S hR p _ o ho').2 hs
      refine ⟨o.vbal, valOf o, Or.inr ⟨p, hcom⟩, ?_, ?_, ?_⟩
      · simp only [valOf, hoc, Option.getD_some]; exact h1
      · simp only [valOf, hoc, Option.getD_some]; exact h2
      · exact h3
    · rw [hst] at hc; exact absurd hc hs
  · rcases hadd with ⟨hs, -⟩ | ⟨hs, ic, hic, h2, h3⟩
    · rw [hst] at hc; exact absurd hs (Nat.not_le.mpr hc)
    · have hne' : o.initCmds ≠ none := by rw [hic]; exact Option.some_ne_none _
      obtain ⟨d, hd⟩ := opt_some_of_ne (isInv_reachable S hR p _ o ho' hne')
      obtain ⟨ic', hic', hpv⟩ := initRec_reachable S hR p _ o d ho' hd
      rw [hic] at hic'
      cases hic'
      obtain ⟨v, hv⟩ := ownInit_of S hR hpv
      refine ⟨ic, o.initSeq, d, ⟨_, v, _, hv⟩, h2, ?_⟩
      rw [hd] at h3; exact h3

theorem VSInv.apply {S T : Sys C} (hR : Reachable S) (hI : VSInv S) (hTe : T.evs = S.evs)
    (hTs : T.sent = S.sent) (i : Nat) (σ : RState C) (os : List (Out C))
    (hvo : VO (S.rs i) os) : VSInv (T.apply i σ os) := by
  have hev : ∀ a ∈ S.evs, a ∈ (T.apply i σ os).evs := by
    intro a ha; rw [Sys.apply_evs, hTe]; exact List.mem_append_left _ ha
  have hsent : ∀ a ∈ S.sent, a ∈ (T.apply i σ os).sent := by
    intro a ha; rw [Sys.apply_sent, hTs]; exact List.mem_append_left _ ha
  intro p x b c s D inv h k hk
  rcases mem_apply_evs' hTe h with h | ⟨rfl, ho⟩
  · exact (hI _ _ _ _ _ _ _ h k hk).mono hev hsent
  · rcases hvo with hnv | ⟨x0, A, B, b0, c0, s0, D0, σ0, hF, hos, hA, hB⟩
    · exact absurd (hnv _ ho) (by simp [Ev.isV])
    have hmid : Ev.validated x b c s D inv =
        Ev.validated x0 b0 c0 s0 D0 (invalidating σ0 x0 c0 D0) := by
      rw [hos] at ho
      rcases List.mem_append.mp ho with h | h
      · have := hA _ h; simp [Out.regOf, Ev.regOf] at this
      · rcases List.mem_cons.mp h with h | h
        · cases h; rfl
        · have := hB _ h; simp [Out.regOf, Ev.regOf] at this
    cases hmid
    exact (core hR hF c D k hk).mono hev hsent

theorem vsInv_step {S S' : Sys C} (hR : Reachable S) (hI : VSInv S) (hs : Step S S') :
    VSInv S' := by
  cases hs with
  | propose i alive props _ _ _ =>
    exact VSInv.apply hR hI rfl rfl i _ _ (Or.inl (hPropose_nv (S.rs i) alive props))
  | deliver fr to alive m rest _ _ =>
    refine VSInv.apply hR hI (T := { S with net := upd S.net fr (upd (S.net fr) to rest) }) rfl rfl
      to _ _ ?_
    show VO (S.rs to) (hMsg (S.rs to) alive m).2
    cases m with
    | prepare pm => exact VO.of_nr (hPrepare_nr _ pm)
    | prepareReply pm => exact hPrepareReply_vo _ alive pm
    | preAccept pm => exact Or.inl (hPreAccept_nv _ pm)
    | preAcceptReply pm => exact VO.of_nr (hPreAcceptReply_nr _ alive pm)
    | accept am => exact VO.of_nr (hAccept_nr _ am)
    | acceptReply am => exact VO.of_nr (hAcceptReply_nr _ alive am)
    | commit am => exact VO.of_nr (hCommit_nr _ alive am)
    | validate am => exact hValidate_vo _ am
    | validateOK vm => exact VO.of_nr (hValidateOK_nr _ alive vm)
    | waiting w => exact VO.of_nr (hWaiting_nr _ alive w)
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ => exact VSInv.apply hR hI rfl rfl i _ _ (VO.of_nr (hRecover_nr _ alive x))
  | beLeader i _ => exact hI

theorem vsInv_init (t : Bool) : VSInv (Sys.init (C := C) t) := by
  intro p x b c s D inv h
  simp [Sys.init] at h

end VSd

/-- **Every validation's report is sound** (`VSd.KS`). -/
theorem vsInv_reachable : ∀ S : Sys C, Reachable S → VSd.VSInv S :=
  reachable_induction _ VSd.vsInv_init (fun _ _ hR hI hs => VSd.vsInv_step hR hI hs)

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

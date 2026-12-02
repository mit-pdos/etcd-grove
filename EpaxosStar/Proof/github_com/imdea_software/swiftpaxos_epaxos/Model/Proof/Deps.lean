/-
**A-deps** (notes/epaxos-optimized-quorum-plan.md §11.2, §11.5 item 4): every pre-accept event
`preAccepted x b c s d v` has its initial deps `d` and its reported deps `v.deps` of length `n` with
entries `≥ -1` (`DOk`), and `d ⊑ v.deps` pointwise (`DLe`); every PreAccept sent has deps of length
`n` with entries `≥ -1`.

Why: only `startPhase1` and `hPreAccept` log a pre-accept. The first reports `updateAttributes` of
`nilDeps`, the second `updateAttributes` of a PreAccept's deps, which are its owner's own initial
deps (`InitInv`, `Unique.lean`); `updateAttributes` keeps the length and only raises entries (each
`raise` writes `deps[q] := d` only when `d > deps[q]`).

Also here, for `Cover.lean`: `updateAttributes` as two folds over named row and command steps
(`uaRow`, `uaSeq`), the fold lemmas (`foldl_rel`, `foldl_hit`), and per step the pre-accept events'
provenance (`PAOK`: the reported deps are `updateAttributes` over the stepping replica's conflicts
map; `PAOne`: one pre-accepted instance per step), `step_evs`.

Not here (a finding): "the same lengths for every deps of a message" is false as worded: a RecoverOK
of an instance at status NONE reports `deps = initDeps = []` (`newInstanceDefault`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Unique

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

open EpCmd

/-! ## Dependency vectors -/

/-- `d ⊑ d'` pointwise (an index out of range reads `-1`, as `getD` and the code's loops do). -/
def DLe (d d' : List Int) : Prop := ∀ j, d.getD j (-1) ≤ d'.getD j (-1)

/-- A well-formed dependency vector: `n` entries, each `≥ -1`. -/
def DOk (d : List Int) : Prop := d.length = nR ∧ ∀ j, -1 ≤ d.getD j (-1)

/-- A pre-accept's initial and reported deps: both well formed, the first below the second. -/
def DEv (d d' : List Int) : Prop := DOk d ∧ DOk d' ∧ DLe d d'

theorem DLe.refl (d : List Int) : DLe d d := fun _ => Int.le_refl _

theorem getD_set (l : List Int) (q : Nat) (a : Int) (j : Nat) :
    (l.set q a).getD j (-1) = if j = q ∧ q < l.length then a else l.getD j (-1) := by
  induction l generalizing q j with
  | nil => simp
  | cons h t ih =>
    cases q with
    | zero =>
      cases j with
      | zero => simp
      | succ j => simp
    | succ q =>
      cases j with
      | zero => simp
      | succ j =>
        have := ih q j
        simp only [List.set_cons_succ, List.length_cons, Nat.add_right_cancel_iff,
          Nat.add_lt_add_iff_right] at this ⊢
        simpa using this

theorem dok_nilDeps : DOk (nilDeps : List Int) := by
  refine ⟨by simp [nilDeps], fun j => ?_⟩
  unfold nilDeps
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

/-! ## `updateAttributes`: only raises -/

/-- The relation every `raise` keeps: same length, pointwise rise. -/
def URel (sd sd' : Int × List Int) : Prop := sd'.2.length = sd.2.length ∧ DLe sd.2 sd'.2

theorem URel.refl (sd : Int × List Int) : URel sd sd := ⟨rfl, DLe.refl _⟩

theorem URel.trans {a b c : Int × List Int} (h1 : URel a b) (h2 : URel b c) : URel a c :=
  ⟨h2.1.trans h1.1, fun j => Int.le_trans (h1.2 j) (h2.2 j)⟩

theorem raise_urel (σ : RState C) (q : Nat) (d : Int) (sd : Int × List Int) :
    URel sd (raise σ q d sd) := by
  obtain ⟨seq, deps⟩ := sd
  unfold raise
  dsimp only
  split
  · rename_i hgt
    refine ⟨by simp, fun j => ?_⟩
    dsimp only
    rw [getD_set]
    split
    · rename_i hj
      obtain ⟨rfl, -⟩ := hj
      exact Int.le_of_lt hgt
    · exact Int.le_refl _
  · exact URel.refl _

theorem raise_hit (σ : RState C) (q : Nat) (d : Int) (sd : Int × List Int) (hq : q < sd.2.length) :
    d ≤ (raise σ q d sd).2.getD q (-1) := by
  obtain ⟨seq, deps⟩ := sd
  unfold raise
  dsimp only at hq ⊢
  split
  · dsimp only
    rw [getD_set]
    simp [hq]
  · rename_i hng
    simp only at hng ⊢
    omega

theorem foldl_rel {α β : Type} (R : β → β → Prop) (hrefl : ∀ b, R b b)
    (htrans : ∀ a b c, R a b → R b c → R a c) (f : β → α → β) (hf : ∀ b a, R b (f b a)) :
    ∀ (l : List α) (b : β), R b (l.foldl f b) := by
  intro l
  induction l with
  | nil => intro b; exact hrefl b
  | cons a l ih => intro b; exact htrans _ _ _ (hf b a) (ih (f b a))

theorem foldl_hit {α β : Type} (R : β → β → Prop) (G : β → Prop) (hrefl : ∀ b, R b b)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hG : ∀ b b', G b → R b b' → G b')
    (f : β → α → β) (hf : ∀ b a, R b (f b a)) (a0 : α) :
    ∀ (l : List α) (b0 : β), a0 ∈ l → (∀ b, R b0 b → G (f b a0)) → G (l.foldl f b0) := by
  intro l
  induction l with
  | nil => intro b0 h; cases h
  | cons a l ih =>
    intro b0 hmem hhit
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hG _ _ (hhit b0 (hrefl b0)) (foldl_rel R hrefl htrans f hf l _)
    · exact ih (f b0 a) hmem (fun b hb => hhit b (htrans _ _ _ (hf b0 a) hb))

/-- The key entry's raise of `updateAttributes`'s inner loop. -/
def kRaise (σ : RState C) (q : Nat) (sd : Int × List Int) (c : C) : Int × List Int :=
  match keyCand σ q c with
  | some d => raise σ q d sd
  | none => sd

/-- The scan/put candidate of `updateAttributes`'s inner loop. -/
def d2Of (σ : RState C) (q : Nat) (c : C) : Int :=
  if isScan c then lastOf σ q isPut else if isPut c then lastOf σ q isScan else -1

/-- One step of `updateAttributes`'s inner loop (row `q`, command `c`). -/
def uaRow (σ : RState C) (q : Nat) (sd : Int × List Int) (c : C) : Int × List Int :=
  raise σ q (d2Of σ q c) (kRaise σ q sd c)

/-- One step of `updateAttributes`'s `maxSeqPerKey` loop. -/
def uaSeq (σ : RState C) : Int × List Int → C → Int × List Int :=
  fun (seq, deps) c => match maxSeqKey σ c with
    | some s => (if seq ≤ s then s + 1 else seq, deps)
    | none => (seq, deps)

/-- `updateAttributes`'s loops over rows and commands. -/
def uaPre (σ : RState C) (cmds : List C) (seq : Int) (deps : List Int) : Int × List Int :=
  (List.range nR).foldl (fun sd q => cmds.foldl (uaRow σ q) sd) (seq, deps)

theorem ua_eq (σ : RState C) (cmds : List C) (seq : Int) (deps : List Int) :
    updateAttributes σ cmds seq deps = cmds.foldl (uaSeq σ) (uaPre σ cmds seq deps) := rfl

theorem kRaise_urel (σ : RState C) (q : Nat) (sd : Int × List Int) (c : C) :
    URel sd (kRaise σ q sd c) := by
  unfold kRaise
  split
  · exact raise_urel ..
  · exact URel.refl _

theorem uaRow_urel (σ : RState C) (q : Nat) (sd : Int × List Int) (c : C) :
    URel sd (uaRow σ q sd c) :=
  (kRaise_urel σ q sd c).trans (raise_urel ..)

theorem uaSeq_snd (σ : RState C) (sd : Int × List Int) (c : C) : (uaSeq σ sd c).2 = sd.2 := by
  obtain ⟨s, d⟩ := sd
  unfold uaSeq
  dsimp only
  split <;> rfl

theorem ua_snd (σ : RState C) (cmds : List C) (seq : Int) (deps : List Int) :
    (updateAttributes σ cmds seq deps).2 = (uaPre σ cmds seq deps).2 := by
  rw [ua_eq]
  exact foldl_rel (fun a b : Int × List Int => b.2 = a.2) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h2.trans h1) (uaSeq σ) (uaSeq_snd σ) cmds _

theorem uaPre_urel (σ : RState C) (cmds : List C) (seq : Int) (deps : List Int) :
    URel (seq, deps) (uaPre σ cmds seq deps) :=
  foldl_rel URel URel.refl (fun _ _ _ => URel.trans) _
    (fun sd q => foldl_rel URel URel.refl (fun _ _ _ => URel.trans) (uaRow σ q) (uaRow_urel σ q)
      cmds sd) _ _

/-- `updateAttributes` keeps a well-formed vector well formed and only raises it. -/
theorem ua_dok (σ : RState C) (cmds : List C) (seq : Int) {deps : List Int} (h : DOk deps) :
    DOk (updateAttributes σ cmds seq deps).2 ∧ DLe deps (updateAttributes σ cmds seq deps).2 := by
  rw [ua_snd]
  have hu := uaPre_urel σ cmds seq deps
  exact ⟨⟨hu.1.trans h.1, fun j => Int.le_trans (h.2 j) (hu.2 j)⟩, hu.2⟩

/-! ## The pre-accept events of a step -/

/-- The pre-accept events among the outputs `os` of a step of the replica in state `τ`: well-formed
deps, the reported ones `updateAttributes` of well-formed ones over `τ`'s conflicts map. -/
def PAOK (τ : RState C) (os : List (Out C)) : Prop :=
  ∀ x b c s d v, Out.ev (Ev.preAccepted x b c s d v) ∈ os →
    DEv d v.deps ∧ ∃ (σ : RState C) (s0 : Int) (d0 : List Int), σ.regs = τ.regs ∧ DOk d0 ∧
      v.deps = (updateAttributes σ c s0 d0).2

/-- The pre-accept events among `os` are of one instance. -/
def PAOne (os : List (Out C)) : Prop :=
  ∀ x b c s d v x' b' c' s' d' v', Out.ev (Ev.preAccepted x b c s d v) ∈ os →
    Out.ev (Ev.preAccepted x' b' c' s' d' v') ∈ os → x = x'

theorem paok_noPA {τ : RState C} {B : Nat → Int} {os : List (Out C)} (h : ∀ o ∈ os, OutOK B o) :
    PAOK τ os ∧ PAOne os := by
  refine ⟨fun x b c s d v ho => ?_, fun x b c s d v x' b' c' s' d' v' ho _ => ?_⟩
  · have := (h _ ho).2; simp [Ev.isPA] at this
  · have := (h _ ho).2; simp [Ev.isPA] at this

theorem paok_nil {τ : RState C} : PAOK τ [] ∧ PAOne ([] : List (Out C)) :=
  ⟨fun _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ _ _ _ _ _ _ _ h => (nomatch h)⟩

theorem mem_ev_sendAll {e E : Ev C} {to : List Nat} {m : Msg C}
    (h : Out.ev e ∈ Out.ev E :: sendAll to m) : e = E := by
  rcases List.mem_cons.mp h with h | h
  · cases h; rfl
  · obtain ⟨q, _, hq⟩ := mem_sendAll.mp h; cases hq

theorem mem_ev_pair {e E : Ev C} {q : Nat} {m : Msg C} (h : Out.ev e ∈ [Out.ev E, Out.send q m]) :
    e = E := by
  simp only [List.mem_cons, Out.ev.injEq, reduceCtorEq, List.not_mem_nil, or_false] at h
  exact h

theorem dp_bumpRecv_regs (σ : RState C) (b : Int) : (σ.bumpRecv b).regs = σ.regs := by
  unfold RState.bumpRecv; split <;> rfl

theorem dp_bumpCrt_regs (σ : RState C) (q : Nat) (n : Int) : (σ.bumpCrt q n).regs = σ.regs := by
  unfold RState.bumpCrt; split <;> rfl

theorem dp_getOrDefault_regs (σ : RState C) (x : InstId) : (getOrDefault σ x).1.regs = σ.regs := by
  unfold getOrDefault; split <;> rfl

theorem hPropose_paok (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    PAOK τ (hPropose τ alive props).2 ∧ PAOne (hPropose τ alive props).2 := by
  unfold hPropose
  split
  · exact paok_nil
  · unfold startPhase1
    dsimp only
    refine ⟨fun x b c s d v h => ?_, fun x b c s d v x' b' c' s' d' v' h h' => ?_⟩
    · have he := mem_ev_sendAll h
      simp only [Ev.preAccepted.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      refine ⟨⟨?pk1, ?pk2, DLe.refl _⟩, _, _, _, ?hpreg, dok_nilDeps, rfl⟩
      case pk1 => exact (ua_dok _ _ _ dok_nilDeps).1
      case pk2 => exact (ua_dok _ _ _ dok_nilDeps).1
      case hpreg => rfl
    · have he := mem_ev_sendAll h
      have he' := mem_ev_sendAll h'
      rw [← he'] at he
      simp only [Ev.preAccepted.injEq] at he
      exact he.1

theorem hPreAccept_paok (τ : RState C) (m : PreAccept C) (hm : DOk m.deps) :
    PAOK τ (hPreAccept τ m).2 ∧ PAOne (hPreAccept τ m).2 := by
  unfold hPreAccept
  dsimp only
  split
  · exact paok_nil
  · refine ⟨fun x b c s d v h => ?_, fun x b c s d v x' b' c' s' d' v' h h' => ?_⟩
    · have he := mem_ev_pair h
      simp only [Ev.preAccepted.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      refine ⟨⟨hm, ?qk1, ?qk2⟩, _, _, _, ?hpreg2, hm, rfl⟩
      case qk1 => exact (ua_dok _ _ _ hm).1
      case qk2 => exact (ua_dok _ _ _ hm).2
      case hpreg2 => rw [dp_getOrDefault_regs, dp_bumpCrt_regs, dp_bumpRecv_regs]
    · have he := mem_ev_pair h
      have he' := mem_ev_pair h'
      rw [← he'] at he
      simp only [Ev.preAccepted.injEq] at he
      exact he.1

/-! ## The system invariant -/

/-- **A-deps**, the pre-accept events. -/
def DepsInv (S : Sys C) : Prop :=
  ∀ p x b c s d v, (p, Ev.preAccepted x b c s d v) ∈ S.evs → DEv d v.deps

/-- A PreAccept sent carries its owner's initial deps (`InitInv`), so well-formed ones. -/
theorem preAccept_dok {S : Sys C} (hR : Reachable S) (hD : DepsInv S) {fr to : Nat}
    {m : PreAccept C} (h : (fr, to, Msg.preAccept m) ∈ S.sent) : DOk m.deps := by
  obtain ⟨v, hv⟩ := (initInv_reachable S hR).msg fr to _ h
  exact (hD _ _ _ _ _ _ _ hv).1

theorem mem_apply_evs' {S T : Sys C} (hT : T.evs = S.evs) {i : Nat} {σ : RState C}
    {os : List (Out C)} {p : Nat} {e : Ev C} (h : (p, e) ∈ (T.apply i σ os).evs) :
    (p, e) ∈ S.evs ∨ (p = i ∧ Out.ev e ∈ os) := by
  rw [← hT]; exact mem_apply_evs.mp h

/-- A step's events: none new, or those of one replica `i`'s outputs `os`, which are `PAOK` and
`PAOne`. -/
theorem step_evs {S S' : Sys C} (hR : Reachable S) (hD : DepsInv S) (hs : Step S S') :
    (∀ p e, (p, e) ∈ S'.evs → (p, e) ∈ S.evs) ∨
    ∃ i os, (∀ p e, (p, e) ∈ S'.evs → (p, e) ∈ S.evs ∨ (p = i ∧ Out.ev e ∈ os)) ∧
      PAOK (S.rs i) os ∧ PAOne os := by
  have hN := namesInv_reachable S hR
  cases hs with
  | propose i alive props _ _ _ =>
    exact Or.inr ⟨i, _, fun p e h => mem_apply_evs.mp h, hPropose_paok (S.rs i) alive props⟩
  | deliver fr to alive m rest _ hnet =>
    have hmem : (fr, to, m) ∈ S.sent :=
      (ballotInv_reachable S hR).net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    refine Or.inr ⟨to, (hMsg (S.rs to) alive m).2, fun p e h =>
      mem_apply_evs' (T := { S with net := upd S.net fr (upd (S.net fr) to rest) }) rfl h, ?_⟩
    cases m
    case preAccept pm => exact hPreAccept_paok (S.rs to) pm (preAccept_dok hR hD hmem)
    all_goals exact paok_noPA (hMsg_nk (hN.st to) alive _ (hN.msg fr to _ hmem)
      (fun _ h => by cases h)).2
  | lose fr to m rest _ => exact Or.inl (fun p e h => h)
  | recover i alive x _ _ hx =>
    exact Or.inr ⟨i, _, fun p e h => mem_apply_evs.mp h,
      paok_noPA (hRecover_nk (hN.st i) alive x (Int.le_trans hx ((hN.st i).2 x.q))).2⟩
  | beLeader i _ => exact Or.inl (fun p e h => h)

theorem depsInv_step {S S' : Sys C} (hR : Reachable S) (hD : DepsInv S) (hs : Step S S') :
    DepsInv S' := by
  rcases step_evs hR hD hs with he | ⟨i, os, he, hok, -⟩
  · intro p x b c s d v h
    exact hD p x b c s d v (he _ _ h)
  · intro p x b c s d v h
    rcases he _ _ h with h | ⟨-, ho⟩
    · exact hD p x b c s d v h
    · exact (hok _ _ _ _ _ _ ho).1

theorem depsInv_reachable : ∀ S : Sys C, Reachable S → DepsInv S :=
  reachable_induction _ (fun t p x b c s d v h => by simp [Sys.init] at h)
    (fun S _ hR hD hs => depsInv_step hR hD hs)

/-- **A-deps** (§11.2): a pre-accept's initial deps are below its reported deps pointwise, both of
length `n`, with entries `≥ -1`. -/
theorem deps_reachable (S : Sys C) (hR : Reachable S) {p : Nat} {x : InstId} {b : Int}
    {c : List C} {s : Int} {d : List Int} {v : Val C}
    (h : evAt S p (.preAccepted x b c s d v)) :
    DLe d v.deps ∧ d.length = nR ∧ v.deps.length = nR ∧
      (∀ j, -1 ≤ d.getD j (-1)) ∧ ∀ j, -1 ≤ v.deps.getD j (-1) := by
  obtain ⟨h1, h2, h3⟩ := depsInv_reachable S hR p x b c s d v h
  exact ⟨h3, h1.1, h2.1, h1.2, h2.2⟩

/-- A-deps on PreAccepts: every PreAccept sent has deps of length `n` with entries `≥ -1`. -/
theorem preAcceptDeps_reachable (S : Sys C) (hR : Reachable S) {fr to : Nat} {m : PreAccept C}
    (h : (fr, to, Msg.preAccept m) ∈ S.sent) : DOk m.deps :=
  preAccept_dok hR (depsInv_reachable S hR) h

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

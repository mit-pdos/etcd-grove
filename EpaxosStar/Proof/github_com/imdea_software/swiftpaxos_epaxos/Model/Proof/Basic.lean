/-
Basic facts for M2's invariant proofs (notes/epaxos-optimized-quorum-plan.md §11): `upd`, the effect
of `Sys.apply` field by field, its composition (`apply_apply`: a handler made of several atoms is the
atoms applied in turn, §11.3), and the history's growth along `Step`/`Reach`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Sys

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-! ## `upd` -/

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    upd f a b a = b := by simp [upd]

theorem upd_apply {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (a' : α) :
    upd f a b a' = if a' = a then b else f a' := rfl

@[simp] theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (a' : α)
    (h : a' ≠ a) : upd f a b a' = f a' := by simp [upd, h]

@[simp] theorem upd_upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b c : β) :
    upd (upd f a b) a c = upd f a c := by
  funext a'; by_cases h : a' = a <;> simp [upd, h]

@[simp] theorem upd_eta {α β : Type} [DecidableEq α] (f : α → β) (a : α) :
    upd f a (f a) = f := by
  funext a'; by_cases h : a' = a <;> simp [upd, h]


/-! ## `Picked`: a message taken out of a stream -/

namespace Picked

variable {α : Type} {l rest : List α} {m : α}

theorem head (r : List α) (m : α) : Picked (m :: r) m r := ⟨[], r, rfl, rfl⟩

theorem mem (h : Picked l m rest) : m ∈ l := by
  obtain ⟨l1, l2, rfl, -⟩ := h; simp

theorem sub (h : Picked l m rest) : List.Sublist rest l := by
  obtain ⟨l1, l2, rfl, rfl⟩ := h
  exact List.Sublist.append_left (List.sublist_cons_self _ _) _

theorem mem_rest (h : Picked l m rest) {a : α} (ha : a ∈ rest) : a ∈ l := h.sub.subset ha

theorem countP (h : Picked l m rest) (p : α → Bool) :
    l.countP p = rest.countP p + if p m then 1 else 0 := by
  obtain ⟨l1, l2, rfl, rfl⟩ := h
  simp only [List.countP_append, List.countP_cons]; omega

/-- Taking the picked message out of `net fr to` leaves every stream a sublist of the old one. -/
theorem net_sub {net : Nat → Nat → List α} {fr to : Nat} (h : Picked (net fr to) m rest)
    (a c : Nat) : List.Sublist (upd net fr (upd (net fr) to rest) a c) (net a c) := by
  by_cases ha : a = fr
  · subst ha
    by_cases hc : c = to
    · subst hc; simp only [upd_same]; exact h.sub
    · simp [upd_other _ _ _ _ hc]
  · simp [upd_other _ _ _ _ ha]

theorem net_mem {net : Nat → Nat → List α} {fr to : Nat} (h : Picked (net fr to) m rest)
    {a c : Nat} {x : α} (hx : x ∈ upd net fr (upd (net fr) to rest) a c) : x ∈ net a c :=
  (h.net_sub a c).subset hx

end Picked

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-! ## Outputs -/

/-- The message an output sends, with its destination. -/
def Out.sendOf : Out C → Option (Nat × Msg C)
  | .send to m => some (to, m)
  | _ => none

/-- The message an output sends to `to`. -/
def Out.sendTo (to : Nat) : Out C → Option (Msg C)
  | .send t m => if t = to then some m else none
  | _ => none

/-- The event an output logs. -/
def Out.evOf : Out C → Option (Ev C)
  | .ev e => some e
  | _ => none

/-- The proposal an output re-proposes. -/
def Out.repOf : Out C → Option (Proposal C)
  | .repropose p => some p
  | _ => none

/-- One output applied (the body of `Sys.apply`'s fold). -/
def Sys.emit (i : Nat) (S : Sys C) (o : Out C) : Sys C :=
  match o with
  | .send to m => { S with net := upd S.net i (upd (S.net i) to (S.net i to ++ [m])),
                           sent := S.sent ++ [(i, to, m)] }
  | .repropose p => { S with reproposed := S.reproposed ++ [(i, p)] }
  | .ev e => { S with evs := S.evs ++ [(i, e)] }

namespace Sys

theorem ext' {S T : Sys C} (h1 : S.rs = T.rs) (h2 : S.net = T.net) (h3 : S.sent = T.sent)
    (h4 : S.evs = T.evs) (h5 : S.reproposed = T.reproposed) : S = T := by
  cases S; cases T; simp_all

theorem apply_eq (S : Sys C) (i : Nat) (σ : RState C) (os : List (Out C)) :
    S.apply i σ os = os.foldl (emit i) { S with rs := upd S.rs i σ } := by
  unfold Sys.apply emit; rfl

theorem foldl_emit_rs (os : List (Out C)) (S : Sys C) (i : Nat) :
    (os.foldl (emit i) S).rs = S.rs := by
  induction os generalizing S with
  | nil => rfl
  | cons o os ih => rw [List.foldl_cons, ih]; cases o <;> rfl

theorem foldl_emit_sent (os : List (Out C)) (S : Sys C) (i : Nat) :
    (os.foldl (emit i) S).sent =
      S.sent ++ os.filterMap (fun o => (Out.sendOf o).map (fun tm => (i, tm.1, tm.2))) := by
  induction os generalizing S with
  | nil => simp
  | cons o os ih => rw [List.foldl_cons, ih]; cases o <;> simp [emit, Out.sendOf]

theorem foldl_emit_evs (os : List (Out C)) (S : Sys C) (i : Nat) :
    (os.foldl (emit i) S).evs = S.evs ++ os.filterMap (fun o => (Out.evOf o).map (i, ·)) := by
  induction os generalizing S with
  | nil => simp
  | cons o os ih => rw [List.foldl_cons, ih]; cases o <;> simp [emit, Out.evOf]

theorem foldl_emit_reproposed (os : List (Out C)) (S : Sys C) (i : Nat) :
    (os.foldl (emit i) S).reproposed =
      S.reproposed ++ os.filterMap (fun o => (Out.repOf o).map (i, ·)) := by
  induction os generalizing S with
  | nil => simp
  | cons o os ih => rw [List.foldl_cons, ih]; cases o <;> simp [emit, Out.repOf]

theorem foldl_emit_net (os : List (Out C)) (S : Sys C) (i fr to : Nat) :
    (os.foldl (emit i) S).net fr to =
      S.net fr to ++ (if fr = i then os.filterMap (Out.sendTo to) else []) := by
  induction os generalizing S with
  | nil => by_cases h : fr = i <;> simp [h]
  | cons o os ih =>
    rw [List.foldl_cons, ih]
    cases o with
    | send t m =>
      by_cases h : fr = i
      · subst h; by_cases ht : to = t
        · subst ht; simp [emit, Out.sendTo]
        · simp [emit, Out.sendTo, ht, Ne.symm ht]
      · simp [emit, h]
    | _ => by_cases h : fr = i <;> simp [emit, Out.sendTo, List.filterMap_cons, h]

section
variable (S : Sys C) (i : Nat) (σ : RState C) (os : List (Out C))

@[simp] theorem apply_rs : (S.apply i σ os).rs = upd S.rs i σ := by
  simp [apply_eq, foldl_emit_rs]
@[simp] theorem apply_sent : (S.apply i σ os).sent =
    S.sent ++ os.filterMap (fun o => (Out.sendOf o).map (fun tm => (i, tm.1, tm.2))) := by
  simp [apply_eq, foldl_emit_sent]
@[simp] theorem apply_evs : (S.apply i σ os).evs =
    S.evs ++ os.filterMap (fun o => (Out.evOf o).map (i, ·)) := by
  simp [apply_eq, foldl_emit_evs]
@[simp] theorem apply_reproposed : (S.apply i σ os).reproposed =
    S.reproposed ++ os.filterMap (fun o => (Out.repOf o).map (i, ·)) := by
  simp [apply_eq, foldl_emit_reproposed]
@[simp] theorem apply_net (fr to : Nat) : (S.apply i σ os).net fr to =
    S.net fr to ++ (if fr = i then os.filterMap (Out.sendTo to) else []) := by
  simp [apply_eq, foldl_emit_net]

end

/-- **Composition**: two atoms of one replica applied in turn are one application with the outputs
concatenated (§11.3). -/
theorem apply_apply (S : Sys C) (i : Nat) (σ₁ σ₂ : RState C) (o₁ o₂ : List (Out C)) :
    (S.apply i σ₁ o₁).apply i σ₂ o₂ = S.apply i σ₂ (o₁ ++ o₂) := by
  apply ext'
  · simp
  · funext fr to; by_cases h : fr = i <;> simp [h]
  · simp
  · simp
  · simp

/-- Applying nothing but the replica's own state leaves the system as it was. -/
theorem apply_self_nil (S : Sys C) (i : Nat) : S.apply i (S.rs i) [] = S := by
  apply ext'
  · simp
  · funext fr to; simp
  · simp
  · simp
  · simp

end Sys

/-! ## The history only grows -/

/-- `S'` extends `S`'s history: the messages sent, the events and the re-proposals. -/
structure Grows (S S' : Sys C) : Prop where
  sent : S.sent <+: S'.sent
  evs : S.evs <+: S'.evs
  reproposed : S.reproposed <+: S'.reproposed

theorem Grows.refl (S : Sys C) : Grows S S := ⟨List.prefix_refl _, List.prefix_refl _,
  List.prefix_refl _⟩

theorem Grows.trans {S S' S'' : Sys C} (h : Grows S S') (h' : Grows S' S'') : Grows S S'' :=
  ⟨h.sent.trans h'.sent, h.evs.trans h'.evs, h.reproposed.trans h'.reproposed⟩

theorem Grows.apply (S : Sys C) (i : Nat) (σ : RState C) (os : List (Out C)) :
    Grows S (S.apply i σ os) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [List.prefix_append]

theorem Step.grows {S S' : Sys C} (h : Step S S') : Grows S S' := by
  cases h <;> (refine ⟨?_, ?_, ?_⟩ <;> simp [List.prefix_append])

theorem Reach.grows {S S' : Sys C} (h : Reach S S') : Grows S S' := by
  induction h with
  | refl => exact Grows.refl _
  | step _ _ _ hs ih => exact ih.trans hs.grows

/-- Induction over the reachable systems: an invariant that holds initially and is preserved by
every step holds of every reachable system. -/
theorem reachable_induction (P : Sys C → Prop) (h0 : ∀ t, P (Sys.init t))
    (hs : ∀ S S', Reachable S → P S → Step S S' → P S') : ∀ S, Reachable S → P S := by
  intro S ⟨t, hr⟩
  induction hr with
  | refl => exact h0 t
  | step S₂ S₃ h₁ hst ih => exact hs S₂ S₃ ⟨t, h₁⟩ ih hst

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

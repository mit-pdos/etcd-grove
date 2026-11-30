/-
Lean-first (no Rocq counterpart).

# The refinement to Antithesis's binding: `readreq` and `read` (#33 parity B1)

`readreq` (`ReadAsked`, B 657-661): the binding appends the context with the chain's length as its
floor, which is within the committed log's length known now (C5: `chain` a prefix of `G.committed`),
keeping the last `MaxReads` (B 660); the view's `reads` (`ReadsIs`) follow it.

`read` (`ReadGiven`, B 663-667): the binding drops every request of the context and finds it stale if
one has a floor above the index; each floor is within the view's (`ReadsIs`), which the premise
bounds by the index. Both lists drop the same requests (their contexts agree, in order).

`ReadsIs` is read through `RRel`, the two lists element by element.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Recv

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open AntCheck

section reads
variable [GooseExts]

/-! ## The reads, element by element -/

/-- The binding's reads and the view's, element by element: the same context, the binding's floor
within the view's. -/
inductive RRel : List ReadRec → List (Str × Nat) → Prop
  | nil : RRel [] []
  | cons {x : ReadRec} {y : Str × Nat} {a : List ReadRec} {b : List (Str × Nat)} :
      x.ctx = y.1 → x.floor ≤ (y.2 : Int) → RRel a b → RRel (x :: a) (y :: b)

theorem RRel.toIs {a : List ReadRec} {b : List (Str × Nat)} (h : RRel a b) :
    a.map (·.ctx) = b.map (·.1) ∧
      ∀ (k : Nat) (x : ReadRec) (y : Str × Nat), a[k]? = some x → b[k]? = some y → x.floor ≤ (y.2 : Int) := by
  induction h with
  | nil => exact ⟨rfl, fun k x y hx _ => by simp at hx⟩
  | cons hc hf _ ih =>
    refine ⟨by simp only [List.map_cons, hc, ih.1], fun k x y hx hy => ?_⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx; subst hy; exact hf
    | succ k =>
      simp only [List.getElem?_cons_succ] at hx hy
      exact ih.2 k x y hx hy

theorem RRel.ofIs : ∀ {a : List ReadRec} {b : List (Str × Nat)},
    a.map (·.ctx) = b.map (·.1) →
    (∀ (k : Nat) (x : ReadRec) (y : Str × Nat), a[k]? = some x → b[k]? = some y → x.floor ≤ (y.2 : Int)) →
    RRel a b
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1
    refine .cons h1.1 (h2 0 x y rfl rfl) (RRel.ofIs h1.2 (fun k x' y' hx hy => h2 (k + 1) x' y' ?_ ?_))
    · simpa using hx
    · simpa using hy

theorem ReadsIs.rrel {S : State} {N : Nat} {n : Fin N} {v : NodeView} (h : ReadsIs S n v) :
    RRel (S.reads[n.val]!) v.reads :=
  RRel.ofIs h.1 h.2

theorem RRel.readsIs {S : State} {N : Nat} {n : Fin N} {v : NodeView} (h : RRel (S.reads[n.val]!) v.reads) :
    ReadsIs S n v :=
  h.toIs

theorem RRel.length {a : List ReadRec} {b : List (Str × Nat)} (h : RRel a b) : a.length = b.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem RRel.append {a : List ReadRec} {b : List (Str × Nat)} (h : RRel a b) {x : ReadRec}
    {y : Str × Nat} (hc : x.ctx = y.1) (hf : x.floor ≤ (y.2 : Int)) : RRel (a ++ [x]) (b ++ [y]) := by
  induction h with
  | nil => exact .cons hc hf .nil
  | cons h1 h2 _ ih => exact .cons h1 h2 ih

theorem RRel.drop1 {a : List ReadRec} {b : List (Str × Nat)} (h : RRel a b) : RRel (a.drop 1) (b.drop 1) := by
  cases h with
  | nil => exact .nil
  | cons _ _ h => simpa using h

theorem RRel.filter {a : List ReadRec} {b : List (Str × Nat)} (h : RRel a b) (c : Str) :
    RRel (a.filter (fun r => r.ctx != c)) (b.filter (fun p => decide (p.1 ≠ c))) := by
  induction h with
  | nil => exact .nil
  | @cons x y _ _ h1 h2 _ ih =>
    by_cases hx : x.ctx = c
    · have hy : y.1 = c := h1 ▸ hx
      simp only [List.filter_cons, hx, hy, bne_self_eq_false, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ite_false]
      exact ih
    · have hy : y.1 ≠ c := h1 ▸ hx
      have hb : (x.ctx != c) = true := bne_iff_ne.mpr hx
      simp only [List.filter_cons, hb, hy, ne_eq, not_false_eq_true, decide_true, ite_true]
      exact .cons h1 h2 ih

theorem RRel.trunc {a : List ReadRec} {b : List (Str × Nat)} (h : RRel a b) :
    RRel (readsTrunc a) (readsTrunc b) := by
  unfold readsTrunc
  rw [h.length]
  split
  · exact h.drop1
  · exact h

/-! ## The binding's steps -/

theorem filterM_pure_x {α : Type} (xs : List α) (p : α → Bool) :
    filterM xs (fun x => (Except.ok (p x) : EvalM Bool)) = .ok (xs.filter p) := by
  unfold filterM
  suffices h : ∀ acc : List α, xs.foldlM (fun out x => do if (← (Except.ok (p x) : EvalM Bool)) then pure (out ++ [x]) else pure out) acc = .ok (acc ++ xs.filter p) by simpa using h []
  induction xs with
  | nil => intro acc; simp; rfl
  | cons x xs ih =>
    intro acc
    rw [List.foldlM_cons]
    have e : ((do if (← (Except.ok (p x) : EvalM Bool)) then pure (acc ++ [x]) else pure acc) : EvalM (List α)) =
        .ok (if p x then acc ++ [x] else acc) := by cases p x <;> rfl
    rw [e, eok_bind, ih]
    cases hx : p x <;> simp [List.filter_cons, hx]

theorem anyM_false_x {α : Type} : ∀ (xs : List α) (f : α → EvalM Bool),
    (∀ x ∈ xs, f x = .ok false) → anyM xs f = .ok false
  | [], _, _ => rfl
  | x :: xs, f, h => by
    change (do if (← f x) then pure true else anyM xs f) = _
    rw [h x List.mem_cons_self, eok_bind]
    exact anyM_false_x xs f (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- What `ReadAsked` leaves (and `Step`'s `i`). -/
def askS (S : State) (n : Nat) (c : Str) : State :=
  { S with reads := S.reads.set n (readsTrunc (S.reads[n]! ++ [{ ctx := c, floor := S.chain.length }])),
           i := S.i + 1 }

/-- What `ReadGiven` leaves, no request stale (and `Step`'s `i`). -/
def givenS (S : State) (n : Nat) (c : Str) : State :=
  { S with reads := S.reads.set n ((S.reads[n]!).filter (fun r => r.ctx != c)), i := S.i + 1 }

theorem readreq_eq {R : RunCfg} {S : State} (n : Fin R.N) (c : Str) (hc : S.cfg = R.cfg) :
    S.step (evReadReq (nodeId n) c) = .ok (some (askS S n.val c)) := by
  unfold State.step
  simp (config := { decide := true }) only [evReadReq, idx_name hc, State.bind, State.readAsked, eok_bind,
    epure, ite_true, ite_false, need, Bool.false_eq_true]
  rfl

theorem read_eq {R : RunCfg} {S : State} (n : Fin R.N) (c : Str) (i : w64) (hc : S.cfg = R.cfg)
    (hst : ∀ r ∈ S.reads[n.val]!, r.ctx = c → r.floor ≤ uint.Z i) :
    S.step (evRead (nodeId n) c i) = .ok (some (givenS S n.val c)) := by
  unfold State.step
  simp (config := { decide := true }) only [evRead, idx_name hc, State.bind, State.readGiven, eok_bind,
    epure, ite_true, ite_false, need, Bool.false_eq_true]
  rw [filterM_pure_x, eok_bind, anyM_false_x]
  · rfl
  · intro r hr
    by_cases hx : r.ctx = c
    · have := hst r hr hx
      simp only [hx, beq_self_eq_true, andM_true]
      exact congrArg Except.ok (decide_eq_false (by omega))
    · have hb : (r.ctx == c) = false := beq_eq_false_iff_ne.mpr hx
      simp only [hb]
      rfl

/-! ## The statements -/

end reads

end AntSim
end EtcdGrove
end Perennial

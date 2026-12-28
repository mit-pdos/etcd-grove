/-
The compiled path patterns of the grpc gateway (`runtime/pattern.go`): `NewPattern`'s check of a
sequence of op codes, as a pure function (`patRun`). Lean-first (real start-up, 2026-12-24).
-/
module

public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove.gateway

/-- What `NewPattern`'s loop has built: the ops so far (code, operand), the variables' names, the
stack's depth now and at its deepest, the number of segments after a deep wildcard, and whether there was one. -/
structure PatSt where
  ops : List (w64 × w64) := []
  vars : List GoString := []
  stack : Nat := 0
  maxstack : Nat := 0
  tailLen : Nat := 0
  pushM : Bool := false

/-- An op added, with the stack's new depth. -/
def PatSt.emit (st : PatSt) (c x : w64) (stack : Nat) : PatSt :=
  { st with ops := st.ops ++ [(c, x)], stack, maxstack := max st.maxstack stack }

/-- A segment pushed: after a deep wildcard it counts in the fixed tail. -/
def PatSt.push (st : PatSt) (c x : w64) : PatSt :=
  { st.emit c x (st.stack + 1) with tailLen := if st.pushM then st.tailLen + 1 else st.tailLen }

/-- One op (code `c`, operand `x`) over the constant pool; `none` where `NewPattern` returns `ErrInvalidPattern`. -/
def patStep (pool : List GoString) (st : PatSt) (c x : w64) : Option PatSt :=
  if c = W64 0 then some st
  else if c = W64 1 then some (st.push c x)
  else if c = W64 3 then
    if st.pushM then none else some { st.emit c x (st.stack + 1) with pushM := true }
  else if c = W64 2 then
    if 0 ≤ sint.Z x ∧ sint.Z x < pool.length then some (st.push c x) else none
  else if c = W64 4 then
    if 0 < sint.Z x ∧ sint.Z x ≤ st.stack then some (st.emit c x (st.stack - sint.nat x + 1)) else none
  else if c = W64 5 then
    if 0 ≤ sint.Z x ∧ 0 < st.stack then
      match pool[sint.nat x]? with
      | some v => some { st.emit c (W64 st.vars.length) (st.stack - 1) with vars := st.vars ++ [v] }
      | none => none
    else none
  else none

/-- The op codes, each followed by its operand. -/
def patRun (pool : List GoString) : List w64 → PatSt → Option PatSt
  | [], st => some st
  | [_], _ => none
  | c :: x :: os, st => (patStep pool st c x).bind (patRun pool os)

/-- What `patRun` accepts has an even length. -/
theorem patRun_even {pool : List GoString} :
    ∀ {os : List w64} {st st' : PatSt}, patRun pool os st = some st' → os.length % 2 = 0
  | [], _, _, _ => rfl
  | [_], _, _, h => by simp [patRun] at h
  | _ :: _ :: os, _, _, h => by
    simp only [patRun, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    have := patRun_even h
    simp only [List.length_cons]; omega

/-- A successful step's counters grow by at most one. -/
theorem patStep_bound {pool : List GoString} {st st' : PatSt} {c x : w64} {n : Nat}
    (h : patStep pool st c x = some st') (hs : st.stack ≤ n) (hm : st.maxstack ≤ n)
    (ht : st.tailLen ≤ n) (hv : st.vars.length ≤ n) :
    st'.stack ≤ n + 1 ∧ st'.maxstack ≤ n + 1 ∧ st'.tailLen ≤ n + 1 ∧ st'.vars.length ≤ n + 1 := by
  unfold patStep at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       try simp only [PatSt.push, PatSt.emit, List.length_append, List.length_cons, List.length_nil]
       (try split) <;> omega)

end EtcdGrove.gateway
end Perennial

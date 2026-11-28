/-
kit.go's porcupine model step, pure (notes/dsv-hraft.md, "Appends"): the Go model's state `(L, P)` (kit.go's
`State{Log, Pend}`: the list's elements, the pending appends with their `At`; Go keeps a pending append's
element and `At`, `P.map pendA`), and `goStep`, kit.go's `step` on the decoded answer, with `split8` (`split8P`) and
the greedy `match` (`goMatch`) written as the Go code computes them. `ModelSet.lean` proves that `(L, P)`
brackets the model's set (`Sim`, `sim_step`); `ModelDefs.lean` that the Go code computes `goStep`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Kit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove EtcdGrove.linkv

section pure
variable [GooseExts]

/-- A bounded string: at most `outBound` bytes (an output's value, `HOut`). -/
abbrev StrB := {s : GoString // s.length ≤ outBound}

/-- An input's value (a put's element: what Go keeps of a pending append). -/
def pendV (i : HIn) : GoString := i.1.2.2

/-- A pending append of kit.go's model: its input, and its `At` (the list's length when it became
pending: it takes effect after the list's first `At` elements, if at all). -/
abbrev PendA := HIn × Nat

/-- What Go keeps of a pending append: its element and its `At` (kit.go's `pend{V, At}`). -/
def pendA (p : PendA) : GoString × Nat := (pendV p.1, p.2)

/-- `split8(v)`: `v` cut into its 8-byte elements, if its length is a multiple of 8. -/
def split8P (v : GoString) : Option (List GoString) :=
  if v.length % elemLen = 0 then
    some ((List.range (v.length / elemLen)).map (fun j => (v.drop (elemLen * j)).take elemLen))
  else none

/-- `match`'s loop on the rest `r` of the read's list, with `k` elements of `L` matched and the pending
appends `P` left: each element of `r` is the next element of `L` if equal, else the first pending
append of that element with `At ≤ k` (`findPend`), which leaves `P` (`erasePend`); `none` when neither.
Its result: the count of `L`'s elements matched, the pending appends left. -/
def matchLoop (L : List GoString) : Nat → List PendA → List GoString → Option (Nat × List PendA)
  | k, P, [] => some (k, P)
  | k, P, x :: r =>
    if L[k]? = some x then matchLoop L (k + 1) P r
    else match P.findIdx? (fun p => decide (pendV p.1 = x ∧ p.2 ≤ k)) with
      | some j => matchLoop L k (P.eraseIdx j) r
      | none => none

/-- `match(s, r)`: the read's list `r` is `L` with some pending appends inserted (`matchLoop`, all of
`L` matched); the next state: the list `r`, the pending appends left, each now at `At = |r|`. -/
def goMatch (L : List GoString) (P : List PendA) (r : List GoString) :
    Option (List GoString × List PendA) :=
  match matchLoop L 0 P r with
  | some (k, P') => if k = L.length then some (r, P'.map (fun p => (p.1, r.length))) else none
  | none => none

/-- **kit.go's `step`** on the decoded answer: its verdict and next state (`none`: it refuses). An
unknown put becomes pending at `At = |L|`, an unknown read changes nothing; a put answered `Out{}`
appends its element; a read answered `Found` with a list that `split8` cuts is `goMatch`'s. -/
def goStep (L : List GoString) (P : List PendA) (i : HIn) :
    Ans HOut → Option (List GoString × List PendA)
  | .err => if i.1.1 then some (L, P ++ [(i, L.length)]) else some (L, P)
  | .ok o =>
    if i.1.1 then (if o.1 = (false, []) then some (L ++ [pendV i], P) else none)
    else if o.1.1 = false then none
    else (split8P o.1.2).bind (goMatch L P)

/-- **The Go state's invariant** after at most `k` steps: the pending appends are puts, each `At`
within the list; the list's elements are 8 bytes; the list has at most `2 ^ 59 + k` elements (a read
sets it to an output's, at most `outBound / 8`; a put adds one), at most `k` pending appends. -/
def GoInv (k : Nat) (L : List GoString) (P : List PendA) : Prop :=
  (∀ x ∈ P, x.1.1.1 = true ∧ x.2 ≤ L.length) ∧ (∀ v ∈ L, v.length = elemLen) ∧
    L.length ≤ 2 ^ 59 + k ∧ P.length ≤ k

theorem goInv_init : GoInv 0 [] [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- **The Go step keeps the invariant**, one step more. -/
theorem goStep_ok {k : Nat} {L : List GoString} {P : List PendA} (h : GoInv k L P)
    {i : HIn} {o : Ans HOut} {L' : List GoString} {P' : List PendA}
    (hg : goStep L P i o = some (L', P')) : GoInv (k + 1) L' P' := by
  sorry -- hraft append: A2 (ModelStep's lemmas)

end pure

end github_com.hashicorp.raft.examples.hraftnet
end Perennial

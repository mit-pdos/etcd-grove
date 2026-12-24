/- Ownership of a Go container/list.List, including its sentinel links. -/
module

public import Proof.container.list.Base

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

abbrev Entry [GooseExts] := Loc × GoInterface

abbrev root (l : Loc) : Loc := structFieldRef List' go!"root" l

/-- One edge owns the forward link at its source and the reverse link at its target.
Even a self-loop uses two distinct fields. -/
def edge (q : Qp) (a b : Loc) : IProp GF :=
  iprop(a.[container.list.Element, go!"next"] ↦{DFrac.own q} b ∗ b.[container.list.Element, go!"prev"] ↦{DFrac.own q} a)

/-- The path from a to b, excluding both endpoints. Every interior element
belongs to l and carries the given interface value. -/
def path (l : Loc) (q : Qp) (a b : Loc) : List Entry → IProp GF
  | [] => edge q a b
  | (e, v) :: xs => iprop(edge q a e ∗ e.[container.list.Element, go!"list"] ↦{DFrac.own q} l ∗
      e.[container.list.Element, go!"Value"] ↦{DFrac.own q} v ∗ path l q e b xs)

/-- An initialized circular list in front-to-back order. The length fits a Go int.
The sentinel does not count as an element. -/
def ownList (l : Loc) (xs : List Entry) (q : Qp) : IProp GF :=
  iprop(⌜l ≠ null ∧ root (GF := GF) l ≠ null ∧ xs.length < 2 ^ 63 ∧
       (root (GF := GF) l :: xs.map Prod.fst).Nodup ∧ null ∉ xs.map Prod.fst⌝ ∗
    l.[List', go!"len"] ↦{DFrac.own q} (W64 xs.length) ∗
    path l q (root (GF := GF) l) (root (GF := GF) l) xs)

end Perennial.EtcdGrove.list

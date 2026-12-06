/-
**A member's snapshot directory's names, fresh, sealed** (the one-`NewServer`-spec plan's M1,
`notes/etcd-one-spec-plan.md` §2.1 and "M1 decisions 2", 2026-12-06). Lean-first.

`snap.dirFresh loc` (sealed): the snapshot directory's ghost map, at the name `loc` gives, is allocated and empty.
Beside rafthttp's `snapDirKeep` (the kept directory) in what it names, in a module of its own so that it rebuilds
no importer of `Net.lean`; it names nothing of etcdserver: the server writes `snap.dirFresh (γ.snapLoc id)`.
Intro and elimination laws (`dirFresh_intro`, `dirFresh_elim`).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory
public import Perennial.Ghost.GhostMap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable {GF : BundledGFunctors} [AllG GF]

/-- **The snapshot directory's names, fresh** (sealed; `NewServer`'s first start, §2.1): `loc` names the directory's
map `γd`, which is empty and whole. -/
@[no_expose] def snap.dirFresh (loc : Option GName) : IProp GF :=
  iprop(∃ γd : GName, ⌜loc = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit))

/-- **`dirFresh`'s introduction** (the producers': the cluster's allocation of the member's snapshot names). -/
theorem snap.dirFresh_intro (loc : Option GName) (γd : GName) (h : loc = some γd) :
    ghostMapAuth (GF := GF) γd 1 (∅ : GMap w64 Unit) ⊢ snap.dirFresh loc := by
  unfold snap.dirFresh
  iintro H
  iexists γd
  isplitr
  · ipureintro; exact h
  · iexact H

/-- **`dirFresh`'s elimination** to today's pieces (`NewServer`'s `Hsloc`, `Hsdir` and the binder `γd`). -/
theorem snap.dirFresh_elim (loc : Option GName) :
    snap.dirFresh (GF := GF) loc ⊢ ∃ γd : GName, ⌜loc = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit) := by
  unfold snap.dirFresh
  iintro H
  iexact H

end defs

end EtcdGrove
end Perennial

end

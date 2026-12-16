/-
**`sync.Map`'s vocabulary**, the main tree's names for Perennial's (`Perennial/Proof/sync/MapDefs.lean`,
over Perennial's Go model of `sync.Map`, `goose/model/overlay/sync/map.go`, etcd-grove#94 pinP2,
coordinator-E 7757960341 item 1): `strKey k`, a string key as `sync.Map` stores it, and `syncMapOwn m M`,
the map at `m` holding the string keys' values `M`, with its two laws (`syncMapOwn_timeless`,
`syncMap_own_zero`). The specs of `Load`, `Store` and `Delete` (`Spec/sync/Map__{Load,Store,Delete}.lean`)
are Perennial's, restated in these names, and their proofs Perennial's results.

Until 2026-12-16 `syncMapOwn` was an `opaque` with its laws as axioms, and `sync.Map`'s memory two more
axioms over the axiomatized `internal/sync.HashTrieMap` (`notes/axiom-review/pinP2-syncmap.md`).
-/
module

public import Perennial.Proof.sync.MapDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- A string key as the interface value `sync.Map` stores it (`any(k)`, `k` a `string`):
Perennial's `sync.mapStrKey`. -/
abbrev strKey [GooseExts] [GoGlobalContext] (k : GoString) : GoInterface :=
  _root_.Perennial.sync.mapStrKey k

section own
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The `sync.Map` at `m` holds the string keys' values `M`** (exclusive): Perennial's `sync.ownMap`
(unused, `root` `nil` and empty; or its root set for good, holding `M` in the immutable list from its
`head`). Its keys are those stored as `strKey k`; a map that is only ever used with string keys is
described entirely.

It is a resource of the heap of `hG`: the distributed and crash adequacy theorems bind its local part
afresh per machine and at each restart, so an ownership made in one process (a generation, a machine)
says nothing of the map at the same location in another (h65's review,
`notes/axiom-review/quepaxa-serve-wild-syncmap.md`). -/
abbrev syncMapOwn (m : Loc) (M : GMap GoString GoInterface) : IProp GF :=
  _root_.Perennial.sync.ownMap (hG := hG) m M

/-- The map's ownership is timeless. Lets a proof keep it in an invariant and open it without a later. -/
instance syncMapOwn_timeless (m : Loc) (M : GMap GoString GoInterface) :
    Timeless (syncMapOwn (hG := hG) m M) :=
  _root_.Perennial.sync.ownMap_timeless m M

/-- **A zero `sync.Map`** (Go's `var m sync.Map`, or the field of a zeroed struct) **is an empty map**
(`sync/map.go:25`: "The zero Map is empty and ready for use"). The whole points-to is consumed. -/
theorem syncMap_own_zero (m : Loc) :
    ⊢ typedPointsto (GF := GF) m (zero_val _root_.Perennial.sync.Map) (DFrac.own 1) ==∗
      syncMapOwn (hG := hG) m ∅ :=
  _root_.Perennial.sync.ownMap_zero m

end own

end EtcdGrove
end Perennial

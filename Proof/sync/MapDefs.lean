/-
**`sync.Map`'s predicate** (pr-nocrash etcd#22261, 2026-11-27; names only in Perennial: its
methods forward to `internal/sync.HashTrieMap`, a lock-free trie, not translated). The trust boundary
(`Spec/sync/Map__{Load,Store,Delete}.lean`, axioms in `Proof/sync/`) is stated over

* `isMap l P` (persistent): the `sync.Map` at `l`, every value stored in it satisfying `□ P`: what
  `Store` takes of its value and `Load` gives of the value it finds. The invariant view of a
  concurrent map whose contents the client does not track (rafthttp's `peerVersions`, a cache of
  each peer's last known version). An opaque predicate (`isMapRaw`) under `□`.
* `mapKeyOk k`: the key is an interface holding a value of a type whose underlying type is
  `uint64` (comparable and hashable: `sync.Map` hashes its keys, and panics on an unhashable
  dynamic type); the only keys the verified code uses (`types.ID`).

`Map.init` (an axiom, the trust boundary): the zero `sync.Map` (Go's documented ready-to-use
empty map), owned, becomes `isMap l P` for any `P`: an empty map holds no value. It consumes the
points-to: the map is used only through its methods afterwards (it is `noCopy`).
-/
module

public import Perennial.Proof.sync.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace sync

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The `sync.Map` at `l`, its values satisfying `P`** (opaque; see the file header). -/
opaque isMapRaw (l : Loc) (P : GoInterface → IProp GF) : IProp GF

/-- **The `sync.Map` at `l`, every value stored in it satisfying `□ P`** (persistent; see the file
header). -/
def isMap (l : Loc) (P : GoInterface → IProp GF) : IProp GF := iprop(□ isMapRaw l P)

instance isMap_persistent (l : Loc) (P : GoInterface → IProp GF) :
    Persistent (isMap (GF := GF) l P) := by
  unfold isMap; infer_instance

end defs

section key
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- **A key `sync.Map` hashes without panicking**: an interface holding a value of a type whose
underlying type is `uint64` (see the file header). -/
def mapKeyOk (k : GoInterface) : Prop :=
  ∃ (t : go.GoType) (x : w64), go.UnderlyingDirectedEq t go.uint64 ∧ k = interface.mkOk t #x

end key

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [_root_.Perennial.sync.Assumptions]

/-- **Trust boundary**: the zero `sync.Map` is an empty map, ready to use (`sync.Map`'s
documentation: "The zero Map is empty and ready for use"; `internal/sync.HashTrieMap`'s zero value
initializes itself on first use, `init`), so it holds no value and satisfies any `P`; its owned
points-to is given up for good (a `sync.Map` must not be copied after first use). What would
discharge it: a model of `sync.Map` (a `HashTrieMap` behind an atomic pointer) with `isMap` its
invariant. -/
axiom Map.init (l : Loc) (P : GoInterface → IProp GF) :
  l ↦ (zero_val _root_.Perennial.sync.Map) ⊢ |==> isMap (GF := GF) l P

end init

end sync
end EtcdGrove
end Perennial

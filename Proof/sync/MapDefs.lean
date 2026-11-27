/-
**A `sync.Map` whose entries satisfy a predicate** (pr-nocrash/etcd-20915, 2026-11-27; the trust
boundary: Perennial translates `sync.Map` names only, its `internal/sync.HashTrieMap` opaque).
Lean-first.

`mapOk l P` (opaque, persistent): the `sync.Map` at `l`, shared by any number of threads, every
value it holds at a key `k` satisfying `□ P k`. It is made from the whole zero `sync.Map`
(`mapOk_alloc`: an empty map, of which every entry vacuously satisfies `P`; the points-to is
consumed, so no other `P` is ever chosen for `l` and no one writes `l` but through the map's
methods); `Load`, `Store` and `Delete` (`Spec/sync/Map__*.lean`) keep it, `Store` of a value
satisfying `P` only. rafthttp's `Transport.peerVersions` (etcd-io/etcd#20915) is the first user.
-/
module

public import Perennial.Proof.sync.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The `sync.Map` at `l`, each value `v` it holds at a key `k` satisfying `□ P k v`** (opaque,
persistent; see the file header). -/
opaque sync.mapOk (l : Loc) (P : GoInterface → GoInterface → IProp GF) : IProp GF

/-- **Trust boundary**: `mapOk` is persistent (a `sync.Map` is safe for concurrent use by any
number of goroutines, `sync/map.go`'s doc: "safe for concurrent use by multiple goroutines without
additional locking or coordination"). -/
axiom sync.mapOk_persistent (l : Loc) (P : GoInterface → GoInterface → IProp GF) :
    Persistent (sync.mapOk l P)

attribute [instance] sync.mapOk_persistent

/-- **Trust boundary**: the whole zero `sync.Map` (`sync/map.go`: "The zero Map is empty and ready
for use") becomes a map of any predicate `P`: it holds no entry, so every entry satisfies `P`;
its points-to is consumed, so the map's contents change only through its methods
(`Spec/sync/Map__*.lean`), `Store` requiring `P`. -/
axiom sync.mapOk_alloc (l : Loc) (P : GoInterface → GoInterface → IProp GF) :
    l ↦ (zero_val _root_.Perennial.sync.Map) ⊢ |==> sync.mapOk (GF := GF) l P

end defs

end EtcdGrove
end Perennial

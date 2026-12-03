/-
**`sync.Map`'s vocabulary and its memory** (Lean-first, no Rocq counterpart; quepaxa-plain plan §9
axioms 11-14, `/shared/tmp/quepaxa-grpc/PLAN.md` §1e, 2026-12-01; interim, each axiom needing
the trust-base reviewer's approval). Perennial has no `sync.Map` specs (its `Code/sync.toml` translates no `Map`
method; `notes/perennial-changes.md`, "`sync.Map`"), and its generated `TypedPointsto` and
`IntoValTypedUnderlying` instances of `sync.Map` go through those of `internal/sync.HashTrieMap`, an
axiomatized type, which are `sorry` (`Perennial/GeneratedProof/internal/sync.lean`,
`HashTrieMap_typed_pointsto`, `HashTrieMap_into_val_typed`). This module:

* states those two missing instances, at the one instantiation `sync.Map` uses
  (`HashTrieMap[any, any]`), as named axioms (`syncMapHtm_tp`, `syncMapHtm_ivt`), of high priority, so
  that no proof importing it reaches Perennial's `sorry`;
* restates `sync.Map`'s generated instances over them (`syncMap_typed_pointsto`,
  `syncMap_into_val_typed` and the field accesses, the generated definitions word for word), so that
  allocating, loading and storing a `sync.Map` (or a struct holding one) uses no `sorry`;
* fixes the map's ownership predicate, `syncMapOwn m M` (opaque: the map at `m` holds the string keys'
  values `M`, in the process of the heap `hG`), with its two ghost laws as axioms
  (`syncMapOwn_timeless`, `syncMap_own_zero`).

The specs of `Load`, `Store` and `Delete` over it are `Spec/sync/Map__{Load,Store,Delete}.lean`, their
axioms `Proof/sync/Map__{Load,Store,Delete}.lean`. Joint consistency: `Proof/sync/MapWitness.lean`.
Retired when Perennial gives `HashTrieMap` instances and `sync.Map` specs
(`notes/perennial-changes.md`).
-/
module

public import Perennial.GeneratedProof.sync

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section htm
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Trust boundary (Perennial's model, not Go's library)**: a typed points-to of `sync.Map`'s field,
`internal/sync.HashTrieMap[any, any]`. The type of Perennial's `sorry` instance
`internal.sync.HashTrieMap.HashTrieMap_typed_pointsto` at `K' = V' = GoInterface` (`MapWitness.lean`),
at each heap (below): it claims only that some typed points-to of the
type exists, which any `TypedPointsto` instance of an axiomatized type satisfies (the generated ones of
every translated struct have this shape; `True` points-tos with `v1 = v2` from a heap cell's agreement
would do, given a model of the type). No statement about `sync.Map`'s behaviour follows from it.

It takes the heap's `HeapGS` (a binder of its own: a section variable the type does not mention is
dropped, `include` or not), which Perennial's instance does not: `TypedPointsto` has no heap
parameter, so without it the points-to of a `HashTrieMap` (and, through it, of a whole
`sync.Map`, whose other field is `noCopy`'s `True`) would be one proposition in every process (a
generation, a machine). A process's `var M sync.Map` at `globalAddr`, the same location in every
process, kept in an invariant, would then give a restarted process a second `syncMap_own_zero` of its
live map (h65's review; `notes/axiom-review/quepaxa-serve-wild-syncmap.md`). Indexed by `hG`, it is a
statement about one process's heap. -/
axiom syncMapHtm_tp {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] :
    TypedPointsto (GF := GF) (internal.sync.HashTrieMap GoInterface GoInterface)

attribute [instance high] syncMapHtm_tp

/-- **Trust boundary (Perennial's model)**: allocating, loading and storing a
`HashTrieMap[any, any]` respect `syncMapHtm_tp`. Word for word the type of Perennial's `sorry`
instance `internal.sync.HashTrieMap.HashTrieMap_into_val_typed` at `K = V = go.any`
(`MapWitness.lean`), over `syncMapHtm_tp`: the statement every generated struct
instance proves (`solve_into_val_typed_struct`) and an axiomatized type cannot, its underlying type
being opaque (`HashTrieMap.underlying`). Go programs never load or store a `HashTrieMap` but as a
field of a `sync.Map`, whose memory this then describes. -/
axiom syncMapHtm_ivt :
  IntoValTypedUnderlying (GF := GF) (internal.sync.HashTrieMap GoInterface GoInterface)
    (internal.sync.HashTrieMap.underlying go.any go.any)

attribute [instance high] syncMapHtm_ivt

end htm

namespace syncMap

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

attribute [local instance] go.tagged_internal_inst

/-- `sync.Map`'s typed points-to: Perennial's generated `sync.Map.Map_typed_pointsto`, word for word,
its field `m` at `syncMapHtm_tp`. -/
instance (priority := high) syncMap_typed_pointsto :
    TypedPointsto (GF := GF) _root_.Perennial.sync.Map where
  typedPointstoDef l v dq := iprop(
    "«_#0»" ∷ typedPointsto (structFieldRef _root_.Perennial.sync.Map go!"_#0" l) v.«_#0'» dq ∗
    "m" ∷ typedPointsto (structFieldRef _root_.Perennial.sync.Map go!"m" l) v.m' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

variable [package_sem' : _root_.Perennial.sync.Assumptions]

/-- `sync.Map`'s memory respects it: as Perennial's generated `sync.Map.Map_into_val_typed`, over
`syncMapHtm_ivt`. -/
instance (priority := high) syncMap_into_val_typed :
    IntoValTypedUnderlying (GF := GF) _root_.Perennial.sync.Map _root_.Perennial.sync.Map.underlying := by
  solve_into_val_typed_struct

instance (priority := high) syncMap_access_load_m (l : Loc) (v : _root_.Perennial.sync.Map) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef _root_.Perennial.sync.Map go!"m" l) v.m' dq)
      (typedPointsto (structFieldRef _root_.Perennial.sync.Map go!"m" l) v.m' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

instance (priority := high) syncMap_access_store_m (l : Loc) (v : _root_.Perennial.sync.Map)
    (m' : internal.sync.HashTrieMap GoInterface GoInterface) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef _root_.Perennial.sync.Map go!"m" l) v.m' (DFrac.own 1))
      (typedPointsto (structFieldRef _root_.Perennial.sync.Map go!"m" l) m' (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with m' := m' } : _root_.Perennial.sync.Map) (DFrac.own 1)) := by
  solve_pointsto_access_struct

end def_

end syncMap

/-! ## The map's contents -/

/-- A string key as the interface value `sync.Map` stores it (`any(k)`, `k` a `string`). -/
abbrev strKey [GooseExts] [GoGlobalContext] (k : GoString) : GoInterface :=
  interface.mkOk go.string #k

/-- **The `sync.Map` at `m` holds the string keys' values `M`** (exclusive; opaque, fixed: no proof
learns more of it than the axioms below and the specs of `Load`, `Store` and `Delete` say). Its keys
are those stored as `strKey k`; a map that is only ever used with string keys is described entirely.

It takes the heap's `HeapGS` (`hG`), as every heap resource is indexed by it: the distributed and crash
adequacy theorems bind its local part afresh per machine and at each restart, so an ownership made in
one process (a generation, a machine) says nothing of the map at the same location in another (a
package-level `var M sync.Map` sits at the same `globalAddr` in every process). Without it the
ownership would be one proposition across processes, and could be carried through an invariant to a
restarted process whose map is empty again (h65's review,
`notes/axiom-review/quepaxa-serve-wild-syncmap.md`).
-/
opaque syncMapOwn [GooseExts] [GooseInterp] {hlc : HasLC} {GF : BundledGFunctors}
    [hG : HeapGS hlc GF] (m : Loc) (M : GMap GoString GoInterface) : IProp GF :=
  iprop(True)

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Trust boundary (ghost)**: the map's ownership is timeless, as the ownership of any heap state
is (`MapWitness.lean`: `own := True` meets it). Lets a proof keep it in an invariant and open it
without a later. -/
axiom syncMapOwn_timeless (m : Loc) (M : GMap GoString GoInterface) :
    Timeless (syncMapOwn (hG := hG) m M)

attribute [instance] syncMapOwn_timeless

/-- **Trust boundary**: a zero `sync.Map` (Go's `var m sync.Map`, or the field of a zeroed struct) is
an empty map: the whole points-to of its zero value at `m` becomes its ownership, empty. Go documents
"The zero Map is empty and ready for use" (`sync/map.go`); the points-to is consumed, so the struct's
fields can no longer be read or written as plain memory, which Go's `sync.Map` forbids after first use
too ("A Map must not be copied after first use"). Test: `examples/stdlib/syncmap`
(`TestZeroEmpty`). -/
axiom syncMap_own_zero (m : Loc) :
    ⊢ typedPointsto (GF := GF) m (zero_val _root_.Perennial.sync.Map) (DFrac.own 1) ==∗
      syncMapOwn (hG := hG) m ∅

end laws

end EtcdGrove
end Perennial

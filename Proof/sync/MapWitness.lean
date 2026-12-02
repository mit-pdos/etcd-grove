/-
**The joint-consistency witness of `sync.Map`'s axioms** (`MapDefs.lean`, `Map__{Load,Store,Delete}.lean`;
quepaxa-plain plan §9 axioms 11-17, `/shared/tmp/quepaxa-grpc/PLAN.md` §1e, 2026-12-01). Test-only:
imported by nothing.

* `syncMapHtm_tp` and `syncMapHtm_ivt` (11, 12) are word for word the types of Perennial's two `sorry`
  instances of `internal/sync.HashTrieMap` at `any, any` (the `example`s below: each instance inhabits
  the axiom's type, 12's over Perennial's points-to in place of 11), so the axioms assert exactly what
  Perennial already asserts with `sorry`, at one instantiation, and nothing of `sync.Map`'s layout.
  (11 is stated per heap, `include hG`, where Perennial's instance is one for all heaps: the axiom is
  a family of instances, each inhabited by Perennial's, so it asserts no more than it.)
* `syncMapOwn_timeless` and `syncMap_own_zero` (13, 14) hold of the ownership `fun _ _ => True`
  (`witOwn_timeless`, `witOwn_zero`), the value `syncMapOwn` is defined with, at every heap `hG`.
* The specs of `Load`, `Store` and `Delete` (15-17) are triples of functions Perennial translates names
  only: no in-logic model exists to witness them; their evidence is the Go test
  `examples/stdlib/syncmap`. A full witness needs Perennial's model of `sync.Map`
  (`notes/perennial-changes.md`).

The restated `sync.Map` instances rest on 11 and 12 alone, not on `sorryAx` (the `#print axioms` below).
-/
module

public import Proof.sync.MapDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace syncMapWitness

open Iris Iris.BI

section w
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Axiom 11's type is that of Perennial's `sorry` instance at `GoInterface, GoInterface`: the
instance inhabits it (an `example`, so that nothing here declares a constant over the `sorry`). -/
example [internal.sync.Assumptions] :
    TypedPointsto (GF := GF) (internal.sync.HashTrieMap GoInterface GoInterface) :=
  internal.sync.HashTrieMap.HashTrieMap_typed_pointsto

/-- Axiom 12's type is that of Perennial's `sorry` instance at `go.any, go.any`, over a typed
points-to of the type (Perennial's own, here; `syncMapHtm_tp` in the axiom). -/
example [internal.sync.Assumptions] :
    letI : TypedPointsto (GF := GF) (internal.sync.HashTrieMap GoInterface GoInterface) :=
      internal.sync.HashTrieMap.HashTrieMap_typed_pointsto
    IntoValTypedUnderlying (GF := GF) (internal.sync.HashTrieMap GoInterface GoInterface)
      (internal.sync.HashTrieMap.underlying go.any go.any) :=
  internal.sync.HashTrieMap.HashTrieMap_into_val_typed go.any go.any

/-- Axiom 12 over axiom 11 (its statement, as `MapDefs.lean` makes it). -/
example : IntoValTypedUnderlying (GF := GF) (internal.sync.HashTrieMap GoInterface GoInterface)
    (internal.sync.HashTrieMap.underlying go.any go.any) :=
  syncMapHtm_ivt

/-- The witness ownership: the value `syncMapOwn` is defined with, over the same binders (the heap's
`HeapGS` included, which it ignores). -/
def witOwn (_hG : HeapGS hlc GF) (_m : Loc) (_M : GMap GoString GoInterface) : IProp GF := iprop(True)

/-- Axiom 13 holds of the witness. -/
theorem witOwn_timeless (m : Loc) (M : GMap GoString GoInterface) : Timeless (witOwn hG m M) := by
  unfold witOwn; infer_instance

/-- Axiom 14 holds of the witness. -/
theorem witOwn_zero (m : Loc) :
    ⊢ typedPointsto (GF := GF) m (zero_val _root_.Perennial.sync.Map) (DFrac.own 1) ==∗
      witOwn hG m ∅ := by
  unfold witOwn
  iintro -
  imodintro
  itrivial

end w

end syncMapWitness
end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.syncMap.syncMap_typed_pointsto
#print axioms Perennial.EtcdGrove.syncMap.syncMap_into_val_typed
#print axioms Perennial.EtcdGrove.syncMapWitness.witOwn_zero

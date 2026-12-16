/-
The proof of `Spec/sync/Map__Delete.lean`: a trust-boundary axiom (quepaxa-plain plan §9 axiom
17, 2026-12-01; needs the trust-base reviewer's approval): Perennial translates no
`sync.Map` method (`notes/perennial-changes.md`, "`sync.Map`"). Retired when Perennial specifies
`sync.Map` over its model.
-/
module

public import Spec.sync.Map__Delete

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `sync.Map.Delete.spec` (`Spec/sync/Map__Delete.lean`) of a body `impl` in place of the method table entry
(applied to the receiver, as `MethodUnfold` gives it). -/
abbrev sync.Map.Delete.implSpec (impl : val) : Prop :=
  ∀ (m : Loc) (k : GoString) (Φ : val → IProp GF),
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.sync -∗
  (AU <{ ∃∃ (M : GMap GoString GoInterface), syncMapOwn (hG := hG) m M }> @ ⊤, ∅
    <{ syncMapOwn (hG := hG) m (M.delete k), COMM Φ #() }>) -∗
  WP (App (App (Val impl) (Val #m)) (Val #(strKey k))) {{ Φ }}

include sem in
/-- **Trust boundary**. Go's `sync.Map` (go1.27.3 `sync/map.go`, over
`internal/sync/hashtriemap.go`'s `HashTrieMap[any, any]`) is "like a Go map[any]any but is safe for concurrent use by
multiple goroutines without additional locking or coordination" (its documentation), each operation taking effect at
one point between its call and its return ("Map arranges that a write operation 'synchronizes before'
any read operation that observes the effect of the write"): the logically atomic update at
`syncMapOwn`. A string key is comparable and hashable, so the hashing that panics on an unhashable key
(`hash of unhashable type`) never does; the value is stored, never compared (only `CompareAndSwap`
and `CompareAndDelete` compare values). `HashTrieMap`'s own panics (`ran out of hash bits`) are
invariant violations, unreachable without `unsafe`, cgo or a data race on the map's memory (a
full-hash collision goes to an entry's overflow list, `expand`), and the map's memory is owned by
`syncMapOwn` alone once it is in use (`syncMap_own_zero` consumes the points-to). `Delete(k)` removes the key, if present
(a no-op otherwise). Go test `examples/stdlib/syncmap`.

(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `sync.Map.Delete.impl` (Perennial's
`TrustedCode/sync.lean`, goose `trusted`), to which `sync`'s `Assumptions` pin the method table entry
(`Map.TypeAssumptions.ptr_Delete_unfold`); until then the axiom `sync.Map.Delete.wp_proof` over the entry itself,
which an instance could bind to another body. No witness: a model must keep the map's contents, so it needs
a shared model of `syncMapOwn` (option (a), `notes/axiom-review/pinP-e1.md`). -/
axiom sync.Map.Delete.implOk [_root_.Perennial.sync.Assumptions] :
  sync.Map.Delete.implSpec (GF := GF) (hG := hG) _root_.Perennial.sync.Map.Delete.impl

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sync.Assumptions]

/-- `sync.Map.Delete.spec` from the axiom on the body the `Assumptions` pin the entry to (`method_unfold`, then
the call step of the method value). -/
theorem sync.Map.Delete.wp_proof : sync.Map.Delete.spec (GF := GF) (hG := hG) := by
  intro m k Φ
  iintro Hinit HAU
  rw [method_unfold]
  wp_call
  iapply (sync.Map.Delete.implOk m k Φ) $$ Hinit HAU

end link

end EtcdGrove
end Perennial

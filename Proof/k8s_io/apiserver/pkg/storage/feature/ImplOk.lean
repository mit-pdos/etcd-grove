/-
**`k8s.io/apiserver/pkg/storage/feature`'s `CheckClient` over an `opaque` body** (etcd-grove#94 N9b,
2026-12-15). The package fact `checkerInit` (`storage/etcd3/Base.lean`: `CheckClient` on the checker
`DefaultFeatureSupportChecker` holds returns) was the post of the init axiom
`DefaultFeatureSupportChecker_init`, a WP of the interface method dispatched on whatever the variable
held: no instance-independent body fixed it (`notes/axiom-review/initpin-opaque-impl.md`). Now:

* the init axiom's post pins the variable's dynamic type: `∃ p, DefaultFeatureSupportChecker ↦
  (*defaultFeatureSupportChecker)(p)`, which `newDefaultFeatureSupportChecker()` returns
  (`feature_support_checker.go:42`, `:77`);
* `(*defaultFeatureSupportChecker).CheckClient` is goose `trusted`
  (`Code/k8s_io/apiserver/pkg/storage/feature.toml`), an `opaque` body
  (`TrustedCode/k8s_io/apiserver/pkg/storage/feature.lean`) to which the type's `TypeAssumptions` pin
  the method entry (`ptr_CheckClient_unfold`), and the trust-boundary axiom
  `defaultFeatureSupportChecker.CheckClient.implOk` says it returns on the checker the variable holds,
  for a constructed client (`checkClientOk`);
* `checkerInit` is the theorem `checkerInit_of_pin` from the two.

Witness: `ImplOkWitness.lean`.
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace storagefeature

open Iris Iris.BI Iris.ProofMode k8s_io.apiserver.pkg.storage.feature

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- What `DefaultFeatureSupportChecker` holds after its initializer: a `*defaultFeatureSupportChecker`
(read-only from then on). -/
abbrev checkerPinned (p : Loc) : IProp GF :=
  globalAddr DefaultFeatureSupportChecker ↦□
    (interface.mkOk (go.GoType.PointerType defaultFeatureSupportChecker.ty) #p : GoInterface)

/-- `(*defaultFeatureSupportChecker).CheckClient(ctx, c, feature)` of the body `impl`, on the checker
`DefaultFeatureSupportChecker` holds, for a constructed client and its context: it returns. -/
abbrev defaultFeatureSupportChecker.CheckClient.implSpec (impl : val) : Prop :=
  ∀ (p : Loc) (ctx cl : val) (f : GoString),
  {{ checkerPinned (GF := GF) p ∗ k8s_io.apiserver.pkg.storage.etcd3.checkClientOk ctx cl }}
    (App (App (App (App (Val impl) (Val #p)) (Val ctx)) (Val cl)) (Val #f))
  {{ RET #(); True }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

include sem in
/-- **The trust boundary** of `(*defaultFeatureSupportChecker).CheckClient`
(`feature_support_checker.go:113`): on the default checker, for a client `checkClientOk` accepts (its
context, its `Maintenance` and its endpoint mutex, read-only; its dials use no proxy and no TLS), it returns. For `RequestWatchProgress` it
runs `checkClient`: under `f.lock`, for each of `c.Endpoints()` not yet checked, a goroutine polling the
endpoint's `Status` with backoff until the client's context is done; for any other feature
`runtime.HandleError` (it logs). (Until etcd-grove#94 N9b the post of `DefaultFeatureSupportChecker_init`,
`checkerInit`, over the interface's table entry.) -/
axiom defaultFeatureSupportChecker.CheckClient.implOk [_root_.Perennial.k8s_io.apiserver.pkg.storage.feature.Assumptions] :
    defaultFeatureSupportChecker.CheckClient.implSpec (GF := GF) (hG := hG)
      k8s_io.apiserver.pkg.storage.feature.defaultFeatureSupportChecker.CheckClient.impl

end axioms

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.k8s_io.apiserver.pkg.storage.feature.Assumptions]

/-- The package fact from the pinned variable: the load gives the `*defaultFeatureSupportChecker`, the
interface call resolves to its `CheckClient`, which `Assumptions` unfold to the opaque body of the axiom
`defaultFeatureSupportChecker.CheckClient.implOk`. -/
theorem checkerInit_of_pin (p : Loc) :
    ⊢ checkerPinned (GF := GF) p -∗ k8s_io.apiserver.pkg.storage.etcd3.checkerInit (GF := GF) := by
  iintro #Hg
  iintro !> %ctx %cl %f %Φ Hok HΦ
  iunfold k8s_io.apiserver.pkg.storage.etcd3.checkClientOk at Hok
  icases Hok with ⟨%kc, %c', %mp, %mu, %h, %cx, %hpure, #Hkc, #Hcx, #Hm, #Hmu, #Hdd⟩
  obtain ⟨rfl, rfl, hcx, hmp, hmu⟩ := hpure
  wp_auto
  wp_method_call
  wp_apply (defaultFeatureSupportChecker.CheckClient.implOk p _ _ f) $$ []
  · iframe Hg
    iunfold k8s_io.apiserver.pkg.storage.etcd3.checkClientOk
    iexists kc, c', mp, mu, h, cx
    iframe Hkc Hcx Hm Hmu Hdd
    ipureintro
    exact ⟨rfl, rfl, hcx, hmp, hmu⟩
  iexact HΦ

end lemmas

end storagefeature
end EtcdGrove
end Perennial

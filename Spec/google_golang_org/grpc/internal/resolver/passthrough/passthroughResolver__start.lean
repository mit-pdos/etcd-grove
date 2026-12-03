/-
`(*passthroughResolver).start()` (grpc's `internal/resolver/passthrough/passthrough.go:54`, translated with
its body since #81 group D, 2026-12-03): reports the target's endpoint, the one address, to the resolver
wrapper. Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial
public import Proof.google_golang_org.grpc.internal.resolver.passthrough.Init

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open google_golang_org.grpc.internal.resolver.passthrough (passthroughBuilder passthroughResolver)

/-- **`r.start()`** of a passthrough resolver whose wrapper accepts addresses among `addrs`
(`grpcResolverCCOk`), its target's endpoint among them: `UpdateState` with that one address, returns. -/
abbrev grpc.internal.resolver.passthrough.passthroughResolver.start.spec : Prop :=
  ∀ (r : Loc) (dq : DFrac) (pr : passthroughResolver) (addrs : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.resolver.passthrough ∗
      r ↦{dq} pr ∗ grpcResolverCCOk pr.cc' addrs ∗ ⌜targetEndpoint pr.target' ∈ addrs⌝ }}
    (App (Val (r @!! go.GoType.PointerType passthroughResolver.ty @!! go!"start")) (Val #()))
  {{ RET #(); r ↦{dq} pr }}

end spec

end EtcdGrove
end Perennial

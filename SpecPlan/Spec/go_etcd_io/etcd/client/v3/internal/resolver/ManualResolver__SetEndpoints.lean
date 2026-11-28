/-
`(*resolver.ManualResolver).SetEndpoints` (`client/v3/internal/resolver/resolver.go`).

Users: `Client.SetEndpoints` (under `epMu`).

Proof sketch: stores the slice; `updateState`: `getCC` (grpc's `CC()`, its panic before `Build`
recovered), then `UpdateState(r.state())` (`endpoint.Interpret` per endpoint; grpc, 2a).

Changes: from `specs-ref/Spec/go_etcd_io/etcd/client/v3/internal/resolver/ManualResolver__SetEndpoints.lean`.

Margin: none.
-/
module

public import SpecPlan.Spec.go_etcd_io.etcd.client.v3.internal.resolver.Api

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Resolver

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.internal.resolver.Assumptions]

/-- `r.SetEndpoints(eps, generation)`: the resolver's endpoints replaced (pr-nocrash/etcd-22328: the
endpoint generation etcd-io/etcd#22328 adds, any). -/
def ManualResolver.SetEndpoints.spec : Prop :=
  ∀ (r : Loc) (eps : List GoString) (sl : GoSlice) (eps' : List GoString) (gen : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.internal.resolver ∗ resolverAt r eps ∗ sl ↦*□ eps' }}
    (App (App (Val (r @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.internal.resolver.ManualResolver.ty @!! go!"SetEndpoints")) (Val #sl)) (Val #gen))
  {{ RET #(); resolverAt r eps' }}

end spec

end Resolver
end EtcdGrove
end Perennial

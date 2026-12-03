/-
`(*EtcdManualResolver).Build(target, cc, opts)` (`client/v3/internal/resolver/resolver.go:43`; #81
group D, 2026-12-03: until then inside the axiom `etcdResolver_grpc`): grpc builds etcd's resolver.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`r.Build(target, ccv, opts)`** of etcd's resolver `r` with plain endpoints `eps`
(`etcdResolverSt`), for grpc's resolver wrapper `ccv` of the addresses `eps` (`grpcResolverCCOk`):
no error, and a built resolver (the manual one, `r`'s embedded `*manual.Resolver`) that gives the
resolver's state back when closed (`grpcResolverBuilt`). It parses round robin's service config
through `ccv`, sets the manual resolver's initial state to `r.state()` and builds it, which sends
`ccv` that state. -/
abbrev resolver.EtcdManualResolver.Build.spec : Prop :=
  ∀ (r : Loc) (eps : List GoString) (tgt : google_golang_org.grpc.resolver.Target) (ccv : GoInterface)
    (opts : google_golang_org.grpc.resolver.BuildOptions),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.internal.resolver ∗
      etcdResolverSt r eps ∗ grpcResolverCCOk ccv eps ∗ ⌜plainEndpoints eps⌝ }}
    (App (App (App (Val (r @!! go.GoType.PointerType
      go_etcd_io.etcd.client.v3.internal.resolver.EtcdManualResolver.ty @!! go!"Build"))
      (Val #tgt)) (Val #ccv)) (Val #opts))
  {{ (res err : GoInterface), RET (PairV #res #err);
      ⌜err = GoInterface.nil⌝ ∗ grpcResolverBuilt res (etcdResolverSt r eps) }}

end spec

end EtcdGrove
end Perennial

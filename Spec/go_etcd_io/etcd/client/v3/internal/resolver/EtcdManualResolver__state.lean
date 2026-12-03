/-
`EtcdManualResolver.state()` (`client/v3/internal/resolver/resolver.go:65`, a value receiver; #81
group D, 2026-12-03): the resolver state of the endpoints. Lean-first (no Rocq counterpart).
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

/-- **`rv.state()` of a resolver value whose endpoints `eps` are plain** (read-only) and whose
service config is `nil` or grpc's parse: a state with one endpoint per endpoint, each of the one
address `ep` (`endpoint.Interpret`), no top-level addresses, and the resolver's service config:
a state of addresses among `eps` (`grpcStateOk`). -/
abbrev resolver.EtcdManualResolver.state.spec : Prop :=
  ∀ (rv : go_etcd_io.etcd.client.v3.internal.resolver.EtcdManualResolver) (eps : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.internal.resolver ∗
      rv.endpoints' ↦*□ eps ∗ grpcScOk rv.serviceConfig' ∗ ⌜plainEndpoints eps⌝ }}
    (App (Val (rv @!! go_etcd_io.etcd.client.v3.internal.resolver.EtcdManualResolver.ty @!! go!"state"))
      (Val #()))
  {{ (st : google_golang_org.grpc.resolver.State), RET #st; grpcStateOk eps st }}

end spec

end EtcdGrove
end Perennial

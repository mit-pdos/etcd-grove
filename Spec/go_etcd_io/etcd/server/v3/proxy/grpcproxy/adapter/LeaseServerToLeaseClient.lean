/-
`adapter.LeaseServerToLeaseClient(srv)` (`server/v3/proxy/grpcproxy/adapter`; the in-process client of `v3client.New`, real
start-up P9). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.proxy.grpcproxy

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter.Assumptions]

/-- `adapter.LeaseServerToLeaseClient(srv)`: a new `*ls2lc` holding the service `srv`, as a `LeaseClient`. Any service value: the
adapter only stores it, and its methods call it directly. -/
abbrev adapter.LeaseServerToLeaseClient.spec : Prop :=
  ∀ (srv : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter }}
    (App (Val (@! adapter.LeaseServerToLeaseClient)) (Val #srv))
  {{ (v : GoInterface), RET #v; ∃ p : Loc,
      ⌜v = interface.mkOk (go.GoType.PointerType adapter.ls2lc.ty) #p⌝ ∗
      structFieldRef adapter.ls2lc go!"leaseServer" p ↦□ srv }}

end spec

end EtcdGrove
end Perennial

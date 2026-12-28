/-
`adapter.ClusterServerToClusterClient(srv)` (`server/v3/proxy/grpcproxy/adapter`; the in-process client of `v3client.New`, real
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

/-- `adapter.ClusterServerToClusterClient(srv)`: a new `*cls2clc` holding the service `srv`, as a `ClusterClient`. Any service value: the
adapter only stores it, and its methods call it directly. -/
abbrev adapter.ClusterServerToClusterClient.spec : Prop :=
  ∀ (srv : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter }}
    (App (Val (@! adapter.ClusterServerToClusterClient)) (Val #srv))
  {{ (v : GoInterface), RET #v; ∃ p : Loc,
      ⌜v = interface.mkOk (go.GoType.PointerType adapter.cls2clc.ty) #p⌝ ∗
      structFieldRef adapter.cls2clc go!"cls" p ↦□ srv }}

end spec

end EtcdGrove
end Perennial

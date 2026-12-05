/-
**DRAFT (#85, not linked)**: `etcdhttp.newPeerHandler(lg, s, raftHandler, leaseHandler,
hashKVHandler, downgradeEnabledHandler)` (`peer.go:48-82`) at `s` the `*EtcdServer` `sp` (as an
`etcdserver.Server`), generic in the network `H`, the address `a` and the resource `Rs` every request
borrows: the mux it returns is a handler of `a` lending `Rs`. (h27, 2026-12-05,
`notes/newpeerhandler-assembly.md`: the composed form; until then the route arguments were `handlerOk`s,
which the route constructors do not give, and the protocol premises admitted their statuses at every
body, which `raftProto` does not meet.)

Each route handler argument is one of its patterns over the common `Rs` (`routeOk`; the raft handler a
`handlerOk`): its own need `X` is lent by `Rs` (`http.rsLends`, `handlerFor_lend`) at the call site.
The routes the mux builds itself: `/` (`http.NotFound`, `peerMuxAnsOk`), `/members` (the cluster
`s.Cluster()` returns, `clusterOk`; `peerMembersProtoOk`), `/members/promote/` (an obligation,
`promoteRouteOk`: the route is out of #85's scope), `/version` (`verSrvOk`, `verProtoOk`, and `Rs`
lending `srvBemuReader sp`: the reader slot `versionHandler.spec` borrows). The wp_proof would take
`NewServeMux_spec`, `Handle_spec`, `HandleFunc_spec`, `mux_handlerOk_spec`, `NotFound.spec`,
`EtcdServer.Cluster.spec`, `versionHandler.spec`, `peerMembersHandler.ServeHTTP.spec clusterOk`, and the
two handlers' constructors. Not stated: the `lg = nil` case (Go uses `zap.NewNop()`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerMuxDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerAssembly
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVHandlerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base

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

abbrev etcdhttp.newPeerHandler.spec (clusterOk : GoInterface → IProp GF) : Prop :=
  net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (lg sp cl : Loc)
    (raftH leaseH hashH dgH : GoInterface),
  etcdhttp.peerMuxAnsOk (H.proto a) → etcdhttp.peerMembersProtoOk (H.proto a) →
  etcdhttp.verProtoOk (H.proto a) → http.handlerRegOk raftH →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      zapLoggerOk lg ∗ srvClusterAddr sp ↦□ cl ∗
      □ clusterOk (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty) #cl) ∗
      □ etcdhttp.verSrvOk sp ∗ http.rsLends Rs (srvBemuReader sp) ∗
      etcdhttp.promoteRouteOk H a Rs lg
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #sp) cl ∗
      http.handlerOk H a Rs raftH ∗
      etcdhttp.routeOk H a Rs [go!"/leases", go!"/leases/internal"] leaseH ∗
      etcdhttp.routeOk H a Rs [hkvPath] hashH ∗ etcdhttp.routeOk H a Rs [dgPath] dgH }}
    (App (App (App (App (App (App
      (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newPeerHandler)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)
        #sp : GoInterface))) (Val #raftH)) (Val #leaseH)) (Val #hashH)) (Val #dgH))
  {{ (h : GoInterface), RET #h; http.handlerOk H a Rs h }}

end spec

end EtcdGrove
end Perennial

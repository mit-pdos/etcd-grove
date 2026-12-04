/-
**DRAFT (#85, not linked)**: `etcdhttp.newPeerHandler(lg, s, raftHandler, leaseHandler,
hashKVHandler, downgradeEnabledHandler)` (`peer.go`), generic in the network `H`, the address `a`
and the resource `Rs` every request borrows: the mux it returns is a handler of `a` lending `Rs`.
`srvOk`/`clusterOk` are the server and cluster contracts the link fixes; the wp_proof would take
`NewServeMux_spec`, `Handle_spec`, `HandleFunc_spec`, `mux_handlerOk_spec`, `NotFound.spec`,
`versionHandler.spec srvOk`, `peerMembersHandler.ServeHTTP.spec clusterOk`,
`peerMemberPromoteHandler.ServeHTTP.spec srvOk clusterOk` and the two handlers' constructors.
Not stated yet: the `lg = nil` case (Go uses `zap.NewNop()`).
(No `isPkgInit` of etcdhttp yet: its `Base.lean` does not build on this branch since the
#85 translation added its imports; to add once it does.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerMuxDefs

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

abbrev etcdhttp.newPeerHandler.spec (srvOk clusterOk : GoInterface → IProp GF) : Prop :=
  ∀ (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (lg : Loc) (si : GoInterfaceOk)
    (raftH leaseH hashH dgH : GoInterface),
  etcdhttp.peerMuxProtoOk (H.proto a) → etcdhttp.peerMembersProtoOk (H.proto a) →
  etcdhttp.peerPromoteProtoOk (H.proto a) → etcdhttp.peerVersionProtoOk (H.proto a) →
  http.handlerRegOk raftH →
  {{ zapLoggerOk lg ∗ □ srvOk (GoInterface.ok si) ∗
      □ {{ True }} (App (Val #(methods si.ty go!"Cluster" si.v)) (Val #()))
          {{ (c : GoInterface), RET #c; □ clusterOk c }} ∗
      http.handlerOk H a Rs raftH ∗ etcdhttp.optHandlerOk H a Rs leaseH ∗
      etcdhttp.optHandlerOk H a Rs hashH ∗ etcdhttp.optHandlerOk H a Rs dgH }}
    (App (App (App (App (App (App
      (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newPeerHandler)) (Val #lg))
      (Val #(GoInterface.ok si))) (Val #raftH)) (Val #leaseH)) (Val #hashH)) (Val #dgH))
  {{ (h : GoInterface), RET #h; http.handlerOk H a Rs h }}

end spec

end EtcdGrove
end Perennial

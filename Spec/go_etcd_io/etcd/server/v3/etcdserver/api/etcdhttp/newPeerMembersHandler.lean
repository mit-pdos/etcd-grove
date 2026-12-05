/-
**DRAFT (#85, not linked)**: `etcdhttp.newPeerMembersHandler(lg, cluster)` (`peer.go`), the `/members` route's
constructor, in the form `newPeerHandler`'s assembly takes a route (`notes/newpeerhandler-assembly.md`, §5 item 3):
a handler `Handle` accepts that, on any network whose protocol at `a` admits its answers (`peerMembersProtoOk`),
handles what the mux routes to `/members`, borrowing nothing of the mux's `Rs`. `clusterOk` is the cluster
contract of `peerMembersHandler.ServeHTTP.spec` (membership's, at the link). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerMuxDefs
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

abbrev etcdhttp.newPeerMembersHandler.spec (clusterOk : GoInterface → IProp GF) : Prop :=
  ∀ (lg : Loc) (cl : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      zapLoggerOk lg ∗ □ clusterOk cl }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newPeerMembersHandler))
      (Val #lg)) (Val #cl))
  {{ (h : GoInterface), RET #h; ⌜http.handlerRegOk h⌝ ∗
      □ ∀ (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (pats : List GoString),
        ⌜etcdhttp.peerMembersProtoOk (H.proto a)⌝ -∗ http.handlerFor H a Rs pats membersPath h }}

end spec

end EtcdGrove
end Perennial

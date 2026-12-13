/- Lean-first (no Rocq counterpart).

`etcdhttp.NewPeerHandler` on a member machine, linked (#90 R2, 2026-12-14): `NewPeerHandler_dist.wp_proof`, until
then an interim trust-boundary axiom (`notes/etcd-dist-plan.md`, "Interim transport"; its text is in git history,
`NewPeerHandlerDist.lean`), is `NewPeerHandler_dist.wp_proofG` (`NewPeerHandlerDistProof.lean`) applied to its
callees' linked results: the server's `Link` (`EtcdServer.wp_RaftHandler`, `wp_LeaseHandler`,
`wp_DowngradeEnabledHandler`, the cluster, KV, logger and zap results), `net/http`'s axioms and `NotFound`,
`encoding/json`'s encoder, mvcc's API laws (`hashByRev.law` from `mvcc/HashByRevLinked.lean`), and the two
approved route axioms `etcdhttp.versionHandler.wp_proofRaft` and `etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft`
(the promote route's known gap, `notes/axiom-review/peerserve-promote-confid.md`, is that axiom's now). The
`/members/hashkv` handler, `newPeerHandler` and the `/members` handler are linked here, not in the server's `Link`.
A linking module (`*Linked`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDistProof
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashByRevLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__HashKVHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.hashKVHandler__ServeHTTP
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newPeerHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler__ServeHTTP
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandlerRaft
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMemberPromoteHandler__ServeHTTPRaft
public import Proof.net.http.Axioms
public import Proof.net.http.NotFound
public import Proof.encoding.json.Results
public import Proof.encoding.json.EncoderModel
public import Proof.encoding.json.Codec.NewEncoder
public import Proof.encoding.json.Codec.Encoder__Encode_resp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

-- the `/members` route's encoder at the model's representation (as `Codec/Encoder__Encode_resp.lean`)
attribute [local instance] _root_.Perennial.encoding.json.encRepModel

/-- **`etcdhttp.NewPeerHandler(lg, s)` on a started member**, linked: `NewPeerHandler_dist.spec` (whose docstring
states what it asserts and why), from `NewPeerHandler_dist.wp_proofG` and its callees' linked results (the
file header). -/
theorem NewPeerHandler_dist.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    NewPeerHandler_dist.spec (GF := GF) (hG := hG) :=
  NewPeerHandler_dist.wp_proofG mvcc.api.mvccApi_persistent_law_holds
    (etcdhttp.newPeerHandler.wp_proof http.NewServeMux_ok http.Handle_ok http.HandleFunc_ok http.mux_handlerOk_ok
      (fun H => http.NotFound.wp_proof H (http.Error_ok H)) EtcdServer.wp_Cluster)
    EtcdServer.wp_RaftHandler EtcdServer.wp_LeaseHandler
    (EtcdServer.HashKVHandler.wp_proof EtcdServer.wp_Logger
      (hashKVHandler.ServeHTTP.wp_proof http.RespHeader_ok http.HeaderSet_ok http.HeaderGetPtr_ok http.Error_ok
        http.respWrite_ok http.bodyRead_ok http.ReadAll_ok http.ReqBodyClose_ok membership.RaftCluster.wp_ID
        types.ID.wp_String EtcdServer.wp_Cluster EtcdServer.wp_KV encoding.json.wp_UnmarshalHashKVRequestPtr
        encoding.json.wp_MarshalHashKVResponsePtr zap.Logger.wp_Warn zap.wp_Error zap.wp_Int64
        mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_hashByRev_law_holds))
    EtcdServer.wp_DowngradeEnabledHandler
    (etcdhttp.peerMembersHandler.ServeHTTP.wp_proof etcdhttp.wp_allowMethod http.RespHeader_ok http.HeaderSet_ok
      http.Error_ok membership.RaftCluster.wp_ID types.ID.wp_String membership.RaftCluster.wp_Members zap.wp_Error
      zap.Logger.wp_Warn _root_.Perennial.encoding.json.NewEncoder.wp_proof
      (_root_.Perennial.encoding.json.Encoder.Encode_resp.wp_proof _root_.Perennial.encoding.json.marshalAny.wp
        http.respWrite_ok)
      _root_.Perennial.encoding.json.marshalElems.wp membership.Member.wp_JSONModelMarshalPtr)
    etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft etcdhttp.versionHandler.wp_proofRaft

end linked

end etcd_dist
end EtcdGrove
end Perennial

end

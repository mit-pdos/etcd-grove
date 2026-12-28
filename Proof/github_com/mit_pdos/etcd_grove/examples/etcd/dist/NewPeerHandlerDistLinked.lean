/- Lean-first (no Rocq counterpart).

`etcdhttp.NewPeerHandler` on a member machine: **proved** (S09/S12/S14, 2026-12-12; retires the
interim trust-boundary axiom `NewPeerHandler_dist.wp_proof`). Composes `NewPeerHandler_dist.wp_proofG`
with all proved peer routes:
* raft (`EtcdServer.wp_RaftHandler`);
* lease (`EtcdServer.wp_LeaseHandler`);
* `/members/hashkv` (`EtcdServer.HashKVHandler.wp_proof` over the sampled `HashByRev` contract,
  `mvcc.api.{store,watchableStore}.HashStorage.wp_linked_answer`; #99, 2026-12-19);
* `/downgrade/enabled` (`EtcdServer.wp_DowngradeEnabledHandler`);
* `/members` (`etcdhttp.peerMembersHandler.ServeHTTP.wp_proof` over `encoding.json.encRepModel`);
* `/members/promote/` (excluded at `raftProto.req` via `raftNoPromote`, `etcdhttp.promoteRouteOk_raft`);
* `/version` (`etcdhttp.versionHandler.wp_proof` over proved `EtcdServer.StorageVersion.wp_proof`
  and `schema.wp_DetectSchemaVersion`, borrowing from `srvVerPool`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDistProof
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__HashKVHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.hashKVHandler__ServeHTTP
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__StorageVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__storageVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__attach
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.hashKVHandler__hashByRev
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newPeerHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler__ServeHTTP
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.allowMethod
public import Proof.net.http.NotFound
public import Proof.encoding.json.Results
public import Proof.encoding.json.EncoderModel
public import Proof.encoding.json.Codec.NewEncoder
public import Proof.encoding.json.Codec.Encoder__Encode_resp
public import Proof.encoding.json.MarshalHashKVResponsePtrBytes
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashByRevLinked
public import Proof.encoding.json.MarshalVersionsPtr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- **`etcdhttp.NewPeerHandler(lg, s)` on a started member** (proved; retires the interim axiom):
instantiates `NewPeerHandler_dist.wp_proofG` with all proved peer-route handlers and `raftNoPromote`
peer-address exclusion for `/members/promote/`. -/
theorem NewPeerHandler_dist.wp_proof [HasExt reflectExt] : NewPeerHandler_dist.spec (GF := GF) (hG := hG) := by
  letI : _root_.Perennial.encoding.json.EncoderRep GF :=
    _root_.Perennial.encoding.json.encRepModel (hG := hG)
  have hAllow : etcdhttp.allowMethod.spec (GF := GF) (hG := hG) :=
    etcdhttp.allowMethod.wp_proof http.RespHeader_ok http.Header.Set.wp_proof http.Error_ok
  have hNPH : etcdhttp.newPeerHandler.spec (GF := GF) :=
    etcdhttp.newPeerHandler.wp_proof http.NewServeMux_ok http.Handle_ok http.HandleFunc_ok
      http.mux_handlerOk_ok (fun H => http.NotFound.wp_proof H (http.Error_ok H))
      EtcdServer.wp_Cluster
  have hMarHKV : encoding.json.MarshalHashKVResponsePtr.specBytes (GF := GF) (hG := hG) :=
    encoding.json.MarshalHashKVResponsePtr.wp_proofBytes _root_.Perennial.encoding.json.Marshal.wp
      etcdserverpb.HashKVResponse.wp_JSONModelMarshalPtr
  have hAtt : EtcdServer.attach.spec (GF := GF) (hG := hG) := EtcdServer.attach.wp_proof
  have hHKV : EtcdServer.HashKVHandler.spec (GF := GF) (hG := hG) :=
    EtcdServer.HashKVHandler.wp_proof EtcdServer.wp_Logger
      (hashKVHandler.ServeHTTP.wp_proof http.RespHeader_ok http.Header.Set.wp_proof http.Header.Get.wp_proof
        http.Error_ok http.respWrite_ok http.bodyRead_ok http.ReadAll_ok http.ReqBodyClose_ok
        membership.RaftCluster.wp_ID types.ID.wp_String EtcdServer.wp_Cluster
        (hashKVHandler.hashByRev.wp_proof hAtt EtcdServer.wp_KV mvcc.api.mvccApi_persistent_law_holds
          mvcc.api.store.HashStorage.wp_linked_answer mvcc.api.watchableStore.HashStorage.wp_linked_answer)
        EtcdGrove.errors.wp_Is
        encoding.json.wp_UnmarshalHashKVRequestPtr hMarHKV zap.Logger.wp_Warn zap.wp_Error
        zap.wp_Int64)
  have hMem : etcdhttp.peerMembersHandler.ServeHTTP.spec (GF := GF) (hG := hG) etcdhttp.rcClusterOk :=
    etcdhttp.peerMembersHandler.ServeHTTP.wp_proof hAllow http.RespHeader_ok http.Header.Set.wp_proof
      http.Error_ok membership.RaftCluster.wp_ID types.ID.wp_String membership.RaftCluster.wp_Members
      zap.wp_Error zap.Logger.wp_Warn _root_.Perennial.encoding.json.NewEncoder.wp_proof
      (_root_.Perennial.encoding.json.Encoder.Encode_resp.wp_proof _root_.Perennial.encoding.json.marshalAny.wp http.respWrite_ok)
      _root_.Perennial.encoding.json.marshalElems.wp membership.Member.wp_JSONModelMarshalPtr
  have hSV : EtcdServer.StorageVersion.spec (GF := GF) (hG := hG) :=
    EtcdServer.StorageVersion.wp_proof hAtt
      (EtcdServer.storageVersion.wp_proof backend.backend.wp_ReadTx backend.readTx.wp_RLock
        backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name
        schema.bucket.wp_IsSafeRangeBucket schema.wp_DetectSchemaVersion zap.wp_Error zap.Logger.wp_Warn)
  have hMarVer : encoding.json.MarshalVersionsPtr.spec (GF := GF) (hG := hG) :=
    encoding.json.MarshalVersionsPtr.wp_proof _root_.Perennial.encoding.json.Marshal.wp
      version.Versions.wp_JSONModelMarshalPtr
  have hVerH : etcdhttp.versionHandler.spec (GF := GF) (hG := hG) :=
    etcdhttp.versionHandler.wp_proof EtcdServer.wp_ClusterVersion hSV semver.Version.wp_String
      (etcdhttp.serveVersion.wp_proof http.RespHeader_ok http.Header.Set.wp_proof http.respWrite_ok
        hAllow hMarVer)
  intro _
  exact NewPeerHandler_dist.wp_proofG mvcc.api.mvccApi_persistent_law_holds hNPH
    EtcdServer.wp_RaftHandler EtcdServer.wp_LeaseHandler hHKV EtcdServer.wp_DowngradeEnabledHandler
    hMem hVerH

end proof

end etcd_dist
end EtcdGrove
end Perennial

end

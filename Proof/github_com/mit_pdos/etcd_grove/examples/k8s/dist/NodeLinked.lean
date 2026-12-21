/-
Lean-first (no Rocq counterpart).

# k8s-dist K12b-15: the client machines' proofs linked (K12 S8 prep, `notes/k8s-dist-k12-scope.md`, "The linking
inventory")

The client machines' closed linked results, by hand as `RunStoreLinked.lean`: `wp_holdForever`, `wp_newKubeClient`
(over `kubernetes/Link.lean`'s `New`), `wp_StoreCodec` (the store service's codec over `enc`, as
`CompactorLinked.wp_compactorCodec`), `wp_StoreNode` (an API server machine, at its share `sN`), `wp_CompactorNode`
(a compactor machine, at `cN`; `ConnectRetry` over `newClient`'s linked proof) and `wp_RunCompactor` (the compactor
orchestrator, at `cO`), each applied to its callees' linked results (`compactor/DistLinked.lean`, `k8s/etcd3/Link.lean`,
`remote/Link.lean`, `EtcdClientDistLinked.distEtcd_laws_law_holds`, N3's reviewed `Watch_dist.wp_proof`). No hypothesis
is left: the shares `sN`, `cN`, `cO` are definitions, which S8's start produces.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreNode
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CompactorNode
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunCompactor
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.holdForever
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.newKubeClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.storeClients
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreCodec
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.EncInput
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DecInput
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.EncStoreOut
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DecOutput
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.encOutput
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.encObj
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.decObj
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunStoreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CompactorLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.EtcdClientDistLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.DistLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.IsWrite
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ObjSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ConnectRetry
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CallAll
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Rotate
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Link
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Init
public import Proof.go_uber_org.zap.NewNop
public import Proof.context.ErrAny
public import Proof.strconv.Itoa
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Link
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [NaInvG GF]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
variable [ks_sem : k8s_io.apiserver.pkg.storage.etcd3.Assumptions]
variable [srv_sem' : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [ctx_sem : _root_.Perennial.context.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [perclient_sem : github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Assumptions]

theorem wp_holdForever : holdForever.spec (GF := GF) (hG := hG) :=
  holdForever.wp_proof time.Sleep.wp_proof

theorem wp_newKubeClient [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : newKubeClient.spec (GF := GF) (hG := hG) :=
  newKubeClient.wp_proof EtcdGrove.kubernetes.wp_New zap.NewNop.wp_proof EtcdGrove.etcdstart.grpc.wp_WithNoProxy
    time.Sleep.wp_proof

/-- The store service's codec, linked over `enc`. -/
theorem wp_StoreCodec : StoreCodec.spec (GF := GF) (hG := hG) :=
  StoreCodec.wp_proof
    (EncInput.wp_proof EtcdGrove.enc.Enc.wp_Int EtcdGrove.enc.Enc.wp_Str EtcdGrove.enc.Enc.wp_Bool
      (encObj.wp_proof EtcdGrove.enc.Enc.wp_Str EtcdGrove.enc.Enc.wp_U64 EtcdGrove.enc.Enc.wp_Bool)
      EtcdGrove.enc.Enc.wp_I64)
    (DecInput.wp_proof EtcdGrove.enc.Dec.wp_Int EtcdGrove.enc.Dec.wp_Str EtcdGrove.enc.Dec.wp_Bool
      (decObj.wp_proof EtcdGrove.enc.Dec.wp_Str EtcdGrove.enc.Dec.wp_U64 EtcdGrove.enc.Dec.wp_Bool)
      EtcdGrove.enc.Dec.wp_I64 EtcdGrove.enc.wp_NewDec EtcdGrove.enc.Dec.wp_Done)
    (EncStoreOut.wp_proof (encOutput.wp_proof EtcdGrove.enc.Enc.wp_Int EtcdGrove.enc.Enc.wp_Str
      EtcdGrove.enc.Enc.wp_I64 EtcdGrove.enc.Enc.wp_U64 EtcdGrove.enc.Enc.wp_Bool))
    (DecOutput.wp_proof EtcdGrove.enc.Dec.wp_Int EtcdGrove.enc.Dec.wp_Str EtcdGrove.enc.Dec.wp_I64
      EtcdGrove.enc.Dec.wp_U64 EtcdGrove.enc.Dec.wp_Bool EtcdGrove.enc.wp_NewDec EtcdGrove.enc.Dec.wp_Done)
    (k8s_etcd3.IsWrite.wp_proof k8s_etcd3.wp_isWrite)

/-- **An API server machine, linked** (at its share `sN`). -/
theorem wp_StoreNode [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : StoreNode.spec (GF := GF) (hG := hG) (sN (hG := hG)) :=
  StoreNode.wp_proof (etcd_putget_dist.wenv_nonempty mvcc.api.mvccApi_names_nonempty_law_holds)
    etcd_dist.Rotate.wp_proof wp_newKubeClient k8s_etcd3.wp_NewStoreOnly k8s_etcd3.wp_Serve wp_StoreCodec
    (fun {_ _} => EtcdGrove.remote.wp_Serve) storeClients.wp_proof wp_holdForever wp_compacted
    k8s.distEtcd_laws_law_holds (fun {_} => etcd_dist.Watch_dist.wp_proof client.v3.watcher.wp_Watch context.ErrAny.wp_proof) context.ErrAny.wp_proof
    EtcdGrove.rpctypesEtcdError_asTarget k8s_etcd3.storageErrTyOk_holds

/-- **A compactor machine, linked** (at its share `cN`). -/
theorem wp_CompactorNode [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : CompactorNode.spec (GF := GF) (hG := hG) (cN (hG := hG)) :=
  CompactorNode.wp_proof (etcd_putget_dist.wenv_nonempty mvcc.api.mvccApi_names_nonempty_law_holds)
    (fun {_} => etcd_dist_client.ConnectRetry.wp_proof
      (etcd_dist_client.newClient.wp_proof zap.NewNop.wp_proof etcdstart.wp_NewClients) time.Sleep.wp_proof)
    etcd_dist.Rotate.wp_proof k8s_compactor.wp_WriterAt k8s_compactor.wp_Sample k8s_compactor.wp_NewOwn
    k8s_compactor.wp_NewShared wp_compactorCodec (fun {_ _} => EtcdGrove.remote.wp_Serve)
    k8s.distEtcd_laws_law_holds (fun {_} => etcd_dist.Watch_dist.wp_proof client.v3.watcher.wp_Watch context.ErrAny.wp_proof) context.ErrAny.wp_proof
    EtcdGrove.rpctypesEtcdError_asTarget

/-- **The compactor orchestrator, linked** (at its share `cO`). -/
theorem wp_RunCompactor [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : RunCompactor.spec (GF := GF) (hG := hG) (cO (hG := hG)) :=
  RunCompactor.wp_proof wp_AwaitAccept etcd_dist_client.CallAll.wp_proof
    (fun {_ _} => EtcdGrove.remote.wp_Report) wp_compactorCodec k8s_compactor.wp_CheckLog ended.wp_proof
    (itoa.wp_proof strconv.Itoa.wp_proof)

end linked

end k8s_dist
end EtcdGrove
end Perennial

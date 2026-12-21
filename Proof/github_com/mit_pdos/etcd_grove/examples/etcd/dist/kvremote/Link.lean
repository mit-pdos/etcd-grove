/-
`examples/etcd/dist/kvremote`'s linked results: every proved function's proof applied to its callees'
linked proofs (`enc`'s, `EtcdGrove.enc`; txnwork's `IsWrite`, `Model` and `Gen`, from txnwork's `Link`;
`remote`'s `Run` and `ServeClient`, `EtcdGrove.remote`).
Hand-written, as `enc`'s (`etc/gen-link.py` has no mode for it).
The Node (`wp_NodeT`, `wp_Node`) is linked over `Call_dist_holds` (the client's linked KV specs, at the
client's `isKv` of the auth-off view; stage B′) and the case its proof leaves open, P5's
`nodeKeepWrite_pending.law` (`NodeKeep.lean`), by `nodeKeepWrite_pending_law_holds`: since P5 (kvscw, #84,
2026-12-06) the law is vacuous, a generated transaction being `txn.txnPlainK` (`etcd_txnlin.not_txnKeepW`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.Link
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVViewRawLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encVR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decVR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encCmp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decCmp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encCmps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decCmps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decLen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encROpt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decROpt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encTOp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decTOp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encTOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decTOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encNode
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decNode
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encKVs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decKVs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.encTRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decTRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.EncInput
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.DecInput
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.EncOutput
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.DecOutput
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Codec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Orch
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Node
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallDistLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.go_uber_org.zap.NewNop
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsShares
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NodeWith
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NodeNS
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallNs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.callNs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.callRangeNs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.callPutNs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.callDelNs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.callTxnNs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Namespaced
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Ordered
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.OrderViolation
public import Proof.go_etcd_io.etcd.client.v3.ordering.Link

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

namespace EtcdGrove.kvremote

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open EtcdGrove.enc

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [txnwork_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]
variable [NaInvG GF]

theorem wp_encVR : encVR.spec (GF := GF) (hG := hG) := encVR.wp_proof Enc.wp_Str Enc.wp_I64
theorem wp_decVR : decVR.spec (GF := GF) (hG := hG) := decVR.wp_proof Dec.wp_Str Dec.wp_I64
theorem wp_encCmp : encCmp.spec (GF := GF) (hG := hG) := encCmp.wp_proof Enc.wp_Int Enc.wp_Str Enc.wp_I64
theorem wp_decCmp : decCmp.spec (GF := GF) (hG := hG) := decCmp.wp_proof Dec.wp_Int Dec.wp_Str Dec.wp_I64
theorem wp_encCmps : encCmps.spec (GF := GF) (hG := hG) := encCmps.wp_proof Enc.wp_Int wp_encCmp
theorem wp_decLen : decLen.spec (GF := GF) (hG := hG) := decLen.wp_proof Dec.wp_Int
theorem wp_decCmps : decCmps.spec (GF := GF) (hG := hG) := decCmps.wp_proof wp_decLen wp_decCmp
theorem wp_encROpt : encROpt.spec (GF := GF) (hG := hG) := encROpt.wp_proof Enc.wp_Int Enc.wp_I64 Enc.wp_Bool
theorem wp_decROpt : decROpt.spec (GF := GF) (hG := hG) := decROpt.wp_proof Dec.wp_Int Dec.wp_I64 Dec.wp_Bool
theorem wp_encTOp : encTOp.spec (GF := GF) (hG := hG) := encTOp.wp_proof Enc.wp_Int Enc.wp_Str wp_encROpt
theorem wp_decTOp : decTOp.spec (GF := GF) (hG := hG) := decTOp.wp_proof Dec.wp_Int Dec.wp_Str wp_decROpt
theorem wp_encTOps : encTOps.spec (GF := GF) (hG := hG) := encTOps.wp_proof Enc.wp_Int wp_encTOp
theorem wp_decTOps : decTOps.spec (GF := GF) (hG := hG) := decTOps.wp_proof wp_decLen wp_decTOp
theorem wp_encNode : encNode.spec (GF := GF) (hG := hG) := encNode.wp_proof wp_encCmps wp_encTOps
theorem wp_decNode : decNode.spec (GF := GF) (hG := hG) := decNode.wp_proof wp_decCmps wp_decTOps
theorem wp_encKVs : encKVs.spec (GF := GF) (hG := hG) := encKVs.wp_proof Enc.wp_Int Enc.wp_Str wp_encVR
theorem wp_decKVs : decKVs.spec (GF := GF) (hG := hG) := decKVs.wp_proof wp_decLen Dec.wp_Str wp_decVR
theorem wp_encTRes : encTRes.spec (GF := GF) (hG := hG) :=
  encTRes.wp_proof Enc.wp_Int Enc.wp_I64 Enc.wp_Bool wp_encKVs
theorem wp_decTRes : decTRes.spec (GF := GF) (hG := hG) :=
  decTRes.wp_proof Dec.wp_Int Dec.wp_I64 Dec.wp_Bool wp_decKVs
theorem wp_EncInput : EncInput.spec (GF := GF) (hG := hG) :=
  EncInput.wp_proof Enc.wp_Int Enc.wp_Str wp_encROpt wp_encCmps wp_encTOps wp_encNode Enc.wp_Bool
theorem wp_DecInput : DecInput.spec (GF := GF) (hG := hG) :=
  DecInput.wp_proof wp_NewDec Dec.wp_Done Dec.wp_Int Dec.wp_Str wp_decROpt wp_decCmps wp_decTOps wp_decLen
    wp_decNode Dec.wp_Bool
theorem wp_EncOutput : EncOutput.spec (GF := GF) (hG := hG) :=
  EncOutput.wp_proof Enc.wp_Bool Enc.wp_Int Enc.wp_I64 wp_encTRes wp_encKVs
theorem wp_DecOutput : DecOutput.spec (GF := GF) (hG := hG) :=
  DecOutput.wp_proof wp_NewDec Dec.wp_Done Dec.wp_Int Dec.wp_I64 Dec.wp_Bool wp_decLen wp_decTRes wp_decKVs
theorem wp_Codec : Codec.spec (GF := GF) (hG := hG) :=
  Codec.wp_proof wp_EncInput wp_DecInput wp_EncOutput wp_DecOutput EtcdGrove.etcd_txnlin.wp_IsWrite

end linked


section linkedNet
open Net
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [txnwork_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]
variable [π : NetProtoGS] [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]
variable [NaInvG GF]

theorem wp_Orch [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Orch.spec (GF := GF) (hG := hG) :=
  Orch.wp_proof EtcdGrove.etcd_txnlin.wp_Model wp_Codec EtcdGrove.etcd_txnlin.wp_Gen EtcdGrove.remote.wp_Run

/-- `Orch` at any far-side state (etcd-grove#100: the namespaced store's), linked. -/
theorem wp_OrchS [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Orch.specS (GF := GF) (hG := hG) :=
  Orch.wp_proofS EtcdGrove.etcd_txnlin.wp_Model wp_Codec EtcdGrove.etcd_txnlin.wp_Gen EtcdGrove.remote.wp_Run

end linkedNet

section linkedNode
open Net
open EtcdGrove.etcd_dist
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [txnlin_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]
variable [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [π : NetProtoGS] [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]
variable [NaInvG GF]

/-- **The keep-lease transaction write's case is empty** (kvscw P5, #84, 2026-12-06): a generated input is
not `txnKeepW` (`etcd_txnlin.not_txnKeepW`: its transaction is `txn.txnPlainK`, which `txn.Commit.spec`'s
update admits). -/
theorem nodeKeepWrite_pending_law_holds : nodeKeepWrite_pending.law (GF := GF) (hG := hG) := by
  intro G T cl api eps V Γ y x Ψ _ _ _ hK
  exact absurd hK (EtcdGrove.etcd_txnlin.not_txnKeepW x.1 x.2.1)

/-- The kv Node over an extension, linked: `Call` across machines from `Call_dist_holds` (the client's
linked KV specs); the keep-lease transaction write's case, empty since P5 (`nodeKeepWrite_pending_law_holds`). -/
theorem wp_NodeT [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : Node.specT (GF := GF) (hG := hG) :=
  Node.wp_proofT zap.NewNop.wp_proof EtcdGrove.etcdstart.wp_NewClients wp_Codec
    EtcdGrove.etcd_txnlin.Call_dist_holds
    (fun _ => EtcdGrove.remote.wp_ServeClient)
    nodeKeepWrite_pending_law_holds

/-- The kv Node, linked (`wp_NodeT` with no extension). -/
theorem wp_Node [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : Node.spec (GF := GF) (hG := hG) :=
  fun G c addr eps epsL => wp_NodeT G (fun _ => iprop(True)) (fun _ _ => by iintro -; imodintro; itrivial)
    c addr eps epsL

theorem wp_Namespaced : Namespaced.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcd_dist.Namespaced.wp_proof EtcdGrove.«namespace».wp_NewKV

theorem wp_OrderViolation : OrderViolation.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcd_dist.OrderViolation.wp_proof

theorem wp_Ordered : Ordered.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcd_dist.Ordered.wp_proof wp_Namespaced EtcdGrove.ordering.wp_NewKV wp_OrderViolation

theorem wp_callRange_ns [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.etcd_txnlin.callRange_ns.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcd_txnlin.callRange_ns.wp_proof EtcdGrove.etcd_txnlin.context.wp_WithTimeoutBackground
    context.wp_ErrAny EtcdGrove.etcd_txnlin.wp_rangeOpts EtcdGrove.etcd_txnlin.wp_kvsFrom

theorem wp_callPut_ns [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.etcd_txnlin.callPut_ns.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcd_txnlin.callPut_ns.wp_proof EtcdGrove.etcd_txnlin.context.wp_WithTimeoutBackground
    context.wp_ErrAny EtcdGrove.etcd_txnlin.wp_putOpts EtcdGrove.etcd_txnlin.wp_prevOpts
    EtcdGrove.etcd_txnlin.wp_failOf EtcdGrove.etcd_txnlin.wp_kvsFrom

theorem wp_callDel_ns [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.etcd_txnlin.callDel_ns.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcd_txnlin.callDel_ns.wp_proof EtcdGrove.etcd_txnlin.context.wp_WithTimeoutBackground
    context.wp_ErrAny EtcdGrove.etcd_txnlin.wp_delOpts EtcdGrove.etcd_txnlin.wp_prevOpts
    EtcdGrove.etcd_txnlin.wp_kvsFrom

theorem wp_callTxn_ns [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.etcd_txnlin.callTxn_ns.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcd_txnlin.callTxn_ns.wp_proof EtcdGrove.etcd_txnlin.context.wp_WithTimeoutBackground
    context.wp_ErrAny EtcdGrove.etcd_txnlin.wp_topTx EtcdGrove.etcd_txnlin.wp_cmpsFor
    EtcdGrove.etcd_txnlin.wp_opsOf EtcdGrove.etcd_txnlin.wp_txnRes EtcdGrove.etcd_txnlin.wp_failOf

theorem wp_call_ns [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.etcd_txnlin.call_ns.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcd_txnlin.call_ns.wp_proof wp_callRange_ns wp_callPut_ns wp_callDel_ns wp_callTxn_ns

theorem wp_Call_ns [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    EtcdGrove.etcd_txnlin.Call_ns.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcd_txnlin.Call_ns.wp_proof wp_call_ns

/-- The kv workload's client machine through the ordering and namespace wrappers, linked (etcd-grove#100, #101
item 8), over the raw `*kv`'s view law (`client.kvViewRaw_law_holds`), `namespace`'s and `ordering`'s linked
`wp_NewKV`. -/
theorem wp_NodeNS [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    NodeNS.specWith (GF := GF) (hG := hG) (kvNodePreNsL (GF := GF) (ρ := ρ) kvAll) :=
  NodeNS.wp_proof zap.NewNop.wp_proof EtcdGrove.etcdstart.wp_NewClientsO wp_Ordered wp_Codec wp_Call_ns
    (fun _ => EtcdGrove.remote.wp_ServeClient) EtcdGrove.client.kvViewRaw_law_holds kvAll

end linkedNode

end EtcdGrove.kvremote
end Perennial

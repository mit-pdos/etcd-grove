/-
The EPaxos kit's links (craq's `examples/craqnet/Link.lean`, paxos's `Linked.lean`): every proof of
the kit applied to its callees' results. The master package's (`master/Link.lean`: `master.wp_New`,
`master.wp_Run`, the receivers' bodies), the epaxos package's (`epaxos/Link.lean`: `wp_New`;
`epaxos/Rpc.lean`: the replica's `BeTheLeader`/`Ping`), the RPC layer's (`NetRpc/`: the clients'
calls from Net's `Client.Call` and the codec's laws, the receivers from the server codec's laws),
the wire's (`wire/Link.lean`), dlog's, Net's (`Listen`, `DialTimeout`, `Conn.*`, net/rpc's
`SetCodec`, `Client.Call`, `Client.Close`), bufio's, `time.Sleep`, primitive's `RandomUint64`, and
remote's `ServeClient`/`Check`; the driver's deployment functions (`WellFormed` over `scw.AddrOk`,
`port` over `scw.Decimal`, `host`, `itoa`, `RPCAddr`, `portAlone`, `Deployment.Addrs`); then the entry points
`Master`, `Replica`, `Client`, `Orch` on the well-formed deployment (`EpCfg`) and their `_bad`
versions on any other. net/rpc over HTTP is
`Net/`'s specs (`netRpcHttpHyp`, bundled as `RpcHttpHyp`, `Interface/RpcHttpHyps.lean`); the
addresses' protocols (`RpcHttpAddr`) and gods' treemap (`StateTreemap`, `Interface/Treemap.lean`)
stay instance arguments, which the top-level proof gives.
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.ServerProof
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.EntryBad
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.WellFormed
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Link
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.portAlone
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.host
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.port
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.itoa
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.RPCAddr
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Deployment__Addrs
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.ServeHelpers
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Register
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.ClientProof
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.OpProof
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.KitProof
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.ModelProof
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.master.Results
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.Results
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.Rpc
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.NetRpc.Calls
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.NetRpc.Bindings
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.NetRpc.CodecProof
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.NetRpc.CodecSrvProof
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.wire.Results
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.wire.Misc.Dlog
public import Net.Proof.net.rpc.Results
public import Net.Proof.net.rpc.HandleHTTP
public import Net.Proof.net.rpc.Server__HandleHTTP
public import Net.Proof.net.http.Handle
public import Net.Proof.net.http.Results
public import Net.Proof.net.http.Serve
public import Net.Proof.net.Listen
public import Net.Proof.net.DialTimeout
public import Net.Proof.net.Conn__Read
public import Net.Proof.net.Conn__Write
public import Net.Proof.net.Conn__Close
public import Proof.bufio.NewWriter
public import Proof.bufio.NewWriterSize
public import Proof.bufio.NewWriterSizeRep
public import Proof.bufio.NewReaderOk
public import Proof.bufio.NewReaderSize
public import Proof.bufio.Writer__WriteByte
public import Proof.bufio.Writer__Flush
public import Perennial.Proof.time.Link
public import Perennial.Proof.github_com.goose_lang.primitive.Link
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.dsvepaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.github_com.imdea_software.swiftpaxos_epaxos
  Perennial.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet
open Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote

section deploy
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : examples.epaxosnet.Assumptions]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [master.Assumptions] [epaxos.Assumptions] [log.Assumptions] [net.http.Assumptions]


theorem wp_port : port.spec (GF := GF) (hG := hG) := port.wp_proof EtcdGrove.scw.wp_Decimal

theorem wp_RPCAddr : RPCAddr.spec (GF := GF) (hG := hG) :=
  RPCAddr.wp_proof host.wp_proof wp_port itoa.wp_proof

theorem wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG) :=
  WellFormed.wp_proof Deployment.Addrs.wp_proof EtcdGrove.scw.wp_AddrOk wp_RPCAddr (portAlone.wp_proof wp_port)

/-! ## The entry points on a malformed deployment -/

theorem wp_Orch_bad : Orch.specBad (GF := GF) (hG := hG) := Orch.wp_proofBad wp_WellFormed

theorem wp_Client_bad : Client.specBad (GF := GF) (hG := hG) := Client.wp_proofBad wp_WellFormed

theorem wp_Master_bad : Master.specBad (GF := GF) (hG := hG) := Master.wp_proofBad wp_WellFormed

theorem wp_Replica_bad : Replica.specBad (GF := GF) (hG := hG) := Replica.wp_proofBad wp_WellFormed

end deploy

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EpCfg]
variable [sem : go.Semantics]
variable [package_sem' : examples.epaxosnet.Assumptions]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [master.Assumptions] [epaxos.Assumptions] [log.Assumptions] [net.http.Assumptions]
variable [io.Assumptions] [state.Assumptions] [github_com.emirpasic.gods.maps.treemap.Assumptions]
variable [replica.Assumptions] [replica.defs.Assumptions] [bufio.Assumptions]
variable [bvi : go.BasicIntoValInj] [NaInvG GF] [TH : StateTreemap GF]

/-- `nodeConfig`, over `digit`. -/
theorem wp_nodeConfig : nodeConfig.spec (GF := GF) (hG := hG) :=
  nodeConfig.wp_proof digit.wp_proof

/-- The clients' calls (`NetRpc/Calls.lean`), from Net's `Client.Call` and the codec's laws. -/
theorem wp_btlCall : btlCall.spec (GF := GF) :=
  btlCall_holds epCodecLaws net.rpc.Client.Call.wp

theorem wp_pingCall : pingCall.spec (GF := GF) :=
  pingCall_holds epCodecLaws net.rpc.Client.Call.wp

theorem wp_registerCall : registerCall.spec (GF := GF) :=
  registerCall_holds epCodecLaws net.rpc.Client.Call.wp

/-- The master's receiver (`NetRpc/Bindings.lean`), from its method bodies. -/
theorem wp_masterRcv [HasExt reflectExt] (γ : EpNames) : masterRcv.spec (GF := GF) γ (isMaster γ) :=
  epaxosnet.rpcReceiver.wp_proofMasterRcv epSrvCodecLaws epArgFacts epDecLen γ (isMaster γ) (master.wp_Register γ)
    (master.wp_GetLeader γ) (master.wp_GetReplicaList γ)

/-- A replica's receiver, from its `BeTheLeader`/`Ping` (`epaxos/Rpc.lean`). -/
theorem wp_replicaRcv (γ : EpNames) (i : Nat) : replicaRcv.spec (isReplica (GF := GF) γ i) :=
  epaxosnet.rpcReceiver.wp_proofReplicaRcv epSrvCodecLaws (isReplica γ i)
    (Replica.BeTheLeader.wp_proofBtl dlog.Logger.Println.wp_proofHolds γ i) (replica.Replica.Ping.wp_proof γ i)

/-- `RpcHttpHyp` holds: `Net/`'s specs of the net/rpc-over-HTTP calls, from `Net/`'s proofs
(`HandleHTTP` over net/http's `Handle`, and net/http's `Serve`: `Handle.wp` and `Serve.wp_rpc`,
proved; `Serve` over the interim context axioms). -/
theorem netRpcHttpHyp [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : RpcHttpHyp GF :=
  ⟨net.rpc.DialHTTP.wp,
    net.rpc.HandleHTTP.wp_proof
      (net.rpc.Server.HandleHTTP.wp_proof net.http.Handle.wp net.rpc.Server.ServeHTTP.wp),
    net.rpc.Register.wp_fresh, net.http.Serve.wp_rpc⟩

section rpcHttp
variable [RpcHttpAddr GF] [RpcHttpHyp GF]

theorem wp_register : register.spec (GF := GF) (hG := hG) :=
  register.wp_proof wp_registerCall net.rpc.Client.Close.wp

/-- The master's machine. -/
theorem wp_Master [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : Master.spec (GF := GF) (hG := hG) :=
  Master.wp_proof wp_WellFormed wp_port net.rpc.SetCodec.wp wp_nodeConfig master.wp_New
    (fun γ W => master.wp_Run wp_btlCall wp_pingCall γ W (wp_masterRcv γ))

/-- Every replica's machine. -/
theorem wp_Replica [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Replica.spec (GF := GF) (hG := hG) :=
  Replica.wp_proof isReplica wp_WellFormed net.rpc.SetCodec.wp wp_nodeConfig host.wp_proof wp_port
    wp_RPCAddr wp_register wp_New wp_replicaRcv net.Listen.wp_proof

end rpcHttp

/-- `Op`, over the wire's, Net's and bufio's proofs. -/
theorem wp_Op : examples.epaxosnet.Op.spec (GF := GF) (hG := hG) :=
  Op.wp_proof state.NIL.wp_proof replica.defs.Propose.Marshal.wp_proof
    replica.defs.ProposeReplyTS.Unmarshal.wp_proof net.DialTimeout.wp_proof net.Conn.Read.wp_proof
    net.Conn.Write.wp_proof net.Conn.Close.wp_proof
    (EtcdGrove.bufio.NewWriter.wp_proof
      (EtcdGrove.bufio.NewWriterSize.wp_proof EtcdGrove.bufio.NewWriterSize.wp_proofRep))
    (EtcdGrove.bufio.NewReader.wp_proofOk
      (EtcdGrove.bufio.NewReader.wp_proofE EtcdGrove.bufio.NewReaderSize.wp_proofE))
    (EtcdGrove.bufio.Writer.WriteByte.wp_proof EtcdGrove.bufio.Writer.Flush.wp_proof)
    EtcdGrove.bufio.Writer.Flush.wp_proof

variable [ρ : RemoteGS]

/-- Every client machine. -/
theorem wp_Client [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Client.spec (GF := GF) (hG := hG) :=
  Client.wp_proof wp_WellFormed wp_Op Codec.wp_proof time.wp_Sleep time.wp_Now time.wp_Since
    EtcdGrove.remote.wp_ServeClient

/-- The orchestrator. -/
theorem wp_Orch [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Orch.spec (GF := GF) (hG := hG) :=
  Orch.wp_proof wp_WellFormed Model.wp_proof Codec.wp_proof
    (Gen.wp_proof github_com.goose_lang.primitive.wp_RandomUint64) EtcdGrove.remote.wp_Check

end linked

end Perennial.EtcdGrove.dsvepaxos

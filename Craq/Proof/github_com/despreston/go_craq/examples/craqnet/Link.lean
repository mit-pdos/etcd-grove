/-
craq's links (the lab's `Craq/Proof/Link.lean`, onto remote and Net): every proof applied
to its callees' results. The protocol's laws (`Protocol/`), the codec's laws (`CodecProof.lean`),
the store, node and coordinator specs, transport/netrpc's clients, the configuration messages over
Net's `net` specs, Net's `SetCodec`, remote's `Check`/`ServeClient`; the deployment's check
(`WellFormed`); then the four entry points `Orch`, `Client`, `Coordinator`, `Node` and their
malformed-deployment variants; net/rpc's client over HTTP (`DialHTTP`) is Net's (models-rpc-http's
`net.rpc.DialHTTP.wp`, in `RpcClientSpecs`, over Perennial's proofs of `strings.Cut`/`TrimLeft`),
and so are the package-level `rpc.RegisterName` of a fresh name (`net.rpc.RegisterName.wp_fresh`)
`rpc.HandleHTTP` (`net.rpc.HandleHTTP.wp_proof`, over net/http's `Handle`) and
`http.ListenAndServe` (`net.http.ListenAndServe.wp_rpc`). `LogSpecs` (the `*Logger` specs) is made from the axioms of `Craq/LogAx.lean` by the statement's proof
(F1, RemoveNode's obligation: `cnewArg_RemoveNode`; F3, the nodes' `errOk`: `nodeSpec_errOk`).
-/
module

public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.ClientProof
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.ServerProof
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.KitProof
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.ModelProof
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.EntryBad
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.WellFormed
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.Deployment__Addrs
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Link
public import Craq.Proof.github_com.despreston.go_craq.Craq.Protocol.All
public import Craq.Proof.github_com.despreston.go_craq.Craq.Protocol.Simple
public import Craq.Proof.github_com.despreston.go_craq.Craq.Protocol.Pure
public import Craq.Proof.github_com.despreston.go_craq.Craq.Protocol.Commit
public import Craq.Proof.github_com.despreston.go_craq.Craq.CodecProof
public import Craq.Proof.github_com.despreston.go_craq.Craq.Kv.New
public import Craq.Proof.github_com.despreston.go_craq.Craq.Coord.All
public import Craq.Proof.github_com.despreston.go_craq.Craq.Node.Svc
public import Craq.Proof.github_com.despreston.go_craq.Craq.Node.Start
public import Craq.Proof.github_com.despreston.go_craq.Craq.Node.New
public import Net.Proof.net.rpc.Results
public import Net.Proof.net.http.ListenAndServe
public import Net.Proof.net.rpc.HandleHTTP
public import Net.Proof.net.rpc.Server__HandleHTTP
public import Net.Proof.net.http.Handle
public import Net.Proof.net.http.Results
public import Net.Proof.net.Dial
public import Net.Proof.net.Listen
public import Net.Proof.net.Listener__Accept
public import Net.Proof.net.Conn__Read
public import Net.Proof.net.Conn__Write
public import Net.Proof.net.Conn__Close
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.craq

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.github_com.despreston.go_craq Perennial.github_com.despreston.go_craq.examples.craqnet
open Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : Perennial.github_com.despreston.go_craq.examples.craqnet.Assumptions]
variable [store.Assumptions] [store.kv.Assumptions] [transport.Assumptions]
variable [transport.netrpc.Assumptions] [node.Assumptions] [coordinator.Assumptions]
variable [net.rpc.Assumptions] [log.Assumptions] [π : NetProtoGS]
variable [bvi : go.BasicIntoValInj] [NaInvG GF]

/-- Net's net/rpc client specs, for the kit's rpc clients (`Craq/Hyps.lean`'s `RpcClientSpecs`):
`Client.Call`, `Client.Close`, and models-rpc-http's `DialHTTP` (over `DialHTTPPath` and net/http's
`ReadResponse`, with Perennial's `strings.Cut`/`TrimLeft`). -/
instance rpcClientSpecs [HasExt reflectExt] : RpcClientSpecs GF :=
  ⟨net.rpc.Client.Call.wp_plain, net.rpc.Client.Close.wp,
    net.rpc.DialHTTP.wp_plain⟩

/-- The protocol's laws the node's proofs use. -/
theorem nodeLaws : NodeP.Laws (GF := GF) :=
  ⟨commit.holds, read.holds, tailTok_cvLb.holds, tailTok_lb.holds, cvLb_zero.holds,
    cvLb_mono.holds, valsElem_agree.holds, covers_nil.holds, roleHalf_agree.holds,
    roleHalf_update.holds, nlog_covers.holds, nlog_covers_le.holds, nlog_append.holds,
    covers_mono.holds, cvOf_append.holds, cvOf_commit.holds⟩

theorem wp_NewNodeClient [HasExt reflectExt] : netrpc.wp_NewNodeClient.spec (GF := GF) (hG := hG) :=
  let L := craqCodecLaws (GF := GF) (hG := hG)
  netrpcP.netrpc.NewNodeClient.wp_proof L.enc_EmptyArgs L.enc_WriteArgs L.enc_CommitArgs L.enc_string
    L.enc_NodeMeta L.enc_PropagateRequest L.dec_EmptyReply L.dec_VersionResponse L.dec_Item
    L.dec_PropagateResponse

theorem factory [HasExt reflectExt] : netrpc.factory.spec (GF := GF) (hG := hG) :=
  let L := craqCodecLaws (GF := GF) (hG := hG)
  netrpcP.factory L.enc_EmptyArgs L.enc_WriteArgs L.enc_CommitArgs L.enc_string
    L.enc_NodeMeta L.enc_PropagateRequest L.dec_EmptyReply L.dec_VersionResponse L.dec_Item
    L.dec_PropagateResponse

theorem wp_NewCoordinatorClient [HasExt reflectExt] : netrpc.wp_NewCoordinatorClient.spec (GF := GF) (hG := hG) :=
  let L := craqCodecLaws (GF := GF) (hG := hG)
  netrpcP.netrpc.NewCoordinatorClient.wp_proof L.enc_string L.enc_ClientWriteArgs L.dec_NodeMeta
    L.dec_EmptyReply

theorem wp_awaitConf : awaitConf.spec (GF := GF) (hG := hG) :=
  examples.craqnet.awaitConf.wp_proof net.Listen.wp_proof net.Listener.Accept.wp_proof
    net.Conn.Read.wp_proof net.Conn.Write.wp_proof net.Conn.Close.wp_proof

theorem wp_configure [LogSpecs GF] : configure.spec (GF := GF) (hG := hG) :=
  examples.craqnet.configure.wp_proof net.Dial.wp_proof net.Conn.Write.wp_proof net.Conn.Read.wp_proof
    net.Conn.Close.wp_proof

theorem wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG) :=
  WellFormed.wp_proof Deployment.Addrs.wp_proof EtcdGrove.scw.wp_AddrOk

/-- The coordinator's machine. -/
theorem wp_Coordinator [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [LogSpecs GF] [craq_dist.DeployCfg] [HasExt reflectExt] : Coordinator.spec (GF := GF) (hG := hG) :=
  Coordinator.wp_proof wp_WellFormed net.rpc.RegisterName.wp_fresh
    (net.rpc.HandleHTTP.wp_proof
      (net.rpc.Server.HandleHTTP.wp_proof net.http.Handle.wp net.rpc.Server.ServeHTTP.wp))
    net.rpc.SetCodec.wp coordinator.New.wp_proof coordinator.Coordinator.Start.wp_proof
    (coordinator.coord_svc assign.holds collect.holds) factory net.http.ListenAndServe.wp_rpc

/-- Every chain machine (F1 discharged, `cnewArg_RemoveNode`; F3 discharged, `nodeSpec_errOk`). -/
theorem wp_Node [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [LogSpecs GF] [craq_dist.DeployCfg] [HasExt reflectExt] : Node.spec (GF := GF) (hG := hG) :=
  Node.wp_proof wp_WellFormed net.rpc.RegisterName.wp_fresh
    (net.rpc.HandleHTTP.wp_proof
      (net.rpc.Server.HandleHTTP.wp_proof net.http.Handle.wp net.rpc.Server.ServeHTTP.wp))
    net.rpc.SetCodec.wp kvp.wp_New node.New.wp_proof
    (node.Node.Start.wp_proof nodeLaws) (node.node_svc nodeLaws) factory wp_NewCoordinatorClient
    net.http.ListenAndServe.wp_rpc wp_awaitConf
    (fun cfg a => nodeSpec_errOk cfg.γ cfg.chain a)

theorem wp_Client [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [LogSpecs GF] [ρ : RemoteGS] [craq_dist.DeployCfg] [HasExt reflectExt] :
    Client.spec (GF := GF) (hG := hG) :=
  Client.wp_proof wp_WellFormed wp_awaitConf net.rpc.SetCodec.wp wp_NewNodeClient
    wp_NewCoordinatorClient Codec.wp_proof EtcdGrove.remote.wp_ServeClient

theorem wp_Orch [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [LogSpecs GF] [ρ : RemoteGS] [craq_dist.DeployCfg] : Orch.spec (GF := GF) (hG := hG) :=
  Orch.wp_proof wp_WellFormed wp_configure Model.wp_proof Codec.wp_proof gens.wp_proof
    EtcdGrove.remote.wp_Check

theorem wp_Orch_bad : Orch.specBad (GF := GF) (hG := hG) := Orch.wp_proofBad wp_WellFormed
theorem wp_Client_bad : Client.specBad (GF := GF) (hG := hG) := Client.wp_proofBad wp_WellFormed
theorem wp_Coordinator_bad : Coordinator.specBad (GF := GF) (hG := hG) :=
  Coordinator.wp_proofBad wp_WellFormed
theorem wp_Node_bad : Node.specBad (GF := GF) (hG := hG) := Node.wp_proofBad wp_WellFormed

end linked

end Perennial.EtcdGrove.craq

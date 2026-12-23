/-
The epaxos package closed (the part of dsverify-lab's `Interface/Epaxos.lean` that needs neither the
kit's `Server` nor net/rpc): `epaxos.New`'s spec as the kit's `serve` calls it
(`EpaxosNewSpecEp`, `epaxos/New.lean`; the lab's statement without its `addrTok`: in `Net/` the right to listen at
a replica address is its `addrProto`'s, in `clientInvs`), from `New.wp_proofOf` with the handlers'
specs (`handlerSpecs_of`), the executor's (`executeCommandsSpec_of`), the replica package's
(`replica/Link.lean`) and the wire package's (`wire/Link.lean`) results.
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.New
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.HandlersLink
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.HandlePropose
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.ExecuteCommandsProof
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.replica.Results
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.wire.Results

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model

attribute [local instance] GooseGlobalGS.gooseInvGS

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [EpCfg]
variable [epaxos.Assumptions] [HasExt netExt] [π : NetProtoGS] [io.Assumptions]
variable [state.Assumptions] [github_com.emirpasic.gods.maps.treemap.Assumptions] [TH : StateTreemap GF]

/-- The handlers' specs as the run loop uses them. -/
theorem handlerSpecs_holds [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : HandlerSpecs (GF := GF) :=
  handlerSpecs_of replica.Replica.SendMsg.wp_proof replica.Replica.SlowQuorumSize.wp_proof
    state.NOOP.wp_proof dlog.Logger.Printf.wp_proofDlog (Replica.handlePropose.wp_proof replica.Replica.SendMsg.wp_proof)

/-- The executor goroutine's spec. -/
theorem executeCommandsSpec_holds : ExecuteCommandsSpec (GF := GF) :=
  executeCommandsSpec_of state.Command.Execute.wp_proof replica.Replica.ReplyProposeTS.wp_proof

theorem wp_New [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : EpaxosNewSpecEp (GF := GF) isReplica :=
  fun γ k i L sl cfg logger c =>
    New.wp_proofOf replica.New.wp_proof rpc.Table.Register.wp_proof
      replica.Replica.ConnectToPeers.wp_proof replica.Replica.ComputeClosestPeers.wp_proof
      replica.Replica.WaitForClientConnections.wp_proof dlog.Logger.Printf.wp_proofDlog
      state.Command.String.wp_proof handlerSpecs_holds executeCommandsSpec_holds
      γ k i L sl cfg logger c

end heap

end Perennial.github_com.imdea_software.swiftpaxos_epaxos

/-
Package `proxy`: `Proxy.Run`'s proof, linked from its pieces (`RunDefs.lean` states them):
`wp_Run` (`RunLoop.lean`) over the handlers, each over the specs of what it calls.
-/
module

public import QuePaxa.Proof.raxos.Proxy.RunLoop
public import QuePaxa.Proof.raxos.Proxy.RunFetch
public import QuePaxa.Proof.raxos.Proxy.RunTimer
public import QuePaxa.Proof.raxos.Proxy.RunNotify
public import QuePaxa.Proof.raxos.Proxy.RunClientBatch2
public import QuePaxa.Proof.raxos.Proxy.RunPropose
public import QuePaxa.Proof.raxos.Proxy.RunDecide
public import QuePaxa.Proof.raxos.Proxy.RunRecorder

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos


open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]

/-- `pr.Run()` (`Proxy.Run.spec`), from leader mode 2's `calculateSequence` and
`updateEpochTime` (`MabCalc.lean`). -/
theorem run_proof_of [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions] [hyp.AtoiSpec GF]
    (wp_calc : calculateSequence_spec (GF := GF) (hG := hG))
    (wp_uet : updateEpochTime_spec (GF := GF) (hG := hG)) : Proxy.Run.spec (GF := GF) (hG := hG) :=
  Proxy.Run.wp_proofCore
    (Proxy.handleClientBatch.wp_proof common.NewTimerWithCancel.wp_proof common.TimerWithCancel.SetTimeoutFuntion.wp_proof common.TimerWithCancel.Start.wp_proof
      Proxy.getLeaderSequence.wp_proof Proxy.getLeaderWait.wp_proof Proxy.handleDecisionNotification.wp_proof)
    (Proxy.proposeToIndex.wp_proof (Proxy.proposePreviousEpochSummary.wp_proof wp_calc))
    (Proxy.handleProposeResponse.wp_proof wp_uet) (Proxy.handleRecorderResponse.wp_proof wp_uet) Proxy.handleFetchResponse.wp_proof

end proofs

end Perennial.raxos

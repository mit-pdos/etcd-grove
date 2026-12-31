/-
Package `replica`'s results: the server's boot specs (`Replica.lean`), over the proxy's entry
points' proofs (`Proxy/Results`) and the hypotheses (`Hyp.lean`: gRPC, protobuf, math/rand,
sort.Ints, time.UTC, fmt.Println, sync.Map; `strconv.Atoi`'s value spec is proved,
`AtoiProof.lean`).

Changed against the lab: its `src_initialize'` (`raxos/replica/src`'s initialization from its
imports', over `Replica/{Init,Inits,HarnessInit}.lean`) is the generated
`raxos.replica.src.wp_initialize'` (`QuePaxa/Proof/raxos/replica/src/Init.lean`, whose package
fact is `srcState`) with the names-only libraries' `InitHyp`s; those three files are not ported.
-/
module

public import QuePaxa.Proof.raxos.Replica.Server
public import QuePaxa.Proof.raxos.Proxy.Results
public import QuePaxa.Proof.raxos.AtoiProof
public import QuePaxa.Proof.raxos.replica.src.ConsensusCodecOkLinked
public import Proof.google_golang_org.grpc.ClientConn__Invoke
public import Proof.google_golang_org.grpc.Dial
public import Proof.google_golang_org.grpc.DialContext
public import Proof.google_golang_org.grpc.withDefaultScheme
public import Proof.google_golang_org.grpc.WithLocalDNSResolution
public import Proof.google_golang_org.grpc.NewClientLinked
public import Proof.google_golang_org.grpc.ExitIdleModeLinked
public import Proof.google_golang_org.grpc.WithInsecure
public import Proof.google_golang_org.grpc.credentials.insecure.NewCredentials
public import Proof.google_golang_org.grpc.NewServer
public import Proof.google_golang_org.grpc.internal.stats.NewCombinedHandler
public import Proof.google_golang_org.grpc.internal.grpcsync.NewEvent
public import Proof.google_golang_org.grpc.chainUnaryServerInterceptors
public import Proof.google_golang_org.grpc.chainUnaryInterceptors
public import Proof.google_golang_org.grpc.chainStreamServerInterceptors
public import Proof.google_golang_org.grpc.chainStreamInterceptors
public import Proof.google_golang_org.grpc.Server__RegisterService
public import Proof.google_golang_org.grpc.Server__register
public import Proof.google_golang_org.grpc.Server__printf
public import Proof.google_golang_org.grpc.Server__wrapUnaryHandler
public import Proof.google_golang_org.grpc.Server__Serve
public import Perennial.Proof.context.Link

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]
  [raxos.examples.quepaxanet.Assumptions]
variable [net.Assumptions] [go.BasicIntoValInj]
variable [strconv.Assumptions] [fmt.Assumptions]

attribute [local instance] qpBufioDeps_holds qpNetDeps_holds qpFormatIntDeps_holds
  qpPrintfDeps_holds

theorem New.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [hyp.MapSpecs GF] [hyp.GrpcSpecs GF]
    [hyp.RandHyp GF] [hyp.UtcHyp GF] :
    New.spec (GF := GF) (hG := hG) :=
  New.wp_proofCore NewProxy.wp_proof

theorem Server.NetworkInit.wp_proof [ThreadBoundLe GF (2 ^ 30)] [hyp.GrpcSpecs GF]
    [hyp.RandHyp GF] [hyp.PrintlnHyp GF] [hyp.PbSpecs GF]
    [_root_.Perennial.bufio.Assumptions] [_root_.Perennial.io.Assumptions] [errors.Assumptions] :
    Server.NetworkInit.spec (GF := GF) (hG := hG) :=
  Server.NetworkInit.wp_proofCore Proxy.NetworkInit.wp_proof

theorem Server.StartProposers.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [hyp.GrpcSpecs GF]
    [hyp.RandHyp GF] :
    Server.StartProposers.spec (GF := GF) (hG := hG) :=
  Server.StartProposers.wp_proofCore

theorem Server.Run.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [hyp.GrpcSpecs GF]
    [hyp.RandHyp GF] [hyp.SortHyp GF] [time.Assumptions] :
    Server.Run.spec (GF := GF) (hG := hG) :=
  Server.Run.wp_proofCore Proxy.Run.wp_proof

/-- **The gRPC specs the replica's proofs take** (`hyp.GrpcSpecs`), from the main tree's linked proofs and
trust-boundary axioms (quepaxa-plain plan §8 step 5): `Dial` over `DialContext`, `WithInsecure`,
`NewServer`, `RegisterService`, `exitIdleMode` (proved, `ExitIdleModeLinked`), `NewClient` (proved, `NewClientLinked`, since
2026-12-03), the axioms `ClientConn.Invoke`, `Server.Serve`, and the six messages' codecs (proved, `consensusCodecs_linked`). -/
theorem grpcSpecs_linked [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : hyp.GrpcSpecs GF :=
    ⟨EtcdGrove.grpc.ClientConn.Invoke.wp_proof,
      EtcdGrove.grpc.Dial.wp_proof context.wp_Background
        (EtcdGrove.grpc.DialContext.wp_proof EtcdGrove.grpc.withDefaultScheme.wp_proof
          EtcdGrove.grpc.WithLocalDNSResolution.wp_proof EtcdGrove.grpc.wp_NewClient
          EtcdGrove.grpc.ClientConn.wp_exitIdleMode),
      EtcdGrove.grpc.WithInsecure.wp_proof EtcdGrove.insecure.NewCredentials.wp_proof,
      EtcdGrove.grpc.NewServer.wp_proof EtcdGrove.istats.NewCombinedHandler.wp_proof
        EtcdGrove.grpcsync.NewEvent.wp_proof
        (EtcdGrove.grpc.chainUnaryServerInterceptors.wp_proof
          EtcdGrove.grpc.chainUnaryInterceptors.wp_proof)
        (EtcdGrove.grpc.chainStreamServerInterceptors.wp_proof
          EtcdGrove.grpc.chainStreamInterceptors.wp_proof),
      EtcdGrove.grpc.Server.RegisterService.wp_proof
        (EtcdGrove.grpc.Server.register.wp_proof EtcdGrove.grpc.Server.printf.wp_proof
          EtcdGrove.grpc.Server.wrapUnaryHandler.wp_proof),
      EtcdGrove.grpc.Server.Serve.wp_proofSpec,
      consensusCodecs_linked⟩

end results

end Perennial.raxos

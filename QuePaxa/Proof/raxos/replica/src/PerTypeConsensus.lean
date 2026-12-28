/-
**The six messages of QuePaxa's `Consensus` gRPC service as message models** (`notes/quepaxa-plain-plan.md` §8,
step 5): requests `ProposerMessage` (`ESP`), `DecideRequest` (`FetchBatches`) and `Decisions` (`InformDecision`);
replies `RecorderResponse`, `DecideResponse` and `Empty`. Each model is in its `*Codec.lean`, over the instance of
its type's generated `PbModel*` methods (`Pb*.lean`), and is protobuf's codec there (`pb*T_codecAt`).

`ConsensusCodecs`: grpc may use the six (`grpcReqOk`/`grpcRepOk`). Proved in the linking module
`ConsensusCodecOkLinked.lean` from the methods' linked proofs; the proofs over the models take it as a field of
`hyp.GrpcSpecs` (`Hyp.lean`), beside the specs of grpc's own functions. No registration is assumed (until 2026-12-28
six axioms, `pb*T_reqReg`/`pb*T_repReg`).
-/
module

public import QuePaxa.Proof.raxos.replica.src.EmptyCodec
public import QuePaxa.Proof.raxos.replica.src.DecideRequestCodec
public import QuePaxa.Proof.raxos.replica.src.DecisionsCodec
public import QuePaxa.Proof.raxos.replica.src.RecorderResponseCodec
public import QuePaxa.Proof.raxos.replica.src.DecideResponseCodec
public import QuePaxa.Proof.raxos.replica.src.ProposerMessageCodec

@[expose] public section

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove

/-- **grpc may use the six message models** (`grpcReqOk`, `grpcRepOk`). -/
structure ConsensusCodecs [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [HasExt Net.netExt]
    (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] [go.Semantics] : Prop where
  ProposerMessage : grpcReqOk (pbProposerMessageT (GF := GF))
  DecideRequest : grpcReqOk (pbDecideRequestT (GF := GF))
  Decisions : grpcReqOk (pbDecisionsT (GF := GF))
  RecorderResponse : grpcRepOk (pbRecorderResponseT (GF := GF))
  DecideResponse : grpcRepOk (pbDecideResponseT (GF := GF))
  Empty : grpcRepOk (pbEmptyT (GF := GF))

end Perennial.raxos.msg

/-
Package `proposer`'s results (interface statements of stage 2), proved from the package's
internal specs (`Proposer/Run.lean`).
-/
module

public import QuePaxa.Proof.raxos.Wire
public import QuePaxa.Proof.raxos.Replica
public import QuePaxa.Proof.raxos.Proposer.Run

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos


open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg
open models_lab.pbcodec (PbCodec)

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]

theorem NewProposer.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions] [raxos.examples.quepaxanet.Assumptions] [hyp.GrpcSpecs GF] [hyp.RandHyp GF] : NewProposer.spec (GF := GF) (hG := hG) := by
  exact prop.NewProposer.wp_proof

theorem Proposer.runProposer.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions] [raxos.examples.quepaxanet.Assumptions] [hyp.GrpcSpecs GF] [hyp.RandHyp GF] : Proposer.runProposer.spec (GF := GF) (hG := hG) := by
  intro γ c k p
  exact prop.Proposer.runProposer.wp_proof γ c k p

end results

end Perennial.raxos


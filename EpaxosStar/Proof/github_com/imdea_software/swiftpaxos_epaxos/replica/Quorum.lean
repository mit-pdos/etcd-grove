/- (The part `EpaxosStar/`'s own: `Epaxos/`'s, with `nR_cases`/`fR` over three replica counts, N = 3, 5, 7.)

`FastQuorumSize`, `SlowQuorumSize`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Interface.ReplicaSpec

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN] [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpBound]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model hiding Msg Prepare PrepareReply PreAccept PreAcceptReply Accept AcceptReply ValidateOK Waiting Msg.prepare Msg.prepareReply Msg.preAccept Msg.preAcceptReply Msg.accept Msg.acceptReply Msg.commit Msg.validate Msg.validateOK Msg.waiting
open wmsg

attribute [local instance] GooseGlobalGS.gooseInvGS

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [EpCfg]
variable [epaxos.Assumptions] [HasExt netExt] [π : NetProtoGS]

theorem replica.Replica.FastQuorumSize.wp_proof : replica.Replica.FastQuorumSize.spec (GF := GF) := by
  intro γ r id L p
  wp_start as #Hro
  ihave ⟨#HN, #HF, -⟩ := fwRO_fields $$ Hro
  unfold fwMethod
  wp_method_call
  wp_call
  wp_auto
  rw [show W64 (fR : Int) + BitVec.sdiv (W64 (fR : Int) + W64 1) (W64 2) =
      W64 ((fR + (fR + 1) / 2 : Nat) : Int) by
    rcases (show fR = 1 ∨ fR = 2 ∨ fR = 3 by have := fR_ge; have := fR_le; omega) with h | h | h <;>
      rw [h] <;> decide]
  wp_end

theorem replica.Replica.SlowQuorumSize.wp_proof : replica.Replica.SlowQuorumSize.spec (GF := GF) := by
  intro γ r id L p
  wp_start as #Hro
  ihave ⟨#HN, #HF, -, -, -, -, -, -, -, -, -, -, -, %HL⟩ := fwRO_fields $$ Hro
  rw [HL.1]
  unfold fwMethod
  wp_method_call
  wp_call
  wp_auto
  rw [show BitVec.sdiv (W64 (nRep : Int) + W64 1) (W64 2) = W64 (((nR + 1) / 2 : Nat) : Int) by
    rcases nR_cases with h | h | h <;> rw [nRep, h] <;> decide]
  wp_end

end heap

end Perennial.github_com.imdea_software.swiftpaxos_epaxos

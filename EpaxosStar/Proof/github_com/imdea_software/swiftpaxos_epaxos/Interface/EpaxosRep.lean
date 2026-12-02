/-
The epaxos package's interface laws that name the replica framework's tokens (the part `EpaxosStar/`'s
own; `Epaxos/`'s `Interface/EpaxosRep.lean` holds them with the heap side, `ownRep`, the instance lock's
invariant and `isReplica`, which are B0's and not written yet over `CSys`): `handlePropose`'s ghost step
(`ep_propose`) and a client proposal's (`ep_clientPropose`).

A batch's proposal is fresh (the framework's `proposal`: a client's op token `opTok`, with its
connection and command) or a re-proposal (`inChan`); the fresh ones enter the code-level system one by
one (`CStep.clientPropose`, whose range premise `scanOk` is read off the connection's input premise),
then `CStep.propose` on the whole batch, with the `alive` the handler's broadcast reads (the caller's
prophecy at `bcastPreAccept`'s `r.alive(q)` reads: the lead's decision (c′), plan §12.11).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Interface.EpaxosGhost
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Interface.Replica
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.GhostPropose

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model

attribute [local instance] GooseGlobalGS.gooseInvGS

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [EpCfg]

/-- **`handlePropose`** on `batch` (non-empty; one proposal if the row is full) at replica `i`, idle:
each proposal is a client's fresh op (its op token, connection and command) or a re-proposal (its
channel token); `alive` is what the handler's broadcast reads. The commands are the connections'
inputs'. `hI` is M2's theorem (a re-proposal's command is a client op's: `InvExec.chanOps`). -/
theorem ep_propose (hI : ∀ T : Sys WCmd, Reachable T → Inv T) (γ : EpNames) (E : CoPset) (i : Nat)
    (σ : RS) (alive : Nat → Bool) (batch : List (Proposal WCmd)) (hE : ↑protoN ⊆ E) (hi : i < nR)
    (hb : batch ≠ []) (hfull : CSys.rowFull σ → batch.length = 1) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ repFrag γ i σ -∗ repIdle γ i -∗
      ([∗list] p ∈ batch, iprop((opTok γ p.cid ∗ ∃ (c : w64) (inp : KvI),
        clientConn γ p.cid c inp ∗ ⌜p.cmd = cmdOf inp⌝) ∨ inChan γ i p)) -∗ £ 1 ={E}=∗
      ⌜∀ p ∈ batch, ∃ inp : KvI, inPre inp ∧ p.cmd = cmdOf inp⌝ ∗
      repFrag γ i (hPropose σ alive batch).1 ∗ outsOk γ i (hPropose σ alive batch).2 := by
  rw [epInv_unseal, repIdle_eq, outsOk_eq]; unfold epInvDef repFrag inChan
  exact ep_proposeB hI γ protoN E i σ alive batch hE hi hb hfull

/-- A client's proposal alone (`CStep.clientPropose`): its op token and connection go into the
invariant, and it becomes a channel token of replica `i`. -/
theorem ep_clientPropose (γ : EpNames) (E : CoPset) (i : Nat) (p : Proposal WCmd)
    (hE : ↑protoN ⊆ E) (hi : i < nR) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗
      (opTok γ p.cid ∗ ∃ (c : w64) (inp : KvI), clientConn γ p.cid c inp ∗ ⌜p.cmd = cmdOf inp⌝) -∗
      £ 1 ={E}=∗ inChan γ i p := by
  rw [epInv_unseal]; unfold epInvDef inChan
  exact ep_clientProposeB γ protoN E i p hE hi

end ghost

end Perennial.github_com.imdea_software.swiftpaxos_epaxos

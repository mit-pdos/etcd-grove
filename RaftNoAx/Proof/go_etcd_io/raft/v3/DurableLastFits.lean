-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/DurableLastFits.lean` (etc/copy-part.py; rerun it, do not edit).
/- A node's durable log ends within its cluster's room (2026-11-27): in a cluster that fits (`readyFits`:
the receipts' bound past the bootstrap log at most `2^61`), a node's durable state's last index is at most
`2^61 - 1`. Its last index has a record (`durPers_lastRec`: the last entry's, or the base's), whose time
receipt (`lastRec_receipt`) is below the receipts' bound (`preceipt_lt`). What a restart's read facts take
(the WAL's I2, `walReadFacts`: etcd's stop, `StopShutdown.lean`). (2026-12-01, #66 T3a) And its log's
last term is at most its term (`raftState_lastTerm`, `durPers_lastTerm`): what a client that raises a
stored term below the log's last entry's, as raft's restart does (kvraft's `openStorage`), needs to
know the raise does not fire on a storage holding the term and the vote. -/
module
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNode
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApi
import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Refinement
import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.EnterCutLag

@[expose] public section
noncomputable section
namespace Perennial
namespace EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

theorem raftState_lastFits (γ : Cluster) (N : Namespace) (id : w64) (S : RaftState) (E : CoPset) :
    readyFits (GF := GF) γ N ∗ raftState γ id S ⊢ |={E}=>
      raftState γ id S ∗ ⌜S.last ≤ 2 ^ 61 - 1⌝ := by
  iintro ⟨Hfits, Hstate⟩
  iunfold readyFits at Hfits
  icases Hfits with %Hfit
  iunfold raftState at Hstate
  iunfold ApiImpl.raftStateU at Hstate
  icases Hstate with ⟨Hdur, #Hterm, #Hbudget⟩
  iunfold ownDurGhost at Hdur
  icases Hdur with ⟨%Em, Hshares, #Hpers, Hslot⟩
  ihave #Hlr := durPers_lastRec _ id S Em $$ Hpers
  imod lastRec_receipt _ _ $$ Hlr with Hrc
  ihave %Hrcl := preceipt_lt _ $$ Hrc
  imodintro
  isplitl [Hshares Hslot]
  · iunfold raftState
    iunfold ApiImpl.raftStateU
    iframe Hterm Hbudget
    iunfold ownDurGhost
    iexists Em
    iframe Hshares Hpers Hslot
  ipureintro
  unfold Cluster.bootLen at Hfit
  unfold RaftState.last
  unfold plogLastIndexZ at Hrcl
  have := uint_nat_eq S.base.index'
  omega

/-- (2026-12-01, #66 T3a) **A node's durable log's last term is at most its term**. -/
theorem raftState_lastTerm (γ : Cluster) (id : w64) (S : RaftState) :
    raftState (GF := GF) γ id S ⊢
      raftState γ id S ∗ ⌜uint.Z (plogLast S.base S.ents).term' ≤ uint.Z S.term⌝ := by
  iintro Hstate
  iunfold raftState at Hstate
  iunfold ApiImpl.raftStateU at Hstate
  icases Hstate with ⟨Hdur, #Hterm, #Hbudget⟩
  iunfold ownDurGhost at Hdur
  icases Hdur with ⟨%Em, Hshares, #Hpers, Hslot⟩
  ihave %HlT := durPers_lastTerm _ id S Em $$ Hpers
  isplitl [Hshares Hslot]
  · iunfold raftState
    iunfold ApiImpl.raftStateU
    iframe Hterm Hbudget
    iunfold ownDurGhost
    iexists Em
    iframe Hshares Hpers Hslot
  ipureintro; exact HlT

/-- (2026-12-09, H7-restcrash, `I_comp_crash`'s not-born crash, coordinator-approved) **A node's durable commit index
is within its durable log**: at least the base's index, at most the last index (`durPers_commit_bounds`). With an empty
durable log at base `0` it is `0`: a member whose storage holds nothing synced is at `RaftState.init`. -/
theorem raftState_commitLe (γ : Cluster) (id : w64) (S : RaftState) :
    raftState (GF := GF) γ id S ⊢
      raftState γ id S ∗
        ⌜uint.Z S.base.index' ≤ uint.Z S.commit ∧ uint.Z S.commit ≤ plogLastIndexZ S.base S.ents⌝ := by
  iintro Hstate
  iunfold raftState at Hstate
  iunfold ApiImpl.raftStateU at Hstate
  icases Hstate with ⟨Hdur, #Hterm, #Hbudget⟩
  iunfold ownDurGhost at Hdur
  icases Hdur with ⟨%Em, Hshares, #Hpers, Hslot⟩
  ihave %Hcb := durPers_commit_bounds _ id S Em $$ Hpers
  isplitl [Hshares Hslot]
  · iunfold raftState
    iunfold ApiImpl.raftStateU
    iframe Hterm Hbudget
    iunfold ownDurGhost
    iexists Em
    iframe Hshares Hpers Hslot
  ipureintro; exact Hcb
end EtcdGrove
end Perennial

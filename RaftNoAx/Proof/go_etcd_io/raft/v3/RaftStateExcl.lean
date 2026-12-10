-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/RaftStateExcl.lean` (etc/copy-part.py; rerun it, do not edit).
/-
(C1, 2026-12-09, approved by coordinator-E) **A node's durable state is exclusive**: two `raftState` fragments of one
id are contradictory. `raftState γ id S` (`InvNode`, sealed) holds half of the id's promise authorities
(`ownDurGhost`'s `durShares … ½`), and the id's slot invariant (`slotInv`, which `raftState` carries) holds the other
half (`slotBody`), so two fragments make three halves of the acknowledgement map's authority. The law opens the slot
invariant: its mask holds `slotN γ.raft id`, inside the cluster's namespace `N .@ "raft"` (`isCluster`'s
`clusterInv`), or `⊤`. What the robust facade's crash law cites (`Facade.lean`, M0 condition C1): a crash law gets the
member's fragment only from the keep it consumes.

A law of its own module, so that adding it rebuilds none of `InvNode`'s importers (as `ReadCtxLaws`); raft's own
modules `import all` the API module, as this one does.
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNode
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApi
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApiDec
import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Enter

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- Two shares of one id's promise authorities are at most whole (their acknowledgement maps' authorities). -/
private theorem durShares_valid_2 (γ : RaftNames) (id : w64) (q1 q2 : Qp) (E1 E2 : DurMaps) :
    ⊢ durShares (GF := GF) γ id q1 E1 -∗ durShares γ id q2 E2 -∗ ⌜q1 + q2 ≤ 1⌝ := by
  unfold durShares
  iintro ⟨%γv, %γa, %γc, %γl, %γe, %Hn, -, Ha, -⟩ ⟨%γv', %γa', %γc', %γl', %γe', %Hn', -, Ha', -⟩
  have h : γa' = γa := by
    have h1 := Hn.2.1; have h2 := Hn'.2.1
    rw [h1] at h2; cases h2; rfl
  subst h
  ihave %H := ghostMapAuth_valid_2 γa' q1 q2 E1.acks E2.acks $$ Ha Ha'
  ipureintro; exact H.1

/-- **Node `id`'s durable state is exclusive**, at a mask holding the cluster's namespace `N`. -/
theorem raftState_excl (γ : Cluster) (N : Namespace) (id : w64) (S S' : RaftState) (E : CoPset)
    (HE : ↑N ⊆ E) :
    ⊢ isCluster (GF := GF) γ N -∗ raftState γ id S -∗ raftState γ id S' ={E}=∗ False := by
  iintro #Hcl H1 H2
  iunfold isCluster at Hcl
  iunfold ApiImpl.isClusterU at Hcl
  icases Hcl with ⟨-, #Hci, -⟩
  iunfold ApiImpl.clusterInv at Hci
  icases Hci with ⟨%HNs, -⟩
  have hS : (↑(slotN γ.raft id) : CoPset) ⊆ E := fun p hp => HE p (nclose_subseteq N "raft" p (by
    have h := nclose_subseteq (raftN γ.raft .@ "slot") id p hp
    have h' := nclose_subseteq (raftN γ.raft) "slot" p h
    unfold raftN at h'; rw [HNs] at h'; exact h'))
  iunfold raftState at H1 H2
  iunfold ApiImpl.raftStateU at H1 H2
  icases H1 with ⟨H1, -, -⟩
  icases H2 with ⟨H2, -, -⟩
  iunfold ownDurGhost at H1 H2
  icases H1 with ⟨%E1, Hsh1, -, #Hsi⟩
  icases H2 with ⟨%E2, Hsh2, -, -⟩
  icases durShares_agree γ.raft id _ _ E1 E2 $$ Hsh1 Hsh2 with ⟨Hsh1, Hsh2, %he⟩
  subst he
  ihave Hsh := (durShares_combine γ.raft id E1).1 $$ [Hsh1 Hsh2]
  · iframe Hsh1 Hsh2
  iunfold slotInv at Hsi
  iinv Hsi with Hb Hclose
  iunfold slotBody at Hb
  icases Hb with ⟨%γs, %E0, %g, %hd, %Q, %Mq, >%-, >Hsh0, -⟩
  ihave %Hq := durShares_valid_2 γ.raft id 1 (1 : Qp).half E1 E0 $$ Hsh Hsh0
  exact absurd Hq (Qp_one_add_not_le _)

/-- **Node `id`'s durable state is exclusive**, at `⊤` (no cluster premise). -/
theorem raftState_excl_top (γ : Cluster) (id : w64) (S S' : RaftState) :
    ⊢ raftState (GF := GF) γ id S -∗ raftState γ id S' ={⊤}=∗ False := by
  iintro H1 H2
  iunfold raftState at H1 H2
  iunfold ApiImpl.raftStateU at H1 H2
  icases H1 with ⟨H1, -, -⟩
  icases H2 with ⟨H2, -, -⟩
  iunfold ownDurGhost at H1 H2
  icases H1 with ⟨%E1, Hsh1, -, #Hsi⟩
  icases H2 with ⟨%E2, Hsh2, -, -⟩
  icases durShares_agree γ.raft id _ _ E1 E2 $$ Hsh1 Hsh2 with ⟨Hsh1, Hsh2, %he⟩
  subst he
  ihave Hsh := (durShares_combine γ.raft id E1).1 $$ [Hsh1 Hsh2]
  · iframe Hsh1 Hsh2
  iunfold slotInv at Hsi
  iinv Hsi with Hb Hclose
  iunfold slotBody at Hb
  icases Hb with ⟨%γs, %E0, %g, %hd, %Q, %Mq, >%-, >Hsh0, -⟩
  ihave %Hq := durShares_valid_2 γ.raft id 1 (1 : Qp).half E1 E0 $$ Hsh Hsh0
  exact absurd Hq (Qp_one_add_not_le _)

end api

end EtcdGrove
end Perennial

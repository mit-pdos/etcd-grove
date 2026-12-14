/- I-L, I-B. The incoming snapshot's handoff invariant is separate from
both the backend commit and the server's existing timer permission. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingLiveLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI backend mvcc.api srvApi

def incomingN : Namespace := nroot .@ "server_incoming_snapshot"

private theorem incoming_diff {A E B : CoPset} (h : A ⊆ E) (hd : A ## B) : A ⊆ E ∖ B := by
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨h p hp, fun hb => hd p ⟨hp, hb⟩⟩

/-- At commit the database, commit and apply invariants are already open.
The live reader can then open the handoff, timer, KV store and MVCC in order. -/
theorem incomingRead_masks (d : mvcc.KBReal) (path : GoString) (hns : d.γB.db.ns = dbNs path) :
    let E : CoPset := ((⊤ ∖ ↑d.γB.db.ns) ∖ ↑cmtN) ∖ ↑applyN
    let F := E ∖ ↑incomingN
    ↑incomingN ⊆ E ∧ ↑SnapshotRow.timerN ⊆ F ∧ ↑kvsN ⊆ F ∖ ↑SnapshotRow.timerN ∧
      ↑mvccN ⊆ (F ∖ ↑SnapshotRow.timerN) ∖ ↑kvsN := by
  intro E F
  have base (s : String) (hd : s ≠ "etcdBackendDb") (hb : s ≠ "backend") (ha : s ≠ "apply") :
      (↑(nroot .@ s) : CoPset) ⊆ E := by
    unfold E
    rw [hns]
    refine incoming_diff (incoming_diff (incoming_diff ?_ ?_) ?_) ?_
    · intro _ _; exact CoPset.mem_full
    · exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot hd)
    · exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot hb)
    · exact ndot_ne_disjoint nroot ha
  unfold F incomingN SnapshotRow.timerN kvsN mvccN
  refine ⟨?_, incoming_diff ?_ ?_, incoming_diff (incoming_diff ?_ ?_) ?_,
    incoming_diff (incoming_diff (incoming_diff ?_ ?_) ?_) ?_⟩
  all_goals first
    | apply base <;> decide
    | exact ndot_ne_disjoint nroot (by decide)

/-- During the backend swap the handoff invariant can be opened before
accessing the apply invariant, with the three swap exclusions intact. -/
theorem incomingSwap_masks :
    let E : CoPset := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN
    ↑incomingN ⊆ E ∧ ↑applyN ⊆ E ∖ ↑incomingN := by
  intro E
  unfold E incomingN applyN ciN dataBN cmtN bN
  refine ⟨?_, incoming_diff ?_ (ndot_ne_disjoint nroot (by decide))⟩
  all_goals
    refine incoming_diff (incoming_diff (incoming_diff ?_ ?_) ?_) ?_
    · intro _ _; exact CoPset.mem_full
    · exact ndot_ne_disjoint nroot (by decide)
    · exact ndot_ne_disjoint nroot (by decide)
    · exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))

end Perennial.EtcdGrove.etcd_dist.Skel

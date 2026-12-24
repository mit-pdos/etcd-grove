/- Offline restore can see an empty membership image before the first
   bootstrap entry is applied. This includes a partially created database. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPr
import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestLeased

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open backend go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts]

/-- The in-memory boot membership can already be populated while both
membership buckets still enumerate no rows. Absent buckets enumerate
the same way as buckets that have been created but never written. -/
theorem empty_of_prefix (d : mvcc.KBReal) (D : Data)
    (γr : ReadNames) (k0 : Nat)
    (hc : γr.kv.c0 = W64 0) (hpre : γr.raft.pre = [])
    (Himg : restImg γr k0 [] (rbData d.P D)) :
    bktEnts (bktOf D mvcc.membersBI.name) = [] ∧
      bktEnts (bktOf D mvcc.membersRemovedBI.name) = [] := by
  have hempty : ∀ n ∈ [go!"members", go!"members_removed"], bktOf D n = ∅ := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    unfold bktOf
    rcases Himg with ⟨⟨f, _, Hbk⟩, _⟩ | ⟨_, _, _, hwin⟩
    · rw [hpre, List.nil_append, hc] at Hbk
      rcases hn with rfl | rfl <;>
        rw [← rbData_real_lookup d D _ (by decide),
          Hbk _ (by decide) (by unfold auth.authBkts; decide),
          restLeasesWith_lookup_other _ _ _ _ (by decide), restModelAt_nil] <;>
        simp [restBootAt, restBootBk, GMap.lookup_insert_eq_iff]
    · have h := hwin n (by rcases hn with rfl | rfl <;> decide)
      rw [rbData_real_lookup d D _ (by rcases hn with rfl | rfl <;> decide)] at h
      rcases h with h | h | h
      · rw [h]; rfl
      · rw [h]; rfl
      · rw [h]
        rcases hn with rfl | rfl <;>
          simp [bootRestView, authBucketsAfter, restBootBk, GMap.lookup_insert_eq_iff]
  rw [hempty _ (by simp [mvcc.membersBI]), hempty _ (by simp [mvcc.membersRemovedBI])]
  unfold bktEnts
  rw [GMap.toList_empty]
  simp

end Perennial.EtcdGrove.restore

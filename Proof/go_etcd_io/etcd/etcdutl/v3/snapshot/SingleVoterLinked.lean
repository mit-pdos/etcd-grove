/- Extract the two concrete bucket enumerations used by the offline
restore proof from the server's projected membership image. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestConf
import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealRead

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open backend go_etcd_io.etcd.server.v3.etcdserver.api

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]

private theorem sole_row (m : BktData) (k v : GoString)
    (h : m.lookup k = some v) (onlyKey : ∀ i w, m.lookup i = some w → i = k) :
    bktEnts m = [(k, v)] := by
  have hm := (schema.mem_bktEnts_iff m k v).2 h
  have hall : ∀ e ∈ bktEnts m, e = (k, v) := by
    rintro ⟨i,w⟩ hi
    have hv := (schema.mem_bktEnts_iff m i w).1 hi
    obtain rfl := onlyKey i w hv
    rw [h] at hv
    cases hv
    rfl
  have hn := schema.bktEnts_nodup m
  generalize bktEnts m = es at hm hall hn ⊢
  cases es with
  | nil => cases hm
  | cons a l =>
    obtain rfl := hall a List.mem_cons_self
    cases l with
    | nil => rfl
    | cons b l =>
      exact absurd (List.mem_cons.mpr (Or.inl (hall b (by simp)).symm))
        (List.nodup_cons.mp hn).1

private theorem no_rows (m : BktData) (h : ∀ k, m.lookup k = none) :
    bktEnts m = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨k,v⟩ hk
  have hh := (schema.mem_bktEnts_iff m k v).1 hk
  rw [h] at hh
  cases hh

private theorem projected (d : mvcc.KBReal) (D : Data) (id : w64) (v : GoString)
    (h : (memBktOf (rbData d.P D)).lookup (apply.memberKey id) = some v)
    (hk : ∀ k w, (memBktOf (rbData d.P D)).lookup k = some w → k = apply.memberKey id)
    (hr : ∀ k, (((rbData d.P D).lookup go!"members_removed").getD ∅).lookup k = none) :
    bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)] ∧
      bktEnts (bktOf D mvcc.membersRemovedBI.name) = [] := by
  have hm := sole_row _ _ _ h hk
  have hn := no_rows _ hr
  unfold memBktOf at hm
  rw [rbData_real_lookup d D _ (by decide)] at hm hn
  exact ⟨hm, hn⟩

/-- Coverage is needed here. Before the boot entry a one-voter
configuration can have an empty membership bucket. -/
theorem single_of_voters (d : mvcc.KBReal) (D : Data) (id : w64)
    (r : apply.RestM) (hr : r.bk = rbData d.P D) (hv : memVoters [id] [id] r) :
    (∃ i v, bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr i, v)]) ∧
      bktEnts (bktOf D mvcc.membersRemovedBI.name) = [] := by
  obtain ⟨_, hk, hc, _, he⟩ := hv
  obtain ⟨v, h⟩ := hc id (by simp)
  rw [hr] at h hk he
  have hm := projected d D id v h (by
    intro k w hw
    obtain ⟨mm, rfl, _, hm, _⟩ := hk k w hw
    rw [List.mem_singleton.mp hm]) (by intro k; rw [he]; rfl)
  exact ⟨⟨id, v, hm.1⟩, hm.2⟩


/-- The same evidence follows from the recovery invariant for an
exact one-member map. No assumption about the order of keys is needed. -/
theorem single_of_clusterImage (d : mvcc.KBReal) (D : Data) (id : w64)
    (ms : GMap w64 apply.MemberM)
    (hc : membership.clusterImageOk (rbData d.P D) ms)
    (hdom : ∀ j, (ms !! j).isSome ↔ j = id) :
    (∃ i v, bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr i, v)]) ∧
      bktEnts (bktOf D mvcc.membersRemovedBI.name) = [] := by
  obtain ⟨hv, hk, hr, _⟩ := hc
  obtain ⟨mm, hm⟩ := Option.isSome_iff_exists.mp ((hdom id).2 rfl)
  have h := projected d D id (apply.memberEnc mm) (hv id mm hm).2.1 (by
    intro k w hw
    obtain ⟨j, rfl, hj⟩ := hk k w hw
    rw [(hdom j).1 hj]) hr
  exact ⟨⟨id, _, h.1⟩, h.2⟩

end Perennial.EtcdGrove.restore

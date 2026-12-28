module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterRevokeCr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSkipCr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NormalRevokeOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClusterCr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkCloseQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- A refused revoke or a missing lease cannot change the lease table.
On success, deleting a present id would contradict the unchanged list. -/
theorem revoke_no_write_table (rq : apply.IRRModel) (out : apply.ApplyOut) (T T' : LeaseTable)
    (hk : apply.dispatchKind rq = .leaseRevoke)
    (ho : ∃ o b, out = .dispatched o b ∧
      ((o = .rejected .auth ∧ T' = T) ∨ (∃ l ns, o = .applied l ns ∧ T' = backendTable rq T)))
    (hid : apply.revokeIdsA rq true out (apply.grantIdsA rq true out T.ids) = T.ids) : T' = T := by
  obtain ⟨o, b, rfl, ho⟩ := ho
  rcases ho with ⟨-, he⟩ | ⟨l, ns, rfl, rfl⟩
  · exact he
  rw [apply.grantIdsA_nonGrant _ _ _ _ (by rw [hk]; decide)] at hid
  unfold backendTable
  rw [hk]
  cases he : rq.leaseRevoke with
  | none => rfl
  | some id =>
    simp only [apply.revokeIdsA, apply.revokeIds_applied rq id l ns _ hk he] at hid
    have hn : id ∉ T.ids := by
      intro h
      have hh : id ∈ T.ids.filter (· != id) := by rw [hid]; exact h
      exact (by simpa using (List.mem_filter.mp hh).2 : False)
    simp [hn]

theorem revoke_no_write_model (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.dispatchKind rq = .leaseRevoke)
    (hkeep : appliedTableM γr (A ++ [m]) = appliedTableM γr A) :
    crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A ∧
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  refine ⟨?_, ?_, ?_⟩
  · rw [crevOf_snoc]; unfold kvCrevEntry
    rw [ite_eq_left ht, ite_eq_right hd, hdec]
    exact apply.dispatchCrev_nonCmp _ _ _ _ (by rw [hk]; decide)
  · exact kvClaim_snoc_nonLP γr.kv A m (fun q h => by rw [hdec] at h; cases h; rw [hk]; decide)
  obtain ⟨hn, hm⟩ := dispatchKind_leaseRevoke_noCluster rq hk
  have hau (s : OnState) : (kvEntryOn γr.kv.c0 γr.kv.ch0 s m).1 = s.1 := by
    apply kvEntryOn_fst_of_not_adm
    rintro ⟨-, -, q, hq, -, h, -⟩
    have eq := Option.some.inj (hq.symm.trans hdec)
    subst q
    rw [hk] at h
    cases h
  rw [appliedTableM_true, appliedTableM_true, ← List.append_assoc] at hkeep
  simp only [ilModel, srvImgModelOn, ← List.append_assoc, hkeep, restModelAt_append,
    restEntry_normal _ m rq _ ht hd hdec, apply.restAfter_other rq _ _ hn hm (by rw [hk]; decide), kvRaftOfOn_snoc, hau]

end Perennial.EtcdGrove.etcd_dist.Skel

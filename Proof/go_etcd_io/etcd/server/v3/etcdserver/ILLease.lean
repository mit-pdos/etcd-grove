module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ILAgree
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyCmpArm

@[expose] public section

namespace Perennial.EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts]

private def leaseWrite (u : backend.BktData → backend.BktData) (v : backend.Data) : backend.Data :=
  v.insert mvcc.leaseName (u ((v.lookup mvcc.leaseName).getD ∅))

/-- A lease-bucket write changes neither the auth data nor any other rest bucket.
The model side only needs to establish the record update at the new table. -/
private theorem leaseWrite_image {γr : ReadNames} {k0 : Nat} {A B : List EntryModel}
    {v : backend.Data} (u : backend.BktData → backend.BktData)
    (ha : (ilModel γr k0 B).2.2 = (ilModel γr k0 A).2.2)
    (hr : (ilModel γr k0 B).2.1 = (ilModel γr k0 A).2.1)
    (hw : ∀ (f : w64 → w64), leaseTTLsGeReq (ilModel γr k0 A).1 f →
      leaseTTLsMt γr.kv.lt.mt (ilModel γr k0 A).1 f →
      ∃ f', (leaseTTLsGeReq (ilModel γr k0 B).1 f' ∧ leaseTTLsMt γr.kv.lt.mt (ilModel γr k0 B).1 f') ∧
        let r := restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)
        leaseWrite u (apply.restLeasesWith f (ilModel γr k0 A).1.ids r).bk =
          (apply.restLeasesWith f' (ilModel γr k0 B).1.ids r).bk)
    (hv : restImgI γr k0 A v) : restImgI γr k0 B (leaseWrite u v) := by
  simp only [ilModel] at ha hr hw
  obtain ⟨⟨f, ⟨hg, hm⟩, hD⟩, hAuth⟩ := hv
  obtain ⟨f', hf', he⟩ := hw f hg hm
  refine ⟨⟨f', hf', fun n hn hna => ?_⟩, ?_⟩
  · rw [restLeasesWith_bk_congrIL _ _ _ _ hr, ← he]
    unfold leaseWrite
    rw [hD mvcc.leaseName (by decide) (by unfold auth.authBkts; decide)]
    by_cases heq : mvcc.leaseName = n
    · subst n; rw [GMap.lookup_insert, GMap.lookup_insert]
    · rw [GMap.lookup_insert_ne _ _ heq, GMap.lookup_insert_ne _ _ heq, hD n hn hna]
  · have heq : authDataOf (leaseWrite u v) = authDataOf v := by
      unfold leaseWrite authDataOf
      rw [GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide),
        GMap.lookup_insert_ne _ _ (by decide)]
    unfold authBucketsAt
    rw [heq, ha]; exact hAuth

/-- A successful Grant appends the requested TTL to the table and writes its raised
TTL with remaining TTL zero. Earlier lease records keep their original TTL witnesses. -/
theorem restImgI_grant {γr : ReadNames} {k0 : Nat} {A B : List EntryModel} {v : backend.Data}
    {id ttl : w64} (hok : leaseGrantOk (ilModel γr k0 A).1 id ttl)
    (hmt : sint.Z γr.kv.lt.mt ≤ maxLeaseTTL)
    (hstep : ilModel γr k0 B = ((ilModel γr k0 A).1 ++ [(id, ttl)], (ilModel γr k0 A).2))
    (hv : restImgI γr k0 A v) :
    restImgI γr k0 B (mvcc.rbSet v mvcc.leaseName (apply.leaseKey id)
      (lease.leaseEnc id (lease.grantTTL γr.kv.lt.mt ttl) (W64 0))) := by
  let t := lease.grantTTL γr.kv.lt.mt ttl
  apply leaseWrite_image (A := A) (fun b => b.insert (apply.leaseKey id) (lease.leaseEnc id t (W64 0)))
    (by rw [hstep]) (by rw [hstep]) _ hv
  intro f hg hm
  have hkeep : ∀ i ∈ (ilModel γr k0 A).1.ids, apply.updFn f id t i = f i := by
    intro i hi
    exact ite_eq_right (fun e : i = id => hok.2.2 (e ▸ hi))
  rw [hstep]
  refine ⟨apply.updFn f id t, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact leaseTTLsGeReq_congr hg hkeep p h
    · obtain rfl := List.mem_singleton.mp h
      simp only [apply.updFn, ↓reduceIte]
      refine ⟨lease.grantTTL_ge _ _, ?_⟩
      unfold t lease.grantTTL
      split <;> first | exact hmt | exact hok.2.1
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact leaseTTLsMt_congr hm hkeep p h
    · obtain rfl := List.mem_singleton.mp h
      simp [apply.updFn, t]
  · have hids : LeaseTable.ids ((ilModel γr k0 A).1 ++ [(id, ttl)]) =
        (ilModel γr k0 A).1.ids ++ [id] := by simp [LeaseTable.ids]
    dsimp only
    rw [hids, ← apply.restLeasesWith_snoc _ _ _ _ _ hok.2.2]
    rfl

/-- Revoke removes precisely the requested record even for a partial boot window.
All remaining TTL bounds and minimum-TTL pins survive by restriction. -/
theorem restImgI_revoke {γr : ReadNames} {k0 : Nat} {A B : List EntryModel} {v : backend.Data}
    (id : w64)
    (hstep : ilModel γr k0 B = ((ilModel γr k0 A).1.filter (·.1 != id), (ilModel γr k0 A).2))
    (hv : restImgI γr k0 A v) :
    restImgI γr k0 B (mvcc.rbDel v mvcc.leaseName (apply.leaseKey id)) := by
  apply leaseWrite_image (A := A) (fun b => b.delete (apply.leaseKey id))
    (by rw [hstep]) (by rw [hstep]) _ hv
  intro f hg hm
  rw [hstep]
  refine ⟨f, ⟨leaseTTLsGeReq_sub hg (fun _ h => (List.mem_filter.mp h).1),
    leaseTTLsMt_sub hm (fun _ h => (List.mem_filter.mp h).1)⟩, ?_⟩
  have hids : LeaseTable.ids ((ilModel γr k0 A).1.filter (·.1 != id)) =
      (ilModel γr k0 A).1.ids.filter (· != id) := by
    unfold LeaseTable.ids
    rw [List.filter_map]
    rfl
  dsimp only
  rw [hids, restModelAt_eq_take]
  exact congrArg apply.RestM.bk ((restRevoke_leasesWith id f _ _).trans
    (congrArg (apply.restLeasesWith f _) (restRevoke_restModel id _ _ _)))

/-- When the lock already points to the entry, the TTL pin forces the same bytes
for the repeated grant. This supplies the second update case of il_write. -/
theorem restImgI_grant_again {γr : ReadNames} {k0 : Nat} {B : List EntryModel} {v : backend.Data}
    {id ttl : w64} {T : LeaseTable} (ht : (ilModel γr k0 B).1 = T ++ [(id, ttl)])
    (hv : restImgI γr k0 B v) :
    restImgI γr k0 B (mvcc.rbSet v mvcc.leaseName (apply.leaseKey id)
      (lease.leaseEnc id (lease.grantTTL γr.kv.lt.mt ttl) (W64 0))) := by
  let t := lease.grantTTL γr.kv.lt.mt ttl
  apply leaseWrite_image (A := B) (fun b => b.insert (apply.leaseKey id) (lease.leaseEnc id t (W64 0)))
    rfl rfl _ hv
  intro f hg hm
  refine ⟨f, ⟨hg, hm⟩, ?_⟩
  have hpin : f id = t := hm (id, ttl) (by rw [ht]; simp)
  rw [ht]
  simp only [LeaseTable.ids, List.map_append, List.map_cons, List.map_nil,
    apply.restLeasesWith, List.foldl_append, List.foldl_cons, List.foldl_nil, hpin]
  unfold leaseWrite apply.restGrantT apply.RestM.putIn
  simp only [GMap.lookup_insert, Option.getD_some, GMap.insert_insert]

open Iris Iris.BI go_etcd_io.raft.v3

section writer
variable [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
    [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem il_write_lease {γr : ReadNames} {k0 : Nat} {A : List EntryModel} {m : EntryModel}
    (γls : GName) {s : ApplyState} (hp : s.pending = true) (hA : A ≠ [])
    (hC : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z s.p + 1)
    (v v' : backend.Data)
    (hW : restImgI γr k0 A v → restImgI γr k0 (A ++ [m]) v')
    (hW' : restImgI γr k0 (A ++ [m]) v → restImgI γr k0 (A ++ [m]) v') :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ∗
      srvPr γr k0 γls v ∗ ilLk γr k0 γls s ⊢
    |==> (srvPr γr k0 γls v' ∗ ilLk γr k0 γls s ∗ monoNatLbOwn γls (A ++ [m]).length) := by
  apply il_write γr k0 γls s hp _ hC
  · simp only [List.dropLast_concat]
    rintro (h | ⟨h, _⟩)
    · exact Or.inl (hW h)
    · exact absurd h hA
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl (hW' h)
    · simp at h

/-- The installed batch-lock invariant advances on a committed grant after the boot entry. -/
theorem il_write_grant {γr : ReadNames} {k0 : Nat} {A : List EntryModel} {m : EntryModel}
    (γls : GName) {s : ApplyState} (hp : s.pending = true) (hA : A ≠ [])
    (hC : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z s.p + 1)
    (v : backend.Data) {id ttl : w64} (hok : leaseGrantOk (ilModel γr k0 A).1 id ttl)
    (hmt : sint.Z γr.kv.lt.mt ≤ maxLeaseTTL)
    (hstep : ilModel γr k0 (A ++ [m]) = ((ilModel γr k0 A).1 ++ [(id, ttl)], (ilModel γr k0 A).2)) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ∗
      srvPr γr k0 γls v ∗ ilLk γr k0 γls s ⊢
    |==> (srvPr γr k0 γls (mvcc.rbSet v mvcc.leaseName (apply.leaseKey id)
      (lease.leaseEnc id (lease.grantTTL γr.kv.lt.mt ttl) (W64 0))) ∗
      ilLk γr k0 γls s ∗ monoNatLbOwn γls (A ++ [m]).length) :=
  il_write_lease γls hp hA hC v _ (restImgI_grant hok hmt hstep)
    (restImgI_grant_again (T := (ilModel γr k0 A).1) (by rw [hstep]))

/-- A committed revoke advances the rest side of the batch lock. The MVCC key
deletions and their revision change are separate obligations of the same session. -/
theorem il_write_revoke {γr : ReadNames} {k0 : Nat} {A : List EntryModel} {m : EntryModel}
    (γls : GName) {s : ApplyState} (hp : s.pending = true) (hA : A ≠ [])
    (hC : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z s.p + 1)
    (v : backend.Data) (id : w64)
    (hstep : ilModel γr k0 (A ++ [m]) =
      ((ilModel γr k0 A).1.filter (·.1 != id), (ilModel γr k0 A).2)) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ∗
      srvPr γr k0 γls v ∗ ilLk γr k0 γls s ⊢
    |==> (srvPr γr k0 γls (mvcc.rbDel v mvcc.leaseName (apply.leaseKey id)) ∗
      ilLk γr k0 γls s ∗ monoNatLbOwn γls (A ++ [m]).length) := by
  apply il_write_lease γls hp hA hC v _ (restImgI_revoke id hstep)
  apply restImgI_revoke id
  rw [hstep]
  simp [List.filter_filter]

end writer

/-- Derive the writer's grant step directly from a decoded entry and the lessor's
success condition, including the claim mask and the chain's grant decision. -/
theorem ilModel_grant (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (g : apply.LeaseGrantModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.grantKindOk rq)
    (hg : rq.leaseGrant = some g) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hgo : apply.grantGoes γr.kv.ch0 rq = true)
    (hcap : capEntry γr.kv.c0 (kvAlarms γr.kv.c0 (γr.raft.pre ++ A)) m = m)
    (hok : leaseGrantOk (ilModel γr k0 A).1 g.id g.ttl) :
    ilModel γr k0 (A ++ [m]) = ((ilModel γr k0 A).1 ++ [(g.id, g.ttl)], (ilModel γr k0 A).2) := by
  obtain ⟨hn, hm⟩ := dispatchKind_leaseGrant_noCluster rq hk.1
  have hentry (s : OnState) := kvEntryOn_of_granted γr.kv.c0 γr.kv.ch0 s m rq hdec hk.2.1
    (fun h => by rw [hk.1] at h; simp [apply.authKVKind, apply.isKVKind] at h)
  have hlease : kvLeases γr.kv ((γr.raft.pre ++ A) ++ [m]) =
      kvLeases γr.kv (γr.raft.pre ++ A) ++ [(g.id, g.ttl)] := by
    unfold kvLeases
    rw [kvFold_snoc _ _ _ (not_revokeSkipped_of_dec hdec (by rw [hk.1]; decide)) hcap, hentry]
    simp only [kvTable, ht, hd, hdec, ↓reduceIte, decide_eq_true hv, dispatchTable, hk.1,
      apply.preV3Kind, Bool.false_eq_true, Bool.true_eq_false, _root_.or_self]
    rw [chainTable_grant _ _ _ _ hk.1 hg, ite_eq_left ⟨hgo, hok⟩]
  simp only [ilModel, srvImgModelOn, ← List.append_assoc, hlease, restModelAt_append,
    restEntry_normal _ m rq _ ht hd hdec, apply.restAfter_other rq _ _ hn hm (by rw [hk.1]; decide), kvRaftOfOn_snoc, hentry]

/-- A decoded revoke at the normal alarm chain, when its claim is current (or
absent), authorization succeeds and the lease is live. A stale expiry cannot
use this update. -/
theorem ilModel_revoke [GooseSemantics] [GooseInterp] [GoGlobalContext] (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (id : w64) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.revokeKindOk rq)
    (hid : rq.leaseRevoke = some id) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    {authOn : Bool} (hch : γr.kv.ch0 = apply.alarmChain authOn false false)
    (hs : ¬ revokeSkipped γr.kv.c0 (kvClaim γr.kv (γr.raft.pre ++ A)) m)
    (hgr : let s := kvFold γr.kv (γr.raft.pre ++ A)
           kvGrantedL s.1 (mvcc.leaseItemsOf (mvcc.stateAfter s.2.1)) rq)
    (hlive : id ∈ (ilModel γr k0 A).1.ids) :
    ilModel γr k0 (A ++ [m]) = ((ilModel γr k0 A).1.filter (·.1 != id), (ilModel γr k0 A).2) := by
  obtain ⟨hn, hm⟩ := dispatchKind_leaseRevoke_noCluster rq hk.1
  have hlease : kvLeases γr.kv ((γr.raft.pre ++ A) ++ [m]) =
      (kvLeases γr.kv (γr.raft.pre ++ A)).filter (·.1 != id) := by
    unfold kvLeases
    rw [kvFold_snoc _ _ _ hs (capEntry_of_dec _ _ hdec
        (by simp [apply.cappedRefuses, apply.cappedRejectsRq, apply.cappedRejects, hk.1])), kvEntryOn_of_granted _ _ _ m rq hdec hk.2.1 (fun _ => hgr)]
    have hmem : id ∈ (kvFold γr.kv (γr.raft.pre ++ A)).2.2.ids := hlive
    simp only [kvTable, ht, hd, hdec, ↓reduceIte, decide_eq_true hv, dispatchTable, hk.1,
      apply.preV3Kind, Bool.false_eq_true, Bool.true_eq_false, _root_.or_self]
    rw [hch]
    cases authOn <;> simp [apply.alarmChain, apply.baseChain, chainTable, backendTable,
      hk.1, hid, hmem] <;> congr 1 <;> funext p <;> by_cases h : p.1 = id <;> simp [h]
  have hau (s : OnState) : (kvEntryOn γr.kv.c0 γr.kv.ch0 s m).1 = s.1 := by
    apply kvEntryOn_fst_of_not_adm
    rintro ⟨-, -, q, hq, -, h, -⟩
    have eq := Option.some.inj (hq.symm.trans hdec)
    subst q
    rw [hk.1] at h
    cases h
  simp only [ilModel, srvImgModelOn, ← List.append_assoc, hlease, restModelAt_append,
    restEntry_normal _ m rq _ ht hd hdec, apply.restAfter_other rq _ _ hn hm (by rw [hk.1]; decide), kvRaftOfOn_snoc, hau]

end Perennial.EtcdGrove

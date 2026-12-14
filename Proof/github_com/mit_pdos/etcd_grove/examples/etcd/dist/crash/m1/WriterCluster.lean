module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchPhysical

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. The cluster branch never alters a KV or lease record. -/
theorem cluster_nonwrite (rq : apply.IRRModel)
    (hk : apply.dispatchKind rq = .clusterVersionSet ∨ apply.dispatchKind rq = .clusterMemberAttrSet) :
    ¬ writeKind (apply.dispatchKind rq) := by
  rcases hk with h | h <;> simp [writeKind, h]

/-- I-L. A normal cluster save changes only the cluster slice, even when
    the batch has already advanced its writer counter for this entry. -/
theorem restImg_cluster_step (γr : ReadNames) (k0 : Nat) (A : List EntryModel)
    (m : EntryModel) (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .clusterVersionSet ∨ apply.dispatchKind rq = .clusterMemberAttrSet)
    (v0 v1 : GMap GoString backend.BktData)
    (h1 : ∀ n, membership.clusterBkts n →
      v1.lookup n = (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).bk.lookup n)
    (hoff : ∀ n, ¬ membership.clusterBkts n → v1.lookup n = v0.lookup n)
    (hne : A ≠ [])
    (hv : restImg γr k0 A v0 ∨ restImg γr k0 (A ++ [m]) v0) :
    restImg γr k0 (A ++ [m]) v1 := by
  have hlease : ∀ n, membership.clusterBkts n → mvcc.leaseName ≠ n := by
    rintro n ((rfl | rfl) | rfl) <;> decide
  rcases hv with hv | hv
  rotate_left
  · apply restImg_congr _ hv
    intro n hn
    by_cases hs : membership.clusterBkts n
    · rcases hv with ⟨⟨f, _, hf⟩, _⟩ | ⟨h, _⟩
      · have hna : ¬ auth.authBkts n := by
          rcases hs with ((rfl | rfl) | rfl) <;> unfold auth.authBkts <;> decide
        rw [hf n hn hna, restLeasesWith_lookup_other _ _ _ _ (hlease n hs), h1 n hs]
      simp at h
    exact hoff n hs
  -- The first normal save follows the boot entry, excluding the empty image.
  have hI : restImgI γr k0 A v0 := hv.elim id (fun h => (hne h.1).elim)
  have hnon : ∀ q, apply.irrDecode m.data = some q → ¬ writeKind (apply.dispatchKind q) := by
    intro q heq
    have he := Option.some.inj (heq.symm.trans hdec)
    subst q
    exact cluster_nonwrite rq hk
  have auth (c : w64) (ch : apply.Chain) (s : OnState) : (kvEntryOn c ch s m).1 = s.1 := by
    apply kvEntryOn_fst_of_not_adm
    rintro ⟨-, -, q, hq, -, h, -⟩
    have eq := Option.some.inj (hq.symm.trans hdec)
    subst q
    rcases hk with hkind | hkind <;> simp [hkind, adminDispatchKind] at h
  obtain ⟨⟨f, hf, hD⟩, ha⟩ := hI
  left
  constructor
  · unfold bkRestAtNALk
    rw [← List.append_assoc, kvLeases_snoc_nonwrite _ _ m (.inr (.inr hnon))]
    refine ⟨f, hf, ?_⟩
    intro n hn hna
    by_cases hs : membership.clusterBkts n
    · rw [restLeasesWith_lookup_other _ _ _ _ (hlease n hs), h1 n hs, ← List.append_assoc]
    have hkeep := restEntry_keep γr.kv.c0 m
      (apply.restLeasesWith f (kvLeases γr.kv (γr.raft.pre ++ A)).ids
        (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))) n
      (fun h => hs (.inl (.inl h.symm))) (fun h => hs (.inr h.symm)) (fun h => hs (.inl (.inr h.symm)))
    rw [restEntry_normal _ _ rq _ ht hd hdec,
      apply.restLeasesWith_comm _ (apply.restAfter_restGrantT rq _)] at hkeep
    rw [hoff n hs, hD n hn hna, restModelAt_append, restEntry_normal _ _ rq _ ht hd hdec]
    exact hkeep.symm
  · have he : authDataOf v1 = authDataOf v0 := by
      unfold authDataOf
      rw [hoff go!"auth" (by unfold membership.clusterBkts membership.memberBkts; decide),
        hoff go!"authUsers" (by unfold membership.clusterBkts membership.memberBkts; decide),
        hoff go!"authRoles" (by unfold membership.clusterBkts membership.memberBkts; decide)]
    unfold authBucketsAt at ha ⊢
    rw [he]
    simp only [srvImgModelOn, kvRaftOfOn_snoc] at ha ⊢
    rw [auth]
    exact ha

/-- I-L. At the decoded request's model, provide the single close used
    by either cluster saver. The first Raft entry cannot be a normal save. -/
theorem writerCluster_close (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .clusterVersionSet ∨ apply.dispatchKind rq = .clusterMemberAttrSet)
    (hv : uint.Z γr.kv.c0 < uint.Z m.index) (d : mvcc.KBReal) (f : w64 → w64) (ids : List w64) :
    let rs := apply.restLeasesWith f ids
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    backend.rbCloseS d.γB (batchLockInv γ TM)
      iprop(hookDone γ TM ∗ applyThread γ { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf γw false ∗ unbumpWit γw)
      iprop(applyThread γ ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendHalf γw false ∗ unbumpWit γw)
      (srvPr γr k0 γ.ph.ls) membership.clusterBkts rs.bk (apply.restAfter rq true rs).bk := by
  intro rs
  iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩
  iunfold backend.rbCloseS
  iintro %v0 %v1 %h0 %h1 %hoff ⟨Hhd, Hst, Happ, Hrtm, Hbe, Hl, Hu⟩ Hpr Hv
  have hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := by
    apply kvModel_snoc_nonwrite
    right; right
    intro q heq
    have he := Option.some.inj (heq.symm.trans hdec)
    subst q
    exact cluster_nonwrite rq hk
  by_cases hn : A = []
  · subst A
    ihave %hf := srv_first_boot γr.raft ([] ++ [m]) m rfl $$ [$Hlog $Hlb]
    have := hf.1
    rw [ht] at this
    exact absurd this (by decide)
  -- Lease records commute with both saves and lie outside the cluster slice.
  have hnew : ∀ n, membership.clusterBkts n →
      v1.lookup n = (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).bk.lookup n := by
    intro n h
    have hne : mvcc.leaseName ≠ n := by rcases h with ((rfl | rfl) | rfl) <;> decide
    rw [h1 n h, ← List.append_assoc, restModelAt_append, restEntry_normal _ _ rq _ ht hd hdec, decide_eq_true hv]
    unfold rs
    rw [apply.restLeasesWith_comm _ (apply.restAfter_restGrantT rq true),
      restLeasesWith_lookup_other _ _ _ _ hne]
  have hw := restImg_cluster_step γr k0 A m rq ht hd hdec hk v0 v1 hnew hoff hn
  have hi : uint.Z m.index = uint.Z st.p + 1 := by
    have h1 := hpre.2.1; have h2 := hpre.2.2.1; rw [h1] at h2 ⊢; word
  have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z st.p + 1 := by simp; omega
  have hB : srvLatePub γw γr E ∗ (writerLink (srvLink γr.raft.raft γw) γr k0 γil).B ⊢ (False : IProp GF) := by
    simp only [writerLink]
    iintro ⟨#Hb, ⟨HB, -⟩⟩
    iunfold srvLatePub at Hb
    icases Hb with ⟨%nm, #Hb, -⟩
    iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hb $HB]
  imod (srvPr_write_of (Rw := TRow.triv) γ (srvLink γr.raft.raft γw) γr k0 γil _ hB
    { st with k := m.index, pending := true }
    rfl (A ++ [m]) hc v0 v1 (fun h => hw (.inl (by rw [List.dropLast_concat] at h; exact h)))
    (fun h => hw (.inr h))) $$ [$Hinv $Hp $Hlog $Hlb $Hst $Hpr] with ⟨Hst, Hpr, %hk, #Hn, -⟩
  imod (closeId_writer γ { st with k := m.index, pending := true } γr γw E k0 γil A m rfl hk hlen.symm hid)
    $$ Hinv Hp Hlb Hn Hu Hst with ⟨Hst, Htok, Hu⟩
  iunfold hookDone at Hhd
  icases Hhd with ⟨%mm, Hmt, HTM, #Hreg⟩
  imodintro
  iframe Hst Happ Hrtm Hbe Hl Hu Hpr Hv
  iunfold batchLockInv
  iexists mm
  iframe
  iexact Hreg

end Perennial.EtcdGrove.etcd_dist.Skel

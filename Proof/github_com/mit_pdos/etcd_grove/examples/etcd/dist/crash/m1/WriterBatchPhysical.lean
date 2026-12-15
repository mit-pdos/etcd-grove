/- I-L. The raw membership write under the actual batch lock. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EntryLinkOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MergedImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StoreLatest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthTie

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. On a validated member put, only the cluster slice of the physical image changes. -/
theorem restImg_member_step (γr : ReadNames) (k0 : Nat) (A : List EntryModel)
    (m : EntryModel) (cm : ConfChangeM) (ht : m.typ ≠ W32 0) (hd : ccDecodeV1 m.data = some cm)
    (v0 v1 : GMap GoString backend.BktData)
    (h1 : ∀ n, membership.clusterBkts n →
      v1.lookup n = (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).bk.lookup n)
    (hoff : ∀ n, ¬ membership.clusterBkts n → v1.lookup n = v0.lookup n)
    (hboot : A = [] → γr.raft.pre = [] → γr.kv.c0 = W64 0 → bootWinOk v0 → restImgI γr k0 A v0)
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
  have hI : restImgI γr k0 A v0 := hv.elim id (fun h => hboot h.1 h.2.1 h.2.2.1 h.2.2.2)
  obtain ⟨⟨f, hf, hD⟩, ha⟩ := hI
  left
  constructor
  · unfold bkRestAtNALk
    rw [← List.append_assoc, kvLeases_snoc_nonwrite _ _ m (Or.inr (Or.inl ht))]
    refine ⟨f, hf, ?_⟩
    intro n hn hna
    by_cases hs : membership.clusterBkts n
    · rw [restLeasesWith_lookup_other _ _ _ _ (hlease n hs), h1 n hs, ← List.append_assoc]
    rw [hoff n hs, hD n hn hna, restModelAt_append, restEntry_cc _ _ cm _ ht hd, ← ccRest_restLeasesWith]
    have hm : go!"members" ≠ n := fun h => hs (Or.inl (Or.inl h.symm))
    have hr : go!"members_removed" ≠ n := fun h => hs (Or.inl (Or.inr h.symm))
    unfold ccRest
    split
    · split
      · rw [apply.RestM.putIn_bk, apply.bkPut, GMap.lookup_insert_ne _ _ hm]
      split
      · rw [apply.RestM.putIn_bk, apply.bkPut, GMap.lookup_insert_ne _ _ hr,
          apply.RestM.delIn_bk, apply.bkDel, GMap.lookup_insert_ne _ _ hm]
      · rfl
    · rfl
  · have he : authDataOf v1 = authDataOf v0 := by
      unfold authDataOf
      rw [hoff go!"auth" (by unfold membership.clusterBkts membership.memberBkts; decide), hoff go!"authUsers" (by unfold membership.clusterBkts membership.memberBkts; decide), hoff go!"authRoles" (by unfold membership.clusterBkts membership.memberBkts; decide)]
    unfold authBucketsAt at ha ⊢
    rw [he]
    simp only [srvImgModelOn, kvRaftOfOn_snoc] at ha ⊢
    rw [kvEntryOn, ite_eq_right (fun h => ht h.1)]
    exact ha
/-- I-L. The first write can read the initial image from the actual member, lease, alarm
and auth buckets, even if the counter has not advanced yet. -/
theorem bootFromParts (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (E : apply.AEnv GF)
    (γa : auth.AuthNames) (hm : E.authMode = .on γa)
    (f : w64 → w64) (v0 v1 : GMap GoString backend.BktData)
    (h0 : ∀ n, membership.clusterBkts n → v0.lookup n =
      (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
        (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))).bk.lookup n)
    (hoff : ∀ n, ¬ membership.clusterBkts n → v1.lookup n = v0.lookup n)
    (hr : ∀ n, restSet E.authMode n → v1.lookup n =
      (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
        (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))).bk.lookup n)
    (ha : authBucketsAt (kvAuth γr.kv A) v1)
    (hA : A = []) (hpre : γr.raft.pre = []) :
    restImgI γr k0 A v0 := by
  subst A
  constructor
  · unfold bkRestAtNALk
    rw [hpre, List.nil_append]
    refine ⟨f, ⟨leaseTTLsGeReq_nil f, leaseTTLsMt_nil _ f⟩, ?_⟩
    have hs : srvIds E (appliedTableM γr []).ids = [] := by
      unfold appliedTableM
      rw [hpre]
      change srvIds E [] = []
      simp [srvIds]
    rw [hs, hpre, List.nil_append] at hr h0
    intro n _ hna
    by_cases hn : membership.clusterBkts n
    · exact h0 n hn
    rw [← hoff n hn]
    exact hr n (by rw [hm]; exact ⟨hn, hna⟩)
  · refine authBucketsAt_congr _ _ v1 ?_ ha
    intro n hn
    symm
    apply hoff
    rcases hn with (rfl | rfl | rfl) <;> unfold membership.clusterBkts membership.memberBkts <;> decide

/-- I-L. Observe the unchanged bucket slices against the actual map before unlocking. -/
theorem observeRest (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel)
    (γa : auth.AuthNames) (hm : E.authMode = .on γa) (d : mvcc.KBReal) (hb : E.BkTie = srvBkTie d)
    (r v : GMap GoString backend.BktData) :
    srvAuthApplyResB s E (kvAuth γr.kv A) ∗ backend.rbPart d.γB (restSet E.authMode) r ∗ backend.rbOwn d.γB v ⊢
    |={⊤}=> srvAuthApplyResB s E (kvAuth γr.kv A) ∗ backend.rbPart d.γB (restSet E.authMode) r ∗ backend.rbOwn d.γB v ∗
      ⌜(∀ n, restSet E.authMode n → v.lookup n = r.lookup n) ∧ authBucketsAt (kvAuth γr.kv A) v⌝ := by
  iintro ⟨Ha, Hr, Hv⟩
  ihave HL := srvAuthApplyResB_lend s E (kvAuth γr.kv A) γa hm (srvAuthAtLog_rev_pos γr.kv A) $$ Ha
  iunfold bkLendW at HL
  imod HL $$ %d %hb with ⟨%RL, HRL, #Hlook, Hback⟩
  icases Hlook $$ %v HRL Hv with ⟨%h, HRL, Hv⟩
  imod Hback $$ HRL with Ha
  iunfold backend.rbOwn at Hv
  icases backend.rbPart_agree d.γB (fun _ => True) (restSet E.authMode) v r $$ [$Hv $Hr] with ⟨Hv, Hr, %hr⟩
  imodintro
  iframe Ha Hr
  isplitl [Hv]
  · iunfold backend.rbOwn; iexact Hv
  ipureintro
  obtain ⟨r', h1, h2⟩ := h
  exact ⟨fun n hn => hr n trivial hn, authBucketsAt_congr _ _ r' h2 h1⟩

/-- I-L. Close the physical member write, then close both links at the same index. -/
theorem writerEntry_close (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (cm : ConfChangeM) (ht : m.typ ≠ W32 0) (hd : ccDecodeV1 m.data = some cm)
    (s : Loc) (γa : auth.AuthNames) (hm : E.authMode = .on γa)
    (d : mvcc.KBReal) (hb : E.BkTie = srvBkTie d) (f : w64 → w64)
    (bk bk' : GMap GoString backend.BktData)
    (hbk : bk = (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
        (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))).bk)
    (hbk' : ∀ n, membership.clusterBkts n → bk'.lookup n =
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).bk.lookup n) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    backend.rbCloseS d.γB (batchLockInv γ TM)
      iprop(hookDone γ TM ∗ applyThread γ { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw ∗
        srvAuthApplyResB s E (kvAuth γr.kv A) ∗ backend.rbPart d.γB (restSet E.authMode) bk)
      iprop(applyThread γ ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw ∗
        srvAuthApplyResB s E (kvAuth γr.kv A) ∗ backend.rbPart d.γB (restSet E.authMode) bk)
      (srvPr γr k0 γ.ph.ls) membership.clusterBkts bk bk' := by
  iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩
  iunfold backend.rbCloseS
  iintro %v0 %v1 %h0 %h1 %hoff ⟨Hhd, Hst, Happ, Hrtm, Hbe, Hl, Hu, Ha, Hr⟩ Hpr Hv
  imod observeRest s E γr A γa hm d hb bk v1 $$ [$Ha $Hr $Hv] with ⟨Ha, Hr, Hv, %hobs⟩
  have hboot := bootFromParts γr k0 A E γa hm f v0 v1 (hbk ▸ h0) hoff (hbk ▸ hobs.1) hobs.2
  have hw := restImg_member_step γr k0 A m cm ht hd v0 v1
    (fun n hn => (h1 n hn).trans (hbk' n hn)) hoff (fun ha hp _ _ => hboot ha hp)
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
  imod (closeId_writer γ { st with k := m.index, pending := true } γr γw E k0 γil A m rfl hk hlen.symm hid
    (by rw [kvClaim_snoc, (claimStep_of_noop (Or.inr ht)).1]))
    $$ Hinv Hp Hlb Hn Hu Hst with ⟨Hst, Htok, Hu⟩
  iunfold hookDone at Hhd
  icases Hhd with ⟨%mm, Hmt, HTM, #Hreg⟩
  imodintro
  iframe Hst Happ Hrtm Hbe Hl Hu Ha Hr Hpr Hv
  iunfold batchLockInv
  iexists mm
  iframe
  iexact Hreg

/-- I-L. Every link operation used by the loop is available for the installed writer. -/
theorem writerEntryOps (γil : GName) :
    EntryLinkOps (GF := GF) (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil)
      (fun γr k0 ls => srvPr γr k0 ls) where
  move γ γr k0 lw := lkMoveK_writer γ γr.raft.raft lw γr k0 γil
  advance γ γr k0 lw := lkStep_writer_advance γ γr lw k0 γil
  skip γ s i γr γw E k0 A m hp hi hlt hlen hid cm ht hd hc _ := by
    iintro #Hinv #Hp - #Hlb Hst
    iapply skip_done_writer γ s i γr γw E k0 γil A m hp hi hlt hlen hid (batchMeta_nonNormal γr.kv A m ht) (ilModel_rejected γr k0 A m cm ht hd hc)
      $$ Hinv Hp Hlb Hst
  close γ TM γr γw E k0 A m st ci b rt hlen hpre hid cm ht hd s γa hm d hb f bk bk' hbk hbk' _ _ :=
    writerEntry_close γ TM γr γw E k0 γil A m st ci b rt hlen hpre hid cm ht hd s γa hm d hb f bk bk' hbk hbk'

/-- I-L. The installed writer's entry operations pinned at `γr.raft.raft.boot.length`, transporting the loop's
arbitrary `k0` via `restModelAt_bk_inv` on the committed prefixes `A` and `A ++ [m]`. -/
theorem writerEntryOpsBoot (γil : GName) :
    EntryLinkOps (GF := GF) (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => srvPr γr γr.raft.raft.boot.length ls) where
  move γ γr _ lw := lkMoveK_writer γ γr.raft.raft lw γr γr.raft.raft.boot.length γil
  advance γ γr _ lw := lkStep_writer_advance γ γr lw γr.raft.raft.boot.length γil
  skip γ s i γr γw E k0 A m hp hi hlt hlen hid cm ht hd hc hc0 := by
    iintro #Hinv #Hp #Hlog #Hlb Hst
    ihave #HlbA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append A [m]) $$ Hlb
    ihave %hbk1 := restModelAt_bk_inv γr k0 A hc0 $$ [$Hlog $HlbA]
    have hbk : (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ A)).bk := by
      rw [hbk1, restModelAt_full _ _ _ _ (Nat.le_refl _)]
    rw [hbk] at hc
    iapply skip_done_writer γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid (batchMeta_nonNormal γr.kv A m ht)
      (ilModel_rejected γr γr.raft.raft.boot.length A m cm ht hd hc) $$ Hinv Hp Hlb Hst
  close γ TM γr γw E k0 A m st ci b rt hlen hpre hid cm ht hd s γa hm d hb f bk bk' hbk hbk' hc0 _ := by
    iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩
    ihave #HlbA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append A [m]) $$ Hlb
    ihave %hbk1 := restModelAt_bk_inv γr k0 A hc0 $$ [$Hlog $HlbA]
    ihave %hbk2 := restModelAt_bk_inv γr k0 (A ++ [m]) hc0 $$ [$Hlog $Hlb]
    have hA : (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ A)).bk := by
      rw [hbk1, restModelAt_full _ _ _ _ (Nat.le_refl _)]
    have hAm : (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).bk =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ (A ++ [m]))).bk := by
      rw [hbk2, restModelAt_full _ _ _ _ (Nat.le_refl _)]
    have hbkB : bk = (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ A))).bk :=
      hbk.trans (restLeasesWith_bk_congrIL f _ _ _ hA)
    have hbk'B : ∀ n, membership.clusterBkts n → bk'.lookup n =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ (A ++ [m]))).bk.lookup n :=
      fun n hn => (hbk' n hn).trans (by rw [hAm])
    iapply writerEntry_close γ TM γr γw E γr.raft.raft.boot.length γil A m st ci b rt hlen hpre hid cm ht hd
      s γa hm d hb f bk bk' hbkB hbk'B $$ [$Hinv $Hp $Hlog $Hlb]

end Perennial.EtcdGrove.etcd_dist.Skel

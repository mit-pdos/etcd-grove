/- I-L. Membership writes under the compaction link.
The configuration change leaves the revision and claim in place. Its raw
membership write still advances the batch's last-write index before unlock. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClusterCr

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

/-- Reconcile the updated membership buckets and return both last-write halves
at this configuration entry's index, for any apply-thread share. -/
theorem writerEntryCr_closeQ (secured : Bool) (q : Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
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
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).bk.lookup n)
    (hwrites : ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗
      (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm))
    (W : WriterPr GF := .ordinary) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    backend.rbCloseS d.γB (batchLockInv γ TM)
      iprop(hookDone γ TM ∗ applyThreadQ γ q { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw ∗
        srvAuthApplyResB s E (kvAuth γr.kv A) ∗ srvRestPart secured E.authMode d.γB bk)
      iprop(applyThreadQ γ q ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw ∗
        srvAuthApplyResB s E (kvAuth γr.kv A) ∗ srvRestPart secured E.authMode d.γB bk)
      (W.P γr k0 γ.ph.ls) membership.clusterBkts bk bk' := by
  iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩
  iunfold backend.rbCloseS
  iintro %v0 %v1 %h0 %h1 %hoff ⟨Hhd, Hst, Happ, Hrtm, Hbe, Hl, Hu, Ha, Hr⟩ Hpr Hv
  imod observeRest secured s E γr A γa hm d hb bk v1 $$ [$Ha $Hr $Hv] with ⟨Ha, Hr, Hv, %hobs⟩
  have hboot := bootFromParts γr k0 A E γa hm f v0 v1 (hbk ▸ h0) hoff (hbk ▸ hobs.1) hobs.2
  have hw := restImg_member_step γr k0 A m cm ht hd v0 v1
    (fun n hn => (h1 n hn).trans (hbk' n hn)) hoff (fun ha hp _ _ => hboot ha hp)
  have hi : uint.Z m.index = uint.Z st.p + 1 := by
    have h1 := hpre.2.1; have h2 := hpre.2.2.1; rw [h1] at h2 ⊢; word
  have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z st.p + 1 := by simp; omega
  have hB : srvLatePub γw γr E ∗ (crLink γr γw k0 γil).B ⊢ (False : IProp GF) := by
    simp only [crLink, writerLink, writeLink, revisionLink]
    iintro ⟨#Hb, ⟨HB, -⟩⟩
    iunfold srvLatePub at Hb
    icases Hb with ⟨%nm, #Hb, -⟩
    iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hb $HB]
  ihave Hpr := W.forget γr k0 γ.ph.ls v0 $$ Hpr
  ihave #Hwriter := Hinv
  isimp only [crLink] at Hwriter
  imod (srvPr_write_ofQ (Rw := TRow.triv) q γ (writeLink (revisionLink γr γw)) γr k0 γil _ hB
    { st with k := m.index, pending := true }
    rfl (A ++ [m]) hc v0 v1 (fun h => hw (.inl (by rw [List.dropLast_concat] at h; exact h)))
    (fun h => hw (.inr h))) $$ [$Hwriter $Hp $Hlog $Hlb $Hst $Hpr] with ⟨Hst, Hpr, %hk, #Hn, -⟩
  ihave Hpr := W.restore γr k0 γ.ph.ls A m v1 $$ [$Hn $Hpr]
  iunfold hookDone at Hhd
  icases Hhd with ⟨%mm, Hmt, HTM, #Hreg⟩
  icases hwrites mm $$ HTM with ⟨Hbw, Hback⟩
  have hmeta := batchMeta_nonNormal γr.kv A m ht
  imod crCloseIdQ q γ { st with k := m.index, pending := true } γr γw E k0 γil A m rfl hk hlen.symm hid
    hmeta.2 hmeta.1 $$ Hinv Hp Hlb Hn Hu Hbw Hst with ⟨Hst, Htok, Hu, Hbw⟩
  ihave HTM := Hback $$ Hbw
  imodintro
  iframe Hst Happ Hrtm Hbe Hl Hu Ha Hr Hpr Hv
  iunfold batchLockInv
  iexists mm
  iframe
  iexact Hreg

/-- The membership close for the share selected by the apply loop. -/
theorem writerEntryCr_closeOpt (secured : Bool) (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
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
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).bk.lookup n)
    (hwrites : ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗
      (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm))
    (W : WriterPr GF := .ordinary) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    backend.rbCloseS d.γB (batchLockInv γ TM)
      iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw ∗
        srvAuthApplyResB s E (kvAuth γr.kv A) ∗ srvRestPart secured E.authMode d.γB bk)
      iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw ∗
        srvAuthApplyResB s E (kvAuth γr.kv A) ∗ srvRestPart secured E.authMode d.γB bk)
      (W.P γr k0 γ.ph.ls) membership.clusterBkts bk bk' := by
  simp only [applyThreadOpt_eq_Q]
  exact writerEntryCr_closeQ secured (qo.getD (1 : Qp).half) γ TM γr γw E k0 γil A m st ci b rt hlen hpre hid cm ht hd s γa hm d hb f bk bk' hbk hbk' hwrites W

/-- The installed link uses the full boot length even when the caller presents
a different start for the same membership image. -/
theorem writerEntryCr_closeBootOpt (secured : Bool) (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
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
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).bk.lookup n)
    (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0)
    (hwrites : ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗
      (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm))
    (W : WriterPr GF := .ordinary) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw γr.raft.raft.boot.length γil)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    backend.rbCloseS d.γB (batchLockInv γ TM)
      iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw ∗
        srvAuthApplyResB s E (kvAuth γr.kv A) ∗ srvRestPart secured E.authMode d.γB bk)
      iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw ∗
        srvAuthApplyResB s E (kvAuth γr.kv A) ∗ srvRestPart secured E.authMode d.γB bk)
      (W.P γr γr.raft.raft.boot.length γ.ph.ls) membership.clusterBkts bk bk' := by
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
  iapply writerEntryCr_closeOpt secured qo γ TM γr γw E γr.raft.raft.boot.length γil A m st ci b rt hlen hpre hid cm ht hd
    s γa hm d hb f bk bk' hbkB hbk'B hwrites W $$ [$Hinv $Hp $Hlog $Hlb]

end Perennial.EtcdGrove.etcd_dist.Skel

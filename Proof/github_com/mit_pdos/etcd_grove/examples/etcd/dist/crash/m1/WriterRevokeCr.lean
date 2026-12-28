/- Physical lease revocation closes both the lease image and the MVCC writer. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ILLease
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

/-- Deleting an unattached lease leaves the MVCC log alone, even if the
table contains other leases. A nonempty delete list uses the bump witness. -/
theorem revoke_empty_log (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (id : w64) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.revokeKindOk rq)
    (hid : rq.leaseRevoke = some id) (hv : uint.Z γk.c0 < uint.Z m.index)
    {authOn : Bool} (hch : γk.ch0 = apply.alarmChain authOn false false) (hne : id ≠ W64 0)
    (hdels : mvcc.leaseDels (mvcc.stateAfter (kvModel γk A)) id = []) :
    kvModel γk (A ++ [m]) = kvModel γk A := by
  have hnil : revokeChanges (mvcc.stateAfter (kvModel γk A)) id = [] := by
    unfold mvcc.leaseDels mvcc.leaseDelKeys at hdels
    rw [ite_eq_right hne, List.map_map] at hdels
    exact hdels
  have hb : backendLog (kvFold γk A).2.2 rq (kvModel γk A) = kvModel γk A := by
    unfold backendLog
    rw [hk.1, hid]
    simp [hnil, mvcc.commitLog]
  have he : kvEntry γk.c0 γk.ch0 (kvFold γk A).2.2 (kvModel γk A) m = kvModel γk A := by
    simp only [kvEntry, ht, hd, hdec, ↓reduceIte, decide_eq_true hv, dispatchLog, hk.1,
      apply.preV3Kind, apply.storeKind, Bool.false_eq_true]
    rw [hch]
    cases authOn <;> simp [apply.alarmChain, apply.baseChain, chainLog, hb]
  unfold kvModel at he ⊢
  rw [kvFold_snoc_mask]
  split
  · rfl
  rw [capEntry_of_dec _ _ hdec
    (by simp [apply.cappedRefuses, apply.cappedRejectsRq, apply.cappedRejects, hk.1])]
  unfold kvEntryOn
  simp only [ht, hdec, ↓reduceIte, hk.2.1, Bool.false_eq_true,
    false_and, hk.1, adminDispatchKind, and_false]
  split
  · split <;> first | rfl | exact he
  exact he <;> first | rfl | exact he

/-- End consumes the channel at the lease's exact deletion list. Its
continuation advances the physical lease bucket and completes the writer
before the lock is released. -/
theorem writerRevokeCr_closeOpt (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.revokeKindOk rq)
    (id : w64) (hid : rq.leaseRevoke = some id) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    {authOn : Bool} (hch : γr.kv.ch0 = apply.alarmChain authOn false false)
    (hs : ¬ revokeSkipped γr.kv.c0 (kvClaim γr.kv (γr.raft.pre ++ A)) m)
    (hgr : let s := kvFold γr.kv (γr.raft.pre ++ A)
           kvGrantedL s.1 (mvcc.leaseItemsOf (mvcc.stateAfter s.2.1)) rq)
    (hne : id ≠ W64 0) (hlive : id ∈ (ilModel γr k0 A).1.ids)
    (hTM : ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm))
    (W : WriterPr GF := .ordinary) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw -∗
    ∃ x : (srvApi.srvChan γ γw).X, (srvApi.srvChan (GF := GF) γ γw).I x ∗
      ((srvApi.srvChan γ γw).O (mvcc.leaseDels (mvcc.stateAfter (kvModel γr.kv A)) id) x -∗
        ∀ v0 : backend.Data, W.P γr k0 γ.ph.ls v0 ={⊤}=∗
          batchLockInv γ TM ∗
          (applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗
            ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw) ∗
          W.P γr k0 γ.ph.ls (mvcc.rbDel v0 mvcc.leaseName (apply.leaseKey id))) := by
  simp only [applyThreadOpt_eq_Q]
  iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩ ⟨Hhd, Hst, Happ, Hrtm, Hbe, Hl, Hu⟩
  by_cases hn : A = []
  · subst A
    ihave %hf := srv_first_boot γr.raft ([] ++ [m]) m rfl $$ [$Hlog $Hlb]
    have := hf.1
    rw [ht] at this
    exact absurd this (by decide)
  have hstep := ilModel_revoke γr k0 A m rq id ht hd hdec hk hid hv hch hs hgr hlive
  have hrev : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A := by
    rw [crevOf_snoc]; unfold kvCrevEntry
    rw [ite_eq_left ht, ite_eq_right hd, hdec]
    exact apply.dispatchCrev_nonCmp _ _ _ _ (by rw [hk.1]; decide)
  have hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A :=
    kvClaim_snoc_nonLP γr.kv A m (fun rq' hd' => by rw [hdec] at hd'; cases hd'; rw [hk.1]; decide)
  have hi : uint.Z m.index = uint.Z st.p + 1 := by
    have h1 := hpre.2.1; have h2 := hpre.2.2.1; rw [h1] at h2 ⊢; word
  have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z st.p + 1 := by simp; omega
  let s := { st with k := m.index, pending := true }
  let q := qo.getD (1 : Qp).half
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  iexists s
  simp only [srvApi.srvChan]
  isplitl [Hst Hu]
  · iframe Hst Hu; ipureintro; rfl
  iintro ⟨Hst, Hw⟩ %v0 Hpr
  let v1 := mvcc.rbDel v0 mvcc.leaseName (apply.leaseKey id)
  ihave Hst : applyThreadQ γ q s $$ [Hst Hcu]
  · iunfold applyThreadQ; iframe
  ihave Hpr := W.forget γr k0 γ.ph.ls v0 $$ Hpr
  imod (consInv_keepQ (Rw := TRow.triv) γ q s (crLink γr γw k0 γil)
    iprop(srvPr γr k0 γ.ph.ls v0 ∗ srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]))
    iprop(srvPr γr k0 γ.ph.ls v1 ∗ monoNatLbOwn γ.ph.ls (A ++ [m]).length) (by
      iintro ⟨⟨Hpr, #Hp, #Hlog, #Hlb⟩, HL, Hflight⟩
      iunfold consLk at HL
      isimp only [crLink, writerLink] at HL
      icases HL with (⟨⟨HB, -⟩, -⟩ | ⟨#He, Hother, Hil⟩)
      · iexfalso
        iunfold srvLatePub at Hp
        icases Hp with ⟨%nm, #Hp, -⟩
        isimp only [writeLink, revisionLink] at HB
        iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB]
      iunfold restLinkAt at Hil
      icases Hil with ⟨%e, %he, #Hmeta, Hil⟩
      imod (il_write_revoke γ.ph.ls (s := { s with eff := e }) rfl hn hc v0 id hstep)
        $$ [$Hlog $Hlb $Hpr $Hil] with ⟨Hpr, Hil, #Hn⟩
      imodintro
      iframe Hflight Hn
      isplitl [Hpr]
      · iexact Hpr
      iunfold consLk
      iright
      isimp only [crLink, writerLink]
      iframe He Hother
      iunfold restLinkAt
      iexists e
      iframe Hmeta Hil
      ipureintro; exact he)) $$ Hinv [$Hpr $Hp $Hlog $Hlb] Hst with ⟨Hst, Hpr, #Hn⟩
  ihave Hpr := W.restore γr k0 γ.ph.ls A m v1 $$ [$Hn $Hpr]
  iunfold hookDone at Hhd
  icases Hhd with ⟨%mm, Hmt, HTM, #Hreg⟩
  icases hTM mm $$ HTM with ⟨Hbw, Hback⟩
  imod (closeRestWrittenCrQ q γ s γr γw E k0 γil A m rfl hi hlen.symm hcl hrev)
    $$ Hinv Hp Hlb Hn [Hw] Hbw Hst with ⟨Hst, Htok, Hu, Hbw⟩
  · icases Hw with (⟨%hdel, Hu⟩ | Hw)
    · ileft; iframe Hu; ipureintro
      exact revoke_empty_log γr.kv A m rq id ht hd hdec hk hid hv hch hne hdel
    iright; iexact Hw
  ihave HTM := Hback $$ Hbw
  imodintro
  iframe Hst Happ Hrtm Hbe Hl Hu Hpr
  iunfold batchLockInv
  iexists mm
  iframe
  iexact Hreg

end Perennial.EtcdGrove.etcd_dist.Skel

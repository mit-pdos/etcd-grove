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

/-- Close a successful grant under the crash writer's batch lock. The pending
apply thread, the hook result and the old raw image meet at the physical put.
A grant changes the lease table and the last-write index while leaving the
MVCC log, compaction revision and primary claim alone. -/
theorem writerGrantCr_closeOpt (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hgr : grantPropOk E.lm rq)
    (hv : uint.Z γr.kv.c0 < uint.Z m.index) (hgo : apply.grantGoes γr.kv.ch0 rq = true)
    (hcap : capEntry γr.kv.c0 (kvAlarms γr.kv.c0 (γr.raft.pre ++ A)) m = m)
    (hmt : sint.Z γr.kv.lt.mt ≤ maxLeaseTTL) (hemt : E.mt = γr.kv.lt.mt)
    (d : mvcc.KBReal) (rs : apply.RestM)
    (hTM : ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm))
    (W : WriterPr GF := .ordinary) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    ∀ g : apply.LeaseGrantModel, ⌜rq.leaseGrant = some g⌝ -∗
      ⌜apply.grantIdsOk (srvIds E (appliedTableM γr A).ids) g.id g.ttl⌝ -∗
      backend.rbCloseS d.γB (batchLockInv γ TM)
        iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
          ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
        iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
          applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
        (W.P γr k0 γ.ph.ls) (· = mvcc.leaseName) rs.bk
          (apply.restGrantT g.id (lease.grantTTL E.mt g.ttl) rs).bk := by
  simp only [applyThreadOpt_eq_Q]
  iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩ %g %hg %hok
  iunfold backend.rbCloseS
  iintro %v0 %v1 %h0 %h1 %hoff ⟨Hhd, Hst, Happ, Hrtm, Hbe, Hl, Hu⟩ Hpr Hv
  by_cases hn : A = []
  · subst A
    ihave %hf := srv_first_boot γr.raft ([] ++ [m]) m rfl $$ [$Hlog $Hlb]
    have := hf.1
    rw [ht] at this
    exact absurd this (by decide)
  have ok : leaseGrantOk (ilModel γr k0 A).1 g.id g.ttl := by
    rw [srvIds_lg E _ (apply.AEnv.lg_true_of_lm hgr.1), appliedTableM_true] at hok
    exact hok
  have hstep := ilModel_grant γr k0 A m rq g ht hd hdec hgr.2 hg hv hgo hcap ok
  have hput : v1 = mvcc.rbSet v0 mvcc.leaseName (apply.leaseKey g.id)
      (lease.leaseEnc g.id (lease.grantTTL γr.kv.lt.mt g.ttl) (W64 0)) := by
    apply GMap.ext; intro n
    unfold mvcc.rbSet
    by_cases heq : mvcc.leaseName = n
    · subst n
      rw [h1 _ rfl, GMap.lookup_insert, h0 _ rfl, ← hemt]
      exact GMap.lookup_insert _ _ _
    · rw [hoff n (Ne.symm heq), GMap.lookup_insert_ne _ _ heq]
  have hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := by
    unfold kvModel
    rcases kvFold_snoc_or γr.kv A m (not_revokeSkipped_of_dec hdec (by rw [hgr.2.1]; decide)) with h | h
    · rw [h]
    · rw [h, kvEntryOn_grant _ _ _ m rq hdec hgr.2]
  have hrev : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A := by
    rw [crevOf_snoc]; unfold kvCrevEntry
    rw [ite_eq_left ht, ite_eq_right hd, hdec]
    exact apply.dispatchCrev_nonCmp _ _ _ _ (by rw [hgr.2.1]; decide)
  have hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A :=
    kvClaim_snoc_nonLP γr.kv A m (fun rq' hd' => by rw [hdec] at hd'; cases hd'; rw [hgr.2.1]; decide)
  have hi : uint.Z m.index = uint.Z st.p + 1 := by
    have h1 := hpre.2.1; have h2 := hpre.2.2.1; rw [h1] at h2 ⊢; word
  have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z st.p + 1 := by simp; omega
  let s := { st with k := m.index, pending := true }
  let q := qo.getD (1 : Qp).half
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
      imod (il_write_grant γ.ph.ls (s := { s with eff := e }) rfl hn hc v0 ok hmt hstep)
        $$ [$Hlog $Hlb $Hpr $Hil] with ⟨Hpr, Hil, #Hn⟩
      imodintro
      iframe Hflight Hn
      isplitl [Hpr]
      · rw [hput]; iexact Hpr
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
  imod (crCloseIdQ q γ s γr γw E k0 γil A m rfl hi hlen.symm hid hcl hrev)
    $$ Hinv Hp Hlb Hn Hu Hbw Hst with ⟨Hst, Htok, Hu, Hbw⟩
  ihave HTM := Hback $$ Hbw
  imodintro
  iframe Hst Happ Hrtm Hbe Hl Hu Hpr Hv
  iunfold batchLockInv
  iexists mm
  iframe
  iexact Hreg

end Perennial.EtcdGrove.etcd_dist.Skel

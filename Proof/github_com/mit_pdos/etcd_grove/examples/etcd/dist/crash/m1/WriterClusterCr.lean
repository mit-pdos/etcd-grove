/- I-L. Physical cluster and membership writes leave the compaction revision
at its old value while advancing the last-write index under the batch lock. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCompact
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClosesQ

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

/-- A physical write supplies the new lower bound of the rest image.
A revoke can also change the KV log. The channel reports either a bump
or an unchanged KV image, which suffices to close the writer link. -/
theorem closeRestWrittenCrQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hrev : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ monoNatLbOwn γ.ph.ls (A ++ [m]).length -∗
      ((unbumpWit γw ∗ ⌜kvModel γr.kv (A ++ [m]) = kvModel γr.kv A⌝) ∨ bumpWit γw) -∗
      batchWrites γw γ.ph.q γ.ph.m0.1 -∗ applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗
        (unbumpWit γw ∗ batchWrites γw γ.ph.q γ.ph.m0.1) := by
  have hstep : (iprop(((unbumpWit γw ∗ ⌜kvModel γr.kv (A ++ [m]) = kvModel γr.kv A⌝) ∨ bumpWit γw) ∗
      batchWrites γw γ.ph.q γ.ph.m0.1 ∗ srvLatePub γw γr E ∗
      srvRLogLb γr.raft (A ++ [m]) ∗ monoNatLbOwn γ.ph.ls (A ++ [m]).length)) ∗
      consLk γ (crLink γr γw k0 γil) s ⊢ |==> ((unbumpWit γw ∗ batchWrites γw γ.ph.q γ.ph.m0.1) ∗
        consLk γ (crLink γr γw k0 γil) ⟨s.k,s.k,s.k,false⟩) := by
    iintro ⟨⟨Hu, Hbw, #HP, #HB, #Hlb⟩, HL⟩
    ihave #Hp := HP
    iunfold srvLatePub at Hp
    icases Hp with ⟨%nm, #Hp, -⟩
    ihave #HA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append _ _) $$ HB
    icases revExtract γ γr γw k0 γil s nm A hp (by omega) $$ [$Hp $HA $HL] with ⟨HL, Hw, Hr⟩
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hp $HL] with ⟨HL, Hil⟩
    ihave Hstep : iprop(|==> (unbumpWit γw ∗ consLk γ (srvLink γr.raft.raft γw) ⟨s.k,s.k,s.k,false⟩))
        $$ [Hu HL]
    · icases Hu with (⟨Hu, %hid⟩ | Hbm)
      · iapply lkStep_srvLink_closeId γ γr.raft.raft γw _ s hk
          (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm)
          (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm hcl)
        iframe Hu HP HB HL
      imod (lkStep_srvLink_doneBumped γ γr.raft.raft γw s hk hp _
          (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm hcl)) $$ [Hbm HL] with ⟨⟨Hu, -⟩, HL⟩
      · iframe Hbm HP HB HL
      imodintro; iframe Hu HL
    imod Hstep with ⟨Hu, HL⟩
    icases Hr with (Hcr | ⟨-, Hu'⟩)
    rotate_left
    · iexfalso
      iunfold unbumpWit at Hu Hu'
      icases Hu with ⟨%n, #Hn, Hu⟩
      icases Hu' with ⟨%n', #Hn', Hu'⟩
      iunfold latePub at Hn Hn'
      icombine Hn Hn' gives %heq
      have h := Option.some_inj.mp heq.2
      subst n'
      iapply token_exclusive n.γu $$ Hu Hu'
    have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z s.k := by simp; omega
    ihave #Hreach : ilReach γr (uint.Z s.k) $$ []
    · iunfold ilReach
      iexists (A ++ [m])
      iframe HB
      ipureintro; exact hc.symm
    imod restLink_done γr k0 γ.ph.ls s _ hk hc $$ [$Hlb $Hreach $Hil] with Hil
    imod batchWrites_close γw γ.ph.q γ.ph.m0.1 s.eff s.k nm $$ [$Hp $Hbw $Hw] with ⟨Hbw, Hw⟩
    imodintro
    iframe Hu Hbw
    iapply revPut γ γr γw k0 γil ⟨s.k,s.k,s.k,false⟩ nm (A ++ [m]) hc.symm
    iframe Hp HB Hw
    isplitr [Hcr]
    · iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hp $HL $Hil]
    ileft; rw [hrev]; iexact Hcr
  iintro #Hinv #Hp #Hlb #Hn Hu Hbw Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (writes_doneRQ (Rw := TRow.triv) γ q s hp _ _ _ hstep) $$ Hinv Ht [Hu Hbw] Hst
  iframe Hu Hbw Hp Hlb Hn

/-- The caller retains the unbump witness, so the link still owns its eighth.
A rest-bucket write advances the batch index while preserving that eighth. -/
theorem crCloseIdQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hrev : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ monoNatLbOwn γ.ph.ls (A ++ [m]).length -∗
      unbumpWit γw -∗ batchWrites γw γ.ph.q γ.ph.m0.1 -∗ applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗
        (unbumpWit γw ∗ batchWrites γw γ.ph.q γ.ph.m0.1) := by
  iintro #Hinv #Hp #Hlb #Hn Hu Hbw Hst
  iapply closeRestWrittenCrQ q γ s γr γw E k0 γil A m hp hk hlen hcl hrev
    $$ Hinv Hp Hlb Hn [Hu] Hbw Hst
  ileft; iframe Hu; ipureintro; exact hid

/-- The lock can lend the last-write share independently of the other hook resources. -/
theorem withWrites_access (γ : ApplyNames) (lw : GName) (TM : MetaCI → IProp GF) (mm : MetaCI) :
    withWrites γ lw TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ withWrites γ lw TM mm) := by
  unfold withWrites
  iintro ⟨HTM, Hbw⟩
  iframe Hbw
  iintro Hbw
  iframe HTM Hbw

/-- A physical save for either cluster request changes only the cluster buckets.
The counter update supplies the lower bound for restoring the writer predicate.
The batch and link then agree on the new last write before the lock is released. -/
theorem writerClusterCr_closeQ (q : Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .clusterVersionSet ∨ apply.dispatchKind rq = .clusterMemberAttrSet)
    (hv : uint.Z γr.kv.c0 < uint.Z m.index) (d : mvcc.KBReal) (f : w64 → w64) (ids : List w64)
    (hTM : ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm))
    (W : WriterPr GF := .ordinary) :
    let rs := apply.restLeasesWith f ids
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    backend.rbCloseS d.γB (batchLockInv γ TM)
      iprop(hookDone γ TM ∗ applyThreadQ γ q { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
      iprop(applyThreadQ γ q ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
      (W.P γr k0 γ.ph.ls) membership.clusterBkts rs.bk (apply.restAfter rq true rs).bk := by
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
  have hrev : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A := by
    rw [crevOf_snoc]; unfold kvCrevEntry
    rw [ite_eq_left ht, ite_eq_right hd, hdec]
    exact apply.dispatchCrev_nonCmp _ _ _ _ (by rcases hk with h | h <;> rw [h] <;> decide)
  have hclC : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A :=
    kvClaim_snoc_nonLP γr.kv A m (fun rq' hd' => by rw [hdec] at hd'; cases hd'; rcases hk with h | h <;> rw [h] <;> decide)
  have hw := restImg_cluster_step γr k0 A m rq ht hd hdec hk v0 v1 hnew hoff hn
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
  icases hTM mm $$ HTM with ⟨Hbw, Hback⟩
  imod (crCloseIdQ q γ { st with k := m.index, pending := true } γr γw E k0 γil A m rfl hk hlen.symm hid hclC hrev)
    $$ Hinv Hp Hlb Hn Hu Hbw Hst with ⟨Hst, Htok, Hu, Hbw⟩
  ihave HTM := Hback $$ Hbw
  imodintro
  iframe Hst Happ Hrtm Hbe Hl Hu Hpr Hv
  iunfold batchLockInv
  iexists mm
  iframe
  iexact Hreg

/-- `writerCluster_close` at `applyThreadOpt γ qo` (`writerClusterCr_closeQ` at `qo.getD (1/2)`). -/
theorem writerClusterCr_closeOpt (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .clusterVersionSet ∨ apply.dispatchKind rq = .clusterMemberAttrSet)
    (hv : uint.Z γr.kv.c0 < uint.Z m.index) (d : mvcc.KBReal) (f : w64 → w64) (ids : List w64)
    (hTM : ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm))
    (W : WriterPr GF := .ordinary) :
    let rs := apply.restLeasesWith f ids
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    backend.rbCloseS d.γB (batchLockInv γ TM)
      iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
      iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
      (W.P γr k0 γ.ph.ls) membership.clusterBkts rs.bk (apply.restAfter rq true rs).bk := by
  simp only [applyThreadOpt_eq_Q]
  exact writerClusterCr_closeQ (qo.getD (1 : Qp).half) γ TM γr γw E k0 γil A m st ci b rt hlen hpre rq ht hd hdec hk hv d f ids hTM W

end Perennial.EtcdGrove.etcd_dist.Skel

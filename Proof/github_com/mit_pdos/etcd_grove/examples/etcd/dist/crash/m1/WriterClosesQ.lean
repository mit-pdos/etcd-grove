/- I-L. Defs tier. **The installed writer's closes at any fraction `q` of `γ.cur`** (zeldovich-4, the qo port; codex-1 #92
7689827936): `srvPr_write_ofQ` (`SrvLentWrite`), `hookClose_writer_unchangedQ` (`WriterBatchClose`, its channel holding
only the state half since option (a)), `writerEntry_closeQ` (`WriterBatchPhysical`) and `writerCluster_closeQ`
(`WriterCluster`): the same proofs over `consInv_openQ` and the `Q` closes (`WriterBatchCloseQ`), with their
`applyThreadOpt` forms. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCluster
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchCloseQ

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

/-- `srvPr_write_of` at any fraction `q`. -/
theorem srvPr_write_ofQ {Rw : TRow GF} (q : Qp) (γ : ApplyNames) (L : TLink GF) (γr : ReadNames) (k0 : Nat) (γb : GName)
    (R : IProp GF) (hB : R ∗ (writerLink L γr k0 γb).B ⊢ False)
    (s : ApplyState) (hp : s.pending = true)
    (C : List EntryModel) (hC : uint.Z γr.raft.ai0 + C.length = uint.Z s.p + 1)
    (v0 v1 : GMap GoString backend.BktData)
    (hW : restImg γr k0 C.dropLast v0 → restImg γr k0 C v1)
    (hW' : restImg γr k0 C v0 → restImg γr k0 C v1) :
    inv applyN (consInv γ Rw (writerLink L γr k0 γb)) ∗ R ∗
      srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft C ∗ applyThreadQ γ q s ∗ srvPr γr k0 γ.ph.ls v0 ⊢
    |={⊤}=> applyThreadQ γ q s ∗ srvPr γr k0 γ.ph.ls v1 ∗
      ⌜uint.Z s.k = uint.Z s.p + 1⌝ ∗ monoNatLbOwn γ.ph.ls C.length ∗ ilReach γr (uint.Z s.k) := by
  iintro ⟨#Hinv, Hb, #Hlog, #HC, Hst, Hpr⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ γ q (writerLink L γr k0 γb) $$ [$Hi $Hcu] with
    ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold flightInv at Hrel
  rw [hp]
  icases Hrel with ⟨Htok, %Hkp, %Hep, %Hlt⟩
  have hk : uint.Z s.k = uint.Z s.p + 1 := by rw [Hkp] at Hlt ⊢; word
  iunfold consLk at HL
  isimp only [writerLink] at HL
  icases HL with (⟨HB, -⟩ | ⟨#He, Hother, Hil⟩)
  · iexfalso
    iapply hB
    iframe Hb
    iExactEq HB
    rfl
  iunfold restLinkAt at Hil
  icases Hil with ⟨%e, %he, #Hmeta, Hil⟩
  imod il_write γr k0 γ.ph.ls {s with eff := e} hp C hC v0 v1 hW hW' $$ [$Hlog $HC $Hpr $Hil] with ⟨Hpr, Hil, #Hlb⟩
  ihave Hil : restLinkAt γr k0 γ.ph.ls s $$ [Hil]
  · iunfold restLinkAt
    iexists e
    iframe Hil Hmeta
    ipureintro; exact he
  imod Hclose $$ [Hci Hr Hk Hs Hm Hw Htok Hfzt Hother Hil] with -
  · inext
    iapply consInv_close γ l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩ (writerLink L γr k0 γb)
    iframe Hci Hr Hir
    isplitl [Hother Hil]
    · iunfold consLk
      iright
      isimp only [writerLink]
      iframe He Hother Hil
    ileft
    iunfold consInvAt
    iframe Hk Hs Hm Hw Hfzt
    iunfold flightInv
    rw [hp]
    dsimp only
    iframe Htok
    ipureintro; exact ⟨Hmk, Hk0, Hw0, Hkp, Hep, Hlt⟩
  imodintro
  iframe Hpr Hlb
  isplitl [Hst Hcu]
  · iunfold applyThreadQ; iframe Hst Hcu
  isplitr
  · ipureintro; exact hk
  iunfold ilReach
  iexists C; iframe HC
  ipureintro; exact hk.trans hC.symm

/-- `hookClose_writer_unchanged` at any fraction `q`. -/
theorem hookClose_writer_unchangedQ (k0 : Nat) (γil : GName) (q : Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    {c : apply.Chain} {rq : apply.IRRModel} {log : mvcc.Log} {lg : Bool} {T : List w64} {X : apply.Outcome → Prop}
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A)
    (hid : apply.closeOk c rq log lg T X log → kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      (hookDone γ TM ∗ applyThreadQ γ q { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗
        unbumpWit γw) -∗
      ∃ x : (srvApi.srvChan γ γw).X, (srvApi.srvChan (GF := GF) γ γw).I x ∗
        ((((srvApi.srvChan γ γw).I x ∗ ⌜apply.closeOk c rq log lg T X log⌝) ∨ ∃ pend,
          (srvApi.srvChan γ γw).O pend x ∗ ⌜apply.closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗
        batchLockInv γ TM ∗ (applyThreadQ γ q ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗
          ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)) := by
  obtain ⟨-, hi, hlt, -, -⟩ := hpre
  have hk : uint.Z ({ st with k := m.index, pending := true } : ApplyState).k =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).p + 1 := by
    dsimp only; rw [hi] at hlt ⊢; word
  have hlen' : uint.Z γr.raft.ai0 + A.length + 1 =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).k := by dsimp only; omega
  iintro #Hinv #Hp #Hlb ⟨Hdone, Hst, Happ, Hrtm, Hbe, Hl, Hu⟩
  iunfold hookDone at Hdone
  icases Hdone with ⟨%mm, Hmt, HTM, #Hreg⟩
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  iexists ({ st with k := m.index, pending := true } : ApplyState)
  simp only [srvApi.srvChan]
  isplitl [Hst Hu]
  · iframe Hst Hu
  iintro Hc
  ihave Hfin : iprop(|={⊤}=> applyThreadQ γ q ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗ unbumpWit γw)
    $$ [Hc Hcu]
  · icases Hc with (⟨⟨Hst, -, Hu⟩, %Hok⟩ | ⟨%pend, ⟨Hst, Hw⟩, %Hok⟩)
    · iapply (closeRestSameQ q γ _ γr γw E k0 γil A m rfl hk hlen' hiI hcl) $$ Hinv Hp Hlb [Hu] [Hst Hcu]
      ileft; iframe Hu; ipureintro; exact hid Hok
      iunfold applyThreadQ; iframe Hst Hcu
    icases Hw with (⟨%hpd, Hu⟩ | Hw)
    · subst hpd
      have Hok' : apply.closeOk c rq log lg T X log := by
        simpa only [mvcc.commitLog, ↓reduceIte] using Hok
      iapply (closeRestSameQ q γ _ γr γw E k0 γil A m rfl hk hlen' hiI hcl) $$ Hinv Hp Hlb [Hu] [Hst Hcu]
      ileft; iframe Hu; ipureintro; exact hid Hok'
      iunfold applyThreadQ; iframe Hst Hcu
    iapply (closeRestSameQ q γ _ γr γw E k0 γil A m rfl hk hlen' hiI hcl) $$ Hinv Hp Hlb [Hw] [Hst Hcu]
    iright; iexact Hw
    iunfold applyThreadQ; iframe Hst Hcu
  imod Hfin with ⟨Hst, Htok, Hu⟩
  imodintro
  iframe Happ Hrtm Hbe Hl Hu Hst
  iunfold batchLockInv; iexists mm; iframe; iexact Hreg

/-- A writer may keep stronger evidence than the general boot predicate.
The write itself supplies the lower bound needed to restore that evidence. -/
structure WriterPr (GF : BundledGFunctors) [HeapGS .hasLC GF] where
  P : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF
  forget : ∀ γr k0 ls v, P γr k0 ls v ⊢ srvPr γr k0 ls v
  restore : ∀ γr k0 ls (A : List EntryModel) (m : EntryModel) v,
    monoNatLbOwn ls (A ++ [m]).length ∗ srvPr γr k0 ls v ⊢ P γr k0 ls v

def WriterPr.ordinary : WriterPr GF where
  P := srvPr
  forget _ _ _ _ := by iintro H; iexact H
  restore _ _ _ _ _ _ := by iintro ⟨-, H⟩; iexact H

/-- `writerEntry_close` at any fraction `q`. -/
theorem writerEntry_closeQ (secured : Bool) (q : Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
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
    (W : WriterPr GF := .ordinary) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ∗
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
  have hB : srvLatePub γw γr E ∗ (writerLink (srvLink γr.raft.raft γw) γr k0 γil).B ⊢ (False : IProp GF) := by
    simp only [writerLink]
    iintro ⟨#Hb, ⟨HB, -⟩⟩
    iunfold srvLatePub at Hb
    icases Hb with ⟨%nm, #Hb, -⟩
    iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hb $HB]
  ihave Hpr := W.forget γr k0 γ.ph.ls v0 $$ Hpr
  imod (srvPr_write_ofQ (Rw := TRow.triv) q γ (srvLink γr.raft.raft γw) γr k0 γil _ hB
    { st with k := m.index, pending := true }
    rfl (A ++ [m]) hc v0 v1 (fun h => hw (.inl (by rw [List.dropLast_concat] at h; exact h)))
    (fun h => hw (.inr h))) $$ [$Hinv $Hp $Hlog $Hlb $Hst $Hpr] with ⟨Hst, Hpr, %hk, #Hn, -⟩
  ihave Hpr := W.restore γr k0 γ.ph.ls A m v1 $$ [$Hn $Hpr]
  imod (closeId_writerQ q γ { st with k := m.index, pending := true } γr γw E k0 γil A m rfl hk hlen.symm hid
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

/-- `writerCluster_close` at any fraction `q`. -/
theorem writerCluster_closeQ (q : Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .clusterVersionSet ∨ apply.dispatchKind rq = .clusterMemberAttrSet)
    (hv : uint.Z γr.kv.c0 < uint.Z m.index) (d : mvcc.KBReal) (f : w64 → w64) (ids : List w64)
    (W : WriterPr GF := .ordinary) :
    let rs := apply.restLeasesWith f ids
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ∗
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
  have hclC : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A :=
    kvClaim_snoc_nonLP γr.kv A m (fun rq' hd' => by rw [hdec] at hd'; cases hd'; rcases hk with h | h <;> rw [h] <;> decide)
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
  ihave Hpr := W.forget γr k0 γ.ph.ls v0 $$ Hpr
  imod (srvPr_write_ofQ (Rw := TRow.triv) q γ (srvLink γr.raft.raft γw) γr k0 γil _ hB
    { st with k := m.index, pending := true }
    rfl (A ++ [m]) hc v0 v1 (fun h => hw (.inl (by rw [List.dropLast_concat] at h; exact h)))
    (fun h => hw (.inr h))) $$ [$Hinv $Hp $Hlog $Hlb $Hst $Hpr] with ⟨Hst, Hpr, %hk, #Hn, -⟩
  ihave Hpr := W.restore γr k0 γ.ph.ls A m v1 $$ [$Hn $Hpr]
  imod (closeId_writerQ q γ { st with k := m.index, pending := true } γr γw E k0 γil A m rfl hk hlen.symm hid hclC)
    $$ Hinv Hp Hlb Hn Hu Hst with ⟨Hst, Htok, Hu⟩
  iunfold hookDone at Hhd
  icases Hhd with ⟨%mm, Hmt, HTM, #Hreg⟩
  imodintro
  iframe Hst Happ Hrtm Hbe Hl Hu Hpr Hv
  iunfold batchLockInv
  iexists mm
  iframe
  iexact Hreg

/-- `srvPr_write_of` at `applyThreadOpt γ qo` (`srvPr_write_ofQ` at `qo.getD (1/2)`). -/
theorem srvPr_write_ofOpt {Rw : TRow GF} (qo : Option Qp) (γ : ApplyNames) (L : TLink GF) (γr : ReadNames) (k0 : Nat) (γb : GName)
    (R : IProp GF) (hB : R ∗ (writerLink L γr k0 γb).B ⊢ False)
    (s : ApplyState) (hp : s.pending = true)
    (C : List EntryModel) (hC : uint.Z γr.raft.ai0 + C.length = uint.Z s.p + 1)
    (v0 v1 : GMap GoString backend.BktData)
    (hW : restImg γr k0 C.dropLast v0 → restImg γr k0 C v1)
    (hW' : restImg γr k0 C v0 → restImg γr k0 C v1) :
    inv applyN (consInv γ Rw (writerLink L γr k0 γb)) ∗ R ∗
      srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft C ∗ applyThreadOpt γ qo s ∗ srvPr γr k0 γ.ph.ls v0 ⊢
    |={⊤}=> applyThreadOpt γ qo s ∗ srvPr γr k0 γ.ph.ls v1 ∗
      ⌜uint.Z s.k = uint.Z s.p + 1⌝ ∗ monoNatLbOwn γ.ph.ls C.length ∗ ilReach γr (uint.Z s.k) := by
  simp only [applyThreadOpt_eq_Q]
  exact srvPr_write_ofQ (qo.getD (1 : Qp).half) γ L γr k0 γb R hB s hp C hC v0 v1 hW hW'

/-- `hookClose_writer_unchanged` at `applyThreadOpt γ qo` (`hookClose_writer_unchangedQ` at `qo.getD (1/2)`). -/
theorem hookClose_writer_unchangedOpt (k0 : Nat) (γil : GName) (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    {c : apply.Chain} {rq : apply.IRRModel} {log : mvcc.Log} {lg : Bool} {T : List w64} {X : apply.Outcome → Prop}
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A)
    (hid : apply.closeOk c rq log lg T X log → kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      (hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗
        unbumpWit γw) -∗
      ∃ x : (srvApi.srvChan γ γw).X, (srvApi.srvChan (GF := GF) γ γw).I x ∗
        ((((srvApi.srvChan γ γw).I x ∗ ⌜apply.closeOk c rq log lg T X log⌝) ∨ ∃ pend,
          (srvApi.srvChan γ γw).O pend x ∗ ⌜apply.closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗
        batchLockInv γ TM ∗ (applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗
          ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)) := by
  simp only [applyThreadOpt_eq_Q]
  exact hookClose_writer_unchangedQ k0 γil (qo.getD (1 : Qp).half) γ TM γr γw E A m st ci b rt hlen hpre hiI hid hcl

/-- `writerEntry_close` at `applyThreadOpt γ qo` (`writerEntry_closeQ` at `qo.getD (1/2)`). -/
theorem writerEntry_closeOpt (secured : Bool) (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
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
    (W : WriterPr GF := .ordinary) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ∗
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
  exact writerEntry_closeQ secured (qo.getD (1 : Qp).half) γ TM γr γw E k0 γil A m st ci b rt hlen hpre hid cm ht hd s γa hm d hb f bk bk' hbk hbk' W

/-- `writerCluster_close` at `applyThreadOpt γ qo` (`writerCluster_closeQ` at `qo.getD (1/2)`). -/
theorem writerCluster_closeOpt (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .clusterVersionSet ∨ apply.dispatchKind rq = .clusterMemberAttrSet)
    (hv : uint.Z γr.kv.c0 < uint.Z m.index) (d : mvcc.KBReal) (f : w64 → w64) (ids : List w64)
    (W : WriterPr GF := .ordinary) :
    let rs := apply.restLeasesWith f ids
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    backend.rbCloseS d.γB (batchLockInv γ TM)
      iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
      iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
      (W.P γr k0 γ.ph.ls) membership.clusterBkts rs.bk (apply.restAfter rq true rs).bk := by
  simp only [applyThreadOpt_eq_Q]
  exact writerCluster_closeQ (qo.getD (1 : Qp).half) γ TM γr γw E k0 γil A m st ci b rt hlen hpre rq ht hd hdec hk hv d f ids W

end Perennial.EtcdGrove.etcd_dist.Skel

module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterAuthCr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSkipCr

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver.cindex

variable [GooseExts] [GooseSemantics] [GoGlobalContext] [GooseInterp]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.raft.v3.Assumptions]

/-- Prepare an admin entry at the installed crash writer. The store can
take the lock once, using the hook and session close for the same backend.
The apply thread keeps Pre until the permission and request checks pass. -/
theorem writerAdminCr_pre (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.adminKindOk rq)
    (ha : adminDispatchKind (apply.dispatchKind rq) = true) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF)
    (srv : Loc) (d : mvcc.KBReal) (hdB : E.BkTie = srvBkTie d) (hf : E.f ≠ func.nil)
    (hpk : E.Pk d = batchLockInv γ TM) (hb : γ.rd = true → b = srvBeIface d.be)
    (W : WriterPr GF := .ordinary) :
    let Pre : IProp GF := iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead γw false ∗
      ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
      □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit γw)
    let Q : IProp GF := iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
    let Post : IProp GF := iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ∗
      srvBeHooked srv γ ci γr.raft.raft.cl E (PrW := W.P γr k0 γ.ph.ls) (TMs := TMs) (TMh := TMh) ∗
      crHookAt Tripc (qo.getD (1 : Qp).half) γ ci γr.raft.raft.cl TM γw #E.f ∗
      Pre ∗ apply.bkWT d ∗ apply.bkRT d ⊢
      |={⊤}=> srvNxT γr.raft.raft γw (kvModel γr.kv (A ++ [m])) ∗ Pre ∗
        (∀ B, E.BkTie B -∗ E.BkTie B ∗ apply.bkWT B ∗ apply.bkRT B ∗
          mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
          authReal.sessionClose (E.Pk B) Q Post (E.PrB B) (kvAuth γr.kv (A ++ [m]))) := by
  intro Pre Q Post
  iintro ⟨#Hinv, #Hp, #Hlog, #Hlb, #Hbh, #Hhook, Hpre, Hwt, Hrt⟩
  iunfold srvBeHooked at Hbh
  icases Hbh with ⟨%B0, %bh, %lgh, %gx, %Hbp, -⟩
  obtain ⟨hTie, -, -, -, -, -, -, -, hbn, hbP, hpr⟩ := Hbp
  have heq : B0 = d := (srvBkTie_inj d B0 (hdB.symm.trans hTie)).symm
  subst B0
  iunfold crHookAt at Hhook
  icases Hhook with ⟨#Hhook, %hTM⟩
  iunfold Pre at Hpre
  icases Hpre with ⟨Hst, Happ, Hrtm, Hbe, Hlh, %hpre, #Hct, Hu⟩
  imod nxT_crOpt γil qo γ st γr γw E k0 A m hlen hpre.2.1 hpre.2.2.1 $$
    Hinv Hp Hlb Hlh Hst with ⟨Hlh, Hst, #Hnx⟩
  imodintro
  iframe Hnx
  isplitl [Hst Happ Hrtm Hbe Hlh Hu]
  · iunfold Pre; iframe Hst Happ Hrtm Hbe Hlh Hct Hu; ipureintro; exact hpre
  rw [hdB]
  iintro %B Htie
  iunfold srvBkTie at Htie
  icases Htie with %hB
  subst B
  iframe Hwt Hrt
  isplitr
  · iunfold srvBkTie; ipureintro; rfl
  rw [hpk, hpr]
  isplitr
  · iapply (hookAt_runOpt (Tripc γr.raft.raft.cl) _ qo rfl γ ci γr.raft.raft.cl TM γw E.f d st m.index
      m.term rt b (unbumpWit γw) (apply.bkRd d) hf (fun hr => ⟨hbn, hbP, hb hr, rfl⟩)) $$ Hhook
  iapply (writerAdminCr_closeOpt qo γ TM γr γw E k0 γil A m st ci b rt hlen hpre rq ht hd hdec hk ha hv hTM W)
    $$ [$Hinv $Hp $Hlog $Hlb]

/-- A refusal before Lock returns Pre and a proof that the auth state is
unchanged. Advance just the processed prefix. The dispatch kind alone is
insufficient here because a successful admin request can change the image. -/
theorem writerAdminCr_skipOpt (qo : Option Qp) (γ : ApplyNames) (st : ApplyState)
    (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : st.pending = false) (hi : m.index = st.p + 1)
    (hlt : uint.Z st.p < uint.Z m.index) (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.adminKindOk rq)
    (ha : adminDispatchKind (apply.dispatchKind rq) = true) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hskip : adminNext rq (kvAuth γr.kv A) = kvAuth γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢
      srvLatePub γw γr E -∗ srvRLogLb γr.raft (A ++ [m]) -∗
      applyThreadOpt γ qo st ={⊤}=∗ applyThreadOpt γ qo { st with p := m.index } := by
  have hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
    rw [kvAuth_unmasked] at hskip
    change adminNext rq (ilModel γr k0 A).2.2 = (ilModel γr k0 A).2.2 at hskip
    rw [ilModel_admin γr k0 A m rq ht hd hdec hk ha hv, hskip]
  have hrev : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A := by
    rw [crevOf_snoc]; unfold kvCrevEntry
    rw [ite_eq_left ht, ite_eq_right hd, hdec]
    exact apply.dispatchCrev_nonCmp _ _ _ _ (fun e => by rw [e] at ha; contradiction)
  have hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A :=
    kvClaim_snoc_nonLP γr.kv A m (fun rq' hd' => by
      rw [hdec] at hd'; cases hd'; exact adminKindOk_nonPrimary rq hk)
  exact skip_done_crOpt qo γ st m.index γr γw E k0 γil A m hp hi hlt hlen.symm
    (kvModelOn_snoc_admin γr.kv A m rq ht hd hdec hv ha) ⟨hrev, hcl⟩ hiI

/-- Recover the apply thread in both branches of the admin dispatcher's
postcondition. A lock-free rejection advances only the processed index. -/
theorem writerAdminCr_postOpt (qo : Option Qp) (γ : ApplyNames) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.adminKindOk rq)
    (ha : adminDispatchKind (apply.dispatchKind rq) = true) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (sa sa' : auth.AuthState) (hold : kvAuth γr.kv A = sa) (hnew : sa' = adminNext rq sa) :
    let Pre : IProp GF := iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead γw false ∗
      ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
      □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit γw)
    let Post : IProp GF := iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ∗
      srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗ apply.cPost true Pre Post (sa' = sa) ⊢
      |={⊤}=> ∃ st1 : ApplyState, applyThreadOpt γ qo st1 ∗ ciApplying ci m.index m.term ∗
        ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw ∗
        ⌜st1 = ⟨m.index, m.index, m.index, false⟩ ∨ st1 = { st with p := m.index }⌝ := by
  intro Pre Post
  iintro ⟨#Hinv, #Hp, #Hlb, Hout⟩
  ihave Hout := cPost_true_cases _ _ _ $$ Hout
  icases Hout with (Hpost | ⟨Hpre, %he⟩)
  · iunfold Post at Hpost
    icases Hpost with ⟨Hst, Happ, Hrtm, Hbe, Hlh, Hu⟩
    imodintro
    iexists (⟨m.index, m.index, m.index, false⟩ : ApplyState)
    iframe Hst Happ Hrtm Hbe Hlh Hu
    ipureintro; exact Or.inl rfl
  iunfold Pre at Hpre
  icases Hpre with ⟨Hst, Happ, Hrtm, Hbe, Hlh, %hpre, -, Hu⟩
  have hskip : adminNext rq (kvAuth γr.kv A) = kvAuth γr.kv A := by rw [hold, ← hnew, he]
  imod writerAdminCr_skipOpt qo γ st γr γw E k0 γil A m hpre.1 hpre.2.1 hpre.2.2.1 hlen
    rq ht hd hdec hk ha hv hskip $$ Hinv Hp Hlb Hst with Hst
  imodintro
  iexists { st with p := m.index }
  iframe Hst Happ Hrtm Hbe Hlh Hu
  ipureintro; exact Or.inr rfl

end Perennial.EtcdGrove.etcd_dist.Skel

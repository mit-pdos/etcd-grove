module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterAdminReadyLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NormalAdminOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Results

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver.cindex

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.raft.v3.Assumptions]

/-- The installed hook and the auth session refer to the current
backend. An install can change the backend without changing the store. -/
theorem writerAdminOpsCrBootOpt [HasExt reflectExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (γil : GName) (qo : Option Qp) (W : WriterPr GF)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF) :
    NormalAdminOps (GF := GF) (hG := hG)
      (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo Tripc
      (crHookAt Tripc (qo.getD (1 : Qp).half)) := by
  have hD : apply.uberApplier.dispatch.callSpec (GF := GF) (hG := hG) :=
    apply.uberApplier.dispatch.wp_proofCallAt apply.errors.wp_Is txn.wp_ApplySecObserve
      apply.txn.wp_WarnOfExpensiveRequest apply.txn.wp_WarnOfFailedRequest apply.warnLend_law_holds
  refine ⟨srv_uber_kit_on, hD, ?_, ?_⟩
  · intro γ TM γr γw E k0 A m st ci b rt hlen rq ht hd hdec hk ha hv TMs TMh srv d hdB hf hpk hb
      Ew wn hw Ch x ua γa hM stl T hs hl hna hdet
    subst Ew
    let Ew := { E with win := wn }
    iintro ⟨#Hinv, #Hp, #Hlog, #Hlb, #Hbh, #Hhook, #Hpkg, #Hbase, #Haddr, #Hins, Hpre, Hwt, Hrt, Hkv⟩
    imod writerAdminCr_pre qo γ TM γr γw E γr.raft.raft.boot.length γil A m st ci b rt hlen
      rq ht hd hdec hk ha hv Tripc TMs TMh srv d hdB hf hpk hb W
      $$ [$Hinv $Hp $Hlog $Hlb $Hbh $Hhook $Hpre $Hwt $Hrt] with ⟨#Hnx, Hpre, Hinit⟩
    ihave ⟨Hkv, #Hpl⟩ := applyKV_hookRO Ew ua x d hdB $$ Hkv
    ihave #Hbh' := Hbh
    iunfold srvBeHooked at Hbh'
    icases Hbh' with ⟨%B, %bh, %lgh, %gx, %hbp, -, -, -, #Hlock, -⟩
    obtain ⟨hTie, -, -, hPk, -, -, -, -, -, -, hPr⟩ := hbp
    have hBd := srvBkTie_inj B d (hTie.symm.trans hdB)
    subst B
    ihave #Hbe : backend.isBackend d.γB d.P (mvcc.api.mvccW gx) (E.Pk d) d.be (E.PrB d) $$ []
    · rw [hPk, hPr]
      iapply srvHookLock_backend γ _ _ _ _ _ _ _ $$ Hlock
    ihave ⟨#Hget, #Hbatch⟩ := authReal.sessionAt_of_installPre stl γa T d E.RD
      (G := E.adminGate) _ _ _ E.f $$ [$Hins $Hbe $Hpl]
    ihave #Hforce := authReal.forceCommitAt_of_installPre stl γa T d E.RD
      (G := E.adminGate) _ _ _ $$ [$Hins $Hbe]
    iunfold authInstallPre at Hins
    icases Hins with ⟨-, -, #Hsteps, -⟩
    iunfold authStepsAny at Hsteps
    icases Hsteps with ⟨⟨%R, -, #Hauth⟩, -⟩
    ihave ⟨#Hcall, %p, %opts, %hopt, #Hu⟩ := srvUberBase_call hD
      (apply.authApplierV3.Apply.wp_proofLatest apply.wp_needAdminPermission) apply.applierV3backend.wp_Apply
      srv ua Ew Ch γa stl T hM (adminWC stl d.be γa (E.Pk d) E.f T (apply.bkWT d)) True $$ []
    · iframe Hpkg Haddr; rw [show srvUberBase srv ua Ew Ch = srvUberBase srv ua E Ch from rfl]; iexact Hbase
    iunfold apply.applyKV at Hkv
    icases Hkv with ⟨%p', %hp', Hown, Hkv, Hcmp⟩
    have hp := apply.mkOk_ptr_inj _ _ _ (hp'.symm.trans hopt.1)
    subst p'
    let Pre : IProp GF := iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead γw false ∗
      ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
      □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit γw)
    let Q : IProp GF := iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
    let Post : IProp GF := iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
    ihave ⟨-, Hr⟩ := admin_ready Ew Ch p stl opts hopt.2 d hdB R T γa hM γr.kv A m rq ht hd hdec hv
      ha hna hk hdet hs hl x.log Pre Q Post True $$ [$Hpkg $Hu $Hauth $Hget $Hbatch $Hforce $Hkv $Hpre $Hinit]
    imodintro
    iframe Hnx Hcall
    iexists p
    iframe Hown Hr Hcmp
    ipureintro; exact hopt.1
  · intro γ γr γw E _ A m st ci b rt hlen rq ht hd hdec hk ha hv sa sa' hold hnew
    exact writerAdminCr_postOpt qo γ γr γw E γr.raft.raft.boot.length γil A m st ci b rt
      hlen rq ht hd hdec hk ha hv Tripc sa sa' hold hnew

end Perennial.EtcdGrove.etcd_dist.Skel

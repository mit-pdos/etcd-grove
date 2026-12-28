/- The tracked LeaseRevoke at the installed server. The claim check and
the latest authorization verdict precede a live lease's physical close. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RevokeCallChainLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RevokeLessorLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnKVL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3Capped__PutCapOut
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3Capped__TxnCapOut
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedOn

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2500000

noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
  {Ch : apply.KChan GF}

/-- The dispatch and Apply methods share the same tracked precondition. -/
theorem apply_apply_revoke_latest :
    apply.Apply.kvSpecL (GF := GF) (hG := hG) true :=
  apply.Apply.wp_kvLAt true apply.wp_Apply

theorem apply_uber_revoke_latest [HasExt reflectExt] :
    apply.uberApplier.Apply.kvSpecL (GF := GF) (hG := hG) true :=
  apply.uberApplier.Apply.wp_proofKvLAt true apply.applierV3Capped.Put.wp_proofCapOut
    (apply.applierV3Capped.Txn.wp_proofCapOut apply.storage.BackendQuota.wp_Cost)
    (apply.uberApplier.dispatch.wp_proofKvLAt true apply.errors.wp_Is txn.wp_ApplySecObserve
      apply.txn.wp_WarnOfExpensiveRequest apply.txn.wp_WarnOfFailedRequest apply.warnLend_law_holds)

/-- Use the same checks as the ordinary auth applier. Only its delegated
revocation needs a callback that can update the tracked lease bucket. -/
theorem apply.applierKVL_revoke (E : apply.AEnv GF) (ci : apply.Chain) (inner : GoInterface)
    (p : Loc) (L : List auth.AuthState → IProp GF) (hLh : apply.lendsHeld E L) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.authIs E p inner ∗ apply.authIsL E p L ∗ apply.applierSpec E Ch ci inner ∗
      apply.revokeCall E Ch ci inner ⊢
    apply.applierKVL E Ch (.auth E.authOn ci) ci
      (interface.mkOk (go.GoType.PointerType authApplierV3.ty) #p) L true := by
  iintro ⟨#Hpkg, #Ha, #HaL, #Hin, #Hclose⟩
  have hLP := apply.checkLeasePuts.wp_proofLatest (GF := GF) (hG := hG)
    (apply.checkLeasePutsKeys.wp_proofLatest lease.Lease.Keys.wp_proof)
  have hPut := apply.checkPutAuth.wp_proofLatest hLP
  ihave #Hkv := apply.applierKVL_auth apply.authApplierV3.Range.wp_proofLatest
    apply.authApplierV3.DeleteRange.wp_proofLatest (apply.authApplierV3.Put.wp_proofLatest hPut)
    (apply.authApplierV3.Txn.wp_proofLatest (apply.CheckTxnAuth.wp_proofLatest (apply.checkTxnPermission.wp_proofLatest hPut)))
    (apply.authApplierV3.LeaseRevoke.wp_latest hLP) E ci inner p L hLh $$ [$Hpkg $Ha $HaL $Hin]
  iunfold apply.applierKVL at Hkv
  icases Hkv with ⟨%ai, %hai, #HP, #HD, #HR, #HT, -⟩
  have hai' := GoInterface.ok.inj hai
  subst ai
  iunfold apply.applierKVL
  iexists ⟨go.GoType.PointerType authApplierV3.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iframe HP HD HR HT
  iintro !> %r %rq %id %log %T %rs %Pre %Q %Post %info %hs !> %Φ ⟨Hpre, HL, Htt⟩ HΦ
  iapply (apply.authApplierV3.LeaseRevoke.wp_proofLatestAt true hLP
    E Ch ci inner p r rq id log T rs Pre Q Post info L hs hLh) $$ [Hpre HL Htt] HΦ
  simp only [↓reduceIte]
  iframe Hpkg Ha HaL Hclose Htt Hpre HL

/-- The read-only applier fields identify the exact quota and backend
objects under the auth store. The lessor in the options is the server's. -/
theorem apply.uberKVL_revoke [HasExt reflectExt] (E : apply.AEnv GF) (ua au : GoInterface) (li : GoInterfaceOk)
    (L : List auth.AuthState → IProp GF) (hLh : apply.lendsHeld E L) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberBaseAuth ua E Ch au (.ok li) ∗ apply.isAuthStoreL au E.RD E.authMode L ∗
      (⌜E.PrB = fun _ _ => iprop(True)⌝ ∨
        □ ∀ D,
        apply.revokeClause li E.γ E.Pk E.f E.BkTie E.RO (apply.revokeClose E) D) ⊢
    apply.uberKVL ua E Ch (.quota .backend) L true := by
  iintro ⟨#Hpkg, #Hbase, #Hst, #Hclose⟩
  iunfold apply.uberBaseAuth at Hbase
  icases Hbase with ⟨%p, %opts, %Hopts, #Hu⟩
  obtain ⟨Hua, Hau, Hle⟩ := Hopts
  subst Hau
  ihave #Hu' := Hu
  iunfold apply.uberIs at Hu'
  icases Hu' with ⟨-, #Hok, -, -, -, %base, #Hfb, -, #Hshape, #Hauth, -⟩
  iunfold apply.baseShape at Hshape
  icases Hshape with ⟨%pa, %pq, %pb, %Ha, #Hpa, -, #Hpb, #Hq⟩
  iunfold apply.baseAuth at Hauth
  icases Hauth with ⟨%pa', %inner, %Ha', #Hai, #HinW, #Has, -⟩
  have he := apply.mkOk_ptr_inj _ _ _ (Ha.symm.trans Ha')
  subst pa'
  ihave #Hai' := Hai
  iunfold apply.authIs at Hai'
  icases Hai' with ⟨#Hpa', -⟩
  icombine Hpa' Hpa gives %hinner
  subst inner
  subst base
  ihave #Hbk := apply.backendRevokeIs_of_opts E Ch pb opts li Hle $$ [$Hpb $Hok $Hclose]
  ihave #Hb := apply.revokeCall_backend E Ch pb $$ [$Hpkg $Hbk]
  ihave #Hqc := apply.revokeCall_quota E Ch .backend pq _ $$ [$Hpkg $Hq $Hb]
  ihave #Hin := apply.applierSpecW_at _ _ _ $$ HinW
  ihave #HaL : apply.authIsL E pa L $$ []
  · iunfold apply.authIsL
    iexists opts.AuthStore'
    iframe Has Hst
  iunfold apply.uberKVL
  iexists p, opts
  isplitr
  · ipureintro; exact Hua
  iframe Hu
  iexists _
  iframe Hfb
  unfold apply.baseChain
  iapply apply.applierKVL_revoke E (.quota .backend) _ pa L hLh $$ [$Hpkg $Hai $HaL $Hin $Hqc]

theorem srvUberOn_revoke_win [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (wn : Option lease.LWin)
    (γa : auth.AuthNames) (ua : GoInterface) (hM : E.authMode = .on γa)
    (hmode : E.lm = .revocable) (γc : auth.AuthBkNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvUberBase s ua E Ch ∗ srvLeaseSite s E ⊢
    ∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl ∗
      apply.uberKVC ua { E with win := wn } Ch (.quota .backend) (auth.latestResC stl (.on γa) γc) true := by
  iintro ⟨#Hpkg, #Hb, #Hsite⟩
  have he : srvUberBase s ua E Ch = srvUberBase s ua { E with win := wn } Ch := rfl
  isimp only [he] at Hb
  iunfold srvUberBase at Hb
  icases Hb with ⟨%au, %le, #Hauf, #Hlef, #Hub, -, %stl, %Hau, -, #HL, -⟩
  subst Hau
  iunfold srvLeaseSite at Hsite
  icases Hsite with ⟨%d, %al, %ast, %lp, %cl, %u, %hsite, -, #Hl, #Hinv, -, -, #Hreg⟩
  obtain ⟨htie, hlp, secured, hro, -⟩ := hsite
  icombine Hlef Hl gives %hle
  subst le
  ihave #Hreg := Hreg $$ %(by rw [hmode]; decide)
  have hreg : srvRevokeReg E d = srvRevokeReg { E with win := wn } d := rfl
  isimp only [hreg] at Hreg
  ihave #Hclose := apply.revokeClauseClose_of_real secured { E with win := wn } d al ast lp cl
    (u := u) htie hlp hro $$ [$Hpkg $Hinv $Hreg]
  have hL : authStoreLatestM (GF := GF) E.authMode (auth.authIface stl) E.RD stl =
      iprop(□ ∀ γc : auth.AuthBkNames, apply.isAuthStoreL (auth.authIface stl) E.RD E.authMode
        (auth.latestResC stl (.on γa) γc)) := by
    rw [hM]; rfl
  isimp only at HL
  rw [hL]
  ihave #HLc := HL $$ %γc
  iexists stl
  iframe Hauf
  iapply apply.uberKVC_ofAt true apply_uber_revoke_latest
  isplitr
  · iPkgInit
  iapply apply.uberKVL_revoke { E with win := wn } ua (auth.authIface stl)
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty, #lp⟩ _
    (by rw [← hM]; exact apply.lendsHeld_latestResC { E with win := wn } stl γc)
  isplitr
  · iPkgInit
  iframe Hub HLc Hclose

end Perennial.EtcdGrove

#print axioms Perennial.EtcdGrove.srvUberOn_revoke_win
#print axioms Perennial.EtcdGrove.apply_apply_revoke_latest

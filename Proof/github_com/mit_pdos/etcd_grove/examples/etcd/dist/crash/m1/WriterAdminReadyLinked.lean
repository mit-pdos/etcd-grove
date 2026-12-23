module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterRoleAddCallLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterAdminCallLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposeOn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterAdminProvider
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthTie
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSessionAtLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminInstalled
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminReady

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.raft.v3.Assumptions]

/-- All outcomes of the selected method, including a store-level error,
agree with the committed prefix. The permission check precedes this step. -/
theorem admin_final (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hv : uint.Z γk.c0 < uint.Z m.index)
    (ha : adminDispatchKind (apply.dispatchKind rq) = true)
    (hdet : authDet rq (kvAuth γk A))
    (hok : auth.adminOk (kvAuth γk A) (some (auth.authInfoM (apply.principalOf rq))))
    (hs : List auth.AuthState) (hl : hs.getLast? = some (kvAuth γk A))
    (ad : apply.AdminReq) (had : apply.adminReqOf rq = some ad)
    (x : auth.AuthState) (o : auth.Outcome) (hx : hs.getLast? = some x) (ho : ad.capRel x o) :
    outState x o = kvAuth γk (A ++ [m]) := by
  rw [hl] at hx
  cases hx
  rw [srvAuthAtLog_snoc_adm γk A m rq ht hd hdec hv ha]
  exact (adminNext_of_det _ _ _ hdet (capRel_outState rq ad _ o had hok ho)).symm

/-- Frame resources unused by a particular method, such as the token
provider for a RoleAdd. -/
theorem adminCall_frame (E : apply.AEnv GF) (a : GoInterface)
    (W F : IProp GF) (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (G : Prop) (sel : Option apply.AdminReq) (need : Bool) (γa : auth.AuthNames)
    (hs : List auth.AuthState) (log : mvcc.Log) (Pre Post : IProp GF) :
    apply.adminCall E .backend a W Own G sel need γa hs log Pre Post ⊢
      apply.adminCall E .backend a iprop(W ∗ F) Own G sel need γa hs log Pre Post := by
  unfold apply.adminCall
  iintro ⟨%ai, %hai, Hcall⟩
  iexists ai
  isplitr
  · ipureintro; exact hai
  iintro %ar %r %info %hok %Φ ⟨Hr, Ho, Hrc, Hw, ⟨HW, HF⟩, Htt, Hchain, Hex⟩ HΦ
  iapply Hcall $$ %ar %r %info %hok %Φ [$Hr $Ho $Hrc $Hw $HW $Htt $Hchain $Hex]
  inext
  iintro %resp %err ⟨Htt, He, HW, Hro, Hres⟩
  iapply HΦ
  iframe Htt He HW HF Hro Hres

/-- The apply thread lends its backend field and write token for one
method. The caller retains its share of the current backend name. -/
theorem adminCall_borrow (E : apply.AEnv GF) (pb store bel : Loc) (γa : auth.AuthNames)
    (T : auth.AuthBkNames) (Pk Wb : IProp GF) (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (G : Prop) (sel : Option apply.AdminReq) (need : Bool) (hs : List auth.AuthState)
    (log : mvcc.Log) (Pre Post : IProp GF) :
    let a := interface.mkOk (go.GoType.PointerType applierV3backend.ty) #pb
    authGetUserAt bel (.on γa) (auth.authWTok T) ∗
      (∀ be : go_etcd_io.etcd.server.v3.auth.AuthBackend, beOn bel be -∗
        ∀ ad : apply.AdminReq, ⌜sel = some ad⌝ -∗ apply.adminCall E .backend a
          iprop(((auth.aF go!"be" store ↦{DFrac.own (1 : Qp).half} be ∗
            auth.authGetUserOk be (.on γa) (auth.authWTok T)) ∗ auth.authWTok T) ∗ auth.tpAdmin store (.on γa))
          Own G (some ad) need γa hs log Pre Post) ⊢
      apply.adminCall E .backend a (adminWC store bel γa Pk E.f T Wb)
        Own G sel need γa hs log Pre Post := by
  intro a
  iintro ⟨#Hget, Hcall⟩
  iunfold apply.adminCall
  iexists (interface.mk (go.GoType.PointerType applierV3backend.ty) #pb)
  isplitr
  · ipureintro; rfl
  iintro %ar %r %info %hok %Φ ⟨Hr, Ho, Hrc, Hw, HW, Htt, Hchain, Hex⟩ HΦ
  iunfold adminWC at HW
  icases HW with ⟨HW, Hcur⟩
  iunfold adminW at HW
  icases HW with ⟨⟨%be, ⟨Hbe, HT⟩, #Hon⟩, Htp⟩
  ihave #Hgu := getUser_of_beOn bel (.on γa) (auth.authWTok T) be $$ [$Hget $Hon]
  ihave Hcall := Hcall $$ %be Hon %ar %hok.2.2.2.2.2.1
  iunfold apply.adminCall at Hcall
  icases Hcall with ⟨%ai, %hai, Hcall⟩
  change GoInterface.ok _ = GoInterface.ok ai at hai
  cases hai
  iapply Hcall $$ %ar %r %info %(⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, rfl, hok.2.2.2.2.2.2⟩) %Φ [$Hr $Ho $Hrc $Hw $Hbe $Hgu $HT $Htp $Htt $Hchain $Hex]
  inext
  iintro %resp %err ⟨Htt, He, ⟨⟨⟨Hbe, -⟩, HT⟩, Htp⟩, Hro, Hres⟩
  iapply HΦ
  iframe Htt He Hro Hres
  iunfold adminWC
  iframe Hcur
  iunfold adminW
  iframe Htp
  iexists be
  iframe Hbe HT Hon

/-- Prepare one authorized call, or restore the original resources on
permission failure. No method assumes the decision in advance. -/
theorem admin_ready [HasExt reflectExt] [HasExt idIssueExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (d : mvcc.KBReal) (hdB : E.BkTie = srvBkTie d)
    (R : IProp GF) (T : auth.AuthBkNames) (γa : auth.AuthNames) (hM : E.authMode = .on γa)
    (γk : KVNames) (A : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hv : uint.Z γk.c0 < uint.Z m.index)
    (ha : adminDispatchKind (apply.dispatchKind rq) = true)
    (hna : apply.needAdminPermission rq = true) (hk : apply.adminKindOk rq) (hdet : authDet rq (kvAuth γk A))
    (hs : List auth.AuthState) (hl : hs.getLast? = some (kvAuth γk A))
    (log : mvcc.Log) (Pre Q Post : IProp GF) (AG : Prop) :
    let W := adminWC store d.be γa (E.Pk d) E.f T (apply.bkWT d)
    let Own := fun γa' h => iprop(auth.authOwnFu (GF := GF) γa' h ∗ auth.tieRes store (.on γa) h)
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberIs E Ch p opts ∗ auth.authInv store R (.on γa) ∗
      authGetUserAt d.be (.on γa) (auth.authWTok T) ∗
      (□ ∀ be, beOn d.be be -∗ authReal.batchSessionAt be (.on γa) (E.Pk d) E.f
        (auth.authWTok T) (apply.bkWT d) (E.PrB d) (apply.bkRd d)) ∗
      (□ ∀ be, beOn d.be be -∗ auth.forceCommitAt be (auth.authWTok T) (apply.bkWT d)) ∗
      apply.kvOwn E log ∗ Pre ∗
      (∀ B, E.BkTie B -∗ E.BkTie B ∗ apply.bkWT B ∗ apply.bkRT B ∗
        mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
        authReal.sessionClose (E.Pk B) Q Post (E.PrB B) (kvAuth γk (A ++ [m]))) ⊢
      apply.bkWTFor E ∗ apply.adminReady E p rq true log Pre Post W γa hs Own AG := by
  intro W Own
  let S := iprop(auth.authInv store R (.on γa) ∗ authGetUserAt d.be (.on γa) (auth.authWTok T) ∗
      (□ ∀ be, beOn d.be be -∗ authReal.batchSessionAt be (.on γa) (E.Pk d) E.f
        (auth.authWTok T) (apply.bkWT d) (E.PrB d) (apply.bkRd d)) ∗
      (□ ∀ be, beOn d.be be -∗ auth.forceCommitAt be (auth.authWTok T) (apply.bkWT d)) ∗
      mvcc.api.hookRun (E.Pk d) E.f Pre Q (apply.bkRd d) ∗
      authReal.sessionClose (E.Pk d) Q Post (E.PrB d) (kvAuth γk (A ++ [m])))
  have hbackend : apply.adminPassL E.authMode hs rq → ∀ pb : Loc,
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendIs E Ch pb ∗ structFieldRef applierV3backend go!"options" pb ↦□ opts ∗
      S ∗ Pre ∗ apply.kvOwn E log ⊢
        apply.adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #pb)
          W Own AG (apply.adminReqOf rq) (apply.needAdminPermission rq) γa hs log Pre Post := by
    intro hpass pb
    have hp := hpass hna
    rw [hM] at hp
    iintro ⟨#Hpkg, #Hbackend, #Hopts, HS, Hpre, Hkv⟩
    iunfold S at HS
    icases HS with ⟨#Hinv, #Hgu, #Hbatch, #Hfc, Hrun, Hclose⟩
    iapply adminCall_borrow E pb store d.be γa T (E.Pk d) (apply.bkWT d) Own AG
      (apply.adminReqOf rq) (apply.needAdminPermission rq) hs log Pre Post
    isplitr
    · iexact Hgu
    iintro %be #Hon %ad %had
    have hfinal := admin_final γk A m rq ht hd hdec hv ha hdet (hp _ hl) hs hl ad had
    ihave Hbatch := Hbatch $$ %be Hon
    ihave Hforce := Hfc $$ %be Hon
    ihave #Hconv : iprop(□ (apply.bkWTFor E -∗ apply.bkWT d)) $$ []
    · iintro !> Hw
      iapply apply.bkWTFor_tie E d hdB $$ Hw
    cases ad with
    | authenticate n pre =>
      rw [adminReqOf_authn rq n pre had] at ha
      contradiction
    | userAdd name nob =>
      iapply adminCall_frame E _ _ (auth.tpAdmin store (.on γa)) Own AG _ _ _ _ _ _ _
      iapply apply.applierV3backend.UserAdd.wp_proofWriterAdminCall E Ch pb store opts hstore R (auth.authWTok T) (apply.bkWT d)
        be d γa hs name nob _ hfinal log Pre Q Post AG (apply.needAdminPermission rq)
      iframe Hpkg Hbackend Hopts Hinv Hkv Hbatch Hpre Hrun Hclose Hconv
    | roleAdd name =>
      iapply adminCall_frame E _ _ (auth.tpAdmin store (.on γa)) Own AG _ _ _ _ _ _ _
      iapply writerRoleAdd_adminCall E Ch pb store opts hstore R (auth.authWTok T) (apply.bkWT d)
        be d γa hs name _ (fun x hx => hfinal x _ hx rfl) log Pre Q Post AG (apply.needAdminPermission rq)
      iframe Hpkg Hbackend Hopts Hinv Hkv Hbatch Hpre Hrun Hclose Hconv
    | userGrantRole u role =>
      iapply adminCall_frame E _ _ (auth.tpAdmin store (.on γa)) Own AG _ _ _ _ _ _ _
      iapply apply.applierV3backend.UserGrantRole.wp_proofWriterAdminCall E Ch pb store opts hstore R (auth.authWTok T) (apply.bkWT d)
        be d γa hs u role _ hfinal log Pre Q Post AG (apply.needAdminPermission rq)
      iframe Hpkg Hbackend Hopts Hinv Hkv Hbatch Hpre Hrun Hclose Hconv
    | roleGrantPermission name w =>
      iapply adminCall_frame E _ _ (auth.tpAdmin store (.on γa)) Own AG _ _ _ _ _ _ _
      iapply apply.applierV3backend.RoleGrantPermission.wp_proofWriterAdminCall E Ch pb store opts hstore R (auth.authWTok T) (apply.bkWT d)
        be d γa hs name w _ hfinal log Pre Q Post AG (apply.needAdminPermission rq)
      iframe Hpkg Hbackend Hopts Hinv Hkv Hbatch Hpre Hrun Hclose Hconv
    | authEnable =>
      iapply apply.applierV3backend.AuthEnable.wp_proofWriterAdminCall E Ch pb store opts hstore R (auth.authWTok T) (apply.bkWT d)
        be d γa hs _ hfinal log Pre Q Post AG (apply.needAdminPermission rq)
      iframe Hpkg Hbackend Hopts Hinv Hkv Hbatch Hpre Hrun Hclose Hconv Hforce
    | authDisable =>
      iapply apply.applierV3backend.AuthDisable.wp_proofWriterAdminCall E Ch pb store opts hstore R (auth.authWTok T) (apply.bkWT d)
        be d γa hs _ hfinal log Pre Q Post AG (apply.needAdminPermission rq)
      iframe Hpkg Hbackend Hopts Hinv Hkv Hbatch Hpre Hrun Hclose Hconv Hforce
    | userDelete name =>
      iapply apply.applierV3backend.UserDelete.wp_proofWriterAdminCall E Ch pb store opts hstore R (auth.authWTok T) (apply.bkWT d)
        be d γa hs name _ hfinal log Pre Q Post AG (apply.needAdminPermission rq)
      iframe Hpkg Hbackend Hopts Hinv Hkv Hbatch Hpre Hrun Hclose Hconv
    | userChangePassword name pw hpw =>
      iapply apply.applierV3backend.UserChangePassword.wp_proofWriterAdminCall E Ch pb store opts hstore R (auth.authWTok T) (apply.bkWT d)
        be d γa hs name pw hpw _ hfinal log Pre Q Post AG (apply.needAdminPermission rq)
      iframe Hpkg Hbackend Hopts Hinv Hkv Hbatch Hpre Hrun Hclose Hconv
    | userRevokeRole name role =>
      iapply adminCall_frame E _ _ (auth.tpAdmin store (.on γa)) Own AG _ _ _ _ _ _ _
      iapply apply.applierV3backend.UserRevokeRole.wp_proofWriterAdminCall E Ch pb store opts hstore R (auth.authWTok T) (apply.bkWT d)
        be d γa hs name role _ hfinal log Pre Q Post AG (apply.needAdminPermission rq)
      iframe Hpkg Hbackend Hopts Hinv Hkv Hbatch Hpre Hrun Hclose Hconv
    | roleDelete role =>
      iapply adminCall_frame E _ _ (auth.tpAdmin store (.on γa)) Own AG _ _ _ _ _ _ _
      iapply apply.applierV3backend.RoleDelete.wp_proofWriterAdminCall E Ch pb store opts hstore R (auth.authWTok T) (apply.bkWT d)
        be d γa hs role _ hfinal log Pre Q Post AG (apply.needAdminPermission rq)
      iframe Hpkg Hbackend Hopts Hinv Hkv Hbatch Hpre Hrun Hclose Hconv
    | roleRevokePermission role key rangeEnd =>
      iapply adminCall_frame E _ _ (auth.tpAdmin store (.on γa)) Own AG _ _ _ _ _ _ _
      iapply apply.applierV3backend.RoleRevokePermission.wp_proofWriterAdminCall E Ch pb store opts hstore R (auth.authWTok T) (apply.bkWT d)
        be d γa hs role key rangeEnd _ hfinal log Pre Q Post AG (apply.needAdminPermission rq)
      iframe Hpkg Hbackend Hopts Hinv Hkv Hbatch Hpre Hrun Hclose Hconv
    | _ => exact absurd (apply.adminReqOf_isStep rq hk _ had) id
  iintro ⟨#Hpkg, #Hu, #Hinv, #Hget, #Hbatch, #Hfc, Hkv, Hpre, Hinit⟩
  ihave Htie : E.BkTie d $$ []
  · rw [hdB]; iunfold srvBkTie; ipureintro; rfl
  ihave ⟨Htie, Hwt, Hrt, Hrun, Hclose⟩ := Hinit $$ %d Htie
  ihave ⟨-, Hrt⟩ := apply.bkRTOf_intro E d $$ [$Htie $Hrt]
  isplitl [Hwt]
  · iapply apply.bkWTFor_intro E d hdB $$ Hwt
  iapply apply.adminReady_backend E Ch p opts rq log Pre Post W γa hs Own AG S (apply.adminReqOf_isStep rq hk) hbackend
  iframe Hpkg Hu Hpre Hkv Hrt
  iunfold S
  iframe Hinv Hget Hbatch Hfc Hrun Hclose

end Perennial.EtcdGrove.etcd_dist.Skel

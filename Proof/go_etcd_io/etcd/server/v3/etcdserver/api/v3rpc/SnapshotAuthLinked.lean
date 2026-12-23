/- Connect the generated stream adapter through the maintenance authorization
check. A denied request returns a gRPC error without starting a transfer. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotDispatchLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.TogRPCErrorPlain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

abbrev v3rpc.AuthAdmin.isPermitted.specStream : Prop :=
  ∀ (aa s : Loc) (E : apply.AEnv GF) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (au : Bool)
    (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.authAdminIs aa s E ∗ □ auth.authPubLbM E.authMode n ∗ srvCtxWeak ctx cd ∗
      context.libCtxOk ctx ∗
      □ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗
      □ (⌜au = false⌝ → ∀ i : Nat, auth.enabledVerdictFrom E.authMode i true ={⊤}=∗ False) ∗ E.RD }}
    (App (Val (aa @!! go.GoType.PointerType v3rpc.AuthAdmin.ty @!! go!"isPermitted"))
      (Val #(GoInterface.ok ctx)))
  {{ (err : GoInterface), RET #err; E.RD ∗ adminOutC s E.authMode n tok err }}

abbrev v3rpc.authMaintenanceServer.isPermitted.specStream : Prop :=
  ∀ (p ms aa s : Loc) (E : apply.AEnv GF) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (au : Bool) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.amsIs p ms aa ∗ v3rpc.authAdminIs aa s E ∗ □ auth.authPubLbM E.authMode n ∗
      srvCtxWeak ctx cd ∗ context.libCtxOk ctx ∗
      □ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗
      □ (⌜au = false⌝ → ∀ i : Nat, auth.enabledVerdictFrom E.authMode i true ={⊤}=∗ False) ∗ E.RD }}
    (App (Val (p @!! go.GoType.PointerType v3rpc.authMaintenanceServer.ty @!! go!"isPermitted"))
      (Val #(GoInterface.ok ctx)))
  {{ (err : GoInterface), RET #err; E.RD ∗ adminOutC s E.authMode n tok err }}

theorem v3rpc.AuthAdmin.isPermitted.wp_proofStream
    (hAI : EtcdServer.AuthInfoFromCtx.spec (GF := GF) (hG := hG))
    (hAS : EtcdServer.AuthStore.spec (GF := GF) (hG := hG)) :
    v3rpc.AuthAdmin.isPermitted.specStream (GF := GF) (hG := hG) := by
  intro aa s E ctx cd tok au n
  wp_start as ⟨#Haa, #Hlb, #Hctx, #Hlib, #HtokA, #Hdis, HRD⟩
  ihave #HtokC := auth.tokGate_of_au au E.authMode (GoInterface.ok ctx) tok $$ [$HtokA $Hdis]
  iunfold v3rpc.authAdminIs at Haa
  icases Haa with ⟨%Hann0, #Hag, #Hau⟩
  ihave #Hnil := srvAdminNilOk_of_srvAuthAt s E $$ Hau
  iunfold srvAuthAt at Hau
  icases Hau with ⟨%st, %cca, #Has, #Hreq, #Hreqb, #Hcca, #Hast⟩
  iunfold srvAdminNilOk at Hnil
  icases Hnil with ⟨%st2, #Has2, #Hnil⟩
  icombine Has Has2 gives %Heq
  subst Heq
  iunfold apply.isAuthStore at Hast
  icases Hast with ⟨%ai, %Hai, -, -, -, #HAdm, -⟩
  iunfold adminNilOk at Hnil
  icases Hnil with ⟨%ai2, %Hai2, #HAdmNil⟩
  have Hai2' : ai = ai2 := GoInterface.ok.inj (Hai.symm.trans Hai2)
  subst Hai2'
  subst Hai
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  (try wp_auto)
  ihave #HdaAI := auth.ctxDoneAny_of_srvCtxWeak _ _ $$ Hctx
  wp_apply (hAI s (GoInterface.ok ai) E.RD E.authMode cca ctx n tok)
    $$ [$HRD] as %a %err ⟨HRD, Ha, #Herr0, #Hb, -, #Hz, #Hne, -⟩
  · iframe #
  ihave #Herr := authApplyErrIs_apply _ $$ Herr0
  (try wp_auto)
  rcases err with ei | _
  · (try wp_auto)
    iapply HΦ
    iframe HRD
    iunfold adminOutC
    isplitr
    · iunfold adminOutB
      iframe #
      iintro %h; cases h
    · iintro %hne
      rcases (Bool.eq_false_or_eq_true E.authMode.isOn).symm with hon | hon
      · iapply (adminWhy_off s E.authMode n _ _ hon)
      · iapply (adminWhy_of_reqSide s E.authMode n _ _)
        iunfold reqSideWhy
        ihave ⟨#Hit, #Hen', #Htk⟩ := Hne $$ %hon %hne
        iframe Hen'
        iright
        iframe Hit Htk
  · (try wp_auto)
    wp_apply (hAS s (GoInterface.ok ai))
    · iframe #
    (try wp_auto)
    iunfold authInfoOpt at Ha
    rcases (Bool.eq_false_or_eq_true E.authMode.isOn).symm with hon | hon
    · -- auth off: the store's contract; no reason to give
      icases Ha with (%Han | ⟨%user, %rev, -, #Hau⟩)
      · subst Han
        (try wp_auto)
        wp_apply HAdmNil $$ [$HRD] as %err2 ⟨HRD, #Herr2, %Hoff, #Hv⟩
        (try wp_auto)
        iapply HΦ
        iframe HRD
        iunfold adminOutC
        isplitr
        · iunfold adminOutB
          iframe #
          iintro %h
          subst h
          iexists none
          isplitl
          · iapply (adminRes_of_adminVerdict _ _) $$ Hv
          iintro !> -; iunfold principalBound; itrivial
        · iintro %_; iapply (adminWhy_off s E.authMode n _ _ hon)
      · ihave #Hap := authInfoIs_pointsto a user rev $$ Hau
        ihave #Hpb := principalBound_of_ctxBoundOrTLS_gate s E.authMode tok a user rev $$ [$Hb $Hau]
        iunfold authInfoIs at Hau
        icases Hau with ⟨%Hann, -, -⟩
        (try wp_auto)
        wp_apply HAdm $$ [$Hap $HRD] as %err2 ⟨-, HRD, #Herr2, %Hoff, #Hv⟩
        (try wp_auto)
        iapply HΦ
        iframe HRD
        iunfold adminOutC
        isplitr
        · iunfold adminOutB
          iframe #
          iintro %h
          subst h
          iexists (some _)
          isplitl
          · iapply (adminRes_of_adminVerdict _ _) $$ Hv
          iexact Hpb
        · iintro %_; iapply (adminWhy_off s E.authMode n _ _ hon)
    · -- auth on: the bound request side's admin check at the lower bound
      ihave #HreqB : isReqAuthBound (GoInterface.ok ai) E.RD E.authMode $$ []
      · iapply Hreqb; ipureintro; exact hon
      ihave #HAdmLb := isReqAuthBound_adminLb (GoInterface.ok ai) E.RD E.authMode ai rfl $$ HreqB
      ihave #Hz' := Hz $$ %hon
      icases Ha with (%Han | ⟨%user, %rev, -, #Hau⟩)
      · subst Han
        (try wp_auto)
        ihave #HAdmN := HAdmLb $$ %n %null %(none : Option go_etcd_io.etcd.server.v3.auth.AuthInfo)
          %(DfracOwn 1)
        wp_apply HAdmN $$ [$HRD] as %err2 ⟨HRD, -, #Herr2, #Hv⟩
        · iframe #; iunfold auth.authInfoAt; ipureintro; rfl
        ihave #Herr2' := authApplyErrIs_apply _ $$ Herr2
        (try wp_auto)
        iapply HΦ
        iframe HRD
        iunfold adminOutC
        isplitr
        · iunfold adminOutB
          iframe #
          iintro %h
          subst h
          iexists none
          isplitl
          · iapply (adminRes_of_verdictFromO _ _ _) $$ Hv
          iintro !> -; iunfold principalBound; itrivial
        · iintro %hne
          iapply (adminWhy_none s E.authMode n _ _ hne) $$ [] Hv
          iapply Hz'; exact ⟨rfl, rfl⟩
      · ihave #Hap := authInfoIs_pointsto a user rev $$ Hau
        ihave #Hpb := principalBound_of_ctxBoundOrTLS_gate s E.authMode tok a user rev $$ [$Hb $Hau]
        ihave #Hpb' := Hpb $$ %hon
        iunfold authInfoIs at Hau
        icases Hau with ⟨%Hann, -, -⟩
        (try wp_auto)
        ihave #HAdmS := HAdmLb $$ %n %a %(some ({ Username' := user, Revision' := rev } :
            go_etcd_io.etcd.server.v3.auth.AuthInfo)) %DfracDiscarded
        wp_apply HAdmS $$ [$HRD] as %err2 ⟨HRD, -, #Herr2, #Hv⟩
        · iframe #; iunfold auth.authInfoAt; iexact Hap
        ihave #Herr2' := authApplyErrIs_apply _ $$ Herr2
        (try wp_auto)
        iapply HΦ
        iframe HRD
        iunfold adminOutC
        isplitr
        · iunfold adminOutB
          iframe #
          iintro %h
          subst h
          iexists (some _)
          isplitl
          · iapply (adminRes_of_verdictFromO _ _ _) $$ Hv
          iexact Hpb
        · iintro %hne
          iapply (adminWhy_some s E.authMode n _ _ _ hne) $$ Hpb' Hv

theorem v3rpc.authMaintenanceServer.isPermitted.wp_proofStream
    (hP : v3rpc.AuthAdmin.isPermitted.specStream (GF := GF) (hG := hG)) :
    v3rpc.authMaintenanceServer.isPermitted.specStream (GF := GF) (hG := hG) := by
  intro p ms aa s E ctx cd tok au n
  wp_start as ⟨#Hams, #Haa, #Hlb, #Hctx, #Hlib, #HtokA, #Hdis, HRD⟩
  iunfold v3rpc.amsIs at Hams
  icases Hams with ⟨%Hpn, #Hms, #Haaf⟩
  (try wp_auto)
  wp_apply (hP aa s E ctx cd tok au n) $$ [$HRD] as %err ⟨HRD, #Hout⟩
  · iframe #
  (try wp_auto)
  iapply HΦ
  iframe HRD Hout

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]

theorem v3rpc.AuthAdmin.wp_isPermittedWeak :
    v3rpc.AuthAdmin.isPermitted.specStream (GF := GF) (hG := hG) :=
  v3rpc.AuthAdmin.isPermitted.wp_proofStream EtcdServer.wp_AuthInfoFromCtx EtcdServer.wp_AuthStore

theorem v3rpc.authMaintenanceServer.wp_isPermittedWeak :
    v3rpc.authMaintenanceServer.isPermitted.specStream (GF := GF) (hG := hG) :=
  v3rpc.authMaintenanceServer.isPermitted.wp_proofStream v3rpc.AuthAdmin.wp_isPermittedWeak

open backend.SnapshotPipe
open go_etcd_io.etcd.cache.v3 (srvErrOk)


theorem v3rpc.authMaintenanceServer.Snapshot.wp_proofStream
    (p ms aa s : Loc) (E : apply.AEnv GF) (n : Nat)
    (S pay : IProp GF) (accept : backend.Data → Nat → Prop) (digest : List w8 → List w8) (Final : StreamNames → IProp GF)
    (sg : StreamNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (st : GoInterface) (r : Loc) (md : GrpcMd) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
       v3rpc.amsIs p ms aa ∗ v3rpc.authAdminIs aa s E ∗ □ auth.authPubLbM E.authMode n ∗
       service ⟨go.GoType.PointerType v3rpc.maintenanceServer.ty, #ms⟩ S pay accept digest Final ∗
       □ (S -∗ E.RD ∗ (E.RD -∗ S)) ∗ S ∗ pay ∗ metadata.ctxInMD ci md ∗
       srvStreamIs st sg pbSnapshotRequestT.toStreamMsg pbSnapshotResponseT.toStreamMsg
         (fun _ _ => pay) (delivery sg accept digest) ci cd ∗
       srvSendTok (Rep := pbSnapshotResponseT.toStreamMsg) sg [] }}
      (App (App (Val (p @!! go.GoType.PointerType v3rpc.authMaintenanceServer.ty @!! go!"Snapshot"))
        (Val #r)) (Val #st))
    {{ (err : GoInterface), RET #err; srvErrOk err ∗ S ∗ ((⌜err ≠ GoInterface.nil⌝ ∗ failed sg err) ∨
      (⌜err = GoInterface.nil⌝ ∗ Final sg)) }} := by
  wp_start as ⟨#Hams, #Haa, #Hlb, Hservice, #Hborrow, HS, Hpay, #Hmd, #Hstream, Htok⟩
  ihave #Hams' := Hams
  iunfold v3rpc.amsIs at Hams'
  icases Hams' with ⟨-, #Hms, -⟩
  ihave #Hstream' := Hstream
  iunfold srvStreamIs at Hstream'
  icases Hstream' with ⟨%si, %hst, -, -, #Hctx, #Hweak, #Hlib, -⟩
  subst st
  try wp_auto
  wp_apply Hctx
  try wp_auto
  ihave ⟨Hrd, Hret⟩ := Hborrow $$ HS
  wp_apply v3rpc.authMaintenanceServer.wp_isPermittedWeak p ms aa s E ci cd (auth.mdTokenOf md) true n $$ [Hrd] as %err ⟨Hrd, #HoutC⟩
  · iframe # Hrd
    isplitr
    · iintro !> -
      iapply auth.ctxToken_of_ctxInMD ci md $$ Hmd
    iintro !> %h
    contradiction
  ihave HS := Hret $$ Hrd
  ihave #Hout := adminOut_of_C _ _ _ _ _ $$ HoutC
  iunfold adminOut at Hout
  icases Hout with ⟨#Herr, -⟩
  try wp_auto
  cases err with
  | ok ei =>
    try wp_auto
    wp_apply v3rpc.togRPCError_plain v3rpc.wp_togRPCError _ $$ [] as %e ⟨%hne, #He⟩
    · iframe #
      iapply v3rpc.srvErrIs_applyErrIs (GoInterface.ok ei) (by simp) $$ Herr
    try wp_auto
    iapply HΦ
    iframe He HS
    ileft; iframe %hne
    unfold failed
    ileft; iexact Htok
  | nil =>
    try wp_auto
    iunfold service at Hservice
    ispecialize Hservice $$ %sg %ci %cd %(GoInterface.ok si) %r %md
    wp_apply Hservice $$ [$HS $Hpay $Hmd $Hstream $Htok] as %e ⟨He, HS, Hfin⟩
    try wp_auto
    iapply HΦ
    iframe He HS Hfin

theorem backend.SnapshotPipe.auth_snapshot_service
    (p ms aa s : Loc) (E : apply.AEnv GF) (n : Nat)
    (S pay : IProp GF) (accept : backend.Data → Nat → Prop) (digest : List w8 → List w8) (Final : StreamNames → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.amsIs p ms aa ∗ v3rpc.authAdminIs aa s E ∗ □ auth.authPubLbM E.authMode n ∗
        service ⟨go.GoType.PointerType v3rpc.maintenanceServer.ty, #ms⟩ S pay accept digest Final ∗
        □ (S -∗ E.RD ∗ (E.RD -∗ S)) ⊢
      service ⟨go.GoType.PointerType v3rpc.authMaintenanceServer.ty, #p⟩ S pay accept digest Final := by
  unfold service
  iintro ⟨#Hpkg, #Hams, #Haa, #Hlb, #Hsvc, #Hborrow⟩
  iintro !> %sg %ci %cd %st %r %md !> %Φ ⟨HS, Hpay, Hmd, #Hstream, Htok⟩ HΦ
  iapply (v3rpc.authMaintenanceServer.Snapshot.wp_proofStream p ms aa s E n S pay accept digest Final
    sg ci cd st r md) $$ [HS Hpay Hmd Htok] HΦ
  iunfold service
  iframe Hpkg Hams Haa Hlb Hsvc Hborrow HS Hpay Hmd Hstream Htok

theorem backend.SnapshotPipe.authMaintenanceServer_is_maintenance :
    go.typeSetContains (go.GoType.PointerType v3rpc.authMaintenanceServer.ty)
      etcdserverpb.MaintenanceServer.ty = true := by go_type_set

end Perennial.EtcdGrove

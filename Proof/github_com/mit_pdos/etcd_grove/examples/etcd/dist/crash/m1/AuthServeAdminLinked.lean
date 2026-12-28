/- Authenticated handlers use the member's current auth store. The
Authenticate response and the disabled-auth error both publish facts at
the stable client view before returning. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServeKVLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnAdminV
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnQueryV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthQueryLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnAuthn
public import Proof.go_etcd_io.etcd.client.v3.AuthnServedOn
@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section served
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]


open go_etcd_io.etcd.api.v3 authon
set_option maxHeartbeats 2200000


variable [HasExt netExt] [go_etcd_io.etcd.client.v3.Assumptions]


open client

theorem enabled_live (γa γ : auth.AuthNames) (k : KVNames) (b : Bool) :
    readBridge γa γ k ∗ auth.enabledVerdict (.on γa) b ⊢ |={⊤}=> auth.enabledVerdict (.on γ) b := by
  unfold readBridge auth.enabledVerdict
  iintro ⟨⟨-, #Ht, -⟩, %i, %st, H, %he⟩
  imod Ht $$ %i %st H with H
  imodintro; iexists i, st; iframe H; ipureintro; exact he

theorem password_live (γa γ : auth.AuthNames) (k : KVNames) (u : GoString) (rev : w64) :
    readBridge (GF := GF) γa γ k ∗ passwordOkV γa u rev ⊢ |={⊤}=> passwordOkV γ u rev := by
  unfold passwordOkV
  iintro ⟨#Hb, Hv, %v, ⟨%i, %j, %l, Ha, Hu, Hr, %h⟩, %hr⟩
  imod enabled_live γa γ k true $$ [Hv] with Hv
  · iframe Hb Hv
  iunfold readBridge at Hb
  icases Hb with ⟨-, #Ht, -⟩
  imod Ht $$ %i %v.atAuth Ha with Ha
  imod Ht $$ %j %v.atUsers Hu with Hu
  imod Ht $$ %l %v.atRoles Hr with Hr
  imodintro; iframe Hv
  iexists v; isplitl [Ha Hu Hr]
  · iexists i, j, l; iframe Ha Hu Hr; ipureintro; exact h
  ipureintro; exact hr

theorem authnRun_live (Γ : DistView) (mid : w64) (γa : auth.AuthNames) (s : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (hM : E.authMode = .on γa) (hkr : kvCongr γr.kv Γ.kv) (hhr : γr.kv.hist = Γ.kv.hist)
    (hrr : γr.raft.raft.log = Γ.kv.rlog) (mh : val) (srv : GoInterface) (ics : List GoFunc) :
    (R1Upd γa Γ.cl ∗ readBridge γa (Γ.au mid) Γ.kv ∗ isServerReadM true s E γr) ∗
      grpcRunOkMd mh srv ics (client.etcdAuthenticateSpecPMd γa γr) ⊢
      grpcRunOkMd (Req := pbAuthenticateRequestU) (Rep := pbAuthenticateResponse)
        mh srv ics (etcdAuthenticateSpecV Γ mid) := by
  refine grpcRunOkMd_reply _ _ _ _ _ _ true ?_
  intro md m Φ Ψe
  simp only [↓reduceIte]
  iintro ⟨⟨#HR, #Hb, #Hrd⟩, H⟩
  imodintro
  change Iris.ProofMode.Entails' _ (client.etcdAuthenticateSpecWPMd (GF := GF) γa γr md m (fun t => iprop(|={⊤}=> Φ t)) (fun d => iprop(|={⊤}=> Ψe d)))
  iunfold client.etcdAuthenticateSpecWPMd
  iunfold etcdAuthenticateSpecV at H
  icases H with ⟨%L₀, #HL0, #He, H⟩
  -- the login's floor is at the member's own auth names; `loginFreshV` names only the requested log
  have hF : isServerReadM (GF := GF) true s E γr ∗ monoListLbOwn Γ.kv.rlog L₀ ⊢
      iprop(|={⊤}=> ∃ c : w64, committedAtLeast γr c ∗
        □ (∀ (u : GoString) (pw : GoString), loginFloorAt (.on γa) γr c u pw ={⊤}=∗ loginFreshV Γ L₀ u pw)) :=
    loginFresh_bound (memberView Γ γa) mid s E γr L₀ hM hkr hhr hrr
  imod hF $$ [] with ⟨%c, #Hc, #Hfresh⟩
  · iframe Hrd HL0
  imodintro
  iexists c
  iframe Hc
  isplitr
  · iintro !> %d %hn Hver
    by_cases h : d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc
    · ihave ⟨Hv, Hl⟩ := Hver $$ %h
      imod Hfresh $$ Hl with Hl
      imod enabled_live γa (Γ.au mid) Γ.kv false $$ [Hv] with Hv
      · iframe Hb Hv
      imodintro; iapply He $$ %d %hn; iintro -; iframe Hv Hl
    imodintro; iapply He $$ %d %hn; iintro %hd; contradiction
  iintro %t Hi ⟨%rev, Hpw⟩ %hp Hl
  imod Hfresh $$ Hl with Hl
  iunfold R1Upd at HR
  imod HR $$ %⊤ %t %m.1 %CoPset.subseteq_top Hi %hp with Htok
  ihave Hp := (passwordOkV_iff γa m.1 rev).1 $$ Hpw
  imod password_live γa (Γ.au mid) Γ.kv m.1 rev $$ [Hp] with Hp
  · iframe Hb Hp
  imodintro
  iapply H $$ %t Htok [Hp] Hl
  iexists rev; iexact Hp

/-- **The Auth runs, given the member's Authenticate conversion** (#98 srvd-on2, 2026-12-19): `authAdminRuns_of_server`'s
proof with its bridge (`R1Upd` and `readBridge`) abstracted to a persistent `P` converting the Authenticate run
(`hN`); the no-crash member (`ServeOnNCLinked.lean`) has it from `R1Upd` alone. -/
theorem authAdminRuns_of_conv [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (pa s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (mid : w64) (il im iu : GoFunc)
    (ast : GoInterfaceOk) (γa : auth.AuthNames) (hγa : E.authMode = .on γa)
    (HL : srvLevels (GF := GF))
    (Γ : DistView) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) (P : IProp GF) [Persistent P]
    (hN : ∀ (mh : val) (srv : GoInterface) (ics : List GoFunc),
      P ∗ grpcRunOkMd mh srv ics (client.etcdAuthenticateSpecPMd γa γr) ⊢
        grpcRunOkMd (Req := pbAuthenticateRequestU) (Rep := pbAuthenticateResponse)
          mh srv ics (etcdAuthenticateSpecV Γ mid)) :
    P ∗ memberAdmV (srvTLSId s) ρ (memberView Γ γa) mid ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM true s E ρ ∗ isServerReadM true s E γr ∗ srvAuthLb s E ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.authServerIs pa s ∗
        structFieldRef EtcdServer go!"authStore" s ↦□ GoInterface.ok ast ∗ bcryptCostOk ast ∗
        authnStoreOk E.authMode (GoInterface.ok ast) E.RD ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      □ authAdminRuns Γ mid pa [il, im, iu] := by
  iintro ⟨#HP, #Hadmin, #Pv, #Ps, #Hsrv, #Hsrd, #Hlb, #HNR, #Has, #Hast, #Hcost, #Hauthn,
    #Hil, #Him, #Hiu, #Hb, #Hrpl⟩
  have hon : E.authOn = true := by unfold apply.AEnv.authOn; rw [hγa]; rfl
  ihave %hau := isServerReqM_au true s E ρ $$ Hsrv
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hics : srvInterceptorsOk (GF := GF) v3rpc.learnerReqOk [il, im, iu] (etcdIcRs s) $$ []
  · unfold etcdIcRs srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk srvInterceptorsOk
    iframe #
  -- the Auth methods, at their slot (`authSlot` and the interceptors'), then at the KV's
  ihave #Hu := v3rpc.etcd_userAddHandlerOk pa s E ρ ast $$ []
  · iframe #
  ihave #Hg := v3rpc.etcd_userGrantRoleHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #Hra := v3rpc.etcd_roleAddHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #Hrp := v3rpc.etcd_roleGrantPermissionHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #He := v3rpc.etcd_authEnableHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #Hn := etcd_authenticateHandlerOkMdP pa s E ρ γr γa hγa ast $$ []
  · iframe #
  -- #101 item 6: the six further admin methods
  ihave #HxAuthDisable := v3rpc.etcd_authDisableHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #HxAuthDisable := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ HxAuthDisable
  ihave #HxUserDelete := v3rpc.etcd_userDeleteHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #HxUserDelete := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ HxUserDelete
  ihave #HxUserRevokeRole := v3rpc.etcd_userRevokeRoleHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #HxUserRevokeRole := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ HxUserRevokeRole
  ihave #HxRoleRevokePermission := v3rpc.etcd_roleRevokePermissionHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #HxRoleRevokePermission := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ HxRoleRevokePermission
  ihave #HxRoleDelete := v3rpc.etcd_roleDeleteHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #HxRoleDelete := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ HxRoleDelete
  ihave #HxUserChangePassword := v3rpc.etcd_userChangePasswordHandlerOk pa s E ρ ast $$ []
  · iframe #
  ihave #HxUserChangePassword := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ HxUserChangePassword
  -- #102 item 5: the five auth queries
  ihave #HxUserGet := v3rpc.etcd_userGetHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #HxUserGet := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ HxUserGet
  ihave #HxUserList := v3rpc.etcd_userListHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #HxUserList := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ HxUserList
  ihave #HxRoleGet := v3rpc.etcd_roleGetHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #HxRoleGet := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ HxRoleGet
  ihave #HxRoleList := v3rpc.etcd_roleListHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #HxRoleList := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ HxRoleList
  ihave #HxAuthStatus := v3rpc.etcd_authStatusHandlerOk pa s E ρ $$ []
  · iframe #
  ihave #HxAuthStatus := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ HxAuthStatus
  ihave #Hu := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ Hu
  ihave #Hg := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ Hg
  ihave #Hra := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ Hra
  ihave #Hrp := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ Hrp
  ihave #He := v3rpc.grpcHandlerOwnOkMd_frame _ _ iprop([∗list] R ∈ etcdIcRs s, R) _ $$ He
  ihave #Hn := grpcHandlerOwnOkMd_slot _ (authnSlot s E γr)
    iprop(iprop(srvLeadTimeReader s ∗ srvReadReader s γr ∗ E.RD) ∗ [∗list] R ∈ etcdIcRs s, R)
    (levelTok 0) _ (authnSlot_lent s E γr).1 (authnSlot_lent s E γr).2 $$ Hn
  ihave #Hmu := v3rpc.etcd_userAddMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [Hu Ppb Hics]
  · iframe #
  ihave #Hmg := v3rpc.etcd_userGrantRoleMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [Hg Ppb Hics]
  · iframe #
  ihave #Hmra := v3rpc.etcd_roleAddMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [Hra Ppb Hics]
  · iframe #
  ihave #Hmrp := v3rpc.etcd_roleGrantPermissionMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$
    [Hrp Ppb Hics]
  · iframe #
  ihave #Hme := v3rpc.etcd_authEnableMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [He Ppb Hics]
  · iframe #
  ihave #HmAuthDisable := v3rpc.etcd_authDisableMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [HxAuthDisable Ppb Hics]
  · iframe #
  ihave #HmUserDelete := v3rpc.etcd_userDeleteMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [HxUserDelete Ppb Hics]
  · iframe #
  ihave #HmUserRevokeRole := v3rpc.etcd_userRevokeRoleMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [HxUserRevokeRole Ppb Hics]
  · iframe #
  ihave #HmRoleRevokePermission := v3rpc.etcd_roleRevokePermissionMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [HxRoleRevokePermission Ppb Hics]
  · iframe #
  ihave #HmRoleDelete := v3rpc.etcd_roleDeleteMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [HxRoleDelete Ppb Hics]
  · iframe #
  ihave #HmUserChangePassword := v3rpc.etcd_userChangePasswordMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [HxUserChangePassword Ppb Hics]
  · iframe #
  ihave #HmUserGet := v3rpc.etcd_userGetMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [HxUserGet Ppb Hics]
  · iframe #
  ihave #HmUserList := v3rpc.etcd_userListMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [HxUserList Ppb Hics]
  · iframe #
  ihave #HmRoleGet := v3rpc.etcd_roleGetMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [HxRoleGet Ppb Hics]
  · iframe #
  ihave #HmRoleList := v3rpc.etcd_roleListMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [HxRoleList Ppb Hics]
  · iframe #
  ihave #HmAuthStatus := v3rpc.etcd_authStatusMethodOk pa _ _ [il, im, iu] (etcdIcRs s) $$ [HxAuthStatus Ppb Hics]
  · iframe #
  ihave #Hmn := etcd_authenticateMethodOk pa _
    iprop(srvLeadTimeReader s ∗ srvReadReader s γr ∗ E.RD) [il, im, iu] (etcdIcRs s)
    $$ [Hn Ppb Hics]
  · iframe #
  have hs1 := (etcdGrpcSlot_auth (GF := GF) s E γr).1
  have hs2 := (etcdGrpcSlot_auth (GF := GF) s E γr).2
  ihave #Hmu' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ Hmu
  ihave #Hmg' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ Hmg
  ihave #Hmra' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ Hmra
  ihave #Hmrp' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ Hmrp
  ihave #Hme' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ Hme
  ihave #HmAuthDisable' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ HmAuthDisable
  ihave #HmUserDelete' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ HmUserDelete
  ihave #HmUserRevokeRole' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ HmUserRevokeRole
  ihave #HmRoleRevokePermission' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ HmRoleRevokePermission
  ihave #HmRoleDelete' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ HmRoleDelete
  ihave #HmUserChangePassword' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ HmUserChangePassword
  ihave #HmUserGet' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ HmUserGet
  ihave #HmUserList' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ HmUserList
  ihave #HmRoleGet' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ HmRoleGet
  ihave #HmRoleList' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ HmRoleList
  ihave #HmAuthStatus' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hs1 hs2 $$ HmAuthStatus
  have hn1 := (etcdGrpcSlot_authn (GF := GF) s E γr).1
  have hn2 := (etcdGrpcSlot_authn (GF := GF) s E γr).2
  ihave #Hmn' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hn1 hn2 $$ Hmn
  let T : IProp GF := srvTLSId s
  imodintro
  iunfold authAdminRuns
  isplitr
  · ihave Hn := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe Hmn' Hb Hrpl
    iapply hN
    iframe HP Hn
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe Hmu' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthUserAddRequestU) (Rep := pbAuthUserAddResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdUserAddSpec T E ρ) (etcdUserAddSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdUserAddSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe Hmg' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthUserGrantRoleRequestU) (Rep := pbAuthUserGrantRoleResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdUserGrantRoleSpec T E ρ) (etcdUserGrantRoleSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdUserGrantRoleSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe Hmra' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthRoleAddRequestU) (Rep := pbAuthRoleAddResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdRoleAddSpec T E ρ) (etcdRoleAddSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdRoleAddSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe Hmrp' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthRoleGrantPermissionRequestU) (Rep := pbAuthRoleGrantPermissionResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdRoleGrantPermissionSpec T E ρ) (etcdRoleGrantPermissionSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdRoleGrantPermissionSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe Hme' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthEnableRequestU) (Rep := pbAuthEnableResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdAuthEnableSpec T E ρ) (etcdAuthEnableSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdAuthEnableSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe HmAuthDisable' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthDisableRequest) (Rep := pbAuthDisableResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdAuthDisableSpec T E ρ) (etcdAuthDisableSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdAuthDisableSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe HmUserDelete' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthUserDeleteRequest) (Rep := pbAuthUserDeleteResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdUserDeleteSpec T E ρ) (etcdUserDeleteSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdUserDeleteSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe HmUserRevokeRole' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthUserRevokeRoleRequest) (Rep := pbAuthUserRevokeRoleResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdUserRevokeRoleSpec T E ρ) (etcdUserRevokeRoleSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdUserRevokeRoleSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe HmRoleRevokePermission' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthRoleRevokePermissionRequest) (Rep := pbAuthRoleRevokePermissionResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdRoleRevokePermissionSpec T E ρ) (etcdRoleRevokePermissionSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdRoleRevokePermissionSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe HmRoleDelete' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthRoleDeleteRequest) (Rep := pbAuthRoleDeleteResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdRoleDeleteSpec T E ρ) (etcdRoleDeleteSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdRoleDeleteSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe HmUserChangePassword' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthUserChangePasswordRequest) (Rep := pbAuthUserChangePasswordResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdUserChangePasswordSpec T E ρ) (etcdUserChangePasswordSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdUserChangePasswordSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe HmUserGet' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthUserGetRequest) (Rep := pbAuthUserGetResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdAuthQuerySpecW authQUserGet T E ρ) (etcdAuthQuerySpecV authQUserGet Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdAuthQuerySpecV_M authQUserGet T E ρ (memberView Γ γa) mid hγa hk hr md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe HmUserList' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthUserListRequest) (Rep := pbAuthUserListResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdAuthQuerySpecW authQUserList T E ρ) (etcdAuthQuerySpecV authQUserList Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdAuthQuerySpecV_M authQUserList T E ρ (memberView Γ γa) mid hγa hk hr md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe HmRoleGet' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthRoleGetRequest) (Rep := pbAuthRoleGetResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdAuthQuerySpecW authQRoleGet T E ρ) (etcdAuthQuerySpecV authQRoleGet Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdAuthQuerySpecV_M authQRoleGet T E ρ (memberView Γ γa) mid hγa hk hr md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe HmRoleList' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthRoleListRequest) (Rep := pbAuthRoleListResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdAuthQuerySpecW authQRoleList T E ρ) (etcdAuthQuerySpecV authQRoleList Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdAuthQuerySpecV_M authQRoleList T E ρ (memberView Γ γa) mid hγa hk hr md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
  · iframe HmAuthStatus' Hb Hrpl
  iapply (grpcRunOkMd_reply (Req := pbAuthStatusRequest) (Rep := pbAuthStatusResponse) _ _ _
    (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdAuthQuerySpecW authQAuthStatus T E ρ) (etcdAuthQuerySpecV authQAuthStatus Γ) false
    (by
      intro md o Φ Ψ
      refine .trans (etcdAuthQuerySpecV_M authQAuthStatus T E ρ (memberView Γ γa) mid hγa hk hr md o Φ Ψ) ?_
      iintro H; imodintro; iExactEq H; rfl))
  iframe Hadmin Hrun

theorem authAdminRuns_of_server [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (pa s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (mid : w64) (il im iu : GoFunc)
    (ast : GoInterfaceOk) (γa : auth.AuthNames) (hγa : E.authMode = .on γa)
    (HL : srvLevels (GF := GF))
    (Γ : DistView) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0)
    (hkr : kvCongr γr.kv Γ.kv) (hhr : γr.kv.hist = Γ.kv.hist) (hrr : γr.raft.raft.log = Γ.kv.rlog) :
    R1Upd γa Γ.cl ∗ readBridge γa (Γ.au mid) Γ.kv ∗ memberAdmV (srvTLSId s) ρ (memberView Γ γa) mid ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM true s E ρ ∗ isServerReadM true s E γr ∗ srvAuthLb s E ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.authServerIs pa s ∗
        structFieldRef EtcdServer go!"authStore" s ↦□ GoInterface.ok ast ∗ bcryptCostOk ast ∗
        authnStoreOk E.authMode (GoInterface.ok ast) E.RD ∗
        srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      □ authAdminRuns Γ mid pa [il, im, iu] := by
  iintro ⟨#HR, #Hbridge, #Hrest⟩
  iapply (authAdminRuns_of_conv pa s E ρ γr mid il im iu ast γa hγa HL Γ hk hh hr hc
    iprop(R1Upd γa Γ.cl ∗ readBridge γa (Γ.au mid) Γ.kv ∗ isServerReadM true s E γr)
    (fun mh srv ics => authnRun_live Γ mid γa s E γr hγa hkr hhr hrr mh srv ics))
  isplitr
  · icases Hrest with ⟨-, -, -, -, #Hrd, -⟩
    iframe HR Hbridge Hrd
  iexact Hrest

end served
end etcd_dist
end EtcdGrove
end Perennial

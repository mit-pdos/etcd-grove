/- Authenticated handlers use the member's current auth store. The
Authenticate response and the disabled-auth error both publish facts at
the stable client view before returning. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServeKVLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnAdminV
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

theorem grpcRunOkMd_reply {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (P : IProp GF) [Persistent P] (S S' : GrpcSpecMd Req Rep)
    (err : Bool)
    (h : ∀ md m Φ Ψe, P ∗ S' md m Φ Ψe ⊢ |={⊤}=> S md m (fun x => iprop(|={⊤}=> Φ x))
      (if err then fun d => iprop(|={⊤}=> Ψe d) else Ψe)) :
    P ∗ grpcRunOkMd mh srv ics S ⊢ grpcRunOkMd mh srv ics S' := by
  iintro ⟨#HP, #Hm⟩
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, H⟩
  imod h md m Φ Ψe $$ [H] with H
  · iframe HP H
  iapply wp_ncfupd_post _ _ rfl
  iapply Hm $$ %m %(fun x => iprop(|={⊤}=> Φ x))
    %(if err then fun d => iprop(|={⊤}=> Ψe d) else Ψe) %ci %cd %dec %ui
    [HT Hlc Hctx Hrc Hd Hch H]
  · iframe HT Hlc Hctx Hrc Hd Hch
    iunfold grpcSpecAt; iexists md; iframe Hmd H
  inext
  iintro %resp %e ⟨HT, Hout, He, #Hse⟩ Hnc
  ihave He : iprop(|={⊤}=> handlerErrOut Ψe e) $$ [He]
  · cases err <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · imodintro; iexact He
    iunfold handlerErrOut
    iunfold handlerErrOut at He
    icases He with ⟨%d, Hd, H⟩
    by_cases he : e ≠ GoInterface.nil ∧ d ∈ handlerDescs
    · imod H $$ %he with H
      imodintro; iexists d; iframe Hd; iintro -; iexact H
    imodintro; iexists d; iframe Hd; iintro %h; contradiction
  imod He with He
  by_cases he : e = GoInterface.nil
  · icases Hout $$ %he with ⟨%l, %m', %hresp, Hsend, HΦ⟩
    imod HΦ with HΦ
    imodintro; iframe Hnc
    iapply HΨ; iframe HT He Hse
    iintro -
    iexists l, m'; iframe Hsend HΦ; ipureintro; exact hresp
  imodintro; iframe Hnc
  iapply HΨ; iframe HT He Hse
  iintro %h; contradiction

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

theorem authnRun_live (Γ : DistView) (mid : w64) (γa : auth.AuthNames) (T : IProp GF)
    (mh : val) (srv : GoInterface) (ics : List GoFunc) :
    (memberWV T (memberView Γ γa) mid ∗ readBridge γa (Γ.au mid) Γ.kv) ∗
      grpcRunOkMd mh srv ics (client.etcdAuthenticateSpecPMd γa) ⊢
      grpcRunOkMd (Req := pbAuthenticateRequest) (Rep := pbAuthenticateResponse)
        mh srv ics (etcdAuthenticateSpecV Γ mid) := by
  refine grpcRunOkMd_reply _ _ _ _ _ _ true ?_
  intro md m Φ Ψe
  simp only [↓reduceIte]
  iintro ⟨⟨#Hw, #Hb⟩, H⟩
  imodintro
  change Iris.ProofMode.Entails' _ (etcdAuthenticateSpecWLMd (GF := GF) ((memberView Γ γa).au mid) md m (fun t => iprop(|={⊤}=> Φ t)) (fun d => iprop(|={⊤}=> Ψe d)))
  iapply (etcdAuthenticateSpecV_M T (memberView Γ γa) mid md m
    (fun t => iprop(|={⊤}=> Φ t)) (fun d => iprop(|={⊤}=> Ψe d)))
  iframe Hw
  iunfold etcdAuthenticateSpecV at H
  icases H with ⟨#He, H⟩
  iunfold etcdAuthenticateSpecV
  simp only [memberView]
  isplitr
  · iintro !> %d Hver
    by_cases h : d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc
    · ihave Hv := Hver $$ %h
      imod enabled_live γa (Γ.au mid) Γ.kv false $$ [Hv] with Hv
      · iframe Hb Hv
      imodintro; iapply He; iintro -; iexact Hv
    imodintro; iapply He; iintro %hd; contradiction
  iintro %t Htok ⟨%rev, Hp⟩
  imod password_live γa (Γ.au mid) Γ.kv m.1 rev $$ [Hp] with Hp
  · iframe Hb Hp
  imodintro
  iapply H $$ %t Htok [Hp]
  iexists rev; iexact Hp

theorem authAdminRuns_of_server [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (pa s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (mid : w64) (il im iu : GoFunc)
    (ast : GoInterfaceOk) (γa : auth.AuthNames) (hγa : E.authMode = .on γa)
    (HL : srvLevels (GF := GF))
    (Γ : DistView) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    readBridge γa (Γ.au mid) Γ.kv ∗ memberAdmV (srvTLSId s) ρ (memberView Γ γa) mid ∗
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
  iintro ⟨#Hbridge, #Hadmin, #Pv, #Ps, #Hsrv, #Hsrd, #Hlb, #HNR, #Has, #Hast, #Hcost, #Hauthn,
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
  have hn1 := (etcdGrpcSlot_authn (GF := GF) s E γr).1
  have hn2 := (etcdGrpcSlot_authn (GF := GF) s E γr).2
  ihave #Hmn' := grpcMethodOkMd_slot _ _ _ _ (etcdGrpcSlot s E γr) _ _ hn1 hn2 $$ Hmn
  let T : IProp GF := srvTLSId s
  ihave #Hw : memberWV T (memberView Γ γa) mid $$ []
  · iunfold memberAdmV at Hadmin
    icases Hadmin with ⟨#HT, #HR, -⟩
    iunfold memberWV
    iframe HT HR
  imodintro
  iunfold authAdminRuns
  isplitr
  · ihave Hn := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe Hmn' Hb Hrpl
    iapply (authnRun_live Γ mid γa T _ _ _)
    iframe Hw Hbridge Hn
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe Hmu' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthUserAddRequest) (Rep := pbAuthUserAddResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdUserAddSpec T E ρ) (etcdUserAddSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdUserAddSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe Hmg' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthUserGrantRoleRequest) (Rep := pbAuthUserGrantRoleResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdUserGrantRoleSpec T E ρ) (etcdUserGrantRoleSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdUserGrantRoleSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe Hmra' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthRoleAddRequest) (Rep := pbAuthRoleAddResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdRoleAddSpec T E ρ) (etcdRoleAddSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdRoleAddSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  isplitr
  · ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
    · iframe Hmrp' Hb Hrpl
    iapply (grpcRunOkMd_reply (Req := pbAuthRoleGrantPermissionRequest) (Rep := pbAuthRoleGrantPermissionResponse) _ _ _
      (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdRoleGrantPermissionSpec T E ρ) (etcdRoleGrantPermissionSpecV Γ) false
      (by
        intro md o Φ Ψ
        refine .trans (etcdRoleGrantPermissionSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
        iintro H; imodintro; iExactEq H; rfl))
    iframe Hadmin Hrun
  ihave Hrun := etcd_runOk_of_slot _ _ _ s E γr _ HL $$ []
  · iframe Hme' Hb Hrpl
  iapply (grpcRunOkMd_reply (Req := pbAuthEnableRequest) (Rep := pbAuthEnableResponse) _ _ _
    (memberAdmV T ρ (memberView Γ γa) mid) (v3rpc.etcdAuthEnableSpec T E ρ) (etcdAuthEnableSpecV Γ) false
    (by
      intro md o Φ Ψ
      refine .trans (etcdAuthEnableSpecV_M T E ρ (memberView Γ γa) mid hγa hk hh hr hc md o Φ Ψ) ?_
      iintro H; imodintro; iExactEq H; rfl))
  iframe Hadmin Hrun

end served
end etcd_dist
end EtcdGrove
end Perennial

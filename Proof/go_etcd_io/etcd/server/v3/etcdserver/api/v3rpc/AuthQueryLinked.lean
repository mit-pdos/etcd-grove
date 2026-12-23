/-
**The Auth service's five queries, as etcd runs them** (#102 item 5): each handler meets `etcdAuthQuerySpecW`
(`authQueryHandlerOk` over the linked `AuthServer.<M>`, `EtcdServer.<M>` and `raftRequest`), and each generated
`_Auth_<M>_Handler` on it is what grpc calls (`grpcMethodOkMd`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ReqSizeGrpc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthQueryService
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3 v3rpc

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-! The decoded requests, as `EtcdServer`'s queries take them. -/

theorem authUserGetRecv_ro (r : Loc) (x : AuthUserGetReqC) :
    authUserGetReqRoC (GF := GF) r x ∗ ⌜authUserGetReqSize x < grpcMsgMax⌝ ⊢
      ∃ c, authUserGetReqRoC r c ∗ ⌜c.name = x.name ∧ authUserGetReqSize c < reqSizeMax⌝ := by
  iintro ⟨#H, %h⟩; iexists x; iframe H; ipureintro; exact ⟨rfl, v3rpc.reqSize_of_grpc h⟩

theorem authUserListRecv_ro (r : Loc) (x : AuthUserListReqC) :
    authUserListReqRoC (GF := GF) r x ∗ ⌜authUserListReqSize x < grpcMsgMax⌝ ⊢
      ∃ c, authUserListReqRoC r c ∗ ⌜authUserListReqSize c < reqSizeMax⌝ := by
  iintro ⟨#H, %h⟩; iexists x; iframe H; ipureintro; exact v3rpc.reqSize_of_grpc h

theorem authRoleGetRecv_ro (r : Loc) (x : AuthRoleGetReqC) :
    authRoleGetReqRoC (GF := GF) r x ∗ ⌜authRoleGetReqSize x < grpcMsgMax⌝ ⊢
      ∃ c, authRoleGetReqRoC r c ∗ ⌜c.role = x.role ∧ authRoleGetReqSize c < reqSizeMax⌝ := by
  iintro ⟨#H, %h⟩; iexists x; iframe H; ipureintro; exact ⟨rfl, v3rpc.reqSize_of_grpc h⟩

theorem authRoleListRecv_ro (r : Loc) (x : AuthRoleListReqC) :
    authRoleListReqRoC (GF := GF) r x ∗ ⌜authRoleListReqSize x < grpcMsgMax⌝ ⊢
      ∃ c, authRoleListReqRoC r c ∗ ⌜authRoleListReqSize c < reqSizeMax⌝ := by
  iintro ⟨#H, %h⟩; iexists x; iframe H; ipureintro; exact v3rpc.reqSize_of_grpc h

theorem authStatusRecv_ro (r : Loc) (x : AuthStatusReqC) :
    authStatusReqRoC (GF := GF) r x ∗ ⌜authStatusReqSize x < grpcMsgMax⌝ ⊢
      ∃ c, authStatusReqRoC r c ∗ ⌜authStatusReqSize c < reqSizeMax⌝ := by
  iintro ⟨#H, %h⟩; iexists x; iframe H; ipureintro; exact v3rpc.reqSize_of_grpc h

/-- **etcd's `UserGet`, as the service runs it** (#102 item 5). -/
theorem etcd_userGetHandlerOk [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (Req := pbAuthUserGetRequest) (Rep := pbAuthUserGetResponse)
        (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserGet")
        (authSlot s E) (etcdAuthQuerySpecW authQUserGet (srvTLSId s) E ρ) := by
  refine authQueryHandlerOk (Req := pbAuthUserGetRequest) (Rep := pbAuthUserGetResponse) (hnk := by
    simp [kvRespTy, pbAuthUserGetResponse, etcdserverpb.AuthUserGetResponse.ty, etcdserverpb.RangeResponse.ty, etcdserverpb.PutResponse.ty,
      etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]) go!"UserGet" authQUserGet (fun x => irrUserGet x.name)
    (fun r x => iprop(∃ c, EtcdPb.authUserGetReqRoC r c ∗ ⌜c.name = x.name ∧ EtcdPb.authUserGetReqSize c < EtcdPb.reqSizeMax⌝))
    AuthServer.wp_UserGet ?_ server_raft_request ?_ (fun _ => rfl) ?_ (fun _ => rfl) ?_ p s E ρ
  · intro s ctx r x P Q
    iintro %Φ ⟨#Ps, #Hr, HP, #Hra⟩ HΦ
    iapply (EtcdServer.wp_UserGet s ctx r x.name P Q) $$ [HP] HΦ
    iframe # HP
  · intro r x
    exact authUserGetRecv_ro r x
  · intro x
    refine ⟨rfl, ?_⟩
    simp [apply.needAdminPermission, apply.dispatchKind, irrUserGet, apply.irrEmpty]
  · intro l x a
    show apply.authQueryRespRo l _ a ⊢ ∃ c, authUserGetRespRoC l c ∗ _
    unfold apply.authQueryRespRo
    iintro ⟨%c, #Hc, %h⟩
    iexists c
    iframe Hc
    ipureintro; exact h

/-- **etcd's `UserGet`, as grpc runs it** (#102 item 5; as `etcd_roleAddMethodOk`). -/
theorem etcd_userGetMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthUserGetRequest pbAuthUserGetResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserGet")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_UserGet_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthUserGetRequest) -∗
      (pbAuthUserGetRequest (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthUserGetRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthUserGetRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserGetRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [kvReqTy, etcdserverpb.AuthUserGetRequest.ty, etcdserverpb.RangeRequest.ty,
        etcdserverpb.PutRequest.ty, etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_UserGet_Handler pbAuthUserGetRequest pbAuthUserGetResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `UserList`, as the service runs it** (#102 item 5). -/
theorem etcd_userListHandlerOk [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (Req := pbAuthUserListRequest) (Rep := pbAuthUserListResponse)
        (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserList")
        (authSlot s E) (etcdAuthQuerySpecW authQUserList (srvTLSId s) E ρ) := by
  refine authQueryHandlerOk (Req := pbAuthUserListRequest) (Rep := pbAuthUserListResponse) (hnk := by
    simp [kvRespTy, pbAuthUserListResponse, etcdserverpb.AuthUserListResponse.ty, etcdserverpb.RangeResponse.ty, etcdserverpb.PutResponse.ty,
      etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]) go!"UserList" authQUserList (fun _ => irrUserList)
    (fun r x => iprop(∃ c, EtcdPb.authUserListReqRoC r c ∗ ⌜EtcdPb.authUserListReqSize c < EtcdPb.reqSizeMax⌝))
    AuthServer.wp_UserList ?_ server_raft_request ?_ (fun _ => rfl) ?_ (fun _ => rfl) ?_ p s E ρ
  · intro s ctx r x P Q
    iintro %Φ ⟨#Ps, #Hr, HP, #Hra⟩ HΦ
    iapply (EtcdServer.wp_UserList s ctx r P Q) $$ [HP] HΦ
    iframe # HP
  · intro r x
    exact authUserListRecv_ro r x
  · intro x
    refine ⟨rfl, ?_⟩
    simp [apply.needAdminPermission, apply.dispatchKind, irrUserList, apply.irrEmpty]
  · intro l x a
    show apply.authQueryRespRo l _ a ⊢ ∃ c, authUserListRespRoC l c ∗ _
    unfold apply.authQueryRespRo
    iintro ⟨%c, #Hc, %h⟩
    iexists c
    iframe Hc
    ipureintro; exact h

/-- **etcd's `UserList`, as grpc runs it** (#102 item 5; as `etcd_roleAddMethodOk`). -/
theorem etcd_userListMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthUserListRequest pbAuthUserListResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"UserList")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_UserList_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthUserListRequest) -∗
      (pbAuthUserListRequest (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthUserListRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthUserListRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserListRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [kvReqTy, etcdserverpb.AuthUserListRequest.ty, etcdserverpb.RangeRequest.ty,
        etcdserverpb.PutRequest.ty, etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_UserList_Handler pbAuthUserListRequest pbAuthUserListResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `RoleGet`, as the service runs it** (#102 item 5). -/
theorem etcd_roleGetHandlerOk [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (Req := pbAuthRoleGetRequest) (Rep := pbAuthRoleGetResponse)
        (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleGet")
        (authSlot s E) (etcdAuthQuerySpecW authQRoleGet (srvTLSId s) E ρ) := by
  refine authQueryHandlerOk (Req := pbAuthRoleGetRequest) (Rep := pbAuthRoleGetResponse) (hnk := by
    simp [kvRespTy, pbAuthRoleGetResponse, etcdserverpb.AuthRoleGetResponse.ty, etcdserverpb.RangeResponse.ty, etcdserverpb.PutResponse.ty,
      etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]) go!"RoleGet" authQRoleGet (fun x => irrRoleGet x.role)
    (fun r x => iprop(∃ c, EtcdPb.authRoleGetReqRoC r c ∗ ⌜c.role = x.role ∧ EtcdPb.authRoleGetReqSize c < EtcdPb.reqSizeMax⌝))
    AuthServer.wp_RoleGet ?_ server_raft_request ?_ (fun _ => rfl) ?_ (fun _ => rfl) ?_ p s E ρ
  · intro s ctx r x P Q
    iintro %Φ ⟨#Ps, #Hr, HP, #Hra⟩ HΦ
    iapply (EtcdServer.wp_RoleGet s ctx r x.role P Q) $$ [HP] HΦ
    iframe # HP
  · intro r x
    exact authRoleGetRecv_ro r x
  · intro x
    refine ⟨rfl, ?_⟩
    simp [apply.needAdminPermission, apply.dispatchKind, irrRoleGet, apply.irrEmpty]
  · intro l x a
    show apply.authQueryRespRo l _ a ⊢ ∃ c, authRoleGetRespRoC l c ∗ _
    unfold apply.authQueryRespRo
    iintro ⟨%c, #Hc, %h⟩
    iexists c
    iframe Hc
    ipureintro; exact h

/-- **etcd's `RoleGet`, as grpc runs it** (#102 item 5; as `etcd_roleAddMethodOk`). -/
theorem etcd_roleGetMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthRoleGetRequest pbAuthRoleGetResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleGet")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_RoleGet_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthRoleGetRequest) -∗
      (pbAuthRoleGetRequest (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthRoleGetRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthRoleGetRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthRoleGetRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [kvReqTy, etcdserverpb.AuthRoleGetRequest.ty, etcdserverpb.RangeRequest.ty,
        etcdserverpb.PutRequest.ty, etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_RoleGet_Handler pbAuthRoleGetRequest pbAuthRoleGetResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `RoleList`, as the service runs it** (#102 item 5). -/
theorem etcd_roleListHandlerOk [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (Req := pbAuthRoleListRequest) (Rep := pbAuthRoleListResponse)
        (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleList")
        (authSlot s E) (etcdAuthQuerySpecW authQRoleList (srvTLSId s) E ρ) := by
  refine authQueryHandlerOk (Req := pbAuthRoleListRequest) (Rep := pbAuthRoleListResponse) (hnk := by
    simp [kvRespTy, pbAuthRoleListResponse, etcdserverpb.AuthRoleListResponse.ty, etcdserverpb.RangeResponse.ty, etcdserverpb.PutResponse.ty,
      etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]) go!"RoleList" authQRoleList (fun _ => irrRoleList)
    (fun r x => iprop(∃ c, EtcdPb.authRoleListReqRoC r c ∗ ⌜EtcdPb.authRoleListReqSize c < EtcdPb.reqSizeMax⌝))
    AuthServer.wp_RoleList ?_ server_raft_request ?_ (fun _ => rfl) ?_ (fun _ => rfl) ?_ p s E ρ
  · intro s ctx r x P Q
    iintro %Φ ⟨#Ps, #Hr, HP, #Hra⟩ HΦ
    iapply (EtcdServer.wp_RoleList s ctx r P Q) $$ [HP] HΦ
    iframe # HP
  · intro r x
    exact authRoleListRecv_ro r x
  · intro x
    refine ⟨rfl, ?_⟩
    simp [apply.needAdminPermission, apply.dispatchKind, irrRoleList, apply.irrEmpty]
  · intro l x a
    show apply.authQueryRespRo l _ a ⊢ ∃ c, authRoleListRespRoC l c ∗ _
    unfold apply.authQueryRespRo
    iintro ⟨%c, #Hc, %h⟩
    iexists c
    iframe Hc
    ipureintro; exact h

/-- **etcd's `RoleList`, as grpc runs it** (#102 item 5; as `etcd_roleAddMethodOk`). -/
theorem etcd_roleListMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthRoleListRequest pbAuthRoleListResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"RoleList")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_RoleList_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthRoleListRequest) -∗
      (pbAuthRoleListRequest (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthRoleListRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthRoleListRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthRoleListRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [kvReqTy, etcdserverpb.AuthRoleListRequest.ty, etcdserverpb.RangeRequest.ty,
        etcdserverpb.PutRequest.ty, etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_RoleList_Handler pbAuthRoleListRequest pbAuthRoleListResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `AuthStatus`, as the service runs it** (#102 item 5). -/
theorem etcd_authStatusHandlerOk [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.authServerIs p s ∗ isServerReqM true s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnOkMd (Req := pbAuthStatusRequest) (Rep := pbAuthStatusResponse)
        (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"AuthStatus")
        (authSlot s E) (etcdAuthQuerySpecW authQAuthStatus (srvTLSId s) E ρ) := by
  refine authQueryHandlerOk (Req := pbAuthStatusRequest) (Rep := pbAuthStatusResponse) (hnk := by
    simp [kvRespTy, pbAuthStatusResponse, etcdserverpb.AuthStatusResponse.ty, etcdserverpb.RangeResponse.ty, etcdserverpb.PutResponse.ty,
      etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]) go!"AuthStatus" authQAuthStatus (fun _ => irrAuthStatus)
    (fun r x => iprop(∃ c, EtcdPb.authStatusReqRoC r c ∗ ⌜EtcdPb.authStatusReqSize c < EtcdPb.reqSizeMax⌝))
    AuthServer.wp_AuthStatus ?_ server_raft_request ?_ (fun _ => rfl) ?_ (fun _ => rfl) ?_ p s E ρ
  · intro s ctx r x P Q
    iintro %Φ ⟨#Ps, #Hr, HP, #Hra⟩ HΦ
    iapply (EtcdServer.wp_AuthStatus s ctx r P Q) $$ [HP] HΦ
    iframe # HP
  · intro r x
    exact authStatusRecv_ro r x
  · intro x
    refine ⟨rfl, ?_⟩
    simp [apply.needAdminPermission, apply.dispatchKind, irrAuthStatus, apply.irrEmpty]
  · intro l x a
    show apply.authQueryRespRo l _ a ⊢ ∃ c, authStatusRespRoC l c ∗ _
    unfold apply.authQueryRespRo
    iintro ⟨%c, #Hc, %h⟩
    iexists c
    iframe Hc
    ipureintro; exact Prod.ext h.1 h.2

/-- **etcd's `AuthStatus`, as grpc runs it** (#102 item 5; as `etcd_roleAddMethodOk`). -/
theorem etcd_authStatusMethodOk (p : Loc) (Spec : GrpcSpecMd (GF := GF) pbAuthStatusRequest pbAuthStatusResponse)
    (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) :
    grpcHandlerOwnOkMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! go!"AuthStatus")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsOk v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodOkMd (@! etcdserverpb._Auth_AuthStatus_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #p)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthStatusRequest) -∗
      (pbAuthStatusRequest (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbAuthStatusRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbAuthStatusRequest (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthStatusRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [kvReqTy, etcdserverpb.AuthStatusRequest.ty, etcdserverpb.RangeRequest.ty,
        etcdserverpb.PutRequest.ty, etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.TxnRequest.ty]))
  iapply (v3rpc.etcdserverpb.wp__Auth_AuthStatus_Handler pbAuthStatusRequest pbAuthStatusResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty, #p⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl authServer_isAuthServer)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

end links

end v3rpc
end EtcdGrove
end Perennial

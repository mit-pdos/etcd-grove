/-
**Per-type instances: the Auth service's administration messages beyond `SetUp`'s at registered types**
(#101 item 6, 2026-12-21; the store laws as `examples/etcd/dist/MaintMsgSat.lean`'s, for `InvAuthAdmin.lean`'s
models over the protobuf instances). For each message type, the satisfiability of its model (`ReqSat` for a
request: the store establishes the instance's frozen view, or for `UserChangePassword` its owned object, from
the sender's literal; `RepSat` for a reply: the store of a frozen reply, its optional header materialized),
`wireLen_ok` for a request, and its registration.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthAdmin
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth
public import Proof.google_golang_org.grpc.InvGrpcStream
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplySize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- Every header tree materializes a pointer (as `MaintMsgSat.lean`'s `treeWp_maintHeader`). -/
theorem treeWp_authAdminHeader (h : Option HdrC) (Φ : val → IProp GF) :
    (∀ p : Loc, Φ #p) ⊢ treeWp (optHdrTree h) Φ := by
  iintro H
  cases h with
  | none =>
    simp only [optHdrTree, treeWp]
    iapply H
  | some h =>
    simp only [optHdrTree, EtcdPb.hdrTree]
    iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseHeader))
    simp only [treeWp, treeWpL, isPanic_intoVal]
    simp [litBody, strctKes, kesσ, envσ]
    repeat (isplitr; · ipureintro; trivial)
    wp_auto
    iexists _
    isplitr
    · ipureintro; rfl
    iintro %p -
    imodintro
    iapply H

/-! ## Requests -/

/-- **`pbAuthDisableRequest` with its store.** -/
def pbAuthDisableRequestT : ProtoMsgT GF :=
  { pbAuthDisableRequest with }

theorem pbAuthDisableRequestT_reqSat : (pbAuthDisableRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthDisableRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthDisableRequest etcdserverpb.AuthDisableRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthDisableRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthDisableRequest etcdserverpb.AuthDisableRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthDisableRequestT, pbAuthDisableRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthDisableRequestT, pbAuthDisableRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, %Hw, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthDisableRequest)
    (ty := etcdserverpb.AuthDisableRequest.ty) l (zero_val etcdserverpb.AuthDisableRequest))
  simp only [authDisableReqTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  isplitl [Hp]
  · iexists req
    iframe Hp
    ipureintro; simp [Hu]
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨Hst, HU, HC, -⟩
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod pbMsg_alloc etcdserverpb.AuthDisableRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  isplitl
  rotate_left
  · ipureintro; exact Hw
  iunfold authDisableReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold authDisableReqCells
  iunfold authDisableReqFields
  isplitr
  · itrivial
  iframe Hpb
  ipureintro; exact ufWire_nil _

theorem pbAuthDisableRequestT_wireLen_ok :
    ∃ m, (pbAuthDisableRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[]⟩, by simp [pbAuthDisableRequestT, pbAuthDisableRequest, authDisableReqSize, grpcMsgMax]⟩

/-- **`pbAuthUserDeleteRequest` with its store.** -/
def pbAuthUserDeleteRequestT : ProtoMsgT GF :=
  { pbAuthUserDeleteRequest with }

theorem pbAuthUserDeleteRequestT_reqSat : (pbAuthUserDeleteRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthUserDeleteRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserDeleteRequest etcdserverpb.AuthUserDeleteRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserDeleteRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserDeleteRequest etcdserverpb.AuthUserDeleteRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthUserDeleteRequestT, pbAuthUserDeleteRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthUserDeleteRequestT, pbAuthUserDeleteRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, %Hw, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserDeleteRequest)
    (ty := etcdserverpb.AuthUserDeleteRequest.ty) l (zero_val etcdserverpb.AuthUserDeleteRequest))
  simp only [authUserDeleteReqTree, treeWp, treeWpL, isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  isplitl [Hp]
  · iexists req
    iframe Hp
    ipureintro; simp [Hu]
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨Hst, HN, HU, HC, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HN with #HN
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod pbMsg_alloc etcdserverpb.AuthUserDeleteRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  isplitl
  rotate_left
  · ipureintro; exact Hw
  iunfold authUserDeleteReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold authUserDeleteReqCells
  iunfold authUserDeleteReqFields
  isplitr
  · iframe HN
  iframe Hpb
  ipureintro; exact ufWire_nil _

theorem pbAuthUserDeleteRequestT_wireLen_ok :
    ∃ m, (pbAuthUserDeleteRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[], []⟩, by simp [pbAuthUserDeleteRequestT, pbAuthUserDeleteRequest, authUserDeleteReqSize, EtcdPb.lenSize, grpcMsgMax]⟩

/-- **`pbAuthUserChangePasswordRequest` with its store.** -/
def pbAuthUserChangePasswordRequestT : ProtoMsgT GF :=
  { pbAuthUserChangePasswordRequest with }

theorem pbAuthUserChangePasswordRequestT_reqSat : (pbAuthUserChangePasswordRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthUserChangePasswordRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserChangePasswordRequest etcdserverpb.AuthUserChangePasswordRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserChangePasswordRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserChangePasswordRequest etcdserverpb.AuthUserChangePasswordRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthUserChangePasswordRequestT, pbAuthUserChangePasswordRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthUserChangePasswordRequestT, pbAuthUserChangePasswordRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, %Hw, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserChangePasswordRequest)
    (ty := etcdserverpb.AuthUserChangePasswordRequest.ty) l (zero_val etcdserverpb.AuthUserChangePasswordRequest))
  simp only [authUserChangePasswordReqTree, treeWp, treeWpL, isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  isplitl [Hp]
  · iexists req
    iframe Hp
    ipureintro; simp [Hu]
  ihave %Hnn := typedPointsto_not_null $$ Hl
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Ho := authUserChangePasswordReqOwnC_intro l _ (DFrac.own 1) [] (ufWire_nil _) $$ [Hl Hnil]
  · iframe Hl; iexact Hnil
  imodintro
  isplitr
  · ipureintro; exact Hnn
  isplitl [Ho]
  · iexact Ho
  · ipureintro; exact Hw

theorem pbAuthUserChangePasswordRequestT_wireLen_ok :
    ∃ m, (pbAuthUserChangePasswordRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[], [], [], []⟩, by simp [pbAuthUserChangePasswordRequestT, pbAuthUserChangePasswordRequest, authUserChangePasswordReqSize, EtcdPb.lenSize, grpcMsgMax]⟩

/-- **`pbAuthUserRevokeRoleRequest` with its store.** -/
def pbAuthUserRevokeRoleRequestT : ProtoMsgT GF :=
  { pbAuthUserRevokeRoleRequest with }

theorem pbAuthUserRevokeRoleRequestT_reqSat : (pbAuthUserRevokeRoleRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthUserRevokeRoleRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserRevokeRoleRequest etcdserverpb.AuthUserRevokeRoleRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserRevokeRoleRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserRevokeRoleRequest etcdserverpb.AuthUserRevokeRoleRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthUserRevokeRoleRequestT, pbAuthUserRevokeRoleRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthUserRevokeRoleRequestT, pbAuthUserRevokeRoleRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, %Hw, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserRevokeRoleRequest)
    (ty := etcdserverpb.AuthUserRevokeRoleRequest.ty) l (zero_val etcdserverpb.AuthUserRevokeRoleRequest))
  simp only [authUserRevokeRoleReqTree, treeWp, treeWpL, isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  isplitl [Hp]
  · iexists req
    iframe Hp
    ipureintro; simp [Hu]
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨Hst, HN, HR, HU, HC, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HN with #HN
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod pbMsg_alloc etcdserverpb.AuthUserRevokeRoleRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  isplitl
  rotate_left
  · ipureintro; exact Hw
  iunfold authUserRevokeRoleReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold authUserRevokeRoleReqCells
  iunfold authUserRevokeRoleReqFields
  isplitr
  · iframe HN HR
  iframe Hpb
  ipureintro; exact ufWire_nil _

theorem pbAuthUserRevokeRoleRequestT_wireLen_ok :
    ∃ m, (pbAuthUserRevokeRoleRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[], [], []⟩, by simp [pbAuthUserRevokeRoleRequestT, pbAuthUserRevokeRoleRequest, authUserRevokeRoleReqSize, EtcdPb.lenSize, grpcMsgMax]⟩

/-- **`pbAuthRoleRevokePermissionRequest` with its store.** -/
def pbAuthRoleRevokePermissionRequestT : ProtoMsgT GF :=
  { pbAuthRoleRevokePermissionRequest with }

theorem pbAuthRoleRevokePermissionRequestT_reqSat : (pbAuthRoleRevokePermissionRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthRoleRevokePermissionRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleRevokePermissionRequest etcdserverpb.AuthRoleRevokePermissionRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthRoleRevokePermissionRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleRevokePermissionRequest etcdserverpb.AuthRoleRevokePermissionRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthRoleRevokePermissionRequestT, pbAuthRoleRevokePermissionRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthRoleRevokePermissionRequestT, pbAuthRoleRevokePermissionRequest]
  rcases m with ⟨r, kb, re, u⟩
  iintro ⟨⟨%req, Hp, %Hm, #Hk, #Hr⟩, %Hw, Hl⟩
  obtain ⟨hr, hu, hnil⟩ := Hm
  try simp only at hr hu
  subst hu
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleRevokePermissionRequest)
    (ty := etcdserverpb.AuthRoleRevokePermissionRequest.ty) l (zero_val etcdserverpb.AuthRoleRevokePermissionRequest))
  simp only [authRoleRevokePermissionReqTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %ksl %Hks Hks -
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %rsl %Hrs Hrs -
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  isplitl [Hp]
  · iexists req
    iframe Hp Hk Hr
    ipureintro; simp [hr, hnil]
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨Hst, HR, HK, HRE, HU, HC, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HK with #HK
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HRE with #HRE
  imod ownSlice_persist _ _ _ $$ Hks with #Hks
  imod ownSlice_persist _ _ _ $$ Hrs with #Hrs
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod pbMsg_alloc etcdserverpb.AuthRoleRevokePermissionRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  isplitl
  rotate_left
  · ipureintro; exact Hw
  iunfold authRoleRevokePermissionReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold authRoleRevokePermissionReqCells
  iunfold authRoleRevokePermissionReqFields
  isplitr
  · iexists ksl, rsl
    iframe HR HK HRE Hks Hrs
  iframe Hpb
  ipureintro; exact ufWire_nil _

theorem pbAuthRoleRevokePermissionRequestT_wireLen_ok :
    ∃ m, (pbAuthRoleRevokePermissionRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[], [], [], []⟩, by simp [pbAuthRoleRevokePermissionRequestT, pbAuthRoleRevokePermissionRequest, authRoleRevokePermissionReqSize, EtcdPb.lenSize, grpcMsgMax]⟩

/-- **`pbAuthRoleDeleteRequest` with its store.** -/
def pbAuthRoleDeleteRequestT : ProtoMsgT GF :=
  { pbAuthRoleDeleteRequest with }

theorem pbAuthRoleDeleteRequestT_reqSat : (pbAuthRoleDeleteRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthRoleDeleteRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleDeleteRequest etcdserverpb.AuthRoleDeleteRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthRoleDeleteRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleDeleteRequest etcdserverpb.AuthRoleDeleteRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthRoleDeleteRequestT, pbAuthRoleDeleteRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthRoleDeleteRequestT, pbAuthRoleDeleteRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, %Hw, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleDeleteRequest)
    (ty := etcdserverpb.AuthRoleDeleteRequest.ty) l (zero_val etcdserverpb.AuthRoleDeleteRequest))
  simp only [authRoleDeleteReqTree, treeWp, treeWpL, isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  isplitl [Hp]
  · iexists req
    iframe Hp
    ipureintro; simp [Hu]
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨Hst, HN, HU, HC, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HN with #HN
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod pbMsg_alloc etcdserverpb.AuthRoleDeleteRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  isplitl
  rotate_left
  · ipureintro; exact Hw
  iunfold authRoleDeleteReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold authRoleDeleteReqCells
  iunfold authRoleDeleteReqFields
  isplitr
  · iframe HN
  iframe Hpb
  ipureintro; exact ufWire_nil _

theorem pbAuthRoleDeleteRequestT_wireLen_ok :
    ∃ m, (pbAuthRoleDeleteRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[], []⟩, by simp [pbAuthRoleDeleteRequestT, pbAuthRoleDeleteRequest, authRoleDeleteReqSize, EtcdPb.lenSize, grpcMsgMax]⟩

/-! ## Replies -/

/-- **`pbAuthDisableResponse` with its store** (as `pbDefragmentResponseT`). -/
def pbAuthDisableResponseT : ProtoMsgT GF :=
  { pbAuthDisableResponse with }

theorem pbAuthDisableResponseT_repSat : (pbAuthDisableResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthDisableResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthDisableResponse etcdserverpb.AuthDisableResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthDisableResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthDisableResponse etcdserverpb.AuthDisableResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show authDisableRespRoC (GF := GF) null m ⊢ False
    unfold authDisableRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : AuthDisableRespC)
  simp only [pbAuthDisableResponseT, pbAuthDisableResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthDisableResponse)
    (ty := etcdserverpb.AuthDisableResponse.ty) l v)
  simp only [authDisableRespTree, treeWp, treeWpL]
  iapply treeWp_authAdminHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  imodintro
  iframe Hs
  ipureintro; exact Hnn

/-- **`pbAuthUserDeleteResponse` with its store** (as `pbDefragmentResponseT`). -/
def pbAuthUserDeleteResponseT : ProtoMsgT GF :=
  { pbAuthUserDeleteResponse with }

theorem pbAuthUserDeleteResponseT_repSat : (pbAuthUserDeleteResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthUserDeleteResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserDeleteResponse etcdserverpb.AuthUserDeleteResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserDeleteResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserDeleteResponse etcdserverpb.AuthUserDeleteResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show authUserDeleteRespRoC (GF := GF) null m ⊢ False
    unfold authUserDeleteRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : AuthUserDeleteRespC)
  simp only [pbAuthUserDeleteResponseT, pbAuthUserDeleteResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserDeleteResponse)
    (ty := etcdserverpb.AuthUserDeleteResponse.ty) l v)
  simp only [authUserDeleteRespTree, treeWp, treeWpL]
  iapply treeWp_authAdminHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  imodintro
  iframe Hs
  ipureintro; exact Hnn

/-- **`pbAuthUserChangePasswordResponse` with its store** (as `pbDefragmentResponseT`). -/
def pbAuthUserChangePasswordResponseT : ProtoMsgT GF :=
  { pbAuthUserChangePasswordResponse with }

theorem pbAuthUserChangePasswordResponseT_repSat : (pbAuthUserChangePasswordResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthUserChangePasswordResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserChangePasswordResponse etcdserverpb.AuthUserChangePasswordResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserChangePasswordResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserChangePasswordResponse etcdserverpb.AuthUserChangePasswordResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show authUserChangePasswordRespRoC (GF := GF) null m ⊢ False
    unfold authUserChangePasswordRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : AuthUserChangePasswordRespC)
  simp only [pbAuthUserChangePasswordResponseT, pbAuthUserChangePasswordResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserChangePasswordResponse)
    (ty := etcdserverpb.AuthUserChangePasswordResponse.ty) l v)
  simp only [authUserChangePasswordRespTree, treeWp, treeWpL]
  iapply treeWp_authAdminHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  imodintro
  iframe Hs
  ipureintro; exact Hnn

/-- **`pbAuthUserRevokeRoleResponse` with its store** (as `pbDefragmentResponseT`). -/
def pbAuthUserRevokeRoleResponseT : ProtoMsgT GF :=
  { pbAuthUserRevokeRoleResponse with }

theorem pbAuthUserRevokeRoleResponseT_repSat : (pbAuthUserRevokeRoleResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthUserRevokeRoleResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserRevokeRoleResponse etcdserverpb.AuthUserRevokeRoleResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserRevokeRoleResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserRevokeRoleResponse etcdserverpb.AuthUserRevokeRoleResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show authUserRevokeRoleRespRoC (GF := GF) null m ⊢ False
    unfold authUserRevokeRoleRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : AuthUserRevokeRoleRespC)
  simp only [pbAuthUserRevokeRoleResponseT, pbAuthUserRevokeRoleResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserRevokeRoleResponse)
    (ty := etcdserverpb.AuthUserRevokeRoleResponse.ty) l v)
  simp only [authUserRevokeRoleRespTree, treeWp, treeWpL]
  iapply treeWp_authAdminHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  imodintro
  iframe Hs
  ipureintro; exact Hnn

/-- **`pbAuthRoleRevokePermissionResponse` with its store** (as `pbDefragmentResponseT`). -/
def pbAuthRoleRevokePermissionResponseT : ProtoMsgT GF :=
  { pbAuthRoleRevokePermissionResponse with }

theorem pbAuthRoleRevokePermissionResponseT_repSat : (pbAuthRoleRevokePermissionResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthRoleRevokePermissionResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleRevokePermissionResponse etcdserverpb.AuthRoleRevokePermissionResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthRoleRevokePermissionResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleRevokePermissionResponse etcdserverpb.AuthRoleRevokePermissionResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show authRoleRevokePermissionRespRoC (GF := GF) null m ⊢ False
    unfold authRoleRevokePermissionRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : AuthRoleRevokePermissionRespC)
  simp only [pbAuthRoleRevokePermissionResponseT, pbAuthRoleRevokePermissionResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleRevokePermissionResponse)
    (ty := etcdserverpb.AuthRoleRevokePermissionResponse.ty) l v)
  simp only [authRoleRevokePermissionRespTree, treeWp, treeWpL]
  iapply treeWp_authAdminHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  imodintro
  iframe Hs
  ipureintro; exact Hnn

/-- **`pbAuthRoleDeleteResponse` with its store** (as `pbDefragmentResponseT`). -/
def pbAuthRoleDeleteResponseT : ProtoMsgT GF :=
  { pbAuthRoleDeleteResponse with }

theorem pbAuthRoleDeleteResponseT_repSat : (pbAuthRoleDeleteResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthRoleDeleteResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleDeleteResponse etcdserverpb.AuthRoleDeleteResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthRoleDeleteResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleDeleteResponse etcdserverpb.AuthRoleDeleteResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show authRoleDeleteRespRoC (GF := GF) null m ⊢ False
    unfold authRoleDeleteRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : AuthRoleDeleteRespC)
  simp only [pbAuthRoleDeleteResponseT, pbAuthRoleDeleteResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleDeleteResponse)
    (ty := etcdserverpb.AuthRoleDeleteResponse.ty) l v)
  simp only [authRoleDeleteRespTree, treeWp, treeWpL]
  iapply treeWp_authAdminHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  imodintro
  iframe Hs
  ipureintro; exact Hnn

/-! ## Registrations -/

/-- **`AuthDisableRequest`'s registration** (stage A: the one model of the Go type
`AuthDisableRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthDisableRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthDisableRequest.ty = some (pbAuthDisableRequestT (GF := GF))

/-- `pbAuthDisableRequestT` may be used (registered). -/
theorem pbAuthDisableRequestT_ok : grpcReqOk (pbAuthDisableRequestT (GF := GF)) := .of_reg rfl pbAuthDisableRequestT_reg

/-- **`AuthUserDeleteRequest`'s registration** (stage A: the one model of the Go type
`AuthUserDeleteRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthUserDeleteRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthUserDeleteRequest.ty = some (pbAuthUserDeleteRequestT (GF := GF))

/-- `pbAuthUserDeleteRequestT` may be used (registered). -/
theorem pbAuthUserDeleteRequestT_ok : grpcReqOk (pbAuthUserDeleteRequestT (GF := GF)) := .of_reg rfl pbAuthUserDeleteRequestT_reg

/-- **`AuthUserChangePasswordRequest`'s registration** (stage A: the one model of the Go type
`AuthUserChangePasswordRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthUserChangePasswordRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthUserChangePasswordRequest.ty = some (pbAuthUserChangePasswordRequestT (GF := GF))

/-- `pbAuthUserChangePasswordRequestT` may be used (registered). -/
theorem pbAuthUserChangePasswordRequestT_ok : grpcReqOk (pbAuthUserChangePasswordRequestT (GF := GF)) := .of_reg rfl pbAuthUserChangePasswordRequestT_reg

/-- **`AuthUserRevokeRoleRequest`'s registration** (stage A: the one model of the Go type
`AuthUserRevokeRoleRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthUserRevokeRoleRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthUserRevokeRoleRequest.ty = some (pbAuthUserRevokeRoleRequestT (GF := GF))

/-- `pbAuthUserRevokeRoleRequestT` may be used (registered). -/
theorem pbAuthUserRevokeRoleRequestT_ok : grpcReqOk (pbAuthUserRevokeRoleRequestT (GF := GF)) := .of_reg rfl pbAuthUserRevokeRoleRequestT_reg

/-- **`AuthRoleRevokePermissionRequest`'s registration** (stage A: the one model of the Go type
`AuthRoleRevokePermissionRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthRoleRevokePermissionRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthRoleRevokePermissionRequest.ty = some (pbAuthRoleRevokePermissionRequestT (GF := GF))

/-- `pbAuthRoleRevokePermissionRequestT` may be used (registered). -/
theorem pbAuthRoleRevokePermissionRequestT_ok : grpcReqOk (pbAuthRoleRevokePermissionRequestT (GF := GF)) := .of_reg rfl pbAuthRoleRevokePermissionRequestT_reg

/-- **`AuthRoleDeleteRequest`'s registration** (stage A: the one model of the Go type
`AuthRoleDeleteRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthRoleDeleteRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthRoleDeleteRequest.ty = some (pbAuthRoleDeleteRequestT (GF := GF))

/-- `pbAuthRoleDeleteRequestT` may be used (registered). -/
theorem pbAuthRoleDeleteRequestT_ok : grpcReqOk (pbAuthRoleDeleteRequestT (GF := GF)) := .of_reg rfl pbAuthRoleDeleteRequestT_reg

/-- **`AuthDisableResponse`'s registration** (stage A: the one model of the Go type
`AuthDisableResponse` as a method's reply). -/
axiom pbAuthDisableResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthDisableResponse.ty = some (pbAuthDisableResponseT (GF := GF))

/-- `pbAuthDisableResponseT` may be used (registered). -/
theorem pbAuthDisableResponseT_ok : grpcRepOk (pbAuthDisableResponseT (GF := GF)) := .of_reg rfl pbAuthDisableResponseT_reg

/-- **`AuthUserDeleteResponse`'s registration** (stage A: the one model of the Go type
`AuthUserDeleteResponse` as a method's reply). -/
axiom pbAuthUserDeleteResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthUserDeleteResponse.ty = some (pbAuthUserDeleteResponseT (GF := GF))

/-- `pbAuthUserDeleteResponseT` may be used (registered). -/
theorem pbAuthUserDeleteResponseT_ok : grpcRepOk (pbAuthUserDeleteResponseT (GF := GF)) := .of_reg rfl pbAuthUserDeleteResponseT_reg

/-- **`AuthUserChangePasswordResponse`'s registration** (stage A: the one model of the Go type
`AuthUserChangePasswordResponse` as a method's reply). -/
axiom pbAuthUserChangePasswordResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthUserChangePasswordResponse.ty = some (pbAuthUserChangePasswordResponseT (GF := GF))

/-- `pbAuthUserChangePasswordResponseT` may be used (registered). -/
theorem pbAuthUserChangePasswordResponseT_ok : grpcRepOk (pbAuthUserChangePasswordResponseT (GF := GF)) := .of_reg rfl pbAuthUserChangePasswordResponseT_reg

/-- **`AuthUserRevokeRoleResponse`'s registration** (stage A: the one model of the Go type
`AuthUserRevokeRoleResponse` as a method's reply). -/
axiom pbAuthUserRevokeRoleResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthUserRevokeRoleResponse.ty = some (pbAuthUserRevokeRoleResponseT (GF := GF))

/-- `pbAuthUserRevokeRoleResponseT` may be used (registered). -/
theorem pbAuthUserRevokeRoleResponseT_ok : grpcRepOk (pbAuthUserRevokeRoleResponseT (GF := GF)) := .of_reg rfl pbAuthUserRevokeRoleResponseT_reg

/-- **`AuthRoleRevokePermissionResponse`'s registration** (stage A: the one model of the Go type
`AuthRoleRevokePermissionResponse` as a method's reply). -/
axiom pbAuthRoleRevokePermissionResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthRoleRevokePermissionResponse.ty = some (pbAuthRoleRevokePermissionResponseT (GF := GF))

/-- `pbAuthRoleRevokePermissionResponseT` may be used (registered). -/
theorem pbAuthRoleRevokePermissionResponseT_ok : grpcRepOk (pbAuthRoleRevokePermissionResponseT (GF := GF)) := .of_reg rfl pbAuthRoleRevokePermissionResponseT_reg

/-- **`AuthRoleDeleteResponse`'s registration** (stage A: the one model of the Go type
`AuthRoleDeleteResponse` as a method's reply). -/
axiom pbAuthRoleDeleteResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthRoleDeleteResponse.ty = some (pbAuthRoleDeleteResponseT (GF := GF))

/-- `pbAuthRoleDeleteResponseT` may be used (registered). -/
theorem pbAuthRoleDeleteResponseT_ok : grpcRepOk (pbAuthRoleDeleteResponseT (GF := GF)) := .of_reg rfl pbAuthRoleDeleteResponseT_reg

end defs

end EtcdGrove
end Perennial

/-
**Per-type instances: the Auth service's administration messages beyond `SetUp`'s at registered types**
(#101 item 6, 2026-12-21; as `PerTypeAuth.lean` for `InvAuthAdmin.lean`'s `ProtoMsg`s). For each message type,
its normalizing store (`tree`), the satisfiability of its model (`ReqSat` for a request, `RepSat` for a
reply), `wireLen_ok` for a request, and its registration.

The requests: `AuthDisableRequest`, `AuthUserDeleteRequest`, `AuthUserChangePasswordRequest`,
`AuthUserRevokeRoleRequest`, `AuthRoleRevokePermissionRequest`, `AuthRoleDeleteRequest`. The replies: the six
`...Response`s, whose stores leave the `Header` `nil` (the client reads no reply; the server always sends one).
`AuthUserChangePasswordRequest`'s store leaves `HashedPassword` empty (what etcd's client sends).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcStream
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth
public import Proof.go_etcd_io.etcd.client.v3.InvAuthAdmin

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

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
  iintro ⟨Hs, %Hw, Hl⟩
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
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, Hu, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hu with #Hu
  ihave #Hn := ownSlice_nil (V := w8) (GF := GF) DfracDiscarded
  imodintro
  iframe Hs
  isplitr
  · isplitr
    · ipureintro; exact Hnn
    iexists [], _
    iframe Hu Hn
  · ipureintro; trivial

theorem pbAuthDisableRequestT_wireLen_ok :
    ∃ m, (pbAuthDisableRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨(), by simp [pbAuthDisableRequestT, pbAuthDisableRequest, wireSlack, grpcMsgMax]⟩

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
  change GoString at m
  simp only [pbAuthUserDeleteRequestT, pbAuthUserDeleteRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserDeleteRequest)
    (ty := etcdserverpb.AuthUserDeleteRequest.ty) l (zero_val etcdserverpb.AuthUserDeleteRequest))
  simp only [userDeleteReqTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HN, HUf, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ m).dfractional_persist _ $$ HN with #HN
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HUf with #HUf
  ihave #Hpu := EtcdPb.pbUfRo_of_nil etcdserverpb.AuthUserDeleteRequest l $$ HUf
  imodintro
  iframe Hs
  isplitr
  · isplitr
    · unfold auth.userDeleteReqIs
      isplitr
      · ipureintro; exact Hnn
      iframe HN
    iexists []; iexact Hpu
  · ipureintro; trivial

theorem pbAuthUserDeleteRequestT_wireLen_ok :
    ∃ m, (pbAuthUserDeleteRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨[], by simp [pbAuthUserDeleteRequestT, pbAuthUserDeleteRequest, wireSlack, grpcMsgMax]⟩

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
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserChangePasswordRequest)
    (ty := etcdserverpb.AuthUserChangePasswordRequest.ty) l (zero_val etcdserverpb.AuthUserChangePasswordRequest))
  simp only [userChangePasswordReqTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HN, HP, HH, HUf, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ m.1).dfractional_persist _ $$ HN with #HN
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HUf with #HUf
  ihave #Hpu := EtcdPb.pbUfRo_of_nil etcdserverpb.AuthUserChangePasswordRequest l $$ HUf
  imodintro
  iframe Hs
  isplitr [HP HH]
  · isplitr
    · ipureintro; exact Hnn
    iframe HN
    iexists []; iexact Hpu
  iframe HP
  iexact HH

theorem pbAuthUserChangePasswordRequestT_wireLen_ok :
    ∃ m, (pbAuthUserChangePasswordRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨([], []), by simp [pbAuthUserChangePasswordRequestT, pbAuthUserChangePasswordRequest, wireSlack, grpcMsgMax]⟩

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
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserRevokeRoleRequest)
    (ty := etcdserverpb.AuthUserRevokeRoleRequest.ty) l (zero_val etcdserverpb.AuthUserRevokeRoleRequest))
  simp only [userRevokeRoleReqTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HU, HR, HUf, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ m.1).dfractional_persist _ $$ HU with #HU
  imod (typedPointsto_dfractional (GF := GF) _ m.2).dfractional_persist _ $$ HR with #HR
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HUf with #HUf
  ihave #Hpu := EtcdPb.pbUfRo_of_nil etcdserverpb.AuthUserRevokeRoleRequest l $$ HUf
  imodintro
  iframe Hs
  isplitr
  · isplitr
    · unfold auth.userRevokeRoleReqIs
      isplitr
      · ipureintro; exact Hnn
      iframe HU HR
    iexists []; iexact Hpu
  · ipureintro; trivial

theorem pbAuthUserRevokeRoleRequestT_wireLen_ok :
    ∃ m, (pbAuthUserRevokeRoleRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨([], []), by simp [pbAuthUserRevokeRoleRequestT, pbAuthUserRevokeRoleRequest, wireSlack, grpcMsgMax]⟩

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
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleRevokePermissionRequest)
    (ty := etcdserverpb.AuthRoleRevokePermissionRequest.ty) l (zero_val etcdserverpb.AuthRoleRevokePermissionRequest))
  simp only [roleRevokePermissionReqTree, treeWp, treeWpL]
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
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HR, HK, HRE, HUf, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ m.1).dfractional_persist _ $$ HR with #HR
  imod (typedPointsto_dfractional (GF := GF) _ ksl).dfractional_persist _ $$ HK with #HK
  imod (typedPointsto_dfractional (GF := GF) _ rsl).dfractional_persist _ $$ HRE with #HRE
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HUf with #HUf
  imod ownSlice_persist _ _ _ $$ Hks with #Hks
  imod ownSlice_persist _ _ _ $$ Hrs with #Hrs
  ihave #Hpu := EtcdPb.pbUfRo_of_nil etcdserverpb.AuthRoleRevokePermissionRequest l $$ HUf
  imodintro
  iframe Hs
  isplitr
  · isplitr
    · unfold auth.roleRevokePermissionReqIs
      isplitr
      · ipureintro; exact Hnn
      iframe HR
      isplitr
      · iexists ksl; iframe HK Hks
      iexists rsl; iframe HRE Hrs
    iexists []; iexact Hpu
  · ipureintro; trivial

theorem pbAuthRoleRevokePermissionRequestT_wireLen_ok :
    ∃ m, (pbAuthRoleRevokePermissionRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨([], [], []), by simp [pbAuthRoleRevokePermissionRequestT, pbAuthRoleRevokePermissionRequest, wireSlack, grpcMsgMax]⟩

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
  change GoString at m
  simp only [pbAuthRoleDeleteRequestT, pbAuthRoleDeleteRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleDeleteRequest)
    (ty := etcdserverpb.AuthRoleDeleteRequest.ty) l (zero_val etcdserverpb.AuthRoleDeleteRequest))
  simp only [roleDeleteReqTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HN, HUf, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ m).dfractional_persist _ $$ HN with #HN
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HUf with #HUf
  ihave #Hpu := EtcdPb.pbUfRo_of_nil etcdserverpb.AuthRoleDeleteRequest l $$ HUf
  imodintro
  iframe Hs
  isplitr
  · isplitr
    · unfold auth.roleDeleteReqIs
      isplitr
      · ipureintro; exact Hnn
      iframe HN
    iexists []; iexact Hpu
  · ipureintro; trivial

theorem pbAuthRoleDeleteRequestT_wireLen_ok :
    ∃ m, (pbAuthRoleDeleteRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨[], by simp [pbAuthRoleDeleteRequestT, pbAuthRoleDeleteRequest, wireSlack, grpcMsgMax]⟩

/-! ## Replies -/

/-- **`pbAuthDisableResponse` with its store** (as `pbAuthUserAddResponseT`: its `send` is the sender's
`⌜l ≠ null⌝`, which `RepSat`'s `send null m ⊢ False` needs). -/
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
    simp only [pbAuthDisableResponseT, pbAuthDisableResponse]
    iintro %H
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthDisableResponseT, pbAuthDisableResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthDisableResponse)
    (ty := etcdserverpb.AuthDisableResponse.ty) l x0)
  simp only [emptyRepTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro -
  iframe Hs

/-- **`pbAuthUserDeleteResponse` with its store** (as `pbAuthUserAddResponseT`: its `send` is the sender's
`⌜l ≠ null⌝`, which `RepSat`'s `send null m ⊢ False` needs). -/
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
    simp only [pbAuthUserDeleteResponseT, pbAuthUserDeleteResponse]
    iintro %H
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthUserDeleteResponseT, pbAuthUserDeleteResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserDeleteResponse)
    (ty := etcdserverpb.AuthUserDeleteResponse.ty) l x0)
  simp only [emptyRepTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro -
  iframe Hs

/-- **`pbAuthUserChangePasswordResponse` with its store** (as `pbAuthUserAddResponseT`: its `send` is the sender's
`⌜l ≠ null⌝`, which `RepSat`'s `send null m ⊢ False` needs). -/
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
    simp only [pbAuthUserChangePasswordResponseT, pbAuthUserChangePasswordResponse]
    iintro %H
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthUserChangePasswordResponseT, pbAuthUserChangePasswordResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserChangePasswordResponse)
    (ty := etcdserverpb.AuthUserChangePasswordResponse.ty) l x0)
  simp only [emptyRepTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro -
  iframe Hs

/-- **`pbAuthUserRevokeRoleResponse` with its store** (as `pbAuthUserAddResponseT`: its `send` is the sender's
`⌜l ≠ null⌝`, which `RepSat`'s `send null m ⊢ False` needs). -/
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
    simp only [pbAuthUserRevokeRoleResponseT, pbAuthUserRevokeRoleResponse]
    iintro %H
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthUserRevokeRoleResponseT, pbAuthUserRevokeRoleResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserRevokeRoleResponse)
    (ty := etcdserverpb.AuthUserRevokeRoleResponse.ty) l x0)
  simp only [emptyRepTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro -
  iframe Hs

/-- **`pbAuthRoleRevokePermissionResponse` with its store** (as `pbAuthUserAddResponseT`: its `send` is the sender's
`⌜l ≠ null⌝`, which `RepSat`'s `send null m ⊢ False` needs). -/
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
    simp only [pbAuthRoleRevokePermissionResponseT, pbAuthRoleRevokePermissionResponse]
    iintro %H
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthRoleRevokePermissionResponseT, pbAuthRoleRevokePermissionResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleRevokePermissionResponse)
    (ty := etcdserverpb.AuthRoleRevokePermissionResponse.ty) l x0)
  simp only [emptyRepTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro -
  iframe Hs

/-- **`pbAuthRoleDeleteResponse` with its store** (as `pbAuthUserAddResponseT`: its `send` is the sender's
`⌜l ≠ null⌝`, which `RepSat`'s `send null m ⊢ False` needs). -/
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
    simp only [pbAuthRoleDeleteResponseT, pbAuthRoleDeleteResponse]
    iintro %H
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthRoleDeleteResponseT, pbAuthRoleDeleteResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleDeleteResponse)
    (ty := etcdserverpb.AuthRoleDeleteResponse.ty) l x0)
  simp only [emptyRepTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro -
  iframe Hs

/-! ## Registrations -/

/-- **`AuthDisableRequest`'s registration** (stage A: the one model of the Go type
`AuthDisableRequest` as a method's request). -/
axiom pbAuthDisableRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthDisableRequest.ty = some (pbAuthDisableRequestT (GF := GF))

/-- **`AuthUserDeleteRequest`'s registration** (stage A: the one model of the Go type
`AuthUserDeleteRequest` as a method's request). -/
axiom pbAuthUserDeleteRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthUserDeleteRequest.ty = some (pbAuthUserDeleteRequestT (GF := GF))

/-- **`AuthUserChangePasswordRequest`'s registration** (stage A: the one model of the Go type
`AuthUserChangePasswordRequest` as a method's request). -/
axiom pbAuthUserChangePasswordRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthUserChangePasswordRequest.ty = some (pbAuthUserChangePasswordRequestT (GF := GF))

/-- **`AuthUserRevokeRoleRequest`'s registration** (stage A: the one model of the Go type
`AuthUserRevokeRoleRequest` as a method's request). -/
axiom pbAuthUserRevokeRoleRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthUserRevokeRoleRequest.ty = some (pbAuthUserRevokeRoleRequestT (GF := GF))

/-- **`AuthRoleRevokePermissionRequest`'s registration** (stage A: the one model of the Go type
`AuthRoleRevokePermissionRequest` as a method's request). -/
axiom pbAuthRoleRevokePermissionRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthRoleRevokePermissionRequest.ty = some (pbAuthRoleRevokePermissionRequestT (GF := GF))

/-- **`AuthRoleDeleteRequest`'s registration** (stage A: the one model of the Go type
`AuthRoleDeleteRequest` as a method's request). -/
axiom pbAuthRoleDeleteRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthRoleDeleteRequest.ty = some (pbAuthRoleDeleteRequestT (GF := GF))

/-- **`AuthDisableResponse`'s registration** (stage A: the one model of the Go type
`AuthDisableResponse` as a method's reply). -/
axiom pbAuthDisableResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthDisableResponse.ty = some (pbAuthDisableResponseT (GF := GF))

/-- **`AuthUserDeleteResponse`'s registration** (stage A: the one model of the Go type
`AuthUserDeleteResponse` as a method's reply). -/
axiom pbAuthUserDeleteResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthUserDeleteResponse.ty = some (pbAuthUserDeleteResponseT (GF := GF))

/-- **`AuthUserChangePasswordResponse`'s registration** (stage A: the one model of the Go type
`AuthUserChangePasswordResponse` as a method's reply). -/
axiom pbAuthUserChangePasswordResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthUserChangePasswordResponse.ty = some (pbAuthUserChangePasswordResponseT (GF := GF))

/-- **`AuthUserRevokeRoleResponse`'s registration** (stage A: the one model of the Go type
`AuthUserRevokeRoleResponse` as a method's reply). -/
axiom pbAuthUserRevokeRoleResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthUserRevokeRoleResponse.ty = some (pbAuthUserRevokeRoleResponseT (GF := GF))

/-- **`AuthRoleRevokePermissionResponse`'s registration** (stage A: the one model of the Go type
`AuthRoleRevokePermissionResponse` as a method's reply). -/
axiom pbAuthRoleRevokePermissionResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthRoleRevokePermissionResponse.ty = some (pbAuthRoleRevokePermissionResponseT (GF := GF))

/-- **`AuthRoleDeleteResponse`'s registration** (stage A: the one model of the Go type
`AuthRoleDeleteResponse` as a method's reply). -/
axiom pbAuthRoleDeleteResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthRoleDeleteResponse.ty = some (pbAuthRoleDeleteResponseT (GF := GF))

end defs

end EtcdGrove
end Perennial

/-
**Per-type instances: the Auth service's messages at registered types** (stage A's per-type
instances of `InvAuthConn.lean`'s and `InvClientAuth.lean`'s `ProtoMsg`s). For each message type,
its normalizing store (`tree`: what protobuf-go's decoder leaves in a fresh message decoding the
sender's bytes), the satisfiability of its model (`ReqSat` for a request, `RepSat` for a reply),
`wireLen_ok` for a request, and its registration.

The requests: `AuthUserAddRequest`, `AuthUserGrantRoleRequest`, `AuthRoleAddRequest`,
`AuthRoleGrantPermissionRequest`, `AuthEnableRequest`, `AuthenticateRequest`. The replies:
`AuthUserAddResponse`, `AuthUserGrantRoleResponse`, `AuthRoleAddResponse`,
`AuthRoleGrantPermissionResponse`, `AuthEnableResponse`, `AuthenticateResponse`.

The models drop what the client does not read, so the stores cannot hold it: a reply's `Header`
is left `nil` (the server always sends one), and `AuthUserAddRequest`'s `Options` is a fresh empty
message (what etcd's client always sends: `&authpb.UserAddOptions{NoPassword: false}`; the model
does not say whether the sender's `Options` was `nil`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcStream
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth
public import Proof.go_etcd_io.etcd.client.v3.AuthMsgCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthUserAddCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthGrantPermCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReq
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbOwnFreeze
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeTxn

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

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open Iris.ProofMode EtcdPb in
theorem treeWp_userOptsRo (Φ : val → IProp GF) :
    (∀ o : Loc, userAddOptsRoC o ⟨false, []⟩ -∗ Φ #o) ⊢ treeWp userOptsTree Φ := by
  iintro H
  unfold userOptsTree
  iapply (treeWp_ptr_fupd (V := authpb.UserAddOptions))
  simp only [treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Ho := userAddOptsOwnC_intro p _ (DFrac.own 1) [] (ufWire_nil _) $$ [Hp Hu]
  · iframe Hp; iexact Hu
  imod ((show userAddOptsOwnC p _ ⊢ |={⊤}=> userAddOptsRoC p _ from userAddOptsOwnC_freeze p _ ⊤)) $$ Ho with Ho
  imodintro
  iapply H
  iexact Ho

/-- **`AuthUserAddRequest`'s model** (2026-12-23): `pbAuthUserAddRequestU`, the message held by its content through protobuf's instance
(sent owned, received owned), a proved codec, with its store. -/
def pbAuthUserAddRequestT : ProtoMsgT GF :=
  { pbAuthUserAddRequestU with }

theorem pbAuthUserAddRequestT_wireLen_ok :
    ∃ m, (pbAuthUserAddRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[], []⟩, by simp [pbAuthUserAddRequestT, pbAuthUserAddRequestU, pbAuthUserAddRequest, wireSlack, grpcMsgMax]⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open Iris.ProofMode EtcdPb in
/-- **`pbAuthUserAddRequestT`'s request model is satisfiable.** -/
theorem pbAuthUserAddRequestT_reqSat : (pbAuthUserAddRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthUserAddRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.AuthUserAddRequest etcdserverpb.AuthUserAddRequest.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserAddRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.AuthUserAddRequest etcdserverpb.AuthUserAddRequest.ty), fun l => .rfl⟩, ?_, ?_⟩
  · intro m
    show authUserAddReqSendU (GF := GF) null m ⊢ False
    unfold authUserAddReqSendU
    simp only [pbAuthUserAddReqO_ownC_eq]
    iintro ⟨%c, Hc, -⟩
    unfold authUserAddReqOwnC authUserAddReqOwnP
    icases Hc with ⟨%x, %y, %v, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthUserAddRequestT, pbAuthUserAddRequestU, pbAuthUserAddRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserAddRequest) (ty := etcdserverpb.AuthUserAddRequest.ty) l (zero_val etcdserverpb.AuthUserAddRequest))
  simp only [userAddReqTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_userOptsRo
  iintro %o #Ho
  isplitr
  · ipureintro; exact isPanic_intoVal o
  simp [litBody, strctKes, kesσ, envσ, isPanic_intoVal]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hc := authUserAddReqOwnC_intro l _ (some ⟨false, []⟩) (DFrac.own 1) [] (ufWire_nil _) $$ [Hl  Hu]
  · iframe Hl
    isplitr
    · first | iexact Ho | (unfold optUao; iexact Ho) | (unfold optGrPerm; iexact Ho)
    · iexact Hu
  imodintro
  iframe Hs
  isplitr
  · first
    | (ipureintro; trivial)
    | (ipureintro; exact Hnn)
    | (unfold leaseGrantReqRecvU; ipureintro; exact Hnn)
    | (unfold authUserAddReqRecvU; ipureintro; exact Hnn)
  try dsimp only
  unfold authUserAddReqRecvOwnU
  simp only [pbAuthUserAddReqO_ownC_eq]
  iexists _
  isplitl
  · iexact Hc
  ipureintro
  exact ⟨rfl, ⟨rfl, fun o h => by cases h; rfl⟩, rfl, Nat.lt_of_le_of_lt
    (authUserAddReqSize_le _ rfl rfl (fun o h => by cases h; rfl) Hw) Hw⟩

/-- **`AuthUserGrantRoleRequest`'s model** (2026-12-23): `pbAuthUserGrantRoleRequestU`, the message held by its content through protobuf's instance
(sent owned, received frozen), a proved codec, with its store. -/
def pbAuthUserGrantRoleRequestT : ProtoMsgT GF :=
  { pbAuthUserGrantRoleRequestU with }

theorem pbAuthUserGrantRoleRequestT_wireLen_ok :
    ∃ m, (pbAuthUserGrantRoleRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨([], []), by simp [pbAuthUserGrantRoleRequestT, pbAuthUserGrantRoleRequestU, pbAuthUserGrantRoleRequest, wireSlack, grpcMsgMax]⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open Iris.ProofMode EtcdPb in
/-- **`pbAuthUserGrantRoleRequestT`'s request model is satisfiable.** -/
theorem pbAuthUserGrantRoleRequestT_reqSat : (pbAuthUserGrantRoleRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthUserGrantRoleRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.AuthUserGrantRoleRequest etcdserverpb.AuthUserGrantRoleRequest.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserGrantRoleRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.AuthUserGrantRoleRequest etcdserverpb.AuthUserGrantRoleRequest.ty), fun l => .rfl⟩, ?_, ?_⟩
  · intro m
    show authUserGrantRoleReqSendU (GF := GF) null m ⊢ False
    unfold authUserGrantRoleReqSendU
    simp only [pbAuthUserGrantRoleReqO_ownC_eq]
    iintro ⟨%c, Hc, -⟩
    ihave Ha := authUserGrantRoleReqOwnC_any null c $$ Hc
    unfold authUserGrantRoleReqAny
    icases Ha with ⟨%v, Hp⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthUserGrantRoleRequestT, pbAuthUserGrantRoleRequestU, pbAuthUserGrantRoleRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserGrantRoleRequest) (ty := etcdserverpb.AuthUserGrantRoleRequest.ty) l (zero_val etcdserverpb.AuthUserGrantRoleRequest))
  simp only [userGrantRoleReqTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ, isPanic_intoVal]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hc := authUserGrantRoleReqOwnC_intro l _ (DFrac.own 1) [] (ufWire_nil _) $$ [Hl  Hu]
  · iframe Hl ; iexact Hu
  imod ((show authUserGrantRoleReqOwnC l _ ⊢ |={⊤}=> authUserGrantRoleReqRoC l _ from authUserGrantRoleReqOwnC_freeze l _ ⊤)) $$ Hc with #Hc
  imodintro
  iframe Hs
  isplitl
  · try dsimp only
    unfold authUserGrantRoleReqRecvU
    simp only [pbAuthUserGrantRoleReqC_roC]
    iexists _
    iframe Hc
    ipureintro
    exact ⟨rfl, rfl, Nat.lt_of_le_of_lt (authUserGrantRoleReqSize_le _ rfl Hw) Hw⟩
  · ipureintro; trivial

/-- **`AuthRoleAddRequest`'s model** (2026-12-23): `pbAuthRoleAddRequestU`, the message held by its content through protobuf's instance
(sent owned, received frozen), a proved codec, with its store. -/
def pbAuthRoleAddRequestT : ProtoMsgT GF :=
  { pbAuthRoleAddRequestU with }

theorem pbAuthRoleAddRequestT_wireLen_ok :
    ∃ m, (pbAuthRoleAddRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨[], by simp [pbAuthRoleAddRequestT, pbAuthRoleAddRequestU, pbAuthRoleAddRequest, wireSlack, grpcMsgMax]⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open Iris.ProofMode EtcdPb in
/-- **`pbAuthRoleAddRequestT`'s request model is satisfiable.** -/
theorem pbAuthRoleAddRequestT_reqSat : (pbAuthRoleAddRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthRoleAddRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.AuthRoleAddRequest etcdserverpb.AuthRoleAddRequest.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthRoleAddRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.AuthRoleAddRequest etcdserverpb.AuthRoleAddRequest.ty), fun l => .rfl⟩, ?_, ?_⟩
  · intro m
    show authRoleAddReqSendU (GF := GF) null m ⊢ False
    unfold authRoleAddReqSendU
    simp only [pbAuthRoleAddReqO_ownC_eq]
    iintro ⟨%c, Hc, -⟩
    ihave Ha := authRoleAddReqOwnC_any null c $$ Hc
    unfold authRoleAddReqAny
    icases Ha with ⟨%v, Hp⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  change GoString at m
  simp only [pbAuthRoleAddRequestT, pbAuthRoleAddRequestU, pbAuthRoleAddRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleAddRequest) (ty := etcdserverpb.AuthRoleAddRequest.ty) l (zero_val etcdserverpb.AuthRoleAddRequest))
  simp only [roleAddReqTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ, isPanic_intoVal]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hc := authRoleAddReqOwnC_intro l _ (DFrac.own 1) [] (ufWire_nil _) $$ [Hl  Hu]
  · iframe Hl ; iexact Hu
  imod ((show authRoleAddReqOwnC l _ ⊢ |={⊤}=> authRoleAddReqRoC l _ from authRoleAddReqOwnC_freeze l _ ⊤)) $$ Hc with #Hc
  imodintro
  iframe Hs
  isplitl
  · try dsimp only
    unfold authRoleAddReqRecvU
    simp only [pbAuthRoleAddReqC_roC]
    iexists _
    iframe Hc
    ipureintro
    exact ⟨rfl, rfl, Nat.lt_of_le_of_lt (authRoleAddReqSize_le _ rfl Hw) Hw⟩
  · ipureintro; trivial

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open Iris.ProofMode EtcdPb in
theorem treeWp_permRo (w : auth.PermW) (Φ : val → IProp GF) :
    (∀ p : Loc, permRoC p ⟨w.ty, w.key, w.rangeEnd, []⟩ -∗ Φ #p) ⊢ treeWp (permWTree w) Φ := by
  iintro H
  unfold permWTree
  iapply (treeWp_ptr_fupd (V := authpb.Permission))
  simp only [treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %ksl %Hks Hks -
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %rsl %Hrs Hrs -
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Ho := permOwnC_intro p _ (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) w.key w.rangeEnd [] (ufWire_nil _)
    $$ [Hp Hks Hrs Hu]
  · iframe Hp Hks Hrs; iexact Hu
  imod ((show permOwnC p _ ⊢ |={⊤}=> permRoC p _ from permOwnC_freeze p _ ⊤)) $$ Ho with Ho
  imodintro
  iapply H
  iexact Ho

/-- **`AuthRoleGrantPermissionRequest`'s model** (2026-12-23): `pbAuthRoleGrantPermissionRequestU`, the message held by its content through protobuf's instance
(sent owned, received frozen), a proved codec, with its store. -/
def pbAuthRoleGrantPermissionRequestT : ProtoMsgT GF :=
  { pbAuthRoleGrantPermissionRequestU with }

theorem pbAuthRoleGrantPermissionRequestT_wireLen_ok :
    ∃ m, (pbAuthRoleGrantPermissionRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨([], ⟨W32 0, [], []⟩), by
    simp [pbAuthRoleGrantPermissionRequestT, pbAuthRoleGrantPermissionRequestU, pbAuthRoleGrantPermissionRequest, wireSlack, grpcMsgMax]⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open Iris.ProofMode EtcdPb in
/-- **`pbAuthRoleGrantPermissionRequestT`'s request model is satisfiable.** -/
theorem pbAuthRoleGrantPermissionRequestT_reqSat : (pbAuthRoleGrantPermissionRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthRoleGrantPermissionRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.AuthRoleGrantPermissionRequest etcdserverpb.AuthRoleGrantPermissionRequest.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthRoleGrantPermissionRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.AuthRoleGrantPermissionRequest etcdserverpb.AuthRoleGrantPermissionRequest.ty), fun l => .rfl⟩, ?_, ?_⟩
  · intro m
    show authRoleGrantPermissionReqSendU (GF := GF) null m ⊢ False
    unfold authRoleGrantPermissionReqSendU
    simp only [pbAuthRoleGrantPermissionReqO_ownC_eq]
    iintro ⟨%c, Hc, -⟩
    unfold authRoleGrantPermissionReqOwnC authRoleGrantPermissionReqOwnP
    icases Hc with ⟨%x, %y, %v, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthRoleGrantPermissionRequestT, pbAuthRoleGrantPermissionRequestU, pbAuthRoleGrantPermissionRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleGrantPermissionRequest) (ty := etcdserverpb.AuthRoleGrantPermissionRequest.ty) l (zero_val etcdserverpb.AuthRoleGrantPermissionRequest))
  simp only [roleGrantPermissionReqTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_permRo
  iintro %o #Ho
  isplitr
  · ipureintro; exact isPanic_intoVal o
  simp [litBody, strctKes, kesσ, envσ, isPanic_intoVal]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hc := authRoleGrantPermissionReqOwnC_intro l _ (some ⟨m.2.ty, m.2.key, m.2.rangeEnd, []⟩) (DFrac.own 1) [] (ufWire_nil _) $$ [Hl  Hu]
  · iframe Hl
    isplitr
    · first | iexact Ho | (unfold optUao; iexact Ho) | (unfold optGrPerm; iexact Ho)
    · iexact Hu
  imod ((show authRoleGrantPermissionReqOwnC l _ ⊢ |={⊤}=> authRoleGrantPermissionReqRoC l _ from authRoleGrantPermissionReqOwnC_freeze l _ ⊤)) $$ Hc with #Hc
  imodintro
  iframe Hs
  isplitl
  · try dsimp only
    unfold authRoleGrantPermissionReqRecvU
    simp only [pbAuthRoleGrantPermissionReqC_roC]
    iexists _
    iframe Hc
    ipureintro
    refine ⟨rfl, ⟨_, rfl, ?_⟩, rfl, Nat.lt_of_le_of_lt (authRoleGrantPermissionReqSize_le _ _ rfl rfl rfl Hw) Hw⟩
    simp only [grpcMsgMax] at Hw; show m.2.key.length < 2 ^ 63 - 1; omega
  · ipureintro; trivial

/-- **`AuthEnableRequest`'s model** (2026-12-23): `pbAuthEnableRequestU`, the message held by its content through protobuf's instance
(sent owned, received frozen), a proved codec, with its store. -/
def pbAuthEnableRequestT : ProtoMsgT GF :=
  { pbAuthEnableRequestU with }

theorem pbAuthEnableRequestT_wireLen_ok :
    ∃ m, (pbAuthEnableRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨(), by simp [pbAuthEnableRequestT, pbAuthEnableRequestU, pbAuthEnableRequest, wireSlack, grpcMsgMax]⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open Iris.ProofMode EtcdPb in
/-- **`pbAuthEnableRequestT`'s request model is satisfiable.** -/
theorem pbAuthEnableRequestT_reqSat : (pbAuthEnableRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthEnableRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.AuthEnableRequest etcdserverpb.AuthEnableRequest.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthEnableRequest, inferInstance, inferInstance, (inferInstance : IntoValTyped etcdserverpb.AuthEnableRequest etcdserverpb.AuthEnableRequest.ty), fun l => .rfl⟩, ?_, ?_⟩
  · intro m
    show authEnableReqSendU (GF := GF) null m ⊢ False
    unfold authEnableReqSendU
    simp only [pbAuthEnableReqO_ownC_eq]
    iintro ⟨%c, Hc, -⟩
    ihave Ha := authEnableReqOwnC_any null c $$ Hc
    unfold authEnableReqAny
    icases Ha with ⟨%v, Hp⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthEnableRequestT, pbAuthEnableRequestU, pbAuthEnableRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthEnableRequest) (ty := etcdserverpb.AuthEnableRequest.ty) l (zero_val etcdserverpb.AuthEnableRequest))
  simp only [authEnableReqTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ, isPanic_intoVal]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hc := authEnableReqOwnC_intro l _ (DFrac.own 1) [] (ufWire_nil _) $$ [Hl  Hu]
  · iframe Hl ; iexact Hu
  imod ((show authEnableReqOwnC l _ ⊢ |={⊤}=> authEnableReqRoC l _ from authEnableReqOwnC_freeze l _ ⊤)) $$ Hc with #Hc
  imodintro
  iframe Hs
  isplitl
  · try dsimp only
    unfold authEnableReqRecvU
    simp only [pbAuthEnableReqC_roC]
    iexists _
    iframe Hc
    ipureintro; exact ⟨rfl, Nat.lt_of_le_of_lt (authEnableReqSize_le _ rfl) (by decide)⟩
  · ipureintro; trivial

/-- **`pbAuthenticateRequest` with its store.** -/
def pbAuthenticateRequestT : ProtoMsgT GF :=
  { pbAuthenticateRequest with }

theorem pbAuthenticateRequestT_reqSat : (pbAuthenticateRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthenticateRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthenticateRequest etcdserverpb.AuthenticateRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthenticateRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthenticateRequest etcdserverpb.AuthenticateRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthenticateRequestT, pbAuthenticateRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthenticateRequestT, pbAuthenticateRequest]
  iintro ⟨Hs, %Hw, Hl⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthenticateRequest)
    (ty := etcdserverpb.AuthenticateRequest.ty) l (zero_val etcdserverpb.AuthenticateRequest))
  simp only [authenticateReqTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HN, HP, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ m.1).dfractional_persist _ $$ HN with #HN
  imodintro
  iframe Hs HP
  isplitr
  · ipureintro; exact Hnn
  iframe HN
  ipureintro; exact Nat.lt_of_le_of_lt (authenticateReqSize_le _ rfl Hw) Hw

theorem pbAuthenticateRequestT_wireLen_ok :
    ∃ m, (pbAuthenticateRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨([], []), by simp [pbAuthenticateRequestT, pbAuthenticateRequest, wireSlack, grpcMsgMax]⟩

/-! ## Replies -/

/-- **`pbAuthUserAddResponse` with its store** (its `send` is the frozen reply, not at `null`, which
`RepSat`'s `send null m ⊢ False` needs). -/
def pbAuthUserAddResponseT : ProtoMsgT GF :=
  { pbAuthUserAddResponse with }

theorem pbAuthUserAddResponseT_repSat : (pbAuthUserAddResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthUserAddResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserAddResponse etcdserverpb.AuthUserAddResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserAddResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserAddResponse etcdserverpb.AuthUserAddResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthUserAddResponseT, pbAuthUserAddResponse]
    unfold EtcdPb.authUserAddRespRoC
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthUserAddResponseT, pbAuthUserAddResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserAddResponse)
    (ty := etcdserverpb.AuthUserAddResponse.ty) l x0)
  simp only [emptyRepTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro -
  iframe Hs

/-- **`pbAuthUserGrantRoleResponse` with its store** (as `pbAuthUserAddResponseT`). -/
def pbAuthUserGrantRoleResponseT : ProtoMsgT GF :=
  { pbAuthUserGrantRoleResponse with }

theorem pbAuthUserGrantRoleResponseT_repSat : (pbAuthUserGrantRoleResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthUserGrantRoleResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserGrantRoleResponse
        etcdserverpb.AuthUserGrantRoleResponse.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserGrantRoleResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserGrantRoleResponse
        etcdserverpb.AuthUserGrantRoleResponse.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthUserGrantRoleResponseT, pbAuthUserGrantRoleResponse]
    unfold EtcdPb.authUserGrantRoleRespRoC
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthUserGrantRoleResponseT, pbAuthUserGrantRoleResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserGrantRoleResponse)
    (ty := etcdserverpb.AuthUserGrantRoleResponse.ty) l x0)
  simp only [emptyRepTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro -
  iframe Hs

/-- **`pbAuthRoleAddResponse` with its store** (as `pbAuthUserAddResponseT`). -/
def pbAuthRoleAddResponseT : ProtoMsgT GF :=
  { pbAuthRoleAddResponse with }

theorem pbAuthRoleAddResponseT_repSat : (pbAuthRoleAddResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthRoleAddResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleAddResponse etcdserverpb.AuthRoleAddResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthRoleAddResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleAddResponse etcdserverpb.AuthRoleAddResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthRoleAddResponseT, pbAuthRoleAddResponse]
    unfold EtcdPb.authRoleAddRespRoC
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthRoleAddResponseT, pbAuthRoleAddResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleAddResponse)
    (ty := etcdserverpb.AuthRoleAddResponse.ty) l x0)
  simp only [emptyRepTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro -
  iframe Hs

/-- **`pbAuthRoleGrantPermissionResponse` with its store** (as `pbAuthUserAddResponseT`). -/
def pbAuthRoleGrantPermissionResponseT : ProtoMsgT GF :=
  { pbAuthRoleGrantPermissionResponse with }

theorem pbAuthRoleGrantPermissionResponseT_repSat :
    (pbAuthRoleGrantPermissionResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthRoleGrantPermissionResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleGrantPermissionResponse
        etcdserverpb.AuthRoleGrantPermissionResponse.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthRoleGrantPermissionResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleGrantPermissionResponse
        etcdserverpb.AuthRoleGrantPermissionResponse.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthRoleGrantPermissionResponseT, pbAuthRoleGrantPermissionResponse]
    unfold EtcdPb.authRoleGrantPermissionRespRoC
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthRoleGrantPermissionResponseT, pbAuthRoleGrantPermissionResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleGrantPermissionResponse)
    (ty := etcdserverpb.AuthRoleGrantPermissionResponse.ty) l x0)
  simp only [emptyRepTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro -
  iframe Hs

/-- **`pbAuthEnableResponse` with its store** (as `pbAuthUserAddResponseT`). -/
def pbAuthEnableResponseT : ProtoMsgT GF :=
  { pbAuthEnableResponse with }

theorem pbAuthEnableResponseT_repSat : (pbAuthEnableResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthEnableResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthEnableResponse etcdserverpb.AuthEnableResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthEnableResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthEnableResponse etcdserverpb.AuthEnableResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthEnableResponseT, pbAuthEnableResponse]
    unfold EtcdPb.authEnableRespRoC
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthEnableResponseT, pbAuthEnableResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthEnableResponse)
    (ty := etcdserverpb.AuthEnableResponse.ty) l x0)
  simp only [emptyRepTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro -
  iframe Hs

/-- **`pbAuthenticateResponse` with its store.** -/
def pbAuthenticateResponseT : ProtoMsgT GF :=
  { pbAuthenticateResponse with }

theorem pbAuthenticateResponseT_repSat : (pbAuthenticateResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthenticateResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthenticateResponse
        etcdserverpb.AuthenticateResponse.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthenticateResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthenticateResponse
        etcdserverpb.AuthenticateResponse.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthenticateResponseT, pbAuthenticateResponse]
    unfold EtcdPb.authenticateRespRoC
    iintro ⟨%c, ⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l m
  change GoString at m
  simp only [pbAuthenticateResponseT, pbAuthenticateResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthenticateResponse)
    (ty := etcdserverpb.AuthenticateResponse.ty) l x0)
  simp only [authenticateRepTree, treeWp, treeWpL]
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, -, HT, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ m).dfractional_persist _ $$ HT with #HT
  imodintro
  iframe Hs
  isplitr
  · ipureintro; exact Hnn
  iframe HT

/-! ## Registrations -/

/-- **`AuthUserAddRequest`'s registration** (stage A: the one model of the Go type
`AuthUserAddRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthUserAddRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthUserAddRequest.ty = some (pbAuthUserAddRequestT (GF := GF))

/-- `pbAuthUserAddRequestT` may be used (registered). -/
theorem pbAuthUserAddRequestT_ok : grpcReqOk (pbAuthUserAddRequestT (GF := GF)) := .of_reg rfl pbAuthUserAddRequestT_reg

/-- **`AuthUserGrantRoleRequest`'s registration** (stage A: the one model of the Go type
`AuthUserGrantRoleRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthUserGrantRoleRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthUserGrantRoleRequest.ty =
      some (pbAuthUserGrantRoleRequestT (GF := GF))

/-- `pbAuthUserGrantRoleRequestT` may be used (registered). -/
theorem pbAuthUserGrantRoleRequestT_ok : grpcReqOk (pbAuthUserGrantRoleRequestT (GF := GF)) := .of_reg rfl pbAuthUserGrantRoleRequestT_reg

/-- **`AuthRoleAddRequest`'s registration** (stage A: the one model of the Go type
`AuthRoleAddRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthRoleAddRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthRoleAddRequest.ty = some (pbAuthRoleAddRequestT (GF := GF))

/-- `pbAuthRoleAddRequestT` may be used (registered). -/
theorem pbAuthRoleAddRequestT_ok : grpcReqOk (pbAuthRoleAddRequestT (GF := GF)) := .of_reg rfl pbAuthRoleAddRequestT_reg

/-- **`AuthRoleGrantPermissionRequest`'s registration** (stage A: the one model of the Go type
`AuthRoleGrantPermissionRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthRoleGrantPermissionRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthRoleGrantPermissionRequest.ty =
      some (pbAuthRoleGrantPermissionRequestT (GF := GF))

/-- `pbAuthRoleGrantPermissionRequestT` may be used (registered). -/
theorem pbAuthRoleGrantPermissionRequestT_ok : grpcReqOk (pbAuthRoleGrantPermissionRequestT (GF := GF)) := .of_reg rfl pbAuthRoleGrantPermissionRequestT_reg

/-- **`AuthEnableRequest`'s registration** (stage A: the one model of the Go type
`AuthEnableRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthEnableRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthEnableRequest.ty = some (pbAuthEnableRequestT (GF := GF))

/-- `pbAuthEnableRequestT` may be used (registered). -/
theorem pbAuthEnableRequestT_ok : grpcReqOk (pbAuthEnableRequestT (GF := GF)) := .of_reg rfl pbAuthEnableRequestT_reg

/-- **`AuthenticateRequest`'s registration** (stage A: the one model of the Go type
`AuthenticateRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthenticateRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthenticateRequest.ty = some (pbAuthenticateRequestT (GF := GF))

/-- `pbAuthenticateRequestT` may be used (registered). -/
theorem pbAuthenticateRequestT_ok : grpcReqOk (pbAuthenticateRequestT (GF := GF)) := .of_reg rfl pbAuthenticateRequestT_reg

/-- **`AuthUserAddResponse`'s registration** (stage A: the one model of the Go type
`AuthUserAddResponse` as a method's reply). -/
axiom pbAuthUserAddResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthUserAddResponse.ty = some (pbAuthUserAddResponseT (GF := GF))

/-- `pbAuthUserAddResponseT` may be used (registered). -/
theorem pbAuthUserAddResponseT_ok : grpcRepOk (pbAuthUserAddResponseT (GF := GF)) := .of_reg rfl pbAuthUserAddResponseT_reg

/-- **`AuthUserGrantRoleResponse`'s registration** (stage A: the one model of the Go type
`AuthUserGrantRoleResponse` as a method's reply). -/
axiom pbAuthUserGrantRoleResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthUserGrantRoleResponse.ty =
      some (pbAuthUserGrantRoleResponseT (GF := GF))

/-- `pbAuthUserGrantRoleResponseT` may be used (registered). -/
theorem pbAuthUserGrantRoleResponseT_ok : grpcRepOk (pbAuthUserGrantRoleResponseT (GF := GF)) := .of_reg rfl pbAuthUserGrantRoleResponseT_reg

/-- **`AuthRoleAddResponse`'s registration** (stage A: the one model of the Go type
`AuthRoleAddResponse` as a method's reply). -/
axiom pbAuthRoleAddResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthRoleAddResponse.ty = some (pbAuthRoleAddResponseT (GF := GF))

/-- `pbAuthRoleAddResponseT` may be used (registered). -/
theorem pbAuthRoleAddResponseT_ok : grpcRepOk (pbAuthRoleAddResponseT (GF := GF)) := .of_reg rfl pbAuthRoleAddResponseT_reg

/-- **`AuthRoleGrantPermissionResponse`'s registration** (stage A: the one model of the Go type
`AuthRoleGrantPermissionResponse` as a method's reply). -/
axiom pbAuthRoleGrantPermissionResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthRoleGrantPermissionResponse.ty =
      some (pbAuthRoleGrantPermissionResponseT (GF := GF))

/-- `pbAuthRoleGrantPermissionResponseT` may be used (registered). -/
theorem pbAuthRoleGrantPermissionResponseT_ok : grpcRepOk (pbAuthRoleGrantPermissionResponseT (GF := GF)) := .of_reg rfl pbAuthRoleGrantPermissionResponseT_reg

/-- **`AuthEnableResponse`'s registration** (stage A: the one model of the Go type
`AuthEnableResponse` as a method's reply). -/
axiom pbAuthEnableResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthEnableResponse.ty = some (pbAuthEnableResponseT (GF := GF))

/-- `pbAuthEnableResponseT` may be used (registered). -/
theorem pbAuthEnableResponseT_ok : grpcRepOk (pbAuthEnableResponseT (GF := GF)) := .of_reg rfl pbAuthEnableResponseT_reg

/-- **`AuthenticateResponse`'s registration** (stage A: the one model of the Go type
`AuthenticateResponse` as a method's reply). -/
axiom pbAuthenticateResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthenticateResponse.ty =
      some (pbAuthenticateResponseT (GF := GF))

/-- `pbAuthenticateResponseT` may be used (registered). -/
theorem pbAuthenticateResponseT_ok : grpcRepOk (pbAuthenticateResponseT (GF := GF)) := .of_reg rfl pbAuthenticateResponseT_reg

end defs

end EtcdGrove
end Perennial

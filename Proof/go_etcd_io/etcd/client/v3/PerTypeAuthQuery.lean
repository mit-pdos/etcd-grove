/-
**Per-type instances: the auth queries' messages at registered types** (#102 item 5, 2026-12-22; as
`PerTypeAuthAdmin.lean`, for `InvAuthQuery.lean`'s models). For each message type, the satisfiability of its model
(`ReqSat` for a request: the store establishes the instance's frozen view from the sender's literal; `RepSat` for a
reply: the store of a frozen reply establishes the visible fields the client reads), `wireLen_ok` for a request, and its
registration.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthQuery
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuthAdmin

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

/-! ## Requests -/

/-- **`pbAuthUserGetRequest` with its store.** -/
def pbAuthUserGetRequestT : ProtoMsgT GF :=
  { pbAuthUserGetRequest with }

theorem pbAuthUserGetRequestT_reqSat : (pbAuthUserGetRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthUserGetRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserGetRequest etcdserverpb.AuthUserGetRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserGetRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserGetRequest etcdserverpb.AuthUserGetRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthUserGetRequestT, pbAuthUserGetRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthUserGetRequestT, pbAuthUserGetRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, %Hw, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserGetRequest)
    (ty := etcdserverpb.AuthUserGetRequest.ty) l (zero_val etcdserverpb.AuthUserGetRequest))
  simp only [authUserGetReqTree, treeWp, treeWpL, isPanic_intoVal]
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
  imod pbMsg_alloc etcdserverpb.AuthUserGetRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  isplitl
  rotate_left
  · ipureintro; exact Hw
  iunfold authUserGetReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold authUserGetReqCells
  iunfold authUserGetReqFields
  isplitr
  · iframe HN
  iframe Hpb
  ipureintro; exact ufWire_nil _

theorem pbAuthUserGetRequestT_wireLen_ok :
    ∃ m, (pbAuthUserGetRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[], []⟩, by simp [pbAuthUserGetRequestT, pbAuthUserGetRequest, authUserGetReqSize, EtcdPb.lenSize, grpcMsgMax]⟩

/-- **`pbAuthUserListRequest` with its store.** -/
def pbAuthUserListRequestT : ProtoMsgT GF :=
  { pbAuthUserListRequest with }

theorem pbAuthUserListRequestT_reqSat : (pbAuthUserListRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthUserListRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserListRequest etcdserverpb.AuthUserListRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserListRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserListRequest etcdserverpb.AuthUserListRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthUserListRequestT, pbAuthUserListRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthUserListRequestT, pbAuthUserListRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, %Hw, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserListRequest)
    (ty := etcdserverpb.AuthUserListRequest.ty) l (zero_val etcdserverpb.AuthUserListRequest))
  simp only [authUserListReqTree, treeWp, treeWpL]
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
  imod pbMsg_alloc etcdserverpb.AuthUserListRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  isplitl
  rotate_left
  · ipureintro; exact Hw
  iunfold authUserListReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold authUserListReqCells
  iunfold authUserListReqFields
  isplitr
  · itrivial
  iframe Hpb
  ipureintro; exact ufWire_nil _

theorem pbAuthUserListRequestT_wireLen_ok :
    ∃ m, (pbAuthUserListRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[]⟩, by simp [pbAuthUserListRequestT, pbAuthUserListRequest, authUserListReqSize, grpcMsgMax]⟩

/-- **`pbAuthRoleGetRequest` with its store.** -/
def pbAuthRoleGetRequestT : ProtoMsgT GF :=
  { pbAuthRoleGetRequest with }

theorem pbAuthRoleGetRequestT_reqSat : (pbAuthRoleGetRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthRoleGetRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleGetRequest etcdserverpb.AuthRoleGetRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthRoleGetRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleGetRequest etcdserverpb.AuthRoleGetRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthRoleGetRequestT, pbAuthRoleGetRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthRoleGetRequestT, pbAuthRoleGetRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, %Hw, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleGetRequest)
    (ty := etcdserverpb.AuthRoleGetRequest.ty) l (zero_val etcdserverpb.AuthRoleGetRequest))
  simp only [authRoleGetReqTree, treeWp, treeWpL, isPanic_intoVal]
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
  imod pbMsg_alloc etcdserverpb.AuthRoleGetRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  isplitl
  rotate_left
  · ipureintro; exact Hw
  iunfold authRoleGetReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold authRoleGetReqCells
  iunfold authRoleGetReqFields
  isplitr
  · iframe HN
  iframe Hpb
  ipureintro; exact ufWire_nil _

theorem pbAuthRoleGetRequestT_wireLen_ok :
    ∃ m, (pbAuthRoleGetRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[], []⟩, by simp [pbAuthRoleGetRequestT, pbAuthRoleGetRequest, authRoleGetReqSize, EtcdPb.lenSize, grpcMsgMax]⟩

/-- **`pbAuthRoleListRequest` with its store.** -/
def pbAuthRoleListRequestT : ProtoMsgT GF :=
  { pbAuthRoleListRequest with }

theorem pbAuthRoleListRequestT_reqSat : (pbAuthRoleListRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthRoleListRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleListRequest etcdserverpb.AuthRoleListRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthRoleListRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleListRequest etcdserverpb.AuthRoleListRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthRoleListRequestT, pbAuthRoleListRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthRoleListRequestT, pbAuthRoleListRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, %Hw, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleListRequest)
    (ty := etcdserverpb.AuthRoleListRequest.ty) l (zero_val etcdserverpb.AuthRoleListRequest))
  simp only [authRoleListReqTree, treeWp, treeWpL]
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
  imod pbMsg_alloc etcdserverpb.AuthRoleListRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  isplitl
  rotate_left
  · ipureintro; exact Hw
  iunfold authRoleListReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold authRoleListReqCells
  iunfold authRoleListReqFields
  isplitr
  · itrivial
  iframe Hpb
  ipureintro; exact ufWire_nil _

theorem pbAuthRoleListRequestT_wireLen_ok :
    ∃ m, (pbAuthRoleListRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[]⟩, by simp [pbAuthRoleListRequestT, pbAuthRoleListRequest, authRoleListReqSize, grpcMsgMax]⟩

/-- **`pbAuthStatusRequest` with its store.** -/
def pbAuthStatusRequestT : ProtoMsgT GF :=
  { pbAuthStatusRequest with }

theorem pbAuthStatusRequestT_reqSat : (pbAuthStatusRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AuthStatusRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthStatusRequest etcdserverpb.AuthStatusRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AuthStatusRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthStatusRequest etcdserverpb.AuthStatusRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAuthStatusRequestT, pbAuthStatusRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAuthStatusRequestT, pbAuthStatusRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, %Hw, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthStatusRequest)
    (ty := etcdserverpb.AuthStatusRequest.ty) l (zero_val etcdserverpb.AuthStatusRequest))
  simp only [authStatusReqTree, treeWp, treeWpL]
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
  imod pbMsg_alloc etcdserverpb.AuthStatusRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  isplitl
  rotate_left
  · ipureintro; exact Hw
  iunfold authStatusReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold authStatusReqCells
  iunfold authStatusReqFields
  isplitr
  · itrivial
  iframe Hpb
  ipureintro; exact ufWire_nil _

theorem pbAuthStatusRequestT_wireLen_ok :
    ∃ m, (pbAuthStatusRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[]⟩, by simp [pbAuthStatusRequestT, pbAuthStatusRequest, authStatusReqSize, grpcMsgMax]⟩

/-! ## Replies -/

/-- A permission's store: a fresh object, its visible fields read-only. -/
theorem treeWp_authRolePerm (k : PermC) (Φ : val → IProp GF) :
    (∀ p : Loc, authRolePermRd p k -∗ Φ #p) ⊢ treeWp (.ptr authpb.Permission.ty (permTree k)) Φ := by
  iintro H
  unfold permTree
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
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨-, HT, HK, HR, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HT with #HT
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HK with #HK
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
  imod ownSlice_persist _ _ _ $$ Hks with #Hks
  imod ownSlice_persist _ _ _ $$ Hrs with #Hrs
  imodintro
  iapply H
  unfold authRolePermRd
  iexists ksl, rsl
  iframe HT HK HR Hks Hrs

/-- **`pbAuthUserGetResponse` with its store.** -/
def pbAuthUserGetResponseT : ProtoMsgT GF :=
  { pbAuthUserGetResponse with }

theorem pbAuthUserGetResponseT_repSat : (pbAuthUserGetResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthUserGetResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserGetResponse etcdserverpb.AuthUserGetResponse.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserGetResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserGetResponse etcdserverpb.AuthUserGetResponse.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show authUserGetRespRoC (GF := GF) null m ⊢ False
    unfold authUserGetRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : AuthUserGetRespC)
  simp only [pbAuthUserGetResponseT, pbAuthUserGetResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserGetResponse) (ty := etcdserverpb.AuthUserGetResponse.ty) l v)
  simp only [authUserGetRespTree, treeWp, treeWpL]
  iapply treeWp_authAdminHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  iapply treeWp_bytes
  iintro %sl %Hsl Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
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
  icases Hl with ⟨-, -, HF, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ sl).dfractional_persist _ $$ HF with #HF
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imodintro
  iframe Hs
  unfold authUserGetRespRd
  isplitr
  · ipureintro; exact Hnn
  iexists sl
  iframe HF Hsl

/-- **`pbAuthUserListResponse` with its store.** -/
def pbAuthUserListResponseT : ProtoMsgT GF :=
  { pbAuthUserListResponse with }

theorem pbAuthUserListResponseT_repSat : (pbAuthUserListResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthUserListResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserListResponse etcdserverpb.AuthUserListResponse.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthUserListResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthUserListResponse etcdserverpb.AuthUserListResponse.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show authUserListRespRoC (GF := GF) null m ⊢ False
    unfold authUserListRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : AuthUserListRespC)
  simp only [pbAuthUserListResponseT, pbAuthUserListResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthUserListResponse) (ty := etcdserverpb.AuthUserListResponse.ty) l v)
  simp only [authUserListRespTree, treeWp, treeWpL]
  iapply treeWp_authAdminHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  iapply treeWp_bytes
  iintro %sl %Hsl Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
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
  icases Hl with ⟨-, -, HF, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ sl).dfractional_persist _ $$ HF with #HF
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imodintro
  iframe Hs
  unfold authUserListRespRd
  isplitr
  · ipureintro; exact Hnn
  iexists sl
  iframe HF Hsl

/-- **`pbAuthRoleGetResponse` with its store.** -/
def pbAuthRoleGetResponseT : ProtoMsgT GF :=
  { pbAuthRoleGetResponse with }

theorem pbAuthRoleGetResponseT_repSat : (pbAuthRoleGetResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthRoleGetResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleGetResponse etcdserverpb.AuthRoleGetResponse.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthRoleGetResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleGetResponse etcdserverpb.AuthRoleGetResponse.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show authRoleGetRespRoC (GF := GF) null m ⊢ False
    unfold authRoleGetRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : AuthRoleGetRespC)
  simp only [pbAuthRoleGetResponseT, pbAuthRoleGetResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleGetResponse) (ty := etcdserverpb.AuthRoleGetResponse.ty) l v)
  simp only [authRoleGetRespTree, treeWp, treeWpL]
  iapply treeWp_authAdminHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  iapply (treeWp_sliceMap (V := Loc) (fun k => .ptr authpb.Permission.ty (permTree k))
    (fun k p => authRolePermRd p k) (fun a Φ => treeWp_authRolePerm a Φ))
  iintro %ps %sl %Hps #Hps Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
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
  icases Hl with ⟨-, -, HF, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ sl).dfractional_persist _ $$ HF with #HF
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imodintro
  iframe Hs
  unfold authRoleGetRespRd
  isplitr
  · ipureintro; exact Hnn
  iexists sl, ps
  iframe HF Hsl Hps

/-- **`pbAuthRoleListResponse` with its store.** -/
def pbAuthRoleListResponseT : ProtoMsgT GF :=
  { pbAuthRoleListResponse with }

theorem pbAuthRoleListResponseT_repSat : (pbAuthRoleListResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthRoleListResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleListResponse etcdserverpb.AuthRoleListResponse.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthRoleListResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthRoleListResponse etcdserverpb.AuthRoleListResponse.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show authRoleListRespRoC (GF := GF) null m ⊢ False
    unfold authRoleListRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : AuthRoleListRespC)
  simp only [pbAuthRoleListResponseT, pbAuthRoleListResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthRoleListResponse) (ty := etcdserverpb.AuthRoleListResponse.ty) l v)
  simp only [authRoleListRespTree, treeWp, treeWpL]
  iapply treeWp_authAdminHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  iapply treeWp_bytes
  iintro %sl %Hsl Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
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
  icases Hl with ⟨-, -, HF, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ sl).dfractional_persist _ $$ HF with #HF
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imodintro
  iframe Hs
  unfold authRoleListRespRd
  isplitr
  · ipureintro; exact Hnn
  iexists sl
  iframe HF Hsl

/-- **`pbAuthStatusResponse` with its store.** -/
def pbAuthStatusResponseT : ProtoMsgT GF :=
  { pbAuthStatusResponse with }

theorem pbAuthStatusResponseT_repSat : (pbAuthStatusResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AuthStatusResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthStatusResponse etcdserverpb.AuthStatusResponse.ty), fun l => .rfl⟩,
    ⟨etcdserverpb.AuthStatusResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AuthStatusResponse etcdserverpb.AuthStatusResponse.ty), fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show authStatusRespRoC (GF := GF) null m ⊢ False
    unfold authStatusRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : AuthStatusRespC)
  simp only [pbAuthStatusResponseT, pbAuthStatusResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AuthStatusResponse) (ty := etcdserverpb.AuthStatusResponse.ty) l v)
  simp only [authStatusRespTree, treeWp, treeWpL]
  iapply treeWp_authAdminHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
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
  icases Hl with ⟨-, -, HE, HR, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HE with #HE
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
  imodintro
  iframe Hs
  unfold authStatusRespRd
  iframe HE HR
  ipureintro; exact Hnn

/-! ## Registrations -/

/-- **`AuthUserGetRequest`'s registration** (stage A: the one model of the Go type
`AuthUserGetRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthUserGetRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthUserGetRequest.ty = some (pbAuthUserGetRequestT (GF := GF))

/-- `pbAuthUserGetRequestT` may be used (registered). -/
theorem pbAuthUserGetRequestT_ok : grpcReqOk (pbAuthUserGetRequestT (GF := GF)) := .of_reg rfl pbAuthUserGetRequestT_reg

/-- **`AuthUserListRequest`'s registration** (stage A: the one model of the Go type
`AuthUserListRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthUserListRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthUserListRequest.ty = some (pbAuthUserListRequestT (GF := GF))

/-- `pbAuthUserListRequestT` may be used (registered). -/
theorem pbAuthUserListRequestT_ok : grpcReqOk (pbAuthUserListRequestT (GF := GF)) := .of_reg rfl pbAuthUserListRequestT_reg

/-- **`AuthRoleGetRequest`'s registration** (stage A: the one model of the Go type
`AuthRoleGetRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthRoleGetRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthRoleGetRequest.ty = some (pbAuthRoleGetRequestT (GF := GF))

/-- `pbAuthRoleGetRequestT` may be used (registered). -/
theorem pbAuthRoleGetRequestT_ok : grpcReqOk (pbAuthRoleGetRequestT (GF := GF)) := .of_reg rfl pbAuthRoleGetRequestT_reg

/-- **`AuthRoleListRequest`'s registration** (stage A: the one model of the Go type
`AuthRoleListRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthRoleListRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthRoleListRequest.ty = some (pbAuthRoleListRequestT (GF := GF))

/-- `pbAuthRoleListRequestT` may be used (registered). -/
theorem pbAuthRoleListRequestT_ok : grpcReqOk (pbAuthRoleListRequestT (GF := GF)) := .of_reg rfl pbAuthRoleListRequestT_reg

/-- **`AuthStatusRequest`'s registration** (stage A: the one model of the Go type
`AuthStatusRequest` as a method's request).
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAuthStatusRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthStatusRequest.ty = some (pbAuthStatusRequestT (GF := GF))

/-- `pbAuthStatusRequestT` may be used (registered). -/
theorem pbAuthStatusRequestT_ok : grpcReqOk (pbAuthStatusRequestT (GF := GF)) := .of_reg rfl pbAuthStatusRequestT_reg

/-- **`AuthUserGetResponse`'s registration** (stage A: the one model of the Go type
`AuthUserGetResponse` as a method's reply). -/
axiom pbAuthUserGetResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthUserGetResponse.ty = some (pbAuthUserGetResponseT (GF := GF))

/-- `pbAuthUserGetResponseT` may be used (registered). -/
theorem pbAuthUserGetResponseT_ok : grpcRepOk (pbAuthUserGetResponseT (GF := GF)) := .of_reg rfl pbAuthUserGetResponseT_reg

/-- **`AuthUserListResponse`'s registration** (stage A: the one model of the Go type
`AuthUserListResponse` as a method's reply). -/
axiom pbAuthUserListResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthUserListResponse.ty = some (pbAuthUserListResponseT (GF := GF))

/-- `pbAuthUserListResponseT` may be used (registered). -/
theorem pbAuthUserListResponseT_ok : grpcRepOk (pbAuthUserListResponseT (GF := GF)) := .of_reg rfl pbAuthUserListResponseT_reg

/-- **`AuthRoleGetResponse`'s registration** (stage A: the one model of the Go type
`AuthRoleGetResponse` as a method's reply). -/
axiom pbAuthRoleGetResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthRoleGetResponse.ty = some (pbAuthRoleGetResponseT (GF := GF))

/-- `pbAuthRoleGetResponseT` may be used (registered). -/
theorem pbAuthRoleGetResponseT_ok : grpcRepOk (pbAuthRoleGetResponseT (GF := GF)) := .of_reg rfl pbAuthRoleGetResponseT_reg

/-- **`AuthRoleListResponse`'s registration** (stage A: the one model of the Go type
`AuthRoleListResponse` as a method's reply). -/
axiom pbAuthRoleListResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthRoleListResponse.ty = some (pbAuthRoleListResponseT (GF := GF))

/-- `pbAuthRoleListResponseT` may be used (registered). -/
theorem pbAuthRoleListResponseT_ok : grpcRepOk (pbAuthRoleListResponseT (GF := GF)) := .of_reg rfl pbAuthRoleListResponseT_reg

/-- **`AuthStatusResponse`'s registration** (stage A: the one model of the Go type
`AuthStatusResponse` as a method's reply). -/
axiom pbAuthStatusResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AuthStatusResponse.ty = some (pbAuthStatusResponseT (GF := GF))

/-- `pbAuthStatusResponseT` may be used (registered). -/
theorem pbAuthStatusResponseT_ok : grpcRepOk (pbAuthStatusResponseT (GF := GF)) := .of_reg rfl pbAuthStatusResponseT_reg

end defs

end EtcdGrove
end Perennial

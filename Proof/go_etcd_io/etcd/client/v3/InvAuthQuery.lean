/-
**The Auth service's queries on the wire** (#102 item 5, 2026-12-22): the `ProtoMsg` models of the requests and
replies of `UserGet`, `UserList`, `RoleGet`, `RoleList` and `AuthStatus`, as `InvAuthAdmin.lean`'s of the
administration requests (coordinator-E's conditions, #101 7906375531): the model, the stored form, the size and the
frozen view are the descriptor-backed protobuf instances' (`etcdserverpb/PbAuth*{Request,Response}.lean`, namespace
`EtcdPb`); only the ownership wrappers are written here. The models are registered once each (`PerTypeAuthQuery.lean`).

- A request's model is its wire content. `send`: the sender's owned struct, the model its field with no unknown fields,
  the struct's unknown fields `nil` (every request is a literal of `clientv3`'s `auth.go`). `recv`: the instance's
  frozen view (`...ReqRoC`).
- A reply's model is its wire content, sent frozen (`...RespRoC`). Unlike an administration request's reply, the client
  reads it: `recv` is the decoded reply's visible field, or fields, read-only (`...RespRd`). Not said: its `Header`, and
  its unknown fields, which the store does not carry.

`authReadOut`: what a query's call returns, at every layer of the client (`authCallOut` with the reply).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RepEncM
public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn
public import Proof.go_etcd_io.etcd.client.v3.InvAuthAdmin
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk errCellOk)

/-! ## The models are countable (a call's queues hold them) -/

attribute [local instance] authAdminHdrCnt

/-- A permission's content is countable (local to this file). -/
@[instance_reducible] def authQueryPermCnt : Pos.Countable PermC :=
  .ofInjective (fun r => Pos.Countable.encode (r.permType, r.key, r.rangeEnd, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

attribute [local instance] authQueryPermCnt

instance AuthUserGetReqC.msgCountable : Pos.Countable AuthUserGetReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.name, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthUserGetRespC.msgCountable : Pos.Countable AuthUserGetRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.roles, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthUserListReqC.msgCountable : Pos.Countable AuthUserListReqC :=
  .ofInjective (fun r => Pos.Countable.encode r.uf)
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthUserListRespC.msgCountable : Pos.Countable AuthUserListRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.users, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthRoleGetReqC.msgCountable : Pos.Countable AuthRoleGetReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.role, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthRoleGetRespC.msgCountable : Pos.Countable AuthRoleGetRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.perm, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthRoleListReqC.msgCountable : Pos.Countable AuthRoleListReqC :=
  .ofInjective (fun r => Pos.Countable.encode r.uf)
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthRoleListRespC.msgCountable : Pos.Countable AuthRoleListRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.roles, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthStatusReqC.msgCountable : Pos.Countable AuthStatusReqC :=
  .ofInjective (fun r => Pos.Countable.encode r.uf)
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AuthStatusRespC.msgCountable : Pos.Countable AuthStatusRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.enabled, r.authRevision, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ## Requests -/

/-- **A `*pb.AuthUserGetRequest`** on the wire (see the file header). -/
def pbAuthUserGetRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthUserGetRequest.ty
  M := AuthUserGetReqC
  tree := authUserGetReqTree
  enc := some authUserGetReqEncM
  send p m := iprop(authUserGetReqOwnC p m ∗ ⌜m.uf = [] ∧ authUserGetReqSize m < grpcMsgMax⌝)
  wireLen := authUserGetReqSize
  recv p m := iprop(authUserGetReqRoC p m ∗ ⌜authUserGetReqSize m < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthUserGetRequest))
  own p := iprop(∃ v : etcdserverpb.AuthUserGetRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthUserListRequest`** on the wire (see the file header). -/
def pbAuthUserListRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthUserListRequest.ty
  M := AuthUserListReqC
  tree := authUserListReqTree
  enc := some authUserListReqEncM
  send p m := iprop(authUserListReqOwnC p m ∗ ⌜m.uf = [] ∧ authUserListReqSize m < grpcMsgMax⌝)
  wireLen := authUserListReqSize
  recv p m := iprop(authUserListReqRoC p m ∗ ⌜authUserListReqSize m < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthUserListRequest))
  own p := iprop(∃ v : etcdserverpb.AuthUserListRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthRoleGetRequest`** on the wire (see the file header). -/
def pbAuthRoleGetRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleGetRequest.ty
  M := AuthRoleGetReqC
  tree := authRoleGetReqTree
  enc := some authRoleGetReqEncM
  send p m := iprop(authRoleGetReqOwnC p m ∗ ⌜m.uf = [] ∧ authRoleGetReqSize m < grpcMsgMax⌝)
  wireLen := authRoleGetReqSize
  recv p m := iprop(authRoleGetReqRoC p m ∗ ⌜authRoleGetReqSize m < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthRoleGetRequest))
  own p := iprop(∃ v : etcdserverpb.AuthRoleGetRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthRoleListRequest`** on the wire (see the file header). -/
def pbAuthRoleListRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleListRequest.ty
  M := AuthRoleListReqC
  tree := authRoleListReqTree
  enc := some authRoleListReqEncM
  send p m := iprop(authRoleListReqOwnC p m ∗ ⌜m.uf = [] ∧ authRoleListReqSize m < grpcMsgMax⌝)
  wireLen := authRoleListReqSize
  recv p m := iprop(authRoleListReqRoC p m ∗ ⌜authRoleListReqSize m < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthRoleListRequest))
  own p := iprop(∃ v : etcdserverpb.AuthRoleListRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthStatusRequest`** on the wire (see the file header). -/
def pbAuthStatusRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthStatusRequest.ty
  M := AuthStatusReqC
  tree := authStatusReqTree
  enc := some authStatusReqEncM
  send p m := iprop(authStatusReqOwnC p m ∗ ⌜m.uf = [] ∧ authStatusReqSize m < grpcMsgMax⌝)
  wireLen := authStatusReqSize
  recv p m := iprop(authStatusReqRoC p m ∗ ⌜authStatusReqSize m < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthStatusRequest))
  own p := iprop(∃ v : etcdserverpb.AuthStatusRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-! ## Replies: what the client reads of a decoded one -/

/-- **The decoded `*pb.AuthUserGetResponse` `p`**, read-only: the user's roles. -/
def authUserGetRespRd (p : Loc) (c : AuthUserGetRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ sl : GoSlice, structFieldRef etcdserverpb.AuthUserGetResponse go!"Roles" p ↦□ sl ∗ sl ↦*□ c.roles)

instance authUserGetRespRd_persistent (p : Loc) (c : AuthUserGetRespC) : Persistent (authUserGetRespRd (GF := GF) p c) := by
  unfold authUserGetRespRd; infer_instance

/-- **The decoded `*pb.AuthUserListResponse` `p`**, read-only: the users' names. -/
def authUserListRespRd (p : Loc) (c : AuthUserListRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ sl : GoSlice, structFieldRef etcdserverpb.AuthUserListResponse go!"Users" p ↦□ sl ∗ sl ↦*□ c.users)

instance authUserListRespRd_persistent (p : Loc) (c : AuthUserListRespC) : Persistent (authUserListRespRd (GF := GF) p c) := by
  unfold authUserListRespRd; infer_instance

/-- **A decoded permission `p`**, read-only: its type, key and range end. -/
def authRolePermRd (p : Loc) (k : PermC) : IProp GF :=
  iprop(∃ ks es : GoSlice,
    structFieldRef authpb.Permission go!"PermType" p ↦□ k.permType ∗
    structFieldRef authpb.Permission go!"Key" p ↦□ ks ∗ ks ↦*□ k.key ∗
    structFieldRef authpb.Permission go!"RangeEnd" p ↦□ es ∗ es ↦*□ k.rangeEnd)

instance authRolePermRd_persistent (p : Loc) (k : PermC) : Persistent (authRolePermRd (GF := GF) p k) := by
  unfold authRolePermRd; infer_instance

/-- **The decoded `*pb.AuthRoleGetResponse` `p`**, read-only: the role's permissions, each a fresh object. -/
def authRoleGetRespRd (p : Loc) (c : AuthRoleGetRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.AuthRoleGetResponse go!"Perm" p ↦□ sl ∗ sl ↦*□ ps ∗
    [∗list] k;x ∈ c.perm;ps, authRolePermRd x k)

instance authRoleGetRespRd_persistent (p : Loc) (c : AuthRoleGetRespC) : Persistent (authRoleGetRespRd (GF := GF) p c) := by
  unfold authRoleGetRespRd; infer_instance

/-- **The decoded `*pb.AuthRoleListResponse` `p`**, read-only: the roles' names. -/
def authRoleListRespRd (p : Loc) (c : AuthRoleListRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ sl : GoSlice, structFieldRef etcdserverpb.AuthRoleListResponse go!"Roles" p ↦□ sl ∗ sl ↦*□ c.roles)

instance authRoleListRespRd_persistent (p : Loc) (c : AuthRoleListRespC) : Persistent (authRoleListRespRd (GF := GF) p c) := by
  unfold authRoleListRespRd; infer_instance

/-- **The decoded `*pb.AuthStatusResponse` `p`**, read-only: whether auth is on, and the auth revision. -/
def authStatusRespRd (p : Loc) (c : AuthStatusRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthStatusResponse go!"Enabled" p ↦□ c.enabled ∗
    structFieldRef etcdserverpb.AuthStatusResponse go!"AuthRevision" p ↦□ c.authRevision)

instance authStatusRespRd_persistent (p : Loc) (c : AuthStatusRespC) : Persistent (authStatusRespRd (GF := GF) p c) := by
  unfold authStatusRespRd; infer_instance

/-! ## Replies -/

/-- **A `*pb.AuthUserGetResponse`** on the wire: sent frozen; the client reads `authUserGetRespRd`. -/
def pbAuthUserGetResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthUserGetResponse.ty
  M := AuthUserGetRespC
  tree := authUserGetRespTree
  enc := some authUserGetRepEncM
  send := authUserGetRespRoC
  recv := authUserGetRespRd
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthUserGetResponse))
  own p := iprop(∃ v : etcdserverpb.AuthUserGetResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthUserListResponse`** on the wire: sent frozen; the client reads `authUserListRespRd`. -/
def pbAuthUserListResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthUserListResponse.ty
  M := AuthUserListRespC
  tree := authUserListRespTree
  enc := some authUserListRepEncM
  send := authUserListRespRoC
  recv := authUserListRespRd
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthUserListResponse))
  own p := iprop(∃ v : etcdserverpb.AuthUserListResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthRoleGetResponse`** on the wire: sent frozen; the client reads `authRoleGetRespRd`. -/
def pbAuthRoleGetResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleGetResponse.ty
  M := AuthRoleGetRespC
  tree := authRoleGetRespTree
  enc := some authRoleGetRepEncM
  send := authRoleGetRespRoC
  recv := authRoleGetRespRd
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthRoleGetResponse))
  own p := iprop(∃ v : etcdserverpb.AuthRoleGetResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthRoleListResponse`** on the wire: sent frozen; the client reads `authRoleListRespRd`. -/
def pbAuthRoleListResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleListResponse.ty
  M := AuthRoleListRespC
  tree := authRoleListRespTree
  enc := some authRoleListRepEncM
  send := authRoleListRespRoC
  recv := authRoleListRespRd
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthRoleListResponse))
  own p := iprop(∃ v : etcdserverpb.AuthRoleListResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthStatusResponse`** on the wire: sent frozen; the client reads `authStatusRespRd`. -/
def pbAuthStatusResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthStatusResponse.ty
  M := AuthStatusRespC
  tree := authStatusRespTree
  enc := some authStatusRepEncM
  send := authStatusRespRoC
  recv := authStatusRespRd
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AuthStatusResponse))
  own p := iprop(∃ v : etcdserverpb.AuthStatusResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-! ## What a query's call returns -/

/-- **What a call of an auth query returns** to the client (every layer's postcondition, as `authCallOut`): `nil`, with
the decoded reply `m` (`Rep.recv`) and the run's knowledge `Q m` of it; or a client error that grpc's `status` accepts
(`statusErrOk`) and no response. -/
def authReadOut (Rep : ProtoMsg GF) (Q : Rep.M → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : Rep.M, Rep.recv resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

end defs

end EtcdGrove
end Perennial

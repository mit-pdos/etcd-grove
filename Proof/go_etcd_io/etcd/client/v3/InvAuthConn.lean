/-
**The client's Auth API over gRPC** (the auth plan's E2h, 2026-10-26): the vocabulary of the
admin calls `examples/lib/authwork`'s `SetUp` makes (`client/v3/auth.go`'s `authClient`, `retry.go`'s
`retryAuthClient`, the generated stub `api/etcdserverpb/rpc_grpc.pb.go`'s `authClient`), the
shape of the KV path's (`InvKVConn.lean`). Lean-first (no Rocq counterpart); the design is in
`notes/decisions.md`, "E2h of the auth plan".

**Messages** (`ProtoMsg` instances): a request's model is what its wire message carries
(`UserAddW`: the name and the password; a grant: the user and the role; a role's name; a
permission grant: the role's name and the permission `auth.PermW`; `AuthEnable`: nothing), the
sender's message the owned struct (its `Options`, its `Perm`, read-only), the decoded copy the
auth store's own predicates (`auth.userGrantRoleReqIs`, `auth.roleAddReqIs`,
`auth.roleGrantPermissionReqIs`, `auth/Requests.lean`), what the server's handlers read; a decoded
`*AuthUserAddRequest` its name and options read-only and (E3za, `recvOwn`) its `Password` and
`HashedPassword` the handler's own: `EtcdServer.UserAdd` replaces the password by its hash. A
response's model is nothing (`Unit`): `SetUp` reads none of the replies.

**The calls** are specified, as the KV calls, for any spec `Spec` the server registered for the
method (`isGrpcRpcs addr method Spec`) and any caller's postcondition `Q`, with a persistent
precondition `□ ▷ Spec m Q` (the retry interceptor's contract for any number of attempts,
`etcdInterceptorOk`): an admin request may be delivered several times (the interceptor resends a
call that failed before it was sent, or with an expired token), so the client asks nothing of
the server's spec but that it can be run again (D29's write-once mode is the KV methods' only,
`kvMethod`). What the server's Auth service guarantees is the spec `Spec`: a premise of the
callers (`examples/lib/authwork`'s `SetUp`), for the server's side to discharge
(`notes/decisions.md`, "E2h of the auth plan").

**The objects**: `authStubAt ac conn` (the generated `*authClient` on `conn`), `retryAuthAt rac
conn` (a `*retryAuthClient` over one), `authObjAt api addr` (the client's `*authClient` over one,
with its call options: what `NewAuth` returns, the client's `Auth` field, `isNewClient`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.server.v3.auth.Requests
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk statusErrOk_nil errCellOk errCellOk_nil)

section errBack
variable {GF : BundledGFunctors}

/-- **A fire-once call's error outcome, the caller's resource `U` given back after a refusal** (#101 item 6,
2026-12-22): the outcome `Ψe` at every description `d`, and where `d` is a refusal (`refusalDescs`: the descriptions
after which the client's retry interceptor sends a write again) with `U`, not spent. Under one `▷`: the server takes
`U` out of an invariant. At another description the call may have been applied, and `U` is not given back. A caller
takes it by `∧` with its success outcome (the call has one outcome). Heap-free: the same at every machine. -/
def adminErrBack (U : IProp GF) (Ψe : GoString → IProp GF) : IProp GF :=
  iprop(∀ d, (⌜d ∈ go_etcd_io.etcd.cache.v3.refusalDescs⌝ -∗ ▷ U) -∗ Ψe d)

open Iris.ProofMode in
/-- A caller that wants nothing back has it, beside its success outcome `A`. -/
theorem adminErrBack_of_all (A U : IProp GF) (Ψe : GoString → IProp GF) :
    A ∗ □ (∀ d, Ψe d) ⊢ A ∧ adminErrBack U Ψe := by
  unfold adminErrBack
  iintro ⟨HA, #H⟩
  isplit
  · iexact HA
  · iintro %d -
    iapply H

end errBack

section model

/-- A `*pb.AuthUserAddRequest` as the wire carries it: the user's name and password. -/
structure UserAddW where
  name : GoString
  pw : GoString

instance UserAddW.msgCountable : Pos.Countable UserAddW :=
  .ofInjective (fun r => Pos.Countable.encode (r.name, r.pw))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance auth.PermW.msgCountable : Pos.Countable auth.PermW :=
  .ofInjective (fun r => Pos.Countable.encode (r.ty, r.key, r.rangeEnd))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

end model

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The Auth service's messages -/

/-- The `Options` of a user addition the client sends: a read-only `UserAddOptions` with
`NoPassword` false (`auth.go`'s `UserAdd`). -/
def userOptsFalse (o : Loc) : IProp GF := auth.userOptsAt o false

instance userOptsFalse_persistent (o : Loc) : Persistent (userOptsFalse (GF := GF) o) := by
  unfold userOptsFalse auth.userOptsAt; infer_instance

/-! ### The messages' stored forms (moved here from the `PerType*` files at phase 7 S2's
interface, 2026-11-24: a `ProtoMsg` holds its `tree`) -/

/-- **The store of a user addition's `Options`**: a fresh empty `UserAddOptions` (`NoPassword`
false, as etcd's client sends it; see the file header). -/
def userOptsTree : VTree :=
  .ptr authpb.UserAddOptions.ty (.strct authpb.UserAddOptions.ty [] [])

/-- **The store of a user addition**: its name and password (`HashedPassword` empty, as the
client sends it), its `Options`. -/
def userAddReqTree (m : UserAddW) : VTree :=
  .strct etcdserverpb.AuthUserAddRequest.ty
    [(go!"Name", go.string), (go!"Password", go.string),
     (go!"Options", go.GoType.PointerType authpb.UserAddOptions.ty)]
    [.leaf #m.name, .leaf #m.pw, userOptsTree]

/-- **The store of a role grant to a user**: the user and the role. -/
def userGrantRoleReqTree (m : GoString × GoString) : VTree :=
  .strct etcdserverpb.AuthUserGrantRoleRequest.ty
    [(go!"User", go.string), (go!"Role", go.string)] [.leaf #m.1, .leaf #m.2]

/-- **The store of a role addition**: the role's name. -/
def roleAddReqTree (m : GoString) : VTree :=
  .strct etcdserverpb.AuthRoleAddRequest.ty [(go!"Name", go.string)] [.leaf #m]

/-- **The store of a wire permission**: a fresh `Permission` holding its type, its key and range
end (`nil` if empty). -/
def permWTree (w : auth.PermW) : VTree :=
  .ptr authpb.Permission.ty (.strct authpb.Permission.ty
    [(go!"PermType", authpb.Permission_Type.ty), (go!"Key", go.GoType.SliceType go.byte),
     (go!"RangeEnd", go.GoType.SliceType go.byte)]
    [.leaf #w.ty, bytesTree go.byte w.key, bytesTree go.byte w.rangeEnd])

/-- **The store of a permission grant to a role**: the role's name and the permission (always
present: the sender's is not nil). -/
def roleGrantPermissionReqTree (m : GoString × auth.PermW) : VTree :=
  .strct etcdserverpb.AuthRoleGrantPermissionRequest.ty
    [(go!"Name", go.string), (go!"Perm", go.GoType.PointerType authpb.Permission.ty)]
    [.leaf #m.1, permWTree m.2]

/-- **The store of an auth enable request**: nothing. -/
def authEnableReqTree (_ : Unit) : VTree :=
  .strct etcdserverpb.AuthEnableRequest.ty [] []

/-- **The store of a reply the client does not read**: nothing (its `Header` left `nil`: the model
does not hold it; see the file header). -/
def emptyRepTree (ty : go.GoType) (_ : Unit) : VTree := .strct ty [] []

/-- **A `*pb.AuthUserAddRequest`** on the wire (see the file header). -/
def pbAuthUserAddRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthUserAddRequest.ty
  M := UserAddW
  tree := userAddReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthUserAddRequest, inp ↦ req ∗
    ⌜req.Name' = m.name ∧ req.Password' = m.pw ∧ req.HashedPassword' = [] ∧
      req.unknownFields' = slice.nil⌝ ∗
    userOptsFalse req.Options')
  wireLen m := m.name.length + m.pw.length + wireSlack
  recv r m := iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserAddRequest go!"Name" r ↦□ m.name ∗
    (∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthUserAddRequest r u) ∗
    ∃ o : Loc, structFieldRef etcdserverpb.AuthUserAddRequest go!"Options" r ↦□ o ∗ userOptsFalse o)
  recv_persistent _ _ := inferInstance
  recvOwn r m := iprop(structFieldRef etcdserverpb.AuthUserAddRequest go!"Password" r ↦ m.pw ∗
    structFieldRef etcdserverpb.AuthUserAddRequest go!"HashedPassword" r ↦ ([] : GoString))
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserAddRequest))
  own l := iprop(∃ v : etcdserverpb.AuthUserAddRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthUserGrantRoleRequest`** on the wire: the user and the role. -/
def pbAuthUserGrantRoleRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthUserGrantRoleRequest.ty
  M := GoString × GoString
  tree := userGrantRoleReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthUserGrantRoleRequest, inp ↦ req ∗
    ⌜req.User' = m.1 ∧ req.Role' = m.2 ∧ req.unknownFields' = slice.nil⌝)
  wireLen m := m.1.length + m.2.length + wireSlack
  recv r m := iprop(auth.userGrantRoleReqIs r m.1 m.2 ∗ ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthUserGrantRoleRequest r u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserGrantRoleRequest))
  own l := iprop(∃ v : etcdserverpb.AuthUserGrantRoleRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthRoleAddRequest`** on the wire: the role's name. -/
def pbAuthRoleAddRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleAddRequest.ty
  M := GoString
  tree := roleAddReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthRoleAddRequest, inp ↦ req ∗
    ⌜req.Name' = m ∧ req.unknownFields' = slice.nil⌝)
  wireLen m := m.length + wireSlack
  recv r m := iprop(auth.roleAddReqIs r m ∗ ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthRoleAddRequest r u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleAddRequest))
  own l := iprop(∃ v : etcdserverpb.AuthRoleAddRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthRoleGrantPermissionRequest`** on the wire: the role's name and the permission
(its type as the `int32` the message carries, its key and range end). -/
def pbAuthRoleGrantPermissionRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleGrantPermissionRequest.ty
  M := GoString × auth.PermW
  tree := roleGrantPermissionReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthRoleGrantPermissionRequest, inp ↦ req ∗
    ⌜req.Name' = m.1 ∧ req.unknownFields' = slice.nil⌝ ∗ auth.ownPermW req.Perm' m.2)
  wireLen m := m.1.length + m.2.key.length + m.2.rangeEnd.length + wireSlack
  recv r m := iprop(auth.roleGrantPermissionReqIs r m.1 (some m.2) ∗ ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthRoleGrantPermissionRequest r u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionRequest))
  own l := iprop(∃ v : etcdserverpb.AuthRoleGrantPermissionRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthEnableRequest`** on the wire: nothing. Received (kvscw-r1d, 2026-12-06): not nil, and its hidden
`unknownFields` read-only at some value (the decoder's fresh struct; `proto.Marshal` copies them when the server
proposes the request, `proto.MarshalIRR`, `notes/axiom-review/marshalirr-uf.md`). -/
def pbAuthEnableRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthEnableRequest.ty
  M := Unit
  tree := authEnableReqTree
  send inp _ := iprop(∃ req : etcdserverpb.AuthEnableRequest, inp ↦ req ∗
    ⌜req.unknownFields' = slice.nil⌝)
  wireLen _ := wireSlack
  recv r _ := iprop(⌜r ≠ null⌝ ∗ ∃ (u : List w8) (us : GoSlice),
    r.[etcdserverpb.AuthEnableRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthEnableRequest))
  own l := iprop(∃ v : etcdserverpb.AuthEnableRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthUserAddResponse`** on the wire: nothing the client reads. The sender's is the
frozen reply, without unknown fields: grpc's `Marshal` reads the whole message after the handler returns, so a
handler that keeps writing it must not meet this `send` (`⌜l ≠ null⌝`, until 2026-12-22, let it: a Go panic,
`notes/axiom-review/send-weak.md`). -/
def pbAuthUserAddResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthUserAddResponse.ty
  M := Unit
  tree := emptyRepTree etcdserverpb.AuthUserAddResponse.ty
  send l _ := iprop(∃ c : EtcdPb.AuthUserAddRespC, EtcdPb.authUserAddRespRoC l c ∗ ⌜c.uf = []⌝)
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserAddResponse))
  own l := iprop(∃ v : etcdserverpb.AuthUserAddResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- `pbAuthUserAddResponse`: a type etcd's log interceptor does not read. -/
theorem pbAuthUserAddResponse_notKv : ¬ kvRespTy (pbAuthUserAddResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAuthUserAddResponse, etcdserverpb.AuthUserAddResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **A `*pb.AuthUserGrantRoleResponse`** on the wire: nothing the client reads. -/
def pbAuthUserGrantRoleResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthUserGrantRoleResponse.ty
  M := Unit
  tree := emptyRepTree etcdserverpb.AuthUserGrantRoleResponse.ty
  send l _ := iprop(∃ c : EtcdPb.AuthUserGrantRoleRespC, EtcdPb.authUserGrantRoleRespRoC l c ∗ ⌜c.uf = []⌝)
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserGrantRoleResponse))
  own l := iprop(∃ v : etcdserverpb.AuthUserGrantRoleResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- `pbAuthUserGrantRoleResponse`: a type etcd's log interceptor does not read. -/
theorem pbAuthUserGrantRoleResponse_notKv : ¬ kvRespTy (pbAuthUserGrantRoleResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAuthUserGrantRoleResponse, etcdserverpb.AuthUserGrantRoleResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **A `*pb.AuthRoleAddResponse`** on the wire: nothing the client reads. -/
def pbAuthRoleAddResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleAddResponse.ty
  M := Unit
  tree := emptyRepTree etcdserverpb.AuthRoleAddResponse.ty
  send l _ := iprop(∃ c : EtcdPb.AuthRoleAddRespC, EtcdPb.authRoleAddRespRoC l c ∗ ⌜c.uf = []⌝)
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleAddResponse))
  own l := iprop(∃ v : etcdserverpb.AuthRoleAddResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- `pbAuthRoleAddResponse`: a type etcd's log interceptor does not read. -/
theorem pbAuthRoleAddResponse_notKv : ¬ kvRespTy (pbAuthRoleAddResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAuthRoleAddResponse, etcdserverpb.AuthRoleAddResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **A `*pb.AuthRoleGrantPermissionResponse`** on the wire: nothing the client reads. -/
def pbAuthRoleGrantPermissionResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleGrantPermissionResponse.ty
  M := Unit
  tree := emptyRepTree etcdserverpb.AuthRoleGrantPermissionResponse.ty
  send l _ := iprop(∃ c : EtcdPb.AuthRoleGrantPermissionRespC, EtcdPb.authRoleGrantPermissionRespRoC l c ∗ ⌜c.uf = []⌝)
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionResponse))
  own l := iprop(∃ v : etcdserverpb.AuthRoleGrantPermissionResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- `pbAuthRoleGrantPermissionResponse`: a type etcd's log interceptor does not read. -/
theorem pbAuthRoleGrantPermissionResponse_notKv : ¬ kvRespTy (pbAuthRoleGrantPermissionResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAuthRoleGrantPermissionResponse, etcdserverpb.AuthRoleGrantPermissionResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **A `*pb.AuthEnableResponse`** on the wire: nothing the client reads. -/
def pbAuthEnableResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthEnableResponse.ty
  M := Unit
  tree := emptyRepTree etcdserverpb.AuthEnableResponse.ty
  send l _ := iprop(∃ c : EtcdPb.AuthEnableRespC, EtcdPb.authEnableRespRoC l c ∗ ⌜c.uf = []⌝)
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthEnableResponse))
  own l := iprop(∃ v : etcdserverpb.AuthEnableResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- `pbAuthEnableResponse`: a type etcd's log interceptor does not read. -/
theorem pbAuthEnableResponse_notKv : ¬ kvRespTy (pbAuthEnableResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAuthEnableResponse, etcdserverpb.AuthEnableResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-! ## What an admin call returns -/

/-- **What a unary admin call returns** to the client (every layer's postcondition: the stub's,
the retry client's, the `*authClient`'s): `nil` with the run's knowledge `Q ()`; or a client error
that grpc's `status` accepts (`statusErrOk`) and no response (as `putCallOut`). -/
def authCallOut (Q : Unit → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ Q ()) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

/-! ## The objects -/

/-- **The generated stub `ac`** (`*etcdserverpb.authClient`) on the connection `conn`. -/
def authStubAt (ac conn : Loc) : IProp GF :=
  iprop(structFieldRef etcdserverpb.authClient go!"cc" ac ↦□
    (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ClientConn.ty) #conn :
      GoInterface))

instance authStubAt_persistent (ac conn : Loc) : Persistent (authStubAt (GF := GF) ac conn) := by
  unfold authStubAt; infer_instance

/-- **The `*retryAuthClient` `rac`** over a stub on `conn`. -/
def retryAuthAt (rac conn : Loc) : IProp GF :=
  iprop(∃ ac : Loc, structFieldRef go_etcd_io.etcd.client.v3.retryAuthClient go!"ac" rac ↦□
      (interface.mkOk (go.GoType.PointerType etcdserverpb.authClient.ty) #ac : GoInterface) ∗
    authStubAt ac conn)

instance retryAuthAt_persistent (rac conn : Loc) : Persistent (retryAuthAt (GF := GF) rac conn) := by
  unfold retryAuthAt; infer_instance

/-- **The client's `*authClient` `api`** (what `NewAuth` returns) over a `*retryAuthClient` on a
connection to the server at `addr`, with the client's call options. -/
def authObjAt (api : Loc) (addr : List GoString) : IProp GF :=
  iprop(∃ (rac conn : Loc) (sl : GoSlice),
    structFieldRef go_etcd_io.etcd.client.v3.authClient go!"remote" api ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryAuthClient.ty) #rac :
        GoInterface) ∗
    retryAuthAt rac conn ∗ isEtcdConn conn addr ∗
    structFieldRef go_etcd_io.etcd.client.v3.authClient go!"callOpts" api ↦□ sl ∗ callOptsAt sl)

instance authObjAt_persistent (api : Loc) (addr : List GoString) :
    Persistent (authObjAt (GF := GF) api addr) := by
  unfold authObjAt; infer_instance

/-- **The `*authClient` `api` over the connection `conn`** (5b): `authObjAt`'s, with the connection
named, which a metadata-indexed call's precondition speaks of (`attemptPre`), as `kvObjAtC`. -/
def authObjAtC (api conn : Loc) (addr : List GoString) : IProp GF :=
  iprop(∃ (rac : Loc) (sl : GoSlice),
    structFieldRef go_etcd_io.etcd.client.v3.authClient go!"remote" api ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryAuthClient.ty) #rac :
        GoInterface) ∗
    retryAuthAt rac conn ∗ isEtcdConn conn addr ∗
    structFieldRef go_etcd_io.etcd.client.v3.authClient go!"callOpts" api ↦□ sl ∗ callOptsAt sl)

instance authObjAtC_persistent (api conn : Loc) (addr : List GoString) :
    Persistent (authObjAtC (GF := GF) api conn addr) := by
  unfold authObjAtC; infer_instance

/-- An `*authClient` over a named connection is one over some connection. -/
theorem authObjAt_of_C (api conn : Loc) (addr : List GoString) :
    authObjAtC (GF := GF) api conn addr ⊢ authObjAt api addr := by
  unfold authObjAt authObjAtC
  iintro ⟨%rac, %sl, H⟩
  iexists rac, conn, sl
  iexact H

end defs

end EtcdGrove
end Perennial

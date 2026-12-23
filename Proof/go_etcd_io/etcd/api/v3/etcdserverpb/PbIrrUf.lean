/-
**Every level's unknown fields of a decoded `InternalRaftRequest`, read-only** (#81 F7, 2026-12-05): `irrUfRo l c`,
the request at `l` whose content is `c`, each of its messages' hidden `unknownFields` (the request's own, each present
sub-message's, and their nested messages': a transaction's comparisons and operations, recursively, a lease
checkpoint request's checkpoints, a user's options, a role's permission, a member's attributes) persisted at that
level's bytes in `c`, following the pointers from `l`; an absent level's pointer is nil (#81 F8), so `c`'s shape is
the memory's.

What it is for: `InternalRaftStringer.String()`, which the server's warnings `txn.WarnOfExpensiveRequest` and
`WarnOfFailedRequest` evaluate, formats the request and its nested messages with prototext (`EmitUnknown`), which reads
each formatted level's unknown fields and panics on malformed bytes (`nonissues/etcd-internal-raft-stringer-nil-nested.md`,
F7). Their trust-boundary specs take this view (through `apply.irrUfIs`) with the pure `irrUfValid c` (each level's
bytes parse as protowire fields at its schema): the request as decoded. The decoder gives both: its post
`irrDecSt l c` owns every level's unknown fields at `c`'s (`apply.irrDecSt_is` persists them), and
`irrDecodeC_valid` proves `irrUfValid`.

Each level is `pbUfRo`, protobuf's `pbMsg`'s middle conjunct (`pbMsg_ufRo`, `PbIrrElim.lean`), so a frozen level gives it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequestWire
public import GeneratedProof.go_etcd_io.etcd.api.v3.etcdserverpb
public import GeneratedProof.go_etcd_io.etcd.api.v3.authpb
public import GeneratedProof.go_etcd_io.etcd.api.v3.membershippb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The unknown fields of the message at `l` of Go struct `T`, read-only at `uf`.** -/
def pbUfRo (T : Type) (l : Loc) (uf : List w8) : IProp GF :=
  iprop(∃ us : GoSlice, l.[T, go!"unknownFields"] ↦□ us ∗ us ↦*□ uf)

instance pbUfRo_persistent (T : Type) (l : Loc) (uf : List w8) : Persistent (pbUfRo (GF := GF) T l uf) := by
  unfold pbUfRo; infer_instance

/-- **The hidden `state` cell of the message at `l` of Go struct `T` is shared**: some invariant holds it, whatever its
value (`P` is the rest of that invariant). So anyone may read and write it atomically at any time, as protobuf's
`ProtoReflect` does on every use: it loads the message's type information from `state` and stores it if it is not
set. Which invariant is left open, because the messages keep the cell in different ones (`pbMsg`'s,
`auth.userOptsIs`'s, `auth.ownPermW`'s), all with the size cache. -/
def pbStateInv (T : Type) (l : Loc) : IProp GF :=
  iprop(∃ (N : Namespace) (P : IProp GF), inv N iprop(
    (∃ st : google_golang_org.protobuf.internal.impl.MessageState, l.[T, go!"state"] ↦ st) ∗ P))

instance pbStateInv_persistent (T : Type) (l : Loc) : Persistent (pbStateInv (GF := GF) T l) := by
  unfold pbStateInv; infer_instance

/-- **What prototext touches of the message at `l` besides its exported fields**: its unknown fields, read-only at
`uf` (`pbUfRo`), and its `state` cell, shared (`pbStateInv`). -/
def pbLvRo (T : Type) (l : Loc) (uf : List w8) : IProp GF :=
  iprop(pbUfRo T l uf ∗ pbStateInv T l)

instance pbLvRo_persistent (T : Type) (l : Loc) (uf : List w8) : Persistent (pbLvRo (GF := GF) T l uf) := by
  unfold pbLvRo; infer_instance

theorem pbLvRo_ufRo (T : Type) (l : Loc) (uf : List w8) : pbLvRo (GF := GF) T l uf ⊢ pbUfRo T l uf := by
  unfold pbLvRo
  iintro ⟨H, -⟩
  iexact H

/-- **A message's nil `unknownFields` cell, read-only**: its unknown fields read-only at `[]` (a message the program
allocates, or a decoder's fresh zero struct: a nil slice no one else holds). -/
theorem pbUfRo_of_nil (T : Type) (l : Loc) :
    (l.[T, go!"unknownFields"] ↦□ (slice.nil : GoSlice)) ⊢ pbUfRo (GF := GF) T l [] := by
  iintro #HU
  ihave #HUn := ownSlice_nil (V := w8) (GF := GF) DfracDiscarded
  unfold pbUfRo
  iexists _
  iframe HU HUn

theorem pbUfRo_of_eq_nil (T : Type) (l : Loc) (s : GoSlice) (hs : s = slice.nil) :
    (l.[T, go!"unknownFields"] ↦□ s) ⊢ pbUfRo (GF := GF) T l [] := by
  subst hs; exact pbUfRo_of_nil T l

/-- An optional sub-message's tree `U`; if absent, its pointer nil (#81 F8: so the content's shape is the memory's,
including where `irrOfC` forgets a level's presence). -/
def optUfRo {C : Type} (U : Loc → C → IProp GF) (p : Loc) : Option C → IProp GF
  | none => iprop(⌜p = null⌝)
  | some x => U p x

theorem optUfRo_pers {C : Type} (U : Loc → C → IProp GF) (hU : ∀ p x, Persistent (U p x)) (p : Loc)
    (o : Option C) : Persistent (optUfRo U p o) := by
  cases o
  · unfold optUfRo; infer_instance
  · unfold optUfRo; exact hU p _

instance optUfRo_persistent {C : Type} (U : Loc → C → IProp GF) [∀ p x, Persistent (U p x)] (p : Loc)
    (o : Option C) : Persistent (optUfRo U p o) :=
  optUfRo_pers U (fun _ _ => inferInstance) p o

/-! ## A transaction's levels -/

mutual
/-- A `RequestOp`: its own unknown fields and its member's. -/
def reqOpUfRo (l : Loc) : ReqOpC → IProp GF
  | ⟨o, uf⟩ => iprop(pbUfRo etcdserverpb.RequestOp l uf ∗
      ∃ iv : GoInterface, l.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv ∗ reqOpUUfRo iv o)
/-- A `RequestOp`'s member, in its oneof wrapper; if none, the interface nil (#81 F8). -/
def reqOpUUfRo (iv : GoInterface) : Option ReqOpU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.range r) => iprop(∃ w q : Loc,
      ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w⌝ ∗
      w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦□ q ∗ pbUfRo etcdserverpb.RangeRequest q r.uf)
  | some (.put r) => iprop(∃ w q : Loc,
      ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w⌝ ∗
      w.[etcdserverpb.RequestOp_RequestPut, go!"RequestPut"] ↦□ q ∗ pbUfRo etcdserverpb.PutRequest q r.uf)
  | some (.delRange r) => iprop(∃ w q : Loc,
      ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w⌝ ∗
      w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦□ q ∗
      pbUfRo etcdserverpb.DeleteRangeRequest q r.uf)
  | some (.txn t) => iprop(∃ w q : Loc,
      ⌜iv = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w⌝ ∗
      w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦□ q ∗ txnReqUfRo q t)
/-- **A `TxnRequest`**: its own unknown fields, each comparison's, and each operation's (recursively). -/
def txnReqUfRo (l : Loc) : TxnReqC → IProp GF
  | .mk cs ss fs uf => iprop(pbUfRo etcdserverpb.TxnRequest l uf ∗
      (∃ (s : GoSlice) (ps : List Loc), l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s ∗ s ↦*□ ps ∗
        [∗list] q;c ∈ ps;cs, pbUfRo etcdserverpb.Compare q c.uf) ∗
      (∃ (s : GoSlice) (ps : List Loc), l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s ∗ s ↦*□ ps ∗
        reqOpsUfRo ps ss) ∗
      (∃ (s : GoSlice) (ps : List Loc), l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s ∗ s ↦*□ ps ∗
        reqOpsUfRo ps fs))
/-- Each operation. -/
def reqOpsUfRo : List Loc → List ReqOpC → IProp GF
  | [], [] => iprop(True)
  | q :: qs, c :: cs => iprop(reqOpUfRo q c ∗ reqOpsUfRo qs cs)
  | _, _ => iprop(False)
end

mutual
theorem reqOpUfRo_pers (l : Loc) : ∀ c : ReqOpC, Persistent (reqOpUfRo (GF := GF) l c)
  | ⟨o, uf⟩ => by
    have h1 : ∀ iv, Persistent (reqOpUUfRo (GF := GF) iv o) := fun iv => reqOpUUfRo_pers iv o
    simp only [reqOpUfRo]; infer_instance
theorem reqOpUUfRo_pers (iv : GoInterface) : ∀ o : Option ReqOpU, Persistent (reqOpUUfRo (GF := GF) iv o)
  | none => by simp only [reqOpUUfRo]; infer_instance
  | some (.range r) => by simp only [reqOpUUfRo]; infer_instance
  | some (.put r) => by simp only [reqOpUUfRo]; infer_instance
  | some (.delRange r) => by simp only [reqOpUUfRo]; infer_instance
  | some (.txn t) => by
    have h1 : ∀ q, Persistent (txnReqUfRo (GF := GF) q t) := fun q => txnReqUfRo_pers q t
    simp only [reqOpUUfRo]; infer_instance
theorem txnReqUfRo_pers (l : Loc) : ∀ t : TxnReqC, Persistent (txnReqUfRo (GF := GF) l t)
  | .mk cs ss fs uf => by
    have h1 : ∀ ps, Persistent (reqOpsUfRo (GF := GF) ps ss) := fun ps => reqOpsUfRo_pers ps ss
    have h2 : ∀ ps, Persistent (reqOpsUfRo (GF := GF) ps fs) := fun ps => reqOpsUfRo_pers ps fs
    simp only [txnReqUfRo]; infer_instance
theorem reqOpsUfRo_pers : ∀ (ps : List Loc) (cs : List ReqOpC), Persistent (reqOpsUfRo (GF := GF) ps cs)
  | [], [] => by simp only [reqOpsUfRo]; infer_instance
  | q :: qs, c :: cs => by
    have h1 := reqOpUfRo_pers q c
    have h2 := reqOpsUfRo_pers qs cs
    simp only [reqOpsUfRo]; infer_instance
  | [], _ :: _ => by simp only [reqOpsUfRo]; infer_instance
  | _ :: _, [] => by simp only [reqOpsUfRo]; infer_instance
end

instance reqOpUfRo_persistent (l : Loc) (c : ReqOpC) : Persistent (reqOpUfRo (GF := GF) l c) := reqOpUfRo_pers l c
instance reqOpUUfRo_persistent (iv : GoInterface) (o : Option ReqOpU) : Persistent (reqOpUUfRo (GF := GF) iv o) :=
  reqOpUUfRo_pers iv o
instance txnReqUfRo_persistent (l : Loc) (t : TxnReqC) : Persistent (txnReqUfRo (GF := GF) l t) := txnReqUfRo_pers l t
instance reqOpsUfRo_persistent (ps : List Loc) (cs : List ReqOpC) : Persistent (reqOpsUfRo (GF := GF) ps cs) :=
  reqOpsUfRo_pers ps cs

theorem reqOpUfRo_eq (l : Loc) (c : ReqOpC) :
    reqOpUfRo (GF := GF) l c = iprop(pbUfRo etcdserverpb.RequestOp l c.uf ∗
      ∃ iv : GoInterface, l.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv ∗ reqOpUUfRo iv c.req) := by
  rcases c with ⟨o, uf⟩; rfl

/-! ## The other nested sub-messages -/

/-- A `LeaseCheckpointRequest`: its own unknown fields and each checkpoint's. -/
def leaseCheckpointReqUfRo (l : Loc) (x : LeaseCheckpointReqC) : IProp GF :=
  iprop(pbUfRo etcdserverpb.LeaseCheckpointRequest l x.uf ∗
    ∃ (s : GoSlice) (ps : List Loc), l.[etcdserverpb.LeaseCheckpointRequest, go!"Checkpoints"] ↦□ s ∗ s ↦*□ ps ∗
      [∗list] q;k ∈ ps;x.checkpoints, pbUfRo etcdserverpb.LeaseCheckpoint q k.uf)

/-- A `LeaseCheckpointRequest`: its own level and each checkpoint's (`pbLvRo`). -/
def leaseCheckpointReqLvRo (l : Loc) (x : LeaseCheckpointReqC) : IProp GF :=
  iprop(pbLvRo etcdserverpb.LeaseCheckpointRequest l x.uf ∗
    ∃ (s : GoSlice) (ps : List Loc), l.[etcdserverpb.LeaseCheckpointRequest, go!"Checkpoints"] ↦□ s ∗ s ↦*□ ps ∗
      [∗list] q;k ∈ ps;x.checkpoints, pbLvRo etcdserverpb.LeaseCheckpoint q k.uf)

/-- An `AuthUserAddRequest`: its own unknown fields and its options'. -/
def authUserAddReqUfRo (l : Loc) (x : AuthUserAddReqC) : IProp GF :=
  iprop(pbLvRo etcdserverpb.AuthUserAddRequest l x.uf ∗
    ∃ q : Loc, l.[etcdserverpb.AuthUserAddRequest, go!"Options"] ↦□ q ∗
      optUfRo (fun q (o : UserAddOptsC) => pbLvRo authpb.UserAddOptions q o.uf) q x.options)

/-- An `AuthRoleGrantPermissionRequest`: its own unknown fields and its permission's. -/
def grantPermReqUfRo (l : Loc) (x : AuthRoleGrantPermissionReqC) : IProp GF :=
  iprop(pbLvRo etcdserverpb.AuthRoleGrantPermissionRequest l x.uf ∗
    ∃ q : Loc, l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Perm"] ↦□ q ∗
      optUfRo (fun q (o : PermC) => pbLvRo authpb.Permission q o.uf) q x.perm)

/-- A `ClusterMemberAttrSetRequest`: its own unknown fields and its attributes'. -/
def memberAttrSetReqUfRo (l : Loc) (x : ClusterMemberAttrSetReqC) : IProp GF :=
  iprop(pbLvRo membershippb.ClusterMemberAttrSetRequest l x.uf ∗
    ∃ q : Loc, l.[membershippb.ClusterMemberAttrSetRequest, go!"MemberAttributes"] ↦□ q ∗
      optUfRo (fun q (o : AttrsC) => pbLvRo membershippb.Attributes q o.uf) q x.memberAttributes)

instance leaseCheckpointReqUfRo_persistent (l : Loc) (x : LeaseCheckpointReqC) :
    Persistent (leaseCheckpointReqUfRo (GF := GF) l x) := by
  unfold leaseCheckpointReqUfRo; infer_instance
instance leaseCheckpointReqLvRo_persistent (l : Loc) (x : LeaseCheckpointReqC) :
    Persistent (leaseCheckpointReqLvRo (GF := GF) l x) := by
  unfold leaseCheckpointReqLvRo; infer_instance
instance authUserAddReqUfRo_persistent (l : Loc) (x : AuthUserAddReqC) :
    Persistent (authUserAddReqUfRo (GF := GF) l x) := by
  unfold authUserAddReqUfRo; infer_instance
instance grantPermReqUfRo_persistent (l : Loc) (x : AuthRoleGrantPermissionReqC) :
    Persistent (grantPermReqUfRo (GF := GF) l x) := by
  unfold grantPermReqUfRo; infer_instance
instance memberAttrSetReqUfRo_persistent (l : Loc) (x : ClusterMemberAttrSetReqC) :
    Persistent (memberAttrSetReqUfRo (GF := GF) l x) := by
  unfold memberAttrSetReqUfRo; infer_instance

/-! ## The request -/

/-- One of the request's sub-message fields `F`, its pointer read-only, and what `P` says of it. -/
def irrUfField (l : Loc) (F : GoString) (P : Loc → IProp GF) : IProp GF :=
  iprop(∃ q : Loc, l.[etcdserverpb.InternalRaftRequest, F] ↦□ q ∗ P q)

instance irrUfField_persistent (l : Loc) (F : GoString) (P : Loc → IProp GF) [∀ q, Persistent (P q)] :
    Persistent (irrUfField l F P) := by
  unfold irrUfField; infer_instance

/-- **Every level's unknown fields of the `*InternalRaftRequest` at `l` holding `c`, read-only** (see the file
header): the request's own, and each present sub-message's tree. With them, at every level but the transaction's, the
level's hidden `state` cell, shared (`pbLvRo`); the transaction's levels have theirs in the frozen transaction
(`apply.irrTxnRo`). -/
def irrUfRo (l : Loc) (c : IrrC) : IProp GF :=
  iprop(pbLvRo etcdserverpb.InternalRaftRequest l c.uf ∗
    irrUfField l go!"Header" (fun q => optUfRo (fun q (x : irrWHeader.C) => pbLvRo etcdserverpb.RequestHeader q (ReqHeaderC.uf x)) q c.header) ∗
    irrUfField l go!"Range" (fun q => optUfRo (fun q (x : irrWRange.C) => pbLvRo etcdserverpb.RangeRequest q (RangeReqC.uf x)) q c.range) ∗
    irrUfField l go!"Put" (fun q => optUfRo (fun q (x : irrWPut.C) => pbLvRo etcdserverpb.PutRequest q (PutReqC.uf x)) q c.put) ∗
    irrUfField l go!"DeleteRange" (fun q => optUfRo (fun q (x : irrWDeleteRange.C) => pbLvRo etcdserverpb.DeleteRangeRequest q (DelRangeReqC.uf x)) q c.deleteRange) ∗
    irrUfField l go!"Txn" (fun q => optUfRo (fun q (x : irrWTxn.C) => txnReqUfRo q x) q c.txn) ∗
    irrUfField l go!"Compaction" (fun q => optUfRo (fun q (x : irrWCompaction.C) => pbLvRo etcdserverpb.CompactionRequest q (CompactReqC.uf x)) q c.compaction) ∗
    irrUfField l go!"LeaseGrant" (fun q => optUfRo (fun q (x : irrWLeaseGrant.C) => pbLvRo etcdserverpb.LeaseGrantRequest q (LeaseGrantReqC.uf x)) q c.leaseGrant) ∗
    irrUfField l go!"LeaseRevoke" (fun q => optUfRo (fun q (x : irrWLeaseRevoke.C) => pbLvRo etcdserverpb.LeaseRevokeRequest q (LeaseRevokeReqC.uf x)) q c.leaseRevoke) ∗
    irrUfField l go!"Alarm" (fun q => optUfRo (fun q (x : irrWAlarm.C) => pbLvRo etcdserverpb.AlarmRequest q (AlarmReqC.uf x)) q c.alarm) ∗
    irrUfField l go!"LeaseCheckpoint" (fun q => optUfRo (fun q (x : irrWLeaseCheckpoint.C) => leaseCheckpointReqLvRo q x) q c.leaseCheckpoint) ∗
    irrUfField l go!"LeasePrimary" (fun q => optUfRo (fun q (x : irrWLeasePrimary.C) => pbLvRo etcdserverpb.LeasePrimaryRequest q (LeasePrimaryReqC.uf x)) q c.leasePrimary) ∗
    irrUfField l go!"AuthEnable" (fun q => optUfRo (fun q (x : irrWAuthEnable.C) => pbLvRo etcdserverpb.AuthEnableRequest q (AuthEnableReqC.uf x)) q c.authEnable) ∗
    irrUfField l go!"AuthDisable" (fun q => optUfRo (fun q (x : irrWAuthDisable.C) => pbLvRo etcdserverpb.AuthDisableRequest q (AuthDisableReqC.uf x)) q c.authDisable) ∗
    irrUfField l go!"AuthStatus" (fun q => optUfRo (fun q (x : irrWAuthStatus.C) => pbLvRo etcdserverpb.AuthStatusRequest q (AuthStatusReqC.uf x)) q c.authStatus) ∗
    irrUfField l go!"Authenticate" (fun q => optUfRo (fun q (x : irrWAuthenticate.C) => pbLvRo etcdserverpb.InternalAuthenticateRequest q (InternalAuthReqC.uf x)) q c.authenticate) ∗
    irrUfField l go!"AuthUserAdd" (fun q => optUfRo (fun q (x : irrWAuthUserAdd.C) => authUserAddReqUfRo q x) q c.authUserAdd) ∗
    irrUfField l go!"AuthUserDelete" (fun q => optUfRo (fun q (x : irrWAuthUserDelete.C) => pbLvRo etcdserverpb.AuthUserDeleteRequest q (AuthUserDeleteReqC.uf x)) q c.authUserDelete) ∗
    irrUfField l go!"AuthUserGet" (fun q => optUfRo (fun q (x : irrWAuthUserGet.C) => pbLvRo etcdserverpb.AuthUserGetRequest q (AuthUserGetReqC.uf x)) q c.authUserGet) ∗
    irrUfField l go!"AuthUserChangePassword" (fun q => optUfRo (fun q (x : irrWAuthUserChangePassword.C) => pbLvRo etcdserverpb.AuthUserChangePasswordRequest q (AuthUserChangePasswordReqC.uf x)) q c.authUserChangePassword) ∗
    irrUfField l go!"AuthUserGrantRole" (fun q => optUfRo (fun q (x : irrWAuthUserGrantRole.C) => pbLvRo etcdserverpb.AuthUserGrantRoleRequest q (AuthUserGrantRoleReqC.uf x)) q c.authUserGrantRole) ∗
    irrUfField l go!"AuthUserRevokeRole" (fun q => optUfRo (fun q (x : irrWAuthUserRevokeRole.C) => pbLvRo etcdserverpb.AuthUserRevokeRoleRequest q (AuthUserRevokeRoleReqC.uf x)) q c.authUserRevokeRole) ∗
    irrUfField l go!"AuthUserList" (fun q => optUfRo (fun q (x : irrWAuthUserList.C) => pbLvRo etcdserverpb.AuthUserListRequest q (AuthUserListReqC.uf x)) q c.authUserList) ∗
    irrUfField l go!"AuthRoleList" (fun q => optUfRo (fun q (x : irrWAuthRoleList.C) => pbLvRo etcdserverpb.AuthRoleListRequest q (AuthRoleListReqC.uf x)) q c.authRoleList) ∗
    irrUfField l go!"AuthRoleAdd" (fun q => optUfRo (fun q (x : irrWAuthRoleAdd.C) => pbLvRo etcdserverpb.AuthRoleAddRequest q (AuthRoleAddReqC.uf x)) q c.authRoleAdd) ∗
    irrUfField l go!"AuthRoleDelete" (fun q => optUfRo (fun q (x : irrWAuthRoleDelete.C) => pbLvRo etcdserverpb.AuthRoleDeleteRequest q (AuthRoleDeleteReqC.uf x)) q c.authRoleDelete) ∗
    irrUfField l go!"AuthRoleGet" (fun q => optUfRo (fun q (x : irrWAuthRoleGet.C) => pbLvRo etcdserverpb.AuthRoleGetRequest q (AuthRoleGetReqC.uf x)) q c.authRoleGet) ∗
    irrUfField l go!"AuthRoleGrantPermission" (fun q => optUfRo (fun q (x : irrWAuthRoleGrantPermission.C) => grantPermReqUfRo q x) q c.authRoleGrantPermission) ∗
    irrUfField l go!"AuthRoleRevokePermission" (fun q => optUfRo (fun q (x : irrWAuthRoleRevokePermission.C) => pbLvRo etcdserverpb.AuthRoleRevokePermissionRequest q (AuthRoleRevokePermissionReqC.uf x)) q c.authRoleRevokePermission) ∗
    irrUfField l go!"ClusterVersionSet" (fun q => optUfRo (fun q (x : irrWClusterVersionSet.C) => pbLvRo membershippb.ClusterVersionSetRequest q (ClusterVersionSetReqC.uf x)) q c.clusterVersionSet) ∗
    irrUfField l go!"ClusterMemberAttrSet" (fun q => optUfRo (fun q (x : irrWClusterMemberAttrSet.C) => memberAttrSetReqUfRo q x) q c.clusterMemberAttrSet) ∗
    irrUfField l go!"DowngradeInfoSet" (fun q => optUfRo (fun q (x : irrWDowngradeInfoSet.C) => pbLvRo membershippb.DowngradeInfoSetRequest q (DowngradeInfoSetReqC.uf x)) q c.downgradeInfoSet) ∗
    irrUfField l go!"DowngradeVersionTest" (fun q => optUfRo (fun q (x : irrWDowngradeVersionTest.C) => pbLvRo etcdserverpb.DowngradeVersionTestRequest q (DowngradeVersionTestReqC.uf x)) q c.downgradeVersionTest))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
instance irrUfRo_persistent (l : Loc) (c : IrrC) : Persistent (irrUfRo (GF := GF) l c) := by
  -- the nested fields' instances: a descriptor's `irrW<F>.C` is not reducible, so instance search does not match
  -- it with the tree's content type
  haveI := fun q => optUfRo_pers (GF := GF) (fun q (x : irrWTxn.C) => txnReqUfRo q x) (fun p x => txnReqUfRo_persistent p x) q c.txn
  haveI := fun q => optUfRo_pers (GF := GF) (fun q (x : irrWLeaseCheckpoint.C) => leaseCheckpointReqLvRo q x) (fun p x => leaseCheckpointReqLvRo_persistent p x) q c.leaseCheckpoint
  haveI := fun q => optUfRo_pers (GF := GF) (fun q (x : irrWAuthUserAdd.C) => authUserAddReqUfRo q x) (fun p x => authUserAddReqUfRo_persistent p x) q c.authUserAdd
  haveI := fun q => optUfRo_pers (GF := GF) (fun q (x : irrWAuthRoleGrantPermission.C) => grantPermReqUfRo q x) (fun p x => grantPermReqUfRo_persistent p x) q c.authRoleGrantPermission
  haveI := fun q => optUfRo_pers (GF := GF) (fun q (x : irrWClusterMemberAttrSet.C) => memberAttrSetReqUfRo q x) (fun p x => memberAttrSetReqUfRo_persistent p x) q c.clusterMemberAttrSet
  unfold irrUfRo irrUfField; infer_instance

end defs

end EtcdPb
end EtcdGrove
end Perennial

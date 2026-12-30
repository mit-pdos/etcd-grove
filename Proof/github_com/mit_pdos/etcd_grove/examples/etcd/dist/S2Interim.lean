/- Lean-first (no Rocq counterpart).

# Interim cross-machine vocabulary for etcd's distributed theorems (until #24's S2 switch)

`notes/putget-dist-plan.md` §12, `notes/etcd-dist-plan.md` §18. The cluster's view (`DistView`, O1 option
B: a Lean value the start fixes; no publication) and the address fact over it, since phase 7 S2's interface
switch (2026-11-24) #24's own `grpcAddrAt a (etcdSvc Γ mid)`. The table `etcdSvc` is defined (stage B′,
2026-11-28): with auth off, etcd's KV methods at the view's specs, flagged as never refusing, its lease
methods at the member's lessor and its `Watch` stream at the view (#84 part 2, 2026-12-05), and no other
method; with auth on (#84 part 2 AO3) `etcdSvcOn`'s fifteen entries (`SvcOnDefs.lean`; `Authenticate`'s since (a3),
2026-12-06, `LeaseTimeToLive`'s since TTL, 2026-12-07), and no other method (see their docstrings).

No axiom (`etcdSvcRest`, the lawless entries, went with TTL, 2026-12-07; the start law `etcdAddr_set` is a
theorem); the server side's axiom is `ServeDist.lean`. Every declaration is a definition or a proved law.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthQuery
public import GooseLang.Ext.Net.Proto
public import Proof.google_golang_org.grpc.InvGrpcWire
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseReqOn
public import Proof.go_etcd_io.etcd.client.v3.KVServiceV
public import Proof.go_etcd_io.etcd.client.v3.NoSpaceSpec
public import Proof.go_etcd_io.etcd.client.v3.InvLeaseGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveMsg
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SvcOnDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantBarrier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RangeStreamSpec
public import Proof.go_etcd_io.etcd.client.v3.AuthGrantPermCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthMsgCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthUserAddCodec
public import Proof.go_etcd_io.etcd.client.v3.LeaseRequestCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveReqCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchReqCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchRespCodec

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net

/-! ## The view: `DistViewDef.lean` (moved below the table's entries, #84 part 2 AO3) -/

/-! ## The address fact (over phase 7 S2's interface; the table: `etcdSvc`) -/

/- (#84 part 2 TTL, 2026-12-07) The axiom `etcdSvcRest`, the table's lawless entries, is gone: its last method,
`Lease/LeaseTimeToLive`, has an auth-on entry (`authon.etcdLeaseTTLSpecVOn`). -/

/-! ## etcd's lease methods at a member's lessor (#84 part 2, group L, 2026-12-04; `notes/p2-L.md`) -/

section leasewire
variable [GooseExts] [go_gctx : GoGlobalContext]
open go_etcd_io.etcd.api.v3

/-- A `LeaseGrantRequest`'s wire part (`pbLeaseGrantRequestU.wire`). -/
abbrev leaseGrantReqWire : ProtoWire :=
  ⟨etcdserverpb.LeaseGrantRequest.ty, w64 × w64, leaseGrantReqTree, inferInstance, some leaseGrantReqEncU⟩
/-- A `LeaseGrantResponse`'s wire part (`pbLeaseGrantResponse.wire`). -/
abbrev leaseGrantRespWire : ProtoWire :=
  ⟨etcdserverpb.LeaseGrantResponse.ty, LeaseGrantRespM, leaseGrantRespTree, inferInstance, some leaseGrantRespRepEnc⟩
/-- A `LeaseLeasesRequest`'s wire part (`pbLeaseLeasesRequestU.wire`). -/
abbrev leaseLeasesReqWire : ProtoWire :=
  ⟨etcdserverpb.LeaseLeasesRequest.ty, Unit, leaseLeasesReqTree, inferInstance, some leaseLeasesReqEncU⟩
/-- A `LeaseLeasesResponse`'s wire part (`pbLeaseLeasesResponse.wire`). -/
abbrev leaseLeasesRespWire : ProtoWire :=
  ⟨etcdserverpb.LeaseLeasesResponse.ty, LeaseLeasesRespM, leaseLeasesRespTree, inferInstance, some leaseLeasesRespRepEnc⟩
/-- A `LeaseRevokeRequest`'s wire part (`pbLeaseRevokeRequestU.wire`; #84 part 2 AO3, the auth-on table). -/
abbrev leaseRevokeReqWire : ProtoWire :=
  ⟨etcdserverpb.LeaseRevokeRequest.ty, w64, EtcdGrove.leaseRevokeReqTree, inferInstance, some leaseRevokeReqEncU⟩
/-- A `LeaseRevokeResponse`'s wire part (`pbLeaseRevokeResponse.wire`; AO3). -/
abbrev leaseRevokeRespWire : ProtoWire :=
  ⟨etcdserverpb.LeaseRevokeResponse.ty, LeaseRevokeRespM, EtcdGrove.leaseRevokeRespTree, inferInstance, some leaseRevokeRespRepEnc⟩
/-- A `LeaseTimeToLiveRequest`'s wire part (`pbLeaseTimeToLiveRequestU.wire`). -/
abbrev leaseTTLReqWire : ProtoWire :=
  ⟨etcdserverpb.LeaseTimeToLiveRequest.ty, w64 × Bool, leaseTTLReqTree, inferInstance, some leaseTTLReqEncU⟩
/-- A `LeaseTimeToLiveResponse`'s wire part (`pbLeaseTimeToLiveResponse.wire`). -/
abbrev leaseTTLRespWire : ProtoWire :=
  ⟨etcdserverpb.LeaseTimeToLiveResponse.ty, LeaseTTLRespM, leaseTTLRespTree, inferInstance, some leaseTTLRespRepEnc⟩

end leasewire

/-! ## etcd's auth methods' wire parts (#84 part 2 AO3, the auth-on table) -/

section authwire
variable [GooseExts] [go_gctx : GoGlobalContext]
open go_etcd_io.etcd.api.v3

/-- An `AuthenticateRequest`'s wire part (`pbAuthenticateRequestU.wire`; with the response's, `etcdSvcOn`'s `Authenticate`
entry's since #84 part 2 (a3)). -/
abbrev authenticateReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthenticateRequest.ty, GoString × GoString, EtcdGrove.authenticateReqTree, inferInstance, some authenticateReqEncU⟩
/-- An `AuthenticateResponse`'s wire part (`pbAuthenticateResponse.wire`). -/
abbrev authenticateRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthenticateResponse.ty, GoString, EtcdGrove.authenticateRepTree, inferInstance, some authenticateRepEnc⟩
/-- An `AuthUserAddRequest`'s wire part (`pbAuthUserAddRequestU.wire`). -/
abbrev userAddReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserAddRequest.ty, UserAddW, EtcdGrove.userAddReqTree, inferInstance, some authUserAddReqEncU⟩
/-- An `AuthUserGrantRoleRequest`'s wire part (`pbAuthUserGrantRoleRequestU.wire`). -/
abbrev userGrantRoleReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserGrantRoleRequest.ty, GoString × GoString, EtcdGrove.userGrantRoleReqTree, inferInstance, some authUserGrantRoleReqEncU⟩
/-- An `AuthRoleAddRequest`'s wire part (`pbAuthRoleAddRequestU.wire`). -/
abbrev roleAddReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthRoleAddRequest.ty, GoString, EtcdGrove.roleAddReqTree, inferInstance, some authRoleAddReqEncU⟩
/-- An `AuthRoleGrantPermissionRequest`'s wire part (`pbAuthRoleGrantPermissionRequestU.wire`). -/
abbrev roleGrantPermissionReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthRoleGrantPermissionRequest.ty, GoString × auth.PermW, EtcdGrove.roleGrantPermissionReqTree,
    inferInstance, some authRoleGrantPermissionReqEncU⟩
/-- An `AuthEnableRequest`'s wire part (`pbAuthEnableRequestU.wire`). -/
abbrev authEnableReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthEnableRequest.ty, Unit, EtcdGrove.authEnableReqTree, inferInstance, some authEnableReqEncU⟩
/-- An `AuthDisableRequest`'s wire part (`pbAuthDisableRequest.wire`; #101 item 6). -/
abbrev authDisableReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthDisableRequest.ty, EtcdPb.AuthDisableReqC, EtcdPb.authDisableReqTree, inferInstance, some authDisableReqEncM⟩
/-- An `AuthDisableResponse`'s wire part (`pbAuthDisableResponse.wire`; #101 item 6). -/
abbrev authDisableRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthDisableResponse.ty, EtcdPb.AuthDisableRespC, EtcdPb.authDisableRespTree, inferInstance, some authDisableRepEncM⟩
/-- An `AuthUserDeleteRequest`'s wire part (`pbAuthUserDeleteRequest.wire`; #101 item 6). -/
abbrev authUserDeleteReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserDeleteRequest.ty, EtcdPb.AuthUserDeleteReqC, EtcdPb.authUserDeleteReqTree, inferInstance, some authUserDeleteReqEncM⟩
/-- An `AuthUserDeleteResponse`'s wire part (`pbAuthUserDeleteResponse.wire`; #101 item 6). -/
abbrev authUserDeleteRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserDeleteResponse.ty, EtcdPb.AuthUserDeleteRespC, EtcdPb.authUserDeleteRespTree, inferInstance, some authUserDeleteRepEncM⟩
/-- An `AuthUserRevokeRoleRequest`'s wire part (`pbAuthUserRevokeRoleRequest.wire`; #101 item 6). -/
abbrev authUserRevokeRoleReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserRevokeRoleRequest.ty, EtcdPb.AuthUserRevokeRoleReqC, EtcdPb.authUserRevokeRoleReqTree, inferInstance, some authUserRevokeRoleReqEncM⟩
/-- An `AuthUserRevokeRoleResponse`'s wire part (`pbAuthUserRevokeRoleResponse.wire`; #101 item 6). -/
abbrev authUserRevokeRoleRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserRevokeRoleResponse.ty, EtcdPb.AuthUserRevokeRoleRespC, EtcdPb.authUserRevokeRoleRespTree, inferInstance, some authUserRevokeRoleRepEncM⟩
/-- An `AuthRoleRevokePermissionRequest`'s wire part (`pbAuthRoleRevokePermissionRequest.wire`; #101 item 6). -/
abbrev authRoleRevokePermissionReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthRoleRevokePermissionRequest.ty, EtcdPb.AuthRoleRevokePermissionReqC, EtcdPb.authRoleRevokePermissionReqTree, inferInstance, some authRoleRevokePermissionReqEncM⟩
/-- An `AuthRoleRevokePermissionResponse`'s wire part (`pbAuthRoleRevokePermissionResponse.wire`; #101 item 6). -/
abbrev authRoleRevokePermissionRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthRoleRevokePermissionResponse.ty, EtcdPb.AuthRoleRevokePermissionRespC, EtcdPb.authRoleRevokePermissionRespTree, inferInstance, some authRoleRevokePermissionRepEncM⟩
/-- An `AuthRoleDeleteRequest`'s wire part (`pbAuthRoleDeleteRequest.wire`; #101 item 6). -/
abbrev authRoleDeleteReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthRoleDeleteRequest.ty, EtcdPb.AuthRoleDeleteReqC, EtcdPb.authRoleDeleteReqTree, inferInstance, some authRoleDeleteReqEncM⟩
/-- An `AuthRoleDeleteResponse`'s wire part (`pbAuthRoleDeleteResponse.wire`; #101 item 6). -/
abbrev authRoleDeleteRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthRoleDeleteResponse.ty, EtcdPb.AuthRoleDeleteRespC, EtcdPb.authRoleDeleteRespTree, inferInstance, some authRoleDeleteRepEncM⟩
/-- An `AuthUserChangePasswordRequest`'s wire part (`pbAuthUserChangePasswordRequest.wire`; #101 item 6). -/
abbrev authUserChangePasswordReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserChangePasswordRequest.ty, EtcdPb.AuthUserChangePasswordReqC, EtcdPb.authUserChangePasswordReqTree, inferInstance, some authUserChangePasswordReqEncM⟩
/-- An `AuthUserChangePasswordResponse`'s wire part (`pbAuthUserChangePasswordResponse.wire`; #101 item 6). -/
abbrev authUserChangePasswordRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserChangePasswordResponse.ty, EtcdPb.AuthUserChangePasswordRespC, EtcdPb.authUserChangePasswordRespTree, inferInstance, some authUserChangePasswordRepEncM⟩
/-- An `AuthUserGetRequest`'s wire part (`pbAuthUserGetRequest.wire`; #102 item 5). -/
abbrev authUserGetReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserGetRequest.ty, EtcdPb.AuthUserGetReqC, EtcdPb.authUserGetReqTree, inferInstance, some authUserGetReqEncM⟩
/-- An `AuthUserGetResponse`'s wire part (`pbAuthUserGetResponse.wire`; #102 item 5). -/
abbrev authUserGetRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserGetResponse.ty, EtcdPb.AuthUserGetRespC, EtcdPb.authUserGetRespTree, inferInstance, some authUserGetRepEncM⟩
/-- An `AuthUserListRequest`'s wire part (`pbAuthUserListRequest.wire`; #102 item 5). -/
abbrev authUserListReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserListRequest.ty, EtcdPb.AuthUserListReqC, EtcdPb.authUserListReqTree, inferInstance, some authUserListReqEncM⟩
/-- An `AuthUserListResponse`'s wire part (`pbAuthUserListResponse.wire`; #102 item 5). -/
abbrev authUserListRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserListResponse.ty, EtcdPb.AuthUserListRespC, EtcdPb.authUserListRespTree, inferInstance, some authUserListRepEncM⟩
/-- An `AuthRoleGetRequest`'s wire part (`pbAuthRoleGetRequest.wire`; #102 item 5). -/
abbrev authRoleGetReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthRoleGetRequest.ty, EtcdPb.AuthRoleGetReqC, EtcdPb.authRoleGetReqTree, inferInstance, some authRoleGetReqEncM⟩
/-- An `AuthRoleGetResponse`'s wire part (`pbAuthRoleGetResponse.wire`; #102 item 5). -/
abbrev authRoleGetRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthRoleGetResponse.ty, EtcdPb.AuthRoleGetRespC, EtcdPb.authRoleGetRespTree, inferInstance, some authRoleGetRepEncM⟩
/-- An `AuthRoleListRequest`'s wire part (`pbAuthRoleListRequest.wire`; #102 item 5). -/
abbrev authRoleListReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthRoleListRequest.ty, EtcdPb.AuthRoleListReqC, EtcdPb.authRoleListReqTree, inferInstance, some authRoleListReqEncM⟩
/-- An `AuthRoleListResponse`'s wire part (`pbAuthRoleListResponse.wire`; #102 item 5). -/
abbrev authRoleListRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthRoleListResponse.ty, EtcdPb.AuthRoleListRespC, EtcdPb.authRoleListRespTree, inferInstance, some authRoleListRepEncM⟩
/-- An `AuthStatusRequest`'s wire part (`pbAuthStatusRequest.wire`; #102 item 5). -/
abbrev authStatusReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthStatusRequest.ty, EtcdPb.AuthStatusReqC, EtcdPb.authStatusReqTree, inferInstance, some authStatusReqEncM⟩
/-- An `AuthStatusResponse`'s wire part (`pbAuthStatusResponse.wire`; #102 item 5). -/
abbrev authStatusRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthStatusResponse.ty, EtcdPb.AuthStatusRespC, EtcdPb.authStatusRespTree, inferInstance, some authStatusRepEncM⟩
/-- An empty auth response's wire part (`pbAuthUserAddResponse.wire`, ...: no field the client reads), at its
message type `ty`; its encodings are set where it is used. -/
abbrev authEmptyRespWire (ty : go.GoType) : ProtoWire :=
  ⟨ty, Unit, EtcdGrove.emptyRepTree ty, inferInstance, none⟩

end authwire

section leasespecs
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [GoLocalContext] [go.Semantics]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The caller authorizes deletion of the attached keys, regardless of expiry. -/
def etcdLeaseRevokeSpecV (γ : KVNames) (id : w64) (Φ : LeaseRevokeRespM → IProp GF) : IProp GF :=
  iprop(kvOpAu γ (.leaseRevoke id) (fun _ => iprop(True)) ∗ ∀ m, Φ m)

/-- **`LeaseGrant` at the lessor `γl`, monotone mode, view form**: the member's `etcdLeaseGrantSpecW γl`
without its `EtcdModel` conjunct (`etcdReached`): any request gets a reply whose id is not `NoLease`
and was granted at some index of `γl`'s history. (#90, ledger 2026-12-08) The caller hands in its lease
right at the KV names `γk` (`kvLeaseRight`, persistent: grpc may retry), which the auth-off member's
grant fires at the commit. -/
def etcdLeaseGrantSpecV (γl : GName) (γk : KVNames) : w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF :=
  fun (_ : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) =>
    iprop(kvLeaseRight γk ∗
      ∀ m : LeaseGrantRespM, ⌜m.id ≠ W64 0⌝ -∗ (∃ i : Nat, lease.leaseGrantedAt γl i m.id) -∗ Φ m)

/-- **`LeaseGrant` at the lessor `γl`, revocable mode, view form**: the member's
`etcdLeaseGrantSpecLiveW γl` without `etcdReached`: a request with no id asked gets a reply whose id is
not `NoLease`, live in `γl`'s history from some index, with the requested TTL. (#90, ledger 2026-12-08)
The caller hands in its lease right at the KV names `γk`, as `etcdLeaseGrantSpecV`'s. -/
def etcdLeaseGrantSpecPlainV (γl : GName) (γk : KVNames) : w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF :=
  fun (req : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) =>
    iprop(kvLeaseRight γk ∗ ⌜req.2 = W64 0⌝ ∗ ∀ m : LeaseGrantRespM, ⌜m.id ≠ W64 0⌝ -∗
      (∃ (i : Nat) (l : Loc), lease.leaseLiveFrom γl i m.id l ∗ lease.leaseReqIs γl m.id req.1) -∗ Φ m)

/-- Revocable grants let callers choose a live lease receipt or order
a later listing after an observed prefix of the committed log. -/
def etcdLeaseGrantSpecLiveV (γl : GName) (γk : KVNames) :
    w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF :=
  fun req Φ => iprop(etcdLeaseGrantSpecPlainV γl γk req Φ ∨ leaseGrantBarrierV γl γk req Φ)

/-- **`LeaseLeases` at the lessor `γl`, revocable mode, view form**: either the member's
`etcdLeaseLeasesSpecLiveW γl` (the caller hands in a lower bound of the history and gets a snapshot's
ids no older), or, with no bound handed in, ids with no duplicate. -/
def etcdLeaseLeasesSpecLiveV (γl : GName) : Unit → (LeaseLeasesRespM → IProp GF) → IProp GF :=
  fun (u : Unit) (Φ : LeaseLeasesRespM → IProp GF) =>
    iprop(etcdLeaseLeasesSpecLiveW γl u Φ ∨ ∀ m : LeaseLeasesRespM, ⌜m.ids.Nodup⌝ -∗ Φ m)

/-- **`LeaseTimeToLive`, view form** (any lease mode): the reply is about the asked lease. -/
def etcdLeaseTTLSpecV : w64 × Bool → (LeaseTTLRespM → IProp GF) → IProp GF :=
  fun (req : w64 × Bool) (Φ : LeaseTTLRespM → IProp GF) =>
    iprop(∀ resp : LeaseTTLRespM, ⌜resp.id = req.1⌝ -∗ Φ resp)

/-! ### `LeaseKeepAlive` at the view (#101 item 2, 2026-12-21; ledger of that date) -/

/-- A `LeaseKeepAliveRequest`'s wire part (`pbLeaseKeepAliveRequestU.wire`). -/
abbrev kaReqWire : ProtoWire :=
  ⟨go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest.ty, KaReqM, kaReqTree, inferInstance,
    some (fun q => EtcdGrove.kaReqEnc (EtcdGrove.kaReqWire q))⟩
/-- A `LeaseKeepAliveResponse`'s wire part (`pbLeaseKeepAliveResponse.wire`). -/
abbrev kaRespWire : ProtoWire :=
  ⟨go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse.ty, w64 × w64, kaRespTree, inferInstance, some kaRespRepEnc⟩

/-- **The client's content of a keep-alive request at the view**: its ghost bounds are `0` (a client
knows nothing of a member's ghost state; the member's `v3rpc.kaUp` holds at `0`). -/
def kaUpV (_j : Nat) (q : KaReqM) : IProp GF :=
  iprop(⌜q.nb = 0 ∧ q.mb = 0⌝)

/-- **What a successful renewal of the lease `id` to the TTL `t` tells a client** (persistent): for now
nothing (`True`); step 4 of #101 item 2 makes it the cluster's TTL fact. -/
def kaKtV (_γk : KVNames) (_id _t : w64) : IProp GF :=
  iprop(True)

instance kaKtV_persistent (γk : KVNames) (id t : w64) : Persistent (kaKtV (GF := GF) γk id t) := by
  unfold kaKtV; infer_instance

/-- **The `j`th response `r` of a keep-alive stream `γs` at the view** (persistent): it answers the
`j`th request (its ID; `monoListIdxOwn γs.up j q` is `upAt γs j q`'s body, written out since `upAt`
takes the heap) and, unless its TTL is `0`, carries `kaKtV γk` of its ID and TTL. -/
def etcdKaDnV (γk : KVNames) (γs : StreamNames) (j : Nat) (r : w64 × w64) : IProp GF :=
  iprop(∃ q : KaReqM, monoListIdxOwn γs.up j q ∗ ⌜r.1 = q.id⌝ ∗
    (⌜r.2 = W64 0⌝ ∨ kaKtV γk r.1 r.2))

instance etcdKaDnV_persistent (γk : KVNames) (γs : StreamNames) (j : Nat) (r : w64 × w64) :
    Persistent (etcdKaDnV (GF := GF) γk γs j r) := by
  unfold etcdKaDnV; infer_instance

/-- **What a client learns of a keep-alive stream at the view** (persistent): every response's content
gives `etcdKaDnV`. It names no metadata: a renewal's answer depends on no caller (auth off). -/
def etcdKaSpecV (γk : KVNames) (γs : StreamNames)
    (Dn : Nat → (w64 × w64) → IProp GF) : IProp GF :=
  iprop(□ ∀ (j : Nat) (r : w64 × w64), Dn j r -∗ etcdKaDnV γk γs j r)

instance etcdKaSpecV_persistent (γk : KVNames) (γs : StreamNames)
    (Dn : Nat → (w64 × w64) → IProp GF) : Persistent (etcdKaSpecV (GF := GF) γk γs Dn) := by
  unfold etcdKaSpecV; infer_instance

/-- The view entry's specification holds of every stream at its own content. -/
theorem etcdKaSpecV_own (γk : KVNames) :
    ⊢ (□ ∀ (γs : StreamNames), etcdKaSpecV (GF := GF) γk γs (etcdKaDnV γk γs) : IProp GF) := by
  iintro !> %γs
  unfold etcdKaSpecV
  iintro !> %j %r H
  iexact H

/-- A plain view spec at every metadata, its caller giving every error's continuation (`GrpcSpec.md`'s
body, over the wire parts' models). -/
abbrev leaseSpecMd {Q R : Type} (S : Q → (R → IProp GF) → IProp GF) :
    GrpcMd → Q → (R → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ m Φ Ψ => iprop(S m Φ ∗ □ ∀ d, Ψ d)

/-- **etcd's lease methods at the lessor `γl` and the KV names `γk` in the lease mode `lm`** (heap-free;
`notes/p2-L.md`; the KV names since #90, 2026-12-08: the grant's caller hands in its lease right there):
`LeaseGrant` at the mode's view spec (monotone or revocable; no entry in mode `none`), `LeaseLeases`
(the member's `etcdLeaseLeasesSpecW γl` in the monotone mode, `etcdLeaseLeasesSpecLiveV γl` in the revocable
mode, and in mode `none` `etcdLeaseLeasesSpecAnyW`, the reply's ids distinct, naming no lessor: what the
mode-`none` member's run contract gives, `etcd_leaseReadMethodsOk`; #84 part 2 T2, 2026-12-04), `LeaseTimeToLive` (`etcdLeaseTTLSpecV`, every mode); none flagged as never
refusing; in the revocable mode `LeaseRevoke` with the caller’s update and the `LeaseKeepAlive` stream (`etcdKaSpecV γk`, #101 item 2, 2026-12-21); no other method. -/
def etcdLeaseSvc (γl : GName) (γk : KVNames) (lm : lease.Mode) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.Lease/LeaseGrant" then
    match lm with
    | .mono => some (.unary ⟨leaseGrantReqWire, leaseGrantRespWire,
        leaseSpecMd (etcdLeaseGrantSpecV γl γk), false⟩)
    | .revocable => some (.unary ⟨leaseGrantReqWire, leaseGrantRespWire,
        leaseSpecMd (etcdLeaseGrantSpecLiveV γl γk), false⟩)
    | .none => none
  else if name = go!"/etcdserverpb.Lease/LeaseLeases" then
    match lm with
    | .revocable => some (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire,
        leaseSpecMd (etcdLeaseLeasesSpecLiveV γl), false⟩)
    | .mono => some (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire,
        leaseSpecMd (etcdLeaseLeasesSpecW γl), false⟩)
    | .none => some (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire,
        leaseSpecMd etcdLeaseLeasesSpecAnyW, false⟩)
  else if name = go!"/etcdserverpb.Lease/LeaseTimeToLive" then
    some (.unary ⟨leaseTTLReqWire, leaseTTLRespWire, leaseSpecMd etcdLeaseTTLSpecV, false⟩)
  else if name = go!"/etcdserverpb.Lease/LeaseKeepAlive" then
    match lm with
    | .revocable => some (.stream ⟨kaReqWire, kaRespWire, kaUpV, fun _ => etcdKaDnV γk, fun _ => etcdKaSpecV γk⟩)
    | _ => none
  else if name = go!"/etcdserverpb.Lease/LeaseRevoke" then
    match lm with
    | .revocable => some (.unary ⟨leaseRevokeReqWire, leaseRevokeRespWire, leaseSpecMd (etcdLeaseRevokeSpecV γk), false⟩)
    | _ => none
  else none

/-! ### The member meets the view entries (for `Serve_dist`'s retirement) -/

theorem etcdLeaseGrantSpecV_M [EM : EtcdModel GF] (γl : GName) (γk γk' : KVNames) (hk : kvCongr γk' γk)
    (req : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) :
    etcdLeaseGrantSpecV γl γk req Φ ⊢ leaseRightPre γk' (etcdLeaseGrantSpecW γl) req Φ := by
  unfold etcdLeaseGrantSpecV etcdLeaseGrantSpecW leaseRightPre
  rw [kvLeaseRight_kvCongr hk]
  iintro ⟨#HKR, H⟩
  iframe HKR
  iintro %m %hm _ Hg
  iapply H $$ %m %hm Hg

theorem etcdLeaseGrantSpecPlainV_M [EM : EtcdModel GF] (γl : GName) (γk γk' : KVNames)
    (hk : kvCongr γk' γk) (req : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) :
    etcdLeaseGrantSpecPlainV γl γk req Φ ⊢ leaseRightPre γk' (etcdLeaseGrantSpecLiveW γl) req Φ := by
  unfold etcdLeaseGrantSpecPlainV etcdLeaseGrantSpecLiveW etcdLeaseGrantSpecGRW etcdLeaseGrantSpecGW
    leaseRightPre
  rw [kvLeaseRight_kvCongr hk]
  iintro ⟨#HKR, %hr, H⟩
  iframe HKR
  isplitl []
  · ipureintro
    exact hr
  · iintro %m %hm _ Hg
    iapply H $$ %m %hm Hg

/-- The revocable member meets the revocable `LeaseLeases` view entry, with a lower bound of its own
lessor (what it holds when serving). -/
theorem etcdLeaseLeasesSpecLiveV_M (γl : GName) (n : Nat) (u : Unit) (Φ : LeaseLeasesRespM → IProp GF) :
    lease.lessorLb γl n ∗ etcdLeaseLeasesSpecLiveV γl u Φ ⊢ etcdLeaseLeasesSpecLiveW γl u Φ := by
  unfold etcdLeaseLeasesSpecLiveV
  iintro ⟨Hlb, H | H⟩
  · iexact H
  · unfold etcdLeaseLeasesSpecLiveW
    iexists n
    isplitl [Hlb]
    · iexact Hlb
    · iintro %resp ⟨%j, -, Hids⟩
      iunfold lease.leaseIdsAt at Hids
      icases Hids with ⟨%σ, %Hσ, -⟩
      iapply H $$ %resp %Hσ.1

/-- The revocable member meets the `LeaseTimeToLive` view entry, with a lower bound of its own lessor. -/
theorem etcdLeaseTTLSpecV_M (γl : GName) (R : IProp GF) (n : Nat) (req : w64 × Bool)
    (Φ : LeaseTTLRespM → IProp GF) :
    lease.lessorLb γl n ∗ etcdLeaseTTLSpecV req Φ ⊢ etcdLeaseTTLSpecLiveW γl R req Φ := by
  unfold etcdLeaseTTLSpecV etcdLeaseTTLSpecLiveW
  iintro ⟨Hlb, H⟩
  iexists n
  isplitl [Hlb]
  · iexact Hlb
  · iintro %resp %hid _
    iapply H $$ %resp %hid

end leasespecs

/-! ## etcd's `Watch` stream at the view (#84 part 2, group W (c), 2026-12-05; `notes/p2-W.md`) -/

section watchwire
variable [GooseExts] [go_gctx : GoGlobalContext]
open go_etcd_io.etcd.api.v3

/-- A `WatchRequest`'s wire part (`v3rpc.pbWatchRequestU.wire`). -/
abbrev watchReqWire : ProtoWire :=
  ⟨etcdserverpb.WatchRequest.ty, v3rpc.WatchReqM, v3rpc.watchReqTree, inferInstance,
    some (fun m => v3rpc.watchReqEnc (v3rpc.watchReqWire m))⟩
/-- A `WatchResponse`'s wire part (`v3rpc.pbWatchResponseU.wire`). -/
abbrev watchRespWire : ProtoWire :=
  ⟨etcdserverpb.WatchResponse.ty, v3rpc.WatchRespM, v3rpc.watchRespTree, inferInstance,
    some (fun m => v3rpc.watchRespEnc (v3rpc.watchRespWire m))⟩

end watchwire

section watchsvc
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [GoLocalContext] [go.Semantics]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The client's content of a watch request, auth off** (`v3rpc.watchUp` at a member of a deployment with
auth off: the request restricted, `watchReqOk`, and a create's ghost bound on the auth store's published revision
`0`, which the member's `authPubLbM` at any mode holds, `authPubLbM_zero`). (No-mode N3 m5a, 2026-12-06: the
members run their auth store, `.on γa`, kept disabled; until then the member was at `.off`, whose `authPubLbM` is
`True`, and the bound was free.) -/
def watchUpV (_i : Nat) (m : v3rpc.WatchReqM) : IProp GF :=
  iprop(⌜v3rpc.watchReqOk m ∧ (match m with | .create c => c.bound = 0 | _ => True)⌝)

/-- **A member's watch server `R` and watch facts `W`, bound to the view's KV `γk`** (persistent,
heap-free; no raft or member ghost state): `R` is the member `mid`'s, in an auth mode `.on γa` (its tag's
mode, `auth.modeTag`, which `watchAuthedT` reads; no-mode N3 m5a, 2026-12-06: every member runs its auth store,
kept disabled in a deployment with auth off; until then the mode `off`); a log `W` certifies (`W.histLb`) is a prefix of a
state of `γk`'s KV that any read update at `γk` fires at (`client.srvKVFacts_fire`'s statement, at
`γk`); a compaction revision `W` permits (`W.crevOk`) is `-1` or `γk`'s permit (`srvKVFacts_cmp`'s); and
`W.histLb` is persistent (`v3rpc.srvWOk`'s law `□ ∀ L, W.histLb L -∗ □ W.histLb L`). The last is what makes the
fire law bind: it takes `□ W.histLb L`, while a response (`watchDnT` → `mvccOk` → `rcvSnapG`, `ctrlWatcherT`'s
`startRev = 0` arm) carries only `W.histLb L`; without it a `W` whose `histLb` is exclusive (`□ W.histLb L ⊢ False`)
meets the fire law vacuously and its server sends invented events (axiom review of 2026-12-05, refuted on paper:
`notes/axiom-review/p2-watch-c.md`). (#92 watchdist, 2026-12-10) And `W`'s laws the client's watch proof reads
(`client.srvWLaws` but its comparability law): certified logs prefix-closed, each well formed, of fewer than `2 ^ 63`
revisions, small, its keys short, and (#92 watchdist G1, 2026-12-10) writing each key at most once a revision
(`txn.NoDupKeysPerRev`, what `Watch_dist`'s exact event ranges rest on: true of the verified code by the fork's
`checkIntervals` fix `a86c6b486`, which refuses a transaction writing a key twice, so that the KV invariant's entries
carry `txn.txnKeysNodup` in their shape, `logShapeOn`; upstream etcd lets a nested transaction's put and a sibling's
delete of one key through, `issues/etcd-txn-check-intervals-sibling.md`); `crevOk` persistent; and every certified log a lower bound of the mono list
`W.nlog`, which the stream publishes (`v3rpc.auxOf`). The entry names its `R W` per response, but a stream has one
server (Go: one gRPC stream is one server's handler run): through the stream's published name, two responses' certified
logs are of one list, hence prefix-comparable (`monoListLbOwn`'s agreement), which the client's cursor needs across a
stream (`WatchCompl.cLog_cmp`). A real member's facts (`etcdstart.srvWOf`) have all of them (`ServeOffWatch.srvWOf_entryLaws`:
`srvApi.histLb`'s definition, `histLb_pure` and `histLb_noDup`). The list binds only within one stream: across a resume (which may
reach another member, with another list) a client keeps only what the fire law gives, a prefix of a state of `γk`. What binds a stream's events and compaction responses to the cluster's KV (`WatchDist.lean`'s
trigger (2): "the entry must bind the handler to `Γ`'s members"); a member at KV names `kvSame` to
`γk` has it from `srvKVFacts`. -/
def watchSrvAtV (γk : KVNames) (mid : w64) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) : IProp GF :=
  iprop(⌜R.mid = mid⌝ ∗ (∃ γa : auth.AuthNames, ⌜R.E.authMode = .on γa⌝ ∗ auth.modeTag R.tag (.on γa)) ∗
    (□ ∀ (L : mvcc.Log) (Q : KVState → IProp GF), □ W.histLb L -∗
      □ (AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) -∗
      |={⊤}=> ∃ (C : mvcc.Log) (lt : LeaseTable), □ Q (kvStateOf C lt) ∗ ⌜L <+: C⌝) ∗
    (□ ∀ c : Int, W.crevOk c -∗ ⌜c = -1⌝ ∨ kvCmpPermit γk c) ∗
    (□ ∀ L : mvcc.Log, W.histLb L -∗ □ W.histLb L) ∗
    (□ ∀ (L L' : mvcc.Log), ⌜L' <+: L⌝ -∗ W.histLb L -∗ W.histLb L') ∗
    (□ ∀ L : mvcc.Log, W.histLb L -∗ ⌜mvcc.LogWf' L ∧ L.length < 2 ^ 63 ∧ txn.LogSmall L ∧
      mvcc.LogPutsLe etcdKeyMax L ∧ txn.NoDupKeysPerRev L⌝) ∗
    (□ ∀ c : Int, W.crevOk c -∗ □ W.crevOk c) ∗
    (□ ∀ L : mvcc.Log, W.histLb L -∗ monoListLbOwn W.nlog L))

instance watchSrvAtV_persistent (γk : KVNames) (mid : w64) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) :
    Persistent (watchSrvAtV γk mid R W) := by
  unfold watchSrvAtV; infer_instance

/-- **The server's content of the `j`-th response `m` of a watch stream `γs` at the view** (not persistent:
`watchDnT` holds the response's exclusive tokens, `idTok`/`ansTok`): the in-process `v3rpc.watchDn` (over `watchDnT`, at the stream's token `auth.mdTokenOf md`) of some
member `mid`'s watch server and facts bound to `γk` (`watchSrvAtV`). The TLS fact is `True`, so that a
check's principal bound (`infoBoundT`, which `watchAuthedT` reads in an auth-on mode) holds of any caller: a client
of a deployment with auth off learns nothing from it. (Until no-mode N3 m5a, 2026-12-06, `watchSrvAtV` fixed the
mode `off`, where `watchAuthedT` does not read it.) -/
def etcdWatchDnV (γk : KVNames) (mid : w64) (md : GrpcMd) (γs : StreamNames) (j : Nat)
    (m : v3rpc.WatchRespM) : IProp GF :=
  iprop(∃ (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF), watchSrvAtV γk mid R W ∗
    v3rpc.watchDnT (fun _ => iprop(True)) γs R W (auth.mdTokenOf md) j m)

/-- **What a client learns of a watch stream at the view** (persistent): every response's content
gives `etcdWatchDnV` (one way: the in-process `watchStreamSpec`'s `∗-∗` restricted to the direction a
client reads). -/
def etcdWatchSpecV (γk : KVNames) (mid : w64) (md : GrpcMd) (γs : StreamNames)
    (Dn : Nat → v3rpc.WatchRespM → IProp GF) : IProp GF :=
  iprop(□ ∀ (j : Nat) (m : v3rpc.WatchRespM), Dn j m -∗ etcdWatchDnV γk mid md γs j m)

instance etcdWatchSpecV_persistent (γk : KVNames) (mid : w64) (md : GrpcMd) (γs : StreamNames)
    (Dn : Nat → v3rpc.WatchRespM → IProp GF) : Persistent (etcdWatchSpecV γk mid md γs Dn) := by
  unfold etcdWatchSpecV; infer_instance

/-- **etcd's `Watch` stream at the view** (heap-free): `/etcdserverpb.Watch/Watch` at the watch
messages' wire parts, requests `watchUpV`, responses `etcdWatchDnV γk mid`, clients' fact
`etcdWatchSpecV γk mid`; no other method. -/
def etcdWatchSvc (γk : KVNames) (mid : w64) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.Watch/Watch" then
    some (.stream ⟨watchReqWire, watchRespWire, watchUpV, etcdWatchDnV γk mid, etcdWatchSpecV γk mid⟩)
  else none

/-- The entry's specification holds of every stream at its own content (`grpcStreamSvcAt`'s first
condition). -/
theorem etcdWatchSpecV_own (γk : KVNames) (mid : w64) :
    ⊢ (□ ∀ (md : GrpcMd) (γs : StreamNames),
      etcdWatchSpecV (GF := GF) γk mid md γs (etcdWatchDnV γk mid md γs) : IProp GF) := by
  iintro !> %md %γs
  unfold etcdWatchSpecV
  iintro !> %j %m H
  iexact H

/-- A member's own stream content meets the view's, given its binding to the view (`watchSrvAtV`). -/
theorem etcdWatchDnV_of (γk : KVNames) (mid : w64) (md : GrpcMd) (γs : StreamNames)
    (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) (j : Nat) (m : v3rpc.WatchRespM) :
    watchSrvAtV γk mid R W ∗ v3rpc.watchDnT (fun _ => iprop(True)) γs R W (auth.mdTokenOf md) j m ⊢
      etcdWatchDnV γk mid md γs j m := by
  iintro ⟨#Hb, H⟩
  unfold etcdWatchDnV
  iexists R, W
  iframe Hb H

end watchsvc

section rangestream
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [GoLocalContext] [go.Semantics]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS
open go_etcd_io.etcd.api.v3 EtcdPb

/-- A `RangeStreamResponse`'s wire part (`v3rpc.pbRangeStreamResponse.wire`; #101 item 7). -/
abbrev rangeStreamRespWire : ProtoWire :=
  ⟨etcdserverpb.RangeStreamResponse.ty, RangeStreamRespC, v3rpc.rangeStreamRespTreeD,
    v3rpc.RangeStreamRespC.msgCountable, some v3rpc.rangeStreamRepEncM⟩

/-- **The `j`th message `m` of a range stream `γs` at the view** (persistent; #101 item 7, 2026-12-22): for the
stream's request `o` and the `j` messages `L` before `m`, `m` carries a chunk `c` (`rangeChunkMsgOk`, the header at
some cluster and member ids), its keys in `o`'s range, served from a read `sv` whose log is the KV model of a
lower bound `A` of the cluster's requested-entry log (`γk.rlog`, as `kvRevLbZ`), well formed and small (fewer than
`2 ^ 62` changes: the member's receipt), `o`'s
revision not after its header's and `sv.rv` the revision a `Range` of `o` reads there; and when `o` is served
exactly at `sv` (`rangeExact`), the key-values sent before `m` are a prefix of the range's result at `sv` and `c`
its slice at their count (`rangeChunkAt`). The member's `v3rpc.rangeDn` with its store's facts read on the
cluster (`monoListIdxOwn γs.up 0 o`, `monoListLbOwn γs.down L` are `upAt`'s, `downLb`'s bodies). -/
def etcdRangeStreamDnV (γk : KVNames) (γs : StreamNames) (j : Nat) (m : RangeStreamRespC) : IProp GF :=
  iprop(∃ (o : OpFull) (L : List RangeStreamRespC) (A : List EntryModel) (sv : RangeRead)
      (c : RangeChunkM) (cid mid : w64),
    monoListIdxOwn γs.up 0 o ∗ monoListLbOwn γs.down L ∗ monoListLbOwn γk.rlog A ∗
    ⌜L.length = j ∧ rangeChunkMsgOk c cid mid m ∧
      (∀ kv ∈ c.kvs, auth.inRange o.key o.base.rangeEnd kv.key) ∧
      sv.log = kvModel γk A ∧ mvcc.LogWf' sv.log ∧ 2 ≤ sv.log.length ∧ sv.log.length + 3 ≤ 2 ^ 63 ∧
      mvcc.logCh sv.log < 2 ^ 62 ∧
      sint.Z o.base.rev ≤ sint.Z sv.hdr ∧ sv.rv = sint.nat (mvcc.rangeRev sv.hdr o.base.rev) ∧
      (rangeExact o sv → rsKvs L = (rstream.streamKvs o sv.st).take (rsKvsLen L) ∧
        rangeChunkAt o sv (rsKvsLen L) c)⌝)

instance etcdRangeStreamDnV_persistent (γk : KVNames) (γs : StreamNames) (j : Nat) (m : RangeStreamRespC) :
    Persistent (etcdRangeStreamDnV (GF := GF) γk γs j m) := by
  unfold etcdRangeStreamDnV; infer_instance

/-- **The view entry's content of a range stream's message**: `etcdRangeStreamDnV` after an update
(persistent; reading a member's committed bound on the cluster's log takes the member's invariants). -/
def etcdRangeStreamDnUV (γk : KVNames) (γs : StreamNames) (j : Nat) (m : RangeStreamRespC) : IProp GF :=
  iprop(□ |={⊤}=> etcdRangeStreamDnV γk γs j m)

instance etcdRangeStreamDnUV_persistent (γk : KVNames) (γs : StreamNames) (j : Nat) (m : RangeStreamRespC) :
    Persistent (etcdRangeStreamDnUV (GF := GF) γk γs j m) := by
  unfold etcdRangeStreamDnUV; infer_instance

/-- **What a client learns of a range stream at the view** (persistent): every message's content gives
`etcdRangeStreamDnUV`. It names no metadata (auth off). -/
def etcdRangeStreamSpecV (γk : KVNames) (γs : StreamNames)
    (Dn : Nat → RangeStreamRespC → IProp GF) : IProp GF :=
  iprop(□ ∀ (j : Nat) (m : RangeStreamRespC), Dn j m -∗ etcdRangeStreamDnUV γk γs j m)

instance etcdRangeStreamSpecV_persistent (γk : KVNames) (γs : StreamNames)
    (Dn : Nat → RangeStreamRespC → IProp GF) : Persistent (etcdRangeStreamSpecV (GF := GF) γk γs Dn) := by
  unfold etcdRangeStreamSpecV; infer_instance

/-- The view entry's specification holds of every stream at its own content. -/
theorem etcdRangeStreamSpecV_own (γk : KVNames) :
    ⊢ (□ ∀ (γs : StreamNames), etcdRangeStreamSpecV (GF := GF) γk γs (etcdRangeStreamDnUV γk γs) : IProp GF) := by
  iintro !> %γs
  unfold etcdRangeStreamSpecV
  iintro !> %j %m H
  iexact H

end rangestream

section table
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]

/-- **etcd's KV methods at the KV names `γk`** (heap-free): `Put`, `Range`, `DeleteRange`, `Txn` and
`Compact` at their messages' wire parts and the view specs `client.etcdPutSpecV γk`, ... (the specs
naming no member, which the client's `isKv` registers; `Txn`'s the wider `client.etcdTxnSpecVLW`, which also
admits a leased transaction at the revocable lease mode, #90 step 2 (c), 2026-12-08), each flagged as never
refusing (`nr`), `Range`, `DeleteRange` and `Compact` also as never answered with the no-space text
(`client.neverNoSpace`, #89, 2026-12-24); and (#101 item 7, 2026-12-22) the `RangeStream` stream (`etcdRangeStreamSpecV γk`); no other method. -/
def etcdKvSvcW (γk : KVNames) (wl : Option KVWl) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.KV/Put" then
    some (.unary ⟨client.putReqWire, client.putRespWire, client.etcdPutSpecVW γk wl, true⟩)
  else if name = go!"/etcdserverpb.KV/Range" then
    some (.unary ⟨client.rangeReqWire, client.rangeRespWire, client.neverNoSpace (client.etcdRangeSpecV γk), true⟩)
  else if name = go!"/etcdserverpb.KV/DeleteRange" then
    some (.unary ⟨client.delReqWire, client.delRespWire, client.neverNoSpace (client.etcdDeleteSpecVW γk wl), true⟩)
  else if name = go!"/etcdserverpb.KV/Txn" then
    some (.unary ⟨client.txnReqWire, client.txnRespWire, client.etcdTxnSpecVLW γk wl, true⟩)
  else if name = go!"/etcdserverpb.KV/Compact" then
    some (.unary ⟨client.compactReqWire, client.compactRespWire, client.neverNoSpace (client.etcdCompactSpecV γk), true⟩)
  else if name = go!"/etcdserverpb.KV/RangeStream" then
    some (.stream ⟨client.rangeReqWire, rangeStreamRespWire, fun _ _ => iprop(True),
      fun _ => etcdRangeStreamDnUV γk, fun _ => etcdRangeStreamSpecV γk⟩)
  else none

/-- **`etcdKvSvcW` at no workload restriction** (FIT (A) step 2, #81): the table every caller before FIT (A)
names; its `Put` entry's spec differs from `etcdPutSpecV` only by `⌜KVOp.inWO none _⌝`, which holds
(`KVOp.inWO_none`), its `Txn` entry's is wider than `etcdTxnSpecV` (`client.etcdTxnSpecVLW_none`). -/
def etcdKvSvc (γk : KVNames) : GrpcSvc GF := etcdKvSvcW γk none

/-- **etcd's `Watch` stream at an auth-on view**: `/etcdserverpb.Watch/Watch` at the watch messages' wire parts,
requests `watchUpVOn`, responses `etcdWatchDnVOn`, clients' fact `etcdWatchSpecVOn`; no other method. -/
def authon.etcdWatchSvcOn (Γ : DistView) (mid : w64) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.Watch/Watch" then
    some (.stream ⟨watchReqWire, watchRespWire, authon.watchUpVOn Γ mid, authon.etcdWatchDnVOn Γ mid,
      authon.etcdWatchSpecVOn Γ mid⟩)
  else none

/-- **etcd's table at the member `mid` of an auth-on view `Γ`** (#84 part 2 AO3; heap-free; `notes/p2-AO3.md`): the
fifteen entries written since AO2 (`SvcOnDefs.lean`, each proved both ways in `AuthOn*.lean`), every unary one flagged
as possibly refusing (`nr = false`: an auth-on member refuses a call its check rejects), at its messages' wire parts:

* `KV`: `Put`, `Range`, `DeleteRange`, `Txn` (`authon.etcdPutSpecVOn Γ`, `etcdRangeSpecVOn Γ mid`,
  `etcdDeleteSpecVOn Γ`, `etcdTxnSpecVOn Γ mid`);
* `Lease`: `LeaseGrant`, `LeaseRevoke`, `LeaseLeases`, `LeaseTimeToLive` (`etcdLeaseGrantSpecVOn Γ mid`,
  `etcdLeaseRevokeSpecVOn Γ mid`, `etcdLeaseLeasesSpecVOn Γ mid`, `etcdLeaseTTLSpecVOn Γ mid`), only in the revocable
  lease mode (`Γ.kv.lm = .revocable`; #84 7728922654, 2026-12-15: a lease-free table promises nothing about leases, as
  the auth-off `etcdLeaseSvc` at `.none`);
* `Watch` (`etcdWatchSvcOn Γ mid`, a stream);
* `Auth`: `Authenticate` (`authon.etcdAuthenticateSpecV Γ mid`, since #84 part 2 (a3), 2026-12-06), `UserAdd`,
  `UserGrantRole`, `RoleAdd`, `RoleGrantPermission`, `AuthEnable` (`etcdUserAddSpecV Γ`, ...); and (#101 item 6,
  2026-12-21, the `authAdmin` workload) `AuthDisable`, `UserDelete`, `UserRevokeRole`, `RoleRevokePermission`,
  `RoleDelete`, `UserChangePassword` (`etcdAuthDisableSpecV Γ`, ...; at the descriptor-backed models'
  wire parts, `client/v3/InvAuthAdmin.lean`).

`Authenticate`'s entry: AO2's (every error allowed with no content) was refuted (`notes/axiom-review/p2-AO3.md`):
clientv3's `getToken` turns `ErrAuthNotEnabled` into a successful `New`, so a fake server answering it met the entry
while `New_user_dist`'s post (`passwordChecked`/`enabledVerdict` at `Γ.au mid`) was false. Since (a3) the entry carries
the store's check on success (`passwordOkV`) and an error clause: the description `authNotEnabledDesc` only under
`enabledVerdict (.on (Γ.au mid)) false` (`notes/p2-authn.md` §9).

`Lease/LeaseTimeToLive`'s entry (#84 part 2 TTL, 2026-12-07; until then the axiom `etcdSvcRest`'s, with no law)
carries, with keys, the server's check on each key the reply returns (`Lease_TimeToLiveOn_dist`'s).

Every other name has no entry. -/
def etcdSvcOn (Γ : DistView) (mid : w64) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.KV/Put" then
    some (.unary ⟨client.putReqWire, client.putRespWire, authon.etcdPutSpecVOn Γ, false⟩)
  else if name = go!"/etcdserverpb.KV/Range" then
    some (.unary ⟨client.rangeReqWire, client.rangeRespWire, authon.etcdRangeSpecVOn Γ mid, false⟩)
  else if name = go!"/etcdserverpb.KV/DeleteRange" then
    some (.unary ⟨client.delReqWire, client.delRespWire, authon.etcdDeleteSpecVOn Γ, false⟩)
  else if name = go!"/etcdserverpb.KV/Txn" then
    some (.unary ⟨client.txnReqWire, client.txnRespWire, authon.etcdTxnSpecVOn Γ mid, false⟩)
  else if name = go!"/etcdserverpb.Lease/LeaseGrant" then
    if Γ.kv.lm = .revocable then some (.unary ⟨leaseGrantReqWire, leaseGrantRespWire, authon.etcdLeaseGrantSpecVOn Γ mid, false⟩) else none
  else if name = go!"/etcdserverpb.Lease/LeaseRevoke" then
    if Γ.kv.lm = .revocable then some (.unary ⟨leaseRevokeReqWire, leaseRevokeRespWire, authon.etcdLeaseRevokeSpecVOn Γ mid, false⟩) else none
  else if name = go!"/etcdserverpb.Lease/LeaseLeases" then
    if Γ.kv.lm = .revocable then some (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire, authon.etcdLeaseLeasesSpecVOn Γ mid, false⟩) else none
  else if name = go!"/etcdserverpb.Lease/LeaseTimeToLive" then
    if Γ.kv.lm = .revocable then some (.unary ⟨leaseTTLReqWire, leaseTTLRespWire, authon.etcdLeaseTTLSpecVOn Γ mid, false⟩) else none
  else if name = go!"/etcdserverpb.Watch/Watch" then
    authon.etcdWatchSvcOn Γ mid name
  else if name = go!"/etcdserverpb.Auth/Authenticate" then
    some (.unary ⟨authenticateReqWire, authenticateRespWire, authon.etcdAuthenticateSpecV Γ mid, false⟩)
  else if name = go!"/etcdserverpb.Auth/UserAdd" then
    some (.unary ⟨userAddReqWire, { authEmptyRespWire go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty with enc := some authUserAddRepEncM },
      authon.etcdUserAddSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/UserGrantRole" then
    some (.unary ⟨userGrantRoleReqWire, { authEmptyRespWire go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty with enc := some authUserGrantRoleRepEncM },
      authon.etcdUserGrantRoleSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/RoleAdd" then
    some (.unary ⟨roleAddReqWire, { authEmptyRespWire go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty with enc := some authRoleAddRepEncM },
      authon.etcdRoleAddSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/RoleGrantPermission" then
    some (.unary ⟨roleGrantPermissionReqWire,
      { authEmptyRespWire go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty with enc := some authRoleGrantPermissionRepEncM },
      authon.etcdRoleGrantPermissionSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/AuthEnable" then
    some (.unary ⟨authEnableReqWire, { authEmptyRespWire go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty with enc := some authEnableRepEncM },
      authon.etcdAuthEnableSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/AuthDisable" then
    some (.unary ⟨authDisableReqWire, authDisableRespWire, authon.etcdAuthDisableSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/UserDelete" then
    some (.unary ⟨authUserDeleteReqWire, authUserDeleteRespWire, authon.etcdUserDeleteSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/UserRevokeRole" then
    some (.unary ⟨authUserRevokeRoleReqWire, authUserRevokeRoleRespWire, authon.etcdUserRevokeRoleSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/RoleRevokePermission" then
    some (.unary ⟨authRoleRevokePermissionReqWire, authRoleRevokePermissionRespWire, authon.etcdRoleRevokePermissionSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/RoleDelete" then
    some (.unary ⟨authRoleDeleteReqWire, authRoleDeleteRespWire, authon.etcdRoleDeleteSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/UserChangePassword" then
    some (.unary ⟨authUserChangePasswordReqWire, authUserChangePasswordRespWire, authon.etcdUserChangePasswordSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/UserGet" then
    some (.unary ⟨authUserGetReqWire, authUserGetRespWire, authon.etcdAuthQuerySpecV authQUserGet Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/UserList" then
    some (.unary ⟨authUserListReqWire, authUserListRespWire, authon.etcdAuthQuerySpecV authQUserList Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/RoleGet" then
    some (.unary ⟨authRoleGetReqWire, authRoleGetRespWire, authon.etcdAuthQuerySpecV authQRoleGet Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/RoleList" then
    some (.unary ⟨authRoleListReqWire, authRoleListRespWire, authon.etcdAuthQuerySpecV authQRoleList Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/AuthStatus" then
    some (.unary ⟨authStatusReqWire, authStatusRespWire, authon.etcdAuthQuerySpecV authQAuthStatus Γ, false⟩)
  else none

/-- **etcd's service table for the member `mid` of the cluster view `Γ`** (heap-free: every machine
holds the same table). With auth off (`Γ.auth = false`), etcd's KV methods are `etcdKvSvc Γ.kv`'s: the
view specs at the cluster's KV names, flagged as never refusing; its lease methods `etcdLeaseSvc`'s at
the member's lessor (#84 part 2, L); its `Watch` stream `etcdWatchSvc Γ.kv mid`'s (#84 part 2, W (c),
2026-12-05); and every other method has no entry (`none`: a server serves it by registering nothing
under its name, every call gets `Unimplemented`, and no client spec can call it). With auth on (#84 part 2
AO3, 2026-12-05) its entries are `etcdSvcOn Γ mid`'s: fifteen auth-on entries (`Authenticate`'s since (a3),
2026-12-06, `LeaseTimeToLive`'s since TTL, 2026-12-07), possibly refusing, every other method none. Until AO3 every
auth-on entry was the axiom `etcdSvcRest`'s (no law; gone with TTL).

What serving it claims (`Serve_dist`, `grpcServesEnt`): an auth-off member's KV handlers, through its
interceptors, meet the view specs (its in-process specs at names `kvCongr` to `Γ.kv`, `etcdPutSpecV_M`,
...) and never return a refusal (`grpcRunNRMd`): with auth off no auth refusal occurs, and the member is
a voter for its whole life (`ServeDist.lean`; `notes/etcdsvc-b.md`).

The guard `Γ.auth = false` is interim: there are no auth modes (one KV model, `nomode` N1-N4); once the
KV view specs are single (N4) the guard goes and auth-on members serve the same entries. -/
def etcdSvc (Γ : DistView) (mid : w64) : GrpcSvc GF := fun name =>
  if Γ.auth = false then
    (etcdKvSvc (GF := GF) Γ.kv name <|> etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv Γ.kv.lm name <|>
      etcdWatchSvc (GF := GF) Γ.kv mid name)
  else etcdSvcOn Γ mid name

/-- **`etcdSvc` within the cluster's workload `wl`** (FIT (A) step 2, #81): its auth-off KV entries
`etcdKvSvcW Γ.kv wl`'s (the `Put` and `Txn` clients' writes within `wl`); the rest `etcdSvc`'s. At `none`,
`etcdSvc` (`etcdSvc_eq_W`, `rfl`). -/
def etcdSvcW (Γ : DistView) (wl : Option KVWl) (mid : w64) : GrpcSvc GF := fun name =>
  if Γ.auth = false then
    (etcdKvSvcW (GF := GF) Γ.kv wl name <|> etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv Γ.kv.lm name <|>
      etcdWatchSvc (GF := GF) Γ.kv mid name)
  else etcdSvcOn Γ mid name

theorem etcdSvc_eq_W (Γ : DistView) (mid : w64) : etcdSvc (GF := GF) Γ mid = etcdSvcW Γ none mid := rfl

/-- An auth-off table's lease entries are `etcdLeaseSvc`'s at the member's lessor, for the names no KV
entry has. -/
theorem etcdSvc_lease (Γ : DistView) (mid : w64) (name : GoString) (e : GrpcSvcEntry GF)
    (hauth : Γ.auth = false) (hkv : etcdKvSvc (GF := GF) Γ.kv name = none)
    (h : etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv Γ.kv.lm name = some e) :
    etcdSvc (GF := GF) Γ mid name = some e := by
  unfold etcdSvc
  rw [if_pos hauth, hkv, h]
  rfl

theorem etcdKvSvc_lease (γk : KVNames) (name : GoString)
    (h : name = go!"/etcdserverpb.Lease/LeaseGrant" ∨ name = go!"/etcdserverpb.Lease/LeaseLeases" ∨
      name = go!"/etcdserverpb.Lease/LeaseTimeToLive") :
    etcdKvSvc (GF := GF) γk name = none := by
  unfold etcdKvSvc etcdKvSvcW
  rcases h with rfl | rfl | rfl <;> simp (config := { decide := true })

theorem etcdSvc_kv (Γ : DistView) (mid : w64) (name : GoString) (e : GrpcSvcEntry GF)
    (hauth : Γ.auth = false) (h : etcdKvSvc (GF := GF) Γ.kv name = some e) :
    etcdSvc (GF := GF) Γ mid name = some e := by
  unfold etcdSvc
  rw [if_pos hauth, h]
  rfl

theorem etcdKvSvc_put (γk : KVNames) :
    etcdKvSvc (GF := GF) γk go!"/etcdserverpb.KV/Put" =
      some (.unary ⟨client.putReqWire, client.putRespWire, client.etcdPutSpecVW γk none, true⟩) := by
  unfold etcdKvSvc etcdKvSvcW
  rw [if_pos rfl]

theorem etcdKvSvc_range (γk : KVNames) :
    etcdKvSvc (GF := GF) γk go!"/etcdserverpb.KV/Range" =
      some (.unary ⟨client.rangeReqWire, client.rangeRespWire, client.neverNoSpace (client.etcdRangeSpecV γk), true⟩) := by
  unfold etcdKvSvc etcdKvSvcW
  rw [if_neg (by decide), if_pos rfl]

theorem etcdKvSvc_delete (γk : KVNames) :
    etcdKvSvc (GF := GF) γk go!"/etcdserverpb.KV/DeleteRange" =
      some (.unary ⟨client.delReqWire, client.delRespWire, client.neverNoSpace (client.etcdDeleteSpecVW γk none), true⟩) := by
  unfold etcdKvSvc etcdKvSvcW
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem etcdKvSvc_txn (γk : KVNames) :
    etcdKvSvc (GF := GF) γk go!"/etcdserverpb.KV/Txn" =
      some (.unary ⟨client.txnReqWire, client.txnRespWire, client.etcdTxnSpecVLW γk none, true⟩) := by
  unfold etcdKvSvc etcdKvSvcW
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem etcdKvSvc_compact (γk : KVNames) :
    etcdKvSvc (GF := GF) γk go!"/etcdserverpb.KV/Compact" =
      some (.unary ⟨client.compactReqWire, client.compactRespWire, client.neverNoSpace (client.etcdCompactSpecV γk),
        true⟩) := by
  unfold etcdKvSvc etcdKvSvcW
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

end table

section addr
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The address `a` serves etcd's calls for the member `mid` of the view `Γ`** (persistent): `a`
serves etcd's table (`grpcAddrAt`: its net-library protocols are grpc's opaque `grpcCliPI`/`grpcSrvPI`
for the table, over a slot map). #24's `∃ σ, depSlotsCtx ∗ grpcAddrAt a (etcdSvc …)` (`grpcAddrAt`
holds `depSlotsCtx`). -/
def etcdAddrAt (a : GoString) (Γ : DistView) (mid : w64) : IProp GF :=
  iprop(∃ σ : NetSlotGS, grpcAddrAt (Gg := Gg) (π := π) (σ := σ) a (etcdSvc (GF := GF) Γ mid))

instance etcdAddrAt_persistent (a : GoString) (Γ : DistView) (mid : w64) :
    Persistent (etcdAddrAt (GF := GF) a Γ mid) := by
  unfold etcdAddrAt; infer_instance

/-- **`etcdAddrAt` within the cluster's workload `wl`** (persistent; FIT (A) step 2, #81): `a` serves
`etcdSvcW Γ wl mid`, what a member of a cluster pinned at `wl` serves (`Serve_dist`). At `none`,
`etcdAddrAt` (`etcdAddrAt_eq_W`, `rfl`). -/
def etcdAddrAtW (a : GoString) (Γ : DistView) (wl : Option KVWl) (mid : w64) : IProp GF :=
  iprop(∃ σ : NetSlotGS, grpcAddrAt (Gg := Gg) (π := π) (σ := σ) a (etcdSvcW (GF := GF) Γ wl mid))

instance etcdAddrAtW_persistent (a : GoString) (Γ : DistView) (wl : Option KVWl) (mid : w64) :
    Persistent (etcdAddrAtW (GF := GF) a Γ wl mid) := by
  unfold etcdAddrAtW; infer_instance

theorem etcdAddrAt_eq_W (a : GoString) (Γ : DistView) (mid : w64) :
    etcdAddrAt (GF := GF) a Γ mid = etcdAddrAtW a Γ none mid := rfl

/-- **etcd's `Range` entry of a member with the floor `fl`** (#102 item 9, 2026-12-22): `etcdKvSvcW`'s, at
`client.etcdRangeSpecVF`, which a caller may use as `etcdRangeSpecV` (`client.etcdRangeSpecV_VF`). -/
def rangeEntF (γk : KVNames) (fl : Nat → IProp GF) : GrpcSvcEntry GF :=
  .unary ⟨client.rangeReqWire, client.rangeRespWire, client.neverNoSpace (client.etcdRangeSpecVF γk fl), true⟩

/-- **The table `Svc` serves the methods of the member `mid` of `Γ`**: each entry of `etcdSvc Γ mid` with its
specification and refusal flag, but `Range`'s possibly at a floor of the member's (`rangeEntF`). -/
def svcServes (Γ : DistView) (mid : w64) (Svc : GrpcSvc GF) : Prop :=
  ∀ name e, etcdSvc (GF := GF) Γ mid name = some e →
    Svc name = some e ∨ (name = go!"/etcdserverpb.KV/Range" ∧ ∃ fl, Svc name = some (rangeEntF Γ.kv fl))

theorem svcServes.ne {Γ : DistView} {mid : w64} {Svc : GrpcSvc GF} (h : svcServes Γ mid Svc) {name : GoString}
    {e : GrpcSvcEntry GF} (he : etcdSvc Γ mid name = some e) (hn : name ≠ go!"/etcdserverpb.KV/Range") :
    Svc name = some e :=
  (h name e he).resolve_right fun h => hn h.1

/-- A single real service at `a` with every method of the member (`svcServes`). Auth-on stays exact. -/
def callerAddrAt (a : GoString) (Γ : DistView) (mid : w64) : IProp GF :=
  iprop(∃ (σ : NetSlotGS) (Svc : GrpcSvc GF),
    grpcAddrAt (Gg := Gg) (π := π) (σ := σ) a Svc ∗
    ⌜svcServes Γ mid Svc⌝ ∗
    ⌜Γ.auth = true → Svc = etcdSvc Γ mid⌝)

instance callerAddrAt_persistent (a : GoString) (Γ : DistView) (mid : w64) :
    Persistent (callerAddrAt (GF := GF) a Γ mid) := by
  unfold callerAddrAt; infer_instance

theorem callerAddrAt_of_addr (a : GoString) (Γ : DistView) (mid : w64) :
    etcdAddrAt (GF := GF) a Γ mid ⊢ callerAddrAt a Γ mid := by
  unfold callerAddrAt etcdAddrAt
  iintro ⟨%σ, #Ha⟩
  iexists σ, (etcdSvc (GF := GF) Γ mid)
  iframe Ha
  isplitl []
  · ipureintro; exact fun _ _ h => .inl h
  ipureintro; exact fun _ => rfl

theorem callerAddrAt_authOn (a : GoString) (Γ : DistView) (mid : w64) (ha : Γ.auth = true) :
    callerAddrAt (GF := GF) a Γ mid ⊢ etcdAddrAt a Γ mid := by
  unfold callerAddrAt etcdAddrAt
  iintro ⟨%σ, %Svc, #Ha, -, %h⟩
  have heq := h ha
  subst Svc
  iexists σ
  iexact Ha

/-- **Every endpoint serves the methods of a member of the view `Γ`** (persistent): what a client of several
endpoints (`etcdstart.NewClients eps`) takes. -/
def membersAt (eps : List GoString) (Γ : DistView) : IProp GF :=
  iprop([∗list] a ∈ eps, ∃ mid : w64, callerAddrAt (GF := GF) a Γ mid)

instance membersAt_persistent (eps : List GoString) (Γ : DistView) :
    Persistent (membersAt (GF := GF) eps Γ) := by
  unfold membersAt; infer_instance

/-- One endpoint's address fact is the endpoints' fact of the one-element list. -/
theorem membersAt_one_of_caller (a : GoString) (Γ : DistView) (mid : w64) :
    callerAddrAt (GF := GF) a Γ mid ⊢ membersAt [a] Γ := by
  iintro #H
  iunfold membersAt
  iapply BigSepL.bigSepL_singleton.2
  iexists mid
  iexact H

theorem membersAt_one (a : GoString) (Γ : DistView) (mid : w64) :
    etcdAddrAt (GF := GF) a Γ mid ⊢ membersAt [a] Γ :=
  (callerAddrAt_of_addr a Γ mid).trans (membersAt_one_of_caller a Γ mid)

/-- **The start law** (`notes/putget-dist-plan.md` §12; proved since the S2 interface switch, 2026-11-24,
where it was an axiom): the deployment's start sets the unset address `a` to serve etcd's table for
`(Γ, mid)`, over a fresh slot map (`depSlots_alloc`, then `grpc_addr_set`). It spends `addrUnset a`:
`a`'s pending set, its token and its listening token, so `a` is set at most once (`netLisTok_excl`). It is
not the only source of `etcdAddrAt`: `net.Listen`'s `netAddrLeft` sets a table too (`addr_set_proto_tok`), and
`etcdAddrAt`'s `addrProto` lets its holder listen at `a` (`listen_au`). With the old `bridge.New` that refuted
the client contracts (review 4); since 2026-11-24 `bridge.New` also consumes `netAddrLeft a`, which neither
route leaves (`notes/axiom-review/bridge-addrleft.md`). -/
theorem etcdAddr_set (E : CoPset) (a : GoString) (Γ : DistView) (mid : w64) :
    ⊢ regCtx (Gg := Gg) -∗ addrUnset (Gg := Gg) a ={E}=∗ etcdAddrAt (GF := GF) a Γ mid := by
  iintro #Hreg Hu
  imod depSlots_alloc (Gg := Gg) E with ⟨%σ, #Hs⟩
  imod grpc_addr_set (Gg := Gg) (σ := σ) E a (etcdSvc (GF := GF) Γ mid) $$ Hreg Hs Hu with #Ha
  imodintro
  unfold etcdAddrAt
  iexists σ
  iexact Ha

end addr

end etcd_dist
end EtcdGrove
end Perennial

end

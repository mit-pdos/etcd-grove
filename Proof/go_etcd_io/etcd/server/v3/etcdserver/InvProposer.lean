/-
The request path's proposer side (`v3_server.go`'s `processInternalRaftRequestOnce`, `raftRequest`,
`Put`, `DeleteRange`, the writing `Txn`): the shared vocabulary of their specs. Lean-first (no
Rocq counterpart); the request path's unit 2 (2026-10-12); plan: `notes/decisions.md`, "The
request path".

**The request** (pure): the requests the server builds (`irrPut`, `irrDeleteRange`, `irrTxn`:
one field set, no id, no header), the request limit (`exceedsLimit`, `util.go`'s
`exceedsRequestLimit`: wrapping `uint64` sums, as the code), the request's metric label
(`reqTypeName`, `getRequestType`'s switch).

**In the heap**: the request before its header is set (`irrNoHdrIs`: every field but `Header`
read-only, as `apply.internalRaftRequestIs`; the proposer owns `Header` and writes it).

**The server, as a proposer sees it** (`isServerReq s E ρ`, persistent): the fields the request
path reads (the id generator `idGen`, the wait `waitInv`, the raft node `srvRaftNode`, the
configuration's `MaxRequestBytes`, feature gate, `ClientCertAuthEnabled`, election ticks, tick
length, the auth store's request side `isReqAuth`, the `done` channel, the member id, the
leader's atomic, the cluster and the transport, the applied and committed indices' invariants at
some read names, `srvIndexInvs`: 2026-10-13, unit 4b), and two
invariants of the request path's ghost state: the **mint** (`srvMintInv`: the authority of raft's
fresh-data tokens; every token is of data that decode to a request claimed under its id, so a
proposer that claims a fresh id for its data mints the data's token: `srv_claim_mint`; and, since
2026-10-16, stage R7b, the read contexts' mint `srvRdFreshInv`: the read loop's request ids mint
raft's fresh read-context tokens and read credits, `srvRdFresh_mint`), and (2026-10-14,
unit T1) the **KV invariant** (`kvInvOff ρ.raft ρ.kv`: the server's half of raft's committed log with
the KV ghost state; a proposal's update is built from it, `kv_prop_au`; until then the client
log's other half, `srvCLogInv`, and a trivial update).

**The proposer's own resources**: a reader slot of `s.leadTimeMu` (`srvLeadTimeReader`:
`parseProposeCtxErr` read-locks it, Perennial's `RWMutex` admits a bounded number of readers,
so each request goroutine holds a token) and (rdslot, 2026-11-22) with it one of the transport's
(`srvTrReader`: `ActiveSince` read-locks its peer table) and one id credit (`idCred ρ.ids 1`: the premise that a
process serves fewer than `2 ^ 48` requests).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RecvLimit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.features.Defs
public import Spec.google_golang_org.protobuf.proto.MarshalIRR
public import Spec.go_etcd_io.raft.v3.Api
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerUrls

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

/-! ## The request, purely -/

/-- The request with nothing set (`&pb.InternalRaftRequest{}`). -/
def apply.irrEmpty : apply.IRRModel where
  id := W64 0
  header := none
  range := none
  put := none
  deleteRange := none
  txnW := none
  compaction := none
  leaseGrant := none
  leaseRevoke := none
  alarm := none
  leaseCheckpoint := none
  leaseRevokeClaim := W64 0
  leasePrimary := none
  authEnable := false
  authDisable := false
  authStatus := false
  authenticate := none
  authUserAdd := none
  authUserDelete := none
  authUserGet := none
  authUserChangePassword := none
  authUserGrantRole := none
  authUserRevokeRole := none
  authUserList := false
  authRoleList := false
  authRoleAdd := none
  authRoleDelete := none
  authRoleGet := none
  authRoleGrantPermission := none
  authRoleRevokePermission := none
  clusterVersionSet := none
  clusterMemberAttrSet := none
  downgradeInfoSet := none
  downgradeVersionTest := false

/-- `&pb.InternalRaftRequest{Compaction: r}`, for `r` at the revision `rev` (`EtcdServer.Compact`'s). -/
def irrCompaction (rev : w64) : apply.IRRModel := { apply.irrEmpty with compaction := some rev }

/-- `Compact`'s request at a revision `≥ 1` is a compaction in M2's scope. -/
theorem compactPropOk_irrCompaction (rev : w64) (h : 1 ≤ sint.Z rev) :
    compactPropOk (irrCompaction rev) :=
  ⟨⟨by simp [apply.dispatchKind, irrCompaction, apply.irrEmpty], rev, rfl, h⟩,
    by simp [apply.noSideEffect, irrCompaction, apply.irrEmpty],
    by simp [apply.needAdminPermission, irrCompaction, apply.irrEmpty]⟩

/-- `&pb.InternalRaftRequest{Put: r}` for `r` holding `op`. -/
def irrPut (op : OpFull) : apply.IRRModel := { apply.irrEmpty with put := some op }
/-- `&pb.InternalRaftRequest{DeleteRange: r}`. -/
def irrDeleteRange (op : OpFull) : apply.IRRModel :=
  { apply.irrEmpty with deleteRange := some op }
/-- `&pb.InternalRaftRequest{Txn: r}` for `r` holding the wire transaction `tw` (E3e: its model
`tw.toModel` until then). -/
def irrTxn (tw : txn.TxnModelW) : apply.IRRModel := { apply.irrEmpty with txnW := some tw }
/-- `&pb.InternalRaftRequest{LeaseGrant: r}` for `r` of id `id` and TTL `ttl` (auth-lease S3b). -/
def irrLeaseGrant (id ttl : w64) : apply.IRRModel := { apply.irrEmpty with leaseGrant := some ⟨id, ttl⟩ }
/-- `&pb.InternalRaftRequest{LeaseRevoke: r}` for `r` of id `id` (auth-lease S3b). -/
def irrLeaseRevoke (id : w64) : apply.IRRModel := { apply.irrEmpty with leaseRevoke := some id }

@[simp] theorem irrTxn_txn (tw : txn.TxnModelW) : (irrTxn tw).txn = some tw.toModel := rfl
@[simp] theorem irrTxn_txnW (tw : txn.TxnModelW) : (irrTxn tw).txnW = some tw := rfl
@[simp] theorem irrEmpty_txn : apply.irrEmpty.txn = none := rfl

/-- `irrTxn tw` is within protobuf's recursion limit if its transaction is. -/
theorem apply.irrDepthOk_irrTxn {tw : txn.TxnModelW} (h : apply.txnDepthOk tw.toModel) :
    apply.irrDepthOk (irrTxn tw) := by
  intro t ht; simp only [irrTxn_txn, Option.some.injEq] at ht; subst ht; exact h

/-- **`exceedsRequestLimit(ai, ci, r, enable)`** (`util.go`), `prio` = `isPriorityRequest(r)`
(a lease revocation): the committed index more than `maxNormalGap` (5000) past the applied one,
unless a priority request with the feature enabled is within `maxPriorityGap` (10000); the sums
in `uint64`, wrapping, as the code. -/
def exceedsLimit (ai ci : w64) (prio enable : Bool) : Bool :=
  if uint.Z ci ≤ uint.Z (ai + W64 5000) then false
  else if enable && prio && decide (uint.Z ci ≤ uint.Z (ai + W64 10000)) then false
  else true

/-- **`getRequestType(r)`**: the metric label, the first set field in the switch's order. -/
def reqTypeName (rq : apply.IRRModel) : GoString :=
  if rq.range.isSome then go!"Range"
  else if rq.put.isSome then go!"Put"
  else if rq.deleteRange.isSome then go!"DeleteRange"
  else if rq.txn.isSome then go!"Txn"
  else if rq.compaction.isSome then go!"Compaction"
  else if rq.leaseGrant.isSome then go!"LeaseGrant"
  else if rq.leaseRevoke.isSome then go!"LeaseRevoke"
  else if rq.leaseCheckpoint.isSome then go!"LeaseCheckpoint"
  else if rq.alarm.isSome then go!"Alarm"
  else if rq.authenticate.isSome then go!"Authenticate"
  else if rq.authEnable then go!"AuthEnable"
  else if rq.authDisable then go!"AuthDisable"
  else if rq.authStatus then go!"AuthStatus"
  else if rq.authUserAdd.isSome then go!"AuthUserAdd"
  else if rq.authUserDelete.isSome then go!"AuthUserDelete"
  else if rq.authUserChangePassword.isSome then go!"AuthUserChangePassword"
  else if rq.authUserGrantRole.isSome then go!"AuthUserGrantRole"
  else if rq.authUserGet.isSome then go!"AuthUserGet"
  else if rq.authUserRevokeRole.isSome then go!"AuthUserRevokeRole"
  else if rq.authRoleAdd.isSome then go!"AuthRoleAdd"
  else if rq.authRoleGrantPermission.isSome then go!"AuthRoleGrantPermission"
  else if rq.authRoleGet.isSome then go!"AuthRoleGet"
  else if rq.authRoleRevokePermission.isSome then go!"AuthRoleRevokePermission"
  else if rq.authRoleDelete.isSome then go!"AuthRoleDelete"
  else if rq.authUserList then go!"AuthUserList"
  else if rq.authRoleList then go!"AuthRoleList"
  else if rq.clusterVersionSet.isSome then go!"ClusterVersionSet"
  else if rq.clusterMemberAttrSet.isSome then go!"ClusterMemberAttrSet"
  else if rq.downgradeInfoSet.isSome then go!"DowngradeInfoSet"
  else if rq.downgradeVersionTest then go!"DowngradeVersionTest"
  else go!"Unknown"

/-- `int64` is not an interface type (Perennial states `NotInterface` of the type constructors,
not of the predeclared named types): so a method of a named integer type (`time.Duration`'s
`Seconds`) resolves on a value receiver. -/
instance notInterface_int64 : go.NotInterface go.int64 := ⟨by unfold go.int64; trivial⟩

/-- Namespaces of the request path's invariants (disjoint from raft's commit, `srvRaftN`). -/
def srvMintN : Namespace := nroot .@ "server_mint"

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-! ## The request in the heap -/

/-- **The `*pb.InternalRaftRequest` `p` holds `rq` but for its `Header`** (persistent): every
field but `Header` read-only, as `apply.internalRaftRequestFullIs` (kvscw-r1, 2026-12-06: with the
compaction's `Physical` and the `DowngradeVersionTest`'s `Ver`, which `proto.Marshal` reads; kvscw-r1d: with the
presence-only sub-messages' `unknownFields`, `apply.presentUfIs`; F1's fix, the same day: and every other
sub-message's and its own, `apply.irrUfNoHdrIs`). -/
def irrNoHdrIs (p : Loc) (rq : apply.IRRModel) : IProp GF :=
  iprop((⌜p ≠ null⌝ ∗
    structFieldRef etcdserverpb.InternalRaftRequest go!"ID" p ↦□ rq.id ∗
    apply.irrField p go!"Range" (fun l => apply.optReqIs l rq.range txn.rangeRequestIs) ∗
    apply.irrField p go!"Put" (fun l => apply.optReqIs l rq.put txn.putRequestIs) ∗
    apply.irrField p go!"DeleteRange" (fun l => apply.optReqIs l rq.deleteRange txn.deleteRangeRequestIs) ∗
    apply.irrField p go!"Txn" (fun l => apply.optReqIs l rq.txnW txn.txnRequestIsW) ∗
    apply.irrField p go!"Compaction"
      (fun l => apply.optReqIs l rq.compaction (fun c r => iprop(apply.compactionIs c r ∗ apply.compactionPhysIs c))) ∗
    apply.irrField p go!"LeaseGrant" (fun l => apply.optReqIs l rq.leaseGrant apply.leaseGrantIs) ∗
    apply.irrField p go!"LeaseRevoke" (fun l => apply.optReqIs l rq.leaseRevoke apply.leaseRevokeIs) ∗
    apply.irrField p go!"Alarm" (fun l => apply.optReqIs l rq.alarm apply.alarmRequestIs) ∗
    apply.irrField p go!"LeaseCheckpoint" (fun l => apply.optReqIs l rq.leaseCheckpoint apply.leaseCheckpointIs) ∗
    structFieldRef etcdserverpb.InternalRaftRequest go!"LeaseRevokeClaim" p ↦□ rq.leaseRevokeClaim ∗
    apply.irrField p go!"LeasePrimary" (fun l => apply.optReqIs l rq.leasePrimary apply.leasePrimaryIs) ∗
    apply.irrField p go!"AuthEnable" (fun l => apply.presentUfIs etcdserverpb.AuthEnableRequest l rq.authEnable) ∗
    apply.irrField p go!"AuthDisable" (fun l => apply.presentUfIs etcdserverpb.AuthDisableRequest l rq.authDisable) ∗
    apply.irrField p go!"AuthStatus" (fun l => apply.presentUfIs etcdserverpb.AuthStatusRequest l rq.authStatus) ∗
    apply.irrField p go!"Authenticate" (fun l => apply.optReqIs l rq.authenticate apply.authenticateIs) ∗
    apply.irrField p go!"AuthUserAdd" (fun l => apply.optReqIs l rq.authUserAdd apply.authUserAddIs) ∗
    apply.irrField p go!"AuthUserDelete" (fun l => apply.optReqIs l rq.authUserDelete apply.authUserDeleteIs) ∗
    apply.irrField p go!"AuthUserGet" (fun l => apply.optReqIs l rq.authUserGet apply.authUserGetIs) ∗
    apply.irrField p go!"AuthUserChangePassword"
      (fun l => apply.optReqIs l rq.authUserChangePassword apply.authUserChangePasswordIs) ∗
    apply.irrField p go!"AuthUserGrantRole"
      (fun l => apply.optReqIs l rq.authUserGrantRole apply.authUserGrantRoleIs) ∗
    apply.irrField p go!"AuthUserRevokeRole"
      (fun l => apply.optReqIs l rq.authUserRevokeRole apply.authUserRevokeRoleIs) ∗
    apply.irrField p go!"AuthUserList" (fun l => apply.presentUfIs etcdserverpb.AuthUserListRequest l rq.authUserList) ∗
    apply.irrField p go!"AuthRoleList" (fun l => apply.presentUfIs etcdserverpb.AuthRoleListRequest l rq.authRoleList) ∗
    apply.irrField p go!"AuthRoleAdd" (fun l => apply.optReqIs l rq.authRoleAdd apply.authRoleAddIs) ∗
    apply.irrField p go!"AuthRoleDelete" (fun l => apply.optReqIs l rq.authRoleDelete apply.authRoleDeleteIs) ∗
    apply.irrField p go!"AuthRoleGet" (fun l => apply.optReqIs l rq.authRoleGet apply.authRoleGetIs) ∗
    apply.irrField p go!"AuthRoleGrantPermission"
      (fun l => apply.optReqIs l rq.authRoleGrantPermission apply.authRoleGrantPermissionIs) ∗
    apply.irrField p go!"AuthRoleRevokePermission"
      (fun l => apply.optReqIs l rq.authRoleRevokePermission apply.authRoleRevokePermissionIs) ∗
    apply.irrField p go!"ClusterVersionSet" (fun l => apply.optReqIs l rq.clusterVersionSet apply.clusterVersionSetIs) ∗
    apply.irrField p go!"ClusterMemberAttrSet"
      (fun l => apply.optReqIs l rq.clusterMemberAttrSet apply.memberAttrSetIs) ∗
    apply.irrField p go!"DowngradeInfoSet" (fun l => apply.optReqIs l rq.downgradeInfoSet apply.downgradeInfoSetIs) ∗
    apply.irrField p go!"DowngradeVersionTest" (fun l => apply.downgradeVersionTestIs l rq.downgradeVersionTest)) ∗
    apply.irrUfNoHdrIs p rq)

instance irrNoHdrIs_persistent (p : Loc) (rq : apply.IRRModel) :
    Persistent (irrNoHdrIs (GF := GF) p rq) := by
  unfold irrNoHdrIs apply.compactionIs apply.leaseGrantIs apply.leaseRevokeIs
    apply.alarmRequestIs apply.leaseCheckpointIs apply.checkpointIs apply.authenticateIs
    apply.authUserGetIs apply.authRoleGetIs apply.authUserAddIs apply.authRoleAddIs
    apply.clusterVersionSetIs apply.memberAttrSetIs
    apply.downgradeInfoSetIs
  infer_instance


/-- **A put's permission is its proposal's** (2026-10-14, unit T1; 2026-10-15, unit T2: the
whole state; 2026-10-19, D21 M6: its update fired at most once, its result left at the token
`γc`). -/
theorem putPermit_reqPropOk (γk : KVNames) (op : OpFull) (Q : KVState → IProp GF) (γc : GName)
    (wl : Option KVWl) :
    kvWlIs (GF := GF) γk wl ∗ ⌜KVOp.inWO wl (.put op)⌝ ∗ putPermit γk op Q ⊢
      reqPropOk γk (irrPut op) (fun L => kvRes γc Q (kvModelSt γk L)) := by
  unfold putPermit
  iintro ⟨#Hpin, %Hwl, H⟩; iapply reqPropOk_of_W; iunfold reqPropOkW; irevert H
  iintro ⟨%Hl, Hau⟩
  iright; iright
  iexists .put op, Q, γc
  iframe Hau
  isplitr
  rotate_left
  · iexists wl; iframe Hpin; ipureintro
    exact reqInWO_of_op (by unfold reqKVOp; simp [apply.dispatchKind, irrPut, apply.irrEmpty]) Hwl
  ipureintro
  have hk : apply.dispatchKind (irrPut op) = .put := by
    simp [apply.dispatchKind, irrPut, apply.irrEmpty]
  have hpl : plainCover (irrPut op) := by
    unfold plainCover
    rw [hk]
    refine ⟨by simp [apply.noSideEffect, irrPut, apply.irrEmpty],
      by simp [apply.needAdminPermission, irrPut, apply.irrEmpty], ?_⟩
    intro op' hop'
    simp only [irrPut, Option.some.injEq] at hop'
    subst hop'
    exact Hl
  refine ⟨Or.inl ⟨hpl, putgetKind_kv _ (by simp only [hk]; simp)⟩, ?_,
    rqShape_of_plain _ hpl (by rw [hk]; decide), rfl⟩
  unfold reqKVOp; rw [hk]; rfl

/-- **A delete's permission is its proposal's** (2026-10-15, unit T2). -/
theorem deletePermit_reqPropOk (γk : KVNames) (op : OpFull) (Q : KVState → IProp GF)
    (γc : GName) (wl : Option KVWl) :
    kvWlIs (GF := GF) γk wl ∗ ⌜KVOp.inWO wl (.deleteRange op)⌝ ∗ deletePermit γk op Q ⊢
      reqPropOk γk (irrDeleteRange op) (fun L => kvRes γc Q (kvModelSt γk L)) := by
  unfold deletePermit
  have hk : apply.dispatchKind (irrDeleteRange op) = .deleteRange := by
    simp [apply.dispatchKind, irrDeleteRange, apply.irrEmpty]
  iintro ⟨#Hpin, %Hwl, H⟩; iapply reqPropOk_of_W; iunfold reqPropOkW; irevert H
  iintro Hau
  iright; iright
  iexists .deleteRange op, Q, γc
  iframe Hau
  isplitr
  rotate_left
  · iexists wl; iframe Hpin; ipureintro
    exact reqInWO_of_op (by unfold reqKVOp; rw [hk]; rfl) Hwl
  ipureintro
  have hpl : plainCover (irrDeleteRange op) := by
    unfold plainCover
    rw [hk]
    exact ⟨by simp [apply.noSideEffect, irrDeleteRange, apply.irrEmpty],
      by simp [apply.needAdminPermission, irrDeleteRange, apply.irrEmpty]⟩
  refine ⟨Or.inl ⟨hpl, putgetKind_kv _ (by simp only [hk]; simp)⟩, ?_,
    rqShape_of_plain _ hpl (by rw [hk]; decide), rfl⟩
  unfold reqKVOp; rw [hk]; rfl

/-- **A writing transaction's permission is its proposal's** (2026-10-15, unit T2), of a wire
transaction whose puts name the lease `0` under `IgnoreLease` (`hz`, kvscw P5: `checkPutRequest`'s). -/
theorem txnPermit_reqPropOk (γk : KVNames) (tw : txn.TxnModelW) (Q : KVState → IProp GF)
    (γc : GName) (wl : Option KVWl) (hz : tw.wireOk) :
    kvWlIs (GF := GF) γk wl ∗ ⌜KVOp.inWO wl (.txn tw.toModel)⌝ ∗ txnPermit γk tw.toModel Q ⊢
      reqPropOk γk (irrTxn tw) (fun L => kvRes γc Q (kvModelSt γk L)) := by
  unfold txnPermit
  have hk : apply.dispatchKind (irrTxn tw) = .txn := by
    simp [apply.dispatchKind, irrTxn, apply.irrEmpty]
  iintro ⟨#Hpin, %Hwl, H⟩; iapply reqPropOk_of_W; iunfold reqPropOkW; irevert H
  iintro ⟨%Ht, Hau⟩
  iright; iright
  iexists .txn tw.toModel, Q, γc
  iframe Hau
  isplitr
  rotate_left
  · iexists wl; iframe Hpin; ipureintro
    exact reqInWO_of_op (by unfold reqKVOp; rw [hk]; rfl) Hwl
  ipureintro
  have hns : apply.noSideEffect (irrTxn tw) = false := by simp [apply.noSideEffect, irrTxn, apply.irrEmpty]
  have hna : apply.needAdminPermission (irrTxn tw) = false := by
    simp [apply.needAdminPermission, irrTxn, apply.irrEmpty]
  -- a plain transaction, or (#90 step 2, ledger 2026-12-08) one with leased puts at the revocable mode
  have hp : plainReqL γk.lm (irrTxn tw) := by
    rcases Ht.1 with Hp | ⟨Hl, Hp⟩
    · have hpl : plainCover (irrTxn tw) := by
        unfold plainCover
        rw [hk]
        refine ⟨hns, hna, ?_, ?_⟩
        · intro t' h; simp only [irrTxn_txn, Option.some.injEq] at h; subst h; exact Hp
        · intro tw' h; simp only [irrTxn, Option.some.injEq] at h; subst h; exact hz
      exact plainReqL_of_plainReq _ _ ⟨hpl, putgetKind_kv _ (by simp only [hk]; simp)⟩
    · refine Or.inr ⟨Hl, hns, hna, Or.inr ⟨hk, fun t' h => ?_⟩⟩
      simp only [irrTxn_txn, Option.some.injEq] at h; subst h; exact Hp
  refine ⟨hp, ?_, rqShape_txnL _ _ hk ?_ ?_ ?_, rfl⟩
  · unfold reqKVOp; rw [hk]; rfl
  · intro t' h; simp only [irrTxn_txn, Option.some.injEq] at h; subst h; exact Ht.2.1
  · intro t' h; simp only [irrTxn_txn, Option.some.injEq] at h; subst h; exact Ht.2.2
  · intro tw' h; simp only [irrTxn, Option.some.injEq] at h; subst h; exact hz

end defs

/-! ## The server, as a proposer sees it -/

section typeRepr
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

instance (priority := high) raftNode_typeRepr_u : TypeRepr raftNode.underlying raftNode :=
  go.type_repr_underlying (u := raftNode.underlying)
instance (priority := high) raftNodeConfig_typeRepr_u :
    TypeRepr raftNodeConfig.underlying raftNodeConfig :=
  go.type_repr_underlying (u := raftNodeConfig.underlying)

end typeRepr

section addrs
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- The configuration's fields the request path reads. -/
abbrev srvCfgFieldAddr (s : Loc) (f : GoString) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig f
    (structFieldRef EtcdServer go!"Cfg" s)

end addrs

section srv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

end srv

section srvG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The proposals' mint** (persistent; the cluster's since stage M4, 2026-10-19, allocated once,
`srvPropMint_alloc`): the authority of raft's fresh-data tokens `F`, each token's data decoding to a
request claimed under its id (in the cluster's claims, D21e (A): every member's proposals mint
here). -/
def srvPropMint (γ : ServerRaftNames) (γi : IdNames) : IProp GF :=
  inv srvMintN iprop(∃ F : GMap (List w8) Unit, ghostMapAuth γ.raft.fresh 1 F ∗
    [∗map] d ↦ _u ∈ F, ∃ (rq : apply.IRRModel) (id : w64),
      ⌜apply.irrDecode d = some rq ∧ apply.irrId rq = some id⌝ ∗ ∃ γf : GName, idClaimAny γi id d γf)

instance srvPropMint_persistent (γ : ServerRaftNames) (γi : IdNames) :
    Persistent (srvPropMint (GF := GF) γ γi) := by
  unfold srvPropMint; infer_instance

end srvG1

section srv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- **The mint** (see the file header): the authority of raft's fresh-data tokens `F`, each
token's data decoding to a request claimed under its id; and (2026-10-16, stage R7b) the read
contexts' mint (`srvRdFreshInv`, `InvRequest.lean`: the authority of raft's fresh read-context
tokens and its read credits, both minted from the request ids the read loop takes). -/
def srvMintInv (ρ : ReqNames) : IProp GF :=
  iprop(srvPropMint ρ.raft ρ.ids ∗ srvRdFreshInv ρ.raft ρ.ids)

instance srvMintInv_persistent (ρ : ReqNames) : Persistent (srvMintInv (GF := GF) ρ) := by
  unfold srvMintInv; infer_instance


/-- The server's `done` channel (closed when it stops; receiving gives nothing). -/
def srvDoneChan (ch : GoChan) : IProp GF :=
  iprop(∃ (γ : ChanNames) (Q : IProp GF), ownBroadcastChan ch γ Q .Unknown)

instance srvDoneChan_persistent (ch : GoChan) : Persistent (srvDoneChan (GF := GF) ch) := by
  unfold srvDoneChan; infer_instance

/-- Read access to the atomic lead field, hiding its election evidence. -/
def srvAtomicU64 (a : Loc) : IProp GF :=
  iprop(∃ cl id, leadCell a cl id)

instance srvAtomicU64_persistent (a : Loc) : Persistent (srvAtomicU64 (GF := GF) a) := by
  unfold srvAtomicU64; infer_instance

/-- The values of the server's fields the request path reads. -/
structure ReqFields where
  gen : Loc
  w : GoInterface
  maxReq : w64
  fg : GoInterface
  cca : Bool
  electionTicks : w64
  tickMs : w64
  auth : GoInterface
  done : GoChan
  memberID : w64
  cluster : Loc
  tr : GoInterface
  cid : w64

/-- **The cluster and the transport, as the request path reads them** (persistent; unit P1b,
2026-10-14): the cluster's id `cid` (`RaftCluster.ID`, the response header's), its members
(`isRaftCluster`: `Members()`, in `parseProposeCtxErr`), and the transport's `ActiveSince`
(`isConnectedSince`, there too; rdslot, 2026-11-22: with some reader's resource `Rd`, which a caller
holds as `srvTrReader`). Contracts of names-only code
(`membership`'s fields, rafthttp): premises of the server's start (`srvReqBuilt`). (lease 7(b) Phase A,
2026-12-09) And the cluster at members' peer URLs that are all plain (`srvPeerUrlsPlain`, from `bootOk`'s
`#Hrcd` and the directory's `netDirOk`): what `waitLeader` gives `LeaseRenew`'s and `PromoteMember`'s
forwarding loops of `leader.PeerURLs`. (lease 7(b) Phase B, 2026-12-11) Those URLs are the directory of the server's
raft network, at the cluster's raft names `γ` (`srvPeerUrlsOk γ cl`: every listed host answers the raft protocol, the
payload `srvNet γ`), in place of `srvPeerUrlsPlain cl` (which follows: `srvPeerUrlsOk_plain`). -/
def srvPeersOk (γ : SrvRaft) (cl : Loc) (cid : w64) (tr : GoInterface) : IProp GF :=
  iprop(membership.clusterCid cl cid ∗ membership.isRaftCluster cl ∗
    (∃ Rd : IProp GF, rafthttp.isTransporter tr Rd) ∗ srvPeerUrlsOk γ cl)

instance srvPeersOk_persistent (γ : SrvRaft) (cl : Loc) (cid : w64) (tr : GoInterface) :
    Persistent (srvPeersOk (GF := GF) γ cl cid tr) := by
  unfold srvPeersOk; infer_instance

/-- **The server `s` as a proposer sees it** at the fields' values `v` (persistent; see the file
header), the applier's environment `E` (whose store's certificates the results carry), the
request path's ghost names `ρ`; (M2's apply side, item 19) the KV names' compaction mode the
server's, and the certificates' invariant (the commit step reads a compaction's reached revision
through it). -/
def srvReqFieldsAt (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (v : ReqFields) : IProp GF :=
  iprop(structFieldRef EtcdServer go!"reqIDGen" s ↦□ v.gen ∗ idGen ρ.ids v.gen (srvFloorFact E) ∗
    structFieldRef EtcdServer go!"w" s ↦□ v.w ∗ waitInv v.w ρ E ∗
    srvRaftNode s ρ.raft ∗
    srvCfgFieldAddr s go!"MaxRequestBytes" ↦□ v.maxReq ∗
    srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ v.fg ∗ isFeatureGate v.fg ∗
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ v.cca ∗
    srvCfgFieldAddr s go!"ElectionTicks" ↦□ v.electionTicks ∗
    srvCfgFieldAddr s go!"TickMs" ↦□ v.tickMs ∗
    structFieldRef EtcdServer go!"authStore" s ↦□ v.auth ∗ isReqAuth v.auth E.RD ∗
    structFieldRef EtcdServer go!"done" s ↦□ v.done ∗ srvDoneChan v.done ∗
    structFieldRef EtcdServer go!"memberID" s ↦□ v.memberID ∗
    srvAtomicU64 (structFieldRef EtcdServer go!"lead" s) ∗
    structFieldRef EtcdServer go!"cluster" s ↦□ v.cluster ∗
    structFieldRef raftNodeConfig go!"transport"
      (structFieldRef raftNode go!"raftNodeConfig" (structFieldRef EtcdServer go!"r" s)) ↦□ v.tr ∗
    srvPeersOk ρ.raft.raft v.cluster v.cid v.tr ∗
    srvIndexInvs s E ∗
    srvMintInv ρ ∗ kvInvOff ρ.raft ρ.kv ∗ kvCertInvOff ρ.raft ρ.kv ∗
    ⌜structFieldRef EtcdServer go!"Cfg" s ≠ null ∧ v3rpc.etcdMaxRequestBytesOk (uint.nat v.maxReq)⌝)

instance srvReqFieldsAt_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (v : ReqFields) :
    Persistent (srvReqFieldsAt s E ρ v) := by
  unfold srvReqFieldsAt; infer_instance

/-- **The server `s`, as a proposer sees it** (persistent), with auth off (the auth-mode merge's
step 5, 2026-10-29: `⌜E.authOn = false⌝`, so that the one spec of a function over the mode
`E.authOn` gives the mode-off one, `isServerReq_authOff`). -/
def isServerReq (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) : IProp GF :=
  iprop((∃ v : ReqFields, srvReqFieldsAt s E ρ v) ∗ ⌜E.authOn = false⌝)

instance isServerReq_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    Persistent (isServerReq s E ρ) := by
  unfold isServerReq; infer_instance

/-- A server seen as a proposer with auth off has auth off. -/
theorem isServerReq_authOff (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReq (GF := GF) s E ρ ⊢ ⌜E.authOn = false⌝ := by
  unfold isServerReq
  iintro ⟨-, %h⟩
  ipureintro; exact h

/-- The fields of a server seen as a proposer. -/
theorem isServerReq_fields (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReq (GF := GF) s E ρ ⊢ ∃ v : ReqFields, srvReqFieldsAt s E ρ v := by
  unfold isServerReq
  iintro ⟨H, -⟩
  iexact H

/-- **The cluster's workload pin, from its KV invariant** (FIT (A) step 2): `kvWorkOff`'s, persistent. -/
theorem kvInv_pin (γ : ServerRaftNames) (γk : KVNames) (M : CoPset) (hM : ↑kvN ⊆ M) :
    ⊢ kvInvOff (GF := GF) γ γk ={M}=∗ ∃ wl, kvWlIs γk wl := by
  iintro #Hinv
  iunfold kvInvOff at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM : (↑kvMainN : CoPset) ⊆ M := fun p hp => hM p (kvMainN_sub p hp)
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  ihave #Hpin : iprop(∃ wl, kvWlIs (GF := GF) γk wl) $$ []
  · iunfold kvWorkOff at Hw
    icases Hw with ⟨-, -, %wl0, #Hp, -⟩
    iexists wl0; iexact Hp
  imod Hclose $$ [HL Hσ HG] with -
  · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
  imodintro; iexact Hpin

/-- **The cluster's workload pin, from a server seen as a proposer** (FIT (A) step 2): read off its KV
invariant (`kvInv_pin`). -/
theorem isServerReq_pin (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (M : CoPset) (hM : ↑kvN ⊆ M) :
    ⊢ isServerReq (GF := GF) s E ρ ={M}=∗ ∃ wl, kvWlIs ρ.kv wl := by
  iintro #H
  ihave ⟨%v, #Hf⟩ := isServerReq_fields s E ρ $$ H
  iunfold srvReqFieldsAt at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hkv, -⟩
  iapply (kvInv_pin ρ.raft ρ.kv M hM) $$ Hkv

/-- `s.leadTimeMu`'s lock invariant: the time the current leader was elected. -/
def leadTimeP (s : Loc) (q : Qp) : IProp GF :=
  iprop(∃ t : time.Time, structFieldRef EtcdServer go!"leadElectedTime" s ↦{DFrac.own q} t)

/-- **A reader slot of the server's transport** (rdslot, 2026-11-22): the transport `tr` of
`s.r.transport` (read-only), its contract read with `Rd` (`rafthttp.isTransporter`: `ActiveSince`,
`ActivePeers`), and `Rd` itself. Self-contained: the field's `↦□` agrees with the one a server's
views hold. rafthttp's transport gives `Rd` as one of its lock's reader tokens (`transportTok`), so
a holder may read-lock the peer table once. -/
def srvTrReader (s : Loc) : IProp GF :=
  iprop(∃ (tr : GoInterface) (Rd : IProp GF),
    structFieldRef raftNodeConfig go!"transport"
      (structFieldRef raftNode go!"raftNodeConfig" (structFieldRef EtcdServer go!"r" s)) ↦□ tr ∗
    rafthttp.isTransporter tr Rd ∗ Rd)

/-- **A reader slot of the server's transport, from its reader resource** (rdslot). -/
theorem srvTrReader_of (s : Loc) (tr : GoInterface) (Rd : IProp GF) :
    structFieldRef raftNodeConfig go!"transport"
        (structFieldRef raftNode go!"raftNodeConfig" (structFieldRef EtcdServer go!"r" s)) ↦□ tr ∗
      rafthttp.isTransporter tr Rd ∗ Rd ⊢ srvTrReader s := by
  iintro ⟨#Hf, #Ht, H⟩
  iunfold srvTrReader
  iexists tr, Rd
  iframe H; iframe #

/-- **A proposer's reader slots** (a request goroutine's; see the file header): one of
`s.leadTimeMu`, and (rdslot, 2026-11-22) one of the server's transport (`srvTrReader`):
`parseProposeCtxErr` read-locks `leadTimeMu`, then, not nested, the transport's peer table
(`isConnectedSince`, `ActiveSince`). Until rdslot only the first: the transport's `ActiveSince` was an
axiom that read-locked without a reader token. -/
def srvLeadTimeReader (s : Loc) : IProp GF :=
  iprop(sync.ownRWMutex (structFieldRef EtcdServer go!"leadTimeMu" s) (leadTimeP s) ∗
    srvTrReader s)

/-- **The proposal may have been made** (the error case of a request): either it was not, or its
data `d`, which decode to the request `rq'` (the encoding of the proposer's request with its
header), were deposited with raft (`srvDeposited`): raft fires the update at the data's first
commit, so the apply thread may still apply the request after the proposer gave up (etcd's
documented behavior for a timeout). -/
def srvMaybeDeposited (ρ : ReqNames) (rq : apply.IRRModel) : IProp GF :=
  iprop(∃ proposed : Bool, if proposed then iprop(∃ (d : List w8) (hm : apply.HeaderModel)
      (rq' : apply.IRRModel), srvDeposited ρ.raft d ∗
      ⌜apply.irrDecode d = some rq' ∧ rq' = apply.withHeader rq hm⌝)
    else iprop(True))

/-- **`parseProposeCtxErr`'s errors** (persistent; #84 (ii) S1, 2026-12-05): `ErrCanceled`, `ErrTimeout`,
`ErrTimeoutDueToLeaderFail` or `ErrTimeoutDueToConnectionLost` (`v3_server.go`'s `parseProposeCtxErr`; its
`default` branch is not reached). -/
def ctxPropErrIs (err : GoInterface) : IProp GF :=
  iprop(txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCanceled err ∨ txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout err ∨
    txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutDueToLeaderFail err ∨
    txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutDueToConnectionLost err)

instance ctxPropErrIs_persistent (err : GoInterface) : Persistent (ctxPropErrIs (GF := GF) err) := by
  unfold ctxPropErrIs; infer_instance

/-- **The marshal's error** (persistent; #84 (ii) S1, 2026-12-05; narrowed #84 part 2 (S1), 2026-12-06,
coordinator-E #84 7455392381): what `proto.MarshalIRR.spec`'s failure arm gives, protobuf's own error
(`proto.marshalErrIs`: not an `*errors.errorString`, so never an `errors.New` variable's value) with protobuf's
message (`proto.marshalErrMsg`), no context error in its unwrap tree (`notCtxTree`), and `applyErrIs`. -/
def marshalErrIs (err : GoInterface) : IProp GF :=
  iprop(applyErrIs err ∗ notCtxTree err ∗ ⌜proto.marshalErrIs err⌝ ∗ v3rpc.errMsgP err proto.marshalErrMsg)

instance marshalErrIs_persistent (err : GoInterface) : Persistent (marshalErrIs (GF := GF) err) := by
  unfold marshalErrIs; infer_instance

/-- **The error `processInternalRaftRequestOnce` fails with, identified** (persistent; #84 (ii) S1,
2026-12-05; `v3_server.go:1092-1167`): the request limit's `ErrTooManyRequests`, the auth store's error
(`AuthInfoFromCtx`'s, only ever `ErrInvalidAuthToken`, error reasons 2026-12-22: a permission error is the apply's), the marshal's (`marshalErrIs`), the size limit's
`ErrRequestTooLarge`, raft's `Propose`'s (`raftPropErrIs`), the context's (`parseProposeCtxErr`'s,
`ctxPropErrIs`), or the server's stop (`ErrStopped`). (hServe G2, 2026-12-12, ledger of that date) The auth
store's error with why, in the auth mode `M`: with auth on (`M.isOn`), the flag read `true` at some state
(`AuthInfoFromCtx.spec`'s reason; `auth/store.go`: the store errs only with auth enabled), so that a user at an
auth-off member can exclude it. -/
def propFailIs (M : auth.AuthMode) (err : GoInterface) : IProp GF :=
  iprop(txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTooManyRequests err ∨
    (authErrVarIs err ∗ □ (⌜M.isOn = true⌝ → ∃ n : Nat, auth.enabledVerdictFrom M n true) ∗
      auth.authErrOf .invalidAuthToken err) ∨
    marshalErrIs err ∨
    txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrRequestTooLarge err ∨ raftPropErrIs err ∨ ctxPropErrIs err ∨
    txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped err)

instance propFailIs_persistent (M : auth.AuthMode) (err : GoInterface) : Persistent (propFailIs (GF := GF) M err) := by
  unfold propFailIs; infer_instance

/-- **`propFailIs` but for the auth store's error** (persistent; at most once on the default client, #101 item 6,
2026-12-22): the errors after which the request may have been proposed, or that the client does not send again. After
the auth store's (`ErrInvalidAuthToken`, before the proposal) `processInternalRaftRequestOnce` gives its permission back. -/
def propFailRestIs (err : GoInterface) : IProp GF :=
  iprop(txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTooManyRequests err ∨
    marshalErrIs err ∨
    txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrRequestTooLarge err ∨ raftPropErrIs err ∨ ctxPropErrIs err ∨
    txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped err)

instance propFailRestIs_persistent (err : GoInterface) : Persistent (propFailRestIs (GF := GF) err) := by
  unfold propFailRestIs; infer_instance

theorem propFailIs_of_rest (M : auth.AuthMode) (err : GoInterface) :
    propFailRestIs (GF := GF) err ⊢ propFailIs M err := by
  unfold propFailRestIs propFailIs
  iintro (#H | #H | #H | #H | #H | #H)
  · ileft; iexact H
  · iright; iright; ileft; iexact H
  · iright; iright; iright; ileft; iexact H
  · iright; iright; iright; iright; ileft; iexact H
  · iright; iright; iright; iright; iright; ileft; iexact H
  · iright; iright; iright; iright; iright; iright; iexact H

/-- **A failed compaction's error, identified** (persistent; I-N, the serving path's answers; hServe G4,
2026-12-12, ledger of that date): the proposal's failure in the auth mode `M` (`propFailIs`), mvcc's
`ErrCompacted` or `ErrFutureRev` (`store.Compact`), or the corrupt applier's `ErrCorrupt`
(`v3_server.go`'s `Compact`, `apply/corrupt.go`). One fact in every phase: which error variable (or
proposal failure) it is; a compaction is not auth-checked (`apply/auth.go`), so no apply-side auth error. -/
def cmpErrIs (M : auth.AuthMode) (err : GoInterface) : IProp GF :=
  iprop(propFailIs M err ∨ txn.errVarIs go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted err ∨
    txn.errVarIs go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev err ∨
    txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCorrupt err)

instance cmpErrIs_persistent (M : auth.AuthMode) (err : GoInterface) :
    Persistent (cmpErrIs (GF := GF) M err) := by
  unfold cmpErrIs; infer_instance

/-! The cases of `propFailRestIs`, and `propFailIs`'s auth case. -/

theorem propFailRestIs_tmr (e : GoInterfaceOk) :
    globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTooManyRequests ↦□ GoInterface.ok e ⊢ propFailRestIs (GF := GF) (GoInterface.ok e) := by
  unfold propFailRestIs txn.errVarIs
  iintro #H
  ileft; iexists e; iframe H; ipureintro; rfl

theorem propFailIs_auth (M : auth.AuthMode) (err : GoInterface) :
    authErrVarIs (GF := GF) err ∗ □ (⌜M.isOn = true⌝ → ∃ n : Nat, auth.enabledVerdictFrom M n true) ∗
        auth.authErrOf .invalidAuthToken err ⊢
      propFailIs M err := by
  unfold propFailIs
  iintro ⟨#H, #Hv, #Hi⟩
  iright; ileft; iframe #

theorem propFailRestIs_marshal (err : GoInterface) (h : proto.marshalErrIs err) :
    applyErrIs (GF := GF) err ∗ notCtxTree err ∗ v3rpc.errMsgP err proto.marshalErrMsg ⊢ propFailRestIs err := by
  unfold propFailRestIs marshalErrIs
  iintro ⟨#Ha, #Hn, #Hm⟩
  iright; ileft; iframe #; ipureintro; exact h

theorem propFailRestIs_rtl (e : GoInterfaceOk) :
    globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrRequestTooLarge ↦□ GoInterface.ok e ⊢ propFailRestIs (GF := GF) (GoInterface.ok e) := by
  unfold propFailRestIs txn.errVarIs
  iintro #H
  iright; iright; ileft; iexists e; iframe H; ipureintro; rfl

theorem propFailRestIs_raft (err : GoInterface) :
    raftPropErrIs (GF := GF) err ⊢ propFailRestIs err := by
  unfold propFailRestIs
  iintro #H
  iright; iright; iright; ileft; iexact H

theorem propFailRestIs_ctx (err : GoInterface) :
    ctxPropErrIs (GF := GF) err ⊢ propFailRestIs err := by
  unfold propFailRestIs
  iintro #H
  iright; iright; iright; iright; ileft; iexact H

theorem propFailRestIs_stop (e : GoInterfaceOk) :
    globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped ↦□ GoInterface.ok e ⊢ propFailRestIs (GF := GF) (GoInterface.ok e) := by
  unfold propFailRestIs txn.errVarIs
  iintro #H
  iright; iright; iright; iright; iright; iexists e; iframe H; ipureintro; rfl

/-! **Which proposal errors are not `ErrAuthNotEnabled`** (#84 part 2 (a6), coordinator-E #84 7447546812, conditioned
7455392381): `processInternalRaftRequestOnce`'s failure arm says that, for an `Authenticate` request, the error is not
auth's `ErrAuthNotEnabled` (`authNA`). Every source but the auth store's (`AuthInfoFromCtx`, called only when
`r.Authenticate == nil`) is an `errors.New` variable of another message (etcdserver/errors', raft's (iv), context's
`Canceled`), context's `DeadlineExceeded` (another type), or protobuf's marshal error (not an `*errorString`). -/

/-- (a6)'s conjunct: for an `Authenticate` request, `err` is not `ErrAuthNotEnabled`. -/
abbrev authNA (rq : apply.IRRModel) (err : GoInterface) : IProp GF :=
  iprop(□ (⌜rq.authenticate ≠ none⌝ -∗ auth.authErrOf .authNotEnabled err -∗ False))

/-- **`ErrAuthNotEnabled`'s value is an `*errorString` with auth's message cell** (auth's initializer). -/
theorem authNotEnabled_cell (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.authErrOf .authNotEnabled err -∗
      ∃ x : Loc, ⌜err = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x⌝ ∗
        EtcdGrove.errStrCell x go!"auth: authentication is not enabled" := by
  iintro #Hpkg #Ha
  ihave Hai : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HVC, -⟩
  ihave #Hc := EtcdGrove.errVarCells_mem
    (X := auth.AuthErr.authNotEnabled.var) (m := go!"auth: authentication is not enabled")
    (by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) $$ HVC
  iunfold EtcdGrove.errVarCell at Hc
  icases Hc with ⟨%x, #Hx, #Hcell⟩
  iunfold auth.authErrOf at Ha
  icases Ha with ⟨%ei, #Hei, %He⟩
  icombine Hx Hei gives %Heq
  iexists x
  iframe Hcell
  ipureintro
  rw [He]
  first | exact Heq.symm | exact Heq

/-- An `errors.New` variable whose cell holds another message is not `ErrAuthNotEnabled`. -/
theorem errVarCell_not_authNotEnabled (X m : GoString) (err : GoInterface)
    (hm : m ≠ go!"auth: authentication is not enabled") :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      EtcdGrove.errVarCell X m -∗ globalAddr X ↦□ err -∗ auth.authErrOf .authNotEnabled err -∗ False := by
  iintro #Hpkg #HcX #HX #Ha
  ihave ⟨%x, %Hx, #Hcell⟩ := authNotEnabled_cell err $$ Hpkg Ha
  iunfold EtcdGrove.errVarCell at HcX
  icases HcX with ⟨%y, #Hy, #Hcy⟩
  icombine HX Hy gives %Heq
  rw [Hx] at Heq
  injection Heq with Heq
  injection Heq with _ Hv
  have hxy : x = y := go.intoVal_inj (V := Loc) Hv
  subst hxy
  iunfold EtcdGrove.errStrCell at Hcell Hcy
  icombine Hcell Hcy gives %Hmm
  exfalso; apply hm; first | exact Hmm.symm | exact Hmm

/-- etcdserver/errors' messages are not auth's "not enabled". -/
theorem errorsMsgs_ne_authNotEnabled :
    ∀ p ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs,
      p.2 ≠ go!"auth: authentication is not enabled" := by
  intro p hp heq
  have hm := List.mem_map_of_mem (f := Prod.snd) hp
  rw [heq] at hm
  revert hm
  simp only [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs, List.map_cons, List.map_nil]
  decide

/-- An etcdserver/errors variable's error is not `ErrAuthNotEnabled`. -/
theorem authNA_errVar (rq : apply.IRRModel) (X : GoString)
    (hX : X ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs.map Prod.fst) (e : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      globalAddr X ↦□ GoInterface.ok e -∗ authNA rq (GoInterface.ok e) := by
  obtain ⟨⟨X', msg⟩, hmem, rfl⟩ := List.mem_map.1 hX
  iintro #Hpa #Hpe #HX
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpe
  icases Hei with ⟨-, -, #HEC⟩
  ihave #Hc := EtcdGrove.errVarCells_mem hmem $$ HEC
  unfold authNA
  iintro !> %_ #Ha
  iapply (errVarCell_not_authNotEnabled X' msg _ (errorsMsgs_ne_authNotEnabled _ hmem)) $$ Hpa Hc HX Ha

/-- A context error is not `ErrAuthNotEnabled`: `Canceled`'s cell holds another message, `DeadlineExceeded` is
another type. -/
theorem isCtxErr_not_authNotEnabled (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      _root_.Perennial.context.isCtxErr err -∗ auth.authErrOf .authNotEnabled err -∗ False := by
  iintro #Hpkg #Hc #Ha
  ihave ⟨%x, %Hx, #Hcell⟩ := authNotEnabled_cell err $$ Hpkg Ha
  iunfold _root_.Perennial.context.isCtxErr at Hc
  icases Hc with (⟨-, %y, %hy, #Hs⟩ | ⟨-, %hv⟩)
  · rw [Hx] at hy
    injection hy with hy
    injection hy with _ Hv
    have hxy : x = y := go.intoVal_inj (V := Loc) Hv
    subst hxy
    iunfold EtcdGrove.errStrCell at Hcell
    icombine Hcell Hs gives %Hmm
    exact absurd Hmm (by decide)
  · rw [Hx] at hv
    injection hv with hv
    injection hv with hty
    simp [_root_.Perennial.context.deadlineExceededError.ty] at hty

/-- raft's `Propose` errors are not `ErrAuthNotEnabled` (raft's cells, (iv); context errors). -/
theorem authNA_raft (rq : apply.IRRModel) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 -∗ raftPropErrIs err -∗ authNA rq err := by
  iintro #Hpa #Hpr #Hr
  ihave ⟨-, -, #HcS, #HcP⟩ := raft.errVarMsgs $$ Hpr
  unfold authNA
  iintro !> %_ #Ha
  iunfold raftPropErrIs at Hr
  icases Hr with (%Hn | #Hs | #Hp | #Hc)
  · iunfold auth.authErrOf at Ha
    icases Ha with ⟨%ei, -, %He⟩
    subst Hn; cases He
  · iapply (errVarCell_not_authNotEnabled _ go!"raft: stopped" err (by decide)) $$ Hpa HcS Hs Ha
  · iapply (errVarCell_not_authNotEnabled _ go!"raft proposal dropped" err (by decide)) $$ Hpa HcP Hp Ha
  · iapply isCtxErr_not_authNotEnabled err $$ Hpa Hc Ha

/-- `parseProposeCtxErr`'s errors (etcdserver/errors') are not `ErrAuthNotEnabled`. -/
theorem authNA_ctxProp (rq : apply.IRRModel) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      ctxPropErrIs err -∗ authNA rq err := by
  iintro #Hpa #Hpe #Hc
  unfold ctxPropErrIs txn.errVarIs
  icases Hc with (⟨%e, #H, %He⟩ | ⟨%e, #H, %He⟩ | ⟨%e, #H, %He⟩ | ⟨%e, #H, %He⟩) <;> subst He <;>
    iapply (authNA_errVar rq _ (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) e)
      $$ Hpa Hpe H

/-- Protobuf's marshal error is not `ErrAuthNotEnabled`: it is not an `*errorString` (`proto.marshalErrIs`). -/
theorem authNA_marshal (rq : apply.IRRModel) (err : GoInterface) (h : proto.marshalErrIs err) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢ authNA rq err := by
  iintro #Hpa
  unfold authNA
  iintro !> %_ #Ha
  ihave ⟨%x, %Hx, -⟩ := authNotEnabled_cell err $$ Hpa Ha
  ipureintro
  subst Hx
  rcases h with h | ⟨t, l, h, ht⟩
  · injection h with h
    injection h with hty
    first
      | (simp [google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty] at hty)
      | cases hty
  · injection h with h
    injection h with hty
    injection hty with hty
    exact ht hty.symm

/-- A request other than `Authenticate`: (a6)'s conjunct holds of any error. -/
theorem authNA_notAuthn (rq : apply.IRRModel) (err : GoInterface) (h : rq.authenticate = none) :
    ⊢ authNA (GF := GF) rq err := by
  unfold authNA
  iintro !> %hne
  exact (hne h).elim

/-- **`Authenticate`'s errors** (persistent; #84 part 2 (S2), 2026-12-06): the read index's
(`readErrIs`), `CheckPassword`'s or the apply's (auth error variables, `ErrAuthNotEnabled` included:
`authErrVarAnyIs`, #84 part 2 (A)), never `ErrPermissionDenied` or `ErrUserEmpty` (error reasons, 2026-12-22:
`CheckPassword`, `store.go:365-397`; the apply's `Authenticate`, `store.go:337-363`, for which no admin permission
is asked, `apply/auth.go:244-275`), the proposal's (`propFailIs`). -/
def authnErrIs (err : GoInterface) : IProp GF :=
  iprop(readErrIs err ∨
    (authErrVarAnyIs err ∗ ∃ e : auth.AuthErr, ⌜e ≠ .permissionDenied ∧ e ≠ .userEmpty⌝ ∗ auth.authErrOf e err) ∨ ∃ M : auth.AuthMode, propFailIs M err)

instance authnErrIs_persistent (err : GoInterface) : Persistent (authnErrIs (GF := GF) err) := by
  unfold authnErrIs; infer_instance

/-- **The apply thread's answer to `rq'` was a success** with the response `resp`: it dispatched
the request at the KV state `x` (its log `x.log`, the log the entry met), to `x'`
(`apply.applyStep`, outcome `o`, `skip` the wrapper's `SkipRangeExecution`), the response is the
apply package's (`dispatchAnswer` with no error), mvcc's certificate of the log after, the
token of the revision the step appended, if it appended one (`revMinted`, unit V1);
(2026-10-14, unit C2a) the log after applied through an index of the committed log
(`appliedWit γr`, the result's witness, `resultIsW`); and (the vertical slice's unit V2) a KV
write ran at a log extending the proposer's floor `F` (`apply.kvFloorOk`); and (unit W-M3) the log
the entry met is `lb` (`x.log`, which the raft request's result ties to the raft prefix the
proposal's update fired at) and the log after is certified (`certOk`); and (linkv-txn stage B1,
2026-10-20) the ranges were run (`skip = false`: the apply thread found the id registered); (strict
M1, 2026-11-06) the log after's receipt, well formed and short (`resultIsW`'s). -/
def appliedOk (E : apply.AEnv GF) (γr : ReadNames) (rq' : apply.IRRModel) (F : mvcc.Log)
    (resp : GoInterface) (lb : mvcc.Log) :
    IProp GF :=
  iprop(∃ (x x' : apply.ApplyKV) (o : apply.Outcome) (skip : Bool),
    ⌜apply.applyStep rq' true x x' (.dispatched o skip) ∧ apply.kvFloorOk rq' true F x.log o ∧
      x.log = lb ∧ skip = false⌝ ∗
    apply.dispatchAnswer rq' x.log skip resp GoInterface.nil null o ∗ srvApi.kvLogLb E.γs x'.log ∗
    revMinted E x.log x'.log ∗ appliedWit γr x'.log ∗ E.Nx x'.log ∗
    ⧖ (mvcc.logCh x'.log) ∗ ⌜mvcc.LogWf' x'.log ∧ x'.log.length + 3 ≤ 2 ^ 63⌝)

/-- **The apply thread's answer to `rq'` carried the error `err`** (`result.Err`): the result
`ar` of applying `rq'` (`resultIs`), whose `Err` is `err`. -/
def appliedErr (E : apply.AEnv GF) (rq' : apply.IRRModel) (F : mvcc.Log) (err : GoInterface) :
    IProp GF :=
  iprop(∃ (ar : Loc) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result),
    ar ↦□ v ∗ ⌜v.Err' = err⌝ ∗ resultIs E rq' F ar)

/-- **A KV write request**: a put, a delete or a transaction (`irrPut`, `irrDeleteRange`, `irrTxn`),
what `Put`, `DeleteRange` and a writing `Txn` propose. -/
def kvWriteIrr (rq : apply.IRRModel) : Prop :=
  (∃ o, rq = irrPut o) ∨ (∃ o, rq = irrDeleteRange o) ∨ (∃ tw, rq = irrTxn tw)

/-- A KV write, with any header, needs no admin permission and is a put, a delete or a
transaction (#84 (ii) S2, 2026-12-05). -/
theorem needAdminPermission_withHeader_kv (rq : apply.IRRModel) (hm : apply.HeaderModel)
    (h : kvWriteIrr rq) :
    apply.needAdminPermission (apply.withHeader rq hm) = false ∧
      (apply.dispatchKind (apply.withHeader rq hm) = .put ∨
        apply.dispatchKind (apply.withHeader rq hm) = .deleteRange ∨
        apply.dispatchKind (apply.withHeader rq hm) = .txn) := by
  rcases h with ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨tw, rfl⟩ <;>
    simp [apply.needAdminPermission, apply.dispatchKind, apply.withHeader, irrPut, irrDeleteRange,
      irrTxn, apply.irrEmpty]

/-- **The errors the apply thread answers a KV write with, auth off** (#84 (ii) S2, 2026-12-05,
`appliedErr_kvApplyErrIs`): the corrupt applier's `ErrCorrupt`, the capped applier's or the quota's
`ErrNoSpace`, or the backend's own (`txn.checkErrIs`: the lessor's `ErrLeaseNotFound`, etcdserver's
`ErrKeyNotFound`, mvcc's `ErrFutureRev` and `ErrCompacted`); never the auth store's. -/
def kvApplyErrIs (err : GoInterface) : IProp GF :=
  iprop(txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCorrupt err ∨
    txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace err ∨ txn.checkErrIs err)

instance kvApplyErrIs_persistent (err : GoInterface) : Persistent (kvApplyErrIs (GF := GF) err) := by
  unfold kvApplyErrIs; infer_instance

/-- (Lease timing S5 stage B, ledger 2026-12-07) No layer of the chain rejects with `ErrNotPrimary`: only
`dispatch`'s claim check, ahead of it (`apply.dispatchStepCl`), does. -/
theorem chainStep_noNotPrimary (c : apply.Chain) (rq : apply.IRRModel) (log : mvcc.Log) :
    ¬ apply.chainStep apply.backendStep c rq log (.rejected .notPrimary) := by
  induction c with
  | backend =>
    simp only [apply.chainStep, apply.backendStep]
    split <;> simp
  | corrupt c ih =>
    simp only [apply.chainStep]; split
    · intro h; cases h
    · exact ih
  | capped c ih =>
    simp only [apply.chainStep]; split
    · intro h; cases h
    · split
      · rintro (h | h)
        · cases h
        · exact ih h
      · exact ih
  | auth on c ih =>
    simp only [apply.chainStep]; split
    · rintro (⟨-, h⟩ | h)
      · cases h
      · exact ih h
    · exact ih
  | quota c ih =>
    simp only [apply.chainStep]; exact ih

/-- A rejection's error, other than the auth store's and the claim check's, over a backend error of
`txn.checkErrIs`. -/
theorem rejErrIs_kvApply (bk : GoInterface → IProp GF) (k : apply.RejectKind) (err : GoInterface)
    (hk : k ≠ .auth) (hnp : k ≠ .notPrimary) (hbk : ∀ e, bk e ⊢ txn.checkErrIs e) :
    apply.rejErrIs bk k err ⊢ kvApplyErrIs err := by
  unfold kvApplyErrIs
  cases k <;> simp only [apply.rejErrIs]
  · iintro H; ileft; iexact H
  · iintro H; iright; ileft; iexact H
  · exact absurd rfl hk
  · iintro H; iright; iright; iapply hbk; iexact H
  · exact absurd rfl hnp

/-- A put's backend rejection is one of `txn.checkErrIs`. -/
theorem putRejErr_check (e : GoInterface) :
    iprop(txn.errVarIs go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound e ∨
      txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound e) ⊢
      txn.checkErrIs (GF := GF) e := by
  unfold txn.checkErrIs
  iintro (H | H)
  · ileft; iexact H
  · iright; ileft; iexact H

/-- An applied write's error, not `nil`: the quota's `ErrNoSpace`. -/
theorem noSpaceErrIs_kvApply (ns : Bool) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    apply.noSpaceErrIs (GF := GF) ns err ⊢ kvApplyErrIs err := by
  unfold kvApplyErrIs
  cases ns <;> simp only [apply.noSpaceErrIs, Bool.false_eq_true, ↓reduceIte]
  · iintro %h; exact absurd h hne
  · iintro H; iright; ileft; iexact H

/-- **A KV write's error from the apply thread, auth off, is no auth store's** (#84 (ii) S2,
2026-12-05): the result's chain is in the environment's mode (`resultIs`), whose auth layer, off,
rejects no put, delete or transaction (`apply.chainStep_noAuthRej`); the admin rejection needs
admin permission, the skipped outcome a `nil` result; what is left is `kvApplyErrIs`. -/
theorem appliedErr_kvApplyErrIs (E : apply.AEnv GF) (rq : apply.IRRModel) (hm : apply.HeaderModel)
    (F : mvcc.Log) (err : GoInterface) (hrq : kvWriteIrr rq) (hoff : E.authOn = false)
    (hne : err ≠ GoInterface.nil) :
    appliedErr E (apply.withHeader rq hm) F err ⊢ kvApplyErrIs err := by
  obtain ⟨hna, hkd⟩ := needAdminPermission_withHeader_kv rq hm hrq
  unfold appliedErr
  iintro ⟨%ar, %v, #Hv, %He, Hr⟩
  subst He
  iunfold resultIs at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, -⟩
  rcases out with _ | _ | ⟨o, skip⟩
  · simp only [apply.applyResultIs]
    icases Hres with %Hn
    exact absurd Hn Hnn
  · have h1 : apply.needAdminPermission (apply.withHeader rq hm) = true := Hs.1.1
    rw [hna] at h1; cases h1
  · have hds := Hs.1.2.1
    have hstep : apply.chainStep apply.backendStep y.chain (apply.withHeader rq hm) y.log o := by
      unfold apply.dispatchStep at hds
      rcases hkd with h | h | h <;> simpa [h, apply.preV3Kind, apply.storeKind] using hds
    have hnauth : o ≠ .rejected .auth := fun h =>
      apply.chainStep_noAuthRej _ _ _ (by rw [Hao, hoff])
        (by rcases hkd with h | h | h <;> simp [h, apply.isKVKind]) hna (h ▸ hstep)
    have hnnp : o ≠ .rejected .notPrimary := fun h => chainStep_noNotPrimary _ _ _ (h ▸ hstep)
    simp only [apply.applyResultIs, apply.dispatchResult, or_true, ↓reduceIte]
    icases Hres with ⟨-, %v', #Hv', Hans, -⟩
    icombine Hv Hv' gives %Hvv
    subst Hvv
    rcases hkd with h | h | h
    · isimp only [apply.dispatchAnswer, h] at Hans
      icases Hans with ⟨%op, %r, -, Hans⟩
      cases o with
      | rejected k =>
        isimp only [apply.putAnswerIs, apply.putOutcomeIs] at Hans
        icases Hans with ⟨-, Hans⟩
        iapply (rejErrIs_kvApply _ k _ (fun hk => hnauth (by rw [hk])) (fun hk => hnnp (by rw [hk])) putRejErr_check) $$ Hans
      | applied l ns =>
        isimp only [apply.putAnswerIs, apply.putOutcomeIs] at Hans
        icases Hans with ⟨⟨-, Hans⟩, -⟩
        iapply (noSpaceErrIs_kvApply ns _ hne) $$ Hans
    · isimp only [apply.dispatchAnswer, h] at Hans
      icases Hans with ⟨%op, %r, -, Hans⟩
      cases o with
      | rejected k =>
        isimp only [apply.deleteAnswerIs, apply.deleteOutcomeIs] at Hans
        icases Hans with ⟨-, Hans⟩
        iapply (rejErrIs_kvApply _ k _ (fun hk => hnauth (by rw [hk])) (fun hk => hnnp (by rw [hk])) (fun e => by
          exact false_elim)) $$ Hans
      | applied l ns =>
        isimp only [apply.deleteAnswerIs, apply.deleteOutcomeIs] at Hans
        icases Hans with ⟨⟨-, Hans⟩, -⟩
        iapply (noSpaceErrIs_kvApply ns _ hne) $$ Hans
    · isimp only [apply.dispatchAnswer, h] at Hans
      icases Hans with ⟨%t, %r, -, Hans⟩
      cases o with
      | rejected k =>
        isimp only [apply.txnAnswerIs, apply.txnOutcomeIs] at Hans
        icases Hans with ⟨-, Hans⟩
        iapply (rejErrIs_kvApply _ k _ (fun hk => hnauth (by rw [hk])) (fun hk => hnnp (by rw [hk]))
          (fun e => txn.checkErrIsAt_checkErrIs _ _ e)) $$ Hans
      | applied l ns =>
        isimp only [apply.txnAnswerIs, apply.txnOutcomeIs] at Hans
        icases Hans with ⟨⟨-, Hans⟩, -⟩
        iapply (noSpaceErrIs_kvApply ns _ hne) $$ Hans

end srv

end EtcdGrove
end Perennial

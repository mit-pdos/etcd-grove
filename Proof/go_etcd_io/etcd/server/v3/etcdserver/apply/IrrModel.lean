/-
**The raft request as a pure value, and its decoding** (`server/v3/etcdserver/apply`; split from
`InvRequest.lean`, #37 IRR step 2a, 2026-12-04).

**The request as a pure value** (`IRRModel`): the request's `ID`, its `Header` (`HeaderModel`:
the fields `authApplierV3.Apply` and `apply.Apply` read), and one field per request of
`InternalRaftRequest` (a protobuf oneof in spirit, a struct of pointers in Go: nothing makes at
most one non-nil; `dispatchKind` is the first set field in `dispatch`'s order). The four KV
requests are the txn package's models (`OpFull` for a range, a put, a delete; `TxnModel`), so the
apply package's statements are in the client model's terms; the others record the fields the
package reads (`dispatch`, the backend's methods, `needAdminPermission`, `noSideEffect`), or only
whether they are set (`Bool`) when the package passes them on unread (to the auth store).

**Decoding** (`irrDecode`): `proto.Unmarshal` into an `InternalRaftRequest` (what
`pbutil.MustUnmarshalMessage` computes of a committed normal entry's bytes), read as `IRRModel`: the
message's own wire model decodes the bytes (`EtcdPb.irrDecodeC`, the decoder of protobuf-go's
`Unmarshal` on every input, `none` exactly where it returns an error: `InternalRaftRequest`'s
`PbModelUnmarshal` spec, proved over the generated model of the message), and the decoded content
is read field by field (`irrOfC`), when the request predicates can hold of it (`irrRepr`: every
key of a range, put, delete, comparison or permission shorter than `2 ^ 63 - 1` bytes, each
comparison's operator and target in protobuf's enumerations and its operand of its target's kind,
each `RequestOp` of a transaction holding a request, a `ClusterMemberAttrSet` holding attributes);
`none` otherwise. A decoder, not an encoder: protobuf encodings are not canonical, and the model
forgets the unread requests' contents, so "the entry's data is the encoding of some model" would
fail of real entries; "the entry's data decodes to some model" does not.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
public import Proof.go_etcd_io.etcd.server.v3.auth.Requests
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequestWire
public import Proof.unicode.utf8.Valid

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open EtcdPb

/-! ## The request, purely -/

/-- A request's `Header`: what `apply.Apply` (`ID`) and `authApplierV3.Apply` (`Username`,
`AuthRevision`) read. -/
structure HeaderModel where
  id : w64
  username : GoString
  authRevision : w64

/-- An `AlarmRequest`: its `Action` (`GET` 0, `ACTIVATE` 1, `DEACTIVATE` 2), `Alarm` (an
`AlarmType`) and `MemberID`. -/
structure AlarmModel where
  action : w32
  alarm : w32
  memberID : w64

/-- A `LeaseGrantRequest`'s `ID` and `TTL`. -/
structure LeaseGrantModel where
  id : w64
  ttl : w64

/-- A `LeaseCheckpoint`'s `ID` and `Remaining_TTL`. -/
structure CheckpointModel where
  id : w64
  remainingTTL : w64

/-- An `InternalAuthenticateRequest`'s `Name`, `Password` and `SimpleToken`. -/
structure AuthenticateModel where
  name : GoString
  password : GoString
  simpleToken : GoString

/-- An `AuthUserAddRequest`'s `Name`, `Password`, `HashedPassword` and its options' `NoPassword`
(`Options` nil reads as `false`, as `UserAdd` does). The auth plan's E2t (2026-10-26): the request
model keeps the password choice, which decides `UserAdd`'s `ErrNoPasswordUser`. -/
structure UserAddModel where
  name : GoString
  password : GoString
  hashed : GoString
  noPassword : Bool

/-- **The password choice cannot fail** (`UserAdd`'s `ErrNoPasswordUser` is not possible): no
password asked for, or the server's own form of a password (`EtcdServer.UserAdd`, since 3.5: the
password cleared and its bcrypt hash in `HashedPassword`, base64-encoded), which `selectPassword`
decodes without an error. -/
def UserAddModel.pwSure (m : UserAddModel) : Prop :=
  auth.pwSureP m.password m.hashed m.noPassword

/-- An `AuthUserChangePasswordRequest`'s `Name`, `Password` and `HashedPassword` (nomode D3,
2026-11-28: the request model keeps what `UserChangePassword` reads). -/
structure ChangePasswordModel where
  name : GoString
  password : GoString
  hashed : GoString


/-- A `ClusterMemberAttrSetRequest`'s `Member_ID` and its `MemberAttributes`' `Name` and
`ClientUrls`. -/
structure MemberAttrModel where
  memberID : w64
  name : GoString
  clientURLs : List GoString

/-- A `DowngradeInfoSetRequest`'s `Enabled` and `Ver`. -/
structure DowngradeModel where
  enabled : Bool
  ver : GoString

/-- **An `InternalRaftRequest`**, as the apply package reads it. -/
structure IRRModel where
  id : w64
  header : Option HeaderModel
  range : Option OpFull
  put : Option OpFull
  deleteRange : Option OpFull
  /-- the transaction as the wire has it (the auth plan's E3e, 2026-10-27: a `TxnModel` until then;
  a put keeps its `PrevKv`, which the auth layer's checks read); `IRRModel.txn` is its `TxnModel` -/
  txnW : Option txn.TxnModelW
  compaction : Option w64
  leaseGrant : Option LeaseGrantModel
  leaseRevoke : Option w64
  alarm : Option AlarmModel
  leaseCheckpoint : Option (List CheckpointModel)
  /-- the lease-primary claim a revocation carries (`LeaseRevokeClaim`; `0`: none), lease timing S5 -/
  leaseRevokeClaim : w64
  /-- a lease-primary claim: the member it names (`LeasePrimary.MemberId`) -/
  leasePrimary : Option w64
  authEnable : Bool
  authDisable : Bool
  authStatus : Bool
  authenticate : Option AuthenticateModel
  /-- the user's name (unit N4, D14g, 2026-10-17: a `Bool` until then; the auth store's
  `UserAdd` makes it a bbolt key, `issues/etcd-auth-useradd-long-name-fatal.md`; with its passwords
  and options since the auth plan's E2t, 2026-10-26, `UserAddModel`) -/
  authUserAdd : Option UserAddModel
  /-- the user's name (nomode D3, 2026-11-28: a `Bool` until then, as the five below) -/
  authUserDelete : Option GoString
  authUserGet : Option GoString
  /-- the user's name and passwords -/
  authUserChangePassword : Option ChangePasswordModel
  /-- the user's and the role's names (the auth plan's E2n, 2026-10-26: a `Bool` until then; the
  step specs bound the user's name, `apply.adminKindOk`) -/
  authUserGrantRole : Option (GoString × GoString)
  /-- the user's and the role's names -/
  authUserRevokeRole : Option (GoString × GoString)
  authUserList : Bool
  authRoleList : Bool
  /-- the role's name (as `authUserAdd`'s) -/
  authRoleAdd : Option GoString
  /-- the role's name -/
  authRoleDelete : Option GoString
  authRoleGet : Option GoString
  /-- the role's name and the permission (as `authUserGrantRole`'s) -/
  authRoleGrantPermission : Option (GoString × Option auth.PermW)
  /-- the role's name, the key and the range end -/
  authRoleRevokePermission : Option (GoString × GoString × GoString)
  clusterVersionSet : Option GoString
  clusterMemberAttrSet : Option MemberAttrModel
  downgradeInfoSet : Option DowngradeModel
  downgradeVersionTest : Bool

/-- **The request's transaction** (`TxnModel`, the client's model: a put through `putTxnOp`, its
`PrevKv` forgotten): the wire transaction's (`txnW`) model. -/
def IRRModel.txn (rq : IRRModel) : Option TxnModel := rq.txnW.map txn.TxnModelW.toModel

/-- **Every key and value the request `rq` puts is at most `n` bytes** (2026-10-31,
`notes/vallen.md`): its `Put`'s key and value, and its transaction's puts' at any depth
(`TxnModel.putsLe`; a put keeping the stored value bounds its key only). -/
def irrPutsLe (n : Nat) (rq : IRRModel) : Prop :=
  (∀ o, rq.put = some o → o.key.length ≤ n ∧ o.val.length ≤ n) ∧
    (∀ t, rq.txn = some t → t.putsLe n)

theorem irrPutsLe.mono {n m : Nat} (h : n ≤ m) {rq : IRRModel} (hk : irrPutsLe n rq) :
    irrPutsLe m rq :=
  ⟨fun o ho => ⟨Nat.le_trans (hk.1 o ho).1 h, Nat.le_trans (hk.1 o ho).2 h⟩,
    fun t ht => TxnModel.putsLe_mono h (hk.2 t ht)⟩

@[simp] theorem IRRModel.txnW_map (rq : IRRModel) :
    rq.txnW.map txn.TxnModelW.toModel = rq.txn := rfl

/-- `IRRModel.txn` of a record built field by field (`{ rq with ... }`): its `txnW`'s model. -/
@[simp] theorem IRRModel.txn_mk {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34} :
    (IRRModel.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34).txn = a6.map txn.TxnModelW.toModel := rfl

/-! ## The decoded content, read as the model -/

/-- A key the request predicates hold: shorter than `2 ^ 63 - 1` bytes (their
`sint.Z ksl.len < 2 ^ 63 - 1`). Every key protobuf-go decodes is: it is copied from the bytes,
which are in memory. -/
def keyFits (k : List w8) : Prop := k.length < 2 ^ 63 - 1

/-- A `RangeRequest`'s get (`txn.rangeOpOf`; its range end as decoded: `nil` when empty). -/
def rangeOfC (r : RangeReqC) : OpFull :=
  txn.rangeOpOf r.key r.rangeEnd r.revision r.limit r.sortOrder r.sortTarget r.serializable
    r.keysOnly r.countOnly r.minModRevision r.maxModRevision r.minCreateRevision r.maxCreateRevision

/-- A `PutRequest`'s put (`txn.putOpOf`). -/
def putOfC (r : PutReqC) : OpFull :=
  txn.putOpOf r.key r.value r.lease r.prevKv r.ignoreValue r.ignoreLease

/-- A `DeleteRangeRequest`'s delete (`txn.deleteOpOf`). -/
def delOfC (r : DelRangeReqC) : OpFull :=
  txn.deleteOpOf r.key r.rangeEnd r.prevKv

/-- `Compare_CompareResult`'s value `n` (`CmpOp.code`); `EQUAL` outside the enumeration (which
`cmpCOk` excludes). -/
def cmpOpOfCode (n : w32) : CmpOp :=
  if n = W32 1 then .gt else if n = W32 2 then .lt else if n = W32 3 then .neq else .eq

/-- `Compare_CompareTarget`'s value `n` (`CmpTarget.code`); `VERSION` outside the enumeration
(which `cmpCOk` excludes). -/
def cmpTargetOfCode (n : w32) : CmpTarget :=
  if n = W32 1 then .create else if n = W32 2 then .mod else if n = W32 3 then .value
  else if n = W32 4 then .lease else .version

/-- The number a comparison's `TargetUnion` holds (`0` if none, or a value). -/
def cmpNumOf : Option CmpTU → w64
  | some (.version v) => v
  | some (.createRevision v) => v
  | some (.modRevision v) => v
  | some (.lease v) => v
  | _ => W64 0

/-- The value a comparison's `TargetUnion` holds (`[]` if none, or a number). -/
def cmpValOf : Option CmpTU → GoString
  | some (.value bs) => bs
  | _ => []

/-- The target code of a `TargetUnion`'s member (`none`: no member). -/
def cmpTUCode : Option CmpTU → Option w32
  | none => none
  | some (.version _) => some (W32 0)
  | some (.createRevision _) => some (W32 1)
  | some (.modRevision _) => some (W32 2)
  | some (.value _) => some (W32 3)
  | some (.lease _) => some (W32 4)

/-- A `Compare`'s comparison (`CmpModel`, as `txn.compareIs` reads it). -/
def cmpOfC (c : CmpC) : CmpModel :=
  { key := c.key, rangeEnd := c.rangeEnd, target := cmpTargetOfCode c.target,
    op := cmpOpOfCode c.result, num := cmpNumOf c.targetUnion, val := cmpValOf c.targetUnion }

/-- **A `Compare` the model holds**: its operator and target in protobuf's enumerations, its
operand (if any) of its target's kind, its key fits. -/
def cmpCOk (c : CmpC) : Prop :=
  uint.Z c.result < 4 ∧ uint.Z c.target < 5 ∧ (∀ t, cmpTUCode c.targetUnion = some t → t = c.target) ∧
    keyFits c.key

mutual
/-- A `TxnRequest`'s wire transaction (`txn.TxnModelW`). -/
def txnOfC : TxnReqC → txn.TxnModelW
  | .mk cs ss fs _ => { cmps := cs.map cmpOfC, thenOps := reqOpsOfC ss, elseOps := reqOpsOfC fs }
/-- `RequestOp`s' wire operations, in order. -/
def reqOpsOfC : List ReqOpC → List txn.TxnOpW
  | [] => []
  | o :: os => reqOpOfC o :: reqOpsOfC os
/-- A `RequestOp`'s wire operation (an empty one, which `reqOpCOk` excludes: an empty
transaction). -/
def reqOpOfC : ReqOpC → txn.TxnOpW
  | ⟨some (.range r), _⟩ => .get (rangeOfC r)
  | ⟨some (.put r), _⟩ => .put (putOfC r)
  | ⟨some (.delRange r), _⟩ => .delete (delOfC r)
  | ⟨some (.txn t), _⟩ => .txn (txnOfC t).cmps (txnOfC t).thenOps (txnOfC t).elseOps
  | ⟨none, _⟩ => .txn [] [] []
end

mutual
/-- **A `TxnRequest` the model holds**: every comparison (`cmpCOk`) and operation (`reqOpCOk`). -/
def txnReqCOk : TxnReqC → Prop
  | .mk cs ss fs _ => (∀ c ∈ cs, cmpCOk c) ∧ reqOpsCOk ss ∧ reqOpsCOk fs
/-- Every `RequestOp` the model holds. -/
def reqOpsCOk : List ReqOpC → Prop
  | [] => True
  | o :: os => reqOpCOk o ∧ reqOpsCOk os
/-- **A `RequestOp` the model holds**: it holds a request (`executeTxn` dereferences the response it
leaves `nil` for an empty one), whose key fits, or a transaction the model holds. -/
def reqOpCOk : ReqOpC → Prop
  | ⟨some (.range r), _⟩ => keyFits r.key
  | ⟨some (.put r), _⟩ => keyFits r.key
  | ⟨some (.delRange r), _⟩ => keyFits r.key
  | ⟨some (.txn t), _⟩ => txnReqCOk t
  | ⟨none, _⟩ => False
end

/-- A `RequestHeader`'s header. -/
def headerOfC (h : ReqHeaderC) : HeaderModel :=
  { id := h.id, username := h.username, authRevision := h.authRevision }

/-- A `Permission` as the auth store's data (`auth.PermW`). -/
def permOfC (p : PermC) : auth.PermW := { ty := p.permType, key := p.key, rangeEnd := p.rangeEnd }

/-- **An `InternalRaftRequest`'s content, read as `IRRModel`**, field by field: the KV requests as
the txn package's models, the others' fields the apply package reads, a request passed on unread
as its presence. Total: on a content the model cannot hold (`irrRepr`) its value is a placeholder
that `irrDecode` never returns. -/
def irrOfC (c : IrrC) : IRRModel where
  id := c.id
  header := c.header.map headerOfC
  range := c.range.map rangeOfC
  put := c.put.map putOfC
  deleteRange := c.deleteRange.map delOfC
  txnW := c.txn.map txnOfC
  compaction := c.compaction.map CompactReqC.revision
  leaseGrant := c.leaseGrant.map fun g => { id := g.id, ttl := g.ttl }
  leaseRevoke := c.leaseRevoke.map LeaseRevokeReqC.id
  alarm := c.alarm.map fun a => { action := a.action, alarm := a.alarm, memberID := a.memberID }
  leaseCheckpoint := c.leaseCheckpoint.map fun l =>
    l.checkpoints.map fun k => { id := k.id, remainingTTL := k.remainingTTL }
  leaseRevokeClaim := c.leaseRevokeClaim
  leasePrimary := c.leasePrimary.map LeasePrimaryReqC.id
  authEnable := c.authEnable.isSome
  authDisable := c.authDisable.isSome
  authStatus := c.authStatus.isSome
  authenticate := c.authenticate.map fun a =>
    { name := a.name, password := a.password, simpleToken := a.simpleToken }
  authUserAdd := c.authUserAdd.map fun u =>
    { name := u.name, password := u.password, hashed := u.hashedPassword,
      noPassword := (u.options.map UserAddOptsC.noPassword).getD false }
  authUserDelete := c.authUserDelete.map AuthUserDeleteReqC.name
  authUserGet := c.authUserGet.map AuthUserGetReqC.name
  authUserChangePassword := c.authUserChangePassword.map fun u =>
    { name := u.name, password := u.password, hashed := u.hashedPassword }
  authUserGrantRole := c.authUserGrantRole.map fun u => (u.user, u.role)
  authUserRevokeRole := c.authUserRevokeRole.map fun u => (u.name, u.role)
  authUserList := c.authUserList.isSome
  authRoleList := c.authRoleList.isSome
  authRoleAdd := c.authRoleAdd.map AuthRoleAddReqC.name
  authRoleDelete := c.authRoleDelete.map AuthRoleDeleteReqC.role
  authRoleGet := c.authRoleGet.map AuthRoleGetReqC.role
  authRoleGrantPermission := c.authRoleGrantPermission.map fun g => (g.name, g.perm.map permOfC)
  authRoleRevokePermission := c.authRoleRevokePermission.map fun r => (r.role, r.key, r.rangeEnd)
  clusterVersionSet := c.clusterVersionSet.map ClusterVersionSetReqC.ver
  clusterMemberAttrSet := c.clusterMemberAttrSet.map fun m =>
    { memberID := m.memberID, name := (m.memberAttributes.map AttrsC.name).getD [],
      clientURLs := (m.memberAttributes.map AttrsC.clientUrls).getD [] }
  downgradeInfoSet := c.downgradeInfoSet.map fun d => { enabled := d.enabled, ver := d.ver }
  downgradeVersionTest := c.downgradeVersionTest.isSome

/-- **An `InternalRaftRequest`'s content the request predicates can hold** (`internalRaftRequestIs`
of `irrOfC c`): the keys of its range, put and delete fit, its transaction is one the model holds
(`txnReqCOk`), its `ClusterMemberAttrSet` holds attributes (`ClusterMemberAttrSet` dereferences them),
its permission's key fits. -/
def irrRepr (c : IrrC) : Prop :=
  (∀ r, c.range = some r → keyFits r.key) ∧ (∀ r, c.put = some r → keyFits r.key) ∧
    (∀ r, c.deleteRange = some r → keyFits r.key) ∧ (∀ t, c.txn = some t → txnReqCOk t) ∧
    (∀ m, c.clusterMemberAttrSet = some m → m.memberAttributes.isSome) ∧
    (∀ g p, c.authRoleGrantPermission = some g → g.perm = some p → keyFits p.key)

open Classical in
/-- **The request a committed normal entry's bytes decode to**: `proto.Unmarshal` into an
`InternalRaftRequest` (`pbutil.MustUnmarshalMessage`), read as `IRRModel` (`irrOfC`); `none`: they do
not decode (`MustUnmarshalMessage` panics), or the request is not one the model holds (`irrRepr`).
The latter is `none` only on contents `MarshalIRR` never produces: every committed normal entry's data comes
from `proto.MarshalIRR`, whose post is `irrDecode bs = some rq`, so no statement says less of an entry that can
occur (coordinator-E, #37 7421752161).
The decoding is the message's wire model's (`EtcdPb.irrDecodeC`: protobuf-go's `Unmarshal` on every
input, its `PbModelUnmarshal` spec), trusted only through the generated model of the message. -/
def irrDecode (bs : List w8) : Option IRRModel :=
  (irrDecodeC bs).bind fun c => if irrRepr c then some (irrOfC c) else none

/-- `irrDecode`, unfolded: a decoded content the model holds. -/
theorem irrDecode_eq_some {bs : List w8} {rq : IRRModel} (h : irrDecode bs = some rq) :
    ∃ c, irrDecodeC bs = some c ∧ irrRepr c ∧ irrOfC c = rq := by
  unfold irrDecode at h
  cases hc : irrDecodeC bs with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    simp only [Option.bind_some] at h
    by_cases hr : irrRepr c
    · rw [if_pos hr] at h; cases h; exact ⟨c, rfl, hr, rfl⟩
    · rw [if_neg hr] at h; cases h

/-! ## UTF-8 -/

theorem utf8Lead_two (n : Nat) (h1 : 0xe0 ≤ n) (h2 : n < 0xf0) :
    utf8Lead n = some (2, if n = 0xe0 then 0xa0 else if n = 0xf0 then 0x90 else 0x80,
      if n = 0xed then 0x9f else if n = 0xf4 then 0x8f else 0xbf) := by
  unfold utf8Lead
  repeat' split
  all_goals first | rfl | omega

theorem utf8Lead_three (n : Nat) (h1 : 0xf0 ≤ n) (h2 : n ≤ 0xf4) :
    utf8Lead n = some (3, if n = 0xe0 then 0xa0 else if n = 0xf0 then 0x90 else 0x80,
      if n = 0xed then 0x9f else if n = 0xf4 then 0x8f else 0xbf) := by
  unfold utf8Lead
  repeat' split
  all_goals first | rfl | omega

/-- **pbcodec's UTF-8 check (`ValidUTF8`, the generated marshaller's) implies Go's
`utf8.ValidString`'s** (`utf8ValidB`): the two Lean readings of the same check. -/
theorem utf8ValidB_of_pbcodec : ∀ s : List w8, models_lab.pbcodec.utf8Valid s = true → utf8ValidB s = true
  | [] => fun _ => rfl
  | b :: rest => by
    intro h
    rw [models_lab.pbcodec.utf8Valid.eq_def] at h
    rw [utf8ValidB.eq_def]
    simp only at h
    dsimp only
    have hb : b.toNat < 256 := b.isLt
    by_cases h0 : b.toNat < 0x80
    · rw [if_pos h0] at h ⊢
      exact utf8ValidB_of_pbcodec rest h
    rw [if_neg h0] at h ⊢
    by_cases h1 : b.toNat < 0xc2 ∨ b.toNat > 0xf4
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1] at h
    by_cases h2 : b.toNat < 0xe0
    · rw [if_pos h2] at h
      have hl : utf8Lead b.toNat = some (1, 0x80, 0xBF) := by
        unfold utf8Lead; rw [if_pos (by omega)]
      rw [hl]
      rcases rest with _ | ⟨c1, r⟩
      · simp at h
      · simp only [Bool.and_eq_true, models_lab.pbcodec.utf8Cont, decide_eq_true_eq] at h ⊢
        exact ⟨h.1, utf8ValidB_of_pbcodec r h.2⟩
    rw [if_neg h2] at h
    rcases rest with _ | ⟨c1, r⟩
    · simp at h
    simp only at h
    generalize hlo : (if BitVec.toNat b = 0xe0 then 0xa0 else if BitVec.toNat b = 0xf0 then 0x90 else 0x80) = lo at h
    generalize hhi : (if BitVec.toNat b = 0xed then 0x9f else if BitVec.toNat b = 0xf4 then 0x8f else 0xbf) = hi at h
    split at h
    · cases h
    rename_i hc
    by_cases h3 : b.toNat < 0xf0
    · rw [if_pos h3] at h
      rw [utf8Lead_two b.toNat (by omega) h3, hlo, hhi]
      rcases r with _ | ⟨c2, r⟩
      · simp at h
      simp only [Bool.and_eq_true, models_lab.pbcodec.utf8Cont, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨by omega, by omega⟩, h.1⟩, utf8ValidB_of_pbcodec r h.2⟩
    · rw [if_neg h3] at h
      rw [utf8Lead_three b.toNat (by omega) (by omega), hlo, hhi]
      rcases r with _ | ⟨c2, _ | ⟨c3, r⟩⟩
      · simp at h
      · simp at h
      simp only [Bool.and_eq_true, models_lab.pbcodec.utf8Cont, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨⟨by omega, by omega⟩, h.1.1⟩, h.1.2⟩, utf8ValidB_of_pbcodec r h.2⟩
termination_by s => s.length

/-- A content that marshals has its `AuthUserGrantRole`'s strings valid UTF-8. -/
theorem irrStrOk_authUserGrantRole {c : IrrC} (h : irrStrOk c) (u : AuthUserGrantRoleReqC)
    (hu : c.authUserGrantRole = some u) : authUserGrantRoleReqStrOk u :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu

/-- The decoded request's strings that the auth store writes into a proto3 `string` field are
valid UTF-8 (S0's F4, 2026-11-12): a `UserGrantRole`'s role, which `UserGrantRole` appends to the
user's `Roles` (`authpb.User.roles`, a `repeated string`, which `UnsafePutUser`'s `Marshal`
refuses otherwise). -/
def irrUtf8 (rq : IRRModel) : Prop :=
  ∀ ur, rq.authUserGrantRole = some ur → utf8Valid ur.2

/-- **A decoded request's `UserGrantRole` role is valid UTF-8**: `AuthUserGrantRoleRequest.role` is a
proto3 `string` field (`api/etcdserverpb/rpc.proto`), which protobuf-go's `Unmarshal` rejects unless
it is valid UTF-8: the decoded content marshals (`irrDecodeC_valid`, `irrStrOk`). -/
theorem irrDecode_utf8 (bs : List w8) (rq : IRRModel) (h : irrDecode bs = some rq) : irrUtf8 rq := by
  obtain ⟨c, hc, -, rfl⟩ := irrDecode_eq_some h
  have hs := (irrDecodeC_valid hc).2
  intro ur hur
  simp only [irrOfC, Option.map_eq_some_iff] at hur
  obtain ⟨u, hu, rfl⟩ := hur
  have hm : authUserGrantRoleReqStrOk u := irrStrOk_authUserGrantRole hs u hu
  exact utf8ValidB_of_pbcodec _ hm.2

/-- **The request's proto3 `string` fields** (kvscw, #84, 2026-12-05: what protobuf-go's `Marshal`
checks for UTF-8 validity; `proto.MarshalIRR.spec`'s error arm). At the etcd pin, every `string` field
an `InternalRaftRequest` reaches through a field the model records (`raft_internal.proto`,
`rpc.proto`, `membership.proto`; the KV requests' and `authpb.Permission`'s fields are `bytes`, `V2`'s
`etcdserver.proto` is proto2, unchecked):
* `RequestHeader.username` (`raft_internal.proto:15`);
* `InternalAuthenticateRequest.name`, `.password`, `.simple_token` (`raft_internal.proto:80,81,84`);
* `AuthUserAddRequest.name`, `.password`, `.hashedPassword` (`rpc.proto:1244,1245,1247`);
* `AuthUserDeleteRequest.name` (`rpc.proto:1259`), `AuthUserGetRequest.name` (`:1253`);
* `AuthUserChangePasswordRequest.name`, `.password`, `.hashedPassword` (`rpc.proto:1266,1268,1270`);
* `AuthUserGrantRoleRequest.user`, `.role` (`rpc.proto:1277,1279`);
* `AuthUserRevokeRoleRequest.name`, `.role` (`rpc.proto:1285,1286`);
* `AuthRoleAddRequest.name` (`rpc.proto:1293`), `AuthRoleDeleteRequest.role` (`:1313`),
  `AuthRoleGetRequest.role` (`:1299`);
* `AuthRoleGrantPermissionRequest.name` (`rpc.proto:1320`), `AuthRoleRevokePermissionRequest.role`
  (`:1328`);
* `ClusterVersionSetRequest.ver` (`membership.proto:37`);
* `ClusterMemberAttrSetRequest`'s `Attributes.name`, `.client_urls` (`membership.proto:22,23`);
* `DowngradeInfoSetRequest.ver` (`membership.proto:51`).
`DowngradeVersionTestRequest.ver` (`rpc.proto:1178`) is not here: the model keeps only that request's
presence (`downgradeVersionTest`), see `irrUtf8Ok`. -/
def irrStrings (rq : IRRModel) : List GoString :=
  (rq.header.map (fun h => [h.username])).getD [] ++
  (rq.authenticate.map (fun a => [a.name, a.password, a.simpleToken])).getD [] ++
  (rq.authUserAdd.map (fun u => [u.name, u.password, u.hashed])).getD [] ++
  (rq.authUserDelete.map (fun n => [n])).getD [] ++
  (rq.authUserGet.map (fun n => [n])).getD [] ++
  (rq.authUserChangePassword.map (fun u => [u.name, u.password, u.hashed])).getD [] ++
  (rq.authUserGrantRole.map (fun ur => [ur.1, ur.2])).getD [] ++
  (rq.authUserRevokeRole.map (fun nr => [nr.1, nr.2])).getD [] ++
  (rq.authRoleAdd.map (fun n => [n])).getD [] ++
  (rq.authRoleDelete.map (fun n => [n])).getD [] ++
  (rq.authRoleGet.map (fun n => [n])).getD [] ++
  (rq.authRoleGrantPermission.map (fun g => [g.1])).getD [] ++
  (rq.authRoleRevokePermission.map (fun r => [r.1])).getD [] ++
  (rq.clusterVersionSet.map (fun v => [v])).getD [] ++
  (rq.clusterMemberAttrSet.map (fun m => m.name :: m.clientURLs)).getD [] ++
  (rq.downgradeInfoSet.map (fun d => [d.ver])).getD []

/-- **Every `string` field of the request is valid UTF-8** (kvscw, #84, 2026-12-05), so that
protobuf-go's `Marshal` does not refuse it (`proto.MarshalIRR.spec`'s error arm: it fails only
otherwise): no `DowngradeVersionTest` (whose `ver`, a `string` field, the model does not keep) and
each of `irrStrings` valid. -/
def irrUtf8Ok (rq : IRRModel) : Prop :=
  rq.downgradeVersionTest = false ∧ ∀ s ∈ irrStrings rq, utf8Valid s

end apply
end EtcdGrove
end Perennial

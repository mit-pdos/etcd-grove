/-
**etcd's unary methods and their message models** (phase 7 S2's interface, 2026-11-24): the
table `etcdTys` the single-process start (`grpc.start'`) sets a served address's service table with
(`grpcStartSvc ics regs etcdTys sms`, `InvGrpcRun.lean`: phase 7's switch, SW1), by full name.

`etcdTyEntries` lists each method's request and reply models; its entry of `etcdTys` is there if grpc may use
both (`grpcReqOk`, `grpcRepOk`: proved to be protobuf's codec, K-a2, or registered). So `etcdTys_reg` (what
`grpc.start'` asks of the table) holds by definition and rests on no axiom, and each method's entry
(`etcdTys_range`, ..., `MsgCodecLinked.lean`) rests on its own two models only: a program's trust base holds
the registrations left of the methods its proofs serve (`grpc.serve`'s premise `etcdTys m.name = some (m.Req,
m.Rep)`), and no other.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVReplies

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Proof.go_etcd_io.etcd.client.v3.PerTypeLease
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuth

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

/-- **etcd's served unary methods, by full name, with their request and reply models.** -/
def etcdTyEntries : List (GoString × ProtoMsgT GF × ProtoMsgT GF) :=
  [(go!"/etcdserverpb.KV/Put", pbPutRequestT, pbPutResponseT),
   (go!"/etcdserverpb.KV/Range", pbRangeRequestT, pbRangeResponseT),
   (go!"/etcdserverpb.KV/DeleteRange", pbDeleteRangeRequestT, pbDeleteRangeResponseT),
   (go!"/etcdserverpb.KV/Txn", pbTxnRequestT, pbTxnResponseT),
   (go!"/etcdserverpb.KV/Compact", pbCompactionRequestT, pbCompactionResponseT),
   (go!"/etcdserverpb.Lease/LeaseGrant", pbLeaseGrantRequestT, pbLeaseGrantResponseT),
   (go!"/etcdserverpb.Lease/LeaseRevoke", pbLeaseRevokeRequestT, pbLeaseRevokeResponseT),
   (go!"/etcdserverpb.Lease/LeaseTimeToLive", pbLeaseTimeToLiveRequestT, pbLeaseTimeToLiveResponseT),
   (go!"/etcdserverpb.Lease/LeaseLeases", pbLeaseLeasesRequestT, pbLeaseLeasesResponseT),
   (go!"/etcdserverpb.Auth/UserAdd", pbAuthUserAddRequestT, pbAuthUserAddResponseT),
   (go!"/etcdserverpb.Auth/UserGrantRole", pbAuthUserGrantRoleRequestT, pbAuthUserGrantRoleResponseT),
   (go!"/etcdserverpb.Auth/RoleAdd", pbAuthRoleAddRequestT, pbAuthRoleAddResponseT),
   (go!"/etcdserverpb.Auth/RoleGrantPermission", pbAuthRoleGrantPermissionRequestT, pbAuthRoleGrantPermissionResponseT),
   (go!"/etcdserverpb.Auth/AuthEnable", pbAuthEnableRequestT, pbAuthEnableResponseT),
   (go!"/etcdserverpb.Auth/Authenticate", pbAuthenticateRequestT, pbAuthenticateResponseT)]

open Classical in
/-- **The message models of etcd's unary method `n`**: its entry's, if grpc may use them (`grpcReqOk`,
`grpcRepOk`: proved to be protobuf's codec, or registered). -/
def etcdTys (n : GoString) : Option (ProtoMsgT GF × ProtoMsgT GF) :=
  match (etcdTyEntries (GF := GF)).find? (fun p => decide (p.1 = n)) with
  | some p => if grpcReqOk p.2.1 ∧ grpcRepOk p.2.2 then some p.2 else none
  | none => none

/-- **grpc may use the table's models** (by definition: no registration axiom). -/
theorem etcdTys_reg : ∀ (n : GoString) (Req Rep : ProtoMsgT GF), etcdTys (GF := GF) n = some (Req, Rep) →
    grpcReqOk Req ∧ grpcRepOk Rep := by
  intro n Req Rep h
  unfold etcdTys at h
  split at h
  · split at h
    · next hok =>
      simp only [Option.some.injEq] at h
      rw [h] at hok
      exact hok
    · cases h
  · cases h

/-- `Put`'s entry, grpc being allowed its two models (`etcdTys_put`, `MsgCodecLinked.lean`). -/
theorem etcdTys_put_of (hq : grpcReqOk (pbPutRequestT (GF := GF))) (hp : grpcRepOk (pbPutResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.KV/Put" = some (pbPutRequestT, pbPutResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `Range`'s entry, grpc being allowed its two models (`etcdTys_range`, `MsgCodecLinked.lean`). -/
theorem etcdTys_range_of (hq : grpcReqOk (pbRangeRequestT (GF := GF))) (hp : grpcRepOk (pbRangeResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.KV/Range" = some (pbRangeRequestT, pbRangeResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `DeleteRange`'s entry, grpc being allowed its two models (`etcdTys_deleteRange`, `MsgCodecLinked.lean`). -/
theorem etcdTys_deleteRange_of (hq : grpcReqOk (pbDeleteRangeRequestT (GF := GF))) (hp : grpcRepOk (pbDeleteRangeResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.KV/DeleteRange" = some (pbDeleteRangeRequestT, pbDeleteRangeResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `Txn`'s entry, grpc being allowed its two models (`etcdTys_txn`, `MsgCodecLinked.lean`). -/
theorem etcdTys_txn_of (hq : grpcReqOk (pbTxnRequestT (GF := GF))) (hp : grpcRepOk (pbTxnResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.KV/Txn" = some (pbTxnRequestT, pbTxnResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `Compact`'s entry, grpc being allowed its two models (`etcdTys_compact`, `MsgCodecLinked.lean`). -/
theorem etcdTys_compact_of (hq : grpcReqOk (pbCompactionRequestT (GF := GF))) (hp : grpcRepOk (pbCompactionResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.KV/Compact" = some (pbCompactionRequestT, pbCompactionResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `LeaseGrant`'s entry, grpc being allowed its two models (`etcdTys_leaseGrant`, `MsgCodecLinked.lean`). -/
theorem etcdTys_leaseGrant_of (hq : grpcReqOk (pbLeaseGrantRequestT (GF := GF))) (hp : grpcRepOk (pbLeaseGrantResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.Lease/LeaseGrant" = some (pbLeaseGrantRequestT, pbLeaseGrantResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `LeaseRevoke`'s entry, grpc being allowed its two models (`etcdTys_leaseRevoke`, `MsgCodecLinked.lean`). -/
theorem etcdTys_leaseRevoke_of (hq : grpcReqOk (pbLeaseRevokeRequestT (GF := GF))) (hp : grpcRepOk (pbLeaseRevokeResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.Lease/LeaseRevoke" = some (pbLeaseRevokeRequestT, pbLeaseRevokeResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `LeaseTimeToLive`'s entry, grpc being allowed its two models (`etcdTys_leaseTimeToLive`, `MsgCodecLinked.lean`). -/
theorem etcdTys_leaseTimeToLive_of (hq : grpcReqOk (pbLeaseTimeToLiveRequestT (GF := GF))) (hp : grpcRepOk (pbLeaseTimeToLiveResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.Lease/LeaseTimeToLive" = some (pbLeaseTimeToLiveRequestT, pbLeaseTimeToLiveResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `LeaseLeases`'s entry, grpc being allowed its two models (`etcdTys_leaseLeases`, `MsgCodecLinked.lean`). -/
theorem etcdTys_leaseLeases_of (hq : grpcReqOk (pbLeaseLeasesRequestT (GF := GF))) (hp : grpcRepOk (pbLeaseLeasesResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.Lease/LeaseLeases" = some (pbLeaseLeasesRequestT, pbLeaseLeasesResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `UserAdd`'s entry, grpc being allowed its two models (`etcdTys_userAdd`, `MsgCodecLinked.lean`). -/
theorem etcdTys_userAdd_of (hq : grpcReqOk (pbAuthUserAddRequestT (GF := GF))) (hp : grpcRepOk (pbAuthUserAddResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.Auth/UserAdd" = some (pbAuthUserAddRequestT, pbAuthUserAddResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `UserGrantRole`'s entry, grpc being allowed its two models (`etcdTys_userGrantRole`, `MsgCodecLinked.lean`). -/
theorem etcdTys_userGrantRole_of (hq : grpcReqOk (pbAuthUserGrantRoleRequestT (GF := GF))) (hp : grpcRepOk (pbAuthUserGrantRoleResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.Auth/UserGrantRole" = some (pbAuthUserGrantRoleRequestT, pbAuthUserGrantRoleResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `RoleAdd`'s entry, grpc being allowed its two models (`etcdTys_roleAdd`, `MsgCodecLinked.lean`). -/
theorem etcdTys_roleAdd_of (hq : grpcReqOk (pbAuthRoleAddRequestT (GF := GF))) (hp : grpcRepOk (pbAuthRoleAddResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.Auth/RoleAdd" = some (pbAuthRoleAddRequestT, pbAuthRoleAddResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `RoleGrantPermission`'s entry, grpc being allowed its two models (`etcdTys_roleGrantPermission`, `MsgCodecLinked.lean`). -/
theorem etcdTys_roleGrantPermission_of (hq : grpcReqOk (pbAuthRoleGrantPermissionRequestT (GF := GF))) (hp : grpcRepOk (pbAuthRoleGrantPermissionResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.Auth/RoleGrantPermission" = some (pbAuthRoleGrantPermissionRequestT, pbAuthRoleGrantPermissionResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `AuthEnable`'s entry, grpc being allowed its two models (`etcdTys_authEnable`, `MsgCodecLinked.lean`). -/
theorem etcdTys_authEnable_of (hq : grpcReqOk (pbAuthEnableRequestT (GF := GF))) (hp : grpcRepOk (pbAuthEnableResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.Auth/AuthEnable" = some (pbAuthEnableRequestT, pbAuthEnableResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-- `Authenticate`'s entry, grpc being allowed its two models (`etcdTys_authenticate`, `MsgCodecLinked.lean`). -/
theorem etcdTys_authenticate_of (hq : grpcReqOk (pbAuthenticateRequestT (GF := GF))) (hp : grpcRepOk (pbAuthenticateResponseT (GF := GF))) :
    etcdTys (GF := GF) go!"/etcdserverpb.Auth/Authenticate" = some (pbAuthenticateRequestT, pbAuthenticateResponseT) := by
  simp [etcdTys, etcdTyEntries, hq, hp]

/-! ### etcd's KV methods, never refusing (#92, 2026-12-17)

An auth-off member's five KV methods never refuse (their run contracts through etcd's unary chain,
`client.etcd_putRunNRM`, ...), so its single-process start flags them (`grpcStartSvc … etcdKVNR`,
`client.etcd_kv_startedNR`), and a client of the member reads the flag (`etcdKVNRAt`), in place of a
retired certificate. -/

/-- **The names of etcd's KV methods** (`Put`, `Range`, `DeleteRange`, `Txn`, `Compact`): the flags
of an auth-off member's table (`grpcStartSvc`'s `nrs`). -/
def etcdKVNR (n : GoString) : Bool :=
  decide (n ∈ [go!"/etcdserverpb.KV/Put", go!"/etcdserverpb.KV/Range",
    go!"/etcdserverpb.KV/DeleteRange", go!"/etcdserverpb.KV/Txn", go!"/etcdserverpb.KV/Compact"])

/-- **etcd's five KV methods at `a` never refuse** (persistent; the flags, `isGrpcRpcNR`, that a client
of the member reads: `isGrpcRpcsNR [a]`). -/
def etcdKVNRAt (a : GoString) : IProp GF :=
  iprop(isGrpcRpcNR a go!"/etcdserverpb.KV/Put" ∗ isGrpcRpcNR a go!"/etcdserverpb.KV/Range" ∗
    isGrpcRpcNR a go!"/etcdserverpb.KV/DeleteRange" ∗ isGrpcRpcNR a go!"/etcdserverpb.KV/Txn" ∗
    isGrpcRpcNR a go!"/etcdserverpb.KV/Compact")

instance etcdKVNRAt_persistent (a : GoString) : Persistent (etcdKVNRAt (GF := GF) a) := by
  unfold etcdKVNRAt; infer_instance

end defs

end EtcdGrove
end Perennial

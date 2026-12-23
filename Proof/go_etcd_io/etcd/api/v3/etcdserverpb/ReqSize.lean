/-
**How large a request etcd's in-process callers may pass** (landing B1 of #91, 2026-12-23): the size premise of
`proto.Marshal` on an `InternalRaftRequest`, `irrSize c < 2 ^ 48`, stated for the requests the server's methods take
(`reqSizeMax`) and for the header-less request they hand to `raftRequest` (`irrSizeOk`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequest
public import Proof.google_golang_org.protobuf.proto.WireSize

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **The bound on a request's encoded size in etcd's request premises** (`2 ^ 48 - 2 ^ 20` bytes, exclusive).
`proto.Marshal` allocates the encoded size, and Go's `make` panics from `2 ^ 48` bytes on (linux/amd64); the `2 ^ 20` is
room for the wrapper message and the header `processInternalRaftRequestOnce` adds. **A real restriction, not a
vacuous one**: the size counts a shared string or message once per reference, so a request that large can be built in
little memory, and Go accepts the value. On it `proto.Marshal` panics, or, when the encoding still fits, etcd answers
`ErrRequestTooLarge`; a theorem with this premise says nothing about those calls. It excludes no request that arrives
through gRPC, whose content is below `grpcMsgMax` (`2 ^ 32`). -/
def reqSizeMax : Nat := 2 ^ 48 - 2 ^ 20

/-- **What the header may add to an `InternalRaftRequest`'s encoding**: `2 ^ 19` for its user name (the longest a client's
certificate gives, `auth.authStore.AuthInfoFromTLS.implOk`), and the rest for its tag, length and two numbers. -/
def irrHdrRoom : Nat := 2 ^ 19 + 2 ^ 10

/-- **The header-less request `c` leaves room for its header** below `proto.Marshal`'s bound. -/
def irrSizeOk (c : IrrC) : Prop := irrSize c + irrHdrRoom < 2 ^ 48

/-- **A header that fits `irrHdrRoom`** with its tag and length (at most 12 bytes). -/
def hdrSizeOk (h : ReqHeaderC) : Prop := reqHeaderSize h + 16 ≤ irrHdrRoom

/-- A length below `2 ^ 63` takes at most 9 bytes. -/
theorem varintSize_le_nine {n : Nat} (h : n < 2 ^ 63) : varintSize n ≤ 9 :=
  varintSize_le_of_lt128 8 n (by rw [show (128 : Nat) ^ (8 + 1) = 2 ^ 63 from by decide]; exact h)

/-- **An optional sub-message's cost**: its tag (`t` bytes), its length, itself. -/
theorem optLenSizeT_some_le (t n : Nat) (h : n < 2 ^ 63) : optLenSizeT t (some n) ≤ t + 9 + n := by
  have := varintSize_le_nine h
  show t + varintSize n + n ≤ t + 9 + n
  omega

/-- **The header's cost**: a request whose header-less part leaves room marshals within the bound. -/
theorem irrSize_header_lt {c : IrrC} {h : ReqHeaderC} (hc : irrSizeOk c) (hh : hdrSizeOk h) :
    irrSize { c with header := some h } < 2 ^ 48 := by
  have h1 : optLenSizeT 2 (({ c with header := some h } : IrrC).header.map irrWHeader.size) ≤ 2 + 9 + reqHeaderSize h :=
    optLenSizeT_some_le 2 (reqHeaderSize h) (by unfold hdrSizeOk irrHdrRoom at hh; omega)
  have h2 : irrSize { c with header := some h } ≤
      irrSize c + optLenSizeT 2 (({ c with header := some h } : IrrC).header.map irrWHeader.size) := by
    unfold irrSize; dsimp only; omega
  unfold irrSizeOk at hc; unfold hdrSizeOk at hh
  omega

/-- Dropping the header keeps the room. -/
theorem irrSizeOk_noHdr {c : IrrC} (hc : irrSizeOk c) : irrSizeOk { c with header := none } := by
  have h2 : irrSize { c with header := none } ≤ irrSize c := by
    unfold irrSize; simp only [Option.map_none, optLenSizeT]; omega
  unfold irrSizeOk at hc ⊢
  omega

/-- **`irr_size h`**: `irrSizeOk` of a literal request `{ irrEmpty with f := some x }`, from `h`, the bound of `x`'s
size below `reqSizeMax` (or anything below it). -/
macro "irr_size " h:term : tactic => `(tactic| (
  have hsz := $h
  unfold EtcdPb.reqSizeMax at hsz
  unfold EtcdPb.irrSizeOk EtcdPb.irrHdrRoom EtcdPb.irrSize
  simp only [EtcdPb.irrEmpty, Option.map_none, Option.map_some, EtcdPb.optLenSizeT, List.length_nil, EtcdPb.varSize,
    ite_true]
  try dsimp only [EtcdPb.irrWRange, EtcdPb.irrWPut, EtcdPb.irrWDeleteRange, EtcdPb.irrWTxn, EtcdPb.irrWCompaction,
    EtcdPb.irrWLeaseGrant, EtcdPb.irrWLeaseRevoke, EtcdPb.irrWAlarm, EtcdPb.irrWLeaseCheckpoint,
    EtcdPb.irrWLeasePrimary, EtcdPb.irrWHeader, EtcdPb.irrWAuthEnable, EtcdPb.irrWAuthDisable,
    EtcdPb.irrWAuthenticate, EtcdPb.irrWAuthStatus, EtcdPb.irrWAuthUserAdd, EtcdPb.irrWAuthUserDelete,
    EtcdPb.irrWAuthUserGet, EtcdPb.irrWAuthUserChangePassword, EtcdPb.irrWAuthUserGrantRole,
    EtcdPb.irrWAuthUserRevokeRole, EtcdPb.irrWAuthUserList, EtcdPb.irrWAuthRoleList, EtcdPb.irrWAuthRoleAdd,
    EtcdPb.irrWAuthRoleDelete, EtcdPb.irrWAuthRoleGet, EtcdPb.irrWAuthRoleGrantPermission,
    EtcdPb.irrWAuthRoleRevokePermission, EtcdPb.irrWClusterVersionSet, EtcdPb.irrWClusterMemberAttrSet,
    EtcdPb.irrWDowngradeInfoSet, EtcdPb.irrWDowngradeVersionTest] at hsz
  try dsimp only [EtcdPb.irrWRange, EtcdPb.irrWPut, EtcdPb.irrWDeleteRange, EtcdPb.irrWTxn, EtcdPb.irrWCompaction,
    EtcdPb.irrWLeaseGrant, EtcdPb.irrWLeaseRevoke, EtcdPb.irrWAlarm, EtcdPb.irrWLeaseCheckpoint,
    EtcdPb.irrWLeasePrimary, EtcdPb.irrWHeader, EtcdPb.irrWAuthEnable, EtcdPb.irrWAuthDisable,
    EtcdPb.irrWAuthenticate, EtcdPb.irrWAuthStatus, EtcdPb.irrWAuthUserAdd, EtcdPb.irrWAuthUserDelete,
    EtcdPb.irrWAuthUserGet, EtcdPb.irrWAuthUserChangePassword, EtcdPb.irrWAuthUserGrantRole,
    EtcdPb.irrWAuthUserRevokeRole, EtcdPb.irrWAuthUserList, EtcdPb.irrWAuthRoleList, EtcdPb.irrWAuthRoleAdd,
    EtcdPb.irrWAuthRoleDelete, EtcdPb.irrWAuthRoleGet, EtcdPb.irrWAuthRoleGrantPermission,
    EtcdPb.irrWAuthRoleRevokePermission, EtcdPb.irrWClusterVersionSet, EtcdPb.irrWClusterMemberAttrSet,
    EtcdPb.irrWDowngradeInfoSet, EtcdPb.irrWDowngradeVersionTest]
  try dsimp only [Option.map]
  have hvz := EtcdPb.varintSize_le_nine (Nat.lt_trans hsz (by decide))
  omega))

end EtcdPb
end EtcdGrove
end Perennial

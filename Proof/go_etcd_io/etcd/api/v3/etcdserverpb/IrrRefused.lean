/-
**The strings of an `InternalRaftRequest`** (#91, landing B, 2026-12-23), apart from the nesting of its transaction: `irrStrOk`
("marshals", `PbInternalRaftRequestWire.lean`) is both. Heap-free.

- `irrStrValid c`: every `string` field of the request, at any level, is valid UTF-8 (the 17 sub-messages that hold one;
  keys and values are `bytes`).
- `irrRefused c`: one is not. The contents `proto.Marshal` refuses.
- `irrTxnDepthOk c`: the transaction's nesting is within what `Unmarshal` accepts (`irrWTxn.marshals`; `Marshal` checks none).

`irrStrOk_iff`: a content marshals iff its strings are valid and its transaction is not too deep. So, under the depth, a
content is refused or it marshals (`irrStrOk_of_not_refused`), and a refused one does not marshal (`irrRefused_not_strOk`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequestWire

@[expose] public section

namespace Perennial
namespace EtcdGrove

open EtcdPb

/-- See the file header. -/
def irrStrValid (c : IrrC) : Prop :=
  (∀ x, c.header = some x → irrWHeader.marshals x) ∧
  (∀ x, c.authenticate = some x → irrWAuthenticate.marshals x) ∧
  (∀ x, c.authUserAdd = some x → irrWAuthUserAdd.marshals x) ∧
  (∀ x, c.authUserDelete = some x → irrWAuthUserDelete.marshals x) ∧
  (∀ x, c.authUserGet = some x → irrWAuthUserGet.marshals x) ∧
  (∀ x, c.authUserChangePassword = some x → irrWAuthUserChangePassword.marshals x) ∧
  (∀ x, c.authUserGrantRole = some x → irrWAuthUserGrantRole.marshals x) ∧
  (∀ x, c.authUserRevokeRole = some x → irrWAuthUserRevokeRole.marshals x) ∧
  (∀ x, c.authRoleAdd = some x → irrWAuthRoleAdd.marshals x) ∧
  (∀ x, c.authRoleDelete = some x → irrWAuthRoleDelete.marshals x) ∧
  (∀ x, c.authRoleGet = some x → irrWAuthRoleGet.marshals x) ∧
  (∀ x, c.authRoleGrantPermission = some x → irrWAuthRoleGrantPermission.marshals x) ∧
  (∀ x, c.authRoleRevokePermission = some x → irrWAuthRoleRevokePermission.marshals x) ∧
  (∀ x, c.clusterVersionSet = some x → irrWClusterVersionSet.marshals x) ∧
  (∀ x, c.clusterMemberAttrSet = some x → irrWClusterMemberAttrSet.marshals x) ∧
  (∀ x, c.downgradeInfoSet = some x → irrWDowngradeInfoSet.marshals x) ∧
  (∀ x, c.downgradeVersionTest = some x → irrWDowngradeVersionTest.marshals x)

/-- See the file header. -/
def irrRefused (c : IrrC) : Prop := ¬ irrStrValid c

/-- See the file header. -/
def irrTxnDepthOk (c : IrrC) : Prop := ∀ x, c.txn = some x → irrWTxn.marshals x

theorem irrStrOk_iff (c : IrrC) : irrStrOk c ↔ irrStrValid c ∧ irrTxnDepthOk c := by
  constructor
  · rintro ⟨hRange, hPut, hDeleteRange, hTxn, hCompaction, hLeaseGrant, hLeaseRevoke, hAlarm, hLeaseCheckpoint, hHeader, hAuthEnable, hAuthDisable, hAuthenticate, hAuthStatus, hAuthUserAdd, hAuthUserDelete, hAuthUserGet, hAuthUserChangePassword, hAuthUserGrantRole, hAuthUserRevokeRole, hAuthUserList, hAuthRoleList, hAuthRoleAdd, hAuthRoleDelete, hAuthRoleGet, hAuthRoleGrantPermission, hAuthRoleRevokePermission, hClusterVersionSet, hClusterMemberAttrSet, hDowngradeInfoSet, hDowngradeVersionTest, hLeasePrimary⟩
    exact ⟨⟨hHeader, hAuthenticate, hAuthUserAdd, hAuthUserDelete, hAuthUserGet, hAuthUserChangePassword, hAuthUserGrantRole, hAuthUserRevokeRole, hAuthRoleAdd, hAuthRoleDelete, hAuthRoleGet, hAuthRoleGrantPermission, hAuthRoleRevokePermission, hClusterVersionSet, hClusterMemberAttrSet, hDowngradeInfoSet, hDowngradeVersionTest⟩, hTxn⟩
  · rintro ⟨⟨hHeader, hAuthenticate, hAuthUserAdd, hAuthUserDelete, hAuthUserGet, hAuthUserChangePassword, hAuthUserGrantRole, hAuthUserRevokeRole, hAuthRoleAdd, hAuthRoleDelete, hAuthRoleGet, hAuthRoleGrantPermission, hAuthRoleRevokePermission, hClusterVersionSet, hClusterMemberAttrSet, hDowngradeInfoSet, hDowngradeVersionTest⟩, hTxn⟩
    exact ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, hTxn, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, hHeader, fun _ _ => trivial, fun _ _ => trivial, hAuthenticate, fun _ _ => trivial, hAuthUserAdd, hAuthUserDelete, hAuthUserGet, hAuthUserChangePassword, hAuthUserGrantRole, hAuthUserRevokeRole, fun _ _ => trivial, fun _ _ => trivial, hAuthRoleAdd, hAuthRoleDelete, hAuthRoleGet, hAuthRoleGrantPermission, hAuthRoleRevokePermission, hClusterVersionSet, hClusterMemberAttrSet, hDowngradeInfoSet, hDowngradeVersionTest, fun _ _ => trivial⟩

theorem irrRefused_not_strOk {c : IrrC} (h : irrRefused c) : ¬ irrStrOk c :=
  fun hs => h ((irrStrOk_iff c).1 hs).1

/-- **Under the transaction's depth, a content that is not refused marshals.** -/
theorem irrStrOk_of_not_refused {c : IrrC} (hd : irrTxnDepthOk c) (h : ¬ irrRefused c) : irrStrOk c :=
  (irrStrOk_iff c).2 ⟨Classical.not_not.1 h, hd⟩

end EtcdGrove
end Perennial

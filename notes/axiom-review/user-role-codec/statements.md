# Statements changed by landing B2

**A new size premise, the encoding `< 2 ^ 48`:** `proto.MarshalUser.spec`, `proto.MarshalRole.spec`; `schema.authBatchTx.UnsafePutUser.spec`,
`UnsafePutRole.spec` (linked); the put clauses of `authBatchTxLk`, `authBatchTxLkR`, `batchOps`.

**A stronger post:** `batchTxBuffered.UnsafePut.spec` (key and value together at most `bboltEntryMax`); `auth.authStore.selectPassword.spec` (with no error, the hash
at most `60 + hashed.length` bytes).

**`irrDecodeLe m.data rq` in place of `irrDecode m.data = some rq`:** `pbutil.MustUnmarshalMessage.specIRR`; `apply.Apply.{spec, adminSpec, adminSpecL, callSpecL, kvSpecL,
specRec, specGrant}`; `adminEntryOn.spec`, `adminEntryCall.spec`, `queryEntryOn.spec`, `queryEntryCall.spec`, `adminEntryReplay`, `entryOkOn`; the
`_win` lemmas over them. `irrDecode` and `proto.MarshalIRR.spec` are unchanged.

**The log invariant:** `entryPutsOk` also bounds the data by `2 ^ 27`; the propose lemmas (`kv_prop_au*`, `kvWork*_snoc*`) take `reqDataOk`.

**Stored values at most `bboltEntryMax`:** `authBucketsAre`, `usersAt`, `rolesAt`, `userOut`, `userOutX`, `roleOut`, `roleOutX`, and the lemmas about them.

**Request fields at most `auth.reqFieldMax`:** `userAddReqIs`, `userChangePasswordReqIs`, `roleGrantPermissionReqIs`, `userOptsLe`, `authUserAddIs`,
`authUserChangePasswordIs`. The specs that take them: `auth.authStore.{UserAdd, UserChangePassword, RoleGrantPermission}`,
`apply.applierV3backend`'s three of the same names, their variants, and the contracts that hold them (`isAuthStore`, `isAuthStoreAdmin`, `isAuthSteps`,
`isAuthStepsX`, `AdminReq.reqIs`, `reqFacts`, `internalRaftRequestIs`).

**Other:** `EtcdPb.permDecSt` says an empty unknown-field slice is nil; `authRoleGrantPermissionReq_recvU_recv`, unused, is deleted. No `TopLevelRobustness` or
`TopLevelDefs` file changes.

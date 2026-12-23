# Every statement that changes with landing B1 (#91)

From a comparison of all definitions and of the linking files between `ea9c7e42779` (lean 8bfa8866233 with d4-kvstage2) and this branch, and
the four areas' reports. `SRV` is `go_etcd_io/etcd/server/v3/etcdserver`, `EX` is `github_com/mit_pdos/etcd_grove/examples`. Every premise added is
one more thing asked of the caller, so the theorem says less; the reason is in [README.md](README.md).
`reqSizeMax` is `2^48 - 2^20`, `grpcMsgMax` is `2^32`.

## 1. The server's request methods
`EtcdServer.<M>.spec` (and the auth methods' `.specOn`) ask that the request's encoding is below `reqSizeMax`, of the content the request holds:
- **`Put`, `DeleteRange`:** `putReqMarshalOk r op`, `delRangeReqMarshalOk r op` in place of `pbUfValid …`, `pbHiddenOk …` (the same facts, and the size).
- **`Txn`, `LeaseGrant`, `LeaseRevoke`, `Compact`:** their text is the same; the size is inside `txnReqFrozen`, `leaseGrantReqOwn`, `leaseRevokeReqRO`, `compactReqIs`.
- **`Alarm`, `Authenticate`, and the 16 auth requests:** a last conjunct `<x>ReqSize c < reqSizeMax`.

## 2. The handlers and their linked results (`SRV/api/v3rpc`, `client/v3`)
| Statement | Change |
|---|---|
| `kvServer.Put.spec`, `put_end_to_endM`, `put_end_to_endML`, `put_end_to_endNRL` (client) | `pbUfValid …` → `putReqMarshalOk r o` |
| `kvServer.DeleteRange.spec`, `deleteRange_end_to_endM`, `deleteRange_end_to_endNR` (client) | `pbHiddenOk …` → `delRangeReqMarshalOk r o` |
| `authEnable_`, `authDisable_`, `userAdd_`, `userDelete_`, `userChangePassword_`, `userGrantRole_`, `userRevokeRole_`, `roleAdd_`, `roleDelete_`, `roleGrantPermission_`, `roleRevokePermission_end_to_end_on` | the request premise gains the size |
| `kvServer.Txn.spec`, `txn_end_to_endM`, `txn_end_to_endML`, the client's Txn results | only through `txnReqHidden` |
| statements over the KV contract | only through `kvPutOk`, `kvDeleteOk` |

No statement of `client/v3/Results.lean` changes its text.

## 3. `NewServer` and the restarts
- **`cfg.Name'.length < 2^20`** is a new premise of `NewServer.specG`, `specGAt`, `specGAtA`, `specR`, `specRAt`, `specC`, `specG_dist`, `specRCore`, `specRCoreSel`, `specRCoreSelRt`,
  `specRCoreGuarded`, `specFreshK`. `specCase` and `specCaseComp` change through `MemberDir.cfgOk`.
- **`name.length ≤ 200`** is a new premise of the restarts, as the first starts already had: `newServerMode.specRestart`, `newServer.specRestart`,
  `BuildServer.specRestart` (`EX/lib/etcdstart`), `build.specRestart` and `restartMember.spec` (`EX/etcd/restart`, `restartN`). The `Run` and `Main` specs do not change.

## 4. Auth
- `authStore.Authenticate.spec` and `.specTB`, `isAuthStepsX`, `applierV3backend.Authenticate.specX`: the premise `userKeysOk M hs` (#91 7991835148).
- `tokenProviderOk`, `tokenProviderOkF`, `tokenProviderOkA`: README, section 6. `token_simple_ok` and `auth_store_new_on` speak through them.
- `authStore.GenTokenPrefix.spec`, `tokenSimple.genTokenPrefix.spec`: the prefix is at most 16 bytes (says more).
- `authInfoRO`, `authInfoOpt`: the user name is at most `2^19` bytes (says more, of what the store returns). `EtcdServer.AuthInfoFromCtx.spec` and the
  axiom `AuthInfoFromTLS.implOk` change only through them.

## 5. The trust boundary
- `proto.MarshalIRR.spec`: `irrSize c < 2^48` and `isPkgInit context`; its axiom `coreOk` is gone.
- `bcrypt.GenerateFromPassword.spec`: `hs.length = 60` on success (says more).
- The registrations: `recv` gives `<x>ReqSize c < grpcMsgMax` (says more); the relations and `send` of `UserAdd`, `UserGrantRole`, `RoleAdd`, `RoleGrantPermission` and
  `Authenticate` ask for the bound on their strings, which every caller proves for `Invoke`.

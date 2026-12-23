# v3rpc and client/v3: every exported or contract statement that changes with #91 (MarshalIRR), with users and suppliers

> Copy for the repository of a file given to coordinator-E on 2026-12-23. **The fingerprints are from before the lean merge**
> (commit 0098be12131); the final ones are in `request-premises-list.md`, "Final fingerprints".

Tree: 74a33ac8441 (p2-marshalirr-users/2026-12-23; users recomputed at 365963e80b0, which only deletes three unused definitions), against the merge base with `lean`, fdee370e0cd. Built: rc 0 over the 6132 modules that a changed file reaches. "Direct users" and "closed theorems reached" are computed from the built environment (the theorems in the 9 `TopLevelRobustness` modules and, below them, the example `Results` modules that import a changed file, whose proof reaches the statement; the sets R1, ... are listed at the end); "none" means none of those reaches it. No statement of a closed (`TopLevelRobustness`) theorem changes its text, and no `TopLevelRobustness` statement mentions a changed definition below (computed: 0).

"Asks more" = the premise is stronger, so the theorem is weaker for its caller. All rows are provisional until coordinator-E rules.

## 1. The five contracts and the five handler specs

The request part only; the rest of each text is unchanged. For `kvServer`/`LeaseServer` specs: asks more. For the contracts (hypotheses of the handlers, supplied by `*EtcdServer`): the triple inside asks more, so the contract is weaker.

| Statement (file) | Old request premise | New | Contract proved by |
|---|---|---|---|
| `v3rpc.kvPutOk` (InvKV) | `txn.putRequestIsU r o` | `txn.putRequestIsU r o ∗ pbUfValid PutRequest putReqSchema r` | `v3rpc.raftKV_serverM` (v3rpc/Results), through ServerKVOn; `KVAnsNR` for the no-refusal form |
| `v3rpc.kvDeleteOk` (InvKV) | `txn.deleteRangeRequestIsU r o` | the same `∗ pbHiddenOk DeleteRangeRequest delRangeReqSchema r` | the same |
| `v3rpc.kvTxnOk` (InvKV) | `txnReqIsU r cs ts es` | the same `∗ txnReqHidden r cs ts es` | the same; `txnReqHidden_frozen` (CheckLemmas) turns a checked request into `EtcdServer.Txn`'s `txnReqFrozen` |
| `lessorGrantOkGM` (LeaseOn) | `leaseGrantReqIs r m ∗ leaseGrantReqIdOwn r m.2` | `leaseGrantReqOwn r m.1 m.2` | ServerLeaseGrant |
| `lessorRevokeOkM` (LeaseOn) | `leaseRevokeReqIs r id` | `leaseRevokeReqRO r id` | ServerLeaseRevoke |
| `kvServer.Put.spec` | as `kvPutOk` | as `kvPutOk` | - |
| `kvServer.DeleteRange.spec` | as `kvDeleteOk` | as `kvDeleteOk` | - |
| `kvServer.Txn.spec` | as `kvTxnOk` | as `kvTxnOk` | - |
| `LeaseServer.LeaseGrant.spec` | as `lessorGrantOkGM` | as `lessorGrantOkGM` | - |
| `LeaseServer.LeaseRevoke.spec` | as `lessorRevokeOkM` | as `lessorRevokeOkM` | - |

**Theorems whose own text does not change but which speak through one of these contracts** (v3rpc/Results, client/v3/Results, KvNR*Linked, LeaseGrantServed, LeaseReadServed; found by unfolding each statement):

| Theorem | Module | Through | Closed or example-result theorems reached |
|---|---|---|---|
| `client.client_lessor_isEtcdLease_served` | client.v3.Results | `lessorGrantOkGM`, `lessorRevokeOkM` | none |
| `client.client_new_isEtcdLeaseClient_served` | client.v3.Results | `lessorGrantOkGM`, `lessorRevokeOkM` | none |
| `client.etcdLeaseGrantHandlerOkMd` | client.v3.LeaseGrantServed | `lessorGrantOkGM` | R1 (15) |
| `client.etcdLeaseRevokeHandlerOkMd` | client.v3.LeaseGrantServed | `lessorRevokeOkM` | R1 (15) |
| `client.etcd_kv_lease_served` | client.v3.Results | `lessorGrantOkGM`, `lessorRevokeOkM` | none |
| `client.etcd_leaseGrantHandlerOk` | client.v3.Results | `lessorGrantOkGM`, `lessorRevokeOkM` | none |
| `client.etcd_leaseGrantHandlerOkG` | client.v3.LeaseGrantServed | `lessorGrantOkGM` | R2 (22) |
| `client.etcd_leaseGrantHandlerOkGR` | client.v3.LeaseGrantServed | `lessorGrantOkGM` | R2 (22) |
| `client.etcd_leaseGrantHandlerOkL` | client.v3.LeaseGrantServed | `lessorGrantOkGM` | none |
| `client.etcd_leaseGrantLiveMethodsOk` | client.v3.LeaseGrantServed | `lessorGrantOkGM` | R2 (22) |
| `client.etcd_leaseGrantLiveMethodsOkAt` | client.v3.LeaseGrantServed | `lessorGrantOkGM` | R2 (22) |
| `client.etcd_leaseGrantMethodsOk` | client.v3.LeaseGrantServed | `lessorGrantOkGM` | R2 (22) |
| `client.etcd_leaseGrantMethodsOkAt` | client.v3.LeaseGrantServed | `lessorGrantOkGM` | R2 (22) |
| `client.etcd_leaseMethodsOk` | client.v3.Results | `lessorGrantOkGM`, `lessorRevokeOkM` | none |
| `client.etcd_leaseRevokeHandlerOk` | client.v3.Results | `lessorGrantOkGM`, `lessorRevokeOkM` | none |
| `client.etcd_leaseRevokeHandlerOk_of_revoke` | client.v3.Results | `lessorRevokeOkM` | none |
| `client.etcd_lease_served` | client.v3.Results | `lessorGrantOkGM`, `lessorRevokeOkM` | none |
| `client.kvServerAt_of_is` | client.v3.Results | `kvDeleteOk`, `kvPutOk`, `kvTxnOk` | R3 (44) |
| `v3rpc.clientPortTable_ok` | etcdserver.api.v3rpc.Results | `kvDeleteOk`, `kvPutOk`, `kvTxnOk`, `lessorGrantOkGM`, `lessorRevokeOkM` | none |
| `v3rpc.clientPort_covered` | etcdserver.api.v3rpc.Results | `kvDeleteOk`, `kvPutOk`, `kvTxnOk`, `lessorGrantOkGM`, `lessorRevokeOkM` | none |
| `v3rpc.client_port_mediated` | etcdserver.api.v3rpc.Results | `kvDeleteOk`, `kvPutOk`, `kvTxnOk`, `lessorGrantOkGM`, `lessorRevokeOkM` | none |
| `v3rpc.deleteRange_handler` | etcdserver.api.v3rpc.Results | `kvDeleteOk`, `kvPutOk`, `kvTxnOk` | none |
| `v3rpc.etcd_rsMethodOk` | etcdserver.api.v3rpc.Results | `kvDeleteOk`, `kvPutOk`, `kvTxnOk` | R4 (16) |
| `v3rpc.etcd_rs_served` | etcdserver.api.v3rpc.Results | `kvDeleteOk`, `kvPutOk`, `kvTxnOk` | R4 (16) |
| `v3rpc.etcd_rs_served_chain` | etcdserver.api.v3rpc.Results | `kvDeleteOk`, `kvPutOk`, `kvTxnOk` | R4 (16) |
| `v3rpc.lessorGrantOkLM_server` | etcdserver.api.v3rpc.Results | `lessorGrantOkGM` | R5 (6) |
| `v3rpc.lessorGrantOkLiveM_server` | etcdserver.api.v3rpc.Results | `lessorGrantOkGM` | R6 (23) |
| `v3rpc.lessorRevokeOkM_server` | etcdserver.api.v3rpc.Results | `lessorRevokeOkM` | R1 (15) |
| `v3rpc.put_handler` | etcdserver.api.v3rpc.Results | `kvDeleteOk`, `kvPutOk`, `kvTxnOk` | none |
| `v3rpc.raftKV_serverM` | etcdserver.api.v3rpc.Results | `kvDeleteOk`, `kvPutOk`, `kvTxnOk` | R3 (44) |
| `v3rpc.range_handler` | etcdserver.api.v3rpc.Results | `kvDeleteOk`, `kvPutOk`, `kvTxnOk` | none |

## 2. The eight KV end-to-end theorems

Each keeps every old conjunct and gains one: asks more, accepts nothing more.

| Theorem | File | Added to the precondition | Supplied by (proved) | Direct users | Closed or example-result theorems reached |
|---|---|---|---|---|---|
| `v3rpc.put_end_to_endML` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Results.lean` | `pbUfValid PutRequest putReqSchema r` | `putReqRecvU_ufValid` (client/v3/ReqHidden), from the received request | `client.etcd_putHandlerM`, `v3rpc.put_end_to_endM` | R7 (28) |
| `v3rpc.put_end_to_endM` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Results.lean` | `pbUfValid PutRequest putReqSchema r` | `putReqRecvU_ufValid` (client/v3/ReqHidden), from the received request | none: exported only | none |
| `v3rpc.put_end_to_endNRL` | `Proof/go_etcd_io/etcd/client/v3/KvNRPutLinked.lean` | `pbUfValid PutRequest putReqSchema r` | `putReqRecvU_ufValid` (client/v3/ReqHidden), from the received request | `client.etcd_putHandlerNR` | R8 (36) |
| `v3rpc.deleteRange_end_to_endM` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Results.lean` | `pbHiddenOk DeleteRangeRequest delRangeReqSchema r` | `delRangeReqRecvU_hiddenOk` (client/v3/ReqHidden), from the received request | `client.etcd_deleteHandlerM` | R7 (28) |
| `v3rpc.deleteRange_end_to_endNR` | `Proof/go_etcd_io/etcd/client/v3/KvNRDeleteLinked.lean` | `pbHiddenOk DeleteRangeRequest delRangeReqSchema r` | `delRangeReqRecvU_hiddenOk` (client/v3/ReqHidden), from the received request | `client.etcd_deleteHandlerNR` | R8 (36) |
| `v3rpc.txn_end_to_endML` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Results.lean` | `txnReqHidden r cs ts es` | `txnReqRecvU_hidden` (client/v3/ReqHidden), from the received request | `client.etcd_txnHandlerM`, `v3rpc.txn_end_to_endM` | R7 (28) |
| `v3rpc.txn_end_to_endM` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Results.lean` | `txnReqHidden r cs ts es` | `txnReqRecvU_hidden` (client/v3/ReqHidden), from the received request | none: exported only | none |
| `v3rpc.txn_end_to_endNRL` | `Proof/go_etcd_io/etcd/client/v3/KvNRTxnLinked.lean` | `txnReqHidden r cs ts es` | `txnReqRecvU_hidden` (client/v3/ReqHidden), from the received request | `client.etcd_txnHandlerNR` | R8 (36) |

**What `txnReqHidden` asks, in words.** Always: the request is the codec's frozen message at every level (its hidden cells in protobuf's invariant, its unknown fields valid for the schema). Only when every operation of the transaction holds a request, and every put in it names lease 0 whenever it sets `IgnoreLease`: that message's content is the transaction. It is conditional because the handler takes the request before its checks, and the checks refuse the other cases before anything is marshalled.

## 3. The eleven auth end-to-end theorems (v3rpc/Results)

The old request conjuncts are REPLACED by `EtcdServer.<X>`'s new premise. The new premise implies the old one: a compiled lemma each, in `notes/axiom-review/marshalirr-request/Directions.lean` (built by the other helper on fc35c910fab; axioms propext, Classical.choice, Quot.sound; I have not rerun it). So each asks more and accepts nothing more.

| Theorem | Old | New | Implication | Handler that uses it | Supplied by | Closed or example-result theorems reached |
|---|---|---|---|---|---|---|
| `v3rpc.authEnable_end_to_end_on` | `⌜r ≠ null⌝ ∗ apply.ufRoIs AuthEnableRequest r` | `∃ c, authEnableReqRoC r c` | `authEnable_dir` | `v3rpc.etcd_authEnableHandlerOk` | `authEnableReqRecvU_ro` | R9 (18) |
| `v3rpc.authDisable_end_to_end_on` | `⌜r ≠ null⌝ ∗ apply.ufRoIs AuthDisableRequest r` | `∃ c, authDisableReqRoC r c` | `authDisable_dir` | `v3rpc.etcd_authDisableHandlerOk` | `recv` itself (InvAuthAdmin) | R10 (14) |
| `v3rpc.roleAdd_end_to_end_on` | `apply.authRoleAddIs r name ∗ apply.ufRoIs AuthRoleAddRequest r` | `∃ c, authRoleAddReqRoC r c ∗ ⌜c.name = name⌝` | `authRoleAdd_dir` | `v3rpc.etcd_roleAddHandlerOk` | `authRoleAddReqRecvU_ro` | R9 (18) |
| `v3rpc.roleDelete_end_to_end_on` | `apply.authRoleDeleteIs r role ∗ apply.ufRoIs AuthRoleDeleteRequest r` | `∃ c, authRoleDeleteReqRoC r c ∗ ⌜c.role = role⌝` | `authRoleDelete_dir` | `v3rpc.etcd_roleDeleteHandlerOk` | `recv` itself (InvAuthAdmin) | R10 (14) |
| `v3rpc.roleGrantPermission_end_to_end_on` | `apply.authRoleGrantPermissionIs r (name, w) ∗ apply.ufRoIs AuthRoleGrantPermissionRequest r` | `∃ c, authRoleGrantPermissionReqRoC r c ∗ ⌜c.name = name ∧ c.perm.map apply.permOfC = w ∧ ∀ p, c.perm = some p → apply.keyFits p.key⌝` | `grantPerm_dir` | `v3rpc.etcd_roleGrantPermissionHandlerOk` | `authRoleGrantPermissionReqRecvU_ro` | R9 (18) |
| `v3rpc.roleRevokePermission_end_to_end_on` | `apply.authRoleRevokePermissionIs r (role, key, rangeEnd) ∗ apply.ufRoIs AuthRoleRevokePermissionRequest r` | `∃ c, authRoleRevokePermissionReqRoC r c ∗ ⌜c.role = role ∧ c.key = key ∧ c.rangeEnd = rangeEnd⌝` | `authRoleRevokePermission_dir` | `v3rpc.etcd_roleRevokePermissionHandlerOk` | `recv` itself (InvAuthAdmin) | R10 (14) |
| `v3rpc.userDelete_end_to_end_on` | `apply.authUserDeleteIs r name ∗ apply.ufRoIs AuthUserDeleteRequest r` | `∃ c, authUserDeleteReqRoC r c ∗ ⌜c.name = name⌝` | `authUserDelete_dir` | `v3rpc.etcd_userDeleteHandlerOk` | `recv` itself (InvAuthAdmin) | R10 (14) |
| `v3rpc.userGrantRole_end_to_end_on` | `apply.authUserGrantRoleIs r (user, role) ∗ apply.ufRoIs AuthUserGrantRoleRequest r` | `∃ c, authUserGrantRoleReqRoC r c ∗ ⌜c.user = user ∧ c.role = role⌝` | `authUserGrantRole_dir` | `v3rpc.etcd_userGrantRoleHandlerOk` | `authUserGrantRoleReqRecvU_ro` | R9 (18) |
| `v3rpc.userRevokeRole_end_to_end_on` | `apply.authUserRevokeRoleIs r (name, role) ∗ apply.ufRoIs AuthUserRevokeRoleRequest r` | `∃ c, authUserRevokeRoleReqRoC r c ∗ ⌜c.name = name ∧ c.role = role⌝` | `authUserRevokeRole_dir` | `v3rpc.etcd_userRevokeRoleHandlerOk` | `recv` itself (InvAuthAdmin) | R10 (14) |
| `v3rpc.userAdd_end_to_end_on` | `⌜r ≠ null⌝ ∗ r.Name ↦□ name ∗ apply.ufRoIs AuthUserAddRequest r ∗ r.Password ↦ pw ∗ r.HashedPassword ↦ hpw ∗ r.Options ↦□ o ∗ auth.userOptsAt o b` | `∃ c, authUserAddReqOwnC r c ∗ ⌜c.name = name ∧ c.password = pw ∧ c.hashedPassword = hpw ∧ (c.options.map UserAddOptsC.noPassword).getD false = b⌝` | `userAdd_dir (under an update)` | `v3rpc.etcd_userAddHandlerOk` | `authUserAddReqRecvOwnU_own` | R9 (18) |
| `v3rpc.userChangePassword_end_to_end_on` | `⌜r ≠ null⌝ ∗ r.Name ↦□ name ∗ apply.ufRoIs AuthUserChangePasswordRequest r ∗ r.Password ↦ pw ∗ r.HashedPassword ↦ hpw` | `∃ c, authUserChangePasswordReqOwnC r c ∗ ⌜c.name = name ∧ c.password = pw ∧ c.hashedPassword = hpw⌝` | `changePassword_dir (under an update)` | `v3rpc.etcd_userChangePasswordHandlerOk` | `recvOwn` itself (InvAuthAdmin) | R10 (14) |

The `…RecvU_ro`/`…RecvOwnU_own` laws are proved in `v3rpc/AuthAdminRecv.lean`; each handler theorem's own text is unchanged.

**`userAdd` and `userChangePassword`: read-only to owned.** The implication is `new ⊢ |==> old` (a basic update, no mask): the owned struct is split and its read-only cells persisted. The caller gives up the whole message and does not get it back; with the old text it kept `Name`, `Options` and the unknown fields read-only (they were persistent) and gave up only the two password cells. The server writes both password fields, then freezes the message for the proposal.

**`userAdd` loses its argument `o : Loc` (the Options pointer).** No case is lost. `userAdd_dir` proves `new ⊢ |==> ∃ o, … r.Options ↦□ o ∗ userOptsAt o b`, by cases on the content: `c.options = none` gives `o = null` and `b = false`; `c.options = some oc` gives a non-nil options message with `oc.noPassword = b`. The new premise fixes `b` in both cases by `(c.options.map noPassword).getD false = b`.

## 4. The five auth query handlers (AuthQueryLinked)

No exported end-to-end statement; the handler theorems' texts are unchanged and they build.

| Handler | Supplies `EtcdServer.<X>`'s new premise | Closed or example-result theorems reached |
|---|---|---|
| `v3rpc.etcd_userGetHandlerOk` | `authUserGetRecv_ro` (AuthQueryLinked), from the registration's `recv` | R10 (14) |
| `v3rpc.etcd_userListHandlerOk` | `authUserListRecv_ro` (AuthQueryLinked), from the registration's `recv` | R10 (14) |
| `v3rpc.etcd_roleGetHandlerOk` | `authRoleGetRecv_ro` (AuthQueryLinked), from the registration's `recv` | R10 (14) |
| `v3rpc.etcd_roleListHandlerOk` | `authRoleListRecv_ro` (AuthQueryLinked), from the registration's `recv` | R10 (14) |
| `v3rpc.etcd_authStatusHandlerOk` | `authStatusRecv_ro` (AuthQueryLinked), from the registration's `recv` | R10 (14) |

`Authenticate`'s premise is unchanged: the server builds a fresh `InternalAuthenticateRequest`.

## 5. Group B: 28 method and run theorems that change only in the registration they name

The text differs from the merge base's only by the substitution shown (checked by script). The method and run forms at the new registration are weaker; the converse is not proved. Supplier of the new form: the registration axiom `pb<X>RequestT_reg` of the request (its own text is unchanged; its meaning changes through `pb<X>RequestU`).

| Theorem | File | Substitution | Closed or example-result theorems reached |
|---|---|---|---|
| `client.etcd_putMethodMd` | `Proof/go_etcd_io/etcd/client/v3/Results.lean` | `pbPutRequest` → `pbPutRequestU` | R7 (28) |
| `client.etcd_deleteMethodMd` | `Proof/go_etcd_io/etcd/client/v3/Results.lean` | `pbDeleteRangeRequest` → `pbDeleteRangeRequestU` | R7 (28) |
| `client.etcd_txnMethodMd` | `Proof/go_etcd_io/etcd/client/v3/Results.lean` | `pbTxnRequest` → `pbTxnRequestU` | R7 (28) |
| `client.etcd_kvRunOksM` | `Proof/go_etcd_io/etcd/client/v3/Results.lean` | `pbCompactionRequest` → `pbCompactionRequestU`, `pbDeleteRangeRequest` → `pbDeleteRangeRequestU`, `pbPutRequest` → `pbPutRequestU`, `pbTxnRequest` → `pbTxnRequestU` | R7 (28) |
| `client.etcd_kvRunOksV` | `Proof/go_etcd_io/etcd/client/v3/Results.lean` | `pbCompactionRequest` → `pbCompactionRequestU`, `pbDeleteRangeRequest` → `pbDeleteRangeRequestU`, `pbPutRequest` → `pbPutRequestU`, `pbTxnRequest` → `pbTxnRequestU` | none |
| `client.etcd_leaseGrantMethodOk` | `Proof/go_etcd_io/etcd/client/v3/Results.lean` | `pbLeaseGrantRequest` → `pbLeaseGrantRequestU` | R2 (22) |
| `client.etcd_leaseRevokeMethodOkMd` | `Proof/go_etcd_io/etcd/client/v3/Results.lean` | `pbLeaseRevokeRequest` → `pbLeaseRevokeRequestU` | R1 (15) |
| `client.etcd_leaseRevokeMethodOk` | `Proof/go_etcd_io/etcd/client/v3/Results.lean` | `pbLeaseRevokeRequest` → `pbLeaseRevokeRequestU` | none |
| `client.etcd_leaseGrantMethodOkMd` | `Proof/go_etcd_io/etcd/client/v3/Results.lean` | `pbLeaseGrantRequest` → `pbLeaseGrantRequestU` | R1 (15) |
| `client.etcd_leaseRevokeRun` | `Proof/go_etcd_io/etcd/client/v3/Results.lean` | `pbLeaseRevokeRequest` → `pbLeaseRevokeRequestU` | none |
| `client.etcd_putMethodNRMd` | `Proof/go_etcd_io/etcd/client/v3/KvNRPutLinked.lean` | `pbPutRequest` → `pbPutRequestU` | R8 (36) |
| `client.etcd_putRunNRM` | `Proof/go_etcd_io/etcd/client/v3/KvNRPutLinked.lean` | `pbPutRequest` → `pbPutRequestU` | R8 (36) |
| `client.etcd_putRunNRVW` | `Proof/go_etcd_io/etcd/client/v3/KvNRPutLinked.lean` | `pbPutRequest` → `pbPutRequestU` | R4 (16) |
| `client.etcd_deleteMethodNRMd` | `Proof/go_etcd_io/etcd/client/v3/KvNRDeleteLinked.lean` | `pbDeleteRangeRequest` → `pbDeleteRangeRequestU` | R8 (36) |
| `client.etcd_deleteRunNRM` | `Proof/go_etcd_io/etcd/client/v3/KvNRDeleteLinked.lean` | `pbDeleteRangeRequest` → `pbDeleteRangeRequestU` | R8 (36) |
| `client.etcd_deleteRunNRVW` | `Proof/go_etcd_io/etcd/client/v3/KvNRDeleteLinked.lean` | `pbDeleteRangeRequest` → `pbDeleteRangeRequestU` | R4 (16) |
| `client.etcd_txnMethodNRMd` | `Proof/go_etcd_io/etcd/client/v3/KvNRTxnLinked.lean` | `pbTxnRequest` → `pbTxnRequestU` | R8 (36) |
| `client.etcd_txnRunNRM` | `Proof/go_etcd_io/etcd/client/v3/KvNRTxnLinked.lean` | `pbTxnRequest` → `pbTxnRequestU` | R8 (36) |
| `client.etcd_txnRunNRV` | `Proof/go_etcd_io/etcd/client/v3/KvNRTxnLinked.lean` | `pbTxnRequest` → `pbTxnRequestU` | none |
| `client.etcd_txnRunNRVL` | `Proof/go_etcd_io/etcd/client/v3/KvNRTxnLinked.lean` | `pbTxnRequest` → `pbTxnRequestU` | R4 (16) |
| `client.etcd_compactMethodNRMd` | `Proof/go_etcd_io/etcd/client/v3/KvNRCompactLinked.lean` | `pbCompactionRequest` → `pbCompactionRequestU` | R8 (36) |
| `client.etcd_compactRunNRM` | `Proof/go_etcd_io/etcd/client/v3/KvNRCompactLinked.lean` | `pbCompactionRequest` → `pbCompactionRequestU` | R8 (36) |
| `client.etcd_compactRunNRV` | `Proof/go_etcd_io/etcd/client/v3/KvNRCompactLinked.lean` | `pbCompactionRequest` → `pbCompactionRequestU` | R4 (16) |
| `v3rpc.etcd_userAddMethodOk` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Results.lean` | `pbAuthUserAddRequest` → `pbAuthUserAddRequestU` | R9 (18) |
| `v3rpc.etcd_roleAddMethodOk` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Results.lean` | `pbAuthRoleAddRequest` → `pbAuthRoleAddRequestU` | R9 (18) |
| `v3rpc.etcd_userGrantRoleMethodOk` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Results.lean` | `pbAuthUserGrantRoleRequest` → `pbAuthUserGrantRoleRequestU` | R9 (18) |
| `v3rpc.etcd_roleGrantPermissionMethodOk` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Results.lean` | `pbAuthRoleGrantPermissionRequest` → `pbAuthRoleGrantPermissionRequestU` | R9 (18) |
| `v3rpc.etcd_authEnableMethodOk` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Results.lean` | `pbAuthEnableRequest` → `pbAuthEnableRequestU` | R9 (18) |

## 6. Group C: handler theorems whose text is unchanged but whose meaning moves

Their statement names a client-side spec (`etcd…Spec`) or registration whose received form is now `pb<X>RequestU`'s.

| Theorem | Through | Closed or example-result theorems reached |
|---|---|---|
| `client.etcdLeaseGrantHandlerOkMd` | `pbLeaseGrantRequestU` | R1 (15) |
| `client.etcdLeaseRevokeHandlerOkMd` | `pbLeaseRevokeRequestU` | R1 (15) |
| `client.etcd_compactHandlerNR` | `pbCompactionRequestU` | R8 (36) |
| `client.etcd_compactHandlerOk` | `pbCompactionRequestU` | R7 (28) |
| `client.etcd_deleteHandlerM` | `pbDeleteRangeRequestU` | R7 (28) |
| `client.etcd_deleteHandlerNR` | `pbDeleteRangeRequestU` | R8 (36) |
| `client.etcd_leaseGrantHandlerOk` | `pbLeaseGrantRequestU` | none |
| `client.etcd_leaseGrantHandlerOkG` | `pbLeaseGrantRequestU` | R2 (22) |
| `client.etcd_leaseGrantHandlerOkGR` | `pbLeaseGrantRequestU` | R2 (22) |
| `client.etcd_leaseGrantHandlerOkL` | `pbLeaseGrantRequestU` | none |
| `client.etcd_leaseRevokeHandlerOk` | `pbLeaseRevokeRequestU` | none |
| `client.etcd_leaseRevokeHandlerOk_of_revoke` | `pbLeaseRevokeRequestU` | none |
| `client.etcd_putHandlerM` | `pbPutRequestU` | R7 (28) |
| `client.etcd_putHandlerNR` | `pbPutRequestU` | R8 (36) |
| `client.etcd_txnHandlerM` | `pbTxnRequestU` | R7 (28) |
| `client.etcd_txnHandlerNR` | `pbTxnRequestU` | R8 (36) |
| `v3rpc.etcd_authEnableHandlerOk` | `pbAuthEnableRequestU` | R9 (18) |
| `v3rpc.etcd_roleAddHandlerOk` | `pbAuthRoleAddRequestU` | R9 (18) |
| `v3rpc.etcd_roleGrantPermissionHandlerOk` | `pbAuthRoleGrantPermissionRequestU` | R9 (18) |
| `v3rpc.etcd_userAddHandlerOk` | `pbAuthUserAddRequestU` | R9 (18) |
| `v3rpc.etcd_userGrantRoleHandlerOk` | `pbAuthUserGrantRoleRequestU` | R9 (18) |

## 7. Axioms

Between fdee370e0cd and 74a33ac8441 no axiom in a changed file was added or removed, and none of their own texts changed (compared by script; the `proto.MarshalIRR` core text is a definition, `coreOk`, in the other list). These axioms reach a definition changed on this branch, so their meaning may move:

| Axiom | File | Through |
|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/ImplOk.lean` | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownPermS` |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/ImplOk.lean` | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownPermS` |
| `auth.authStore.AuthInfoFromTLS.implOk` | `Proof/go_etcd_io/etcd/server/v3/auth/ImplOk.lean` | `auth.userOptsIs`, `auth.ownPermS` |
| `pbAuthEnableRequestT_reg` | `Proof/go_etcd_io/etcd/client/v3/PerTypeAuth.lean` | `pbAuthEnableRequestU` |
| `pbAuthRoleAddRequestT_reg` | `Proof/go_etcd_io/etcd/client/v3/PerTypeAuth.lean` | `pbAuthRoleAddRequestU` |
| `pbAuthRoleGrantPermissionRequestT_reg` | `Proof/go_etcd_io/etcd/client/v3/PerTypeAuth.lean` | `auth.ownPermW`, `pbAuthRoleGrantPermissionRequestU` |
| `pbAuthUserAddRequestT_reg` | `Proof/go_etcd_io/etcd/client/v3/PerTypeAuth.lean` | `auth.userOptsIs`, `pbAuthUserAddRequestU` |
| `pbAuthUserGrantRoleRequestT_reg` | `Proof/go_etcd_io/etcd/client/v3/PerTypeAuth.lean` | `pbAuthUserGrantRoleRequestU` |
| `pbCompactionRequestT_reg` | `Proof/go_etcd_io/etcd/client/v3/PerTypeKVRest.lean` | `pbCompactionRequestU` |
| `pbDeleteRangeRequestT_reg` | `Proof/go_etcd_io/etcd/client/v3/PerTypeKVRest.lean` | `pbDeleteRangeRequestU` |
| `pbLeaseGrantRequestT_reg` | `Proof/go_etcd_io/etcd/client/v3/PerTypeLease.lean` | `pbLeaseGrantRequestU` |
| `pbLeaseRevokeRequestT_reg` | `Proof/go_etcd_io/etcd/client/v3/PerTypeLease.lean` | `pbLeaseRevokeRequestU` |
| `pbPutRequestT_reg` | `Proof/go_etcd_io/etcd/client/v3/PerTypeKV.lean` | `txn.putRequestIs`, `pbPutRequestU` |
| `pbTxnRequestT_reg` | `Proof/go_etcd_io/etcd/client/v3/PerTypeTxn.lean` | `txn.putRequestIs`, `pbTxnRequestU` |
| `proto.MarshalRole.wp_proof` | `Proof/google_golang_org/protobuf/proto/MarshalRole.lean` | `auth.ownPermS` |
| `proto.MarshalUser.wp_proof` | `Proof/google_golang_org/protobuf/proto/MarshalUser.lean` | `auth.userOptsIs` |
| `proto.Size.wp_proof` | `Proof/google_golang_org/protobuf/proto/Size.lean` | `txn.putRequestIs` |
| `proto.UnmarshalUser.wp_proof` | `Proof/google_golang_org/protobuf/proto/UnmarshalUser.lean` | `auth.ownUserX` |
| `storage.NewBackendQuota.wp_proof` | `Proof/go_etcd_io/etcd/server/v3/storage/NewBackendQuota.lean` | `txn.putRequestIs` |
| `txn.WarnOfExpensiveRequest.implOk` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/txn/WarnOfExpensiveRequest.lean` | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW` |
| `txn.WarnOfFailedRequest.implOk` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/txn/WarnOfFailedRequest.lean` | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW` |
| `txnRequestStringer.String.implOk` | `Proof/go_etcd_io/etcd/api/v3/etcdserverpb/NewLoggableTxnRequest.lean` | `txn.putRequestIs` |

The definitions searched for: the 11 `pb<X>RequestU`, the five contracts, `txnReqHidden`, `irrReqOwn`, `leaseGrantReqOwn`, `leaseRevokeReqRO`, `compactReqIs`, `txn.putRequestIs`, `auth.{userOptsIs,ownPermW,ownPermS,ownUserX}`. A changed definition not in that list is not covered here.

## 8. Example `Results` theorems whose own statement reaches a changed definition

Their text is unchanged. No `TopLevelRobustness` theorem is among them.

| Theorem | Module | Through |
|---|---|---|
| `authkv_SetUp` | etcd.auth.Results | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `pbPutRequestU`, `pbAuthUserGrantRoleRequestU`, `pbAuthRoleAddRequestU`, `pbAuthEnableRequestU`, `pbAuthUserAddRequestU`, `pbAuthRoleGrantPermissionRequestU` |
| `etcd_dist.Robust.Results.I_comp_laws` | etcd.dist.crash.robust.Results | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownUserX`, `auth.ownPermS` |
| `etcd_dist.Robust.Results.etcdBootCOff_comp` | etcd.dist.crash.robust.Results | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownUserX`, `auth.ownPermS` |
| `etcd_dist.Robust.Results.I_slot_laws` | etcd.dist.crash.robust.Results | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownUserX`, `auth.ownPermS` |
| `etcd_dist.Robust.Results.etcdBootOnly_R` | etcd.dist.crash.robust.Results | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownUserX`, `auth.ownPermS` |
| `etcd_dist.Skel.Results.etcdBootCOff_realOf` | etcd.dist.crash.skel.Results | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownUserX`, `auth.ownPermS` |
| `etcd_dist.Robust.Results.etcdBootCOff_viaSlot` | etcd.dist.crash.robust.Results | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownUserX`, `auth.ownPermS` |
| `etcd_dist.Robust.Results.I_comp_lawsPK` | etcd.dist.crash.robust.Results | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownUserX`, `auth.ownPermS` |
| `etcd_dist.Robust.Results.etcdBootOnly_viaSlot` | etcd.dist.crash.robust.Results | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownUserX`, `auth.ownPermS` |
| `etcd_dist.Robust.Results.etcdBootCOff_R` | etcd.dist.crash.robust.Results | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownUserX`, `auth.ownPermS` |
| `etcd_dist.Robust.Results.I_comp_lawsPK1` | etcd.dist.crash.robust.Results | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownUserX`, `auth.ownPermS` |
| `authkv_startServer` | etcd.auth.Results | `txn.putRequestIs`, `auth.userOptsIs`, `auth.ownPermW`, `auth.ownPermS` |

## 9. The sets of closed and example-result theorems

- **R1** (15): `authlease_Main`, `etcd_dist.etcdAuthAdminBootNC_holds`, `etcd_dist.etcdAuthBootNC_holds`, `etcd_dist.etcdAuthLeaseBootNC_holds`, `etcd_dist.etcdBootNCOffAuth_holds`, `etcd_dist.etcdBootNCOff_legacy`, `etcd_dist.etcdKvBootNC_holds`, `etcd_dist.etcdMembersBootNC_none`, `etcd_dist.etcd_kv_safe_nocrash`, `etcd_dist.etcd_safe`, `etcd_dist.etcd_safe_nocrash`, `etcd_dist.kvMemberBoot`, `etcd_putget_dist.putget_safe`, `k8s_dist.k8s_robust`, `k8s_dist.k8s_safe_nocrash`
- **R2** (22): `etcd_dist.Skel.Results.etcdBootCOff_real`, `etcd_dist.Skel.Results.etcdBootCOff_realOf`, `etcd_dist.etcdAuthAdminBootNC_holds`, `etcd_dist.etcdAuthBootNC_holds`, `etcd_dist.etcdAuthLeaseBootNC_holds`, `etcd_dist.etcdBootNCOffAuth_holds`, `etcd_dist.etcdBootNCOff_legacy`, `etcd_dist.etcdKvBootNC_holds`, `etcd_dist.etcdMembersBootNC_none`, `etcd_dist.etcd_kv_safe_nocrash`, `etcd_dist.etcd_safe`, `etcd_dist.etcd_safe_nocrash`, `etcd_dist.kvMemberBoot`, `etcd_putget_dist.putget_safe`, `k8s_dist.k8s_robust`, `k8s_dist.k8s_safe_nocrash`, `leaseN_Main`, `leasecatchup_Main`, `leaseexpiry_Main`, `leasekv_Main`, `linkv3p_Main`, `linkv3p_MainWatch`
- **R3** (44): `auth3_Main`, `authN_Main`, `authkv_Main`, `authlease_Main`, `cachekv_Main`, `compactkv_Main`, `etcd_dist.Skel.Results.etcdBootCOff_real`, `etcd_dist.Skel.Results.etcdBootCOff_realOf`, `etcd_dist.etcdAuthAdminBootNC_holds`, `etcd_dist.etcdAuthBootNC_holds`, `etcd_dist.etcdAuthLeaseBootNC_holds`, `etcd_dist.etcdBootNCOffAuth_holds`, `etcd_dist.etcdBootNCOff_legacy`, `etcd_dist.etcdKvBootNC_holds`, `etcd_dist.etcdMembersBootNC_none`, `etcd_dist.etcd_kv_safe_nocrash`, `etcd_dist.etcd_safe`, `etcd_dist.etcd_safe_nocrash`, `etcd_dist.kvMemberBoot`, `etcd_putget_dist.putget_safe`, `k8s_all_Main`, `k8s_all_MainChecked`, `k8s_compactor_Main`, `k8s_compactor_MainPartition`, `k8s_dist.k8s_robust`, `k8s_dist.k8s_safe_nocrash`, `k8s_robust_single_process`, `k8s_safe_single_process`, `k8setcd3_Main`, `k8setcd3_MainCluster`, `k8setcd3_MainPartition`, `leaseN_Main`, `leasecatchup_Main`, `leaseexpiry_Main`, `leasekv_Main`, `linkv3p_Main`, `linkv3p_MainWatch`, `linkvtxn_Main`, `putget3_Main`, `putgetN_Main`, `putget_Main`, `putgetc_Main`, `txnlinfaultsN_Main`, `watchkv_Main`
- **R4** (16): `etcd_dist.Skel.Results.etcdBootCOff_real`, `etcd_dist.Skel.Results.etcdBootCOff_realOf`, `etcd_dist.etcdAuthAdminBootNC_holds`, `etcd_dist.etcdAuthBootNC_holds`, `etcd_dist.etcdAuthLeaseBootNC_holds`, `etcd_dist.etcdBootNCOffAuth_holds`, `etcd_dist.etcdBootNCOff_legacy`, `etcd_dist.etcdKvBootNC_holds`, `etcd_dist.etcdMembersBootNC_none`, `etcd_dist.etcd_kv_safe_nocrash`, `etcd_dist.etcd_safe`, `etcd_dist.etcd_safe_nocrash`, `etcd_dist.kvMemberBoot`, `etcd_putget_dist.putget_safe`, `k8s_dist.k8s_robust`, `k8s_dist.k8s_safe_nocrash`
- **R5** (6): `leaseN_Main`, `leasecatchup_Main`, `leaseexpiry_Main`, `leasekv_Main`, `linkv3p_Main`, `linkv3p_MainWatch`
- **R6** (23): `authlease_Main`, `etcd_dist.Skel.Results.etcdBootCOff_real`, `etcd_dist.Skel.Results.etcdBootCOff_realOf`, `etcd_dist.etcdAuthAdminBootNC_holds`, `etcd_dist.etcdAuthBootNC_holds`, `etcd_dist.etcdAuthLeaseBootNC_holds`, `etcd_dist.etcdBootNCOffAuth_holds`, `etcd_dist.etcdBootNCOff_legacy`, `etcd_dist.etcdKvBootNC_holds`, `etcd_dist.etcdMembersBootNC_none`, `etcd_dist.etcd_kv_safe_nocrash`, `etcd_dist.etcd_safe`, `etcd_dist.etcd_safe_nocrash`, `etcd_dist.kvMemberBoot`, `etcd_putget_dist.putget_safe`, `k8s_dist.k8s_robust`, `k8s_dist.k8s_safe_nocrash`, `leaseN_Main`, `leasecatchup_Main`, `leaseexpiry_Main`, `leasekv_Main`, `linkv3p_Main`, `linkv3p_MainWatch`
- **R7** (28): `auth3_Main`, `authN_Main`, `authkv_Main`, `authlease_Main`, `etcd_dist.etcdAuthAdminBootNC_holds`, `etcd_dist.etcdAuthBootNC_holds`, `etcd_dist.etcdAuthLeaseBootNC_holds`, `etcd_dist.etcdBootNCOffAuth_holds`, `etcd_dist.etcdBootNCOff_legacy`, `etcd_dist.etcdKvBootNC_holds`, `etcd_dist.etcdMembersBootNC_none`, `etcd_dist.etcd_kv_safe_nocrash`, `etcd_dist.etcd_safe`, `etcd_dist.etcd_safe_nocrash`, `etcd_dist.kvMemberBoot`, `etcd_putget_dist.putget_safe`, `k8s_dist.k8s_robust`, `k8s_dist.k8s_safe_nocrash`, `leaseN_Main`, `leasecatchup_Main`, `leaseexpiry_Main`, `leasekv_Main`, `linkv3p_Main`, `linkv3p_MainWatch`, `putget3_Main`, `putgetN_Main`, `putget_Main`, `putgetc_Main`
- **R8** (36): `cachekv_Main`, `compactkv_Main`, `etcd_dist.Skel.Results.etcdBootCOff_real`, `etcd_dist.Skel.Results.etcdBootCOff_realOf`, `etcd_dist.etcdAuthAdminBootNC_holds`, `etcd_dist.etcdAuthBootNC_holds`, `etcd_dist.etcdAuthLeaseBootNC_holds`, `etcd_dist.etcdBootNCOffAuth_holds`, `etcd_dist.etcdBootNCOff_legacy`, `etcd_dist.etcdKvBootNC_holds`, `etcd_dist.etcdMembersBootNC_none`, `etcd_dist.etcd_kv_safe_nocrash`, `etcd_dist.etcd_safe`, `etcd_dist.etcd_safe_nocrash`, `etcd_dist.kvMemberBoot`, `etcd_putget_dist.putget_safe`, `k8s_all_Main`, `k8s_all_MainChecked`, `k8s_compactor_Main`, `k8s_compactor_MainPartition`, `k8s_dist.k8s_robust`, `k8s_dist.k8s_safe_nocrash`, `k8s_robust_single_process`, `k8s_safe_single_process`, `k8setcd3_Main`, `k8setcd3_MainCluster`, `k8setcd3_MainPartition`, `leaseN_Main`, `leasecatchup_Main`, `leaseexpiry_Main`, `leasekv_Main`, `linkv3p_Main`, `linkv3p_MainWatch`, `linkvtxn_Main`, `txnlinfaultsN_Main`, `watchkv_Main`
- **R9** (18): `auth3_Main`, `authN_Main`, `authkv_Main`, `authlease_Main`, `etcd_dist.etcdAuthAdminBootNC_holds`, `etcd_dist.etcdAuthBootNC_holds`, `etcd_dist.etcdAuthLeaseBootNC_holds`, `etcd_dist.etcdBootNCOffAuth_holds`, `etcd_dist.etcdBootNCOff_legacy`, `etcd_dist.etcdKvBootNC_holds`, `etcd_dist.etcdMembersBootNC_none`, `etcd_dist.etcd_kv_safe_nocrash`, `etcd_dist.etcd_safe`, `etcd_dist.etcd_safe_nocrash`, `etcd_dist.kvMemberBoot`, `etcd_putget_dist.putget_safe`, `k8s_dist.k8s_robust`, `k8s_dist.k8s_safe_nocrash`
- **R10** (14): `etcd_dist.etcdAuthAdminBootNC_holds`, `etcd_dist.etcdAuthBootNC_holds`, `etcd_dist.etcdAuthLeaseBootNC_holds`, `etcd_dist.etcdBootNCOffAuth_holds`, `etcd_dist.etcdBootNCOff_legacy`, `etcd_dist.etcdKvBootNC_holds`, `etcd_dist.etcdMembersBootNC_none`, `etcd_dist.etcd_kv_safe_nocrash`, `etcd_dist.etcd_safe`, `etcd_dist.etcd_safe_nocrash`, `etcd_dist.kvMemberBoot`, `etcd_putget_dist.putget_safe`, `k8s_dist.k8s_robust`, `k8s_dist.k8s_safe_nocrash`

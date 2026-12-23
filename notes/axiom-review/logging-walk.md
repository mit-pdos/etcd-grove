# The request-logging proof: what changes in the linked theorems (2026-12-23)

Branch `p2-as-logging/2026-12-23` proves `v3rpc.logUnaryRequestStats`, `logGenericRequestStats` and `logExpensiveRequestStats` (119 Go
lines) over their bodies, in place of the axiom `v3rpc.logUnaryRequestStats.implOk`. The body reads the request and the response after
the handler has returned, so the contracts of the server's interceptors and handlers now say what it may read. Author's walk, not an
independent review. The trusted text is in `log-unary-stringers.md`.

## What the contracts now say

- **Request** (`v3rpc.learnerReqOk`): new, a `Range`, `Put`, `DeleteRange` or `Txn` request is frozen and has well-formed unknown fields
  (`kvReqLogOk`). Any other request: as before.
- **Response** (`srvOutOk` = the old `srvErrOk` and `srvRespShow`), exactly: the response is nil, or an interface whose value is a pointer,
  whatever its type; and if its type is `*RangeResponse`, `*PutResponse`, `*DeleteRangeResponse` or `*TxnResponse`, that pointer is null or
  the message is frozen (`*RespRoC`).
  - The first part is new for every type. A handler that meets the old contract (`grpcHandler*`) returns a typed pointer, so it holds of it:
    `srvOutOk_other`, proved. It asks something new only of someone who calls an interceptor directly with a handler function of their own.
- `srvInterceptorOk` and `srvInterceptorNR` are shared by the three unary interceptors. So the promise narrows for all three: log (request
  and response), permission (request and response: it was already for `learnerReqOk` requests), prometheus (response only).

## Method

1. Every constant of the two builds compared (the branch at 5b00df1e678, and `p2-as-rangestr/2026-12-23`, whose content is on lean since
   f63f25d0f8c): 31 definitions of ours changed (`logging-walk/changed.txt`; besides them two generated package-initializer instances of `SpecPlan/`, not counted; old and new text: `logging-walk/definitions.diff.txt`; those
   absent from the diff changed only through another one).
2. The theorems whose statements reach one: 220, of which 182 in linking modules and 38 in the `Link.lean` files (`targets.txt`).
   Of 139 robustness theorems none is among them; 29 change only through the translated program, which now has the real logging code.
3. `logging-walk/OldNew.lean.txt`: for each of the 220, Lean derives **the old statement from the new theorem**. The old statement and the
   old definitions' bodies are read from the old build's compiled files, not retyped. What it derives is added through the kernel. What it
   cannot, it prints as a LEAF: the entailment that is missing. Only the translated packages are the new build's on both sides.
   A LEAF shows where the derivation stops, it is not a proof that none exists; each was read.
4. `logging-walk/Uses.lean.txt`: every theorem whose statement or proof mentions one that was not derived (`uses.txt`).

To rerun: copy both files into a worktree built at the branch, then
`OLDNEW_ROOT=<old worktree>/.lake/build/lib/lean OLDNEW_CHANGED=changed.txt OLDNEW_TARGETS=targets.txt lake env lean OldNew.lean`
(`OLDNEW_NONKV=1` for `out-nonkv.txt`), and `lake env lean --run Uses.lean .lake/build/lib/lean <names>`.

## Result

| | theorems | exported (no use in the repository) |
|---|---|---|
| old statement derived | 140 | |
| new theorem (`client.rangeReq_learnerOk`) | 1 | |
| A. conclusion promises less | 10 | 1: `v3rpc.client_port_mediated` |
| B. takes a handler, any response type | 45 | 3: `etcd_dist_client.etcdserverpb.wp__Maintenance_{Downgrade,MoveLeader,Status}_Handler` |
| C. takes a handler, KV response | 8 | 0 |
| D. other premises | 16 | 1: `etcd_dist.Serve_dist.specOff_of_kvNR` |

"Exported" here is measured: no theorem in the repository uses it.

**For Upamanyu:** the two `CorruptionCheck` theorems in A have a user, but they were put to Upamanyu with `client_port_mediated`, so all three stay on the list.
`specOff_of_kvNR` is the only other exported one whose premise asks for more; that premise is proved in the repository (D).
**No exported theorem has a premise that nobody in the repository supplies.** B's three are derivable for their real response types.

### A. Conclusions that promise less (10)

What they promise less is the narrower interceptor contract above. Nobody uses the lost part: every user below still proves its own statement.
`client_port_mediated`, `wp_Server_maintenance`, `wp_Server`, `wp_Server_withMaintenance` and `wp_newLogUnaryInterceptor` also gain `[HasExt netExt]` (the logger prints the peer's address).

| theorem | used by |
|---|---|
| `CorruptionCheck.wp_ServeAt_maintenance` | `etcd_dist.Serve_dist.wp_Serve_maintenance` |
| `CorruptionCheck.wp_Server_maintenance` | `CorruptionCheck.wp_ServeAt_maintenance` |
| `etcd_dist.Serve_dist.servesOff_registered` | `etcd_dist.Serve_dist.servesOff_maintenance`, `etcd_dist.Serve_dist.servesOff_with` |
| `etcdstart.wp_Serve` | `etcd_auth.wp_Run`, `etcd_auth3.wp_run`, `etcd_authN.wp_run`, `etcd_authlease.wp_run`, `etcd_cache.wp_Main`, `etcd_compacted.wp_Main` and 14 more |
| `v3rpc.client_port_mediated` | **none** |
| `v3rpc.grpc_prometheus.ServerMetrics.wp_UnaryServerInterceptor` | `v3rpc.wp_Server_withMaintenance` |
| `v3rpc.wp_Server` | `cluster3.wp_StartMember`, `etcd_dist.Serve_dist.specAtOffActive_holds`, `etcd_dist.Serve_dist.specAtOn_live`, `etcd_dist.Serve_dist.specCanonOffNone_of_kvNR`, `etcd_dist.Serve_dist.specOffNP_holds`, `etcd_dist.Serve_dist.specOffN_of_kvNR` and 4 more |
| `v3rpc.wp_Server_withMaintenance` | `CorruptionCheck.wp_Server_maintenance`, `v3rpc.wp_Server` |
| `v3rpc.wp_newLogUnaryInterceptor` | `v3rpc.wp_Server_withMaintenance` |
| `v3rpc.wp_newUnaryInterceptor` | `v3rpc.wp_Server_withMaintenance` |

Who meets the narrower contract's conditions when the interceptors run:
- the request: grpc's decoder. **Reviewed axioms**: `grpc.Server.Serve.wp_proof` with the four KV request registrations (`pb*Request*_reg`);
- the response: **proved**, by etcd's own handlers (`client.etcd_{put,range,delete,txn}Handler{M,NR}`, all among the 140);
- nil or a pointer: **proved** (`srvOutOk_other`, `srvOutOk_nil`).

### B. Any response type (45)

They take a handler that meets the new contract and most give one back. The only missing step is `srvErrOk ⊢ srvOutOk` at an
unknown response type. **For every response type that is not one of the four KV ones, the old statement follows: 45 of 45**
(`out-nonkv.txt`, the old statement with `¬ kvRespTy Rep.ty`). So the contract already reads as "nil or frozen only when `kvRespTy`", and only the
KV instances are narrower. Those are used by the KV service's proofs alone, which supply the response by proof.

| theorem | used by |
|---|---|
| `etcd_dist_client.etcdserverpb.wp__Maintenance_Downgrade_Handler` | **none** |
| `etcd_dist_client.etcdserverpb.wp__Maintenance_MoveLeader_Handler` | **none** |
| `etcd_dist_client.etcdserverpb.wp__Maintenance_Status_Handler` | **none** |
| `v3rpc.etcdserverpb.wp__Auth_AuthDisable_Handler` | `v3rpc.etcd_authDisableMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_AuthEnable_Handler` | `v3rpc.etcd_authEnableMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_AuthStatus_Handler` | `v3rpc.etcd_authStatusMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_Authenticate_Handler` | `client.etcd_authenticateMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_RoleAdd_Handler` | `v3rpc.etcd_roleAddMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_RoleDelete_Handler` | `v3rpc.etcd_roleDeleteMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_RoleGet_Handler` | `v3rpc.etcd_roleGetMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_RoleGrantPermission_Handler` | `v3rpc.etcd_roleGrantPermissionMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_RoleList_Handler` | `v3rpc.etcd_roleListMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_RoleRevokePermission_Handler` | `v3rpc.etcd_roleRevokePermissionMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_UserAdd_Handler` | `v3rpc.etcd_userAddMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_UserChangePassword_Handler` | `v3rpc.etcd_userChangePasswordMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_UserDelete_Handler` | `v3rpc.etcd_userDeleteMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_UserGet_Handler` | `v3rpc.etcd_userGetMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_UserGrantRole_Handler` | `v3rpc.etcd_userGrantRoleMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_UserList_Handler` | `v3rpc.etcd_userListMethodOk` |
| `v3rpc.etcdserverpb.wp__Auth_UserRevokeRole_Handler` | `v3rpc.etcd_userRevokeRoleMethodOk` |
| `v3rpc.etcdserverpb.wp__KV_Compact_Handler` | `client.etcd_compactMethodOk` |
| `v3rpc.etcdserverpb.wp__KV_DeleteRange_Handler` | `client.etcd_deleteMethodMd` |
| `v3rpc.etcdserverpb.wp__KV_Put_Handler` | `client.etcd_putMethodMd` |
| `v3rpc.etcdserverpb.wp__KV_Range_Handler` | `client.etcd_rangeMethodMd` |
| `v3rpc.etcdserverpb.wp__KV_Txn_Handler` | `client.etcd_txnMethodMd` |
| `v3rpc.etcdserverpb.wp__Lease_LeaseGrant_Handler` | `client.etcd_leaseGrantMethodOk`, `client.etcd_leaseGrantMethodOkMd` |
| `v3rpc.etcdserverpb.wp__Lease_LeaseLeases_Handler` | `client.etcd_leaseLeasesMethodOkMd` |
| `v3rpc.etcdserverpb.wp__Lease_LeaseRevoke_Handler` | `client.etcd_leaseRevokeMethodOkMd` |
| `v3rpc.etcdserverpb.wp__Lease_LeaseTimeToLive_Handler` | `client.etcd_leaseTTLMethodOkMd` |

| theorem | used by |
|---|---|
| `client.etcd_quotaHandlerNR_lent` | `client.etcd_deleteRunNRM`, `client.etcd_putRunNRM`, `client.etcd_rangeRunNRM`, `client.etcd_txnRunNRM` |
| `client.etcd_quotaHandlerOwn_lent` | `client.etcd_leaseMethodsOk` |
| `client.etcd_quotaHandlerOwn_lent0` | `client.etcd_leaseGrantLiveMethodsOkAt`, `client.etcd_leaseGrantMethodsOkAt` |
| `client.etcd_quotaHandlerPlain_lent` | `client.etcd_leaseMethodsOk`, `client.etcd_leaseRevokeRun` |
| `client.etcd_quotaHandler_lent` | `client.etcd_kvRunOksM`, `client.etcd_leaseRunOks_on` |
| `client.quotaKV_promotedHandlerNRMd` | `client.etcd_deleteRunNRM`, `client.etcd_rangeRunNRM` |
| `client.quotaKV_promotedHandlerOwnNRMd` | `client.etcd_compactRunNRM` |
| `client.quotaKV_putHandlerNRMd` | `client.etcd_putRunNRM` |
| `client.quotaKV_txnHandlerNRMd` | `client.etcd_txnRunNRM` |
| `client.v3rpc.quotaKVServer.Put.wp_proofNR` | `client.quotaKV_putHandlerNRMd` |
| `client.v3rpc.quotaKVServer.Txn.wp_proofNR` | `client.quotaKV_txnHandlerNRMd` |
| `v3rpc.grpcHandlerOwnOkMd_frame` | `client.etcd_kv_auth_served_on`, `client.etcd_leaseRunOks_on`, `etcd_dist.authAdminRuns_of_conv`, `v3rpc.etcd_auth_served` |
| `v3rpc.grpcHandlerOwnOkMd_spec_mono` | `client.etcd_authenticateHandlerOkMd`, `etcd_dist.Serve_dist.authnPos_law_holds` |
| `v3rpc.quotaKVServer.wp_Put` | `client.etcd_kvRunOksM` |
| `v3rpc.quotaKVServer.wp_Txn` | `client.etcd_kvRunOksM` |
| `v3rpc.quotaLeaseServer.wp_LeaseGrant` | `client.etcd_leaseGrantLiveMethodsOkAt`, `client.etcd_leaseGrantMethodsOkAt`, `client.etcd_leaseMethodsOk`, `client.etcd_leaseRunOks_on` |

### C. KV response (8)

They take one of etcd's KV handlers. Supplied by **proof**: each has one user, which applies it to `client.etcd_*Handler{M,NR}` and is among the 140.

| theorem | used by |
|---|---|
| `client.etcd_deleteMethodMd` | `client.etcd_kvRunOksM` |
| `client.etcd_deleteMethodNRMd` | `client.etcd_deleteRunNRM` |
| `client.etcd_putMethodMd` | `client.etcd_kvRunOksM` |
| `client.etcd_putMethodNRMd` | `client.etcd_putRunNRM` |
| `client.etcd_rangeMethodMd` | `client.etcd_kvRunOksM` |
| `client.etcd_rangeMethodNRMd` | `client.etcd_rangeRunNRM` |
| `client.etcd_txnMethodMd` | `client.etcd_kvRunOksM` |
| `client.etcd_txnMethodNRMd` | `client.etcd_txnRunNRM` |

### D. Other premises (16)

- `Serve_dist.*` (8): take as a hypothesis a law about serving with the interceptors (`Serve_dist.kvNR.law`, `ServesLeaseAt`). The law now assumes the narrower
  promises, so it is a stronger premise. Both laws are **proved** (`Serve_dist.kvNRim_law_of`; `ServesLeaseAt` in `LeaseServeAtLinked`, `MaintServeMemberLinked`).
- `CorruptionCheck.{alarm,defrag,moveLeader}Run_of_handler` (3): take a generated wrapper's spec as a hypothesis; **proved** in B.
- `client.{put,delete,txn}Req_learnerOk` (3): now need the decoded request (`recv`). **Reviewed axioms**: the KV request registrations (coordinator-E, #102 7971790982).
- `v3rpc.wp_logUnaryRequestStats`: the retired axiom's statement, with the request, the response and the net and clock instances its body needs. Its one user,
  `newLogUnaryInterceptor`, supplies them from the contract. `v3rpc.wp_isRPCSupportedForLearner`: `learnerReqOk` says more; same supply.

| theorem | used by |
|---|---|
| `CorruptionCheck.alarmRun_of_handler` | `CorruptionCheck.alarm_served_at` |
| `CorruptionCheck.defragRun_of_handler` | `CorruptionCheck.defrag_served_at` |
| `CorruptionCheck.moveLeaderRun_of_handler` | `CorruptionCheck.moveLeader_served_at` |
| `client.deleteReq_learnerOk` | `client.etcd_deleteMethodMd`, `client.etcd_deleteMethodNRMd` |
| `client.putReq_learnerOk` | `client.etcd_putMethodMd`, `client.etcd_putMethodNRMd` |
| `client.txnReq_learnerOk` | `client.etcd_txnMethodMd`, `client.etcd_txnMethodNRMd` |
| `etcd_dist.Serve_dist.servesOff_law_holds` | `etcd_dist.Serve_dist.specCanonOffNone_of_kvNR`, `etcd_dist.Serve_dist.specOffN_of_kvNR`, `etcd_dist.Serve_dist.specOff_of_kvNR` |
| `etcd_dist.Serve_dist.servesOff_law_holdsP` | `etcd_dist.Serve_dist.specOffNP_holds` |
| `etcd_dist.Serve_dist.servesOff_maintenance` | `etcd_dist.Serve_dist.wp_Serve_maintenance` |
| `etcd_dist.Serve_dist.servesOff_with` | `etcd_dist.Serve_dist.servesOff_law_holds`, `etcd_dist.Serve_dist.servesOff_law_holdsP`, `etcd_dist.Serve_dist.specAtOffActive_holds` |
| `etcd_dist.Serve_dist.specCanonOffNone_of_kvNR` | `etcd_dist.Serve_dist.specCanonOffNone_holds`, `etcd_dist.Skel.Stage1.hServe`, `etcd_dist.clusterStartDCC_none` |
| `etcd_dist.Serve_dist.specOffN_of_kvNR` | `etcd_dist.Serve_dist.specOffN_holds` |
| `etcd_dist.Serve_dist.specOff_of_kvNR` | **none** |
| `etcd_dist.Serve_dist.wp_Serve_maintenance` | `etcd_dist.Serve_dist.specAtMember_maint` |
| `v3rpc.wp_isRPCSupportedForLearner` | `v3rpc.wp_newUnaryInterceptor` |
| `v3rpc.wp_logUnaryRequestStats` | `v3rpc.wp_newLogUnaryInterceptor` |

## Would keeping the old statements beside the new ones help?

- **A:** not for the log interceptor, whose old promise rests on the retired axiom and is not provable of the body: it reads a response
  the old promise says nothing about. The permission and prometheus interceptors do not read these, so their old
  promises could stay, with a second pair of definitions (the old `srvInterceptorOk` and `srvInterceptorNR`), the old `learnerReqOk`, and conversions where the
  three are chained. That would drop 2 of the 10 (`wp_newUnaryInterceptor`, `wp_UnaryServerInterceptor`) and narrow the others' change to the log
  interceptor. No theorem would use it.
- **B:** nothing to gain for non-KV responses, which follow already. For KV ones it takes the seven old handler definitions and a second proof of each lemma,
  and the result could not be run behind the log interceptor.
- **C, D:** no: they run behind the log interceptor.

Recommendation: keep only the new statements.

## Coordinator-E's ruling (2026-12-23, #102 8006871809)

- **Groups A to D pass the producer test**, except the three theorems below. A: `servesOff_registered` and the six links are linked, not
  exported; what is new is supplied by etcd's proved handlers and by grpc's decoder through reviewed axioms (the supplied case of
  7971790982). B, C: supplied by proof. D: supplied by proof or by the reviewed decoder axioms; E accepts the reading of the four rows
  where the derivation stopped.
- **Upamanyu's question** stays at `v3rpc.client_port_mediated`, `CorruptionCheck.wp_Server_maintenance` and
  `CorruptionCheck.wp_ServeAt_maintenance`; not answered yet.
- Still open besides that: E's OK on the trust-base rows, recounted over lean 83ed618cb90 (`logging-walk/rows-83ed618.md`).

## The gRPC proxy's handlers (merge of lean 83ed618cb90, 2026-12-23)

lean's proxy proofs (codex-1's, `Proof/go_etcd_io/etcd/server/v3/proxy/grpcproxy/`) came after the walk above. They prove
`grpcHandlerOkMd` for the proxy's KV methods, so they owe the response condition too (`srvOutOk`).
- **Range, Txn, Compact**: statements unchanged. The methods return `null` with an error, so the condition follows
  (`srvOut_kv4`; Compact's response is none of the four KV types, `srvOut_other4`).
- **Put, DeleteRange**: these return what the client's `Do` returned, on an error too. `writeServiceCalls` (so
  `putServiceCalls`, `deleteRangeServiceCalls`) and `writeReply` now ask the outgoing call for `srvOutOk` in place of
  `srvErrOk`. Supplied by proof: `forwardPut` and `forwardDeleteRange` get it from the client's `Do`, whose response is
  `null` on an error and frozen on success.

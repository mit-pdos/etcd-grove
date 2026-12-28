# The request premises that change with `proto.MarshalIRR` (#91): every changed statement

> Since 2026-12-23 (`p2-marshalb`, [marshalirr-size](../marshalirr-size/README.md)) `pbUfValid` and `pbHiddenOk` are gone: `putReqMarshalOk` and `delRangeReqMarshalOk`
> replace them, with the size bound. This file and `Directions.lean` record the landing before.

> Copy for the repository of a file given to coordinator-E on 2026-12-23. **The fingerprints are from before the lean merge**
> (commit 0098be12131); the final ones are in "Final fingerprints" below.

2026-12-23. Branch `p2-marshalirr/2026-12-23` at 0098be12131, p2-protosize merged in (old texts: 6620c42b29f). The full build is
green there. Texts are provisional until E rules.
Direction proofs, built on the VM at fc35c910fab, axioms `propext`, `Classical.choice`, `Quot.sound` only:
`notes/axiom-review/marshalirr-request/Directions.lean` (23 theorems `<x>_dir`) and `MixedDirection.lean` (`irrRoC_dir`, `irrRoC_nil_dir`).
The walk (section 8) is of 0098be12131. The fingerprints in section 9 are not final: final values after the lean merge.

## Decision

coordinator-E approved, on 2026-12-23 (#91 7988607820): the changed premise texts of sections 1 to 5; the kinds of change in the 20 rows of
section 9; and landing with the 2^48 gap open in `MarshalIRR`, `MarshalUser` and `MarshalRole`, as recorded in
[the audit table](../translated-bodies.md), to be closed when `MarshalIRR`'s axiom retires. None of the 271 theorems needs Upamanyu. It
approved the final fingerprints of the 20 rows, below, in #91 7989426334.

**Left for the landing that closes the gap:** the docstrings of `proto.MarshalUser.spec` and `proto.MarshalRole.spec` do not mention it.
`MarshalUser`'s says that no run at such a size gives a wrong result, since the allocation never fails; `MarshalRole`'s says memory bounds each
permission. Both are to be corrected there, with the size premise.

## Final fingerprints

Trust report of the full build of 09e999a97a4, which has
p2-protosize's ce566f221b5 and so lean's trim (29189857d4f). p2-protosize's b76b8e03a9b, merged after it, adds two proof files,
notes and baselines, and no axiom row.

**Against p2-protosize's committed baseline (b76b8e03a9b) exactly these 20 rows differ, and no row is added or removed.** 14 have the value E
saw. Six moved since.

| Axiom | E saw | p2-protosize | lean (29189857d4f) | Final | Moved since E saw it |
|---|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 15861160126710147075 | 14714033364426389512 | 10038684141497388991 | 13516589162779065155 | yes: `etcdserverpb.Assumptions`, `membershipBackend.TypeAssumptions` |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 653753589921691831 | 15927020608604521628 | 3820192826586976447 | 1674259393612216823 | yes: `etcdserverpb.Assumptions`, `membershipBackend.TypeAssumptions` |
| `auth.authStore.AuthInfoFromTLS.implOk` | 13208392306634070065 | 17387164065731506187 | 17387164065731506187 | 11867142464502402268 | yes: `etcdserverpb.Assumptions` |
| `pbAuthEnableRequestT_reg` | 17855438363279797062 | 18072858685710694539 | 18072858685710694539 | 17855438363279797062 | no |
| `pbAuthRoleAddRequestT_reg` | 844471100889004432 | 8520900907821040180 | 8520900907821040180 | 844471100889004432 | no |
| `pbAuthRoleGrantPermissionRequestT_reg` | 16444658820981134030 | 17602082544169584989 | 17602082544169584989 | 16444658820981134030 | no |
| `pbAuthUserAddRequestT_reg` | 11814629043610490065 | 18028890361676713809 | 18028890361676713809 | 11814629043610490065 | no |
| `pbAuthUserGrantRoleRequestT_reg` | 824976773579694289 | 7890139918857983917 | 7890139918857983917 | 824976773579694289 | no |
| `pbCompactionRequestT_reg` | 7532001339126255811 | 12510154846888686234 | 12510154846888686234 | 7532001339126255811 | no |
| `pbDeleteRangeRequestT_reg` | 17838183636263241550 | 10836479560183946450 | 10836479560183946450 | 17838183636263241550 | no |
| `pbLeaseGrantRequestT_reg` | 12133910524582769217 | 11504986262412392970 | 11504986262412392970 | 12133910524582769217 | no |
| `pbLeaseRevokeRequestT_reg` | 10100015883366845819 | 624920990870723410 | 624920990870723410 | 10100015883366845819 | no |
| `pbPutRequestT_reg` | 1585971696848373244 | 8031648355973013154 | 3317330525982002370 | 1585971696848373244 | no |
| `pbTxnRequestT_reg` | 9580310958223095987 | 1541048635875906793 | 16180692148616848045 | 11291060553934770918 | yes: `etcdserverpb.Assumptions` |
| `proto.MarshalIRR.coreOk` | 159032482727278786 | 12876326179259059002 | 779946993762412696 | 159032482727278786 | no |
| `proto.MarshalRole.wp_proof` | 7970636429014190863 | 2734048482369735691 | 2734048482369735691 | 7970636429014190863 | no |
| `proto.MarshalUser.wp_proof` | 14439187906636291974 | 2558840232638244478 | 2558840232638244478 | 14439187906636291974 | no |
| `proto.UnmarshalUser.wp_proof` | 2208847117055368097 | 7841462715864514622 | 7841462715864514622 | 2208847117055368097 | no |
| `txn.WarnOfExpensiveRequest.implOk` | 16174415021228447074 | 8506122059270265116 | 18027748093319399879 | 7309335594205144926 | yes: `etcdserverpb.Assumptions`, `membershipBackend.TypeAssumptions` |
| `txn.WarnOfFailedRequest.implOk` | 14956247751548208408 | 14454630711660692490 | 10818741210844933117 | 5360700560302851508 | yes: `etcdserverpb.Assumptions`, `membershipBackend.TypeAssumptions` |

**What moved the six.** Only code Goose generated, under `Code/`, that came with lean: two classes each gained a field, and the new function
bodies behind the fields are now reached.
- `etcdserverpb.Assumptions` (`Code/go_etcd_io/etcd/api/v3/etcdserverpb.lean`): the field for `_Maintenance_Snapshot_Handler`, with its body and, for
  `pbTxnRequestT_reg`, its name constant (handler102);
- `membershipBackend.TypeAssumptions` (`Code/go_etcd_io/etcd/server/v3/storage/schema.lean`): the field for `TrimMembershipFromBackend`, with its body (trim).

No definition of ours, and none under `Proof/`, `Spec/` or `TrustedCode/`, moved any of them since E saw them.

**Against lean, once both branches are in: 22 rows differ and one is gone.** The 20 above; two that are p2-protosize's alone, at the values
approved in #91 7988735202; and `proto.Size.wp_proof`, removed.

| Axiom | lean | Final, the same as p2-protosize |
|---|---|---|
| `storage.NewBackendQuota.wp_proof` | 5410731506203989459 | 11023445869025116966 |
| `txnRequestStringer.String.implOk` | 16588611557403378643 | 282561233162581339 |

**The list still stands.** None of the 124 files that hold its definitions and theorems changed since 0098be12131.

**How checked.** The first column is the saved trust report of 0098be12131, compared definition by definition with the final one. Section 9 says that
the definitions that changed are all hand-written ones; the script behind that sentence could not tell files apart, so each was looked up:
`Buckets.lean`, the `PerType*` files and `MarshalIRRCore.lean`, all under `Proof/`. The sentence is right.

## Summary

- **Change:** `MarshalIRR.coreOk` was false in three ways. Two are fixed by asking for the codec's frozen request; the third, encodings of 2^48 bytes or more, stays open until landing B. The 11 gRPC registrations now give such a request, and etcd's request premises ask for it.
- **271 exported theorems say something different:** 83 through a changed spec, contract, law or registration (A), 170 only through five shared predicates (B), 18 by their own text alone. Of them, 133 were approved with p2-protosize: 11 are unchanged since, 122 reach more now; 138 are new to E (`approved-or-new.md`).
- **22 axioms** are reached: the 11 registrations, `MarshalIRR.coreOk`, `MarshalUser`, `MarshalRole`, `UnmarshalUser` and 7 others (sections 8, 9).
- **`TopLevelRobustness`, `TopLevelDefs`: 0.** **`Adequacy*`: 1**, `etcd_putgetk_dist.member_bootK`, its text unchanged: it takes `StartMember_dist.spec` → `etcdstart.memberBoot` → `lease.runCfg` → `revokeExpiredLeases.spec` → the server's invariant → `auth.userOptsIs`, `ownPermW`, `ownPermS`.
- **E is asked to rule on:** the premise texts (sections 1 to 5), the changed axiom rows (section 9), and landing A with the 2^48 case still open.
- **Assumed, not proved:** what gRPC's receive side gives (the registrations) and what the decoder leaves of a stored user (`UnmarshalUser`) or role (`UnmarshalRole`, unchanged).
- **By reading only:** the signs of the client port table theorems; for `userOptsIs`, `ownPermW` and `ownPermS`, that neither form gives the other; which callers supply group B's requests; that etcd marshals only users and roles bounded by memory.

## 1. What every new premise adds

A request handed to `proto.Marshal` is now the codec's message. Against the old premises that adds two facts:

- (H) the hidden cells `state` and `sizeCache` of every message in it are in protobuf's invariant (`pbCacheInv`), or owned
  where the caller owns the request. `Marshal` writes them; the old premises said nothing of them.
- (U) every message's unknown fields are as the decoder leaves them (`ufWire`): no known field number at a wire type the
  decoder accepts for that field.

Suppliers. A request gRPC received: the 11 registration models at `pb<Type>RequestU` give both. A request Go code builds as
a literal: fresh cells and no unknown fields, by `irrReqOwn_lit`, `etcd_restart1.putRequestIs_alloc`, `compactReqIs_of_nil`.

## 2. Exported by the server's `Results`, changed

| Statement (theorem) | Old premise on the request | New premise | Asks more | Accepts more |
|---|---|---|---|---|
| `EtcdServer.Put.spec` (`put_applied`) | `txn.putRequestIsU r op` | the same `∗ pbUfValid PutRequest putReqSchema r` | (U). (H) came with `putRequestIs` itself, p2-protosize's landing | nothing: `put_dir` |
| `EtcdServer.DeleteRange.spec` (`deleteRange_applied`) | `txn.deleteRangeRequestIsU r op` | the same `∗ pbHiddenOk DeleteRangeRequest delRangeReqSchema r` | (H), (U) | nothing: `delete_dir` |
| `EtcdServer.raftRequest.spec` (`server_raft_request`) | `irrNoHdrIs p rq ∗ (∃ h0, p.Header ↦ h0)` | `irrReqOwn p rq` | (H), (U), the struct owned instead of read-only, `irrRepr` | an empty non-nil range end: section 4 |
| `EtcdServer.processInternalRaftRequestOnce.spec` (`request_handoff`) | as `raftRequest` | as `raftRequest` | as `raftRequest` | as `raftRequest` |
| `EtcdServer.<M>.specOn`, 11 methods (`server_*_on`): AuthEnable, UserAdd, RoleAdd, UserGrantRole, RoleGrantPermission, AuthDisable, UserDelete, UserRevokeRole, RoleRevokePermission, RoleDelete, UserChangePassword | section 3's row for `<M>` | section 3's row for `<M>` | (H), (U) | nothing: `<M>`'s `_dir` |

## 3. The other `EtcdServer` methods

Of these only `UserAdd.spec` is exported by the server's `Results` (`server_user_add_sure`); 21 of the changed methods (`Put` and `DeleteRange` included) are rows of
v3rpc's method table (section 8).

Each row's direction theorem proves new ⊢ old (for an owned request, new ⊢ |==> old), so nothing more is accepted.
`XRoC r c` is the codec's frozen message, `XOwnC r c` its owned one; `c` is existential.

| `EtcdServer` method | Old | New | Proof |
|---|---|---|---|
| Txn | `txn.txnRequestIsU r t` | `txnReqFrozen r t` = the old `∗ ∃ c, txnReqRoC r c ∗ ⌜txnCOk c t⌝` | `txn_dir` |
| LeaseGrant | `r ≠ null`, `TTL ↦□ ttl`, `ID ↦ id`, unknown bytes read-only | `leaseGrantReqOwnC r c`, `c.ttl = ttl ∧ c.id = id` | `leaseGrant_dir` |
| LeaseRevoke | `r ≠ null`, `ID ↦□ id`, unknown bytes read-only | `leaseRevokeReqRoC r c`, `c.id = id` | `leaseRevoke_dir` |
| Compact | `∃ v, p ↦ v`, `Revision = r`, not physical, unknown bytes at a fraction | `compactReqOwnC p c`, `c.revision = r`, `c.physical = false` | `compact_dir` |
| AuthEnable, AuthDisable, AuthStatus, UserList, RoleList | `r ≠ null`, `ufRoIs r` | `XRoC r c` | `authEnable_dir`, `authDisable_dir`, `authStatus_dir`, `authUserList_dir`, `authRoleList_dir` |
| UserGet, UserDelete, RoleAdd, RoleGet, RoleDelete, UserGrantRole, UserRevokeRole, RoleRevokePermission | `apply.<x>Is r <fields>`, `ufRoIs r` | `XRoC r c`, the same fields of `c` | `authUserGet_dir`, `authUserDelete_dir`, `authRoleAdd_dir`, `authRoleGet_dir`, `authRoleDelete_dir`, `authUserGrantRole_dir`, `authUserRevokeRole_dir`, `authRoleRevokePermission_dir` |
| RoleGrantPermission | `apply.authRoleGrantPermissionIs r (name, w)`, `ufRoIs r` | `authRoleGrantPermissionReqRoC r c`, `c.name = name`, `c.perm.map permOfC = w`, the permission's key shorter than 2^63-1 (the old predicate had this bound inside) | `grantPerm_dir` |
| Alarm | `apply.alarmRequestIs r am`, `ufRoIs r` | `alarmReqRoC r c`, the three fields | `alarm_dir` |
| UserAdd | `r ≠ null`, `Name ↦□`, `Password ↦`, `HashedPassword ↦`, `Options ↦□ o`, `userOptsAt o b`, `ufRoIs r` | `authUserAddReqOwnC r c`, the fields, `noPassword = b`; the quantifier `o` is dropped | `userAdd_dir` |
| UserChangePassword | `r ≠ null`, `Name ↦□`, `Password ↦`, `HashedPassword ↦`, `ufRoIs r` | `authUserChangePasswordReqOwnC r c`, the fields | `changePassword_dir` |

Internal statements that follow `raftRequest`'s text: `authRaftOk`, `raftRequest.specFloor`,
`processInternalRaftRequestOnce.specFloor`; `isPriorityRequest` and `exceedsRequestLimit` take `irrReqOwn` and now return it;
`getRequestType` takes `irrReqFull` (the header included) and returns it.

Unchanged: Authenticate, publishV3, claimLeasePrimary, revokeExpiredLease.

## 4. The mixed statements, in two parts

**The axiom `proto.MarshalIRR.coreOk`** (and `proto.MarshalIRR.spec`).
Old: `∀ p rq, irrDepthOk rq → {{ internalRaftRequestFullIs p rq }} Marshal(p) {{ … }}`.
New: `∀ p c rq, irrRepr c → irrOfC c = rq → irrDepthOk rq → {{ irrRoC p c }} Marshal(p) {{ … }}`, the post unchanged.

- Asks more: (H), (U), and `irrRepr c` (the model can hold the request: key lengths under 2^63-1, comparison codes in the
  enumeration, every transaction operation present, member attributes present). `irrReqFull_freeze` supplies all of it from
  what the proposer owns. The old statement was false: its premise allowed requests without (H) or (U), for which `Marshal` does not do what the post says.
- Accepts more: a `RangeRequest`, `DeleteRangeRequest` or `Compare` whose range end is empty but not nil. The old premise
  said "nil or not empty" of each. Protobuf writes the two the same way, so the bytes and the post are the same.
- Proved: `irrRoC_dir`: the new premise, with the old predicates of the request's `Range`, `DeleteRange` and `Txn` only,
  gives the whole old premise. So nothing outside those three is lost.
- Proved: `irrRoC_nil_dir`: the new premise, with the fact that every empty `Key` and `RangeEnd` below those three is `nil`
  (what the decoder gives), gives the whole old premise. The proof uses only the `RangeEnd` half, so the range-end fact is all
  that is lost.
- Still false for Go at an encoding of 2^48 bytes or more: `Marshal` panics there. The retirement (landing B) removes it.

**`raftRequest`, `processInternalRaftRequestOnce`** and the internal statements that take `irrReqOwn`.

- Asks more: as the axiom, and ownership of the `InternalRaftRequest` struct, where the old premise had it read-only but for
  `Header`. All 34 Go calls pass a literal, so `irrReqOwn_lit` supplies it.
- Accepts more: the same empty non-nil range ends. `DeleteRange`'s and `Txn`'s own specs still have the fact through their
  old predicate, so no exported method accepts more.
- Proved: through `irrRoC_dir` once the request is frozen with its header. For `irrReqOwn` itself, before the header is
  set, the comparison with `irrNoHdrIs` (now deleted) is by reading: it is the same predicate without the header.

## 5. v3rpc and client/v3 (the other helper's; 8439183ea45, on top of fc35c910fab)

**The eight end-to-end theorems about `kvServer.{Put,DeleteRange,Txn}`.** Each keeps its old conjuncts and gains one, so it asks
more and accepts nothing more.

| Theorems | Gains |
|---|---|
| `put_end_to_endML`, `put_end_to_endM` (v3rpc/Results), `put_end_to_endNRL` (client/v3) | `pbUfValid PutRequest putReqSchema r` |
| `deleteRange_end_to_endM` (v3rpc/Results), `deleteRange_end_to_endNR` (client/v3) | `pbHiddenOk DeleteRangeRequest delRangeReqSchema r` |
| `txn_end_to_endML`, `txn_end_to_endM` (v3rpc/Results), `txn_end_to_endNRL` (client/v3) | `txnReqHidden r cs ts es` |

`txnReqHidden r cs ts es` = `∃ c, txnReqRoC r c ∗ ⌜∀ t, txnModelOf cs ts es = some t → opsWireOk ts ∧ opsWireOk es → txnCOk c t⌝`:
the handler takes a request before its checks, so the content is fixed only for a request the checks can accept.

**The eleven auth end-to-end theorems** (v3rpc/Results, c375abef181): `authEnable`, `authDisable`, `userAdd`, `userDelete`,
`userGrantRole`, `userRevokeRole`, `userChangePassword`, `roleAdd`, `roleDelete`, `roleGrantPermission`, `roleRevokePermission`, each
`_end_to_end_on`. Old and new premise on the request are, word for word, section 3's for the same method, and nothing else in the
statements changes but `userAdd`'s quantifier `o : Loc`, which is dropped. So each asks more, (H) and (U), and accepts nothing more:
section 3's `_dir` theorem of the method.

**The contracts and handler specs** (16e80031f19). Text of the request premise, old and new; the rest is unchanged.

| Statement | Old | New |
|---|---|---|
| `kvPutOk`, `kvServer.Put.spec` | `txn.putRequestIsU r o` | the same `∗ pbUfValid PutRequest putReqSchema r` |
| `kvDeleteOk`, `kvServer.DeleteRange.spec` | `txn.deleteRangeRequestIsU r o` | the same `∗ pbHiddenOk DeleteRangeRequest delRangeReqSchema r` |
| `kvTxnOk`, `kvServer.Txn.spec` | `txnReqIsU r cs ts es` | the same `∗ txnReqHidden r cs ts es` |
| `lessorGrantOkGM`, `LeaseServer.LeaseGrant.spec` | `leaseGrantReqIs r m ∗ leaseGrantReqIdOwn r m.2` | `leaseGrantReqOwn r m.1 m.2` |
| `lessorRevokeOkM`, `LeaseServer.LeaseRevoke.spec` | `leaseRevokeReqIs r id` | `leaseRevokeReqRO r id` |

- The six KV ones keep the old conjuncts, so they ask more and accept nothing more. The lease ones: `leaseGrant_dir`, `leaseRevoke_dir`,
  against section 3's old texts; `leaseGrantReqIs ∗ leaseGrantReqIdOwn` and `leaseRevokeReqIs` had the same conjuncts as those (the old
  proofs in `ServerLeaseGrant` and `ServerLeaseRevoke` passed them conjunct by conjunct).
- As callees of the handlers the five contracts are hypotheses: there the change makes the contract weaker, and
  `txnReqHidden_frozen` (CheckLemmas) turns a checked request into `EtcdServer.Txn`'s premise.

**Fifteen more exported theorems name a registration that moves.** One word changes in each: the request's old model `pb<X>Request`
becomes `pb<X>RequestU` (old and new models in `registration-texts.md`, the registrations E has seen). Found by comparing the statements' text
with lean's fdee370e0cd; my earlier count of 19 left them out.

- client/v3/Results: `etcd_putMethodMd`, `etcd_deleteMethodMd`, `etcd_txnMethodMd`, `etcd_kvRunOksM`, `etcd_kvRunOksV`,
  `etcd_leaseGrantMethodOk`, `etcd_leaseGrantMethodOkMd`, `etcd_leaseRevokeMethodOk`, `etcd_leaseRevokeMethodOkMd`, `etcd_leaseRevokeRun`.
- v3rpc/Results: `etcd_authEnableMethodOk`, `etcd_roleAddMethodOk`, `etcd_roleGrantPermissionMethodOk`, `etcd_userAddMethodOk`,
  `etcd_userGrantRoleMethodOk`.

Direction: each says that the server's method serves the registered model. With the new model the handler is given more of the received
request (the codec's frozen or owned message), so each says less of the handler by itself; the registration `pb<X>RequestT_reg`,
which moves to the same model, is what gives the handler that. So these and the registrations are to be ruled on together.
Proved in the development: the new received form gives the old one (`putReqRecvU_isU`, `delRangeReqRecvU_isU`, `txnReqRecvU_is0U`,
`compactReq_recvOwnU_recvOwn`, and `…_recvU_recv` for the lease requests and AuthEnable, RoleAdd, UserGrantRole, UserAdd and
RoleGrantPermission). The old sender's form gives the new one for Put, DeleteRange, Compaction, the lease requests, AuthEnable, RoleAdd
and UserGrantRole (`…_send_sendU`), and for Txn (`pbTxnRequest_send_U`, whose premises are in its statement); for UserAdd and
RoleGrantPermission it does not, and the client's literal supplies the new one (`…SendU_of_lit`).

The other theorems whose text changes are not in a `Results`, `TopLevelRobustness`, `TopLevelDefs` or `Adequacy` module: the linking lemmas
in `KvNR{Put,Delete,Txn,Compact}Linked`, `AuthQueryLinked`, `examples/etcd/dist/{ServeOffLinked,ServeOnNCLinked}` and
`dist/crash/m1/AuthServe{KV,Lease}Linked`.

**Definitions in linking files whose text changes** (all are targets of the walk in section 8):

- `examples/etcd/dist/crash/m1/AuthServeTableLinked`: `authAdminRuns`, `authKVRuns`, `authLeaseRuns`; `AuthServeLeaseLinked`: `localLeaseRuns`;
  `examples/lib/etcdstart/ServedLeaseLinked` and `examples/etcd/dist/ServeOffLinked`: `grantRun`. Only the registration they name changes
  (`pb<X>Request` to `pb<X>RequestU`), so each says less by itself, as the fifteen above.
- `server/v3/proxy/grpcproxy/TxnDecoderLinked`: `txnReqRecv`, what the proxy's decoder gives of a transaction it unmarshalled. It gains
  `txnReqBytesNil l c` (every empty `Key` and `RangeEnd` is nil), so it gives more; the decoder's freeze law `txnReqDecC_freeze` supplies it. By grep,
  its users are the theorems of that file and its model `proxyTxnRequest`, and no other file uses either.

**`txnReqUfNil` ("no unknown fields at any level") is on no registration's receive side.** `pbTxnRequestU`'s `recv`, `txnReqRecvU`, does not have it.
It is in two other places: `pbTxnRequestU`'s sender's side, `txnReqSendU` and its encoding relation, where the client's own literal has no unknown fields; and
`txnReqRecv`, for the proxy decoding what such a sender encoded, whose model `proxyTxnRequest` no axiom registers.

**Users and closed theorems, per statement:** `users-exported.md`, beside this file, part of the list. It has, computed from the built
environment at 74a33ac8441: the direct users of the eight and eleven end-to-end theorems and which closed theorems
and example `Results` theorems have proofs that use each (ten sets, its section 9); the 31 theorems whose own text is unchanged but which speak through one of the five contracts (its section 1); the 28 method and
run theorems that change only in the registration they name, the fifteen above among them (section 5); the handler theorems whose meaning
moves with a registration (section 6); and 22 axioms that reach a changed definition (section 7; `proto.Size.wp_proof` among them is gone
with p2-protosize). Its section 8 names the 12
example `Results` theorems whose own statement reaches a changed definition; all 12 are among the 271 of section 8 below. `put_end_to_endM` and `txn_end_to_endM` have no user.

## 6. The unknown-fields fact, and who could lose a request

The fact (U) excludes a known field number only at a wire type the decoder accepts for that field. A known number at another
wire type is allowed: the decoder itself keeps it as unknown (`TestAllowed`, `examples/axiomcx/unknownknownfield`).

At the pin, 34 Go calls reach `raftRequest` or `processInternalRaftRequestOnce` (32 of `raftRequest`; `Compact`'s and
`raftRequest`'s own of the other). None sets `Header`, and none passes unknown fields it made itself. No call in etcd loses a
request it could pass before. The one caller that plausibly does is a Go program that embeds etcd, puts the encoding of a
request's own field in its unknown bytes with `ProtoReflect().SetUnknown`, and calls the server directly. The old statement
was false for that request: the server applies another operation than the one named. We know of no such program.

## 7. Call sites

| Call | Request | Supplies the new premise |
|---|---|---|
| v3rpc `key.go:95`, `:109`, `:130` (through `quota.go:63`, `:70`): Put, DeleteRange, Txn | received | `putReqRecvU_ufValid`, `delRangeReqRecvU_hiddenOk`, `txnReqRecvU_hidden` (client/v3/`ReqHidden`), beside the old laws for the old conjuncts |
| v3rpc `key.go:144`: Compact | received | `compactReqRecvOwnU_own` (`ReqHidden`) |
| v3rpc `lease.go:45` (through `quota.go:82`), `:54`: LeaseGrant, LeaseRevoke | received | `leaseGrantReqRecvOwnU_own`, `leaseRevokeReqRecvU_ro` (`ReqHidden`) |
| v3rpc `auth.go`: AuthEnable, RoleAdd, UserGrantRole, RoleGrantPermission | received | `authEnableReqRecvU_ro`, `authRoleAddReqRecvU_ro`, `authUserGrantRoleReqRecvU_ro`, `authRoleGrantPermissionReqRecvU_ro` (`AuthAdminRecv`), used in `etcd_{authEnable,roleAdd,userGrantRole,roleGrantPermission}HandlerOk` (v3rpc/Results) |
| v3rpc `auth.go`: UserAdd | received | `authUserAddReqRecvOwnU_own` (`AuthAdminRecv`), used in `etcd_userAddHandlerOk` |
| v3rpc `auth.go`: AuthDisable, UserDelete, UserRevokeRole, RoleDelete, RoleRevokePermission | received | the registration's `recv` is the premise's own `auth<X>ReqRoC` (`InvAuthAdmin`), so no law is needed; `etcd_{authDisable,userDelete,userRevokeRole,roleDelete,roleRevokePermission}HandlerOk` |
| v3rpc `auth.go`: UserChangePassword | received | its `recvOwn` is `authUserChangePasswordReqOwnC` (`InvAuthAdmin`); `etcd_userChangePasswordHandlerOk` |
| v3rpc `auth.go`: UserGet, UserList, RoleGet, RoleList, AuthStatus | received | `v3rpc.authUserGetRecv_ro`, `authUserListRecv_ro`, `authRoleGetRecv_ro`, `authRoleListRecv_ro`, `authStatusRecv_ro`, used in `etcd_{userGet,userList,roleGet,roleList,authStatus}HandlerOk` (all in `AuthQueryLinked`, which builds) |
| v3rpc `auth.go:60`: Authenticate | received | unchanged spec |
| v3rpc `maintenance.go:259`, `:377`: Alarm | received | `alarmReqRoC r alarmListReq` |
| v3rpc `quota.go:48`: Alarm | literal | not reached in `quotaAlarmer.check`'s proof |
| `v3compactor/revision.go:92`, `periodic.go:142`: Compact | literal | `compactReqIs_of_nil`; both proofs build |
| `examples/etcd/{restart,restart1,restartN}`, put: Put | literal | `etcd_restart1.putRequestIs_alloc`, and the three puts' proofs; all build at 0098be12131 |
| within `etcdserver`: the handlers, `lease_primary.go:186`, `:359`, `server.go:1889` (publishV3), `v3_server.go:393`, `:880` | literal around the caller's request | `irrReqOwn_lit`; the proofs build |
| `v3_server.go:1017`: `raftRequest` to `processInternalRaftRequestOnce` | its own argument | passed on |
| `server.go:417`, `:2062`, `:2383`, `corrupt.go:442`, `adapters.go:50`, `:56` | literal | no proof reaches `raftRequest` from these |

## 8. The walk

(2026-12-28: `PolReach.lean` and `walk.py` are deleted; `etc/polwalk.py` replaced them, for the axioms.)

`PolReach.lean` on the full build of 0098be12131, with every definition whose text this branch changes as a target (173 names: the
`EtcdServer` specs, the contracts and handler specs, the registrations, the client's service specs and laws, `MarshalIRR`'s specs, and the
predicates `auth.{userOptsIs,ownPermW,ownPermS,ownUserX}` and `txn.putRequestIs`). Roots: every axiom of this repository, and every theorem
of a `Results`, `TopLevelRobustness`, `TopLevelDefs` or `Adequacy*` module that imports a target; 1202 in the main tree, 166 in QuePaxa's
group (three modules). No module was skipped. The walk was run on 0098be12131, after the full build:

```
python3 notes/axiom-review/marshalirr-request/walk.py OUT notes/axiom-review/marshalirr-request/walk-targets.txt \
  Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer \
  Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactReq \
  Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn \
  Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest \
  Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseGrant \
  Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRevoke \
  Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests \
  Proof.go_etcd_io.etcd.server.v3.auth.Buckets \
  Proof.go_etcd_io.etcd.client.v3.KVService \
  Proof.go_etcd_io.etcd.client.v3.InvLeaseGrant \
  Proof.go_etcd_io.etcd.client.v3.PerTypeKV \
  Proof.go_etcd_io.etcd.client.v3.PerTypeTxn \
  Proof.go_etcd_io.etcd.client.v3.PerTypeAuth \
  Proof.go_etcd_io.etcd.client.v3.PerTypeLease
```

`OUT` has every hit, with its entries, signs and a witness path each. (`walk-targets.txt` lists the names the run found, and the three below that no root
reaches; the run itself tried each changed name in every namespace.) `PolReach.lean` is `../putrequest-cacheinv/PolReach.lean`.

Three targets are in no root's environment, so no exported theorem reaches them: `kvWriteC2.law` and `leaseWriteC2.law`
(`examples/etcd/dist/AuthOnKVLaws`), and grpcproxy's `txnReqRecv`. No exported module imports either file.

| | Hits |
|---|---|
| `TopLevelRobustness`, `TopLevelDefs` | 0 |
| `Adequacy*` | 1, `etcd_putgetk_dist.member_bootK`, below |
| QuePaxa | 0 |
| Axioms | 22: the 11 registrations, `MarshalIRR.coreOk`, `MarshalUser`, `MarshalRole`, `UnmarshalUser`, and 7 through the shared predicates (`leaseTimeToLive` twice, `AuthInfoFromTLS`, `NewBackendQuota`, `WarnOfExpensiveRequest`, `WarnOfFailedRequest`, `txnRequestStringer.String`) |
| Exported theorems, through a changed spec, contract, law or registration (A) | 83 |
| Exported theorems, only through the five predicates (B) | 170 |

**The walk finds definitions, not a premise written in the theorem itself.** Of the 31 exported theorems of section 5 whose own text changes (15 and
16), it reaches 13; the other 18 are 11 auth end-to-end theorems, four lease methods and three auth methods. So **271 exported theorems**
say something different: 253 by the walk and these 18.

**Approved with p2-protosize, or new to E** (by name: `approved-or-new.md`). E approved 133 theorems because they reach `txn.putRequestIs`, whose
definition is the same here. All 133 are among the 271.

| | A | B | By text only | Total |
|---|---|---|---|---|
| Approved, and nothing further changes | 0 | 11 | 0 | 11 |
| Approved, and reaches another changed definition or changes in its own text | 50 | 72 | 0 | 122 |
| New to E | 33 (6 generated by Lean) | 87 | 18 | 138 |
| Total | 83 | 170 | 18 | 271 |

Reading the sign: `+`, the theorem states the changed text; `-`, it takes it as a premise. A contract that asks more is easier to give, so a
theorem that takes one is no weaker.

**A. Through a changed spec, contract, law or registration.**

| Theorems | Sign | Through |
|---|---|---|
| `put_applied`, `deleteRange_applied`, `request_handoff`, `server_raft_request`, `server_user_add_sure`, the 11 `server_*_on` | + | the statement is the spec |
| `txn.txn_srvRunTxn` | + | the statement is `txn.Txn.specRead` |
| `v3rpc.put_handler`, `v3rpc.deleteRange_handler` | + | `kvServer.{Put,DeleteRange}.spec` |
| `v3rpc.raftKV_serverM`; `lessorGrantOkLM_server`, `lessorGrantOkLiveM_server`; `lessorRevokeOkM_server` | + | the KV contracts; `lessorGrantOkGM`; `lessorRevokeOkM` |
| `v3rpc.etcd_rs_served`, `etcd_rs_served_chain`, `etcd_rsMethodOk`, `range_handler`, `client.kvServerAt_of_is` | - | `kvServerIs`: the three KV contracts |
| `client.etcd_lease_served`, `etcd_leaseMethodsOk`, `etcd_leaseGrantHandlerOk`, `etcd_leaseRevokeHandlerOk`, `etcd_leaseRevokeHandlerOk_of_revoke`, `etcd_kv_lease_served`, `client_new_isEtcdLeaseClient_served`, `client_lessor_isEtcdLease_served` | - | the lease contracts; `etcd_leaseMethodsOk` and `etcd_kv_lease_served` also state registrations (+) |
| `client.etcd_{put,delete,txn}HandlerM`, `etcd_compactHandlerOk`, `etcd_compactMethod{M,Ok}`, `etcd_{delete,txn}MethodMd`, `etcd_kvRunOks{M,V}`; `v3rpc.etcd_{authEnable,roleAdd,roleGrantPermission,userAdd,userGrantRole}HandlerOk` | both | the method's service spec, over the registration's received form |
| `client.etcd_kv_served`, `etcd_kv_served_with`, `etcd_kv_servedM_with`, `etcd_kv_started`, `etcd_kv_started_with`, `v3rpc.etcd_auth_served`, `etcd_cache_served` | both | they give the methods, at the new registrations |
| `client.client_{put,get,range,delete,txn}_end_to_end`, `client_get_after_put`, `client_{put,range,delete,txn}_any`, `client_txn_anyW`, `cache_end_to_end_new`, `cache_end_to_end_client`, `recipes_client_of_km`, `recipes_kv_of_km`, `authkv_SetUp` | both | they take the methods (`kvRegs`, `isKv`, `setupAuthServed`), at the new registrations |
| `v3rpc.clientPort_covered`, `clientPortTable_ok`, `client_port_mediated` | by hand | `clientPortTable`, below |
| `clientPortTable.congr_simp` and four `.eq_1` (`etcdCompactSpec`, `etcdCompactSpecM`, `etcdKVMethodsM`, `etcdLeaseMethods`), `etcdAuthMethods.eq_1` | ± | generated by Lean: the definition unfolded |

The method table's signs are read by hand, since the walk takes "for every row" as a premise. `clientPortTable_ok` proves every row's
spec, so it states the new specs of the changed rows (`+`). `client_port_mediated` rests on the same table. `clientPort_covered`
says which methods the table has, and does not depend on what a row's spec says.

**B. Only through the five predicates.** Their fields and values are as before. What changes is who holds the message's hidden cells: an
invariant of the predicate's own over the size cache was replaced by protobuf's invariant (`pbCacheInv`) over `state` and the size cache, which a
frozen message also gives. (`ownUserX` had its `Options` frozen that way; now it owns them.) For `putRequestIs` it is proved that the old and new forms exclude each other on one message
(`putRequestIsOld_new_false`, `client/v3/PutRequestOld`), so neither gives the other; for `userOptsIs`, `ownPermW` and `ownPermS` that is by reading.
Where a theorem gives such a predicate (`+`) its caller gets the new form; where it takes one (`-`) the caller owes it.

| Predicate | Of the 170 | New to E |
|---|---|---|
| `auth.userOptsIs` | 157 | 86 |
| `auth.ownPermW` | 120 | 49 |
| `auth.ownPermS` | 90 | 43 |
| `auth.ownUserX` | 46 | 21 |
| `txn.putRequestIs` | 83 | 0 |

A theorem can count in several rows.

**Why their users lose nothing: where each predicate is made** (by grep over the introductions of each predicate).

| Predicate | Source | What puts the hidden cells into protobuf's invariant | Proved or assumed |
|---|---|---|---|
| `putRequestIs` | received by gRPC | `putRequestIs_of_roC` (`putReqRecvU_isU`; nested in a transaction, `ReqRecv`) | the step is proved; that the received message is the codec's frozen one is **assumed** (`pbPutRequestT_reg`, `pbTxnRequestT_reg`) |
| | decoded from the raft log | `putReqDecSt_is` over `putRequestIs_alloc` (`apply/IrrDecoded`) | proved; `proto.UnmarshalIRR.wp_proof` is a theorem |
| | a literal (`examples/etcd/{restart,restart1,restartN}`) | `etcd_restart1.putRequestIs_alloc` | proved |
| `userOptsIs` | received by gRPC | `userOptsAt_of_roC`, `userOptsIs_intro` (`AuthUserAddCodec`, `EtcdServer.UserAdd`) | the step is proved; the received message is **assumed** (`pbAuthUserAddRequestT_reg`) |
| | decoded from the raft log | `userOptsIs_freeze` (`IrrDecoded`) | proved |
| | a literal: `authStore.UserAdd`'s own default | `userOptsIs_freeze` | proved |
| | a user read from the auth bucket | `ownUserX_persist`, `userOptsX_freeze` | the step is proved; the decoded user is **assumed** (`UnmarshalUser`) |
| `ownPermW` | received by gRPC | `ownPermW_of_roC` (`AuthGrantPermCodec`) | the step is proved; the received message is **assumed** (`pbAuthRoleGrantPermissionRequestT_reg`) |
| | decoded from the raft log | `ownPermW_freeze_uf` (`IrrDecoded`) | proved |
| | a stored permission, compared with a request's | `ownPermS_W` | proved, from `ownPermS` |
| `ownPermS` | a literal: `authStore.RoleGrantPermission`'s new permission | `ownPermS_freeze` | proved |
| | a role read from the auth bucket | `ownPermX_persist` | the step is proved; the decoded role is **assumed** (`UnmarshalRole`, whose row does not change) |
| `ownUserX` | a user read from the auth bucket, its only source | none: it now owns the `Options`; `ownUserX_persist` freezes them | **assumed** (`UnmarshalUser`) |

**What a caller outside this repository does.** For a message it built, it makes the predicate with the introduction lemma, from the points-to of the
whole struct, which holds everything asked. The new form does take the `state` cell too, which the old one left out. The lemmas: `userOptsIs_freeze`,
`ownPermW_freeze`, `ownPermS_freeze` (their statements did not change), and `putRequestIs_alloc`. `ownUserX` is never made by a caller: it
comes from `UnmarshalUser`, and `ownUserX_persist`, now a fancy update instead of a basic one, freezes it.

**Theorems of the 170 that take a request holding one of these from their caller** (39). The others take the predicates only inside the server's state,
or inside a contract's methods. By reading, in etcd:

- **from the raft log** (24): `apply_UserAdd_{fuel,fuelX,step}`, `apply_RoleGrantPermission_{fuel,fuelX,step}`, `auth_user_add_{sure,tie,tie_sure}`,
  `auth_role_grant_permission_tie`, `apply_dispatch_{admin,kv_latest}`, `apply_uber_apply_{admin,kv}_latest`, `apply_auth_apply_latest`, `apply_apply_nr_base`,
  `apply_{put,txn,check_put}_latest`, `apply_check_txn_auth_lb`, `srv_uber_kit_on`, `apply.chain_{put,txn}`, `txn.put_putKv`;
- **from the log, or for a transaction from gRPC** (5): `txn.put_put`, `txn.put_checkPut`, `txn.txn_runTxn`, `txn.txn_serializable_iff`, `txn.compareToPath_txnPath`;
- **from gRPC** (7): `v3rpc.put_end_to_end{M,ML}`, `v3rpc.txn_end_to_end{M,ML}`, `client.etcd_putMethodMd`, `v3rpc.etcd_userAddMethodOk`, `v3rpc.etcd_roleGrantPermissionMethodOk`;
- **from no particular source** (3): `client.reqOp_of_requestOp`, `client.reqOps_of_requestOps`, `client.txnReq_of_requestIs`. They turn one reading of a request into another, for whoever holds
  it. E approved these three with p2-protosize, and they are unchanged since.

Nine of the 170 also change in their own text (section 5): `put_end_to_end{M,ML}`, `txn_end_to_end{M,ML}`, `deleteRange_end_to_endM`, `etcd_putMethodMd`, `etcd_leaseRevokeRun`,
`etcd_userAddMethodOk`, `etcd_roleGrantPermissionMethodOk`.

**`member_bootK` and the crash examples.** `etcd_putgetk_dist.member_bootK` takes `StartMember_dist.spec` as a premise, whose lease part reaches the server's
invariant and so the auth predicates. Nine theorems of `crash/robust/Results` and one of `crash/skel/Results` reach them likewise. This branch changes no file of these
three directories; the p2-protosize helper's walks of the old tree (section 9) already had all eleven. The closed theorems over them have no
such predicate in their statements, and build.

## 9. Trust rows and E's other conditions

**Trust rows. Every number here is of 0098be12131, before the lean merge: final values after the lean merge.** `gates.sh` on that commit names 20 rows
that differ from p2-protosize's committed baseline (4427b0be8e7), and no row is added or removed. Comparing the trust report with p2-protosize's, every
definition they reach whose content changed is a hand-written one of this branch: none in `TrustedCode`, a generated file or `Spec/`. `UnmarshalRole` keeps its baseline value.

**Rows E approved with p2-protosize.** `proto.Size.wp_proof` is gone from the tree, as approved. Seven of the other nine move again; two do not.

| Axiom | As approved for p2-protosize | Now | Why it moves again | Direction |
|---|---|---|---|---|
| `proto.MarshalIRR.coreOk` | 12876326179259059002 | 159032482727278786 | its text: `coreSpec` (section 4) | asks more; accepts empty non-nil range ends |
| `pbPutRequestT_reg` | 8031648355973013154 | 1585971696848373244 | the registered model `pbPutRequestT` | received form: gives more; sender's side: section 5 |
| `pbTxnRequestT_reg` | 6971623993069528584 | 9580310958223095987 | the registered model `pbTxnRequestT` | the same |
| `EtcdServer.leaseTimeToLive.implOk` | 13558975411407339864 | 15861160126710147075 | `userOptsIs`, `ownPermW`, `ownPermS`, in the server's state | no order: the hidden cells in protobuf's invariant |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 4739463922308037236 | 653753589921691831 | the same | the same |
| `txn.WarnOfExpensiveRequest.implOk` | 11115549447656567392 | 16174415021228447074 | `userOptsIs`, `ownPermW`, in the logged request | the same, in a premise |
| `txn.WarnOfFailedRequest.implOk` | 9218913977854197230 | 14956247751548208408 | the same | the same |
| `storage.NewBackendQuota.wp_proof` | 9222690216273008342 | the same | does not move | - |
| `txnRequestStringer.String.implOk` | 17071152871921680194 | the same | does not move | - |

**The other 13 rows, new to E.**

| Axiom | Old | Now | What changed | Direction |
|---|---|---|---|---|
| `proto.MarshalUser.wp_proof` | 2558840232638244478 | 14439187906636291974 | `userOptsIs` in `ownUser`: hidden cells in protobuf's invariant, at the frozen unknown bytes | another premise on the hidden cells, no order; it is returned |
| `proto.MarshalRole.wp_proof` | 2734048482369735691 | 7970636429014190863 | `ownPermS` in `ownRole`, as `userOptsIs` | the same |
| `proto.UnmarshalUser.wp_proof` | 7841462715864514622 | 2208847117055368097 | `ownUserX` returns the user's `Options` as `userOptsX` (the caller owns the message, hidden cells at any value) where it was `userOptsIs` (frozen) | claims another thing about memory; `ownUserX_persist` gives the new `userOptsIs` back |
| `auth.authStore.AuthInfoFromTLS.implOk` | 11748689420694492150 | 13208392306634070065 | `userOptsIs`, `ownPermS`, in the auth store's state | no order |
| `pbAuthEnableRequestT_reg` | 18072858685710694539 | 17855438363279797062 | the registered model `pbAuthEnableRequestT`: `pbAuthEnableRequestU`'s sides | section 5 |
| `pbAuthRoleAddRequestT_reg` | 8520900907821040180 | 844471100889004432 | the registered model `pbAuthRoleAddRequestT`: `pbAuthRoleAddRequestU`'s sides | section 5 |
| `pbAuthRoleGrantPermissionRequestT_reg` | 17602082544169584989 | 16444658820981134030 | the registered model `pbAuthRoleGrantPermissionRequestT`: `pbAuthRoleGrantPermissionRequestU`'s sides, and `ownPermW` | section 5 |
| `pbAuthUserAddRequestT_reg` | 18028890361676713809 | 11814629043610490065 | the registered model `pbAuthUserAddRequestT`: `pbAuthUserAddRequestU`'s sides, and `userOptsIs` | section 5 |
| `pbAuthUserGrantRoleRequestT_reg` | 7890139918857983917 | 824976773579694289 | the registered model `pbAuthUserGrantRoleRequestT`: `pbAuthUserGrantRoleRequestU`'s sides | section 5 |
| `pbCompactionRequestT_reg` | 12510154846888686234 | 7532001339126255811 | the registered model `pbCompactionRequestT`: `pbCompactionRequestU`'s sides | section 5 |
| `pbDeleteRangeRequestT_reg` | 10836479560183946450 | 17838183636263241550 | the registered model `pbDeleteRangeRequestT`: `pbDeleteRangeRequestU`'s sides | section 5 |
| `pbLeaseGrantRequestT_reg` | 11504986262412392970 | 12133910524582769217 | the registered model `pbLeaseGrantRequestT`: `pbLeaseGrantRequestU`'s sides | section 5 |
| `pbLeaseRevokeRequestT_reg` | 624920990870723410 | 10100015883366845819 | the registered model `pbLeaseRevokeRequestT`: `pbLeaseRevokeRequestU`'s sides | section 5 |

The registrations' own texts do not change: each says that its model is the registered one. Old and new models side by side: `registration-texts.md`, beside this file.

**Other gates at 0098be12131.** The gates fail. Besides these rows (`tcb`, 24 collections), three checks fail, none about a statement on this list:
- `send`: two lines of `etc/send-hidden-known.txt` (`Permission: state`, `UserAddOptions: state`) are out of date. This branch closed those two gaps, and the check asks to remove the lines.
- `bounds`: eight places in the proofs of `client/v3/ReqHidden` and `ReqRecv` unfold the message-size bound themselves. They will use a lemma instead; no baseline is raised.
- `tier`: untracked scratch files in the worktree only.

- **`UnmarshalUser` is assumed.** Its Go test is `examples/axiomcx/unmarshaluserfresh` (the decoder allocates `Options`; decoded users do not
  share it). A proved codec for `authpb.User`, as the request's, would retire it.
- **Where a frozen `Options` comes from**, and what each source rests on:
  1. a literal, a client's or `UserAdd`'s own default: `userOptsIs_freeze`, proved, no axiom;
  2. a `UserAdd` request that gRPC received: `authUserAddReqRecvOwnU_own` and `userOptsAt_of_roC`, proved from the message the registered
     receive side gives; the receive side itself rests on the gRPC server's axioms;
  3. a proposal the apply thread decoded: `IrrDecoded`'s `userOptsIs_freeze` over `proto.UnmarshalIRR.wp_proof`, a theorem;
  4. a stored user: `ownUserX_persist`, `userOptsX_freeze` over **`proto.UnmarshalUser.wp_proof`, an axiom**.
- **Known false at 2^48 bytes or more:** `MarshalUser`, `MarshalRole` and `MarshalIRR.coreOk` promise that `Marshal` returns, with no
  premise on the size. At such an encoding it panics (`examples/axiomcx/marshaluserbig`: `TestUser`, `TestRole`, `TestInternalRaftRequest`).
  Memory does not bound the encoding, since a shared part is encoded once per reference. By reading, etcd marshals only users and roles
  it decoded or built itself, so theirs are bounded by memory. Landing B (the retirement) handles all three.

**Merge with p2-protosize (4427b0be8e7).** Two files conflicted, `client/v3/PerTypeKV.lean` and `PerTypeTxn.lean`; the merge keeps this
branch's proofs. p2-protosize changed no statement and no definition in either file, only proofs, so no text E approved is lost there. The
definitions `pbPutRequestT` and `pbTxnRequestT` are this branch's (the received form of the codec's message), so the registrations'
rows `pbPutRequestT_reg` and `pbTxnRequestT_reg`, among p2-protosize's ten, move again (tables above).

**Reach of the auth predicates that change with these rows** (walks by the p2-protosize helper, old texts; no module skipped; one
witness path an entry; the signs of the client port table theorems are reversed, as in section 8). None of QuePaxa's 166 roots reaches any.

| Predicate | Built at | Main-tree roots |
|---|---|---|
| `auth.userOptsIs` | 00afbb0ac60 | 200 of 1166 |
| `auth.ownPermW` | 7be124628ad | 161 of 1166 |
| `auth.ownPermS` | 7be124628ad | 119 of 1166 |

The first was built before lean's fdee370e0cd was merged. The walk of section 8, on the merged tree, takes the three as targets too.

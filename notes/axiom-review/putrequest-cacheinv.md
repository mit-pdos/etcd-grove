# `txn.putRequestIs`: the hidden cells in protobuf's invariant (2026-12-23, #91)

Author's review (branch `p2-protosize/2026-12-23`), not an independent one. The text is commit `a9b680c9451`, the one of
`p2-as-stats/2026-12-22` word for word. coordinator-E approved it on the condition that a frozen put gives it, ruled (#91,
7983322343) that `v3rpc.clientPortTable_ok` and `v3rpc.client_port_mediated` need no further sign-off for it, and approved the
directions of the axiom rows and of the exported theorems below (#91, 7984056758). It then approved the branch at `ad65183d7cc`:
the rows at their fingerprints, the corrected groups, and the six uses in `etc/cachedsize-allow.txt` (#91, 7987147791).
After the merge of lean `29189857d4f` it approved the ten final rows at `ce566f221b5` (#91, 7988735202): seven had moved since, only
by generated code (the `Assumptions` fields and translated bodies of `_Maintenance_Snapshot_Handler` and
`membershipBackend.TrimMembershipFromBackend`).

## Changed since the version in #91 7984028868

The version coordinator-E approved had the same 133 exported theorems. No direction asks more than it said.

- **`v3rpc.clientPort_covered` asks nothing.** It had been listed as asking more on the request; it uses the client port table's row
  names, not the rows' specs.
- **Nine axiom rows, not ten**: `proto.Size.wp_proof` is gone from the tree. The other directions are unchanged.
- **QuePaxa's three modules are walked too**; they do not reach the predicate.
- **The groups are by every way in, not by one path per direction**:

| group | then | now |
|---|---|---|
| through the gRPC request models only | 18 | 18 |
| a premise on the request, and nothing else | 13 | 13 |
| a premise on the request, beside contracts | 15 | 17 |
| contracts only, no premise on the request | 81 | 81, not the same |
| the request on both sides | 6 | 3 |
| the table as data | - | 1 |

- To "beside contracts": `v3rpc.{put,txn}_end_to_end{M,ML}` and `v3rpc.client_port_mediated`, which the note already named as asking
  more under "contracts only", and `apply_auth_apply_latest`, from "both sides".
- To "contracts only": `apply_applier_kv_latest`, `apply_apply_admin_latest`, `server_admin_entry_on`, from "beside contracts";
  `apply_applier_admin_latest`, `server_user_add_sure`, from "both sides".
- To "the table as data": `v3rpc.clientPort_covered`, from "beside contracts".

## The change

One conjunct of `txn.putRequestIs p o` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/txn/Requests.lean`):

```lean
-- before
inv (nroot .@ "txn.putSizeCache") (∃ sc : w32, structFieldRef etcdserverpb.PutRequest go!"sizeCache" p ↦ sc)
-- now
(∃ uf : List w8, (∃ γ : GName, pbCacheInv etcdserverpb.PutRequest p uf γ) ∗ EtcdPb.pbUfRo etcdserverpb.PutRequest p uf)
```

`proto.Size` reads the unknown fields, which the old text did not own, so the axiom `proto.Size.wp_proof` claimed a triple
its translated body does not have (`translated-bodies.md`). The old text also excluded a frozen message, whose size cache is in
protobuf's own invariant.

**What it asks.** All proved, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`:
`Proof/go_etcd_io/etcd/client/v3/PutRequestOld.lean` has the old text and the first two points, `txn/RequestsIntro.lean` and
`client/v3/KVRequestCodec.lean` the third.
- From the read-only fields and the owned `sizeCache`: the old text, after an update (`putRequestIsOld_of_cells`). From these, the
  owned `state` and the
  read-only unknown fields: the new one, after an update (`putRequestIs_of_cells`). So the construction
  needs exactly two things more. (Sufficient; no
  lemma says nothing less would do.)
- The two texts exclude each other on one message, so neither implies the other (`putRequestIsOld_new_false`).
- A frozen put gives the new text: `txn.putRequestIs_of_roC`, `putReqRecvU_isU`.

Below, **"asks more"** means a premise that now needs those two cells: less is claimed for a caller without them, and a frozen
put is newly accepted. Formally there is no order.

## Who supplies the premise

- **Decoded by gRPC.** Until `p2-marshalirr`'s landing, `pbPutRequestT_reg` and `pbTxnRequestT_reg` (the hand-written models, whose
  `recv` is `putRequestIsU` / `txnRequestIs0U`, read with the new text). After it, the proved models through `putReqRecvU_isU` and
  that branch's transaction lemma.
- **Decoded at apply.** `apply/IrrDecoded.lean`, from the decoder's owned cells.
- **Built in process.** Three proofs: `put` of `examples/etcd/{restart,restart1,restartN}`, each a fresh
  `&etcdserverpb.PutRequest{Key, Value}` passed to `s.Put`. Each owns both cells; no exception. Found by searching the main tree for
  the old invariant's name and the two introduction lemmas, the only ways to make a `putRequestIs`.

## The interval between the two landings

`p2-protosize` and `p2-marshalirr` land back to back (E, #91 7983264820). In between, the hand-written `pbPutRequestT` and
`pbTxnRequestT` are read with the new text, so their two registration axioms claim more on models not proved to be the codec:
a decoded put comes with its hidden cells in protobuf's invariant and its unknown fields read-only. True of Go: grpc decodes into a
fresh message, and only protobuf's runtime writes it afterwards. `pbPutRequestT_reqSat` and `pbTxnRequestT_reqSat` still prove the
models satisfiable, from the fresh message's cells. The interval ends with `p2-marshalirr`'s landing.

## The axioms

Found and signed by a polarity walk of every axiom, and every theorem of a `Results`, `TopLevelRobustness`, `TopLevelDefs` or
`Adequacy*` module, that imports the predicate: `putrequest-cacheinv/{polrun.py,PolReach.lean}`, run at `00afbb0ac60` with every
library built (deleted 2026-12-28: `etc/polwalk.py` replaced it). Nine axioms reach it; the first row's was the tenth, until this branch. The last column is by reading.

| axiom | where it is | the interval | after | still true of Go |
|---|---|---|---|---|
| `proto.Size.wp_proof` | premise | gone: retired by this branch, proved over the body | gone | - |
| `proto.MarshalIRR.coreOk` | premise (`internalRaftRequestFullIs`) | asks more: `state` (a put's unknown fields were there already, in the `U` form) | the same from this change; its own premise changes on `p2-marshalirr` | for puts better founded: the body stores the true size, which the invariant's flag needs. Its other messages' caches are still not owned |
| `txn.WarnOfExpensiveRequest.implOk`, `txn.WarnOfFailedRequest.implOk` | premise (`internalRaftRequestFullIs`) | asks more: `state` | the same | yes: formatting stores `state` atomically, now owned, and does not write `sizeCache` |
| `EtcdServer.leaseTimeToLive.implOk`, `.implOk_peerProto` | premise `isServerReadM`, inside its applier contracts (`srvUberOn`), on both sides | no order | the same | yes: the function never calls an applier (below) |
| `storage.NewBackendQuota.wp_proof` | result: `isQuota`'s methods take `quotaReqOk` | claims less of its methods: they take the new text | the same | yes: `Cost` reads key and value lengths only |
| `pbPutRequestT_reg`, `pbTxnRequestT_reg` | an equation, both sides | claims more (above) | replaced by the proved models | yes |
| `txnRequestStringer.String.implOk` | premise (`txnRequestIs`) | asks more, per nested put | the same | unchanged: it stays false for malformed unknown fields, a separate fix |

**The `leaseTimeToLive` pair.** They reach `putRequestIs` only through `isServerReadM`, and in it only through `srvUberOn`: with
that definition cut, nothing is left (`putrequest-cacheinv/reachcut.py`, on the trust report of `7be124628ad`; the same on
`ce258b134ad`'s). That the function uses no applier contract is from this and from reading its Go body, not proved.

## The exported statements

133 theorems of the walked modules reach the predicate, without the generated equations. **No theorem of a
`TopLevelRobustness` file does**, before or after.

For each theorem the walk lists every *entry*: the outermost predicate, or callee's spec or law taken as a premise, through which it
reaches `putRequestIs`, with the direction and one path as witness. Not every path below an entry is listed. The groups are by the
entries. A *contract* is a predicate or spec that holds triples of the server's or the appliers' methods, so the request is a premise
of those methods, not of the theorem. The walk's sign is not the direction for the three `clientPort*` theorems (it takes "for
every row of the table" as a premise); those are by reading.

**Through the gRPC request models only** (18). The predicate is in the model's `recv`, inside the served-methods premise.
Interval: the server side of that premise is given the new text, so no order. After: `recv` is the proved model's, which
`p2-marshalirr`'s review covers.
  - `cache.v3.Results` (2): `cache_end_to_end_client`, `cache_end_to_end_new`
  - `client.v3.Results` (13): `client.client_delete_any`, `client.client_delete_end_to_end`, `client.client_get_after_put`, `client.client_get_end_to_end`, `client.client_put_any`, `client.client_put_end_to_end`, `client.client_range_any`, `client.client_range_end_to_end`, `client.client_txn_any`, `client.client_txn_anyW`, `client.client_txn_end_to_end`, `client.etcd_putMethodMd`, `client.etcd_txnMethodMd`
  - `client.v3.experimental.recipes.Results` (2): `recipes.recipes_client_of_km`, `recipes.recipes_kv_of_km`
  - `examples.etcd.auth.Results` (1): `authkv_SetUp`

**A premise on the request, and nothing else** (13): asks more, in both phases. (`apply_apply_nr_base`'s is the premise of the
contract it proves.)
  - `server.v3.etcdserver.Results` (6): `apply_apply_nr_base`, `apply_check_put_latest`, `apply_check_txn_auth_lb`, `put_applied`, `request_handoff`, `server_raft_request`
  - `server.v3.etcdserver.txn.Results` (7): `txn.compareToPath_txnPath`, `txn.put_checkPut`, `txn.put_put`, `txn.put_putKv`, `txn.txn_runTxn`, `txn.txn_serializable_iff`, `txn.txn_srvRunTxn`

**A premise on the request, beside contracts** (17): asks more on the request, no order on the contracts. For
`v3rpc.clientPortTable_ok` and `v3rpc.client_port_mediated` the request is the premise of the put and transaction rows' specs, which
they conclude.
  - `server.v3.etcdserver.Results` (8): `apply_auth_apply_latest`, `apply_dispatch_admin`, `apply_dispatch_kv_latest`, `apply_put_latest`, `apply_txn_latest`, `apply_uber_apply_admin_latest`, `apply_uber_apply_kv_latest`, `srv_uber_kit_on`
  - `server.v3.etcdserver.api.v3rpc.Results` (7): `v3rpc.clientPortTable_ok`, `v3rpc.client_port_mediated`, `v3rpc.put_end_to_endM`, `v3rpc.put_end_to_endML`, `v3rpc.put_handler`, `v3rpc.txn_end_to_endM`, `v3rpc.txn_end_to_endML`
  - `server.v3.etcdserver.apply.Results` (2): `apply.chain_put`, `apply.chain_txn`

**The request on both sides** (3): one reading of a request turned into another. No order.
  - `client.v3.Results` (3): `client.reqOp_of_requestOp`, `client.reqOps_of_requestOps`, `client.txnReq_of_requestIs`

**Contracts only, no premise on the request** (81): no order in either phase. 11 of them also conclude served methods
stated over the request models:
  - `cache.v3.Results` (1): `etcd_cache_served`
  - `client.v3.Results` (10): `client.etcd_kvRunOksM`, `client.etcd_kvRunOksV`, `client.etcd_kv_lease_served`, `client.etcd_kv_served`, `client.etcd_kv_servedM_with`, `client.etcd_kv_served_with`, `client.etcd_kv_started`, `client.etcd_kv_started_with`, `client.etcd_putHandlerM`, `client.etcd_txnHandlerM`

  and 70 do not:
  - `client.v3.Results` (8): `client.envWitOk_of_readM`, `client.etcd_compactHandlerOk`, `client.etcd_compactMethodM`, `client.etcd_deleteHandlerM`, `client.etcd_leaseRevokeRun`, `client.etcd_rangeHandlerM`, `client.kvServerAt_of_is`, `client.srvKVInvsU_of_readM`
  - `examples.etcd.auth.Results` (1): `authkv_startServer`
  - `examples.etcd.dist.crash.robust.Results` (9): `etcd_dist.Robust.Results.I_comp_laws`, `etcd_dist.Robust.Results.I_comp_lawsPK`, `etcd_dist.Robust.Results.I_comp_lawsPK1`, `etcd_dist.Robust.Results.I_slot_laws`, `etcd_dist.Robust.Results.etcdBootCOff_R`, `etcd_dist.Robust.Results.etcdBootCOff_comp`, `etcd_dist.Robust.Results.etcdBootCOff_viaSlot`, `etcd_dist.Robust.Results.etcdBootOnly_R`, `etcd_dist.Robust.Results.etcdBootOnly_viaSlot`
  - `examples.etcd.dist.crash.skel.Results` (1): `etcd_dist.Skel.Results.etcdBootCOff_realOf`
  - `examples.etcd.dist.putgetk.AdequacyMember` (1): `etcd_putgetk_dist.member_bootK`
  - `server.v3.etcdserver.Results` (28): `applied_log_at`, `applyAll_model`, `applyEntries_model`, `apply_applier_admin_latest`, `apply_applier_kv_latest`, `apply_apply_admin_latest`, `apply_apply_kv_latest`, `apply_delete_range_latest`, `apply_lease_revoke_latest`, `apply_range_latest`, `read_server`, `server_Start`, `server_admin_entry_on`, `server_apply_all_snap_m`, `server_authenticate_on`, `server_built_gap_on`, `server_new_auth_on`, `server_run`, `server_start`, `server_uber_auth_steps_on`, `server_uber_kvl`, `server_uber_kvl_on`, `server_user_add_sure`, `wp_NewServerG`, `wp_NewServerGAt`, `wp_NewServerGAtA`, `wp_NewServerR`, `wp_NewServerRAt`
  - `server.v3.etcdserver.api.v3rpc.Results` (19): `v3rpc.deleteRange_end_to_endM`, `v3rpc.deleteRange_handler`, `v3rpc.etcdState_of_range`, `v3rpc.etcdState_of_txnRead`, `v3rpc.etcd_ka_served`, `v3rpc.etcd_ka_served_chain`, `v3rpc.etcd_rsMethodOk`, `v3rpc.etcd_rs_served`, `v3rpc.etcd_rs_served_chain`, `v3rpc.lessorGrantOkLM_server`, `v3rpc.lessorGrantOkLiveM_server`, `v3rpc.lessorRevokeOkM_server`, `v3rpc.raftKV_serverM`, `v3rpc.raftLeaseRead_server`, `v3rpc.raftLeaseRead_serverP`, `v3rpc.raftLeaseRenew_server`, `v3rpc.range_end_to_endM`, `v3rpc.range_handler`, `v3rpc.read_kvNx`
  - `server.v3.etcdserver.apply.Results` (3): `apply.chain_deleteRange`, `apply.chain_range`, `apply.chain_revoke`

**The table as data** (1): `v3rpc.clientPort_covered` says that every registered method has a row. It uses the rows' names, not their
specs, so its meaning does not change.

The rest of the 386 linked theorems that reach it on `ce258b134ad` are the `Link` and `MainLinked` instances of the same specs; they
were counted, not walked.

# `txn.WarnOf*` proved: trust-base rows and where `irrUfIs` is a premise (2026-12-23)

From a full build of 4cbb29fc167 (the logging branch over lean d52255cedfa, plus this branch). Build ok; the gates fail only `tcb` and
the collections, whose baselines are **not** updated: they wait for coordinator-E's OK. The values are recounted when the branch lands,
after the logging branch.

## Rows against the logging branch (24)

Why a value moved:
- a: the `TypeAssumptions` of `RequestHeader`, `InternalRaftRequest` and `InternalRaftStringer` pin the three `String` methods (the first
  two to the new opaque bodies, the third to its translated body);
- b: `txn.WarnOfExpensiveRequest.impl` and `WarnOfFailedRequest.impl` are the translated bodies, no longer opaque;
- c: `apply.irrUfIs` is stronger (below), inside the server's invariants.

Opaques: new `Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.{RequestHeader,InternalRaftRequest}.String.impl`; gone
`Perennial.go_etcd_io.etcd.server.v3.etcdserver.txn.{WarnOfExpensiveRequest,WarnOfFailedRequest}.impl`.

| Kind | Axiom | lean's baseline | Logging branch | This branch | Why |
|---|---|---|---|---|---|
| CHANGED | `AlarmMember.String.implOk` | 12836687143173546346 | 5446454193091733106 | 16980637570763927376 | a |
| CHANGED | `DeleteRangeRequest.String.implOk` | - | 10616010643380420500 | 3067665771991204638 | a |
| CHANGED | `EtcdServer.leaseTimeToLive.implOk` | 4791676615496218611 | 1858104474643081444 | 9002635965917546684 | a, b, c |
| CHANGED | `EtcdServer.leaseTimeToLive.implOk_peerProto` | 4273045715883629215 | 9623128882646825716 | 9565318928832293732 | a, b, c |
| CHANGED | `EtcdServer.monitorClusterVersions.implOk` | 14906754252814914057 | 3621076676358977630 | 9144047648552401168 | a, b |
| CHANGED | `EtcdServer.monitorStorageVersion.implOk` | 5075399906912691379 | 3855683214948438160 | 7471379995464888794 | a, b |
| NEW | `InternalRaftRequest.String.implOk` | - | - | 4050122999891275582 | - |
| CHANGED | `RangeRequest.String.implOk` | 2468578970409628083 | 10702634397717377259 | 17737307770246771433 | a |
| NEW | `RequestHeader.String.implOk` | - | - | 10423312192130875989 | - |
| CHANGED | `auth.authStore.AuthInfoFromTLS.implOk` | 13299786389083308548 | 13291894096955845740 | 13560491217537627938 | a |
| CHANGED | `auth.newTokenProviderJWT.implOk` | 13089930344843359698 | 6412436161887765966 | 13384910806984675820 | a |
| CHANGED | `auth.redactToken.implOk` | 13953799763608321140 | 6525681322646051064 | 14592248187088252426 | a |
| CHANGED | `bootstrap.wp_proofOne` | 5671775610244943844 | 11383259981892977503 | 10108461972982118465 | a, b |
| CHANGED | `bootstrap.wp_proofRestart` | 7598858100689559336 | 17373690153938374831 | 11576748615554796353 | a, b |
| CHANGED | `bootstrap.wp_proofUnserved` | 1927782967819580581 | 978722137617696822 | 11199864427471647760 | a, b |
| CHANGED | `bootstrap.wp_proof_dist` | 4832485214452022973 | 2131729534028383822 | 6277868150211510944 | a, b |
| CHANGED | `loggablePutRequest.String.implOk` | - | 8121086423597894432 | 16915742123151652742 | a |
| CHANGED | `pbTxnRequestT_reg` | 9204391492580519837 | 5582317313929001120 | 6842260156618099974 | a |
| CHANGED | `storage.NewBackendQuota.wp_proof` | 10460543598940962679 | 11617019688479955716 | 9015585108607795034 | a |
| CHANGED | `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 2000232889904456025 | 12917745299414446292 | 4302864005078535934 | a |
| CHANGED | `streamKeyFromCtx.implOk` | 9211601564931530153 | 18173476825816554836 | 11832892053412676890 | a |
| GONE | `txn.WarnOfExpensiveRequest.implOk` | 2904126022425441829 | 17837903791927741994 | - | - |
| GONE | `txn.WarnOfFailedRequest.implOk` | 14276411749772621975 | 17969029475238259372 | - | - |
| CHANGED | `txnRequestStringer.String.implOk` | 6414359701647490842 | 9947204057663315656 | 201168184178546662 | a |

## What `irrUfIs` says more

Every level's hidden `state` cell is in some invariant (`EtcdPb.pbStateInv`, in `pbLvRo`), and the decoded transaction is frozen
(`apply.irrTxnRo`). The producer is etcd's decoder: `MustUnmarshalMessage.specIRR` gives it by proof (`apply.irrDecSt_is`), with no new
assumption, and `apply.Apply` puts it in the wrapper.

## Where it is a premise

Checked with the signed walk (`logging-walk`'s `PolReach`) over the exported theorems, target `apply.irrUfIs`. 96 theorems reach it, and 3
axioms (`InternalRaftRequest.String.implOk`, whose premise it is, and the two `EtcdServer.leaseTimeToLive` ones, through the server's
invariants). The groups were assigned from the walk's paths, and read by hand for the first two.

**The top-level statements do not reach it.** The unsigned walk over all 59 statements of every `TopLevelRobustness` (`etcd_robust` and
`etcd_robust_nocrash` included) has 0 hits for `irrUfIs` and the definitions that changed with it; its control (`Robust`,
`RobustWithAssumption`) hits 59 of 59.

1. **The caller passes the request (14).** Contracts of the apply path's methods: whoever calls them owes the stronger `irrUfIs` of its
   request. The callers in etcd are the server's apply loop and the chain itself, which have it from the decoder. A user who called the
   applier with a request of their own would have to supply it.
   `apply_applier_admin_latest`, `apply_apply_admin_latest`, `apply_apply_kv_latest`, `apply_apply_nr_base`, `apply_auth_apply_latest`, `apply_dispatch_admin`, `apply_dispatch_kv_latest`, `apply_uber_apply_admin_latest`, `apply_uber_apply_kv_latest`, `server_admin_entry_on`, `server_uber_auth_steps_on`, `server_uber_kvl`, `server_uber_kvl_on`, `srv_uber_kit_on`.
   Not exported, same premise: `apply_uber_revoke_latest`, `apply.uberApplier.wp_dispatch`, `apply.uberApplier.wp_Apply`.
2. **The client port's table (3).** `v3rpc.clientPortTable_ok`, `v3rpc.clientPort_covered`, `v3rpc.client_port_mediated`. 13 rows (the `Auth` service's administrative methods) name `authApplierV3.Apply.spec`, a contract
   of group 1. `clientPort_covered` states only that each registration has a row, so nothing is owed there. `client_port_mediated` and
   `clientPortTable_ok` state the rows' specs, so there the changed contract is part of what is stated. The premise is on the applier's
   request, not on anything a client sends.
3. **Inside the server's invariants (55).** `irrUfIs` occurs only in the contracts the server's own predicates hold (`isServerReadM`,
   `isServerM`, `srvBuilt*`, `lease.bootCfg`'s revoke contract). Those come from etcd's proved start, not from the user.
   `applied_log_at`, `applyAll_model`, `applyEntries_model`, `authkv_startServer`, `client.envWitOk_of_readM`, `client.etcd_compactHandlerOk`, `client.etcd_compactMethodM`, `client.etcd_deleteHandlerM`, `client.etcd_kvRunOksM`, `client.etcd_kvRunOksV`, `client.etcd_kv_lease_served`, `client.etcd_kv_served`, `client.etcd_kv_servedM_with`, `client.etcd_kv_served_with`, `client.etcd_kv_started`, `client.etcd_kv_started_with`, `client.etcd_leaseRevokeRun`, `client.etcd_putHandlerM`, `client.etcd_rangeHandlerM`, `client.etcd_txnHandlerM`, `client.srvKVInvsU_of_readM`, `etcd_cache_served`, `read_server`, `server_Start`, `server_apply_all_snap_m`, `server_authenticate_on`, `server_built_gap_on`, `server_new_auth_on`, `server_run`, `server_start`, `v3rpc.deleteRange_end_to_endM`, `v3rpc.etcdState_of_range`, `v3rpc.etcdState_of_txnRead`, `v3rpc.etcd_ka_served`, `v3rpc.etcd_ka_served_chain`, `v3rpc.etcd_rsMethodOk`, `v3rpc.etcd_rs_served`, `v3rpc.etcd_rs_served_chain`, `v3rpc.lessorGrantOkLM_server`, `v3rpc.lessorGrantOkLiveM_server`, `v3rpc.lessorRevokeOkM_server`, `v3rpc.put_end_to_endM`, `v3rpc.put_end_to_endML`, `v3rpc.raftKV_serverM`, `v3rpc.raftLeaseRead_server`, `v3rpc.raftLeaseRenew_server`, `v3rpc.range_end_to_endM`, `v3rpc.read_kvNx`, `v3rpc.txn_end_to_endM`, `v3rpc.txn_end_to_endML`, `wp_NewServerG`, `wp_NewServerGAt`, `wp_NewServerGAtA`, `wp_NewServerR`, `wp_NewServerRAt`.
4. **Inside a law taken as a hypothesis (12).** The law is a statement about etcd's code that mentions the server's invariants. Some of
   these laws are proved where the theorem is used, others were still open hypotheses before this branch (`Stage1.Holes`,
   `BootOnlyOpenLaws`, `CompPKLaws`); this branch neither opens nor closes any.
   `etcd_dist.Robust.Results.I_comp_laws`, `etcd_dist.Robust.Results.I_comp_lawsPK`, `etcd_dist.Robust.Results.I_comp_lawsPK1`, `etcd_dist.Robust.Results.I_slot_laws`, `etcd_dist.Robust.Results.etcdBootCOff_R`, `etcd_dist.Robust.Results.etcdBootCOff_comp`, `etcd_dist.Robust.Results.etcdBootCOff_viaSlot`, `etcd_dist.Robust.Results.etcdBootOnly_R`, `etcd_dist.Robust.Results.etcdBootOnly_viaSlot`, `etcd_dist.Skel.Results.etcdBootCOff_realOf`, `etcd_putgetk_dist.member_bootK`, `v3rpc.raftLeaseRead_serverP`.
5. **Only a weaker premise (11).** The theorem takes an applier's contract as a hypothesis, and that contract now assumes more.
   `apply.chain_deleteRange`, `apply.chain_put`, `apply.chain_range`, `apply.chain_revoke`, `apply.chain_txn`, `apply_applier_kv_latest`, `apply_delete_range_latest`, `apply_lease_revoke_latest`, `apply_put_latest`, `apply_range_latest`, `apply_txn_latest`.
6. `v3rpc.clientPortTable.congr_simp`: generated by Lean, `irrUfIs` on neither side.

## New extension instances

Seven theorems gain `[HasExt reflectExt]` (coordinator-E, #91 8004250852: no sign-off needed): `apply_dispatch_kv_latest`,
`apply_uber_apply_kv_latest`, `apply_dispatch_admin`, `apply_uber_apply_admin_latest`, `apply_uber_revoke_latest`,
`apply.uberApplier.wp_dispatch`, `apply.uberApplier.wp_Apply`.

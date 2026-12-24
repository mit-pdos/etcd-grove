# The range request's premise: what changes, statement by statement (2026-12-23)

For the review of `p2-as-rangestr/2026-12-23` (#102 item 12; rulings 8003457023 and 8004514291: **approved**,
the whole list, the helper lemma and the three rows). Compared: the full builds of `0968f922040` (the base) and
`2e036c9e1d5`. `C` below is the conjunct `(∃ rc : EtcdPb.RangeReqC, EtcdPb.rangeReqRoC r rc)`.

## Method

1. Every constant of every module of both builds (37849 modules, 1024502 constants) is compared: its type, and a definition's body. Where they differ,
   `C` (exactly that term, under a `∗`) is deleted from the new one and the rest must equal the old one.
2. From the definitions that differ, the theorems whose statement reaches one, through definitions' bodies and never through proofs. Control: the same
   walk finds 139 theorems that reach `Robust`/`RobustWithAssumption`.

## Texts that change

Only `C` is added (once each):

| Declaration | Old | New |
|---|---|---|
| `RangeRequest.String.spec`, `RangeRequest.String.implSpec` (precondition) | `txn.rangeRequestIs r o` | `txn.rangeRequestIs r o ∗ C` |
| `EtcdServer.Range.spec` (precondition) | `txn.rangeRequestIs r o ∗ ⌜txn.validSortTarget o⌝` | `txn.rangeRequestIs r o ∗ C ∗ ⌜txn.validSortTarget o⌝` |
| `v3rpc.kvServer.Range.spec` (precondition) | `txn.rangeRequestIs r o ∗ ⌜A.pre (.range o)⌝` | `txn.rangeRequestIs r o ∗ C ∗ ⌜A.pre (.range o)⌝` |
| `v3rpc.kvRangeOk` (precondition) | `A.call ctx ∗ txn.rangeRequestIs r o ∗ ⌜rangeReqOk o ∧ A.pre (.range o)⌝` | `A.call ctx ∗ txn.rangeRequestIs r o ∗ C ∗ ⌜rangeReqOk o ∧ A.pre (.range o)⌝` |
| `v3rpc.range_end_to_endM`, `v3rpc.range_end_to_endNR` (precondition) | `txn.rangeRequestIs r o ∗ kvDepOwnM ...` | `txn.rangeRequestIs r o ∗ C ∗ kvDepOwnM ...` |
| `pbRangeRequest` (`recv r o`, what the receiver gets) | `txn.rangeRequestIs r o` | `txn.rangeRequestIs r o ∗ C` |
| `etcdhttp.healthReqIs_alloc` (a lemma's conclusion) | `txn.rangeRequestIs r (healthOp b)` | `txn.rangeRequestIs r (healthOp b) ∗ C` |

**Two are not exactly that:**

- `etcd_restart1.rangeRequestIs_alloc`, a lemma of the single-process restart examples about a request the program allocates: its conclusion gains `C`,
  and it gains the hypothesis `v.unknownFields' = slice.nil`, without which `C` cannot be had. Its three uses (the `check` proofs) discharge it.
- `pbRangeRequestT_reqSat._proof_1_2`, a term Lean generates inside the proof of `pbRangeRequestT_reqSat`, whose statement's text is unchanged.

## Theorems that change through a definition

Their own texts are the same; a definition they are written in has `C` more. **No theorem that states robustness is among them** (`etcd_safe`,
`etcd_safe_nocrash`, `k8s_robust`, `k8s_safe_nocrash` included).

The list given before the walk had eight theorems. It was made by reading, and was short: it named those that lose something for a caller of `Range`,
not all that reach a changed definition.

**65 theorems of linking modules reach the call contract** (`kvRangeOk`, `kvServer.Range.spec`, `EtcdServer.Range.spec`):

- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashDispatchLinked`: `CorruptionCheck.wp_NewMaintenanceServer_hash_handler`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegisteredLinked`: `CorruptionCheck.wp_ServeAt_maintenance`, `CorruptionCheck.wp_Server_maintenance`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintServiceLinked`: `etcd_dist.Serve_dist.servesOff_maintenance`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLinked`: `etcd_dist.Serve_dist.servesOff_law_holds`, `etcd_dist.Serve_dist.servesOff_law_holdsP`, `etcd_dist.Serve_dist.servesOff_registered`, `etcd_dist.Serve_dist.servesOff_with`, `etcd_dist.rsEnt_served`, `etcd_dist.watchEnt_served`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOnNCLinked`: `etcd_dist.Serve_dist.servesOnNC`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthRegistrationLinked`: `etcd_dist.Serve_dist.servesOnAt`
- `Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link`: `etcdstart.wp_Serve`
- `Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ServedLeaseLinked`: `etcdstart.kv_lease_served`, `etcdstart.kv_lease_served_false`, `etcdstart.kv_lease_served_go`, `etcdstart.kv_lease_served_go0`, `etcdstart.kv_lease_served_watch`
- `Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ServedLinked`: `etcdstart.kv_served`, `etcdstart.kv_served0`, `etcdstart.kv_servedNR`, `etcdstart.kv_servedNR_go`, `etcdstart.kv_servedNR_go0`, `etcdstart.kv_served_go`, `etcdstart.kv_served_go0`, `etcdstart.kv_served_tbl`, `etcdstart.kv_served_tbl0`, `etcdstart.kv_served_tblNR`, `etcdstart.kv_served_tblNR0`, `etcdstart.kv_served_tblNR_go`, `etcdstart.kv_served_tbl_go`
- `Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WatchServedLinked`: `etcdstart.kvWatch_served`, `etcdstart.kvWatch_served0`, `etcdstart.kvWatch_servedNR0`, `etcdstart.kvWatch_served_tbl`, `etcdstart.kvWatch_served_tbl0`, `etcdstart.kvWatch_served_tblNR`, `etcdstart.kvWatch_served_tblNR0`
- `Proof.go_etcd_io.etcd.client.v3.Results`: `client.kvServerAt_of_is`
- `Proof.go_etcd_io.etcd.server.v3.etcdserver.Link`: `EtcdServer.wp_Range`
- `Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Link`: `v3rpc.kvServer.wp_Compact`, `v3rpc.kvServer.wp_DeleteRange`, `v3rpc.kvServer.wp_Put`, `v3rpc.kvServer.wp_Range`, `v3rpc.kvServer.wp_RangeStream`, `v3rpc.kvServer.wp_Txn`, `v3rpc.wp_NewKVServer`, `v3rpc.wp_NewLeaseServer`, `v3rpc.wp_NewMaintenanceServer`, `v3rpc.wp_NewMaintenanceServer_hash`, `v3rpc.wp_NewQuotaKVServer`, `v3rpc.wp_NewQuotaLeaseServer`, `v3rpc.wp_Server`, `v3rpc.wp_Server_withMaintenance`, `v3rpc.wp_newHeader`
- `Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Results`: `v3rpc.clientPortTable_ok`, `v3rpc.clientPort_covered`, `v3rpc.client_port_mediated`, `v3rpc.deleteRange_handler`, `v3rpc.etcd_rsMethodOk`, `v3rpc.etcd_rs_served`, `v3rpc.etcd_rs_served_chain`, `v3rpc.put_handler`, `v3rpc.raftKV_serverM`, `v3rpc.range_handler`

**159 more reach only the wire model** `pbRangeRequest`, whose receiver gets `C` too; what a sender must give is unchanged:

- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.auth3.MainLinked`: `etcd_auth3.wp_barrier`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.authN.MainLinked`: `etcd_authN.wp_barrier`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.authlease.MainLinked`: `etcd_authlease.wp_absent`, `etcd_authlease.wp_barrier`, `etcd_authlease.wp_barriers`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.compactwatch.MainLinked`: `etcd_compactwatch.wp_checkCompactRev`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintCallerBridgeLinked`: `etcd_dist.maintAddrAt_calls`, `etcd_dist.maintNode_kvCalls`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMixedLinked`: `etcd_dist_client.maintWriterShare_calls`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistOffLinked`: `etcd_dist.Serve_dist.specCanonOffNone_of_kvNR`, `etcd_dist.Serve_dist.specOffN_of_kvNR`, `etcd_dist.Serve_dist.specOff_of_kvNR`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeKvNRLinked`: `etcd_dist.Serve_dist.kvNRim_law_of`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLinked`: `etcd_dist.kvEnts_served`, `etcd_dist.rangeDn_V`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOnNCLinked`: `etcd_dist.rangeRun_NC`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderDeleteLinked`: `etcd_dist_client.isContenderDeleteKV_of_km`, `etcd_dist_client.isContenderDeleteKV_of_km_preserving`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderGetLinked`: `etcd_dist_client.isQueueKV_of_km`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderTxnLinked`: `etcd_dist_client.isContenderTxnKV_of_km`, `etcd_dist_client.isContenderTxnKV_of_km_preserving`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthLinked`: `etcd_dist_client.wp_healthRound`, `etcd_dist_client.wp_revision`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MirrorLinked`: `etcd_dist_client.wp_mirrorCheck`, `etcd_dist_client.wp_mirrorRound`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingLinked`: `etcd_dist_client.wp_namingWrites`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.UnlockNetworkLinked`: `v3lock.unlockDeleteAt_of_km`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServeKVLinked`: `etcd_dist.authKVRuns_of_conv`, `etcd_dist.authKVRuns_of_server`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServeTableLinked`: `etcd_dist.authTable_served`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallDistLinked`: `etcd_txnlin.client_Delete_dist_law_holds`, `etcd_txnlin.client_Get_dist_law_holds`, `etcd_txnlin.client_List_dist_law_holds`, `etcd_txnlin.client_Put_dist_law_holds`, `etcd_txnlin.txn_Commit_dist_law_holds`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.partition.Link`: `etcd_partition.wp_Apply`, `etcd_partition.wp_Check`, `etcd_partition.wp_startCluster`, `etcd_partition.wp_writer`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.partition.WatchWritesLinked`: `etcd_partition.client_Put_km`, `etcd_partition.client_Put_km_law_holds`
- `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.txnlin.Link`: `etcd_txnlin.wp_Check`
- `Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.DistLinked`: `k8s_compactor.wp_NewOwn`, `k8s_compactor.wp_NewShared`, `k8s_compactor.wp_Sample`, `k8s_compactor.wp_WriterAt`
- `Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.MainLinked`: `k8s_compactor.wp_apiserver`, `k8s_compactor.wp_check`, `k8s_compactor.wp_ready`, `k8s_compactor.wp_startCluster`, `k8s_compactor.wp_writer`
- `Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.EtcdClientDistLinked`: `k8s.distEtcd_laws_law_holds`, `kubernetes.kvGetFuture_law_holds`
- `Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Link`: `k8s_etcd3.wp_newStore`, `k8s_etcd3.wp_seed`, `k8s_etcd3.wp_seedOne`
- `Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.MainLinked`: `k8s_etcd3.wp_startCluster`
- `Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.Link`: `etcd_auth.wp_Work`
- `Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.WorkCallsLinked`: `etcd_auth.then_commit_nested_refused`, `etcd_auth.then_commit_nested_refused_law_holds`, `etcd_auth.work_commit`, `etcd_auth.work_commit_law_holds`, `etcd_auth.work_delete`, `etcd_auth.work_delete_law_holds`, `etcd_auth.work_get`, `etcd_auth.work_get_law_holds`, `etcd_auth.work_put`, `etcd_auth.work_put_law_holds`
- `Proof.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.Link`: `cluster3.wp_StartCluster`, `cluster3.wp_StartMember`
- `Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link`: `etcdstart.wp_Writer`
- `Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallsLinked`: `etcd_txnlin.client_List_st`, `etcd_txnlin.client_List_st_law_holds`, `etcd_txnlin.txn_Commit_st`, `etcd_txnlin.txn_Commit_stW`, `etcd_txnlin.txn_Commit_stW_law_holds`, `etcd_txnlin.txn_Commit_st_law_holds`
- `Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Link`: `etcd_txnlin.wp_Apply`, `etcd_txnlin.wp_Call`, `etcd_txnlin.wp_call`, `etcd_txnlin.wp_callDel`, `etcd_txnlin.wp_callPut`, `etcd_txnlin.wp_callRange`, `etcd_txnlin.wp_callTxn`
- `Proof.go_etcd_io.etcd.cache.v3.Results`: `cache_end_to_end_client`, `cache_end_to_end_new`, `etcd_cache_served`
- `Proof.go_etcd_io.etcd.client.v3.KVRequestCodecOkLinked`: `pbRangeRequestU_codecOkE`
- `Proof.go_etcd_io.etcd.client.v3.KvNRRangeLinked`: `client.etcd_rangeHandlerNR`, `client.etcd_rangeMethodNRMd`, `client.etcd_rangeRunNRM`, `client.etcd_rangeRunNRV`
- `Proof.go_etcd_io.etcd.client.v3.KvStartedNRLinked`: `client.etcd_kv_served_withNR`, `client.etcd_kv_startedNR`, `client.etcd_kv_started_withNR`
- `Proof.go_etcd_io.etcd.client.v3.Link`: `client.kVClient.wp_Range`, `client.kVClient.wp_RangeStream`, `client.v3.kv.wp_Compact`, `client.v3.kv.wp_Delete`, `client.v3.kv.wp_Do`, `client.v3.kv.wp_Get`, `client.v3.kv.wp_GetStream`, `client.v3.kv.wp_Put`, `client.v3.retryKVClient.wp_Range`, `client.v3.txn.wp_Commit`
- `Proof.go_etcd_io.etcd.client.v3.Results`: `client.client_delete_any`, `client.client_delete_end_to_end`, `client.client_get_after_put`, `client.client_get_end_to_end`, `client.client_put_any`, `client.client_put_end_to_end`, `client.client_range_any`, `client.client_range_end_to_end`, `client.client_txn_any`, `client.client_txn_anyW`, `client.client_txn_end_to_end`, `client.etcd_kvRunOksM`, `client.etcd_kvRunOksV`, `client.etcd_kv_lease_served`, `client.etcd_kv_served`, `client.etcd_kv_servedM_with`, `client.etcd_kv_served_with`, `client.etcd_kv_started`, `client.etcd_kv_started_with`, `client.etcd_rangeHandlerM`, `client.etcd_rangeMethodMd`
- `Proof.go_etcd_io.etcd.client.v3.concurrency.FenceTxnLinked`: `concurrency.wp_fence_Commit`
- `Proof.go_etcd_io.etcd.client.v3.experimental.recipes.BarrierClearLinked`: `recipes.wp_Get_after_barrier`
- `Proof.go_etcd_io.etcd.client.v3.experimental.recipes.BarrierLogLinked`: `recipes.wp_Get_after_barrier_clear`, `recipes.wp_Get_after_barrier_log`
- `Proof.go_etcd_io.etcd.client.v3.experimental.recipes.PrefixClearLinked`: `recipes.wp_Get_prefix`
- `Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueTxnLinked`: `recipes.queueTxn_of_km`, `recipes.queue_commit_km`
- `Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RWMutexClearLinked`: `recipes.wp_Get_after_writer`
- `Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RecipeDeleteLinked`: `client.isEtcdDeleteKVTodo_of_keep`
- `Proof.go_etcd_io.etcd.client.v3.experimental.recipes.Results`: `recipes.recipes_client_of_km`, `recipes.recipes_kv_of_km`
- `Proof.go_etcd_io.etcd.client.v3.kubernetes.Link`: `kubernetes.Client.wp_Get`, `kubernetes.Client.wp_List`, `kubernetes.Client.wp_OptimisticDelete`, `kubernetes.Client.wp_OptimisticPut`
- `Proof.go_etcd_io.etcd.client.v3.mirror.Link`: `mirror.syncer.wp_SyncBase`, `mirror.v3.kv.wp_GetO`
- `Proof.go_etcd_io.etcd.client.v3.namespace.KVViewRawLinked`: `client.kvViewRaw_law_holds`
- `Proof.go_etcd_io.etcd.client.v3.naming.Link`: `naming.builder.wp_Build`, `naming.endpointManager.wp_AddEndpoint`, `naming.endpointManager.wp_DeleteEndpoint`, `naming.endpointManager.wp_List`, `naming.endpointManager.wp_NewWatchChannel`, `naming.endpointManager.wp_Update`
- `Proof.go_etcd_io.etcd.server.v3.etcdserver.Link`: `RangeRequest.wp_String`
- `Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Results`: `v3rpc.streamSpecOk_rsSpec`
- `Proof.k8s_io.apiserver.pkg.storage.etcd3.InProcLinked`: `k8s.inProcEtcd_laws_law_holds`
- `Proof.k8s_io.apiserver.pkg.storage.etcd3.Link`: `k8s.compactor.wp_getCompactRev`, `k8s.compactor.wp_runCompactLoop`, `k8s.compactor.wp_runWatchLoop`, `k8s.wp_Compact`, `k8s.wp_NewCompactor`, `k8s.wp_StartCompactorPerEndpoint`

## Rows

| Axiom | Old | New | Why |
|---|---|---|---|
| `RangeRequest.String.implOk` | 1560434394937218269 | 2063540803055602779 | the premise: it claims less |
| `pbRangeRequestT_reg` | 12617113888110351836 | 510104307286044570 | its text is unchanged; the model's `recv` gives `C`: it claims more, that a decoded request's unknown fields are well-formed (tested: `notes/axiom-review/string-unknown-fields.md`), as the other KV requests' do since B1 |
| `v3rpc.pbRangeRequestST_reg` | 16874518065227793199 | 13860007225111897965 | it claims what it did: the stream's model has its own `recv` (`txn.rangeRequestAt`), and takes only `send`, unchanged, from `pbRangeRequest`; the fingerprint moves because it names that definition |

No axiom is added or removed. The baseline and 19 collections hold these rows. The numbers are those of the build compared above. On lean `d02ec01eb7a` the
first is 7743149533547299360 (from 13693011680883724654): codex-1's `etcdserverpbDescs`, which its package-initialization fact reaches, changed (approved, #102 8005335195).

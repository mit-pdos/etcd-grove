# D5(d): the axioms `statusErrOk`'s `errReflOk` conjunct reaches, with direction (2026-11-29)

Upamanyu's condition D5(d) on the reflect extension (etcd-grove#40, 2026-11-28 23:19Z): before queueing, list
every axiom that `statusErrOk`'s new conjunct `errReflOk e` (`Proof/go_etcd_io/etcd/cache/v3/Base.lean`:
`errors.asModelled e.ty` and a Lean representation of `e.ty`) reaches, with direction, and have a fresh
`axiom`-skill reviewer confirm that the ones claiming more are true of Go.

**Method (mechanical, Lean).** `errreflok-d5d/Pol.lean` (run per `etc/proof_roots.py` lean-run group by
`errreflok-d5d/run.sh`, on the VM, at `reflect-ext/2026-11-28` pinned to Perennial `284d1037f`): for every
axiom of this repository's `Proof`/`Spec` modules whose statement reaches `errReflOk` through definitions'
bodies, the polarities of the occurrences, unfolding definitions: `+` positive (a stronger `errReflOk` makes
the axiom claim more: a post, or a capability the axiom gives its caller), `-` negative (claims less: a
precondition), `?` under a head the analysis does not interpret. Iris's `-∗`/`→` and Prop's `→` flip the
sign on their left; `∗ ∧ ∨ ∀ ∃ □ ▷ |==> |={E}=>`, big separating conjunctions and a WP's postcondition keep it.

**Result.** 68 axioms reach `errReflOk`; 35 of them have a positive occurrence (claim more). Every `?` is the
same site: an `isPkgInit` fact (the `*_is_pkg_init_inst` chain down to `rpctypes`' package fact
`rpctypesInit`, whose `errStringToError` values are `statusErrOk`); the analysis does not see through the
`IsPkgInit` instance's structure. In every axiom listed, `isPkgInit` occurs in a precondition (of the axiom, or of a triple its post
gives: `WithRequireLeader`; no initializer axiom is among them), so those occurrences claim less; and `rpctypes`' initializer is proved
(`rpctypes.wp_initialize'`), so the fact itself is a theorem.

The packet's reading of `ctxErrClient` (`statusErrOk err -∗ …` inside a precondition, so "claims more") is
reversed by the analysis where `ctxErrClient` is a precondition: its `statusErrOk` is on the left of the
continuation's wand, inside the context's `Err` spec the caller gives, so a stronger `statusErrOk` makes the
caller prove more (claims less). Where `ctxErrClient`/`ctxOk` of a *returned* context is in a post
(`tracing.Start`, the `*_dist` axioms' clients), it claims more: those sites are in the table.

| axiom | polarities | sites of the positive occurrences (the definitions above `statusErrOk`, innermost last) |
|---|---|---|
| `EtcdServer.leaseTimeToLive.wp_proof` | `+-?` | `applyErrIs < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk` |
| `EtcdServer.rangeStream.wp_proof` | `+-?` | `applyErrIs < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk` |
| `auth.NewAuthStore.wp_proof` | `+?` | `apply.authReqContract < applyErrIs < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk`; `apply.authReqContractN < applyErrIs < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk`; `apply.isAuthStore < applyErrIs < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk`; `authApplyErrIs < applyErrIs < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk` |
| `etcd_dist.NewServer_dist.wp_proof` | `+-?` | `apply.authReqContract < applyErrIs < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk`; `apply.authReqContractN < applyErrIs < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk`; `apply.isApplyLessor < applyErrIs < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk`; `apply.isAuthStore < applyErrIs < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+6 more) |
| `etcd_dist.RequestProgress_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+4 more) |
| `etcd_dist.Watch_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.Auth_AuthEnable_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.Auth_RoleAdd_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.Auth_RoleGrantPermission_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.Auth_UserAdd_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.Auth_UserGrantRole_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.KV_DeleteOn_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.KV_GetOn_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.KV_PutOn_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.Lease_GrantOn_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.Lease_LeasesOn_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.Lease_RevokeOn_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.Lease_TimeToLiveOn_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.New_user_dist.wp_proof` | `+-?` | `authObjAt < isEtcdConn < etcdInterceptorOk < go_etcd_io.etcd.cache.v3.statusErrOk`; `clientKVAt < isEtcdConn < etcdInterceptorOk < go_etcd_io.etcd.cache.v3.statusErrOk`; `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdStreamIcOk < streamIcOk < cliOpenErr < go_etcd_io.etcd.cache.v3.statusErrOk` (+4 more) |
| `etcd_dist.authd.Txn_CommitOn_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.authd.WatchOn_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.view.Client_LeaseLeases_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.view.Client_LeaseTimeToLive_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.view.Lease_GrantLive_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.view.Lease_Grant_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.view.Lease_LeasesGranted_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `etcd_dist.view.Lease_LeasesLive_dist.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOk < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkM < grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk`; `etcdInterceptorOkW < etcdInterceptorOkM < grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk` (+3 more) |
| `grpc.ClientConn.Invoke.wp_proof` | `+-` | `grpcInvokerOk < go_etcd_io.etcd.cache.v3.statusErrOk`; `grpcInvokerOk < grpcInvokerDone < go_etcd_io.etcd.cache.v3.statusErrOk` |
| `grpc.ClientConn.NewStream.wp_proof` | `+-` | `grpcStreamerOk < cliStreamErr < go_etcd_io.etcd.cache.v3.statusErrOk`; `grpcStreamerOk < cliStreamIs < cliStreamErr < go_etcd_io.etcd.cache.v3.statusErrOk` |
| `grpc_prometheus.ServerMetrics.StreamServerInterceptor.wp_proof` | `+-` | `srvStreamInterceptorOk < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk`; `srvStreamInterceptorOk < srvRawStreamIs < go_etcd_io.etcd.cache.v3.statusErrOk` |
| `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.wp_proof` | `+-` | `srvInterceptorOk < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk` |
| `leasehttp.RenewHTTP.wp_proof` | `+` | `applyErrIs < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk` |
| `proto.MarshalIRR.wp_proof` | `+` | `applyErrIs < go_etcd_io.etcd.cache.v3.srvErrOk < go_etcd_io.etcd.cache.v3.statusErrOk` |
| `tracing.Start.wp_proof` | `+-` | `ctxErrClient < go_etcd_io.etcd.cache.v3.statusErrOk`; `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk` |
| `withVersion.wp_proof` | `+-?` | `ctxOk < ctxErrs < ctxErrsErr < go_etcd_io.etcd.cache.v3.statusErrOk` |
| `Client.Close.wp_proof` | `?` |  |
| `EtcdServer.monitorClusterVersions.wp_proof` | `?` |  |
| `EtcdServer.monitorStorageVersion.wp_proof` | `?` |  |
| `NewRaftLoggerZap.wp_proof` | `?` |  |
| `WithRequireLeader.wp_proof` | `?` |  |
| `auth.authStore.AuthInfoFromTLS.wp_proof` | `?` |  |
| `auth.newTokenProviderJWT.wp_proof` | `?` |  |
| `auth.redactToken.wp_proof` | `?` |  |
| `bootstrap.wp_proofOne` | `?` |  |
| `bootstrap.wp_proofRestart` | `?` |  |
| `bootstrap.wp_proofUnserved` | `?` |  |
| `bootstrap.wp_proof_dist` | `?` |  |
| `context.WithCancelValCtx.wp_proof` | `?` |  |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | `?` |  |
| `etcd_dist.PeerServe_dist.wp_proof` | `?` |  |
| `etcd_dist.Serve_dist.wp_proof` | `?` |  |
| `etcd_noOtherRefusal` | `?` |  |
| `etcd_noRefusal` | `-?` |  |
| `grpc.Server.Serve.wp_proof` | `?` |  |
| `lease.Lease.expired.wp_proof` | `?` |  |
| `metrics.OperationLatencyTracker.Record.wp_proof` | `-` |  |
| `metrics.RecordEtcdRequest.wp_proof` | `-` |  |
| `schema.MustUnsafeGetAllLeases.wp_proof` | `?` |  |
| `schema.MustUnsafePutLease.wp_proof` | `?` |  |
| `schema.MustUnsafeSaveConfStateToBackend.wp_proof` | `?` |  |
| `schema.membershipBackend.MustReadMembersFromBackend.wp_proof` | `?` |  |
| `schema.membershipBackend.MustSaveMemberToBackend.wp_proof` | `?` |  |
| `storage.NewBackendQuota.wp_proof` | `?` |  |
| `storage.OpenBackend.wp_proof` | `?` |  |
| `txn.WarnOfExpensiveRequest.wp_proof` | `?` |  |
| `txn.WarnOfFailedRequest.wp_proof` | `?` |  |
| `v3alarm.NewAlarmStore.wp_proof` | `?` |  |
| `v3rpc.logUnaryRequestStats.wp_proof` | `?` |  |

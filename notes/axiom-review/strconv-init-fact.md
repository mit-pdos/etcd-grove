# `internal/strconv`'s package fact at the pin `1d74e75ce` (2026-12-23, #91 8013795732)

At `bb63cbb4a` the fact was `True`. It is now `internal.strconv.isInit`: `optimize` is `true`, `float64info` is a
`float64`'s format, `pow10Tab` has 696 entries, all read-only for good (`↦□`). Perennial's initializer proves it. The
trust baselines do not show the change: a fingerprint hashes this repository's definitions, not Perennial's.

79 of the 320 axioms reach the fact. `Signed.lean` (here) sorts them: it walks a statement with the sign of each position
(wands and entailments flip it; invariants, locks and unknown heads count as both), and records whether an
enclosing precondition already has the fact. **None returns the fact without having required it.**

| Where the fact is | Axioms |
|---|---|
| Only in a precondition, so the axiom assumes more | 63 (listed below) |
| In the postcondition; the server's `isPkgInit`, which has it, is required | 4: `bootstrap.wp_proof{One,Restart,Unserved,_dist}` |
| In the precondition, inside locks and invariants, beside the server's `isPkgInit` | 3: `EtcdServer.leaseTimeToLive.implOk`, `.implOk_peerProto`, `EtcdServer.monitorStorageVersion.implOk` |
| In the precondition of a callback or callee the axiom takes as a hypothesis, which its own precondition covers | 3: `etcdserver.init_0_implOk` (`MustRegister`), `rafthttp.addPeerToProber.implOk` (`histVecOk`), `grpc.ClientConn.Invoke.wp_proof` (`grpcPeerBuf`, in the interceptor's contract) |
| In a registry equation | 6: raxos's `pb*T_reqReg`/`pb*T_repReg` |

- The four `bootstrap` axioms also take net/http's specs at every reading `Q` as hypotheses, and those have an `isPkgInit` in
  their preconditions. Those are easier to meet than before; the server's `isPkgInit` has the fact there too.
- **The raxos equations** say that the opaque registry holds a given model at a message type. The fact is in the model's `send`
  only (`emptySend`, `decsSend`, ...: `isPkgInit` of `src`), which the sender gives and gets back; no `recv` has it. A sender must
  have the fact; a receiver gains nothing. The equations stay consistent (`grpcReqModelOf.interp`/`grpcRepModelOf.interp`).

**`bootstrapContract`.** `k8s_robust_single_process` assumes it, and its post returned the fact unasked. It now requires the
server's `isPkgInit`. `BootEntail.lean` (here; axioms `propext`, `Classical.choice`, `Quot.sound` only) proves that the
contract without the premise gives the new one, that the server's `isPkgInit` gives the three facts, and that the new contract
gives itself with them added to its post. Not proved in Lean: that the copies of the fact inside `bootOk`'s locks and invariants
add nothing either. The walk shows each of them under the required `isPkgInit`, and an invariant's body may be exchanged for
one that is equivalent given a persistent fact in hand.

Axioms with the fact in a precondition only: `AlarmMember.String.implOk`, `DescribeConfChange.wp_proof`, `EtcdServer.monitorClusterVersions.implOk`, `RangeRequest.String.implOk`, `apimeta.GetItemsPtr.implOk`, `appslisters.wp_Errorf_labelArgs`, `auth.authStore.AuthInfoFromTLS.implOk`, `auth.newTokenProviderJWT.implOk`, `auth.redactToken.implOk`, `auth.tokenSimple.genTokenPrefix.implOk`, `bcrypt.CompareHashAndPassword.implOk`, `bcrypt.GenerateFromPassword.implOk`, `bridge.New.wp_proof`, `bridge.bridge.Blackhole.wp_proof`, `bridge.bridge.DropConnections.wp_proof`, `bridge.bridge.Unblackhole.wp_proof`, `cache.wp_Errorf_setArgs`, `context.WithCancelValCtx.wp_core`, `conversion.EnforcePtr.implOk`, `fmt.Sscanf.implOk`, `fmt.SscanfWalName.implOk`, `github_com.rs.zerolog.Event.Float64.wp_proof`, `github_com.rs.zerolog.Event.Msg.wp_proof`, `grpc.ClientConn.NewStream.wp_proof`, `grpc.Server.Serve.wp_proof`, `grpc.WithKeepaliveParams.wp_proof`, `http.ClientGet_implOk`, `http.Serve_implOk`, `http.URLString_okP`, `leasehttp.ClientDo.implOk`, `membership.RaftCluster.String.implOk`, `meta.SetList.implOk_objList`, `net.http.ReadResponse.wp_proof_resp`, `net.http.Serve.wp_proof`, `net.http.ServeMux.ServeHTTP.wp_proof`, `netutil.normalizeHost.implOk`, `os.signal.Notify.implOkQuietSigs`, `os.signal.Notify.implOkUsr1Sigs`, `prometheus.CounterVec.With.implOk`, `prometheus.CounterVec.WithLabelValues.implOk`, `prometheus.GaugeVec.With.implOk`, `prometheus.GaugeVec.WithLabelValues.implOk`, `prometheus.HistogramVec.WithLabelValues.implOk`, `prometheus.NewCounter.implOk`, `raftpb.ConfState.String.implOk`, `raxos.hyp.fmt.Println.implOk`, `reflect.Append.wp_proof`, `reflect.Copy.implOk`, `reflect.MakeSlice.wp_proof`, `reflect.New.wp_proof`, `reflect.Value.Set.wp_proof`, `reflect.Zero.wp_proof`, `reflect.rtype.String.implOk`, `semver.NewVersion.implOk`, `snap.Snapshotter.ReleaseSnapDBs.implOk`, `storage.NewBackendQuota.wp_proof`, `transport.NewTimeoutTransport.implOk`, `txn.WarnOfExpensiveRequest.implOk`, `txn.WarnOfFailedRequest.implOk`, `txnRequestStringer.String.implOk`, `types.NewURLs.implOk`, `v3rpc.logUnaryRequestStats.implOk`, `zap.Stack.implOk`.

# Request: a model of `net.ListenConfig.Listen`

A trusted change to the model of `net` (`models/net/model.go`), offered alone. Nothing here is approved, and no baseline is updated.

**What for.** The deployment is to run etcd's own `etcdmain.Main`. At every start `embed.configurePeerListeners` opens the peer listener with a read and a write timeout, so
`transport.newListener` (`client/pkg/transport/listener.go`) takes its timeout case, whose `newKeepAliveListener(&lnOpts.ListenConfig, addr)` calls
`cfg.Listen(context.TODO(), "tcp", addr)`. The configuration is the zero one: `Control` is set only with `--socket-reuse-port` or `--socket-reuse-address`, which the deployment does not
pass. The client listener has no timeout and calls `net.Listen`.

**Why the existing lemmas are not enough.** `net` translates the type `ListenConfig` and the function `Listen`, not the method: `ListenConfig.TypeAssumptions` has no field that unfolds
`go!"Listen"`, so a program that calls the method has no step the proof rules know. The smallest one:

```go
func main() {
	var lc net.ListenConfig
	l, err := lc.Listen(context.Background(), "tcp", "127.0.0.1:2380")
	...
}
```

`net.Listen` is already modelled, and in Go it *is* this method on the zero configuration (`dial.go`: `var lc ListenConfig; return lc.Listen(context.Background(), network, address)`).

## The change

`models/net/model.go`, new:

```go
// MODEL: ListenConfig.Listen (dial.go) of a configuration with no Control function: Listen's model, of
// which Go's body is this method on the zero ListenConfig. The other fields change nothing the model
// says: KeepAlive and KeepAliveConfig are options set on the accepted connections (D24), mptcpStatus
// chooses the socket's protocol, and the listener is a *TCPListener either way. A Control function would run
// between socket(2) and bind(2): not modelled (stuck). The context is read only to look a host name up
// (lookupIPAddr returns before it for an IP literal), so with a host name Go's result depends on it (a
// cancelled one gives an error, a nil one panics); at such an address, as at every one that is not a
// literal's or an empty host's, the extension's Listen panics (listenOk; the builtin panic, not recoverable), so
// no proof covers the call. A nil lc panics; Go returns a bad address's error first.
func (lc *ListenConfig) Listen(ctx context.Context, network, address string) (Listener, error) {
	if lc.Control != nil {
		stuck()
	}
	return Listen(network, address)
}
```

`Net/Code/net.toml` (and `KvRaft/Code/net.toml`, the same model translated for that part): `ListenConfig.Listen` in `translate` and in `replaces`. In the generated `net`
this adds `ListenConfig.Listen.impl` and two fields of type assumptions: the method of `*ListenConfig`, and the method `*sysListener` gets by embedding it.

`extListen`, the stub that stands for the extension when the model is *run* as Go code, called the method that is now replaced, so it would call itself. It now has the body of Go's method
written out for `"tcp"` and the zero configuration. No proof sees it.

Not trusted: the spec `ListenConfig.Listen.spec` (`Net/Spec/net/ListenConfig__Listen.lean`), `net.Listen`'s with the configuration readable and its `Control` nil, is proved from
`net.Listen.spec`. The proof is in no `Link.lean` yet, so `etc/tcb-report.py` does not count it; it builds with the tree.

## Why it is faithful

| what differs from `net.Listen` | the model | Go |
|---|---|---|
| `Control` set | stuck: no proof covers it | runs between `socket(2)` and `bind(2)` |
| `KeepAlive`, `KeepAliveConfig` | ignored | socket options of accepted connections, which the model already leaves out (decision D24) |
| Multipath TCP | ignored | chooses the socket's protocol; the listener is a `*TCPListener` either way |
| the context, address a literal or an empty host | ignored | not read: `lookupIPAddr` returns before it |
| the context, any other host | the extension's `Listen` panics at the address: no proof covers it | a cancelled context gives an error, a nil one panics |
| a nil `*ListenConfig` | panics | panics, except that a bad address's error is returned first |
| a network other than `tcp`, `tcp4` | stuck, as `net.Listen`'s | an error, or a listener of another kind |

**Evidence.** `lc_test.go` beside this file (go test -race -count 3 passes): three contexts (nil, background, cancelled), seven configurations (extreme keep-alives, Multipath TCP on and off), `tcp` and
`tcp4`, three addresses: always a `*net.TCPListener` that accepts and reads; with the address in use, always the `*net.OpError` of `net.Listen`. A reviewer who did not write the
change measured the rows on nil configurations, host names, bad addresses, other networks and `Control`, and found the model sound with the limits above.

## What a reviewer could attack

1. A field of `ListenConfig` that changes what the listener or a connection *does*, not just its options. We found none by reading `dial.go` and `tcpsock_posix.go` of go1.27.
2. The context being read for a literal address. The test covers nil and cancelled contexts.
3. The error's text and fields: compared with `net.Listen`'s for the address in use only.

## Trust rows

Measured on lean `059f5df185e` (full build passes; `etc/gates.sh` fails only at `tcb` and 31 collections): **71 axioms change fingerprint, none is added or removed, and no axiom's own text changes.** For each
of them the only definition that enters is `ListenConfig.Listen.impl`, through `net`'s class of assumptions, which now holds the method's body; nothing leaves.

**The top-level theorems.** The statements of `etcd_robust`, `etcd_robust_nocrash` and `k8s_robust` all reach the new body: they take the programs' classes of assumptions, which hold `net`'s, which holds it
(`Closure.lean` beside this file walks every constant of a statement and prints the path). So do 52, 52 and 53 of the axioms they rest on (197, 197, 215). No program of the three calls the method today, by
the text of the translations: its only caller is transport's `newKeepAliveListener`. (The first version of this file, `c315775cdae`, said that no statement reaches it. That was wrong.)

| axiom | old | new |
|---|---|---|
| `AlarmMember.String.implOk` | 15783529964891505652 | 4153566087764487178 |
| `EtcdServer.leaseTimeToLive.implOk` | 193657149625632810 | 562799841390853512 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 12843284939884407678 | 6070453211658466008 |
| `EtcdServer.monitorClusterVersions.implOk` | 6337268026997700240 | 11058153300220104826 |
| `EtcdServer.monitorStorageVersion.implOk` | 474350377116055540 | 13087622604635502738 |
| `Perennial.net.http.ReadResponse.wp_proof_resp` | 1745771760898444178 | 1677097414588235752 |
| `Perennial.net.http.Serve.wp_proof` | 15945586030356890147 | 12843049857020173301 |
| `Perennial.net.http.ServeMux.ServeHTTP.wp_proof` | 413614338830422995 | 14503581444787496453 |
| `Perennial.raxos.msg.pbDecideRequestT_reqReg` | 8581558407322868207 | 3452945385136756941 |
| `Perennial.raxos.msg.pbDecideResponseT_repReg` | 273211727280347317 | 3263506853543830847 |
| `Perennial.raxos.msg.pbDecisionsT_reqReg` | 8287145538462714934 | 18323835966297996940 |
| `Perennial.raxos.msg.pbEmptyT_repReg` | 13579597550538414580 | 16198296099455636570 |
| `Perennial.raxos.msg.pbProposerMessageT_reqReg` | 19186446322707045 | 7175381933004338731 |
| `Perennial.raxos.msg.pbRecorderResponseT_repReg` | 15859401411486753477 | 15366466054963099059 |
| `RangeRequest.String.implOk` | 5980989481163292013 | 8613621616920804111 |
| `auth.authStore.AuthInfoFromTLS.implOk` | 15075413939308232766 | 5345834960214208624 |
| `auth.newTokenProviderJWT.implOk` | 6500512556382501624 | 17559607814752875582 |
| `auth.redactToken.implOk` | 9062254670330076454 | 1111438808053208380 |
| `bootstrap.wp_proofOne` | 6815657082660583030 | 7049353838765356192 |
| `bootstrap.wp_proofRestart` | 10609099238804917318 | 7956778812247185192 |
| `bootstrap.wp_proofUnserved` | 13224778851197382811 | 11722899802381366169 |
| `bootstrap.wp_proof_dist` | 5055480188505615090 | 2354873459374503380 |
| `bridge.New.wp_proof` | 6414443737178495962 | 1863196783440340688 |
| `bridge.bridge.Blackhole.wp_proof` | 6369047951511818993 | 770540434260641535 |
| `bridge.bridge.DropConnections.wp_proof` | 10451674513830827831 | 9600228635231211649 |
| `bridge.bridge.Unblackhole.wp_proof` | 1835071583338544369 | 12072294948093506563 |
| `grpc.ClientConn.Invoke.wp_proof` | 17541209895740511848 | 2613544441905344730 |
| `grpc.ClientConn.NewStream.wp_proof` | 6539289316462539267 | 1197146708244412117 |
| `grpc.Server.Serve.wp_proof` | 6778123118267202949 | 17989039479268252451 |
| `grpc.WithKeepaliveParams.wp_proof` | 1286529530176857351 | 10263676317776757481 |
| `grpc_prometheus.NewServerMetrics.implOk` | 3888119514242489233 | 7314644580241853003 |
| `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk` | 7777361375706003256 | 3287134036245421722 |
| `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk` | 3997625729784311470 | 11130426149662929912 |
| `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk` | 7063795926596824752 | 9046344212650705058 |
| `http.ClientGet_implOk` | 5814865844614668936 | 5628895879501706006 |
| `http.CloseIdleConnections_implOk` | 16665761717057829270 | 7120860039180839044 |
| `http.Error_implOk` | 6538480867197856083 | 403591229670856365 |
| `http.Flush_implOk` | 2652189255432775493 | 13398425190700187147 |
| `http.HandleFunc_implOk` | 8747592970925101503 | 14291440991422679145 |
| `http.Handle_implOk` | 11107775038705978089 | 10236237202036630231 |
| `http.NewRequest_implOk` | 6007277827789028351 | 16986684241115993425 |
| `http.NewServeMux_implOk` | 8545020425269532568 | 2071974602501562822 |
| `http.ReqBodyClose_implOk` | 1319272778470756329 | 13258315521476127491 |
| `http.ReqContext_implOk` | 14380580897089304657 | 9046555226909406111 |
| `http.RespCloseAny_implOk` | 8380185000277107222 | 5848732112456619352 |
| `http.RespClose_implOk` | 11140614294490959366 | 2044752997387069568 |
| `http.RespHeader_implOk` | 9510834049192111688 | 15989795122655364854 |
| `http.Serve_implOk` | 522160947059517403 | 15945776454333528693 |
| `http.WithContext_implOk` | 16070133181882472722 | 10522055627313844480 |
| `http.bodyRead_implOk` | 1667472536216908274 | 3481842647226686184 |
| `http.bodyStreamRead_implOk` | 7958119029836722060 | 11829780451566150758 |
| `http.mux_handlerOk_okP` | 367418803936108946 | 7585773588232896080 |
| `http.requestTooLarge_implOk` | 1555857578431230772 | 8116286070759679842 |
| `http.respRead_implOk` | 13117594921806382141 | 7844763673896109731 |
| `http.respWriteHeader_implOk` | 10693027761194224699 | 12579678681462232713 |
| `http.respWrite_implOk` | 1928188100908996117 | 128664009520465231 |
| `leasehttp.ClientDo.implOk` | 13607510879857225727 | 9181599546690636761 |
| `membership.RaftCluster.String.implOk` | 16626511724129195254 | 11999329785342628608 |
| `netutil.normalizeHost.implOk` | 10665481125517251591 | 14153191260175186377 |
| `otelgrpc.NewServerHandler.implOk` | 2851230818501681631 | 16076710085786336017 |
| `pbTxnRequestT_reg` | 13840729192601575774 | 17459236498281374192 |
| `probing.NewHandler.implOk` | 18347810541444183883 | 5587836977584508985 |
| `rafthttp.addPeerToProber.implOk` | 7752045336628765954 | 6891682776580974296 |
| `storage.NewBackendQuota.wp_proof` | 11561677301911437554 | 4563378051661635016 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 17001767069825181003 | 12712999298254587765 |
| `streamKeyFromCtx.implOk` | 1132776832556162526 | 11919462996692627956 |
| `transport.NewTimeoutTransport.implOk` | 11137816158578094010 | 2835604643446608708 |
| `txn.WarnOfExpensiveRequest.implOk` | 8761204170492549589 | 6896186580203070419 |
| `txn.WarnOfFailedRequest.implOk` | 15490797020344157899 | 168075709228265057 |
| `txnRequestStringer.String.implOk` | 9699837675424183392 | 15249273666133943786 |
| `v3rpc.logUnaryRequestStats.implOk` | 17864356087311125203 | 12634106637551569077 |

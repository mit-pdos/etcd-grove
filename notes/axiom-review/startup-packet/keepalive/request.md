# A gRPC server with etcd's keepalive option

Status: a proposal. Nothing is on the branch. Patches: `partA.patch`, `partB.patch` (apply on `p2-su-peers` `ee04719f8fe`, in either order).

## Why

`Etcd.serveClients` builds its gRPC server with `grpc.KeepaliveParams({Time: 2h, Timeout: 20s})`. `grpc.NewServer.spec` takes no such option, so the
server of the real `etcd` has no spec. The programs over `etcdstart.Serve` do not pass the option.

## The Go code

- `server/embed/etcd.go:782-788` passes the option when both durations are above zero. The deployment gives no `--grpc-keepalive-*` flag, so they are
  the defaults, 2h and 20s (`server/embed/config.go:68-69`, `512-513`).
- grpc-go v1.84.0, `server.go:337-345`: `KeepaliveParams` raises a `Time` above zero and below `internal.KeepaliveMinServerPingTime` to that minimum, then sets
  `o.keepaliveParams`. `server.go:1038` passes the field to the transport. Those are its only uses in the server.
- `internal/transport/http2_server.go:226-243`: the transport replaces each zero field by its default. `defaults.go:35-39`: `Time` 2 hours, `Timeout`
  20 seconds, the three others infinity. So all zero and `{Time: 2h, Timeout: 20s}` give the same parameters.
- Everything the connection reads later is that filled-in copy, `t.kp` (`http2_server.go:273`, `1208-1279`).
- `internal/internal.go:46`: `KeepaliveMinServerPingTime = time.Second`. Only a grpc test writes it (`test/channelz_test.go:1379-1380`); etcd does not.

Checked by running grpc's own code: `NewServerTransport` with zero parameters and with etcd's stores equal `kp` (`gotest.log`; the test is
`grpc/internal/transport/zz_kp_test.go` here).

In our model (`models/grpc/server.go:173, 340-347`) the field is only written. No model code reads it, `Serve` included.

## Part A: the option

`Proof/google_golang_org/grpc/InvGrpcServer.lean`. New value and new kind:

    def srvKeepalive2h : ServerParameters :=
      { MaxConnectionIdle' := W64 0, MaxConnectionAge' := W64 0, MaxConnectionAgeGrace' := W64 0,
        Time' := W64 7200000000000, Timeout' := W64 20000000000 }

    SrvOptKind: | keepalive
    srvOptFnOk f .keepalive: the closure turns `p |-> so` into `p |-> { so with keepaliveParams' := srvKeepalive2h }`

`srvConnOptsAs so dso`, which `srvOptsIs` states of a built server:

    old:  so.keepaliveParams' = dso.keepaliveParams' /\ ...
    new:  (so.keepaliveParams' = dso.keepaliveParams' \/ so.keepaliveParams' = srvKeepalive2h) /\ ...

The buffer sizes are as before. No other parameters are let in: some panic on a connection's goroutine (`MaxConnectionAge` negative or 1 to 9 ns, `getJitter`).

Not trusted, in the same patch: `NewServer`'s proof with the new kind, and `grpcSrvOpt_keepalive` (the option `KeepaliveParams` returns for these parameters is of the kind).

**Rows: 2 axioms change meaning, none is added or removed.**

- `grpc.Server.Serve.wp_proof`: it now also covers a server with these parameters.
- `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk`: it takes a built server, and only calls `GetServiceInfo` on it, which does not read the options.

## Part B: the minimum ping time

`KeepaliveParams` reads `internal.KeepaliveMinServerPingTime`. Its spec takes the value as a premise, which nothing gives: the initializer's proof drops the cell.
Part B keeps it in `internal`'s package fact, as `UserSetDefaultScheme` is kept.

`internalInit` (`Proof/go_etcd_io/etcd/cache/v3/Base.lean`):

    old:  ... * UserSetDefaultScheme |->[] false
    new:  ... * UserSetDefaultScheme |->[] false * KeepaliveMinServerPingTime |->[] W64 1000000000

The initializer's proof still proves the whole fact (`ipersist HKeepaliveMinServerPingTime`, through `etc/gen-init.py`), so this adds no assumption.

**Rows: 30 axioms change meaning, none is added or removed.** Their statements are unchanged; `internalInit` is a definition they reach (I take it to be through a package's initialization premise, not checked one by one):

- `AlarmMember.String.implOk`
- `EtcdServer.leaseTimeToLive.implOk`
- `EtcdServer.leaseTimeToLive.implOk_peerProto`
- `EtcdServer.monitorClusterVersions.implOk`
- `EtcdServer.monitorStorageVersion.implOk`
- `Perennial.raxos.msg.pbDecideRequestT_reqReg`
- `Perennial.raxos.msg.pbDecideResponseT_repReg`
- `Perennial.raxos.msg.pbDecisionsT_reqReg`
- `Perennial.raxos.msg.pbEmptyT_repReg`
- `Perennial.raxos.msg.pbProposerMessageT_reqReg`
- `Perennial.raxos.msg.pbRecorderResponseT_repReg`
- `RangeRequest.String.implOk`
- `auth.authStore.AuthInfoFromTLS.implOk`
- `auth.newTokenProviderJWT.implOk`
- `auth.redactToken.implOk`
- `auth.tokenSimple.genTokenPrefix.implOk`
- `bootstrap.wp_proofOne`
- `bootstrap.wp_proofRestart`
- `bootstrap.wp_proofUnserved`
- `bootstrap.wp_proof_dist`
- `context.WithCancelValCtx.wp_core`
- `grpc.ClientConn.Invoke.wp_proof`
- `grpc.ClientConn.NewStream.wp_proof`
- `grpc.Server.Serve.wp_proof`
- `grpc.WithKeepaliveParams.wp_proof`
- `storage.NewBackendQuota.wp_proof`
- `txn.WarnOfExpensiveRequest.implOk`
- `txn.WarnOfFailedRequest.implOk`
- `txnRequestStringer.String.implOk`
- `v3rpc.logUnaryRequestStats.implOk`

## Measured

Each part alone on `ee04719f8fe`: full `lake build` (passes), then `etc/gates.sh`, all `tcb:` lines compared with the same run of `ee04719f8fe` (`cmp-A.txt`, `cmp-B.txt`).
`grpc.Server.Serve.wp_proof` is in both sets, so both parts together would move 31 axioms; that number is the union, the two were not measured together.
All 31 already differ from the committed baseline on this branch. The gates exit 1 with and without the parts, for the same failures.

## Other users

The full builds pass, so every user of `srvOptsIs`, `srvConnOptsAs` and `NewServer.spec` still proves with no change outside the patch.

With both parts, `KeepaliveParams` at etcd's parameters gives an option `NewServer` takes, from the packages' initialization alone (`Use.lean`, checked, no axiom of ours).

## Still to do after approval

`v3rpc.Server.spec` takes neutral options only. It is proved, not trusted; its premise and proof must be widened to the new kind before `serve` can use it.

## Part C (follow-up, no trusted change; applies after part A, on commit 6a1e2fb28c9 or later)
`partC.patch` adds one linking file, `embed/ServerOptsLinked.lean`: `v3rpc.Server`'s contract for the options `serveClients` passes, `embed.wp_Server_clientOpts`.
It is short because `v3rpc.Server`'s spec on the branch now takes any options that add no interceptor, and the old spec is an instance of it.
It builds on top of part A. The full build and the gates were not run on it.

## Part D (follow-up, no trusted change; applies after parts A, B and C, on commit c2301f38068 or later)
`partD.patch` adds one linking file, `crash/m1/MemberClientsKeepaliveLinked.lean`: `Stage1.serveClients_linkedKeepalive`, a member's `serveClients`
without the two hypotheses about the option (`v3rpc.Server` with the option, `grpc.KeepaliveParams.lawDefaults`). Part A and C prove the first, part B the second.
It builds with its imports over parts A, B and C together (`partD.out`, axioms in `axD.out`). The full build and the gates were not run on it.

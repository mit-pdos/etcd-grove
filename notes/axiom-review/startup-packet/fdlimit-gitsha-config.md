# Request: three changes to trusted code for etcd's own start-up path

Nothing here is approved, pushed or landed. Branch `p2-su-batch/2026-12-24`, worktree `/shared/etcd-grove-wt/p2-su-batch`, on `p2-su-start` at `760851ba002`.
That base already carries earlier changes that are not in the baseline: 81 trust rows. This request is measured against it.

| Item | Commit | Enters the three statements? |
|---|---|---|
| 1. `FDLimit`'s model bounded below 2^31 | `7cc99e7868d` | **Yes, and it removes runs** |
| 2. `version.GitSHA` in the `version` package's fact | `d4c5232bbb7` | No |
| 3. Configuration lines | `17efb14beca` | In part: 18 constants that their programs never call |

The three statements are `etcd_robust`, `etcd_robust_nocrash` and `k8s_robust`. No item adds an axiom, a `sorry` or a hypothesis to them.
Three more commits hold proofs only. They are not part of what we ask approval for.

**Please decide item 1 with care.** It is the only item that changes what the three theorems say.

## 1. `FDLimit`'s model bounded below 2^31

**File**: `TrustedCode/go_etcd_io/etcd/pkg/v3/runtime.lean`, `FDLimit.impl`. The rest of the function is unchanged.

Old:
```lean
    if: "e" =⟨go.uintptr⟩ #(W64 0) then (ArbitraryInt, #GoInterface.nil)
```
New:
```lean
    if: "e" =⟨go.uintptr⟩ #(W64 0) then
      let: "n" := ArbitraryInt in
      ((if: "n" <⟨go.uint64⟩ #(W64 (2 ^ 31)) then "n" else #(W64 0)), #GoInterface.nil)
```
Old text of its comment:
```
the kernel wrote, any `uint64` (`RLIM_INFINITY` among them): the model's `(n, nil)` for any `n`; and
```
New text of its comment:
```
the kernel wrote, below `2 ^ 31`: the model's `(n, nil)`, for any such `n` (an arbitrary number that is
not one gives the limit `0`, which is one). **The model has no run with a limit of `2 ^ 31` or more**, so a
theorem about a program that calls `FDLimit` says nothing of such a run. Linux has none (v7.0):
`do_prlimit` (`kernel/sys.c`) refuses a hard limit above `fs.nr_open` with `EPERM`, whatever the caller's
privileges, and a soft limit above the hard one; `fs.nr_open` is one number for the whole machine, containers
included, at most `sysctl_nr_open_max` (`fs/file.c`), `INT_MAX` rounded down to a multiple of 64. And
```

**Reason.** `configureClientListeners` makes a channel with room for `limit - 150` connections. The proof needs a limit below 2^32 + 150.
With the old model that is false, so `embed.StartEtcd`'s linked theorem had a false hypothesis and said nothing.

**What it removes.** Yes, it removes executions from the programs that all three statements are about.
Each member runs `examples/etcd/dist/server`. That calls `EtcdServer.Start`, which starts `monitorFileDescriptor`.
`monitorFileDescriptor` calls `FDLimit` when it starts and then every 10 minutes, each time `FDUsage` succeeds.
**With this change the three theorems say nothing about a run in which the limit on open files is 2^31 or more.**
It adds no run: 0 was already a possible limit.
In these programs the limit is only written to a gauge, compared with the usage, and logged.
The `expvar` entry `file_descriptor_limit` also calls `FDLimit`, but the model of that `init` does nothing, before and after.

**Why Linux has no such run** (checked in the sources of v7.0, the target configuration):
- `kernel/sys.c`, `do_prlimit`: a new hard limit above `sysctl_nr_open` gives `EPERM`; a soft limit above the hard one gives `EINVAL`. No privilege is consulted for either test. `CAP_SYS_RESOURCE` only allows raising the hard limit, up to `fs.nr_open`.
- `fs/file.c`: `sysctl_nr_open_max` is `INT_MAX` rounded down to a multiple of 64, which is 2147483584 = 2^31 - 64.
- `fs/file_table.c` and `kernel/sysctl.c`: writing a larger `fs.nr_open` gives `ERANGE`.
- Containers: `sysctl_nr_open` is one global variable, not one per namespace. `do_prlimit` checks it for every process.
- Lowering `fs.nr_open` later does not matter: a limit set earlier was still at most 2^31 - 64.
- Other writers: we searched all `.c`, `.h` and `.rs` files outside `tools/` and `samples/` for writes to a process's limits. Those that reach this limit are `fork`, which copies it, and AppArmor and SELinux, which only take a minimum with the hard limit. The first process starts at 1024 and 4096.

**Measured** (each try in a child process; no system-wide setting changed; `setnofile.py`):

| Machine | limit 2147483584 | 2147483585, 2^31 - 1, 2^31, 2^32, 2^64 - 1 |
|---|---|---|
| Build VM, root, kernel 7.0.0-1021-gcp, `fs.nr_open` = 2147483584 | accepted, read back as 2147483584 | `EPERM`, limit unchanged |
| This machine, root in a container with its own user ids, kernel 7.3.5, same `fs.nr_open` | `EPERM`, limit unchanged | `EPERM`, limit unchanged |

The VM shows the exact boundary. This machine does not: its root may not raise a hard limit at all, so every try fails for that reason.

**What could go wrong.** The bound is a fact about Linux, not about Go or etcd. It would be false:
- on another kernel, or a later Linux that raises `sysctl_nr_open_max`;
- under a sandbox that answers the system call itself (gVisor, `ptrace`, seccomp notification);
- with a kernel module that writes the limit directly.

None of these is the target configuration.

**Rows**: this item alone moves 9 (marked in the table below). All 9 had moved before.

## 2. `version.GitSHA` in the `version` package's fact

**File**: `Proof/go_etcd_io/etcd/api/v3/version/PkgInit.lean`, `isPkgInit_inst`.

Old last line:
```lean
    (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av))
```
New last lines:
```lean
    (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av) ∗
    (∃ gs : GoString, globalAddr go_etcd_io.etcd.api.v3.version.GitSHA ↦□ gs))
```
**Reason.** `embed`'s `print` logs `version.GitSHA`. The fact did not say that the variable holds a string.

**Evidence.** The package's generated initializer proof establishes the new line. `etc/gen-init.py` gains one step for it.
No Go code in etcd assigns `GitSHA` after its initializer. The build script may set its text at link time. The fact says only "some string", so it holds either way.

**What could go wrong.** The fact is part of the premises of axioms, so their meaning changes with it.
If the new line were false, a proof could use it wrongly. It is proved, not assumed, and it holds in every run once the package is initialized.
The commit also repairs 16 proofs that spell the fact out, and removes `version.GitSHA.law`.

**Rows**: 16. One is new: the axiom on `etcdserver`'s first `init`, which has this fact as a premise.

## 3. Configuration lines

Each line makes Goose translate a function's own body in place of its name only. The Go code is unchanged. `etc/goose.py` wrote the `.lean` files.

| File under `Code/` | Old text | New text | Called by |
|---|---|---|---|
| `go_uber_org/zap.toml` | `"SugaredLogger.Errorf"]` | `"SugaredLogger.Errorf",` `"Logger.Sync"]` | `Etcd.Close` |
| `go_etcd_io/etcd/server/v3/verify.toml` | `"VerifyIfEnabled"]` | `"VerifyIfEnabled", "MustVerifyIfEnabled"]` | `Etcd.Close` |
| `go_etcd_io/etcd/client/v3.toml` | `"Client.GetLogger",` | `"Client.GetLogger",` `"NewCtxClient", "Option", "WithZapLogger", "NewKVFromKVClient", "NewMaintenanceFromMaintenanceClient",` `"NewClusterFromClusterClient", "NewAuthFromAuthClient",` | `v3client.New`, called while serving clients |
| `go_etcd_io/etcd/server/v3/etcdserver/api/v3lock/v3lockpb.toml` | `"!*_FullMethodName"]` | `"!*_FullMethodName", "RegisterLockServer"]` | serving clients |
| `go_etcd_io/etcd/server/v3/etcdserver/api/v3election/v3electionpb.toml` | `"Election_ObserveServer"]` | `"Election_ObserveServer", "RegisterElectionServer"]` | serving clients |
| `go_etcd_io/etcd/server/v3/etcdserver.toml` | `"EtcdServer.ReadyNotify",` | `"EtcdServer.ReadyNotify", "EtcdServer.StopNotify",` | `startEtcd` |
| `go_etcd_io/etcd/server/v3/embed.toml` | `"!Config.GetDNSClusterNames", "!Config.ClientSelfCert", "!Config.PeerSelfCert",` | `"!Config.GetDNSClusterNames",` | the client and peer listeners |

Four comment lines change with them: a dated comment in `zap.toml`, `client/v3.toml` and `embed.toml`, and "self-signed certificates" leaves `embed.toml`'s list of what is not translated.

**The two `SelfCert` exclusions**: dropping them works. Both methods translate, and no type becomes axiomatized.
`transport.SelfCert`, which makes the certificate, stays a name only. It is reached only with `--auto-tls` or `--peer-auto-tls`.

**What could go wrong.** A body that Goose translates wrongly would be trusted. These are short functions with constructs already in use.
Nothing is proved yet about most of them. `StopNotify` and the case of `ClientSelfCert` with no `--auto-tls` are proved.
Some generated files move functions between numbered chunks, so their diff is larger than the change.

**Rows**, one group of lines at a time: `zap` and `verify` 26; client, lock and election 15; `StopNotify` 9. The two `SelfCert` lines add none beyond these.

## What enters the three statements

Measured with a version of `Closure.lean` that also compares each definition's content, on built trees: `760851ba002` against `17efb14beca`.

| Statement | Definitions before | after | new | gone | changed |
|---|---|---|---|---|---|
| `etcd_robust` | 53938 | 53956 | 18 | 0 | 8 |
| `etcd_robust_nocrash` | 53938 | 53956 | 18 | 0 | 8 |
| `k8s_robust` | 61303 | 61321 | 18 | 0 | 8 |

The new and changed names are the same in all three.

- **Item 1**: `FDLimit.impl` changes. It enters through the server program's `Assumptions`, then `etcdserver.Assumptions`, then `runtime.Assumptions`. Members run it.
- **Item 2**: nothing. The variable `GitSHA` was already there, through the program's initializer. The fact about it is not.
- **Item 3**: the 18 new constants are the bodies of `Logger.Sync` and `EtcdServer.StopNotify`, and the name and body of each of `NewCtxClient`, `WithZapLogger`, `NewKVFromKVClient`, `NewMaintenanceFromMaintenanceClient`, `NewClusterFromClusterClient`, `NewAuthFromAuthClient`, `RegisterLockServer` and `RegisterElectionServer`. The other 7 changed constants are the constructors of the `Assumptions` classes that list them. They enter through those classes: `zap` and `etcdserver` by the server program, the client's and the two services' by the client programs.
- **Not in any statement**: `MustVerifyIfEnabled`, `ClientSelfCert`, `PeerSelfCert`, and all of `embed` and `etcdmain`.

The only translated callers of item 3's functions are in `embed`, `etcdmain` and `v3client`. None of the three is in a statement. So the statements' programs run none of these bodies.

All names and paths: `closure.txt`.

## Trust rows, on the last trusted commit `17efb14beca`

`etc/tcb-report.py --check` gives **82 rows**: the 81 of `p2-su-start`, none lost, and 1 new. Of the 81, 27 moved again and 54 have the same value. No `--update` was run.
A row moves because its fingerprint covers the definitions the axiom reaches, not because its text changed.
36 collections differ, the same 36 as on `p2-su-start`; 55 match.

The 28 rows this batch moves. "Moved by" comes from separate builds of each change on `p2-su-start`; together they give exactly these 28.

| Axiom | baseline | p2-su-start | this batch | moved by |
|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 16342523530487284805 | 9457353645139066209 | 6134071265037617786 | 1 FDLimit, 2 GitSHA, 3 zap+verify, 3 client+lock+election, 3 StopNotify |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 5451367005730344905 | 7837461902029203333 | 11029736265357233118 | 1 FDLimit, 2 GitSHA, 3 zap+verify, 3 client+lock+election, 3 StopNotify |
| `EtcdServer.monitorClusterVersions.implOk` | 8279597899241410351 | 3826326041301102443 | 377518855944260304 | 1 FDLimit, 2 GitSHA, 3 zap+verify, 3 client+lock+election, 3 StopNotify |
| `EtcdServer.monitorStorageVersion.implOk` | 6543508071895408211 | 15619919378228787467 | 5015843371957578540 | 1 FDLimit, 2 GitSHA, 3 zap+verify, 3 client+lock+election, 3 StopNotify |
| `Perennial.go_etcd_io.etcd.server.v3.etcdserver.init_0_implOk` | 4927316426272217394 | = baseline (new row) | 17131206467528071885 | 2 GitSHA |
| `auth.authStore.AuthInfoFromTLS.implOk` | 8360708611379596077 | 16226002151305483729 | 9650384377099936574 | 3 zap+verify |
| `auth.newTokenProviderJWT.implOk` | 4649747961339330411 | 16624891955910264579 | 5819004379432617328 | 3 zap+verify |
| `auth.redactToken.implOk` | 4616543148524125869 | 5886119448852840411 | 16901827188423661712 | 3 zap+verify |
| `bootstrap.wp_proofOne` | 4175988071107234017 | 5019114579710119073 | 18355915858209843438 | 1 FDLimit, 2 GitSHA, 3 zap+verify, 3 client+lock+election, 3 StopNotify |
| `bootstrap.wp_proofRestart` | 12469327374031145293 | 5331545370610687697 | 7027055010940610486 | 1 FDLimit, 2 GitSHA, 3 zap+verify, 3 client+lock+election, 3 StopNotify |
| `bootstrap.wp_proofUnserved` | 17016896005181276616 | 15254313394719289140 | 1403525520083733899 | 1 FDLimit, 2 GitSHA, 3 zap+verify, 3 client+lock+election, 3 StopNotify |
| `bootstrap.wp_proof_dist` | 18298984303606464557 | 15496612682612946481 | 16715528928842688498 | 1 FDLimit, 2 GitSHA, 3 zap+verify, 3 client+lock+election, 3 StopNotify |
| `context.WithCancelValCtx.wp_core` | 9880620829548288589 | 9364277319306756017 | 16135357122791412266 | 2 GitSHA |
| `membership.RaftCluster.String.implOk` | 10581507518386852489 | 7996355005756751401 | 16158048623537938661 | 2 GitSHA, 3 zap+verify |
| `netutil.normalizeHost.implOk` | 8693670049024468548 | 3654436938739245468 | 284354658911948415 | 3 zap+verify |
| `pbTxnRequestT_reg` | 6784036559674392681 | 11010503562693460058 | 2961287647436511631 | 3 zap+verify, 3 client+lock+election |
| `rafthttp.addPeerToProber.implOk` | 12927598240317337789 | 16624236658503107315 | 9605064842592964439 | 2 GitSHA, 3 zap+verify |
| `snap.NewMessage.implOk` | 12492996355867527622 | 6050669960707220166 | 15228939359065730237 | 3 zap+verify |
| `snap.Snapshotter.ReleaseSnapDBs.implOk` | 6257984541438088556 | 12593827822508480730 | 1499272204273609801 | 3 zap+verify |
| `snap.Snapshotter.SaveDBFrom.implOk` | 12611580558993408424 | 13248615654261428020 | 12721072525837349763 | 3 zap+verify |
| `storage.NewBackendQuota.wp_proof` | 13416038167667727305 | 14863595656471871457 | 2253317866618510823 | 2 GitSHA, 3 zap+verify, 3 client+lock+election |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 6702387892097129248 | 4472669595413656371 | 7266799323290358646 | 3 zap+verify, 3 client+lock+election |
| `streamKeyFromCtx.implOk` | 4484508775383599657 | 6427732553724484922 | 106459934492369111 | 3 zap+verify, 3 client+lock+election |
| `transport.NewTimeoutTransport.implOk` | 14837089505280429357 | 8988649470015607133 | 14928303272610770286 | 3 zap+verify |
| `txn.WarnOfExpensiveRequest.implOk` | 16080459701847208694 | 9795086939087265666 | 14878375669792615884 | 2 GitSHA, 3 zap+verify, 3 client+lock+election |
| `txn.WarnOfFailedRequest.implOk` | 14615864847832345760 | 6253867949997250408 | 14171350009106623994 | 2 GitSHA, 3 zap+verify, 3 client+lock+election |
| `v3rpc.logUnaryRequestStats.implOk` | 17746291942979097204 | 10513631669591632800 | 11466781649312983623 | 1 FDLimit, 2 GitSHA, 3 zap+verify, 3 client+lock+election, 3 StopNotify |
| `zap.Stack.implOk` | 2406831462474683193 | 2962310331837319401 | 17435223875946454442 | 3 zap+verify |

The 54 rows that keep the value they had on `p2-su-start`:

| Axiom | baseline | p2-su-start and this batch |
|---|---|---|
| `AlarmMember.String.implOk` | 15783529964891505652 | 2268510239267836360 |
| `DescribeConfChange.wp_proof` | 6408005603014363478 | 17664480768752828996 |
| `Perennial.net.http.ReadResponse.wp_proof_resp` | 1745771760898444178 | 6452696878733702886 |
| `Perennial.net.http.Serve.wp_proof` | 15945586030356890147 | 17637787967747906985 |
| `Perennial.net.http.ServeMux.ServeHTTP.wp_proof` | 413614338830422995 | 15835383622861998721 |
| `Perennial.os.signal.Notify.implOkQuietSigs` | 18298442903110237055 | 15031936761476073901 |
| `Perennial.os.signal.Notify.implOkUsr1Sigs` | 18158829761680402696 | 3350816600206183594 |
| `Perennial.raxos.msg.pbDecideRequestT_reqReg` | 8581558407322868207 | 10272406275517749375 |
| `Perennial.raxos.msg.pbDecideResponseT_repReg` | 273211727280347317 | 16191044019513830749 |
| `Perennial.raxos.msg.pbDecisionsT_reqReg` | 8287145538462714934 | 16217863924836826662 |
| `Perennial.raxos.msg.pbEmptyT_repReg` | 13579597550538414580 | 9624006238537779432 |
| `Perennial.raxos.msg.pbProposerMessageT_reqReg` | 19186446322707045 | 10218386139812656301 |
| `Perennial.raxos.msg.pbRecorderResponseT_repReg` | 15859401411486753477 | 1715705877760176917 |
| `RangeRequest.String.implOk` | 5980989481163292013 | 7251105674729963281 |
| `auth.tokenSimple.genTokenPrefix.implOk` | 4855310427475553430 | 9618274921941190828 |
| `bridge.New.wp_proof` | 6414443737178495962 | 16813550778153122496 |
| `bridge.bridge.Blackhole.wp_proof` | 6369047951511818993 | 12689898414281406371 |
| `bridge.bridge.DropConnections.wp_proof` | 10451674513830827831 | 7956354056628567453 |
| `bridge.bridge.Unblackhole.wp_proof` | 1835071583338544369 | 12275466399624354855 |
| `grpc.ClientConn.Invoke.wp_proof` | 17541209895740511848 | 6921763142797289248 |
| `grpc.ClientConn.NewStream.wp_proof` | 6539289316462539267 | 10952325161961925707 |
| `grpc.Server.Serve.wp_proof` | 6778123118267202949 | 12869259939303964741 |
| `grpc.WithKeepaliveParams.wp_proof` | 1286529530176857351 | 13451310666793789507 |
| `grpc_prometheus.NewServerMetrics.implOk` | 3888119514242489233 | 13350354659455092806 |
| `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk` | 7777361375706003256 | 9780522461150546451 |
| `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk` | 3997625729784311470 | 5419588366165546329 |
| `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk` | 7063795926596824752 | 8424991296690553559 |
| `http.ClientGet_implOk` | 5814865844614668936 | 13527234324275683834 |
| `http.CloseIdleConnections_implOk` | 16665761717057829270 | 11747215395205878878 |
| `http.Error_implOk` | 6538480867197856083 | 3127192851138129679 |
| `http.Flush_implOk` | 2652189255432775493 | 7340846227017901633 |
| `http.HandleFunc_implOk` | 8747592970925101503 | 5453213518506155303 |
| `http.Handle_implOk` | 11107775038705978089 | 2431153393256280561 |
| `http.NewRequest_implOk` | 6007277827789028351 | 12794845528467677967 |
| `http.NewServeMux_implOk` | 8545020425269532568 | 12868590871866923428 |
| `http.ReqBodyClose_implOk` | 1319272778470756329 | 15196476661694958005 |
| `http.ReqContext_implOk` | 14380580897089304657 | 8638941155779694601 |
| `http.RespCloseAny_implOk` | 8380185000277107222 | 11141595627452693426 |
| `http.RespClose_implOk` | 11140614294490959366 | 14283122183281153778 |
| `http.RespHeader_implOk` | 9510834049192111688 | 10799879542364433528 |
| `http.Serve_implOk` | 522160947059517403 | 2512170834561858861 |
| `http.WithContext_implOk` | 16070133181882472722 | 1907425140953944198 |
| `http.bodyRead_implOk` | 1667472536216908274 | 9761487656527203290 |
| `http.bodyStreamRead_implOk` | 7958119029836722060 | 17648672430808616984 |
| `http.mux_handlerOk_okP` | 367418803936108946 | 2727735684310811794 |
| `http.requestTooLarge_implOk` | 1555857578431230772 | 16346666294705502120 |
| `http.respRead_implOk` | 13117594921806382141 | 3296300815706316209 |
| `http.respWriteHeader_implOk` | 10693027761194224699 | 1808840436190819591 |
| `http.respWrite_implOk` | 1928188100908996117 | 5181799833528354081 |
| `leasehttp.ClientDo.implOk` | 13607510879857225727 | 6579339373664365865 |
| `os.Getpagesize.implOk` | 5636875454447865757 | 5786832145342143509 |
| `otelgrpc.NewServerHandler.implOk` | 2851230818501681631 | 453023485003971568 |
| `probing.NewHandler.implOk` | 18347810541444183883 | 11641377199081618465 |
| `txnRequestStringer.String.implOk` | 9699837675424183392 | 17513331683379819028 |

The collections that differ: `apply`, `backend`, `bbolt-etcdapi`, `cache-client`, `client`, `compactor-pilot`, `etcd-all-single-process`, `etcd-dist-lease`, `etcd-dist`, `etcd-robust-stage1`, `etcd-robust`, `grpc`, `grpcdriver`, `httpdriver`, `k8s-all-single-process`, `k8s-compactor`, `k8s-dist`, `k8s-robust`, `k8s`, `lease-served`, `lease-timing`, `lease`, `mvccfull`, `putget-dist`, `quepaxa`, `rabia`, `raft-witness`, `recipes`, `robust-scaffold`, `server`, `slice`, `snapshot`, `swiftpaxos`, `txn`, `v3rpc`, `watch`.

## Build and gates

On `17efb14beca` the full build passes (86069 jobs). `etc/gates.sh` fails only on the 82 rows and the 36 collections. Every other check passes.
On the branch's head `4590dd097b8`, with the proof commits, the build passes and the gates give the same rows and the same collections.

## What the batch makes provable (proof commits, not part of the approval)

- `1f6c6d5d1d5`: `runtime.FDLimit.lawBound`. `configureClientListeners` and `StartEtcd` drop that hypothesis and the warnings that they were vacuous.
- `ddbc8fbd450`: `Config.ClientSelfCert.law`. `configureClientListeners` now has no hypothesis left.
- `4590dd097b8`: `EtcdServer.StopNotify.law`. `startEtcd` drops it.

With item 2, four hypotheses are gone. `StartEtcd` still has others: the peer listeners, `Close`, serving peers and clients, `GOMAXPROCS`, `NumCPU`, `ParseDuration` and the member's.

## Files

In `/shared/tmp/ps2/p2-su-batch/`: `patches/` (the three commits), `rows.txt`, `closure.txt`, `gates1.log` (last trusted commit), `gates2.log` (head), `setnofile.py`, and `linux/` (the v7.0 sources read).

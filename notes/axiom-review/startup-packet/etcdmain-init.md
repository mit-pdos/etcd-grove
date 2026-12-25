# Request: bodies for `etcdmain`'s package initializer, and one import that removes four `sorry`s

Nothing here is approved or landed. Branch `p2-su-maininit/2026-12-24`, worktree `/shared/etcd-grove-wt/p2-su-maininit`, on `p2-su-start` at `bddbf7c9349`.
That base already carries earlier changes that are not in the baseline: 81 trust rows. This request is measured against it.

| Item | Commit | Enters the three statements? |
|---|---|---|
| 1. Bodies of what `etcdmain`'s two `init` functions call | `9719dbe05cb` | `k8s_robust` only: 134 constants; at run time only five calls of `errors.New` |
| 2. `context` imported by `otel/metric` | `5e16aae0419` | All three: 34 constants change and 31 go; none is new |

The three statements are `etcd_robust`, `etcd_robust_nocrash` and `k8s_robust`. No item adds an axiom, a model, a `[[skip]]` or a hypothesis.
The generated files hold instances proved by `sorry` for types that Goose does not translate, as everywhere. Item 1 adds 6 of them for `encoding/csv`'s `ParseError`, `Reader` and `position`, and removes 26 of pflag's 112; item 2 removes 22 of `otel/metric`'s 32.
No theorem we prove here reaches one: `etcdmain.wp_initialize'` has no `sorryAx`.
The other commits hold proofs, notes and a fix to a generator script. They are not part of what we ask approval for.

## 1. Bodies of what `etcdmain`'s two `init` functions call

**Reason.** The two `init` functions build the commands `etcd gateway` and `etcd grpc-proxy` and declare their 46 flags. They run at every start of etcd, before `main`.
They call cobra's `Command.Flags` and `Command.AddCommand` and seven of pflag's methods. All were names only, so their specs could only have been axioms.
pflag also had no type definitions, so `rootCmd` could not even be allocated.
A flag of type `[]string` prints its default value with `encoding/csv`'s writer, so the writer is included.

**`Code/github_com/spf13/pflag.toml`**. Old:
```toml
translate = ["!*"]
imports = ["!*"]
```
New:
```toml
translate = ["!*",
  # (etcdmain's package initializer, 2026-12-25, notes/real-startup-plan.md; the rest stays names only) with bodies or
  # definitions, what `etcdmain`'s two `init` functions run to declare the flags of `etcd gateway start` and `etcd grpc-proxy start`:
  # * the types: a flag set, a flag and its value, and the type of a field of `cobra.Command`, which `rootCmd` allocates;
  "FlagSet", "Flag", "Value", "NormalizedName", "ErrorHandling", "ParseErrorsAllowlist",
  # * a new, empty set and its output (cobra's `Command.Flags`);
  "NewFlagSet", "ContinueOnError", "FlagSet.SetOutput",
  # * adding a flag to a set, which every method below calls;
  "FlagSet.VarP", "FlagSet.VarPF", "FlagSet.AddFlag", "FlagSet.normalizeFlagName", "FlagSet.GetNormalizeFunc",
  # * one group per type of flag the two commands declare: the value's type, the method, the constructor, and `String`, which prints
  #   the default value;
  "stringValue", "FlagSet.StringVar", "newStringValue", "stringValue.String",
  "boolValue", "FlagSet.BoolVar", "FlagSet.BoolVarP", "newBoolValue", "boolValue.String",
  "durationValue", "FlagSet.DurationVar", "newDurationValue", "durationValue.String",
  "intValue", "FlagSet.IntVar", "newIntValue", "intValue.String",
  "uintValue", "FlagSet.UintVar", "newUintValue", "uintValue.String",
  "uint32Value", "FlagSet.Uint32Var", "newUint32Value", "uint32Value.String",
  "stringSliceValue", "FlagSet.StringSliceVar", "newStringSliceValue", "stringSliceValue.String",
  # * and what the last `String` runs (over encoding/csv's writer, Code/encoding/csv.toml).
  "writeAsCSV"]
imports = ["!*", "bytes", "encoding/csv", "flag", "fmt", "io", "strconv", "strings", "time"]
```
The rest of the file, its three `[[skip]]` entries included, is unchanged. The types are listed by name, so no type outside the list changes.

**`Code/github_com/spf13/cobra.toml`**. Old:
```toml
  "EnablePrefixMatching", "EnableCommandSorting", "EnableCaseInsensitive", "EnableTraverseRunHooks", "MousetrapHelpText", "MousetrapDisplayDuration", "flagCompletionFunctions", "flagCompletionMutex"]
```
New:
```toml
  "EnablePrefixMatching", "EnableCommandSorting", "EnableCaseInsensitive", "EnableTraverseRunHooks", "MousetrapHelpText", "MousetrapDisplayDuration", "flagCompletionFunctions", "flagCompletionMutex",
  # (etcdmain's package initializer, 2026-12-25) with bodies, what `etcdmain`'s two `init` functions call: a command's flags and subcommands,
  "Command.Flags", "Command.AddCommand",
  # and what these two run for a command's name and path.
  "Command.CommandPath", "Command.DisplayName", "Command.Name", "Command.HasParent", "Command.Parent", "CommandDisplayNameAnnotation"]
```

**`Code/encoding/csv.toml`**, a new file:
```toml
# (real start-up, p2-su-omit stage 2) in etcdmain's import closure for its package initializer: its variables; and
# (etcdmain's package initializer, 2026-12-25) with bodies, the writer that pflag's `writeAsCSV` runs to print the default value of a
# `[]string` flag (`Writer.Error`, `WriteAll` and the reader stay names only: nothing translated calls them).
translate = ["!*", "ErrBareQuote", "ErrQuote", "ErrFieldCount", "ErrTrailingComma", "errInvalidDelim",
  "Writer", "NewWriter", "Writer.Write", "Writer.Flush", "Writer.fieldNeedsQuotes", "validDelim"]
imports = ["!*", "bufio", "errors", "io", "strings", "unicode", "unicode/utf8"]
```
Its first five names, and the lines for this package in `etc/goose.py` and `etc/gen-init.py`, are those of branch `p2-su-omit2`, so the two branches agree on them.
A merge has to keep the longer `translate` and `imports`.

**`etc/goose.py`**: `"encoding/csv="` among the `lean_roots` of projects `etcd` and `k8s-apiserver`, `"flag="` among the latter's (pflag is translated there), and `encoding/csv` in `etcd`'s packages and `owned` directories.

**`etc/gen-init.py`**: one entry, for the five `errors.New` errors of `encoding/csv`.

**`Proof/encoding/csv/Base.lean`**: the package's initialization fact, which is `True`.

**Evidence.** Every function listed with a body is proved, except `Command.HasParent`, `Command.Parent`, `FlagSet.GetNormalizeFunc`, `FlagSet.BoolVarP` and `validDelim`.
Those five are short, and their callers' proofs step through their bodies.
Together they give `etcdmain.wp_initialize'`, whose hypotheses are those of `embed.wp_initialize'` and no more.

**What could go wrong.**
- A body that Goose translates wrongly would be trusted. The constructs are ordinary: maps, slices, struct fields, method values, a `range` loop.
- pflag comes from project `k8s-apiserver`, so its new body is what the k8s driver's closure sees too. See "What enters".
- `bufio.Writer.WriteRune` stays a name, so `csv.Writer.Write` is specified only for a record of at most one field. etcd's three `[]string` defaults have one field, one field and none. A new flag with two default values would need `WriteRune`'s body.

## 2. `context` imported by `otel/metric`

**File**: `Code/go_opentelemetry_io/otel/metric.toml`. Old:
```toml
imports = ["!*", "go.opentelemetry.io/otel/metric/embedded"]
```
New:
```toml
# (2026-12-25) `context`: the type `context.Context` in the methods of the synchronous instruments (`Int64Counter.Add`, ...); without it
# goose leaves those interfaces axiomatized, their generated instances unproved, and `embed`'s initializer reached four of them
imports = ["!*", "go.opentelemetry.io/otel/metric/embedded", "context"]
```
**Reason.** `Int64Counter` and `Int64UpDownCounter` are interfaces whose methods take a `context.Context`. Without the import Goose left them as opaque types, each with two generated instances proved by `sorry`.
`embed`'s package initializer allocates structs that hold such values, so `embed.wp_initialize'` and `etcdmain.wp_initialize'` rested on `sorryAx`.

**Evidence.** After the change, `Lean.collectAxioms` on both theorems lists no `sorryAx`; before it did. In `metric`, the generated instances proved by `sorry` go from 32 to 10.
The five types left (`MeterConfig`, `AddConfig`, `RecordConfig`, `ObserveConfig`, `attrOpt`) hold an `attribute.Set`, whose package is still not imported. No initializer reaches them.

**What could go wrong.** Little: eleven opaque types become the interface and function types that Go declares, and no new function gets a body.
`metric`'s initializer now also initializes `context`, as in Go.

## What enters the three statements

Measured on built trees, `bddbf7c9349` against the two items together, with the version of `Closure.lean` that also compares each definition's content (`Clo.lean`).

| Statement | Constants before | after | new | gone | changed |
|---|---|---|---|---|---|
| `etcd_robust` | 53938 | 53907 | 0 | 31 | 34 |
| `etcd_robust_nocrash` | 53938 | 53907 | 0 | 31 | 34 |
| `k8s_robust` | 61303 | 61377 | 134 | 60 | 74 |

- **Item 2** is all of the change in the two etcd statements: `otel/metric`'s types. They enter through `otelgrpc`, which the server program uses.
- **Item 1** is in `k8s_robust` only, and it accounts for its 134 new constants, 29 of the 60 gone and 40 of the 74 changed. They enter through the driver program: `examples/k8s/etcd3` uses `k8s.io/component-base/featuregate`, which imports pflag for one interface method.
- **What the k8s driver newly runs**: `encoding/csv`'s initializer, five calls of `errors.New`, from pflag's initializer. That runs before the driver's `main` in the real program too. No translated code of the driver calls the new bodies of pflag or csv.
- **Not in any statement**: cobra, `etcdmain`, `embed`.

All names: `closure.txt`.

## Trust rows, on the last trusted commit

`etc/tcb-report.py --check` gives **82 rows**: the 81 of `p2-su-start`, none lost, and 1 new. Of the 81, 12 moved again and 69 have the same value. No `--update` was run.
A row moves because its fingerprint covers the definitions the axiom reaches, not because its text changed.
36 collections differ, the same 36 as on `p2-su-start`; 55 match.

The 13 rows this branch moves. "Moved by" comes from a separate build of item 1 alone.

| Axiom | baseline | p2-su-start | this branch | moved by item |
|---|---|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 16342523530487284805 | 9457353645139066209 | 682171415404141800 | 2 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 5451367005730344905 | 7837461902029203333 | 13307625153459667112 | 2 |
| `EtcdServer.monitorClusterVersions.implOk` | 8279597899241410351 | 3826326041301102443 | 7419769954146262154 | 2 |
| `EtcdServer.monitorStorageVersion.implOk` | 6543508071895408211 | 15619919378228787467 | 16466364220140583126 | 2 |
| `Perennial.k8s_io.apiserver.pkg.features.init_0_implOk` | 13948739998502420798 | = baseline (new row) | 7267290353754824063 | 1 |
| `bootstrap.wp_proofOne` | 4175988071107234017 | 5019114579710119073 | 4334184121970175644 | 2 |
| `bootstrap.wp_proofRestart` | 12469327374031145293 | 5331545370610687697 | 15652286398415048320 | 2 |
| `bootstrap.wp_proofUnserved` | 17016896005181276616 | 15254313394719289140 | 3024986329235982121 | 2 |
| `bootstrap.wp_proof_dist` | 18298984303606464557 | 15496612682612946481 | 590280268823591844 | 2 |
| `otelgrpc.NewServerHandler.implOk` | 2851230818501681631 | 453023485003971568 | 2767289545042850681 | 2 |
| `storage.NewBackendQuota.wp_proof` | 13416038167667727305 | 14863595656471871457 | 5392127012439197756 | 2 |
| `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk` | 6702387892097129248 | 4472669595413656371 | 5279194955172745166 | 1 |
| `v3rpc.logUnaryRequestStats.implOk` | 17746291942979097204 | 10513631669591632800 | 13742553361516634541 | 2 |

The 69 rows that keep the value they had on `p2-su-start`:

| Axiom | baseline | p2-su-start and this branch |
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
| `auth.authStore.AuthInfoFromTLS.implOk` | 8360708611379596077 | 16226002151305483729 |
| `auth.newTokenProviderJWT.implOk` | 4649747961339330411 | 16624891955910264579 |
| `auth.redactToken.implOk` | 4616543148524125869 | 5886119448852840411 |
| `auth.tokenSimple.genTokenPrefix.implOk` | 4855310427475553430 | 9618274921941190828 |
| `bridge.New.wp_proof` | 6414443737178495962 | 16813550778153122496 |
| `bridge.bridge.Blackhole.wp_proof` | 6369047951511818993 | 12689898414281406371 |
| `bridge.bridge.DropConnections.wp_proof` | 10451674513830827831 | 7956354056628567453 |
| `bridge.bridge.Unblackhole.wp_proof` | 1835071583338544369 | 12275466399624354855 |
| `context.WithCancelValCtx.wp_core` | 9880620829548288589 | 9364277319306756017 |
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
| `membership.RaftCluster.String.implOk` | 10581507518386852489 | 7996355005756751401 |
| `netutil.normalizeHost.implOk` | 8693670049024468548 | 3654436938739245468 |
| `os.Getpagesize.implOk` | 5636875454447865757 | 5786832145342143509 |
| `pbTxnRequestT_reg` | 6784036559674392681 | 11010503562693460058 |
| `probing.NewHandler.implOk` | 18347810541444183883 | 11641377199081618465 |
| `rafthttp.addPeerToProber.implOk` | 12927598240317337789 | 16624236658503107315 |
| `snap.NewMessage.implOk` | 12492996355867527622 | 6050669960707220166 |
| `snap.Snapshotter.ReleaseSnapDBs.implOk` | 6257984541438088556 | 12593827822508480730 |
| `snap.Snapshotter.SaveDBFrom.implOk` | 12611580558993408424 | 13248615654261428020 |
| `streamKeyFromCtx.implOk` | 4484508775383599657 | 6427732553724484922 |
| `transport.NewTimeoutTransport.implOk` | 14837089505280429357 | 8988649470015607133 |
| `txn.WarnOfExpensiveRequest.implOk` | 16080459701847208694 | 9795086939087265666 |
| `txn.WarnOfFailedRequest.implOk` | 14615864847832345760 | 6253867949997250408 |
| `txnRequestStringer.String.implOk` | 9699837675424183392 | 17513331683379819028 |
| `zap.Stack.implOk` | 2406831462474683193 | 2962310331837319401 |

The collections that differ: `apply`, `backend`, `bbolt-etcdapi`, `cache-client`, `client`, `compactor-pilot`, `etcd-all-single-process`, `etcd-dist`, `etcd-dist-lease`, `etcd-robust`, `etcd-robust-stage1`, `grpc`, `grpcdriver`, `httpdriver`, `k8s`, `k8s-all-single-process`, `k8s-compactor`, `k8s-dist`, `k8s-robust`, `lease`, `lease-served`, `lease-timing`, `mvccfull`, `putget-dist`, `quepaxa`, `rabia`, `raft-witness`, `recipes`, `robust-scaffold`, `server`, `slice`, `snapshot`, `swiftpaxos`, `txn`, `v3rpc`, `watch`.

## Build and gates

On the branch's head `5784bfa0eb5` the full build passes (86287 jobs). `etc/gates.sh` fails only on the 82 rows and the 36 collections. Every other check passes.
Everything after the last trusted commit, `5e16aae0419`, is notes, two comments and one line of `etc/gen-link.py`, so the rows are that commit's.
Item 1 alone, with its proofs (`2b812a13697`), also builds, and moves 2 of the 13 rows.

Merging: this branch conflicts with `p2-su-omit2` in `Code/encoding/csv.toml`, `Code/github_com/spf13/pflag.toml`, `etc/goose.py`, `etc/gen-init.py`, `etc/omitted-inits.txt`, notes and generated files, and with `p2-su-batch` in two of
`etcdmain`'s files and the notes. Merge the configurations by hand and regenerate the rest.

## What the request makes provable (proof commits, not part of the approval)

- `2b812a13697`: `etcdmain.wp_initialize'`. It gives `isPkgInit etcdmain`, which the theorem about etcd's `main` takes as a premise.
- It removes the hypothesis `pflag.writeAsCSV.law` of the earlier trial.

No committed theorem uses `os.signal.Notify.implOkQuietSigs`.

## Files

In `/shared/tmp/ps2/p2-su-maininit/`: `patches/` (the two commits), `rows.txt`, `closure.txt`, `b16.md`, `rows1.log` (item 1 alone), `gates2.log` (the head).

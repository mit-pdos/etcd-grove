# Axioms about functions with translated bodies

2026-12-23, lean `ce258b134ad`, etcd `7231ab3594c`. Perennial translates more bodies than when most of these axioms were
written, so an axiom about such a function now claims something of a body one can read. Each was compared with its body for two
defects: memory the body touches and the precondition does not own, and arguments on which the body is stuck.
`reflect.*` is in `reflect-stuck.md` and `json.Marshal` in [json-marshal-token](json-marshal-token.md) (separate branches).
The rows with a missing premise (F3 to F12, B1) were audited on their own, with trial proofs and what became of each: [missing-premises](missing-premises/README.md).

**How known.** "Lean": checked by the kernel, file named. "read": from the Lean statements, the translated body and the Go
source; nothing was proved. Only the first two rows are Lean. Every "not reachable" is read. The proposed texts at the end were
not compiled, unless a row says it is done.

## Result

- **Two axioms were wrong about memory**: `proto.Size.wp_proof` and `proto.MarshalIRR.coreOk`. The body stores `sizeCache`
  cells the precondition does not own. Closed programs call both; none is known to go wrong because of it. The first is
  retired by this branch (`p2-protosize/2026-12-23`); the second is repaired by `p2-marshalirr/2026-12-23`.
- **Two more were false at an encoding of 2^48 bytes or more**: `proto.MarshalUser.wp_proof` and `proto.MarshalRole.wp_proof` promised a return with no premise on the size, and Go's `Marshal` panics. coordinator-E approved landing
  `p2-marshalirr/2026-12-23` with this open (#91 7988607820); the third, `proto.MarshalIRR.coreOk`, is retired
  with a size premise by `p2-marshalb/2026-12-23` ([marshalirr-size](marshalirr-size/README.md)); the two are theorems with a size
  premise since `p2-b2/2026-12-23` ([user-role-codec](user-role-codec/README.md)).
- **Four rows allow an argument on which the body is stuck**: `http.URLStringAny_ok`, `fmt.ErrorfStrs`,
  `cache.wp_Errorf_setArgs`, `appslisters.wp_Errorf_labelArgs`. No closed program was found that passes one; no closed theorem
  rests on the last two. `fmt.ErrorfStrs` is repaired by `p2-axthm/2026-12-23`.
- Ten rows lacked a package-initialized or an extension premise, which every closed program meets. `p2-axinst/2026-12-23` adds it
  where the Fix column says **done**; `grpc`'s three (`p2-axgrpc/2026-12-23`), `ReadAll_resp_okP` (open) and `rand.Int63n` (`p2-axthm/2026-12-23`) are not in that branch.
- `binary.WriteUint8` was wider than its evidence (repaired by `p2-axthm/2026-12-23`). The other rows show no problem.

## Which theorems

Closed theorems only: those of `TopLevelRobustness` files and the `*_safe*` ones they restate, once each (an execution-form
duplicate is not counted).

- **8** = `etcd_dist.{etcd_kv_safe_nocrash, etcd_safe, etcd_safe_nocrash}`, `etcd_restart_robust_single_process`,
  `k8s_dist.{k8s_robust, k8s_safe_nocrash}`, `k8s_robust_single_process`, `etcd_putget_dist.putget_safe`.

`etcd_safe` is `etcd_robust.spec`, the one with crashes; `etcd_safe_nocrash` is derived from it.

## Table

| Axiom | Closed theorems | Verdict | How known | Fix |
|---|---|---|---|---|
| `proto.Size` | 8 | **Wrong footprint.** The `RangeResponse` and `TxnResponse` clauses do not own the size caches the body stores, nor `unknownFields`; the `PutRequest` clause had the cache, not `unknownFields`. Called at `txn/util.go:35,43,75,86`, `v3_server.go:271`, `txn/put.go:33`, `txn/txn.go:171` | **Lean** for `RangeResponse`; the others read | **done**, F1 |
| `proto.MarshalIRR.coreOk` | 8 | **Was wrong for three causes.** (1) The precondition did not own the size caches the body stores at every level and reads back. (2) It allowed unknown fields that encode one of the request's own fields, which change what is decoded ([request-unknown-known-field](request-unknown-known-field.md)). `p2-marshalirr/2026-12-23` repairs both: the precondition is the codec's frozen request. (3) An encoding of 2^48 bytes or more: `Marshal` panics, and nothing bounds the size; **retired**: proved from the translated codec, below 2^48 (`p2-marshalb/2026-12-23`). Called at `v3_server.go:1097` | (1) **Lean** for the top-level cache of an empty request, nested levels read; (2) Go, `examples/axiomcx/unknownknownfield`; (3) Go, `examples/axiomcx/marshaluserbig` | (1), (2) **done**; (3) **done**, by the proof |
| `http.URLStringAny_ok` | 8 | Allows a URL whose `User'` points at unallocated memory, or `net/url` not initialized. Not reachable: no URL literal sets `User` (`embed/config.go:524-527,1275,1285`, `srv.go:113`) | read | F3 |
| `proto.Marshal`, `proto.Unmarshal` | 9: the 8, `mvccfull_robust` | None found. The encoders are `opaque`, so the wire results were not compared with the code | read | - |
| `grpc.Server.Serve` | 9: the 8 less `etcd_restart_robust_single_process`; `grpcdriver_robust`, `quepaxa_robust` | Named no `isPkgInit grpc`, reflect or clock extension | read | **done** (`p2-axgrpc/2026-12-23`), F4 |
| `context.WithValue.wp_core` | 8 | Was missing `[HasExt reflectExt]`: the body checks that the key is comparable | read | **done**, F5 |
| `binary.WriteUint8` | 8 | Allows any type with underlying `uint8`; a named one goes to an opaque path. The only call passes a plain one (`msgappv2_codec.go:135`) | read | F6; done by `p2-axthm/2026-12-23`: a theorem at `go.uint8` |
| `io.Pipe`, `io.PipeWriter.CloseWithError` | 8 | Was missing `isPkgInit io`: the ends' methods load `io.EOF` | read | **done**, F7; axioms gone 2026-12-28 (`CloseWithError`'s was false at `io.EOF`: [pipe-close-eof](pipe-close-eof.md)) |
| `io.MultiReader` | 8 | The same, repaired. **Still open:** allows a component that is a `*multiReader`. The only call is `snapshot_sender.go:196`, which does not know its reader's type | read | F7: `isPkgInit io` **done**, the component's type closed 2026-12-28: a theorem, `backend.readerStreams` says that the reader is not a `*multiReader` |
| `http.ReadAll_any_okP`, `ReadAll_resp_okP` | 8 | `ReadAll_resp_okP` is missing `isPkgInit io`; `ReadAll_any_okP` was. **Still open:** neither has a body-length bound | read | F8: `isPkgInit io` **done** for `ReadAll_any_okP`; the rest open |
| `http.ReadAll_ok` | 7: the 8 less `putget_safe` | Was missing `isPkgInit io`. **Still open:** no length bound; overflow only at an unphysical size, and no caller has the bound | read | F8: `isPkgInit io` **done**, the length open |
| `http.URLString_okP` | 8 | None found; `Q.urlOf` is opaque | read | - |
| `rafthttp.netErrNotRemoved_okP` | 8 | None found; `netErrRaw` is opaque | read | - |
| `fmt.ErrorfStrs` | 6: the 8 less `etcd_restart_robust_single_process`, `k8s_robust_single_process`, `putget_safe`; `etcd_wal_safe` | Allows stuck formats: `*`, `[n]`, a width or precision over 7 digits. Every call found uses a literal `%q`, `%s`, `%v` or `%d` (`fileutil.go:116,161,170,183,202`, `deployment.go:356-447`, `k8s/dist/deploy.go:82-105`) | read | F9; done by `p2-axthm/2026-12-23`: a theorem, with `fmt.strArgsAt` for the arguments |
| `rand.Int63n` | 8: the 8 less `etcd_restart_robust_single_process`; `k8s_authz_robust` | Missing `isPkgInit math/rand`, without which the body is stuck | read | F10; done by `p2-axthm/2026-12-23`: a theorem |
| `proto.MarshalUser`, `proto.MarshalRole` | 8 | **False of Go at an encoding of 2^48 bytes or more**: `Marshal` makes a buffer of the computed size and panics; the axioms promise a return and have no size premise. A shared part is encoded once per reference, so memory does not bound the size. etcd marshals only users and roles it decoded or built, so it cannot reach this (read) | Go, `examples/axiomcx/marshaluserbig` | **proved**, with a size premise (`p2-b2/2026-12-23`, [user-role-codec](user-role-codec/README.md)) |
| `proto.UnmarshalUser`, `proto.UnmarshalRole` | 8 | None found. Since `p2-marshalirr/2026-12-23`, `UnmarshalUser`'s post returns the user's `Options` owned (until then frozen) | read; Go, `examples/axiomcx/unmarshaluserfresh` | - |
| `storage.NewBackendQuota` | 8 | None found; `humanize.Bytes` is opaque | read | - |
| `v3rpc.wp_WithTimeout_weak` | 6: the 8 less `etcd_restart_robust_single_process`, `k8s_robust_single_process` | Was missing the clock extension, without which the body is stuck | read | **done**, F11 |
| `monitorClusterVersions.implOk`, `monitorStorageVersion.implOk` | 8 | Opaque bodies; see below | read, Go | - |
| `grpc.ClientConn.Invoke` | 9, as `Serve` | Credentials, custom dialer, stats handler, compressor and service config are excluded by `connDialFactsOk`, `grpcScOk`, `grpcOptOk`. Extensions were not named | read | **done** (`p2-axgrpc/2026-12-23`), F4 |
| `grpc.ClientConn.NewStream` | 6: `etcd_safe`, `etcd_safe_nocrash`, `k8s_robust`, `k8s_safe_nocrash`, `k8s_robust_single_process`, `grpcdriver_robust` | As `Invoke`, with `streamCallOptsOk` | read | **done** (`p2-axgrpc/2026-12-23`), F4 |
| `grpc.WithKeepaliveParams` | 7: the 8 less `etcd_restart_robust_single_process` | None found; proved 2026-12-28 over the translated body, spec unchanged (`Proof/google_golang_org/grpc/WithKeepaliveParams.lean`) | Lean | done |
| `context.WithCancelValCtx.wp_core` | 5: `NewStream`'s less `grpcdriver_robust` | None found; body partly read | read, partial | - |
| `bootstrap.wp_proof_dist` | 2: `etcd_kv_safe_nocrash`, `k8s_safe_nocrash` | None found at its configuration; see below | read | **done**, B1 |
| `bootstrap.wp_proofOne` | 2: `etcd_restart_robust_single_process`, `putget_safe` | the same | read | **done**, B1 |
| `bootstrap.wp_proofRestart`, `wp_proofUnserved` | 1: `etcd_restart_robust_single_process` | the same | read | **done**, B1 |
| `DescribeConfChange`; RaftWitness's `proto` group | 2: `kv_porcupine_robust`, `raft_kvwitness_porcupine_robust` | None found; Clone and Size sources keep their caches in an invariant (`pbMsg`) | read | - |
| `redis.wp_initialize'` | 2: `rabia_robust`, `quepaxa_robust` | None found; the FIPS stuck point is excluded by its condition | read, partial | - |
| `bridge.{New,Blackhole,Unblackhole,DropConnections}`, over `bridgeAt` | 1: `k8s_robust_single_process` | None found in `bridge.go` | read | - |
| Net's `http.Serve`, `ServeMux.ServeHTTP`, `ReadResponse` | 1: `httpdriver_robust` | TLS, HTTP/2, chunked and malformed headers are excluded by `reqOk`, `junkOk`, `respOk`. Extensions were not named | read | **done**, F4 |
| zerolog `Event.{Bool,Float64,Int,Uint32,Msg}` | 1: `rabia_robust` | None found; look provable | read | prove; `Bool` is a theorem since `p2-axthm/2026-12-23`, statement unchanged |
| `cache.wp_Errorf_setArgs` | 0 (roots `cache.AddIndexers`, `storeIndex.addIndexers`, `threadSafeMap.AddIndexers`) | **False of the model**: its map argument is stuck for every directive but `%T` and `%p` | read | F12 |
| `appslisters.wp_Errorf_labelArgs` | 0 (`daemonSetLister.{GetHistoryDaemonSets,GetPodDaemonSets}`) | the same | read | F12 |
| `proto.MarshalConfChange` | 0 | None found | read | - |

## The two Lean checks

In [translated-bodies/](translated-bodies/), each with its compiler output (`.out`); compiled at Perennial `5aeb94c0a`. They are
not modules of the tree, since each uses an axiom that is or will be gone. To check one, `lake env lean FILE` at a commit that still
has its axiom, after building its imports (`ProtoSizeFootprint.lean`: before `00afbb0ac60`; `ProtoMarshalIRRFootprint.lean` compiles at
`7be124628ad` too; its axiom is gone since `p2-marshalb/2026-12-23`). Each proves two triples about one program from one starting state, one from
the axiom, one over the translated body.

| File | Program | From the axiom | From the body |
|---|---|---|---|
| `ProtoSizeFootprint.lean` | `proto.Size(r); r.sizeCache`, the cache 7 at the start | safe, returns 7 | safe, returns 3 |
| `ProtoMarshalIRRFootprint.lean` | `proto.Marshal(r); r.sizeCache`, `r` an empty request, the cache 7 at the start | safe, returns 7 | safe, returns 1 |

The first depends on the audited axiom and Lean's three (`propext`, `Classical.choice`, `Quot.sound`), the second on Lean's three
only. **Not proved: `False`.** The two results contradict each other for an execution that returns, and that one does was not
proved. Why closed programs seem unaffected (read): the stores are atomic and concurrent writers store the same size. Not every
reader of a cache was checked.

## Crashes

By reading, for the theorems with crashes: a restarted machine runs `server.initialize' #() ;; …` again, so the initialization
premises hold after a restart; `etcd_safe` does not use the bootstrap axioms; the restart's `Errorf` calls use the literal
directives above. No stuck argument reachable only after a crash was found.

## Opaque bodies

- **The two monitors** claim that the goroutine never panics and returns its tokens. One real panic exists: `semver.MustParse`
  (`version/downgrade.go:32-33`, from `monitor.go:82-99`) on an enabled downgrade with an unparsable target. `clusterVerEntryOk`
  keeps downgrade records out of the log; that the axioms' preconditions carry this was not traced.
- **Bootstrap.** All four statements name the reflect and clock extensions since `p2-axinst/2026-12-23` (before, `Dist` named
  only net and reflect, the others none). Its JSON calls
  (`bootstrap.go:625`, `cluster_util.go:98`, `snapshotmeta/read.go:45,59`) are on types with generated methods the repository has
  proofs for. A `/members` answer with a null element panics (`nonissues/etcd-bootstrap-members-null-panic.md`); `bootRTOk`
  excludes it. Nothing was checked inside its opaque callees.

## Fixes

- **F1** (done). `txn.Put` sizes its request by `PutRequest.wp_PbModelSizeShared`, over protobuf's cache invariant, which
  `txn.putRequestIs` now holds ([putrequest-cacheinv](putrequest-cacheinv.md)); the replies by
  `RangeResponse.wp_PbModelSizeHdrLent` and `TxnResponse.wp_PbModelSizeHdrLent`/`PartL`. `txn.Txn`, `txn.txn` and `txn.executeTxn`
  return the partial reply's caches on a context error.
- **F2.** Retire it for the proved `proto.MarshalPbOwned`, with callers holding `EtcdPb.irrOwnC`.
- **F3.** Add `isPkgInit pkg_id.net.url ∗ ⌜u.User' = null⌝`, then prove it from `URL.String.spec`.
- **F4.** Add `[HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]`; for `Serve` also `isPkgInit grpc`.
  Done: Net's three in `p2-axinst/2026-12-23`, `grpc`'s in `p2-axgrpc/2026-12-23`.
- **F5** (done: the instance). Add `[HasExt reflectExt]`, or prove it from Perennial's `context.wp_WithValue`.
- **F6.** (Done, `p2-axthm/2026-12-23`.) Fix the type to `go.uint8`, then prove it as `Proof/encoding/binary/WriteUint64.lean` does.
- **F7.** Add `isPkgInit io`; for `MultiReader`, no component of type `*io.multiReader`. The first is
  done. The second is open: `createSnapBody` takes any reader, and nothing it is given says its type.
- **F8.** Add `isPkgInit io` and `body.length < 2 ^ 60`, then prove from Perennial's `io.ReadAll.spec` (the reader predicates need
  a law first). `isPkgInit io` is done for `ReadAll_ok` and `ReadAll_any_okP`; the length is open, no caller having a bound.
- **F9.** (Done, `p2-axthm/2026-12-23`: each argument must also suit its directive, a `FileMode` only a verb that calls `String()`.) Add `fmtDirectives format = some ds`, then prove from Perennial's `fmt.Errorf.spec_bytes`.
- **F10.** (Done, `p2-axthm/2026-12-23`.) Add `isPkgInit math/rand`, then prove by `Perennial.math.rand.wp_Int63n`.
- **F11** (done). Add `[ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]`.
- **F12.** Perennial's `fmt` model needs maps, its own change; until then restrict the axiom to `%T` and `%p`, or drop it. The Perennial
  change is recorded in `notes/perennial-changes.md`, Open; the axioms wait for it.
- **B1** (done). Name the extensions in the four statements.

## Interface `==` (Perennial #764)

2026-12-23, `p2-perennial-764/2026-12-23`, Perennial `bb63cbb4a`. Since #764, `==` on two interfaces of the same dynamic type is
stuck in the model when that type is not comparable (a slice, map or function, or a struct or array holding one), as Go panics. An
axiom about a translated body that can reach such a comparison would promise a return where the body is stuck.

**Result: none found.** No axiom of `etc/tcb-baseline.txt` that has a translated body allows two interfaces of an equal, uncomparable
type to be compared. Counted as pairs of an axiom and a place that compares two interfaces:

| Class | Pairs |
|---|---|
| 1. The statement excludes an uncomparable type | 12 |
| 2. The statement does not, but the operands' types are always comparable | 31 |
| 3. Not excluded and reachable | 0 |

**How known.** "Lean": checked by the kernel in [InterfaceEqComparable.lean](translated-bodies/InterfaceEqComparable.lean) (output
beside it). Everything else is read: from the Lean statements, the translated bodies and the Go source, with a script that searched the
translated text. The script is not a proof, and no axiom was proved.

### Safe in the model, left out

`go_eq_interface` (`Perennial/Golang/Defn/Interface.lean`) gives `true` for two nils, and `false` for nil against non-nil or for two
different types, without the check. So a comparison is also safe when one side is known to have a comparable type: for equal types, so
does the other. That covers every comparison reached with `io.EOF`, `io.ErrUnexpectedEOF`, `context.Canceled`, `&cancelCtxKey`,
`errConnClosing`, `errHeaderListTooLarge`, `errTooLarge`, `ErrAbortHandler`, bbolt's errors and `discardLogger` (pointers),
`context.DeadlineExceeded` (an empty struct), `syscall.Errno`, `strconv`'s errors and zap's `CheckWriteAction` (integers). Lean: any
pointer type, `deadlineExceededError` and `syscall.Errno` are comparable.

### Class 1: excluded by the statement

| Axiom | Comparison | An uncomparable type there | Go | Excluded by |
|---|---|---|---|---|
| `grpc.Server.Serve` | the map `s.lis`, keyed by the listener: `models/grpc/server.go:885,889,891` | a listener that is a struct holding a slice | **does not panic**: grpc-go's key is a new `*listenSocket` (`server.go:926,936`), which the model drops | `grpcServeTok`: the listener is a `*TCPListener`. Lean: `serve_listener_ptr` |
| `grpc.ClientConn.Invoke`, `NewStream` | `Address.Equal`: `a.Metadata == o.Metadata`, `resolver/resolver.go:134` | `Metadata` a slice, reported twice | `Address.Equal` panics, as does grpc-go's own comparison (`clientconn.go:1008`) | `grpcAddrIn`, in the resolver's contract: `Metadata` is nil. Lean |
| the same two | `Attributes.Equal` and its maps keyed by `any`: `attributes/attributes.go:105,114,165,171` | a key or value that is a slice | panics | `grpcAddrIn`: both attribute lists are nil, so `Equal` returns first. Lean for the nils |
| the same two | `Attributes.Value`: `attributes.go:77` | a key of the type looked up | panics | the same; the key looked up is a string type |
| `context.WithValue.wp_core` | `c.key == key`: `context.go:770` (`valueCtx.Value`) and `:780` (`value`) | `struct{ a any }` holding a slice: `WithValue`'s own check accepts the type | panics | the key is of one of five empty struct types; the key looked up is that key or of another type. Lean: the five are comparable |
| `rafthttp.netErrNotRemoved_okP` | `errors.Is`: `wrap.go:47,56` | an error of the target's type | none | the target is a `*errorString` |
| `leasehttp.transportErr_notLeaseNotFoundP` | the same | the same | none | `errVarCell`: `ErrLeaseNotFound` is a `*errorString` |
| `transportErrEtcdTree_okP` | the same | the same | none | the target is an `EtcdError`, two comparable fields (Lean: `etcdError_checkComparable`, `Proof/errors/EtcdErrorCmp.lean`) |

Pairs: 1 + 2 + 2 + 2 + 2 + 1 + 1 + 1.

### Class 2: not excluded, always comparable

| Comparison | Axioms | Why the types are comparable |
|---|---|---|
| `errors.Is`, `wrap.go:47,56` | `Serve`, `Invoke`, `NewStream`, the four `bootstrap` axioms (7) | every target is a fixed variable: `Canceled`, `DeadlineExceeded`, `io.EOF`, `io.ErrUnexpectedEOF`, `os.ErrNotExist` |
| the type tokens of the `reflect` and `reflectlite` models (`directlyAssignable`, `isDefined`, `tokIdent`, `Copy`) | `reflect.Append`, `reflect.Value.Set`, `reflect.Copy`; `Serve`, `Invoke`, `NewStream`; `bootstrap` (10) | a token is `any((*T)(nil))`, a pointer, whatever `T` is. `reflSliceV` and `reflZero` are opaque, so the `reflect` statements do not say it |
| `children`, a map keyed by `canceler`: `context.go:411,502` | `WithCancelValCtx.wp_core`, `v3rpc.wp_WithTimeout_weak`, Net's `http.Serve`, `Serve`, `Invoke`, `NewStream`, `bootstrap` (10) | `canceler` has an unexported method and `context` passes only pointers |
| `Backend.Defrag`: `os.CreateTemp`'s `os.IsExist`, and a `sync.Map` of bucket names | `bootstrap` (4) | `os.ErrExist` is a pointer; the map's keys are strings |

`bootstrap` is `wp_proof_dist`, `wp_proofOne`, `wp_proofRestart` and `wp_proofUnserved`.

### The rest

- **No interface comparison reached but with nil or a comparable side**: the `proto` axioms, `io.Pipe`, `CloseWithError`,
  `MultiReader`, the `ReadAll` and `URLString` axioms, `fmt.Errorf`'s three, `rand.Int63n`, `binary.WriteUint8`, `NewBackendQuota`,
  `WithKeepaliveParams`, `DescribeConfChange`, zerolog's, `bridge`'s, Net's `ServeHTTP` and `ReadResponse`, `reflect.New`,
  `MakeSlice` and `Zero`.
- **Generic code** reached (`strconv.bsearch`, `slices.Index`, `cmp.isNaN`, `net/http`'s `mapping`) is instantiated at integers,
  strings or other ordered types, never an interface.
- **No `switch` compares two unknown interfaces**: those reached on an interface value have fixed variables as cases.

### Is the list complete

332 axioms: the baseline's 336 less the 4 gone with this pin. Each axiom's function was looked up in the translations of its own tree.
Rows missing from the audit's table: `http.ReqBodyClose_implOk`, `RespClose_implOk` and `RespCloseAny_implOk` cover the translated
`noBody.Close`, which only returns nil. The audit's list calls the four `bootstrap` axioms' body opaque: `bootstrap` is translated here,
and 27 functions it reaches are opaque. The main tree's `net/http` functions are opaque; only `Net/`'s three axioms are about bodies.

### Not decided

- **Opaque code.** Nothing can be said of a comparison inside it: the 27 functions under `bootstrap`, 13 under Net's `http.Serve`, a few
  under the others, and go-redis's variable initializers (its translated initializer has no comparison of its own).
- **Calls through an interface.** The script does not follow them. Instead, every translated function that compares two unknown
  interfaces was listed and checked by hand against the interface calls reached; `Backend.Defrag` came from that. A user's
  interceptor, handler or resolver is answered for by its own contract in the statement.
- **`httpPredsLit`'s opaque predicates** (`netErrRaw` and the others) do not say which error types occur, so for the `Is` methods of
  net/http's errors only the translated ones were read; each compares with a fixed variable.

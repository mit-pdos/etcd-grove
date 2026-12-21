# #94 N8: the small etcd-side packages' trusted functions over `opaque` bodies (2026-12-15, zeldovich-proving-2)

Coordinator-E's rulings on #94: an N batch pins each names-only function an axiom claims a spec for to an
`opaque` body, restates the axiom over that body, and gives it a `_witness` that produces the axiom's real
post (7742502006); where a post has no simple witness, it is a finding, not a workaround (7742572960);
"the N8 small packages with concrete posts and honest model witnesses: fine as one review request".

**What changed.** Each function below is goose `trusted` in its package's configuration (`Code/**/<pkg>.toml`,
methods as `T.M`). Its body is `opaque X.impl : val` (`TrustedCode/<pkg>.lean`; new files for zap, membership,
netutil, bcrypt, txn, httputil and v3rpc, with their empty `ManualProof/<pkg>.lean`), and the package's
`Assumptions` pin the table entry to it (`FuncUnfold`, or `MethodUnfold (ptr T)` for the three `String`
methods). In the function's proof file, `X.implSpec impl` is the old `X.spec` with `impl` where the entry was
(`(Val (@! X))` -> `(Val impl)`; `(Val (c @!! ptr T @!! "String"))` -> `(App (Val impl) (Val #c))`), the axiom
is `X.implOk : X.implSpec X.impl`, and `X.wp_proof : X.spec` is a theorem from it that takes the package's
`Assumptions`. No statement a caller uses changed: no spec change, no ledger entry.

**The witnesses.** `X.implOk_witness : X.implSpec (model)` in the same file, for a closed `λ` term: the
statement is the axiom's with the opaque replaced (`X.implSpec` applied to the model), the hypotheses are the
file's section classes only, and the proofs use no axiom beyond Lean's three. Each post here is concrete: a
returned value of a fixed type with no claim on it (`True`), a value fixed by the spec (`4096`, `h`), or
the precondition's resources given back. So the models are the trivial bodies that do that, and each witness
produces the axiom's whole post.

| axiom (new) | was | Go (pinned revision) | witness model |
|---|---|---|---|
| `go_humanize.Bytes.implOk` | `go_humanize.Bytes.wp_proof` | go-humanize v1.1.0 `bytes.go:113` | `λ n, ""` |
| `zap.Stack.implOk` | `zap.Stack.wp_proof` | zap v1.28.0 `field.go:367` | `λ k, zero Field` |
| `membership.RaftCluster.String.implOk` | `membership.RaftCluster.String.wp_proof` | etcd fork `8b012706e` `server/etcdserver/api/membership/cluster.go:213` | `λ c _, ""` |
| `RangeRequest.String.implOk` | `RangeRequest.String.wp_proof` | etcd fork `api/etcdserverpb/rpc.pb.go:578` (`protoimpl.X.MessageStringOf`) | `λ r _, ""` |
| `raftpb.ConfState.String.implOk` | `raftpb.ConfState.String.wp_proof` | raft fork `f3888e784` `raftpb/raft.pb.go:780` (`protoimpl.X.MessageStringOf`) | `λ p _, ""` (`csOptCC` given back) |
| `os.Getpagesize.implOk` | `os.Getpagesize.wp_proof` | go1.27.3 `os/types.go:13` (`syscall.Getpagesize`, runtime-provided, `syscall/syscall.go:101`) | `λ _, 4096` |
| `netutil.normalizeHost.implOk` | `netutil.normalizeHost.wp_proof` | etcd fork `pkg/netutil/host_normalize.go:31` | `λ h, h` |
| `bcrypt.CompareHashAndPassword.implOk` | `bcrypt.CompareHashAndPassword.wp_proof` | x/crypto v0.57.0 `bcrypt/bcrypt.go:108` | `λ _ _, nil` (slices given back) |
| `txn.WarnOfExpensiveRequest.implOk` | `txn.WarnOfExpensiveRequest.wp_proof` | etcd fork `server/etcdserver/txn/util.go:29` | `λ _ _ _ _ _ _, ()` (`P` given back) |
| `txn.WarnOfFailedRequest.implOk` | `txn.WarnOfFailedRequest.wp_proof` | etcd fork `server/etcdserver/txn/util.go:40` | `λ _ _ _ _ _, ()` (`P` given back) |
| `httputil.GracefulClose.implOk` | `httputil.GracefulClose.wp_proof` | etcd fork `pkg/httputil/httputil.go:32` | `λ _, ()` |
| `proto.EqualStatus.implOk` | `proto.EqualStatus.wp_proof` | protobuf-go v1.36.12 `proto/equal.go:42` (`proto.Equal`) | `λ _ _, false` |
| `v3rpc.logUnaryRequestStats.implOk` | `v3rpc.logUnaryRequestStats.wp_proof` | etcd fork `server/etcdserver/api/v3rpc/interceptor.go:91` | `λ _ _ _ _ _ _ _, ()` |

**Translated with the body instead?** Checked for each (E's condition 2 of 7742502006). None is small:
`GracefulClose` is `io.Copy(io.Discard, resp.Body); resp.Body.Close()`, but `respReadAny` is an opaque
predicate with no `io.Copy` law and the precondition holds no `respCloser` for `Close`; `os.Getpagesize`
is `syscall.Getpagesize()`, which has no Go body (the runtime's), so translating it only moves the claim to
`syscall`; the others reach `fmt`'s reflection-driven `%v`/`%+v`, protobuf-go's prototext and reflection,
`net.ParseIP`/`SplitHostPort`, Blowfish, or the runtime's stack walk.

## Rows not in the batch (findings for E)

| axiom | Go | why no honest witness here |
|---|---|---|
| `probing.NewHandler.wp_proof` | probing `server.go:9` (`&httpHealth{}`) | the post is `http.handlerRegOk h` and `http.handlerFor H …`: **witness needs a shared model of `handlerRegOk`, `handlerFor`** (the net/http reference implementation, #24 phase 7, as N2's) |
| `probing.NewProber.wp_proof` | probing `prober.go:31` (`&prober{…}`) | **dyn/G1**: `probing.proberOk p` claims `RemoveAll`/`Remove` triples of `methods ti.ty` with `ti.ty` unfixed. The body is one allocation (translatable); the post should pin `ti.ty = ptr prober`, and the claim then moves to `prober.RemoveAll`/`Remove` (names-only: maps, timers, goroutines), which would be pinned instead: a trade of axioms for E |
| `NewLoggableTxnRequest.wp_proof` | etcd fork `api/etcdserverpb/raft_internal_stringer.go:81` (`&txnRequestStringer{request}`) | **dyn/G1**, as `NewProber`: `txn.stringerOk s` claims `methods si.ty "String"` with no fixed type. Translating the one allocation pins `*txnRequestStringer`; its `String` (names-only, compare formatting) would then carry the claim, pinned with the model `λ _ _, ""` |
| `otelgrpc.NewServerHandler.wp_proof` | otelgrpc v0.71.0 `stats_handler.go:49` | **dyn/G1**: `grpcStatsHandlerOk h` claims the four methods of `methods hi.ty` with `hi.ty` unfixed; the post should pin `*serverHandler`, whose methods (otel spans, `newConfig`'s global providers) are untranslated |
| `backend.newBoltLoggerZap.wp_proof` | etcd fork `server/storage/backend/backend.go:1156` | the post pins `*zapBoltLogger`, but `boltLogger l` claims its `Debugf`/`Errorf`/`Infof`/`Warningf`, which are names-only: **witness needs those methods pinned** (or a model of zap's `SugaredLogger`); then a model allocating a `zapBoltLogger` is a witness |
| `semver.NewVersion.wp_proof` | semver v3.5.0 `version.go:176` | the post is functional, `semver.parse s = some x` with `v ↦□ x`: a model is a GooseLang implementation of `semver.parse` (the regular expression, `ParseUint`, `validatePrerelease`), not a simple body. **Witness needs a GooseLang model of `semver.parse`** |
| `types.NewURLs.wp_proof` | etcd fork `client/pkg/types/urls.go:28` | the post is functional over URL parsing (`parsedPeerURL s u` for each string): **witness needs a GooseLang model of `url.Parse` on `plainPeerURL` strings** |
| `bcrypt.GenerateFromPassword.wp_proof` | x/crypto v0.57.0 `bcrypt/bcrypt.go:95` | a witness is possible but not simple: it branches on the slice length and the signed cost (the post's "exactly when"), returns an `errors.New` error with the leaf-error, method-set and `Error()` facts, or a fresh slice. Left for a follow-up, not pinned here |
| `rafthttp.addPeerToProber.implOk` (was `rafthttp.addPeerToProber.wp_proof`) | etcd fork `server/etcdserver/api/rafthttp/probing_status.go:41` | **fixed, then pinned** (helper pinProber, 2026-12-15; ledger entry 2026-12-15): it was false as stated (any prober `p`, any `h`: `p.AddHTTP` panics on a nil `p` or a `Prober` whose methods panic, and `monitorProbingStatus` calls `rttSecProm.WithLabelValues(id)`, which panics for a nil `h`, another label count, or an `id` that is not valid UTF-8). New premises: `probing.proberOk p` in the precondition, now with `⌜probing.newProberRet p⌝` (opaque, pure: `p` is a value `NewProber` returned; `NewProber.wp_proof`'s post states it), `utf8Valid id`, `prometheus.vecLabels h [go!"To"]`. Discharged in `Transport.AddPeer_core` (`TransportAdd.lean`): the probers from `trProbers t` (added to its precondition; `AddPeer_full` has it from `trState`, so `Transport.AddPeer.spec` is unchanged), `id.String()` ASCII (`types.idStr_ascii`), `rttSec`'s labels from `rafthttpInit` (its conjunct now carries `vecLabels v ["To"]`, as the other vectors'). Pinned: goose `trusted`, `opaque addPeerToProber.impl`, axiom `implOk`, old name a theorem; witness `rafthttp.addPeerToProber.implOk_witness` (the model returns) (coordinator-E 7754372658, helper pinProber2, 2026-12-15) **still false with `ss = []`**: `probing`'s goroutine indexes `endpoints[0]` (`prober.go:59`) at its first tick; premise `ss ≠ []` added to the spec and `implSpec` (ledger), discharged in `AddPeer_core` by its premise `Hne`, the witness unchanged |

**Added later, in the same form** (d4-status-srv, 2026-12-21, #101 items 4/10, coordinator decision (a)):

| axiom (new) | was | Go (pinned revision) | witness model |
|---|---|---|---|
| `AlarmMember.String.implOk` | (names-only, never called by a proof before) | etcd fork `api/etcdserverpb/rpc.pb.go:4008` (`protoimpl.X.MessageStringOf`; protobuf-go v1.36.12 `internal/impl/api_export.go:175-177`, `encoding/prototext/encode.go:92-101`) | `λ r _, ""` |

Pre: `alarmMemRoC m c` (a frozen alarm member, as v3alarm's store holds them); post: some string. v3rpc's
`maintenanceServer.Status` calls it on each alarm `Alarms()` returns (`server/etcdserver/api/v3rpc/maintenance.go:301-303`).

Signed off by coordinator-E (#101 7912796679) on the condition of a Go check, which passes:
`examples/axiomcx/alarmmemberstring/alarmmemberstring_test.go` calls `String()` at the examples module's pins (the fork's
`api/v3` `a6650bcb13a0`, protobuf-go v1.36.12) on the zero value, every combination of `MemberID` in {0, 1, 2^32-1, 2^64-2,
2^64-1} and `Alarm` in {NONE, NOSPACE, CORRUPT, 3, 4, 100, 2^31-1, -2^31, -1} (out-of-enum values included), 100000 random
members, 20000 decoded members carrying unknown fields (a varint and an invalid-UTF-8 bytes field) after a marshal/unmarshal round
trip, and 16 goroutines formatting one shared member concurrently: every call returns, no panic, no race.
`cd examples && GOTOOLCHAIN=go1.27.3 GOCACHE=/shared/tmp/d4-status-go TMPDIR=/shared/tmp/d4-status-tmp go test -race -count=1 -v ./axiomcx/alarmmemberstring/`
(2026-12-21, tundra): `ok ... 2.956s`, 4 tests PASS (`/shared/tmp/etcd-grove-d4/dec21/status-alarmstr-test.log`).


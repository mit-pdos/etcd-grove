# Axiom review: the 35 axioms that claim more since `statusErrOk` gained `errReflOk` (D5(d))

Reviewer: a fresh `axiom`-skill reviewer, 2026-11-28. Sources only: no `lake`, `lean` or
`etc/lean-check.py` was run.

- Worktree `/shared/etcd-grove-wt/reflect-ext`, branch `reflect-ext/2026-11-28`, head `d84df3b453`.
- Perennial pinned at `284d1037f`.
- etcd fork at `18ab647b0` (`.lake/goose/etcd`, the pin of `etc/goose.py:425`).
- grpc-go v1.84.0, go-grpc-middleware v2.3.4 with providers/prometheus v1.1.0, and protobuf-go v1.36.12 (`examples/go.mod`), all read from the module cache.

## Verdict

**All 35 axioms are sound with the new conjunct. No counterexample exists.**

At every claim site, one of three things holds:

- **(I) Entailed.** The axiom already claimed, at the same site and for the same error, a conjunct that entails `errReflOk`. A theorem of this branch proves the entailment.
- **(P) Pass-through.** The error the real code returns at the site is an error the axiom's precondition already describes with `statusErrOk`. That is a negative occurrence, so the caller supplies `errReflOk`.
- **(G) Go argument.** One site, `grpcInvokerDone`, has no such conjunct. There the error grpc-go returns is always a `*status.Error`, which is a pointer, and every pointer error is `errReflOk` (`errReflOk_ptr`).

For (I), anything that breaks the new claim already broke an old one. So the change adds no new way for these axioms to be false. Whether the old conjuncts are true was settled by earlier reviews and is not redone here.

No program was written. The skill's counterexample step (Go test, translation, proof) was not reached, because every attack below fails on paper.

## What `errReflOk` requires (Lean)

`errReflOk e` is defined in `Proof/go_etcd_io/etcd/cache/v3/Base.lean:965` as:

```lean
asModelled e.ty ∧ ∃ W _ _, Nonempty (IntoValTyped W e.ty)
```

`asModelled t` is defined in Perennial's `Perennial/Proof/errors/Base.lean:78`. It requires:

- the underlying type of `t` is not an interface type and not untyped nil;
- `go.kindOf (underlying t)` is defined;
- `t` is not `go.layoutModelled`;
- `reflect.directIfaceN n t` is defined for some fuel `n`.

The relevant definitions:

- **`layoutModelled`** (`Perennial/Golang/Defn/LayoutModelled.lean:26-47`) covers only `fmt.pp`, `primitive.Mutex`/`ProphId`, `proph.ProphId`, `internal/reflectlite.{Value,rtype}`, `reflect.{MapIter,Method,SelectCase,Value,rtype}`, `sync.copyChecker`, `sync.poolModel` and a goose test type. None of them is an error type, and none appears inside one.
- **`kindOf`** (`Perennial/GooseLang/Ext/Reflect/Impl.lean:104`) is defined for every composite type and every basic type.
- **`directIfaceN`** (`Perennial/Proof/internal/reflectcore/Base.lean:80`) is defined at fuel 1 for every kind other than array and struct. For structs it recurses on the last field.

So the types that could fail `errReflOk` are:

- interface-typed or untyped-nil dynamic types, which Go's typing excludes;
- layout-modelled types;
- types whose `underlying` is opaque (untranslated) or has no `IntoValTyped` instance.

Proved instances on this branch:

| Type | Lemma | Where |
|---|---|---|
| every pointer type | `errReflOk_ptr`, `errReflOk_of_ptr` | `Base.lean:978-992`, via `asModelled_pointer` (Perennial `Base.lean:448`) |
| `rpctypes.EtcdError` | `errReflOk_etcdError` | `Base.lean:994` |
| `context.deadlineExceededError` | `errReflOk_deadline` | `Base.lean:1020` |
| the four `clientErrTys` | `errReflOk_of_clientErrTy` | `Proof/go_etcd_io/etcd/client/v3/ErrorsNewOk.lean:178` |
| every `errKeyOk` key (pointer, `deadlineExceededError{}`, `bcrypt.InvalidCostError`, protobuf's `errInvalidUTF8{}`) | `errReflOk_of_valKey` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Base.lean:521` |

The four `clientErrTys` are `*status.Error`, `EtcdError`, `*errors.errorString` and `deadlineExceededError`.

These lemmas take package `Assumptions` instances (for `errors`, `context`, `rpctypes`, `bcrypt` and `protobuf/internal/impl`). Those instances describe the translations' method sets and underlying types, which every closed result instantiates. They add no trust to this question.

## Per claim site

### 1. Contexts' `Err()`: `ctxOk < ctxErrs < ctxErrsErr`, and `ctxErrClient` (I)

**Definitions.** `ctxErrsErr` is at `Proof/google_golang_org/grpc/InvGrpc.lean:413` and `ctxErrClient` at `client/v3/InvKVConn.lean:2211`. They have the same body (`ctxErrClient_eq_errs`). The continuation of `Err()` receives `⌜clientErr err⌝ -∗ statusErrOk err -∗ …`, so wherever the axiom claims `statusErrOk err` it also claims `clientErr err`.

`clientErr` (`client/v3/ClientErr.lean:56`) includes `ii.ty ∈ clientErrTys`, which entails `errReflOk` by `errReflOk_of_clientErrTy`. In `ctxOk`'s other two disjuncts (`isContext`, `ctxQuiet`), `statusErrOk` does not occur at all.

**Go check.** These are the contexts the axioms return or pass to callbacks:

- `tracing.Start` (`Spec/k8s_io/component_base/tracing/Start.lean`) returns `WithValue` contexts (otel `ContextWithSpan`, `utiltrace.ContextWithTrace`, `runtime/trace.NewTask`).
- `withVersion` returns `metadata.NewOutgoingContext`, also a `WithValue`.
- grpc's stream contexts and the client watch's contexts are `WithCancel` contexts.

A value context's `Err` is its parent's, whose errors the precondition's `ctxOk ∗ ctxErrClient` already describes (P, a negative occurrence). A cancel context's `Err` is `context.Canceled` (`*errors.errorString`, a pointer), `DeadlineExceeded` (`deadlineExceededError{}`), or the parent's.

**Attacks tried:**

- A user context whose `Err` returns a value-typed or untranslated error type.
  - *Why it fails:* `ctxErrClient`/`ctxErrs` in the precondition rules it out, because `clientErr` limits the type to the list above.
- `WithCancelCause` or `WithDeadlineCause`.
  - *Why it fails:* `Err` still returns `Canceled`/`DeadlineExceeded`; only `Cause` differs, and no site claims anything of `Cause`.
- k8s `wait.ContextForChannel`.
  - *Why it fails:* its `Err` returns `Canceled`.

**Verdict: sound.** Covers:

- `tracing.Start.wp_proof` and `withVersion.wp_proof`;
- the `ctxOk` sites of all 24 `etcd_dist.*_dist` client axioms: `RequestProgress_dist`, `Watch_dist`, the 16 `authd.*_dist` (13 calls plus `WatchOn_dist`, `Txn_CommitOn_dist` and `New_user_dist`) and the 6 `view.*_dist`.

### 2. The gRPC attempt: `grpcInvokerOk` (I) and `grpcInvokerDone` (G)

**`grpcInvokerOk`** (`InvGrpc.lean:796`). The error arm states `⌜err ≠ nil ∧ clientErr err⌝ ∗ statusErrOk err ∗ …`, so it is entailed, as in site 1.

**`grpcInvokerDone`** (`InvGrpc.lean:676`). It states only `hasGRPCStatus err ∗ statusErrOk err ∗ statusCodeIs err 1`, with no `clientErr`. That leaves a Go question: in that case (canceled context, or a quiet context on a closed connection), grpc-go v1.84's `invoke` must return a pointer. It does:

- `waitForResolvedAddrs` returns `status.FromContextError(ctx.Err()).Err()` or `ErrClientConnClosing` (`clientconn.go:765-771`; `ErrClientConnClosing = status.Error(…)` at `clientconn.go:70`).
- `newAttemptLocked` returns `toRPCErr(cs.ctx.Err())`, i.e. `errContextCanceled`, or `ErrClientConnClosing` (`stream.go:551-555`; in the model `models/grpc/stream.go:452-455`).
- The metadata check returns `status.Error(codes.Internal, …)` (`stream.go:325,331`).
- `OnCallBegin` returns nothing (`internal/idle/idle.go:193`).
- Every `status.Error`/`Errorf`/`FromContextError(...).Err()` ends in `(*Status).Err()`, which returns `&Error{s: s}`, a pointer (`internal/status/status.go:125-130`).

**Other paths through `invoke`.** `toRPCErr` (`rpc_util.go:1133-1157`) passes on unchanged only `nil`, `io.EOF` (a pointer) and errors that `status.FromError` accepts. In this dependency set, the only type with a `GRPCStatus` method is `*internal/status.Error` (`status.go:216`). A grep of grpc v1.84, go-grpc-middleware and the etcd pin found one other, in go-grpc-middleware's `testpb` test package, which is not linked.

A per-RPC credentials error that carries a status is passed on unchanged. That case is the existing bound `perRPCCredsOk` (credentials return no error), a precondition.

**Verdict: sound.** Covers:

- `grpc.ClientConn.Invoke.wp_proof`;
- the `grpcInvokerOk`/`grpcInvokerDone` sites (inside `etcdInterceptorOk*`) of the 24 `_dist` client axioms. In those axioms the occurrences sit inside a capability of the precondition, so `+` means "the real client calls the interceptor with grpc's own invoker", which this site covers.

### 3. etcd's interceptor contract: `etcdInterceptorOk`, `etcdInterceptorOkM`, `etcdInterceptorOkW` (I)

`InvKVConn.lean:1986,2073`. The error arm states `⌜err ≠ nil ∧ clientErr err⌝ ∗ statusErrOk err ∗ …`, so it is entailed. The other `+` occurrences inside these contracts are the invoker's (site 2) and the context's (site 1).

**Verdict: sound.** Covers:

- the 24 `_dist` client axioms;
- `New_user_dist`'s `authObjAt`/`clientKVAt < isEtcdConn < etcdInterceptorOk` sites, in a post: the client `New` builds has etcd's real interceptor.

### 4. Client streams: `cliStreamErr`, `cliStreamIs`, `cliOpenErr` (I)

`InvGrpcStream.lean:367`, `InvGrpcStreamer.lean:59`. Both state `⌜err ≠ nil ∧ clientErr err⌝ ∗ statusErrOk err`, so they are entailed. `closeErrOk` (`ClientErr.lean:102`) has `closeErrP`, i.e. `clientErr` as well.

In Go, `clientStream`'s errors are `*status.Error` or `io.EOF` (`toRPCErr` again). etcd's stream interceptor adds only `getToken`'s errors, which are `clientErr`.

**Verdict: sound.** Covers:

- `grpc.ClientConn.NewStream.wp_proof` (`grpcStreamerOk` sites);
- the `etcdStreamIcOk < streamIcOk < cliOpenErr` sites of `New_user_dist`, `Watch_dist`, `WatchOn_dist` and `RequestProgress_dist`.

### 5. `RequestProgress_dist`'s own post: `statusErrOk err` (I/G)

`Spec/.../examples/etcd/dist/WatchDist.lean:97`. This is the one post of an axiom that states `statusErrOk` without `clientErr`. The function is `watcher.RequestProgress` (`.lake/goose/etcd/client/v3/watch.go:419-442`), and its non-nil returns are:

- `errors.New("no stream found for context")`: `*errorString`, a pointer;
- `ctx.Err()` of the precondition's `context.isContext`, i.e. Perennial's model: `Canceled` (a pointer) or `deadlineExceededError{}`;
- `wgs.closeErr`, which is `closeErrOk`, so `clientErr` holds;
- the recursive call.

The in-process version, `watcher.RequestProgress.wp_proof` (`Proof/go_etcd_io/etcd/client/v3/watcher__RequestProgress.lean:35`), is a theorem with the same post.

**Verdict: sound.**

### 6. Server apply errors: `applyErrIs` and `authApplyErrIs` (I)

`apply/Base.lean:342`. `applyErrIs` is:

```lean
(tree) ∗ errKeyMsg err ∗ (srvErrOk err ∨ notCtxTree err)
```

`errKeyMsg` (`:214`) is `nil ∨ errKeyOk err ∗ …`. `errReflOk_of_valKey` (`:521`) derives `errReflOk` from `errKeyOk`. So every non-nil error at an `applyErrIs` site already carried, unconditionally, a fact that entails `errReflOk`, whichever disjunct of the third conjunct is used.

Go cross-check of the errors each axiom returns at its sites:

| Axiom | Errors returned | Types |
|---|---|---|
| `EtcdServer.leaseTimeToLive` | `ErrStopped`, `ErrNoLeader` (`waitLeader`, `v3_server.go:818-835`), `ErrTimeoutWaitAppliedIndex`, `ErrLeaseNotFound`, `ErrTimeout`, `ErrCanceled` | all `errors.New` pointers |
| `EtcdServer.rangeStream` | `rangeReadErr`: mvcc's `ErrFutureRev`/`ErrCompacted` (`errors.New`), or a `%w`-wrapped context error | `ctxWrapErr`, which does not need `errReflOk`; `Send`'s errors go to the caller's `Ξ`, not to `applyErrIs` |
| `leasehttp.RenewHTTP` | its own `ErrLeaseHTTPTimeout`, `ErrLeaseNotFound`, `fmt.Errorf` without `%w` (leaf pointers) under `applyErrIs`; the libraries' errors (`*url.Error`, `tls.RecordHeaderError`, …) only under `notLeaseNotFound` | no `errReflOk` claim on the library errors |
| `proto.MarshalIRR` | `impl.errInvalidUTF8{}` (an empty struct) and `*prefixError`, both non-leaves, under `notCtxTree` | both are `errKeyOk` keys, so `errReflOk` holds anyway |
| `auth.NewAuthStore`, `NewServer_dist` (auth store, lessor and apply contracts: `authReqContract(N)`, `isAuthStore`, `isApplyLessor`, `authApplyErrIs`, …) | auth's error variables (`authErrVarIs`: `errors.New` pointers), the lessor's (`lessorErrIs`), and JWT `SignedString` errors (`jwt.go:107-115`: `errors.New` pointers, or `fmt`/`joinedError` wrappers) | wrappers are non-leaves, so they take `notCtxTree`; in every case `errKeyOk` was already claimed |

**Attack tried:** a value-typed or untranslated error type that `errKeyOk` admits.

- *Why it fails:* `errKeyOk` lists exactly the pointer types and the three value types above, and all of them are proved `errReflOk`.

**Verdict: sound.** Covers:

- `EtcdServer.leaseTimeToLive.wp_proof`, `EtcdServer.rangeStream.wp_proof`, `leasehttp.RenewHTTP.wp_proof`, `proto.MarshalIRR.wp_proof`, `auth.NewAuthStore.wp_proof`;
- every `applyErrIs` site of `etcd_dist.NewServer_dist.wp_proof`.

### 7. The grpc-prometheus interceptors: `srvInterceptorOk`, `srvStreamInterceptorOk`, `srvRawStreamIs` (P)

`InvGrpcBase.lean:831` and `InvGrpcStream.lean:1031,504`. Within each contract:

- the handler's `srvErrOk` is negative (the caller's handler supplies it);
- the positive occurrences are the "early error" branch, in which the interceptor returns without calling the handler;
- for the stream interceptor, a further positive occurrence is the `srvRawStreamIs` of the stream it passes to the handler.

Go: `go-grpc-middleware/v2@v2.3.4/interceptors/server.go:16-39`.

- **Unary interceptor.** `UnaryServerInterceptor` always calls `handler(newCtx, req)` and returns its `err` unchanged. The early-error branch is never taken, so that claim is vacuous.
- **Stream interceptor.** `StreamServerInterceptor` always calls `handler(srv, &monitoredServerStream{…})` and returns its error.
- **The wrapped stream.** `monitoredServerStream.SendMsg`/`RecvMsg` (`:51-63`) return the inner `ServerStream`'s error unchanged. The precondition's `srvRawStreamIs st` describes that error with `statusErrOk` (negative).

So every error at a positive site is the precondition's own.

**Verdict: sound.** Covers `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.wp_proof` and `grpc_prometheus.ServerMetrics.StreamServerInterceptor.wp_proof`.

## Coverage of the 35

| Axiom(s) | Sites | Verdict |
|---|---|---|
| `tracing.Start`, `withVersion` | 1 | sound (P, I) |
| `grpc.ClientConn.Invoke` | 2 | sound (I, G) |
| `grpc.ClientConn.NewStream` | 4 | sound (I) |
| `grpc_prometheus.*.{Unary,Stream}ServerInterceptor` (2) | 7 | sound (P) |
| `EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream`, `leasehttp.RenewHTTP`, `proto.MarshalIRR`, `auth.NewAuthStore` | 6 | sound (I) |
| `etcd_dist.NewServer_dist` | 6 (shown 4, "+6 more": see note 1) | sound (I) |
| `etcd_dist.RequestProgress_dist` | 1, 2, 3, 4, 5 | sound |
| `etcd_dist.Watch_dist`; the 16 `etcd_dist.authd.*_dist` (incl. `New_user_dist`, `Txn_CommitOn_dist`, `WatchOn_dist`); the 6 `etcd_dist.view.*_dist` | 1, 2, 3, 4 | sound |

## Remarks on the polarity analysis (`notes/axiom-review/errreflok-d5d.md`, `errreflok-d5d/Pol.lean`)

The method is right for what it does: Prop `→`/`∀`, Iris `-∗`/`→`/`⊢`, monotone connectives, WP's postcondition, and unfolding definitions. I found no `+` that is really a precondition, and no evidence of a missing site. Points to fix or note:

1. **The table truncates** ("(+3 more)", "(+6 more)"), so the review cannot be checked against every site of `NewServer_dist`, `New_user_dist` and the `_dist` client axioms. I closed the gap differently. I swept every `def`/`abbrev` whose body names `statusErrOk` or `srvErrOk` (about 120). The ones reachable from these axioms' posts or precondition capabilities are the carriers reviewed above, plus `closeErrOk`/`kvErr`/`*CallOut`/`clientErrOk`. Those last all carry `clientErr`, or are the posts of proved functions, which the build rechecks. Print the full per-axiom path lists in the note.
2. **`+` inside a precondition's capability** (the `_dist` axioms' `userClientAt`/`watchClientAt` → `etcdInterceptorOk` → `grpcInvokerOk`/`ctxOk`) is correctly `+`. Its meaning differs from a post's, though: the axiom claims that the real code feeds those capabilities grpc's invoker and contexts derived from the caller's. The note's third column reads as if they were returned values.
3. **`?` is overloaded.** It covers an unknown head, a constructor application (`GrpcSpecMd.mk …`), `match`/`ite` stuck on a variable, `Iff`, and running out of fuel (400). The claim "every `?` is `isPkgInit`" is plausible: the `?` rows have no positive site, and `Pol.lean` does print `?` paths. But the table omits those paths, so a reader cannot check it. Print them, and report fuel exhaustion separately.
4. The `isPkgInit` argument checks out:
   - `rpctypes`' initializer is proved (`rpctypes.wp_initialize'`);
   - the repository's few initializer axioms (`Dsverify/…/{gob,yaml_v2,gogo proto,gogoproto}/Init.lean`, `Net/Proof/net/http/Init.lean`) belong to packages that do not import `rpctypes`;
   - so no `isPkgInit` carrying `statusErrOk` occurs in a post.
5. The note could say in one line why so few sites need a Go argument: the client sites co-assert `clientErr` and the server sites `errKeyOk`, both closed type lists. `errReflOk_of_clientErrTy` and `errReflOk_of_valKey` already prove it for those lists. Only `grpcInvokerDone`, `RequestProgress_dist`'s post and the prometheus pass-throughs needed reading Go.

## Not tried

- No Go program or Lean counterexample: no attack survived the reading.
- I did not re-review whether the co-asserted conjuncts `clientErr` and `errKeyOk` are themselves true; they were settled by earlier reviews (k8s 7e-1, mapkeys/nonleaf-status-errs).
- I did not check that `errReflOk_of_clientErrTy`/`errReflOk_of_valKey` elaborate on this branch, since I did not build. They are short case splits over the proved per-type lemmas.

## Addendum: a 36th axiom, `etcd_dist.Serve_dist.wp_proof` (applyErrIs sites)

This axiom is in `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/ServeDist.lean`. A refined
polarity run, which sees through `ite`/`dite` and matchers, surfaced it. It has 56 positive paths, all
of the form:

`etcdstart.memberUpOnL < isServerReadM < srvReadFieldsAtM < srvKVInvsM < appliedPubM < srvUberOn <
apply.uberAdmC/uberKVC/uberBaseAuth < apply.applierSpec < apply.applierTriples <
(grantPost | rejectResultIs | direct) < applyErrIs < srvErrOk < statusErrOk`

**Shape.** Every path enters `statusErrOk` through `applyErrIs err`, and only there:

- `apply.applierTriples` (`apply/Chain.lean:2239`) states `applyErrIs err` as a conjunct of its
  triples' posts.
- `rejectResultIs` (`Chain.lean:1563`) states `applyErrIs v.Err'`.
- `grantPost` (`Chain.lean:2221`) states `applyErrIs err`.

These are the server applier's posts: the applier chain etcd's `Serve` runs, which the post
`memberUpOnL` describes. They are also the posts of the in-process applier specs, which are proved.

`applyErrIs` always carries `errKeyMsg err` (`nil ∨ errKeyOk err ∗ …`, `apply/Base.lean:214`) as a
conjunct of its own, whichever of `srvErrOk`/`notCtxTree` holds. `errReflOk_of_valKey`
(`apply/Base.lean:521`) gives `errReflOk` from `errKeyOk`. So, as at site 6, the new conjunct is
entailed by what each path already claimed of the same error.

No path has another shape:

- no `statusErrOk` or `srvErrOk` outside an `applyErrIs`;
- no claim about an error other than the triple's returned `err` or `v.Err'`.

The errors are the same apply errors as in site 6: mvcc's, lease's and auth's `errors.New` pointers,
`%w`-wrapped context errors, and protobuf's `errInvalidUTF8{}`/`*prefixError`. All of them are
`errKeyOk` keys.

**Verdict: sound** (entailed). Covered by the `applyErrIs` verdict. I read the definitions of
`applierTriples`, `grantPost` and `rejectResultIs`, not each of the 56 paths one by one. Every listed
path ends in `applyErrIs`, so the entailment holds whatever lies above it.

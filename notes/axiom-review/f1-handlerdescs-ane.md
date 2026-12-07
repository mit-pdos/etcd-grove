# Review: F1, `handlerDescs` gains `authNotEnabledDesc`, and `grpcErrMapAuthOk`'s per-entry clauses (#84 part 2)

**Fresh non-author review, 2026-12-06.** Branch `p2-f1/2026-12-06` at `3740f857ad` (F1's commits: `1ac3354f3f`,
`8a84b79d75`, `3740f857ad`). It extends `kvscw-refusal-t1t3.md`'s Target 1 to the sixth description, with the same
method and polarity worked out by hand.

**Sources.** Go: etcd at the pin `a86c6b486` (the fork `upamanyus/etcd`, read-only checkout and the module cache copy
`server/v3@v3.0.0-20261205215301-a86c6b48653c`), grpc-go v1.84.0, go1.27.3. Lean: read only, no Lake or Lean run.
**Go check:** `f1-handlerdescs-ane-gotest/` (`.go` files and `go.mod` stored with a `.txt` suffix, as the other reviews' tests; drop it to run) (module `axrevf1`, the a3 review's `go.mod` with the same pins), output in
`f1-handlerdescs-ane-gotest/gocheck_output.txt`. Both tests PASS.

**Verdict.**
- `handlerDescs` + `authNotEnabledDesc` **survives** for all 21 axioms.
- The `grpcErrMapAuthOk` clauses **survive**. They are premise-only in both axioms that mention them, and true of the
  real map, which `ErrMapInit.lean` proves.
- No counterexample was found, and no Go bug.
- One classification refinement against T1's review: `grpc.Server.Serve` and `Serve_dist` claim more, not only
  `Invoke`/`New_user_dist`. The claims they gain are true.

## What changed

1. `handlerDescs` (`Proof/google_golang_org/grpc/InvGrpcBase.lean:173`, trusted) gains a sixth element,
   `authNotEnabledDesc = "etcdserver: authentication is not enabled"` (`cache/v3/Base.lean:124`). The list is used in
   five places:
   - `handlerErrOut` (`:190`): a handler run's error clause. The handler owes `Ψe m` when its error's description
     `m ∈ handlerDescs`.
   - `notHandlerErr` (`:196`): grpc's own errors have no such description. It is used in `grpcDecOk` (`:735`) and in
     the early-return continuations of `srvInterceptorOk`/`srvInterceptorNR` (`:850`, `:868`).
   - `grpcInvokerOk` (`InvGrpc.lean:855`, inside `grpc.ClientConn.Invoke.spec`): an attempt's error with
     `d ∈ handlerDescs` gives `Ψe d`.
   - The net model's `unaryParams.fin` and `trailerEnd` (`InvGrpcCallLib.lean:160,1117`): the trailer relay.
   - `handlerDescs_head` (`InvGrpcSrvHead.lean:134`): every element starts with `e`. The new one does too.
2. `grpcErrMapAuthOk` (`api/v3rpc/Base.lean:173`) gains the KV-refusal clauses on each entry, under the same
   description as the auth clause:
   - a value's description `mv` is neither `dupKeyDesc` nor `tooManyOpsDesc`;
   - `mv = keyNotFoundDesc` only at the key `errors.ErrKeyNotFound`;
   - the same three clauses hold for a key's description `mk`.

   `ErrMapInit.lean` (`wp_errMapInsert`) proves them for the real `toGRPCErrorMap`. `grpcErrMap` (`:201`) carries the
   predicate into `v3rpcInit` (`:489`), the v3rpc package fact.

## Polarity, per axiom

**Rule.** A mention in a precondition is a premise and claims less. A precondition holding a triple flips the polarity
inside it: the triple's precondition is positive again, its postcondition negative. A larger `handlerDescs` makes
`handlerErrOut` and `notHandlerErr` stronger, and makes `⌜d ∈ handlerDescs⌝ -∗ Ψe d` stronger.

| axiom | where `handlerDescs` sits | polarity | what F1 adds to the claim |
|---|---|---|---|
| `grpc.ClientConn.Invoke.wp_proof` | `∀ inv, grpcInvokerOk … inv -∗ chainWP …` in the pre: `grpcInvokerOk`'s post `(⌜d ∈ handlerDescs⌝ -∗ Ψe d)` | **positive** (premise of a premise) | an attempt error described `authNotEnabledDesc` carries the handler's `Ψe` (§1) |
| `etcd_dist.authd.New_user_dist.wp_proof` | post `isNewClient` (the client's connection and its attempt contract); pre `membersAt` (the table: negative) | **positive** (post) | as `Invoke`. Also, the post's `enabledVerdict (.on (Γ.au mid)) false` disjunct is now backed by the entry's clause through the relay (§3) |
| `grpc.Server.Serve.wp_proof` | pre `grpcServeTok` ⊇ `grpcServes` ⊇ `grpcRunOkMd` (a triple): its pre `grpcDecOk` (`notHandlerErr`) and `grpcSrvChainAll`; its post `handlerErrOut`; `grpcAddrAt`'s trailer relay | `grpcDecOk`: **positive**; `handlerErrOut`: negative; the relay: **positive** | grpc's `dec` never fails with the description; grpc's server writes it in a trailer only from a handler's error, whose `handlerErrOut` gave `Ψe` (§2). T1 counted this axiom premise-only. |
| `etcd_dist.Serve_dist.wp_proof` | pre `etcdAddrAtW a Γ wl mid` (the table) and `isPkgInit` (`grpcErrMapAuthOk`, negative) | the entries' `handlerErrOut`: **positive** (the axiom says the real member serves the table) | every real handler in the table either answers `authNotEnabledDesc` with its entry's `Ψe`, or never answers it (§3) |
| `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.wp_proof` | post `srvInterceptorOk`: the early-return continuation's premise `notHandlerErr err` | positive, **vacuous** | none: the interceptor always calls the handler (`interceptors/server.go:16-28`; `7c1b-grpc.md` §2) |
| `RequestProgress_dist`, `Watch_dist`, `WatchOn_dist`, and `authd.{Auth_AuthEnable, Auth_RoleAdd, Auth_RoleGrantPermission, Auth_UserAdd, Auth_UserGrantRole, KV_DeleteOn, KV_GetOn, KV_PutOn, Lease_GrantOn, Lease_LeasesOn, Lease_RevokeOn, Lease_TimeToLiveOn, Txn_CommitOn}_dist` | pre only (`userClientAt`/`watchClientAt`/`membersAt`). The posts' error arms are `⌜err ≠ nil ∧ resp = null⌝` (read off each spec), and the watch posts hold no connection | **negative** | none (they claim less) |
| `etcd_dist.Serve_dist.wp_proof`, `v3rpc.logUnaryRequestStats.wp_proof` on `grpcErrMapAuthOk` | `isPkgInit v3rpc` in the pre; the posts are `True` | **negative** | none. The clauses are also true of the map (§4). |

That makes 16 premise-only axioms on `handlerDescs` (3 watch, 13 `authd`), 4 that claim more, and 1 vacuous: 21 in
all, matching the nomention list.

## 1. `Invoke` / `New_user_dist`: the client never sees the description without a handler

**The claim.** An attempt's error described `"etcdserver: authentication is not enabled"` comes from the server's
trailer, and the server wrote it for the handler's error.

**Go sources of the string** (grep over etcd at `a86c6b486`, non-test):
- `rpctypes.ErrGRPCAuthNotEnabled` (`api/v3rpc/rpctypes/error.go:72`; `ErrAuthNotEnabled = Error(...)` at `:209` is
  the client's `EtcdError`);
- the server returns it only through `toGRPCErrorMap[auth.ErrAuthNotEnabled]` (`server/etcdserver/api/v3rpc/util.go:88`);
- the only client use is `client/v3/client.go:299` (`getToken`'s comparison).

The string occurs nowhere in grpc-go v1.84, in go-grpc-middleware, or in `models/`.

**The client paths that once forged a handler description** (`7c1b-grpc.md` §3) are closed for every element of the
list:
- (a) `ctxOk`'s `ctxErrs` now pins `Err()` to Go's two context messages (`ctxErrsErr`, `ctxErrMsg`, `InvGrpc.lean:418`;
  incomingof Part B).
- (b) `perRPCCredsOk` requires `GetRequestMetadata` to return `nil` (`InvGrpc.lean:919`; k8s 7e-1).

So neither a caller's context nor the credentials can give the attempt this description.

**Measured** (`TestGrpcOwnErrors`, grpc alone): none of grpc's own errors carries the description, even when the
description is embedded in the input. The probes:
- unknown service and unknown method named by the description: `"unknown service etcdserver: …"`,
  `"unknown method etcdserver: … for service …"`;
- a malformed method name equal to the description: `"malformed method name: \"…\""`;
- a request over the server's limit and a reply over the client's limit: `"grpc: received message larger than max …"`;
- a context canceled, including canceled with `Cause` equal to the description: `"context canceled"` (grpc uses
  `Err()`, not `Cause`);
- a deadline: `"context deadline exceeded"`;
- a closed connection, and a refused one;
- the description sent as outgoing metadata, including under the key `grpc-message`: the call succeeded;
- a non-gRPC HTTP/2 peer answering 404 with the description as its body: the message is prefixed
  `"unexpected HTTP status code …"`.

Only a handler's error reached the client with the description:
- `rpctypes.ErrGRPCAuthNotEnabled`, as `FailedPrecondition`;
- a plain `errors.New(desc)`, as `Unknown` (`status.FromError`'s fallback keeps the text).

Both are handler errors. `handlerErrOut` is stated over `descIs err m`, which for a non-status error is its `Error()`,
so the relay is consistent with the model.

**One out-of-model probe.** A raw HTTP/2 program that writes `grpc-status: 9`,
`grpc-message: etcdserver:%20authentication%20is%20not%20enabled` itself reaches the client with the description. It
shows that the relay is literal: the claim rests on who may hold the address. In the model only a `grpcServeTok`
holder (`grpc.Server.Serve`) gets a registration (`isGrpcRpcsMd`), and in the network part only a `grpcAddrAt` holder
(`Serve_dist`, or a program meeting the table). This applies equally to the five earlier descriptions. Nothing in it
is new to F1.

**Encoding.** The description is printable ASCII with no `%`, so grpc's percent-encoding of `grpc-message`
round-trips it unchanged.

## 2. `grpc.Server.Serve`: `dec` and grpc's own server errors

**`grpcDecOk`'s `notHandlerErr`.** `dec` is `serverStream.RecvMsg`. Its errors are grpc's own strings (`7c1b-grpc.md`
§1, `TestDecodeErr` there): `"grpc: …"`, the cardinality violations, `"unexpected EOF"`, context messages, and
`ServeHTTP`'s stream and connection errors (not used: `Server.Serve`'s HTTP/2 transport). None equals the new
description. Measured here: a request over `MaxRecvMsgSize` gives `"grpc: received message larger than max (4099 vs.
1024)"`.

**grpc's own pre-handler statuses** carry fixed prefixes that no input can remove (measured above):
- `"unknown service "`;
- `"unknown method "`;
- `"malformed method name: "`;
- `"grpc: …"`.

After the handler, grpc's server-side errors (`"grpc: error while marshaling…"`, the send size limit) also carry
`"grpc: …"`.

**Interceptors.** etcd's own (`newUnaryInterceptor`, the log interceptor) are proved. Their errors are
`ErrGRPCNotCapable`, `…NotSupportedForLearner`, `…InvalidClientAPIVersion` and `…NoLeader` (`interceptor.go:50-70`),
and F1 extends `interceptorErrsNotRead` to the sixth description. grpc-prometheus never returns early.

## 3. `Serve_dist`: the real member's handlers at the sixth description

**Producers.** `ErrAuthNotEnabled` is returned only by `authStore.Authenticate` (`auth/store.go:339`) and
`authStore.CheckPassword` (`:367`). Both read `IsAuthEnabled()`. Their only callers are:
- `EtcdServer.Authenticate`, through `CheckPassword` (`v3_server.go:886`);
- the apply of an `Authenticate` entry (`apply/backend.go:159`).

**The fallback.** Could `togRPCError`'s fallback `status.Error(Unknown, err.Error())` produce the string? It needs an
error whose `Error()` is exactly the description. No server-side error has that text:
- `auth.ErrAuthNotEnabled`'s own text is `"auth: authentication is not enabled"`;
- the client's `EtcdError` is never used by the server;
- lease forwarding's HTTP errors are prefixed `"lease: "`.

**The table** (`S2Interim.lean`):
- auth off (`etcdSvcW`): KV, lease and watch entries only.
- auth on (`etcdSvcOn`): KV, lease, watch, `Authenticate`, `UserAdd`, `UserGrantRole`, `RoleAdd`,
  `RoleGrantPermission` and `AuthEnable`, plus `LeaseTimeToLive` as `etcdSvcRest`.
- `Authenticate`'s entry (`SvcOnDefs.lean:387`) gives `Ψe` at the description only under `enabledVerdict (.on (Γ.au
  mid)) false`. Real etcd answers it only after reading the store's enabled flag `false`, at `CheckPassword` or at the
  apply (`p2-authn-a3.md` §1, measured there: 13500 of 17971 calls racing 8 toggles, 59 apply-path cases).
- Every other entry's handler must never answer the description. F1's proofs show this in-process (`rangeErrDesc`,
  `notKvAuthn_of_map`, `apply.authErrVarIs` excluding `ErrAuthNotEnabled`).

**Measured** (`TestEtcdSweep`): a real member at the pin, with simple tokens and `MaxTxnOps` 128.
- **Calls:** 45 unary calls over raw gRPC, valid and invalid, across KV, Lease, Auth, Cluster and Maintenance. They
  include every table method and the KV refusals (key-not-found, dup-key, too-many-ops, empty op).
- **Phases:**
  - auth disabled, also with a canceled context;
  - enabled, as root, as an unprivileged user, with no token, and with a bad token;
  - a sweep racing `AuthDisable`;
  - disabled again, with a stale token.
- **Repetition:** three rounds.

Result: the description occurred only on `Auth.Authenticate`, and only in phases where auth was off or being turned
off ("disabled", "disabled-again", "racing-disable"). No other method returned it in any phase, and `Authenticate`
with auth on never did.

## 4. `grpcErrMapAuthOk`'s new clauses

They are premise-only in both axioms, inside `isPkgInit v3rpc`. That fact is produced by `InitLinked.lean`'s proof,
not by an axiom, and `ErrMapInit.lean` has no axiom or `sorry`. They are also true of `toGRPCErrorMap`
(`util.go:35-97`):
- no value is `ErrGRPCDuplicateKey` or `ErrGRPCTooManyOps`;
- `ErrGRPCKeyNotFound` is the value only at `errors.ErrKeyNotFound`, whose own text is `"etcdserver: key not found"`.
  That is why the key-side clause names that key rather than excluding the description;
- no key's text is `dupKeyDesc`, `tooManyOpsDesc` or `authNotEnabledDesc`.

So the stronger predicate can neither make an axiom claim more nor make `v3rpcInit` unsatisfiable.

## Limits of the method

- **No Lean run.** The polarity was worked out by hand from the definitions (`grpcRunOkMd`, `grpcServes`,
  `grpcServeTok`, `grpcInvokerOk`, `etcdAddrAtW`, `v3rpcInit`). The nomention list was taken as given at `3740f857ad`.
  I did not open every `authd` client-side definition (`userClientAt`, `watchClientAt`) down to the leaves. Their
  "negative" rests on their being in preconditions, and on the posts' error arms and return values carrying no
  connection.
- **Ψe-free entries.** The sweep shows *which* handlers return the description. It does not check, entry by entry,
  that each auth-on entry's `Ψe` clause covers or excludes it. That is the in-process proofs' job, and the branch
  reports a green full build.
- **`enabledVerdict false`'s meaning** (that the flag read false at a recorded state) is `p2-authn-a3.md` §1's
  (`authnStoreOk`), not re-reviewed here.
- **Single member in `TestEtcdSweep`.** Lease forwarding and multi-member Authenticate races are covered by reading
  the code and by a3's 3-member run, not by this test.
- **grpc-go only.** The trusted Go model `models/grpc` was checked only by grep: the string does not occur in it.

## Go check

`f1-handlerdescs-ane-gotest/descs/descs_test.go`. Run it with
`cd f1-handlerdescs-ane-gotest && GOFLAGS=-mod=mod go test -count=1 -v ./descs/` (go1.27.3); the output is `f1-handlerdescs-ane-gotest/gocheck_output.txt`.
- `TestGrpcOwnErrors`: grpc v1.84 alone, the 16 probes of §1. Fails if a non-handler probe carries the description.
- `TestEtcdSweep`: the real member of §3. Fails if any call other than an `Authenticate` in an auth-off phase carries
  the description.

# `handlerDescs` gains "etcdserver: mvcc: database space exceeded" (#102)

**Status: applied on branch `d4-quota-client/2026-12-24`; an independent review of `79a0b557eec` found it sound (2026-12-24); approved by
coordinator-E (#102 8038321531).** The author's note, 2026-12-24.
Etcd's lines are of the fork at `4fdcfabf5d6e` (`examples/go.mod`), grpc's of v1.84.0.

**Why.** A client compares a call's error with `rpctypes.ErrNoSpace`. To prove that a Get, a Delete or a Compact never returns it, the error must
be known to be the handler's. `grpc.ClientConn.Invoke` says so only for the descriptions in `handlerDescs`.

## The change

`Proof/go_etcd_io/etcd/cache/v3/Base.lean`, new:

```lean
def noSpaceDesc : GoString := go!"etcdserver: mvcc: database space exceeded"
```

`Proof/google_golang_org/grpc/InvGrpcBase.lean`, `handlerDescs`:

```lean
-- old
    go_etcd_io.etcd.cache.v3.authNotEnabledDesc, -- "etcdserver: authentication is not enabled"
    go_etcd_io.etcd.cache.v3.permissionDeniedDesc] ++ -- "etcdserver: permission denied"
  go_etcd_io.etcd.cache.v3.refusalDescs
-- new
    go_etcd_io.etcd.cache.v3.authNotEnabledDesc, -- "etcdserver: authentication is not enabled"
    go_etcd_io.etcd.cache.v3.noSpaceDesc,        -- "etcdserver: mvcc: database space exceeded"
    go_etcd_io.etcd.cache.v3.permissionDeniedDesc] ++ -- "etcdserver: permission denied"
  go_etcd_io.etcd.cache.v3.refusalDescs
```

`handlerDescs_cases` gains a case. `authnNeverDescs` does not change: a client of `Compact` learns that the handler answered from the
method's registration as never refusing (`isGrpcRpcNR`), as for the other KV methods.

## The two axioms

By `fpwalk.py` on the `tcb.json` of `d2736f712d6` (`lean` plus `kubernetes.Client.Count`), `handlerDescs` reaches two axioms.

| axiom | polarity | what changes |
|---|---|---|
| `grpc.ClientConn.Invoke.wp_proof` | received: **claims more** | an attempt's error with this description is the handler's, with the handler's error outcome (`grpcInvokerOk`, `grpcAttemptErrArm`) |
| `grpc.Server.Serve.wp_proof` | **both**: mostly provided (claims less), one part received (claims more) | provided: a handler owes the caller's error outcome at this description too (`handlerErrOut`), and an interceptor that fails without the handler must not make it. Received, as for the earlier strings: grpc's decode error is not this one either (`notHandlerErr`) |

### The other fingerprints that move

`fpwalk.py` on the `tcb.json` of the change's own commit (`79a0b557eec`). Against its base (`19e361fad5f`; gate log of `39fe85d5c8e`, which differs
from it by a note) the fingerprints of 16 axioms move: the two above, and 14 through a package's initialization facts. No text of the 14 changes.

- **What changed below them.** `rpctypesInit` (`cache/v3/Base.lean`), the facts of `api/v3rpc/rpctypes`' initializer, gains `ErrNoSpace`'s cell: an
  `EtcdError` with the description. `grpcErrMapAuthOk` (`v3rpc/Base.lean`), among `v3rpc`'s facts, gains: a value of the error map with
  this description has the key `errors.ErrNoSpace`. Both are proved from the translated initializers (`wp_initialize'`), not assumed.
- **Which axioms.** `EtcdServer.leaseTimeToLive.implOk` and `.implOk_peerProto`; `auth.authStore.AuthInfoFromTLS.implOk`,
  `auth.newTokenProviderJWT.implOk`, `auth.redactToken.implOk`, `auth.tokenSimple.genTokenPrefix.implOk`; `bootstrap.wp_proofOne`, `.wp_proofRestart`,
  `.wp_proofUnserved`, `.wp_proof_dist`; `context.WithCancelValCtx.wp_core`; `txn.WarnOfExpensiveRequest.implOk`, `txn.WarnOfFailedRequest.implOk`;
  `v3rpc.logUnaryRequestStats.implOk`, the only one of the 14 that also reaches `noSpaceDesc` by name (through `grpcErrMapAuthOk`).
- **Polarity: provided, each claims less.** Each has the `isPkgInit` of its package (`WithCancelValCtx`: of `client/v3` too) in its precondition.
- **The bootstrap four also give some back**: `bootOk`, in their postconditions, holds the `isPkgInit` of packages etcdserver imports (the
  WAL's). These are parts of the `isPkgInit` of etcdserver that the same precondition takes, and persistent, so they claim nothing new.

## Why it is true of Go

1. **grpc never makes it.** "database space exceeded" is in no file of the grpc module, tests included (`TestSources`).
2. **Etcd has the string once**, at `ErrGRPCNoSpace` (`api/v3rpc/rpctypes/error.go:34`): none in the server, client, client/pkg and pkg modules
   (`TestSources`). The client's `ErrNoSpace` is made from it (`:179`).
3. **The server returns that variable in two ways**, both inside a handler:
   - the quota check in front of the handler's body, `v3rpc/quota.go:38-50`, called by `quotaKVServer.Put`, `.Txn` and
     `quotaLeaseServer.LeaseGrant` only. A transaction that stores nothing costs 0 and passes (`storage/quota.go`, `Available`, `costTxn`);
   - `togRPCError` of `errors.ErrNoSpace` (`v3rpc/util.go:48`), which only the appliers return: the capped one, `apply/capped.go:34,39,45`, and the
     quota one, `apply/quota.go:40,49,58`, each for Put, Txn and LeaseGrant.
4. **No interceptor of the server makes it.** The unary one returns `ErrGRPCNotCapable`, `ErrGRPCNotSupportedForLearner`,
   `ErrGRPCInvalidClientAPIVersion` and `ErrGRPCNoLeader` (`v3rpc/interceptor.go:50,54,64,70`).

A string assembled at run time from pieces would escape points 1 and 2.

## Through the read proxy

**The deployment's proxy** (branch `codex1-proxygo102/2026-12-23` at `1d949dc875f`, paths below `examples/etcd/dist/`):

- `readproxy.Serve` (`readproxy/readproxy.go:36-49`): one clientv3 client of all the members (`etcdstart.NewClients`, `:37`), etcd's
  `grpcproxy.NewKvProxy` on it (`:41`), a plain `grpc.NewServer()` with no interceptor (`:42`), and the KV service alone (`:43`). There is no
  Lease service.
- Only linearizable Gets go through it: `readProxy.Do` (`:28-33`) sends them to the proxy's client and every other operation, transactions
  included, to the members. It is for the KV workload's first clients (`run.go:304-309`), with auth off (`run.go:257`).
- So no Put, Txn or LeaseGrant of that deployment reaches the proxy. The test sends them through it all the same.

**How the error passes** (etcd's `server/proxy/grpcproxy`, the same at both pins):

1. The member's handler returns `ErrGRPCNoSpace`: `ResourceExhausted` with the text.
2. In the proxy, `kvProxy.Put` and `.Txn` call `kv.Do` (`kv.go:86,116`), whose `ContextError` gives `rpctypes.ErrNoSpace`, an `EtcdError`
   (`client/v3/client.go:610-617`), returned as it is.
3. `EtcdError` has no `GRPCStatus` method, so the proxy's grpc server takes the non-status path (`server.go:1461-1466`: `status.FromError`, then
   `FromContextError`): **code `Unknown`, message `err.Error()`, the same text**. The code is lost.
4. The client looks the error up by its description (`rpctypes.Error`), so it gets `rpctypes.ErrNoSpace` again, with `ResourceExhausted`.

The full proxy's `LeaseGrant` calls the raw lease client (`lease.go:81`), so its status keeps `ResourceExhausted`.

**Can the conversion make or alter the text?** It cannot make it: the message is always the error's own text (`status/status.go`, `FromError`,
`FromContextError`). It alters a message in one case, an error that wraps a status error: the whole `err.Error()` is sent, prefix included. The
proxy wraps nothing. On the wire the text is printable ASCII without `%`, which `encodeGrpcMessage` leaves alone.

**The proxy's own answers** without a member: a cached serializable Range, `ErrGRPCCompacted` from the cache, and `Unimplemented` for
`RangeStream`. The cache keeps responses, never errors, and `kv.go` and `lease.go` do not merge equal calls.

**What it means for the axioms.** The attempt's handler is then the proxy's, not the member's. The claim holds of it, and the proxy, at its own
`Serve`, owes the caller's error outcome at the new description. On `lean` the proxy's `Serve` is proved (`Proof/go_etcd_io/etcd/server/v3/proxy/grpcproxy/Forward*Linked.lean`). By
reading: its handlers take the caller's outcome at every description (`handlerErrOut_allS`), so they owe nothing more; they do not pass
on which refusal the member made.

## The test

`examples/axiomcx/nospacedesc/nospacedesc_test.go`. `TestUnaryRPCs`: one embedded member with a quota of 2 MiB, on ports the kernel picks, and clientv3 over
TCP. It calls all 38 unary methods of KV, Lease, Cluster, Auth and Maintenance (checked against the service descriptors) in three phases, and records
every attempt's description below the client's retry interceptor:

| phase | which layer refuses | methods that answered it |
|---|---|---|
| no alarm | none | none |
| alarm on, database over its quota | the gRPC quota check | `KV/Put`, `KV/Txn`, `Lease/LeaseGrant` |
| alarm on, database emptied | the capped applier | `KV/Put`, `KV/Txn`, `Lease/LeaseGrant` |

- Refused: Put; Txn with a put taken, not taken, or nested; LeaseGrant; Put with auth on.
- Not refused, and successful, with the alarm on: Get, serializable Get, Txn read-only, empty or with only a delete, DeleteRange, Compact, LeaseRevoke
  (a key attached), LeaseTimeToLive, AlarmList, the disarm.
- Every attempt answered with it is one run of that method's handler in the member that returned it, counted inside the member's interceptors.
- `errors.Is(err, rpctypes.ErrNoSpace)` agrees with the description at every call.
- A few methods are called only so that they fail for another reason: MemberPromote, MoveLeader, and Downgrade's validation.

`TestProxy`: a second member, with two proxies in front. `kvProxy` is `readproxy.Serve` but for its listener; `fullProxy` adds the Lease, Cluster,
Maintenance and Auth services as `etcd grpc-proxy` registers them.

- The whole sweep through `fullProxy`: the same table, and the same one handler run per refused attempt.
- `kvProxy`, in each phase and once more after the disarm, up to 32 equal calls at once:

| call | alarm on | member's handler runs per call |
|---|---|---|
| Put; Txn with a put | `Unknown`, the text | 1, each returned the text |
| Txn with a get, or empty; linearizable Range; DeleteRange | succeeds | 1 |
| serializable Range, cached | succeeds | 0 |
| Range at a future revision | `Unknown`, its own text | 1 |
| LeaseGrant | `Unimplemented` | 0 |
| LeaseGrant through `fullProxy` | `ResourceExhausted`, the text | 1, each returned the text |

With the alarm off, all of the writes succeed, also right after refused ones.

Measured on tundra, go1.27.3, `-race -count=6`: 6 of 6 pass, no race, about 7 s a run (`TestUnaryRPCs` 2-3 s, `TestProxy` 4 s).

## It does not mean "not applied"

The quota applier applies the write first and sets the error after it (`apply/quota.go:36-61`). The independent review ran this case: every
Put and Txn answered with the text had been applied; LeaseGrant showed both. No contract says otherwise (`noSpaceOk` owes the caller's
outcome and no more; its docstring warns of it).

## Two older gaps

Both give a client the text without the handler's error having it, and both are excluded only because no spec exists (seen by the review).

- **`grpc.SetTrailer`**: a handler's `grpc-status-details-bin` trailer replaces the message (`grpc-details-bin-trailer.md`). A future spec must
  exclude this trailer.
- **The resolver's `ReportError`**, called before any state: the call fails with that error's text. A future spec for it (`grpcResolverCCOk`)
  must exclude the strings of `handlerDescs`.

**Not covered**, by the review either: the HTTP gateway and the metrics endpoints; the Lock and Election services; a member's restart or a
snapshot while the alarm is on; Go servers other than etcd's; network faults other than one cut connection. The review ran
three members, the streaming RPCs, and the quota applier's own answer, which the author's test does not:

**Not covered by the author's test.** The quota applier's own answer (`apply/quota.go`), which needs a write that passes the gRPC check and is applied over the quota: read
in the source only; its error is the capped applier's. Streaming RPCs. More than one member. A server other than etcd's or its
proxy's. `etcd grpc-proxy`'s options (leasing, ordering, namespace), Lock and Election.

**Known caveat, older than this change:** a handler's `grpc-status-details-bin` trailer overrides the message (`grpc-details-bin-trailer.md`).

# `handlerDescs` gains "etcdserver: mvcc: database space exceeded" (#102)

**Status: not reviewed, not applied.** The author's draft, 2026-12-24. No Lean file is changed; the new text below has not been elaborated.
Etcd's lines are of the fork at `4fdcfabf5d6e` (`examples/go.mod`), grpc's of v1.84.0.

**Why.** A client compares a call's error with `rpctypes.ErrNoSpace`. To prove that a Get, a Delete or a Compact never returns it, the error must
be known to be the handler's. `grpc.ClientConn.Invoke` says so only for the descriptions in `handlerDescs`.

## The change

`Proof/go_etcd_io/etcd/cache/v3/Base.lean`, new:

```lean
/-- **`rpctypes.ErrGRPCNoSpace`'s description** (`api/v3rpc/rpctypes/error.go:34`): made only by the KV and lease handlers, for a put, a
transaction with a put in it, or a lease grant. -/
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
    go_etcd_io.etcd.cache.v3.permissionDeniedDesc, -- "etcdserver: permission denied"
    go_etcd_io.etcd.cache.v3.noSpaceDesc] ++ -- "etcdserver: mvcc: database space exceeded"
  go_etcd_io.etcd.cache.v3.refusalDescs
```

`Proof/go_etcd_io/etcd/api/v3/v3rpc/rpctypes/EtcdErrorVar.lean`, `authnNeverDescs`, for the methods with no refusal-free entry (`Compact`):

```lean
-- old
def authnNeverDescs : List GoString := [permissionDeniedDesc, userEmptyDesc]
-- new
def authnNeverDescs : List GoString := [permissionDeniedDesc, userEmptyDesc, noSpaceDesc]
```

`authnNeverDescs` reaches no axiom; that `Authenticate` never answers the string is to be proved. `handlerDescs_cases` gains a case.

## The two axioms

By `fpwalk.py` on the `tcb.json` of `d2736f712d6` (`lean` plus `kubernetes.Client.Count`), `handlerDescs` reaches two axioms.

| axiom | polarity | what changes |
|---|---|---|
| `grpc.ClientConn.Invoke.wp_proof` | received: **claims more** | an attempt's error with this description is the handler's, with the handler's error outcome (`grpcInvokerOk`, `grpcAttemptErrArm`) |
| `grpc.Server.Serve.wp_proof` | mostly provided: claims less | a handler owes the caller's error outcome at this description too (`handlerErrOut`), and an interceptor that fails without the handler must not make it. As for the earlier strings, one part is received: grpc's decode error is none of them (`notHandlerErr`) |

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
- `errors.Is(err, rpctypes.ErrNoSpace)` agrees with the description at every call.
- A few methods are called only so that they fail for another reason: MemberPromote, MoveLeader, and Downgrade's validation.

Measured on tundra, go1.27.3, `-race -count=8`: 8 of 8 pass, no race, about 3 s a run.

**Not covered.** The quota applier's own answer (`apply/quota.go`), which needs a write that passes the gRPC check and is applied over the quota: read
in the source only; its error is the capped applier's. Streaming RPCs. More than one member. A server other than etcd's.

**Known caveat, older than this change:** a handler's `grpc-status-details-bin` trailer overrides the message (`grpc-details-bin-trailer.md`).

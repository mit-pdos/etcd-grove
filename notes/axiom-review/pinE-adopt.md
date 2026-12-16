# pinE adopt (#94, 2026-12-16): adopting perennial#753 (`callerSupplied`, `TreeTypes`, `foreignCtxValue`)

Branch `p2-pinE-adopt/2026-12-16` (helper of the pinE lead), built against the unmerged Perennial PR
mit-pdos/perennial#753 (`pinE-callersupplied/2026-12-16` @ `9628cbb45`) through a `--packages` manifest; the
pin bump is the coordinator's (#9). Rulings: #94 7777204198 (design), 7777268758 (coordinator-E: families 2,
3 and (4b)), 7778866502 (status). The one-line-per-wrap list the ruling asks for:
`/shared/tmp/ps2/pinE/adopt/cs-list.md`.

## 1. The gate's test stand-ins

`etc/pin-tests/PinCheckTests.lean` declared stand-ins of `errors.TreeTypes` and `callerSupplied` until the
pin bump; they are removed in a commit of their own, which only builds once the pin is at #753 (or its
merge). Against the PR's packages: full build green, `etc/pin-check.py --selftest` 131/131.

## 2. Ruling (4b): `callerSupplied` wraps

The traces (`TRACE=1 pinone.sh`, at this branch's base with the PR's packages) of the three axioms' rows,
by who produces the value whose interface method the statement reaches (positive occurrences only):

**`grpc.Server.Serve.wp_proof`.** One caller-produced value: the error a registered handler returns. The
handler run contracts (`grpcRunOkMd`, `grpcRunNRMd`, `grpcStreamRunOk`, and their pre-F4 texts
`*Whole`) now state `callerSupplied (srvErrOk err)` of it. The occurrence it marks is `grpcErrMethodsOk`'s
self-description `descIs (ok e) m` (the handler error's own `Error()`), which Serve's code needs only to
read the handler's error (`status.FromError(appErr)`, grpc-go v1.84.0 `server.go:1461`; the unary
handler's error, `server.go:1284`). Rows: `.Error` keeps a `dyn` source (below), so the row stays; the
marked paths are now `cs .Error via grpcRunOkMd` / `grpcRunNRMd` / `grpcStreamRunOk`.

Not wrapped, because grpc (the axiom's own code) produces the value, so the tag would hide a producer-side
claim:
- `grpcDecOk` (the handler's precondition): grpc's `dec` and its errors (`serverStream.RecvMsg`,
  `server.go:1283`): `.Error`, `.Is` via `statusErrOk`/`notDescIn`;
- `srvRawStreamIs` (the stream handler's precondition): grpc's server stream's `RecvMsg`/`SendMsg` errors
  (`streamErr`, `statusErrOk`): `.Error`, `.Is`, `.Unwrap`;
- `rpcEvIs` (the stats handler's precondition): the event grpc builds; `End.Error = toRPCErr(err)`
  (`server.go:1348`, `rpc_util.go:1133-1157`), grpc's own `*status.Error` or, when `status.FromError` takes
  it, the handler's error as it is: mixed provenance, so not wrapped;
- the run context (`grpcRunCtx`, `isContext`, `libCtxOk`, `statsCtxOk`): grpc builds it. Its chains' foreign
  root is `foreignCtxValue` since the PR, so those `.Value` occurrences are `cs` automatically.

**`grpc.ClientConn.NewStream.wp_proof`.** No caller-produced value at a positive position: every remaining
occurrence is in `grpcStreamerOk`'s post, `cliStreamIs`/`cliStreamErr` (`streamErr`, `statusErrOk`), the
stream and errors of grpc's own streamer (`defaultStreamInterceptor` over `newClientStream`,
`clientconn.go:549-567`, `stream.go:225-237`). The caller's context and interceptor are at negative
positions (`pre`, not gated). No wrap; `.Error`, `.Is`, `.Unwrap` stay `dyn` (producer-side).

**`etcd_noRefusal`.** Its rows come from the premise `isServerReqM`, inside the specs of the server's
callees: `raftPropose`'s precondition (`mvcc.txnCtx ctx`: `.Done`/`.Err`/`.Deadline`/`.Value` via
`isContextDef`, `doneNil`), `isReqAuth`/`isReqAuthBound`'s precondition (`libCtxOk`, `auth.ctxDoneAny`:
`.Done`, `.Value` via `valueAt`), and the wait registry's trigger payload (`isWait` > `reqWaitRM` >
`resultΨM` > `applyErrIs`, `notCtxTree`, `ctxWrapErr`: `.Error`, `.Is`, `.Unwrap`), plus `grpcSrvNew`'s stats
handler (`rpcEvIs`, as for Serve). In each, the value is one etcd's own request path or apply thread hands to
the callee (the context the request path passes to `Propose` and `AuthInfoFromCtx`, the result the apply
thread passes to `Trigger`): code of the server the axiom is about, not of its caller. Marking these
preconditions `callerSupplied` would tag claims the axiom's own code must meet, which the ruling excludes,
and the definitions (`raftPropose`, `isReqAuth`, `applyErrIs`) are shared by the server's proofs and by other
axioms (the server's `ImplOk` axioms take `isServerReqM` too). No wrap; reported to the lead.

## 3. `ctxChain`'s `.Value` rows (measured, no change needed)

With the PR, `ctxChain`'s foreign root is `foreignCtxValue := callerSupplied …`, and the gate reports
`cs .Value via foreignCtxValue`:

| axiom | `.Value` |
|---|---|
| `WithRequireLeader.implOk` | `dyn` row gone (`cs`); `pre` findings only otherwise |
| `withVersion.implOk` | `cs` (no `dyn` conclusion row) |
| `otelgrpc.NewServerHandler.implOk` | `dyn` row gone (`cs`) |
| `grpc.Server.Serve.wp_proof` | `dyn-cb` row gone (`cs`) |
| `etcd_noRefusal` | `cs` part, but the row stays: `isContextDef`'s typed contexts (`raftPropose`'s `txnCtx`) and `valueAt` (`libCtxOk`) |

## 4. `TreeTypes`

Surveyed the in-scope rows' `errorIsTree`/`errorWalkTree` paths. None applied:
- Serve's `srvRawStreamIs` and NewStream's `cliStreamErr` (`streamErr`): grpc's stream errors; a
  `TreeTypes S [*status.Error, *errors.errorString, …]` would be a claim-more on grpc's axioms (family 1,
  with Go evidence over every error path of `serverStream`/`clientStream` and the model's transport), not a
  restatement; left to the lead as a candidate.
- noRefusal's `applyErrIs`/`notCtxTree`/`ctxWrapErr`: the server's error trees, of many types (`errors.New`
  leaves, raft's and the auth package's variables, context errors, `fmt` wraps, `bcrypt.InvalidCostError`,
  the protobuf model's errors), each tree existential per target and produced by many proofs; no single
  producer with a fixed list.
- `MultiReader`, `MarshalIRR`, net/http: other helpers' (the lead's (4a), marshal, pinB).

## Measured (full run against the PR's packages)

Full `lake build` green (78409 jobs), `etc/pin-check.py --check -v` and `--selftest` (131/131) against the PR's
packages, at this branch (log `/shared/tmp/ps2/pinE/adopt/full1.log`). Against `etc/pin-baseline.txt` of the base:

- cleared by the PR's `foreignCtxValue` (now `cs … .Value via context.foreignCtxValue`): `dyn WithRequireLeader.implOk
  .Value`, `dyn withVersion.implOk .Value`, `dyn otelgrpc.NewServerHandler.implOk .Value`, `dyn-cb
  grpc.Server.Serve.wp_proof .Value`; new `cs` lines for `etcd_noRefusal` and seven dist axioms, whose `.Value` rows
  stay (another source);
- this branch's wraps: three new lines `cs grpc.Server.Serve.wp_proof .Error via grpcRunNRMd|grpcRunOkMd|grpcStreamRunOk`;
  no row cleared (Serve's `.Error` keeps the producer-side sources above);
- also in the diff, from the base's own commits, not this branch: `io.MultiReader` rows moved to `io.Pipe` (the (4a)
  patch), `snap.DBFilePath .Error` and `grpc.ClientConn.Invoke .Error` stale (prod, isclause), `withVersion .Error`
  `dyn` -> `dyn-cb`, `withVersion .Is` stale.

`etc/tcb-report.py --check`: no axiom or `sorry` added or removed (44 fingerprint changes, with the base's own commits); fingerprints of the axioms reaching the PR's
definitions or the run contracts changed (definitional: `callerSupplied P = P`, `foreignCtxValue_eq` by `rfl`). Baselines
are the lead's to regenerate.

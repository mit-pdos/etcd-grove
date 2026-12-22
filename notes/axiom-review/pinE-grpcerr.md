# pinE grpcerr (#94, 2026-12-16): the dynamic types of the errors grpc itself produces

Branch `p2-pinE-grpcerr/2026-12-16` (helper of the pinE lead), off `p2-pinE` `b1fe0e79c72`. Family 1 of
coordinator-E's ruling (#94 7777268758): producer-side type pins, with Go evidence per pin. The grpc of these
axioms is the model `models/grpc` (grpc-go v1.84.0 with its transport replaced, translated with its bodies, pinned
by `grpc.Assumptions`), so the evidence is the model's source (file:line below and in the docstrings).

## The rows and their sources (measured, `TRACE=1 pinone.sh`, at the base)

| axiom | rows (concl) | sources |
|---|---|---|
| `grpc.Server.Serve.wp_proof` | `.Error` `.Is` `.Unwrap` (+ `dyn-typed EtcdError.Error/.Is`) | `grpcDecOk` (`statusErrOk`, `notDescIn`/`notHandlerErr` > `descIs`), `srvRawStreamIs` (`statusErrOk`; `streamErr` > `errorIsTree`), `rpcEvIs` (`statusErrOk`) |
| `grpc.ClientConn.NewStream.wp_proof` | `.Error` `.Is` `.Unwrap` | `grpcStreamerOk` > `cliStreamErr` (`statusErrOk`; `streamErr` > `errorIsTree`), also through `cliStreamIs` |
| `otelgrpc.NewServerHandler.implOk` | none of `.Error`/`.Is`/`.Unwrap` at the base (only `pre` findings since selfdesc) | `rpcEvIs` is in `HandleRPC`'s precondition |
| `etcd_noRefusal` | `.Error` `.Is` `.Unwrap` | `rpcEvIs` (as Serve) and the apply thread's errors (`applyErrIs`, `srvErrOk`, `ctxWrapErr`, `notCtxTree`, `errKeyMsg`) |

The `dyn-typed EtcdError` findings of Serve came from `descIs`'s `EtcdError` disjunct: the gate takes the first
substitution fact per variable in a conjunction, and `notDescIn`'s `descIs` offered `err = EtcdError` before any
other; a type fact stated first in the arm wins.

## Changes

1. **`srvStreamErrTy err`** (new, `InvGrpcBase.lean`): a literal disjunction `err = mkOk *status.Error #l ∨
   err = mkOk *errors.errorString #l ∨ err = mkOk connectionError #v`. Stated first in `grpcDecOk`'s error arm and
   in `srvRawStreamIs`'s `RecvMsg`/`SendMsg` error arms. Evidence (model, `models/grpc`):
   - `dec` is `wrapUnaryHandler`'s `stream.RecvMsg` (`server.go:1165-1168`) on grpc's `*serverStream`
     (`processRPC`, `server.go:1188`; `streamWrapper` is the xDS hook, unset).
   - `serverStream.RecvMsg` (`stream.go:1140-1194`): `status.Error` (`:1162`, `:1193`), `io.EOF` (`:1164`),
     `status.Error` of `ErrUnexpectedEOF` (`:1167`), `toRPCErr(err)` (`:1169`), the second `recv`'s error raw
     (`:1191`). `recv`'s errors (`rpc_util.go:1052-1067`, `:943-968`, `:784-811`, `:984-1043`): `status.Errorf`s,
     `checkRecvPayload`'s `st.Err()`, `io.ErrUnexpectedEOF` (`rpc_util.go:806-808`, `model_transport.go:1487-1490`),
     `ReadMessageHeader`'s (`model_transport.go:1466-1484`): `contextErr` (`:139-147`, always a `status.Error`) or the
     queued `recvMsg.err` (`closeStream`, `:1218-1228`), set only to `io.EOF` (`:972`), `connectionError` (`:890`,
     `:945`, `:952`, `:979`) or `contextErr(…)` (`:959`, `:977`, `:1144`, `:1429`). `toRPCErr`
     (`rpc_util.go:1132-1156`) passes `nil`/`io.EOF`, maps the context errors to `errContext*` (`status.Error`s,
     `:1128-1129`), `connectionError` and every error `FromError` refuses to `status.Error`, and returns an error
     `FromError` accepts as it is: only a `*status.Error` here.
   - `serverStream.SendMsg` (`stream.go:1088-1138`): `prepareMsg`'s `status.Errorf`s (`rpc_util.go:813-870`),
     `status.Errorf(ResourceExhausted…)` (`stream.go:1129`), `toRPCErr` of `Write`'s (`model_transport.go:1441-1462`):
     all `*status.Error`.
   - `(*Status).Err` returns `&Error{…}` for a non-`OK` code (`internal/status/status.go:125-130`).
2. **`rpcEvIs`'s `End`** (`InvGrpcStats.lean`): `End.Error = nil ∨ ∃ l, End.Error = mkOk *status.Error #l ∗
   statusErrOk (mkOk *status.Error #l)` (was `nil ∨ statusErrOk End.Error`). Evidence: the only `stats.End` the
   server builds is `processRPC`'s (`server.go:1203-1210`), `end.Error = toRPCErr(err)` for `err ∉ {nil, io.EOF}`;
   `err` is `st.Err()` (`:1223`), `status.Errorf` (`:1244`), `FromContextError(appErr).Err()` (`:1281-1282`), the
   handler's/stream interceptor's `appErr` when `status.FromError` accepts it (`:1277`, returned `:1285`), or `nil`
   (`:1288`). **The pass-through case.** `appErr` is the handler's own error, given back untouched, so this path is
   caller-supplied (adopt's reading was right). Its type is fixed anyway: the run contracts give the handler's
   error as `srvErrOk` (`statusErrOk ∨ ctxWrapErr`). `FromError` accepts a leaf `statusErrOk` error only if it has
   `GRPCStatus`, and then `grpcErrMethodsOk` gives `grpcStatusIs`, i.e. `*status.Error`. It never accepts a
   `ctxWrapErr` chain, which has no `GRPCStatus` in its tree. So `End.Error` is a `*status.Error` whoever made it.
   `toRPCErr` returns a `*status.Error` as it is (`:1151-1153`; it is none of the values or types checked first)
   and maps everything else to one (`:1128-1129`, `:1141`, `:1146`, `:1155`).
3. **`streamErr`** (`InvGrpcStream.lean`): the error tree is fixed to the error alone, `errorIsTree (Eq err) M
   target` (was `∃ S, errorIsTree S M target ∗ ⌜S err⌝`). Written `Eq err` (a partial application, not a lambda)
   so that the walk's hypothesis `S (ok ii)` becomes the equation `err = ok ii`, which the gate reads as a type
   fact once `err` is substituted by its typed value. True of every producer: every stream error is a leaf: the
   model's `*status.Error`, `*errors.errorString` and `connectionError` have no `Unwrap`
   (`internal/status/status.go:207-229`, go1.27.3 `src/errors/errors.go:69-75`, `model_transport.go:108-116`);
   the client's errors are leaves by `clientErr`. Only axioms produce it (Serve, NewStream). Consumers read
   the old shape through `streamErr_tree`.
4. **`grpcErrShape`** (`InvGrpcStream.lean`, `NewStream`'s claim on grpc's own stream errors): `(∃ l, err =
   mkOk *status.Error #l ∧ hasGRPCStatus err) ∨ ((∃ l, err = mkOk *errors.errorString #l) ∗ eofIs err)` (was
   `hasGRPCStatus err ∨ eofIs err`). This says the same thing as before with the types written out: in the model,
   as in grpc-go v1.84.0, `*status.Error` is the only type with `GRPCStatus() *Status`
   (`internal/status/status.go:216`), and `io.EOF` is `errors.New("EOF")` (go1.27.3 `src/io/io.go:44`). The
   evidence for the shape itself is the existing docstrings of `cliStreamErr` and `grpcStreamerOk`
   (`stream.go:939`, `:1065`, `:1090`, `:1254`, `:1298`, `:1301`, `toRPCErr`; `TestStreamErrorCells`).
   `grpcErrShape_old` gives back the old shape (the driver's `checkErr.spec` takes it).

No axiom, `sorry` or top-level statement was added or changed. No new class binder.

## Callers adjusted

- `grpcDecOk`'s error arm (one more conjunct at the front): `UnaryHandlerLemmas`, `UnaryHandlerNR`, QuePaxa's `Replica/UnaryHandler` (one `icases`
  pattern each).
- `srvRawStreamIs`: `srvRawStreamIs_old` gives the body without the type facts.
  `srvRawStreamIsW_of_raw` (`InvGrpcStream`) and `newStreamInterceptor` (both sites) read through it.
  `AuthWatchBridge` needed no change (it carries the failure arms whole).
- `streamErr`: `iunfold streamErr at H` became `ihave HX := streamErr_tree _ $$ H` at 8 sites: grpcdriver
  `server__Bidi`, `bidi` ×2, `server__ClientStream`, `serverStream`, and v3rpc `serverWatchStream__recvLoop`,
  `watchServer__Watch`, `LeaseServer__leaseKeepAlive`.
- `grpcErrShape`: grpcdriver `serverStream`, `bidi`, `clientStream` (through `grpcErrShape_old`, for `checkErr.spec`).
- `rpcEvIs`: no consumer takes `End`'s error apart. The producers of the other events (`writeHeaderLocked`,
  `WriteStatus`) are unchanged.

## Measured (`pinone.sh`, after the change; `/shared/tmp/ps2/pinE/grpcerr/m3.out`)

- `grpc.Server.Serve.wp_proof`: `.Error`, `.Is`, `.Unwrap` have no `concl` finding left (only `pre` ones, which are
  no rows). The `dyn-typed EtcdError.Error/.Is` findings are `pre` too. **Rows cleared: `.Error`, `.Is`,
  `.Unwrap`** (`.Value` is adopt's).
- `grpc.ClientConn.NewStream.wp_proof`: **rows cleared: `.Error`, `.Is`, `.Unwrap`** (only a `pre .Error` of
  `fmt.stringMethodSpec` remains).
- `otelgrpc.NewServerHandler.implOk`: no change in rows (its `.Error`/`.Is` were already `pre`). `End.Error`'s
  methods are now typed `*status.Error` (`dyn-typed`, `pre`: otelgrpc's classes do not pin `internal/status`).
- `etcd_noRefusal`: the `rpcEvIs` occurrences are typed (pinned). The rows `.Error`, `.Is`, `.Unwrap` stay: their
  other sources are the apply thread's errors (`applyErrIs` and below), which are etcd's own, of many types and
  producers (adopt §4). That is not grpc's, and is out of this item's scope.

## Observation (model fidelity, not a finding against the axioms)

The second `recv` of `serverStream.RecvMsg` returns its error unconverted (model `stream.go:1191`, as grpc-go).
In the model that can be a `connectionError`, a leaf. grpc-go's `transport.ConnectionError` has an `Unwrap`
method, so if the real server transport can queue one on a stream, `grpcDecOk`'s existing `statusErrOk` (a leaf
error) would be a claim about the model only. The axioms are about the model, so this changes nothing here.

## Addendum (#101 item 7, 2026-12-21): `SendMsg`'s errors are `*status.Error`s (`srvSendErrTy`)

`srvRawStreamIs`'s `SendMsg` error arm states `⌜srvSendErrTy err⌝` (a `*status.Error`) in place of
`⌜srvStreamErrTy err⌝`. The sources are change 1's `SendMsg` bullet. Coordinator-E approved it (#101 7928462969)
on the condition of a test making a server stream's `SendMsg` fail every reachable way:
`models/grpc/model_senderr_test.go` (the model, what `Serve`'s axiom covers) and, the same text,
`examples/premisefix/senderr/senderr_test.go` (grpc-go v1.84.0). The cases:
- over the send limit;
- a cancelled stream context;
- a closed client connection, through grpc and as a TCP reset under it;
- a send after the handler returned.

Each case's error is a `*status.Error` that `status.FromError` accepts, never `io.EOF`. Measured with
`-race -count=30` on both.

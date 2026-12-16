# pinE isclause (#94, 2026-12-16): `grpcErrMethodsOk`'s `Is` clause

Branch `p2-pinE-isclause/2026-12-16` (helper of the pinE lead). Ledger entry:
`/shared/tmp/ps2/pinE/isclause/ledger.md` (the lead appends it). Approved by coordinator-E (#94 7777268758).

## The change

`grpcErrMethodsOk` (`Proof/go_etcd_io/etcd/cache/v3/Base.lean`) is a definition, not an axiom; the five axioms
whose `dyn-cb .Error` rows it caused reach it through `statusErrOk` (rpctypes' package invariant, the context
errors, grpc's stats events). Its `Is` clause took `descIs target m'` for any target, and `descIs`'s third
disjunct asserts `errorMsgIs target m'`, the behaviour of `methods target.ty "Error"` of a target whose type
nothing fixes. Now the hypothesis is

    ∀ tii : GoInterfaceOk, ⌜target = GoInterface.ok tii ∧ tii.ty = *status.Error⌝ -∗ descIs target m'

so the gate's G-1 substitution types the target (`*google.golang.org/grpc/internal/status.Error`).

Why true: the clause now claims `false` for a non-`*status.Error` target. Producers:
- `*status.Error` (`Proof/google_golang_org/grpc/status/Error.lean`, through `status.wp_Error_Is`,
  `Proof/google_golang_org/grpc/internal/status/ErrorMethods.lean`): grpc v1.84.0
  `internal/status/status.go:222-228`, `tse, ok := target.(*Error); if !ok { return false }`; proved over the
  translated body (it used the target's description only in the `*Error` branch).
- `rpctypes.EtcdError` (`Proof/go_etcd_io/etcd/api/v3/v3rpc/rpctypes/Error.lean`): no `Is` (etcd
  `api/v3rpc/rpctypes/error.go:248,252`): vacuous.
- `*errors.errorString` (`client/v3/ErrorsNewOk.lean:167`, `grpcdriver/svc/StreamDefs.lean:114`,
  `k8s.io/apiserver/.../etcd3/Base.lean:567`; `context.Canceled` is one): no `Is` (go1.27
  `src/errors/errors.go:73`): vacuous.
- leaf errors given `methodSet e.ty !! "Is" ≠ some _` (`apply/Base.lean:417` `statusErrOk_of_leafMsg`,
  `client/v3/ErrorsNewOk.lean:220` for `clientErrTys`, which includes `context.deadlineExceededError`, no `Is`,
  go1.27 `src/context/context.go:176-178`): vacuous by the hypothesis.

The consumer, `errors.IsStatusErr.wp_proof` (`Proof/errors/IsStatusErr.lean`), has `descIs target m'` in hand
and passes it under the premise; `errors.IsStatusErr.spec` is unchanged. No axiom, no top-level statement changed.

## Rows (measured with `pinone.sh`, conclusion rows only; `pre` findings are not gated)

| row | after |
|---|---|
| `dyn-cb WithRequireLeader.implOk .Error` | gone |
| `dyn-cb context.WithCancelValCtx.wp_core .Error` | gone (and its unpinned `*status.Error.Error`) |
| `dyn-cb grpc.ClientConn.Invoke.wp_proof .Error` | gone |
| `dyn-cb storage.NewBackendQuota.wp_proof .Error` | gone |
| `dyn-cb otelgrpc.NewServerHandler.implOk .Error` | stays |

otelgrpc's row has a second source: `rpcEvIs`'s `stats.End` event carries `statusErrOk v.Error'` of an arbitrary
error, given to the handler's callback, so `grpcErrMethodsOk`'s other premise `descIs (GoInterface.ok e) m` (the
error's own description, `e` untyped, under the held guard `methodSet e.ty !! "Is" = some _`) is a positive
occurrence of `methods e.ty "Error"`. Its typed `*status.Error.Error` (the target's, now typed) is also unpinned;
no class binder was added since the untyped occurrence keeps the row anyway. Closing it needs either a type fact
for the event's error or the self-description restated the same way (asked only of a `*status.Error` `e`, which
needs every `Is`-having `statusErrOk` error to be one: true of the code translated here, but a stronger
`statusErrOk`).

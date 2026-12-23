# `encoding.json.Marshal` of a continue token (2026-12-23)

**Verdict: the axiom was wrong of the translated program, and is retired.** `encoding.json.Marshal.wp_proof` is now a
theorem with the same specification, over methods generated for the token's type. The configuration, generator, test
and spec changes were approved by coordinator-E at `7716a335f0e` (#91 7982283725).

## The old axiom

For `l ↦{dq} t` with `t : storage.continueToken` and `t.APIVersion' = "meta.k8s.io/v1"`, `json.Marshal(l)` returned no
error and fresh bytes `tokJson rv start` (`tokJson` opaque), the token unchanged: true of Go's `encoding/json`.

The program the closed theorems are about calls our model of it (`models/encoding/json/model.go`). `marshalAny` uses a
type's generated `JSONModelMarshalPtr`/`JSONModelMarshal`, then `marshalElems` (slices only), then the registered
codec, and `getCodec` is stuck when there is none. `continueToken` had no generated methods and no k8s program calls
`SetCodec`, so the call was stuck on every token, and the axiom said it was safe.

Checked in Lean, at etcd-grove `14cb55d9b162` and Perennial `9ee4e13407b1` (`fresh`: `codecMu` zero, `codec` nil):

| theorem | statement | axioms beyond the three standard ones |
|---|---|---|
| `prog_safe` | `isPkgInit json ∗ fresh ∗ l ↦ t ⊢ WP json.Marshal(l) {{ True }}` | the old axiom |
| `prog_never_returns` (`HasExt reflectExt`) | `isPkgInit json ∗ fresh ⊢ WP json.Marshal(l) @ MaybeStuck {{ False }}` | none |
| `dispatchable_false` | "a generated method or a registered codec" `∗ fresh ⊢ False` | none |

This is not a derivation of `False`: the second triple allows stuck executions, so it says the call never returns, and
the two were not combined. No closed theorem's statement was shown false. The third says why the axiom could not just
be given that premise: its callers could not have met it.

## Did the closed theorems' programs reach the call?

Yes: a List with more items than its `Limit` returns a continue token (`GetList`, `PrepareContinueToken`,
`EncodeContinue`), and the drivers' workloads draw such Lists. "Run with coverage" is `go test -coverpkg` counting
`continue.go:88`. "Run, instrumented" is a scratch copy of apiserver recording each call and its stack, used where a
process does not exit normally or is a child of the test. Real Go, go1.27.3; the calls succeed there.

| theorem | how known | result |
|---|---|---|
| `k8s_robust_single_process`, `k8s_safe_single_process` | run with coverage | reached: `MainChecked(3,4,60,0,0,4,3,4)` 11 times; `Main` 7 times |
| `k8s_safe_nocrash`, `k8s_robust` | run, instrumented: `TestDist -short`, `DIST_OPS=200`, 3 members, one of them killed once | reached 6 times: once on each of 3 API server machines, 3 times on the store's orchestrator (its model of the store) |
| the same | the same at the default 30 operations a client, 2 runs | not reached in either: no such List was drawn |
| `k8setcd3_Main`, `k8setcd3_MainCluster`, `k8setcd3_MainPartition` | run, instrumented | reached, by the store and by the driver's checkers: 5, 9 and 51 times |

Read only:
- `TestDist` runs the theorems' machine programs in the harness's own deployment; that the theorems' deployments allow
  the same draws (they need a unary client and an operation) was read, not run.
- `json.Unmarshal` of a token (`DecodeContinue`) is not reached, since no driver sends a token back. The two coverage
  runs did not hit it either.
- No other `encoding/json` call without generated methods was found reachable in these programs.

## What the theorem rests on

`storage.continueToken` gets jsongen's same-package methods (`etc/goose.py`, project k8s-apiserver's
`jsonmodel_roots`). `Marshal` is proved from the model's own `Marshal` (proved), the generated `JSONModelMarshalPtr`
and `jenc_continueToken` (proved), and `jsoncodec`'s appenders (proved); `tokJson` is a definition. Its link takes
`HasExt reflectExt`, which the closed theorems already had.

**What remains trusted**: that jsongen's generated methods, translated in place of the real, reflection-based
`encoding/json`, behave like it for `continueToken`. Nothing in Lean relates the two. The evidence is differential
tests against go1.27.3's `encoding/json`:

- `examples/models/jsonetcd/jsonmodel_forks.py --module examples/k8s/etcd3` (now in `etc/gates.sh`): the generated
  methods, marshal and unmarshal, on random values and mutated encodings;
- `examples/k8s7e2attack`, `TestMarshalToken`: a Go copy of `tokJson` over the same appenders, on every string of one
  and two bytes (alone and before a multi-byte rune) at `rv = -1`, and on chosen keys (invalid UTF-8, HTML characters,
  control characters, U+2028/U+2029, 1 MiB) at `rv` 0, 1, -1 and the two extremes.

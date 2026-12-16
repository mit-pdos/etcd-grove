# pinE selfdesc (#94, 2026-12-16): `grpcErrMethodsOk`'s `Is` clause without the error's own description

Branch `p2-pinE-selfdesc/2026-12-16` (helper of the pinE lead), after pinE isclause
(`notes/axiom-review/pinE-isclause.md`). Ledger entry: `/shared/tmp/ps2/pinE/selfdesc/ledger.md` (the lead appends it).

## The change

`grpcErrMethodsOk` (`Proof/go_etcd_io/etcd/cache/v3/Base.lean`, a definition in `statusErrOk`) had, under the guard
`methodSet e.ty !! "Is" = some (Is(error) bool)`,

    □ ∀ target m m' Φ, descIs (ok e) m -∗ (∀ tii, ⌜target = ok tii ∧ tii.ty = *status.Error⌝ -∗ descIs target m') -∗
      ▷ (∀ b, ⌜b = true → m = m'⌝ -∗ Φ #b) -∗ WP (e.Is target) {{Φ}}

The caller of `Is` supplied `descIs (ok e) m`, whose third disjunct is `errorMsgIs e m`: `methods e.ty "Error"` of an
`e` whose type nothing fixes, positive in every axiom that calls `err.Is` on an error it was given. Now:

    ⌜e.ty = *status.Error⌝ ∗ ⌜methodSet e.ty !! "GRPCStatus" = some (GRPCStatus() *Status)⌝ ∗
    ∃ s c m, status.grpcStatusIs e s c m ∗
    □ ∀ target m' Φ, (∀ tii, ⌜target = ok tii ∧ tii.ty = *status.Error⌝ -∗ ∃ s' c', status.grpcStatusIs tii s' c' m') -∗
      ▷ (∀ b, ⌜b = true → m = m'⌝ -∗ Φ #b) -∗ WP (e.Is target) {{Φ}}

The clause gives the error's own status (its message `m`), and asks the target's as `grpcStatusIs` (no `descIs`), so
no `errorMsgIs` remains in it.

## Why true (it claims more of producers: an error with `Is` is a `*status.Error`)

Producers (isclause's list, `grep -rn grpcErrMethodsOk Proof`; none added since):
- `*status.Error` (`Proof/google_golang_org/grpc/status/Error.lean`): grpc v1.84.0 `internal/status/status.go:216`
  (`GRPCStatus`), `:222-228` (`Is`: `false` unless `target.(*Error)`, then `proto.Equal` of the two statuses),
  `:125-130` (`Err()` builds `&Error{s: s}`). The proof already had the method-set fact `hGS` and `grpcStatusIs` of the
  allocated error; `status.wp_Error_Is` (`.../internal/status/ErrorMethods.lean`) takes the target's `grpcStatusIs`
  (it only used `descIs_GRPC` of the target's `descIs` to get it).
- `rpctypes.EtcdError` (etcd `api/v3rpc/rpctypes/error.go:248,252`), `*errors.errorString` (go1.27
  `src/errors/errors.go:73`), `context.deadlineExceededError` (go1.27 `src/context/context.go:176-178`), and the leaf
  errors given `methodSet e.ty !! "Is" ≠ some _` (`statusErrOk_of_leafMsg`, `clientErrTys`): no `Is`, vacuous (their
  proofs, `iintro %h; exact absurd ...`, build unchanged).

Consumer: `errors.IsStatusErr.wp_proof` (`Proof/errors/IsStatusErr.lean`) turns the caller's `descIs err m` and
`descIs target m'` into `grpcStatusIs` (new `descIs_statusError`, from the clause's type and `GRPCStatus` facts) and gets
`m = m'` through `status.grpcStatusIs_agree`. `errors.IsStatusErr.spec` unchanged; no axiom or top-level statement
changed; no new axiom or `sorry`.

## Rows (measured with `pinone.sh`; `/shared/tmp/ps2/pinE/selfdesc/pin1.log`)

| row | before | after |
|---|---|---|
| `dyn-cb otelgrpc.NewServerHandler.implOk .Error` | `.Error concl` (and `T:*status.Error.Error concl`) | gone (`.Error pre` only) |
| `dyn-cb grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk .Error` | `.Error concl` (and `T:*status.Error.Error`) | gone (`.Error pre` only) |

otelgrpc's precondition finding `T:rpctypes.EtcdError.Is pre` became `T:*status.Error.Is pre` (pre, not gated).

**Built**: full `lake build` on the VM.

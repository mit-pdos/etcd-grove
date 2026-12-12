# S18 (`backendUnderQuota`) Counterexamples and Revisit Notes

Date: 2026-12-12
Branch: `agy1-s18/2026-12-12` (off `robust-int/2026-12-12` @ `e8dee99bdec`)
Status: **Closed as untrusted coverage** per coordinator/Nickolai decision (`#92 #issuecomment-7660897920`, option (a)): keep `apply.backendUnderQuota` and `storage.NewBackendQuota.wp_proof` untouched on the path to `etcd_robust`; revisit alongside SCW generalization via `#89`'s NOSPACE modeling route.

## Trusted boundary audited (left untouched)

- `Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Contracts.lean:825-840`: declares opaque `apply.backendUnderQuota : Prop` and `apply.isQuota` (whose `Available` always returns `true` for every `quotaReqOk` request).
- `Spec/go_etcd_io/etcd/server/v3/storage/NewBackendQuota.lean:33-39` / `Proof/go_etcd_io/etcd/server/v3/storage/NewBackendQuota.lean:24`: trusted axiom `storage.NewBackendQuota.wp_proof` returning `apply.isQuota` for any signed `cfg : w64`, any `apply.quotaBackend be` (`backend.metricsInv b`, which carries no size bound or post-close value), and any `quotaReqOk` request.

## Counterexamples to a universal arithmetic replacement

Every counterexample below is formally proved in `Proof/go_etcd_io/etcd/server/v3/storage/BackendQuotaAvailableCov.lean` and/or `Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/QuotaApplierCov.lean`, and reproduced against the pinned etcd fork (`8b012706e4ed`) in `examples/premisefix/hservechecks/quota_s18_test.go` (4/4 tests passing in 5.58s).

1. **64-byte positive quota fails at size 0 (`witness_leaseGrant_64_fails`).**
   - `cfg = 64` (positive), `be.Size() = 0`, request `LeaseGrant` (`leaseOverhead = 64`).
   - `0 + 64 < 64` is `false`. Because `NewBackendQuota.spec` quantifies over arbitrary `cfg`, no workload bound on a specific cluster configuration can imply `isQuota` universally.

2. **Exact strict-threshold boundary (`witness_put_1MiB_boundary_fails`, `availPost_boundary_eq_false`, `TestQuotaS18StrictThresholdAlarmAndNoWrite`).**
   - `QuotaBackendBytes = 1 MiB` (`1,048,576`), `be.Size() = 24,576`, `Put` with 1-byte key and `1,023,743`-byte value (`costPut = 256 + 1 + 1,023,743 = 1,024,000`).
   - `24,576 + 1,024,000 = 1,048,576 = quota`; `Available` checks strict `<`, returns `false`, raises the `NOSPACE` alarm, returns `ErrNoSpace`, and writes nothing (`rev` unchanged, `Get` empty).
   - One byte smaller (`1,023,742`-byte value, sum `1,048,575 < 1,048,576`; `witness_put_1MiB_below_passes`, `availPost_below_true`) succeeds and persists with no alarm.

3. **Signed 64-bit wraparound at `sz = 2^63 - 1` (`witness_signed_wraparound`).**
   - `BackendQuota.Available` computes `b.be.Size() + int64(cost) < b.maxBackendBytes` in wrapping `int64` arithmetic (`Code/go_etcd_io/etcd/server/v3/storage.lean:870`).
   - Even when `rm.fits` holds (`QuotaReq.leaseGrant.cost = 64 < 2^63`), at `sz = 2^63 - 1` and `mx = 1,048,576`, `sint.Z (sz + 64) = -2^63 + 63 < 1,048,576`, so Go returns `true` despite mathematically exceeding the quota.
   - Any natural-number threshold lemma (`avail_cmp_eq_nat`, `availPost_boundary_eq_false`, `availPost_below_true`) therefore requires **both** `0 ≤ sint.Z sz` and `sint.Z sz + rm.cost < 2^63`, not just `rm.fits`.

4. **`Put` with `IgnoreValue = true` still charges `len(Value)` (`witness_put_ignoreValue_charged`, `TestQuotaS18StrictThresholdAlarmAndNoWrite`).**
   - `costPut` computes `256 + len(r.Key) + len(r.Value)` on the wire `PutRequest`, even when `IgnoreValue = true` causes MVCC (`txn.putTxnOp`) to project the request to `.putIgnVal key leaseID` and discard `Value`.
   - Verified in Go: a raw gRPC `PutRequest{Key: "q-ign", Value: 1,023,739 bytes, IgnoreValue: true}` at `size = 24,576` (`cost = 1,024,000`, sum `= 1 MiB`) fails with `ErrGRPCNoSpace`, raises the `NOSPACE` alarm, and leaves the prior value untouched. Any quota specification must preserve the wire model (`storage.quotaReqOkM`), not the MVCC projection.

5. **Unused larger `Txn` branch is charged (`witness_txn_unused_else_branch_charged`, `TestQuotaS18StrictThresholdAlarmAndNoWrite`).**
   - `costTxn` charges `max(cost(Success), cost(Failure))` recursively. A `Txn` with empty `If` (so `Then` always runs), a small `Then` `Put`, and an at-quota `Else` `Put` is refused with `ErrNoSpace`, raises `NOSPACE`, and writes neither branch.
   - Conversely, a fitting zero-cost `Txn` (no puts in either branch, `apply.txnHasPut = false`) bypasses `be.Size()` completely (`wp_zero_cost`, `wp_zero_cost_txn`, verified in Go after the backend grows).

6. **Apply-side `NOSPACE` after committed write (`apply.quotaApplierV3.Put.wp_nospace_after_write`, `TestQuotaS18ApplyNoSpaceAfterWrite`).**
   - Unlike the gRPC request check (`v3rpc.quotaAlarmer.check`), `apply.quotaApplierV3.{Put,Txn,LeaseGrant}` checks `a.q.Available(p)` and **still executes the inner applier** when `ok = false`. If the inner applier succeeds (`err == nil`), the write commits to MVCC (`Outcome.applied log' true`) and `quotaApplierV3` replaces `err == nil` with `errors.ErrNoSpace`.
   - Verified in Go via `EtcdServer.Put` directly at `size + cost == quota`: returns `servererrors.ErrNoSpace`, yet `Get` returns the written key/value and `rev` advances; `applyEntryNormal` raises `NOSPACE` and installs `cappedApplierV3`, after which a subsequent `Put` returns `ErrNoSpace` with no write.

7. **Stale closed backend handle after snapshot swap (`availPost_stale_handle_divergence`, `TestQuotaS18ControlledSwapStaleHandle`).**
   - `v3rpc.newBackendQuota` captures `be := s.Backend()` before calling `Available`. An intervening `applySnapshot` can swap `s.be` to a fresh smaller backend `beNew` and call `beOld.Close()` before `Available` invokes `beOld.Size()`.
   - `backend.metricsInv` keeps atomic size reads safe after `Close()`, returning `beOld`'s last size rather than `beNew`'s. With `quota = oldSz`, `qStale.Available(LeaseGrant)` returns `false` on closed `beOld` (`217,088` bytes) while `qFresh.Available(LeaseGrant)` returns `true` on `beNew` (`16,384` bytes).
   - A run-scoped quota premise would therefore have to bound every member's backend size across all generations, including detached handles captured before swap; commit index / `srvLockQ` does not determine backend size.

## Starting points for the revisit (#89 NOSPACE route)

All untrusted building blocks are already proved and green on `agy1-s18/2026-12-12`:
- `storage.NewBackendQuota.wp_concrete` (`BackendQuotaAvailableCov.lean`): concrete WP for all three config branches (`cfg < 0` passthrough, `cfg = 0` 2 GiB default, `cfg > 0` configured limit).
- `storage.BackendQuota.Available.wp_exact` / `wp_zero_cost` / `wp_erasure` (`BackendQuotaAvailableCov.lean`): exact wire-cost + zero-cost bypass + parameterized `Size` WP + wrapping `int64` comparison.
- `apply.quotaApplierV3.Put.wp_nospace_after_write` (`QuotaApplierCov.lean`): concrete WP emitting `Outcome.applied log' true` (`ErrNoSpace` after write) when `Available` returns `false`.
- Remaining work when revisiting: widen `apply/Chain.lean`'s `.quota` arm from identity to `quotaOutcomeOf`, update `etcdserver/NoSpaceDead.lean` and `v3rpc/quotaAlarmer__check.lean` to model the NOSPACE alarm/error path, and retire `storage.NewBackendQuota.wp_proof` and `apply.backendUnderQuota`.

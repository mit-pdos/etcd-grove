# cindex step 2 (keepfix (c) step 2): Go witnesses at the pinned fork `94728676f`

Go tests kept as text (they use the fork's internal packages, so they run inside a checkout of `upamanyus/etcd` at
`94728676f`, not in this repository's Go modules). Copy the file, without `.txt`, into the package named below and run
`go test -run NAME` there (toolchain `etc/goose.py`'s `GO_TOOLCHAIN`).

- `cindex_rtzero_test.go.txt` → `server/etcdserver/cindex/` (`TestRaftTermKeyNeverZero`): the raft-term key
  `consistentIndexRaftTerm` never holds raft term 0. Its only writer (`UnsafeUpdateConsistentIndexRaftTerm`, called only
  from `UnsafeSave`, cindex.go:149) skips raft term 0 (schema/cindex.go:83-86), so a save in a restart's boot window
  (raft term 0, before bootstrap.go:724's `SetRaftTerm`) keeps the last non-zero `(index, rt)`, and catch-up reads that
  or a tag different from `ci`, which it refuses (bootstrap.go:769-770). Why raft's boot law (law 3) and `rkCert` keep
  `rt ≠ 0` (#92 7581960091 §3, ledger 2026-12-10 "cindex step 2"). PASS at `94728676f` (2026-12-10).
- `bootstrap_caseb_test.go.txt` → `server/etcdserver/` (the case (B) spike's two tests): `catchUpWithBackend`'s case (B)
  (the WAL lacks `ci`, B1, or holds another term there, B2) is reached from a real raft v3.7.0 `RawNode` Ready at every
  crash point of bootstrap's own writes, and handled correctly. The Go witness for the `ahead` restart case's
  satisfiability (#92 7581794199, `/shared/tmp/etcd-grove-d4/caseb/VERDICT.md`). PASS at `94728676f` (2026-12-10).
- `bootstrap_discard_window_test.go.txt` → `server/etcdserver/` (`TestBootstrapDiscardWindowCrash`, #92 tornwin): a
  crash in `wal.Discard`'s window, after its rename and before its directory sync, at bootstrap's discard of a WAL with
  nothing saved. With the rename lost, `Exist` is true, `Unsaved` is `(true, nil)`, `Discard` runs again and the member
  boots fresh. With the rename kept (an unnamed WAL), `Exist` is false and `Create` boots fresh. This is the Go witness
  for `walRepCF … .none` admitting the unnamed WAL (ledger "#92 tornwin", "#92 tornwin stage 2"). PASS at fork
  `ffcd2bf` (2026-12-10). `TestBootstrapDiscardWindowSecondTear` (#92 tornwin-md, (B)): after the `Unsaved` that
  answered `(true, nil)`, every image losing one sector, a pair of sectors or a suffix of sectors after `Create`'s
  records (whole sectors, configuration C) answers `(true, nil)` or an error, never `(false, nil)`. PASS at `ffcd2bf`
  (2026-12-10, go1.27.3).

## Lesson: reach checks walk what the implementation touches (coordinator-E, #84 7587625146)

GAP-B's (a1) (a persistent result in `backend.Snapshot`'s observation) was approved on a reach check of the two spec
names only (`backend.backend.Snapshot.spec`, `mvcc.api.mvccImage_snapshot.law`: no axiom). Its implementation had to
change the backend's commit invariant (`obsWand`, `regTok`, `regEntry`, inside `isBackend`), which 28 axioms reach (per-group walk by
declaration name). It was dropped for (a2). Before proposing a change as internal, walk every definition the
implementation will touch (the invariants a spec's proof stores its parameters in), not just the spec names.

# pinE walerr (#94, 2026-12-16): the WAL's error variables and `os`/`io/fs`'s `ErrClosed` typed

Two package facts named an error of no type, so the pin gate reported their method claims as `dyn` rows
of every axiom whose statement reaches them (traced for `bootstrap.wp_proof{One,Restart,Unserved}`).
Neither change is to an axiom. Both are package facts proved in generated `Init` files, and both now claim
more than before. Ledger text: `/shared/tmp/ps2/pinE/walerr/ledger.md`.

## `wal.errVar` (`Proof/go_etcd_io/etcd/server/v3/storage/wal/PkgInit.lean`)

- Before: `∃ e, X ↦□ e ∗ errOk e ∗ errIsTerm e ∗ errTreeTerm e`. Rows: `.Is`, `.Unwrap` (through
  `errTreeTerm > errors.errorIsTree > errorWalkTree > errorWalkNode`, the existential tree's members).
- After: `∃ msg, errVarCell X msg` (`X ↦□ interface.mkOk (ptr errors.errorString) #x` with the message
  cell). The old body is now a lemma, `wal.errVar_ok` (it takes `[errors.Assumptions]`, which
  `wal.Assumptions` provides, and `isPkgInit errors`, which the proofs get with `iPkgInit`). The new
  `errStrCell_Error` (`Proof/errors/NewVarCell.lean`) proves `Error()` from the cell.
- Go evidence (fork `319645612`, project `etcd`): `server/storage/wal/util.go:28`, `wal.go:74-80`,
  `wal.go:996`, `wal.go:1484`; `wal/walpb/record.go:24`. All are `errors.New`, or
  `ErrCRCMismatch = walpb.ErrCRCMismatch`.
- Callers adjusted: `readWALNames`, `WAL__Save`, `validSnapshotEntriesPinned`, `Unsaved`, `parseWALName`,
  `dropStart`, `WAL__ReadAll` (×4). `InitLinked.lean` is regenerated from `etc/gen-init.py` (`_walErrVar`
  and the `ErrCRCMismatch` clause, using walpb's cell).

## `ErrClosed` in `io.fs.isPkgInit_inst` / `os.os_is_pkg_init_inst` (`Proof/os/PkgInit.lean`)

- This is the `.Error` source inside `walShPers`: `wal.isPkgInit_inst > fileutil.isPkgInit_inst >
  {os, io.fs, path.filepath, zap...} > fmtErrorOk > fmt.stringMethodSpec`. It is not an error the WAL
  holds. It is `ErrClosed` in the `os` and `io/fs` package facts.
- Before: `∃ e, fmtErrorOk e ∗ ErrClosed ↦□ e`. After: `∃ x, fmtErrorOk (mkOk (ptr errorString) #x) ∗
  ErrClosed ↦□ mkOk (ptr errorString) #x`, the same form as `ErrNotExist`'s conjunct.
  `os.errClosed_of_pkgInit` keeps its statement.
- Go evidence (go1.27.3): `io/fs/fs.go:162,168`, `internal/oserror/errors.go:17`, `os/error.go:24`.
- Generated: `Proof/io/fs/Init.lean`, `Proof/os/Init.lean` and the parts' `os/Init.lean` copies
  (`etc/gen-init.py`, `_lfs_fs_cl_ok`), plus `RaftTla`'s copy (`etc/gen-raft-tla.py`).

## `ErrLocked` in `fileutil.fileutilInit` (`Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/PkgInit.lean`)

- Once the `os`/`io.fs` paths were pinned, the remaining `.Error` source in `walShPers` was
  `wal.isPkgInit_inst > fileutil.isPkgInit_inst > fileutil.fileutilInit > errOk`.
- Before: `∃ e, ErrLocked ↦□ e ∗ errOk e`. After: `∃ e x, ⌜e = ⟨ptr errorString, #x⟩⌝ ∗ ErrLocked ↦□ e ∗
  errOk e`, with the pin first.
- Go evidence: `client/pkg/fileutil/lock.go:22` (fork `319645612`), `errors.New("fileutil: file already locked")`.
- Adjusted: `TryLockFile.lean` (two `icases` patterns) and the generated `InitLinked.lean` (`etc/gen-init.py`).

## Measured

`pinone.sh` with `TRACE=1`, run after a full `lake build` (green) of this branch, on
`bootstrap.wp_proof{One,Restart,Unserved}`: no `.Is`, `.Unwrap` or `.Error` path goes through the WAL,
`os`, `io/fs` or `fileutil` any more. The remaining `.Is`/`.Unwrap`/`.Error` come from net/http
(`transport.peerRtOk > http.roundTripperOk > http.errStrOk`, pinB), plus `.Error` in wp_proofOne from
`cache.v3.grpcErrMethodsOk` (helper isclause).

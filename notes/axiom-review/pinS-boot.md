# pinS boot: the server's bootstrap rows, the zap loggers (etcd-grove#94 batch S, 2026-12-16)

Helper "boot" of the pinS lead. 33 rows (`/shared/tmp/ps2/pinS/boot/rows.txt`). No spec a caller
sees changed (no ledger entries); `bootstrap.wp_proof_dist` untouched. No FALSE axiom found.

## Proved (axiom removed)

### `NewRaftLoggerZap.implOk` (rows: dyn `.?`, dyn-cb `.Error`) -- proved
`server/v3/etcdserver/zap_raft.go:39-44` (`skipCallerLg := lg.WithOptions(zap.AddCallerSkip(1)); return &zapRaftLogger{lg: skipCallerLg,
sugar: skipCallerLg.Sugar()}`, the one return path) translated (it was `trusted`),
with `zapRaftLogger.{Debugf,Infof,Warningf,Errorf}` (`zap_raft.go:61,69,77,85`: each calls the sugared
`Debugf`/`Infof`/`Warnf`/`Errorf`), the methods `isLogger` (raft's logger contract) names. The opaque
`NewRaftLoggerZap.impl`, `NewRaftLoggerZap.implSpec` and `axiom NewRaftLoggerZap.implOk` are gone;
`Proof/.../etcdserver/NewRaftLoggerZap.lean` is a theorem over zap's specs below, its statement
unchanged. Both rows go with the axiom.

### `backend.newBoltLoggerZap.wp_proof` (rows: unpinned, dyn `.?`) -- proved
`server/v3/storage/backend/backend.go:1135-1138` (`lg := bcfg.Logger.Named("bbolt"); return
&zapBoltLogger{lg.WithOptions(zap.AddCallerSkip(1)).Sugar()}`, the one return path) translated (it was
names-only), with `zapBoltLogger.Warningf` (`backend.go:1148-1150`, calls `Warnf`) and the promoted
`Debugf`/`Errorf`/`Infof` of the embedded `*zap.SugaredLogger` (explicit toml entries, so they get
their `MethodUnfold`). The post `boltLogger l ∗ l = mkOk *zapBoltLogger lc` is unchanged; the axiom is a
theorem over zap's specs. Both rows go with the axiom.

### zap: new specs and proofs (all over the translated code; no new trusted entry)
`Spec/go_uber_org/zap/{AddCallerSkip,Logger__WithOptions,Logger__Sugar,SugaredLogger__log,
SugaredLogger__{Debugf,Infof,Warnf,Errorf}}.lean` and their proofs in `Proof/go_uber_org/zap/`:
- `AddCallerSkip(k)` (options.go:108): returns an `optionFunc` whose `apply` only moves the
  logger's `callerSkip` (`zap.callerSkipOpt`, Defs.lean).
- `Logger.WithOptions` (logger.go:169): clone, then each option's `apply` on the clone; options
  `callerSkipOpt`; keeps `zapLoggerN` (callerSkip is the only field touched).
- `Logger.Sugar` (logger.go:146): clone with callerSkip+2, wrapped; `zap.sugarOk` (base a
  `nopLoggerB` logger).
- `SugaredLogger.log` (sugar.go:346) at levels below DPanic: `Core().Enabled(lvl)` is false on
  the `nopCore`, so it returns at once. `Debugf/Infof/Warnf/Errorf` (sugar.go:197/203/209/215) call
  it at Debug/Info/Warn/Error.
Toml lines added: `Code/go_uber_org/zap.toml` translate: `Logger.WithOptions`, `AddCallerSkip`,
`optionFunc.apply`, `Logger.Core`, `DPanicLevel`, `SugaredLogger.log`, `SugaredLogger.{Debugf,Infof,
Warnf,Errorf}`. `Code/.../storage/backend.toml` translate: `newBoltLoggerZap`,
`zapBoltLogger.{Warningf,Debugf,Errorf,Infof}`. `Code/.../etcdserver.toml`: `NewRaftLoggerZap` moved
from `trusted` to `translate`, with `zapRaftLogger.{Debugf,Infof,Warningf,Errorf}`.
Links: `etc/link-lean-first-{server,backend}.txt` (the zap entries and the callees), Links regenerated.

## Findings (rows stay)

### `snap.Snapshotter.DBFilePath.implOk` `.Error` -- type pinned in fact, row stays
Its errors are `*fs.PathError` on every path (go1.27.3 `os/file_unix.go:265` open, `os/dir_unix.go:89`
readdirent; `Readdirnames(-1)` never returns `io.EOF`) or `ErrNoDBSnapshot` (`*errors.errorString`,
`snap/db.go:118`). `dirReadOk` already covers both; a type pin would name `*io/fs.PathError.Error`,
names-only in Perennial (stdlib), so the key stays unpinned. Needs Perennial's `fs.PathError.Error`.

### `storage.NewBackendQuota.wp_proof` dyn-cb `.Error` -- finding
Dp through `isPkgInit rpctypes` (`grpcErrMethodsOk descIs errorMsgIs`). The function is translated
(storage.toml:37) but its proof waits on the opaque `apply.backendUnderQuota` (Contracts.lean:904): no
opaque to witness over, and a witness assuming False would be dishonest.

### `bootstrap.wp_proof{One,Restart,Unserved}`
- `.?`: also comes through `bbolt.dbLogger`/`bbolt.boltLogger` (bbolt's reps take a generic logger),
  not only raft's; pinning the raft logger alone does not clear the row. Left as is.
- dyn-cb `.String`: bbolt's `logArgOk` on caller-supplied arguments (any `fmt.Stringer`): finding.
- `.RoundTrip`/`.Is`/`.Unwrap`/`.Error`: net/http (option (a)); `*http.Transport.RoundTrip` is
  names-only (helper http's area).
- `.Add`/`.Observe`: the WAL's metrics; fixable by exposing the metric types in the public
  `prometheus.NewHistogram.spec`/wal `Init` facts (gen-init.py's wal SPECIAL entry) -- not done here.
- `.OnPreCommitUnsafe`: `isBackendS` hides the backend's hooks; needs the hooks-parameter refactor
  (#16 area): finding.

Go line numbers: etcd at `.lake/go-src/etcd`, zap v1.28.0 (etcd's `server/go.mod:36`).

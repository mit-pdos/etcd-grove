# #94 pin428 G3: the bootstrap axioms' produced values (2026-12-16, zeldovich-proving-2, helper g3)

Axioms: `bootstrap.wp_proof{One,Restart,Unserved,_dist}` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrap*.lean`),
8 pin rows each (`dyn .? .Add .Error .Is .Observe .OnPreCommitUnsafe .Unwrap`, `dyn-cb .String`), all from values their
posts (`bootOk`/`bootOkK`, and the restart twins) produce. coordinator-E 7790513163 (G3 go: pin the produced value's
type at the value, in the shared predicate, a claim-more with Go evidence per return path). The axioms' statements are
unchanged in text; the predicates they unfold changed. Ledger entry: `notes/specs-only/ledger.md`, 2026-12-16 "#94
pin428 G3". Go: etcd `319645612` (the `etcd` pin), client_golang v1.24.1, bbolt `8ca0aa7c0`.

## `.Add`, `.Observe`: the WAL's metrics (done)

Path: `bootOkK > wal.bootOk(L) > ... > isPkgInit wal > wal.walInit > wal.metricsInit > wal.histSpec | wal.gaugeAddSpec`
(also through `WalFs.encEnv > wal.metricsInit`).
- `wal.histSpec h` adds `⌜∃ l, h = ⟨ptr prometheus.histogram, #l⟩⌝`, `wal.gaugeAddSpec g` adds
  `⌜∃ l, g = ⟨ptr prometheus.gauge, #l⟩⌝` (`Proof/.../storage/wal/Metrics.lean`). Keys `*histogram.Observe` (trusted
  opaque, N1) and `*gauge.Add` (translated), pinned by prometheus' `Assumptions` through `etcdserver.Assumptions`.
- Producer: the generated `wal/InitLinked.lean` (`etc/gen-init.py`: `metric_steps(keep_ty)`, `metric_conv` for the WAL's
  targets); for the histograms it needs `prometheus.NewHistogram.spec`'s post to expose the type, now
  `... ∗ ⌜∃ l, h = ⟨ptr histogram, #l⟩⌝` (claim-more; `NewHistogram.implSpec` already said it; every other caller drops
  the conjunct with its `-`). The gauge's type comes from `NewGauge.spec`'s `isGauge`.
- Consumers (the WAL's `sync`/`write`/`cut`/`Create`/`Repair` proofs) drop the fact (`icases H with ⟨#H, -⟩`).
- Go: `server/storage/wal/metrics.go:20,31` (`NewHistogram`), `:40` (`NewGauge`); `histogram.go:526-527`, `:562`,
  `:614` (`NewHistogram` → `newHistogram`, whose only return is `h := &histogram{...}`; its other exits panic);
  `gauge.go:86-88` (`NewGauge`'s only return `result := &gauge{...}`).

## `.OnPreCommitUnsafe`: the backend's hooks (done)

Paths: `bootOkK > backend.newPostK(M) > backend.isBackendS > backend.hooksSpecH` (direct) and `... > isStopChansM >
... > stopInv > stopReq > (isBackendS > hooksSpecH | commitReq > hooksReq)` (through flips).
- `backend.hooksTyOk ho := ho.ty = *storage.BackendHooks ∨ ho.ty = backend.hooks` (`InvBackend.lean`; storage's type
  written out as its `Named` name, since `storage` imports the backend), and every hooks contract's
  `⌜h = GoInterface.ok ho⌝` is `⌜h = GoInterface.ok ho ∧ hooksTyOk ho⌝`: `hooksSpec`, `hooksSpecH`, `hooksReq`,
  `hooksReqD` (`InvBackend.lean`), `hooksSpecHG` (`HooksLaws.lean`), `hooksReqG`, `hooksReqDG` (`GuardedSpecs.lean`).
  The gate case-splits: keys `*storage.BackendHooks.OnPreCommitUnsafe` and `backend.hooks.OnPreCommitUnsafe`, both
  translated, pinned by `storage.Assumptions`/`backend.Assumptions` through `etcdserver.Assumptions`.
- Polarity: a claim-more of `isBackend(S)` and of every post holding it; a premise of `backend.New`'s `hooksOk`
  (callers: the server's `BackendHooks`, `NewHooks`'s value, or nil, `hooksOk_nil`).
- Producers: `HooksBackend.lean` (`hooksTyOk_backendHooks`), `NewHooks.lean`, `BootstrapBackendHard.lean`,
  `FreezeLink.lean`, and the dist crash proofs (`m1/{DataBornBackendSel,RestartCommitWireLinked,FreshHooksHeld,
  RestartCallerLinked,OpenGate,SaveRtCert}.lean`) state the type; the conversions pass the fact on unchanged in text;
  `batchTxBuffered.unsafeCommit` (the one consumer that substitutes `h`) drops it.
- Go: `server/etcdserver/bootstrap.go:325` (`NewBackendHooks`, whose one return is `&BackendHooks{...}`,
  `server/storage/hooks.go:41-43`), kept as a `*BackendHooks` (`bootstrap.go:205`, `server.go:268`) and passed to
  `OpenBackend` (`bootstrap.go:326`), `RecoverSnapshotBackend` (`:557`) and `OpenSnapshotBackend` (`server.go:1098`);
  they reach `backend.New` only through `newBackend`'s `bcfg.Hooks = hooks` (`server/storage/backend.go:61-62`, its only
  callers `:78`, `:87`). `NewHooks` returns `hooks{...}` (`server/storage/backend/hooks.go:34-36`).

## `.String` (dyn-cb): bbolt's log arguments (done; superseded 2026-12-17)

**Superseded** (branch `p2-logarg/2026-12-17`, the user: a type list in a precondition over unverified code is
fragile; ledger "#94 pin428 G3 follow-up"): `logArgOk`'s Stringer alternative no longer lists types; it carries
`callerSupplied (stringMethodWith R ii "String")`, so the rows are `cs ... .String via bbolt.logArgOk`. The
whole-package list of call sites below stays as the record of what bbolt logs. The text below is the G3 state.


Path: `... > bbolt.dbLogger > bbolt.boltLogger > bbolt.logArgOk > bbolt.stringMethodWith` (the logger contract's
precondition). `logArgOk`'s Stringer alternative adds `ii.ty = fs.FileMode ∨ ii.ty = *bbolt.Options ∨ ii.ty = *bbolt.Bucket` (the third after E's whole-package check, below)
(`Spec/go_etcd_io/bbolt/Logger.lean`): keys `io/fs.FileMode.String`, `*bbolt.Options.String`, both translated. A
restriction of the contract's precondition (a `boltLogger` claims less; its producers `newBoltLoggerZap` and
`discardLogger` ignore the arguments); the two Stringer producers (`Open/FileModeString.lean`, `Open/LogFmt.lean`)
state the type. Go: bbolt `db.go:217` (`Open` logs `mode`, `options` with `%s`), the only Stringer arguments of the
verified code's log calls.

## The whole-package check of bbolt's log calls (coordinator-E 7792431135)

`logArgOk` restricts what a `boltLogger` must accept, so every axiom whose statement holds a `boltLogger`
and runs bbolt code claims that the code passes only the listed Stringers. Checked over the **whole**
bbolt package at `8ca0aa7c0` (not only the verified code): `git grep` of every `Debug(f)`/`Info(f)`/
`Warning(f)`/`Error(f)`/`Fatal(f)`/`Panic(f)` call on `lg`, a `Logger` or `db.Logger()`, outside tests,
`cmd/` and `internal/tests`, `internal/btesting`: 74 call sites (below). `fmt` calls `String` only under
`%v %s %x %X %q` (`handleMethods`), and an `error` argument goes to `Error` first (`fmtErrorOk`). The
arguments under those verbs are strings (`path`, `db.path`, `tx.db.path`, `db.Path()`,
`runtime.GOOS/GOARCH`), `[]byte` keys (`key`, `newKey`, `%q`/`%s`), errors (`err`, `zerr`, `txErr`,
`cerr`, `err0`, `err1`), and three Stringers:
- `db.go:217`: `mode` (`os.FileMode` = `fs.FileMode`) and `options` (`*Options`, `db.go:1613`);
- `bucket.go:382` (`MoveBucket`, the same-bucket error): `b` and `dstBucket`, `*Bucket`, a Stringer through
  its embedded `*common.InBucket` (`bucket.go:35`; `String` at `internal/common/bucket.go:52`, promoted;
  goose's `Bucket.TypeAssumptions.ptr_String_unfold`).

So `*Bucket` is added to the disjunction (`Spec/go_etcd_io/bbolt/Logger.lean`): a `boltLogger` must
accept it too (its producers, `newBoltLoggerZap` and `discardLogger`, take any Stringer as before). The
other Stringer types of bbolt (`*DB` `db.go:174`, `*common.Page` `page.go:214`) are passed to no log call.
etcd's backend (etcd `319645612`, `server/storage/backend/backend.go:233,1156-1158`) only builds the
`zapBoltLogger` and hands it to bbolt (`bopts.Logger`); it makes no call into the bbolt logger itself.

Call sites (bbolt `8ca0aa7c0`):
```
bucket.go:155:		lg.Debugf("Creating bucket %q", key)
bucket.go:158:				lg.Errorf("Creating bucket %q failed: %v", key, err)
bucket.go:160:				lg.Debugf("Creating bucket %q successfully", key)
bucket.go:212:		lg.Debugf("Creating bucket if not exist %q", key)
bucket.go:215:				lg.Errorf("Creating bucket if not exist %q failed: %v", key, err)
bucket.go:217:				lg.Debugf("Creating bucket if not exist %q successfully", key)
bucket.go:280:		lg.Debugf("Deleting bucket %q", key)
bucket.go:283:				lg.Errorf("Deleting bucket %q failed: %v", key, err)
bucket.go:285:				lg.Debugf("Deleting bucket %q successfully", key)
bucket.go:344:		lg.Debugf("Moving bucket %q", key)
bucket.go:347:				lg.Errorf("Moving bucket %q failed: %v", key, err)
bucket.go:349:				lg.Debugf("Moving bucket %q successfully", key)
bucket.go:361:		lg.Errorf("The source and target buckets are not in the same db file, source bucket in %s and target bucket in %s", b.tx.db.Path(), dstBucket.tx.db.Path())
bucket.go:375:		lg.Errorf("An incompatible key %s exists in the source bucket", newKey)
bucket.go:382:		lg.Errorf("The source bucket (%s) and the target bucket (%s) are the same bucket", b, dstBucket)
bucket.go:395:		lg.Errorf("An incompatible key %s exists in the target bucket", newKey)
bucket.go:459:		lg.Debugf("Putting key %q", key)
bucket.go:462:				lg.Errorf("Putting key %q failed: %v", key, err)
bucket.go:464:				lg.Debugf("Putting key %q successfully", key)
bucket.go:508:		lg.Debugf("Deleting key %q", key)
bucket.go:511:				lg.Errorf("Deleting key %q failed: %v", key, err)
bucket.go:513:				lg.Debugf("Deleting key %q successfully", key)
db.go:217:		lg.Infof("Opening db file (%s) with mode %s and with options: %s", path, mode, options)
db.go:220:				lg.Errorf("Opening bbolt db (%s) failed: %v", path, err)
db.go:222:				lg.Infof("Opening bbolt db (%s) successfully", path)
db.go:245:		lg.Errorf("failed to open db file (%s): %v", path, err)
db.go:259:		lg.Errorf("failed to lock db file (%s), readonly: %t, error: %v", path, db.readOnly, err)
db.go:274:		lg.Errorf("failed to get db file's stats (%s): %v", path, err)
db.go:278:		lg.Errorf("failed to read db file's initial pages (%s): %v", path, zerr)
db.go:285:			lg.Errorf("failed to initialize db file (%s): %v", path, err)
db.go:292:			lg.Errorf("failed to get page size from db file (%s): %v", path, err)
db.go:309:			lg.Errorf("failed to repair db file's meta pages (%s): %v", path, err)
db.go:314:			lg.Errorf("failed to sync db file (%s): %v", path, err)
db.go:330:		lg.Errorf("failed to map db file (%s): %v", path, err)
db.go:350:			lg.Errorf("starting readwrite transaction failed: %v", txErr)
db.go:566:		lg.Errorf("getting file size failed: %v", err)
db.go:575:		lg.Errorf("getting map size failed: %v", err)
db.go:591:			db.Logger().Errorf("[GOOS: %s, GOARCH: %s] maximum db size reached, size: %d, db.MaxSize: %d", runtime.GOOS, runtime.GOARCH, size, db.MaxSize)
db.go:617:		lg.Errorf("[GOOS: %s, GOARCH: %s] mmap failed, size: %d, error: %v", runtime.GOOS, runtime.GOARCH, size, err)
db.go:648:		lg.Errorf("both meta pages are invalid, meta0: %v, meta1: %v", err0, err1)
db.go:671:		db.Logger().Errorf("[GOOS: %s, GOARCH: %s] munmap failed, db.datasz: %d, error: %v", runtime.GOOS, runtime.GOARCH, db.datasz, err)
db.go:719:		db.Logger().Errorf("[GOOS: %s, GOARCH: %s] munlock failed, fileSize: %d, db.datasz: %d, error: %v", runtime.GOOS, runtime.GOARCH, fileSize, db.datasz, err)
db.go:729:		db.Logger().Errorf("[GOOS: %s, GOARCH: %s] mlock failed, fileSize: %d, db.datasz: %d, error: %v", runtime.GOOS, runtime.GOARCH, fileSize, db.datasz, err)
db.go:758:		db.Logger().Errorf("writeAt failed: %v", err)
db.go:762:		db.Logger().Errorf("[GOOS: %s, GOARCH: %s] fdatasync failed: %v", runtime.GOOS, runtime.GOARCH, err)
db.go:767:		db.Logger().Errorf("writeAt failed: %v", err)
db.go:771:		db.Logger().Errorf("[GOOS: %s, GOARCH: %s] fdatasync failed: %v", runtime.GOOS, runtime.GOARCH, err)
db.go:985:		lg.Debugf("Starting a new transaction [writable: %t]", writable)
db.go:988:				lg.Errorf("Starting a new transaction [writable: %t] failed: %v", writable, err)
db.go:990:				lg.Debugf("Starting a new transaction [writable: %t] successfully", writable)
db.go:1312:		lg.Debugf("Syncing bbolt db (%s)", db.path)
db.go:1315:				lg.Errorf("[GOOS: %s, GOARCH: %s] syncing bbolt db (%s) failed: %v", runtime.GOOS, runtime.GOARCH, db.path, err)
db.go:1317:				lg.Debugf("Syncing bbolt db (%s) successfully", db.path)
db.go:1416:			db.Logger().Errorf("[GOOS: %s, GOARCH: %s] maximum db size reached, minSize: %d (allocSize: %d), db.MaxSize: %d", runtime.GOOS, runtime.GOARCH, minsz, nextAllocSize, db.MaxSize)
db.go:1443:		lg.Errorf("getting file size failed: %v", err)
db.go:1459:				lg.Errorf("[GOOS: %s, GOARCH: %s] truncating file failed, size: %d, db.datasz: %d, error: %v", runtime.GOOS, runtime.GOARCH, sz, db.datasz, err)
db.go:1464:			lg.Errorf("[GOOS: %s, GOARCH: %s] syncing file failed, db.datasz: %d, error: %v", runtime.GOOS, runtime.GOARCH, db.datasz, err)
logger.go:123:	l.Logger.Panic(v...)
logger.go:127:	l.Logger.Panicf(format, v...)
tx.go:175:		lg.Debugf("Committing transaction %d", txId)
tx.go:178:				lg.Errorf("Committing transaction failed: %v", err)
tx.go:180:				lg.Debugf("Committing transaction %d successfully", txId)
tx.go:206:		lg.Errorf("spilling data onto dirty pages failed: %v", err)
tx.go:223:			lg.Errorf("committing freelist failed: %v", err)
tx.go:237:			lg.Errorf("growing db size failed, pgid: %d, pagesize: %d, error: %v", tx.meta.Pgid(), tx.db.pageSize, err)
tx.go:246:		lg.Errorf("writing data failed: %v", err)
tx.go:269:		lg.Errorf("writeMeta failed: %v", err)
tx.go:423:				lg.Errorf("failed to close the file (%s): %v", tx.db.path, cerr)
tx.go:425:			lg.Warningf("The underlying file has changed, so reuse the already opened file (%s): %v", tx.db.path, err)
tx.go:511:		lg.Errorf("allocating failed, txid: %d, count: %d, error: %v", tx.meta.Txid(), count, err)
tx.go:552:				lg.Errorf("writeAt failed, offset: %d: %v", offset, err)
tx.go:575:			lg.Errorf("[GOOS: %s, GOARCH: %s] fdatasync failed: %v", runtime.GOOS, runtime.GOARCH, err)
tx.go:619:		lg.Errorf("writeAt failed, pgid: %d, pageSize: %d, error: %v", p.Id(), tx.db.pageSize, err)
tx.go:626:			lg.Errorf("[GOOS: %s, GOARCH: %s] fdatasync failed: %v", runtime.GOOS, runtime.GOARCH, err)
```

## Left (rows stay), and why

- **`.?`** (`bbolt.boltLogger`; `isLogger lok`): both contracts quantify the method name (`m ∈ boltLogMethods` in a
  pure premise; raft's `isLogger`: `∀ meth (_ : meth ∈ logMethods)`, an Iris `∀`), so the walk keys the call `T.?` even
  with the receiver's type fixed: no class pins a `?` method. Clearing it needs (a) both contracts restated with literal
  method names (raft's `isLogger` is raft's API, copied into three parts; bbolt's `boltLogger` bbolt's), and (b) the
  database logger's type pinned in bbolt's `dbLogger` (bbolt's reps are generic over the client's logger: the type would
  be a parameter of bbolt's reps, or bbolt would name etcd's `*backend.zapBoltLogger`). Not done: a raft/bbolt API change.
  The raft logger's type would be `*etcdserver.zapRaftLogger` (`bootstrap.go:666`, `zap_raft.go:39-44`).
- **`.Error`, `.Is`, `.Unwrap`**: net/http's round-tripper errors (`transport.peerRtOkP > http.roundTripperOkP >
  http.errStrOk > errTreeOk`, family 5) and, for `.Error`, also bbolt's logged errors (`logArgOk > fmtErrorOk >
  fmt.stringMethodSpec`): every error bbolt logs (syscall errors, `*fs.PathError`, bbolt's own `errors` values, wrapped
  `fmt.Errorf` errors, ...) and net/http's transport errors (`*url.Error` trees over `net.OpError`, `tls` errors,
  `context` errors, ...). An `errors.TreeTypes` over those sets is too broad to state with per-path evidence here;
  left as coordinator-E allowed (7790513163).

## Measured (full VM build, then `etc/pin-check.py --check --update`)

Rows cleared (32): `dyn .Add`, `dyn .Observe`, `dyn .OnPreCommitUnsafe`, `dyn-cb .String` on each of the four bootstrap
axioms (16), and, as a side effect of the same predicates, `dyn-cb .OnPreCommitUnsafe` and `dyn-cb .String` on the eight
dist axioms `etcd_dist.{RequestProgress,Serve,Watch}_dist.wp_proof`, `etcd_dist.authd.{Lease_GrantOn,Lease_LeasesOn,
Lease_RevokeOn,Lease_TimeToLiveOn,WatchOn}_dist.wp_proof` (16). Left per bootstrap axiom: `dyn .? .Error .Is .Unwrap`.
`etc/tcb-report.py --check --update`: no axiom or `sorry` added or removed; fingerprints moved (their statements unfold
the changed predicates) of the four bootstrap axioms, the eight dist axioms above, `EtcdServer.{leaseTimeToLive,
monitorClusterVersions,monitorStorageVersion,rangeStream}.implOk`, `storage.NewBackendQuota.wp_proof`,
`v3rpc.logUnaryRequestStats.implOk`. Polarity of those: the hooks fact and the metric facts are claim-more where
claimed and a stronger premise where assumed; `logArgOk`'s restriction makes a `boltLogger` premise weaker (an axiom
assuming a backend or bbolt database then assumes its logger handles only the two Stringer types bbolt passes).

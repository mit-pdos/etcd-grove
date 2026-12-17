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

## `.String` (dyn-cb): bbolt's log arguments (done)

Path: `... > bbolt.dbLogger > bbolt.boltLogger > bbolt.logArgOk > bbolt.stringMethodWith` (the logger contract's
precondition). `logArgOk`'s Stringer alternative adds `ii.ty = fs.FileMode ∨ ii.ty = *bbolt.Options`
(`Spec/go_etcd_io/bbolt/Logger.lean`): keys `io/fs.FileMode.String`, `*bbolt.Options.String`, both translated. A
restriction of the contract's precondition (a `boltLogger` claims less; its producers `newBoltLoggerZap` and
`discardLogger` ignore the arguments); the two Stringer producers (`Open/FileModeString.lean`, `Open/LogFmt.lean`)
state the type. Go: bbolt `db.go:217` (`Open` logs `mode`, `options` with `%s`), the only Stringer arguments of the
verified code's log calls.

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

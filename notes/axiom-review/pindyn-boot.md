# #94 dyn, G3: the interim bootstrap axioms' `dyn` rows (2026-12-15, zeldovich-proving-2, dyn helper boot)

Axioms: `bootstrap.wp_proofOne`, `bootstrap.wp_proofRestart`, `bootstrap.wp_proofUnserved`, `bootstrap.wp_proof_dist`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrap{One,Restart,Unserved,Dist}.lean`), class G3 of
`/shared/tmp/ps2/dyn/PROPOSAL.md`. Each had the same 13 `dyn` rows (`.? .Add .Error .Is .Observe .OnPreCommitUnsafe
.RLock .RUnlock .ReadTx .RoundTrip .String .UnsafeRange .Unwrap`). Their positive occurrences (the trails of
`trails-f14fc93.jsonl`, `pos: true`) all sit in the success post, `bootOk`/`bootOkK` (`InvBoot.lean`) and
`bootOkR`/`bootOkRK` (`InvRestart.lean`), except the rpctypes `.Error` (below). The axiom files are unchanged (N4 edits
their axiom lines); the fixes are in the reps the posts unfold. Go: etcd fork `8b012706e4ed` (the `etcd` pin of
`etc/goose.py`).

## Fixed: the consistent index's backend (`.ReadTx`, `.RLock`, `.RUnlock`, `.UnsafeRange`)

Path: `bootOk(K|R|RK)` → `applyMeta γA bk.be'` → `applyMetaAt` → `isMetaBackend b …` (`InvCindex.lean`) → `ReadTx` of
`b`, then `metaReadTx rt` (`RLock`, `RUnlock`) and `metaReader rt` (`metaRangeSpec`: `UnsafeRange`) of the returned `rt`.
`applyMetaAt` did say `b = interface.mkOk (ptr backend) #bl`, but `isMetaBackend` re-bound the receiver
(`∃ bi, ⌜b = ok bi⌝`, methods at `bi.ty`) and left `rt`'s type open.

Fix (ledger entry in `/shared/tmp/ps2/dyn/boot/ledger.md`): `isMetaBackend b` is now
`∃ bv : val, ⌜b = interface.mkOk (ptr backend.backend) bv⌝ ∗ □ {{True}} methods (ptr backend.backend) "ReadTx" bv …
{{ rt, RET ok rt; metaReadTx rt … ∗ metaReader rt … ∗ ⌜rt.ty = ptr backend.readTx⌝ }}`. The keys are then
`*backend.ReadTx`, `*readTx.RLock`/`RUnlock`/`UnsafeRange`, all translated and pinned by `storage.backend.Assumptions`
(reached through `etcdserver.Assumptions`, which the axioms take; `Code/.../storage/backend.lean` `ptr_ReadTx_unfold`,
`ptr_RLock_unfold`, `ptr_RUnlock_unfold`, `ptr_UnsafeRange_unfold`). No new class binder.

Go evidence: `ci.SetBackend(be)` (`server/etcdserver/bootstrap.go:341`, and `:562` after `recoverSnapshot`) with `be`
from `serverstorage.OpenBackend` (`bootstrap.go:326`) or `RecoverSnapshotBackend` (`:557`); both are `backend.New(bcfg)`
(`server/storage/backend.go:62`, `:78`, `:82`), i.e. `newBackend(bcfg)`, a `*backend` (`server/storage/backend/backend.go:192-193`,
`:218`). `(*backend).ReadTx()` returns `b.readTx` (`backend.go:299`), of type `*readTx` (`:127`, allocated `:251`);
`RLock`/`RUnlock` are `(*readTx)`'s (`read_tx.go:130-131`), `UnsafeRange` is the embedded `baseReadTx`'s
(`read_tx.go:78`).

Callers adjusted (the producers already built it from `backend.backend.ReadTx.spec`, whose post is
`interface.mkOk (ptr readTx) #rt`): `MetaSnapLaw.lean` (3 producers), `CISaved.lean` (1), `BootstrapBackendHard.lean`
(2), `BootMetaView.lean` (`isMetaBackend_gate`); consumers `consistentIndex__UnsafeConsistentIndex.lean` (intro
pattern), `RecoverSnapshotBackend.lean` (the receiver's equation, `GoInterfaceOk.mk.injEq`). The other 30 consumers
(`⟨%bi, %Hbi, #HRTx⟩`, then `subst`/`cases`) are unchanged in text.

## Made visible, still unpinned: the peers' round tripper (`.RoundTrip`; `.Is`, `.Unwrap` under E's (a))

Path: `bootOk…K` → `"#Hprt" ∷ transport.peerRtOk bs.prt'` → `http.roundTripperOk H rt` → `methods ti.ty "RoundTrip"`
(`∃ ti, ⌜rt = ok ti⌝`), and in its post `errStrOk err` → `errors.errorWalkNode` (`.Is`, `.Unwrap` of the returned error).

`peerRtOk` already said `rt = ok ⟨ptr http.Transport, #t⟩`, but beside `roundTripperOk H rt`, so the receiver `ti` had
no fact. Restated (same proposition): `∃ t, ⌜rt = interface.mkOk (ptr http.Transport) #t⌝ ∗ □ ∀ H,
roundTripperOk H (interface.mkOk (ptr http.Transport) #t)`, so the gate sees `ti.ty = ptr http.Transport`. The key
`*http.Transport.RoundTrip` is still **unpinned**: net/http's `Transport.RoundTrip` is names-only (not in
`Code/net/http.toml`'s `trusted`, N2b's file). It clears when N2b trusts `Transport.RoundTrip` (opaque impl);
`transport.NewTimeoutTransport.spec`'s post (dyn helper err's row) needs the same entry. Go: `rafthttp.NewRoundTripper`
returns `transport.NewTimeoutTransport`'s `*http.Transport` (`server/etcdserver/api/rafthttp/util.go:47-51`,
`client/pkg/transport/timeout_transport.go:27`), called at `bootstrap.go:71`.

`.Is`/`.Unwrap` are of the error `RoundTrip` returns (`errStrOk err ∗ netErr err`): net/http's errors, E's ruling (a)
(7742572960): "witness needs a shared model of `roundTripperOk`/`errStrOk` (net/http)", to be retired over the `models/`
Net part (#24 phase 7).

Callers adjusted: `rafthttp/NewRoundTripper.lean` (producer), `rafthttp/TransportStart.lean`,
`leasehttp/TimeToLiveHTTP.lean`, `EtcdServer__PromoteMember.lean`, `EtcdServer__LeaseRenew.lean`,
`bootstrapNewClusterNoWAL.lean` (intro patterns).

## Findings (rows not fixed here, and why)

- **`.?` (`isLogger lok`, raft's logger)**: `bootOkK`'s `"#Hlok" ∷ isLogger lok`, the raft config's `Logger`, which Go
  builds as `NewRaftLoggerZap(cfg.Logger.Named("raft"))` (`bootstrap.go:590`), a `*zapRaftLogger`
  (`zap_raft.go:39-42`). Pinning `lok.ty = ptr zapRaftLogger` would be true, but the key would stay unpinned:
  `zapRaftLogger.Infof/Debugf/Warningf/Errorf` are names-only (each forwards to zap's `SugaredLogger`, `zap_raft.go:77-87`,
  names-only too). N3's note says the same of `NewRaftLoggerZap.implOk` (plan item C: zap's specs first). Fix later: trust or
  translate the four methods (N3's toml), pin the type in `NewRaftLoggerZap.implSpec`'s post and in `bootOkK`/`bootOkRK`.
- **`.String`, `.?` (`bbolt.boltLogger`, the database's logger)**: `metaSlot` → `backend.rdTok` → … → `bbolt.dbLogger lg`
  → `bbolt.boltLogger lg` (`.?`: its methods; `.String`: `logArgOk`'s `stringMethodWith` of an argument, a `dyn-cb`
  flip). The logger is `newBoltLoggerZap`'s `&zapBoltLogger{…}` (`server/storage/backend/backend.go:1156-1163`), whose
  methods are promoted from the embedded `*zap.SugaredLogger` (names-only). Needs: dyn helper prod's `newBoltLoggerZap`
  pin, a bbolt `dbLogger` that carries the type (bbolt's `Open` takes any `Logger`; the type would be a parameter of
  bbolt's reps), and zap's methods trusted. Not a bootstrap fix. The `.String` argument types are bbolt's own call
  sites' (pattern (a) on the logger's side).
- **`.OnPreCommitUnsafe` (`backend.hooksSpecH`)**: `newPostK(M)` → `backend.isBackendS` → `∃ h, bF "hooks" b ↦□ h ∗
  hooksSpecH … h` → `∃ ho, ⌜h = ok ho⌝ … methods ho.ty "OnPreCommitUnsafe"`. Go's hooks are `serverstorage.NewBackendHooks`'s
  `*storage.BackendHooks` (`bootstrap.go:325-326`), whose `OnPreCommitUnsafe` is translated (pinned through
  `storage.Assumptions`), and the post already says so beside it (`"#HhkAt" ∷ backend.hooksAt d.be
  (storage.hooksIface bk.beHooks')`), but only through the points-to's agreement: `isBackendS` keeps `h` existential, and
  the backend package cannot name etcd's `storage` type. Fix: make the hooks value a parameter of `isBackendS`/`newPostKM`
  (passed `storage.hooksIface bk.beHooks'` by the server), a refactor of `InvBackend.lean`/`InvNew.lean` (#16's area), or
  a witness. Left as a finding.
- **`.Add`, `.Observe` (WAL metrics)**: `wal.bootOk` → … → `WalFs.isFilePipe` → `isPkgInit wal` → `wal.metricsInit` →
  `wal.histSpec`/`wal.gaugeAddSpec` (`Proof/.../storage/wal/Metrics.lean`): package facts reached through the post.
  Go: `walFsyncSec`, `walWriteSec` are `prometheus.NewHistogram` (`*histogram`), `walWriteBytes` `prometheus.NewGauge`
  (`*gauge`) (`server/storage/wal/metrics.go:20,31,40`). Fix, after N1 lands: state `wal.metricsInit` with N1's types
  (`∃ l, walFsyncSec ↦□ ok ⟨ptr histogram, #l⟩ ∗ …`, as N1's `isGauge`), proved in the generated `InitLinked.lean` from
  `NewHistogram.spec`/`NewGauge.spec` (`etc/gen-init.py`'s wal entry); `NewHistogram.spec`'s post must then expose the
  type (`implSpec` has it, the spec does not). `histogram.Observe` is N1's trusted method, `gauge.Add` translated. Owner:
  the wal package facts (with N1), not bootstrap.
- **`.Error` (`fmt.stringMethodSpec` via `fs.isPkgInit`)**: `io/fs`'s package facts (`fmtErrorOk` of its error variables),
  reached through `os` → `fileutil` → `wal`'s `isPkgInit` in the post: Perennial's package facts (class Gi/Dp), not
  bootstrap's.
- **`.Error` (`errorMsgIs` via `rpctypes`)**: in the precondition `isPkgInit etcdserver` → `rpctypesInit` →
  `grpcErrMethodsOk` → a wand's left side (`descIs`): class Dp (codex-1's case), a false positive the gate's `dyn-cb` split
  or a witness clears.

## Gate check (a copy of p2-pingate2's uncommitted `etc/PinCheck.lean`, on the VM after the targeted build)

On the four axioms after this change: `.ReadTx` gone (`*backend.ReadTx`, kind `method`, pinned);
`*readTx.RLock`/`RUnlock`/`UnsafeRange` are `dyn-typed` with `pinned: true` (no finding); `*http.Transport.RoundTrip`
`dyn-typed`, `pinned: false` (names-only, above). A plain `dyn .RoundTrip` line also remains, with the same path
(`bootOkK > transport.peerRtOk > http.roundTripperOk`): the receiver's fact is lost on one of the walk's alternatives,
apparently the gate's `maxAlts` cut (`prodAlts` returns `[[]]`, no fact at all, when `roundTripperOk`'s pre/post
disjunctions exceed 32 alternatives): a gate artifact to raise with the gate's author; it changes nothing while the
typed key is unpinned. Remaining rows per axiom: `.? .Add .Error .Is .Observe .OnPreCommitUnsafe .RoundTrip .String
.Unwrap` (9 of 13), each a finding above.

## Witness

None: the bootstrap axioms are interim (retired when #34 proves `bootstrap`); their posts hold sealed predicates of
several packages (the WAL handle, the backend, raft's storage), so a witness needs a shared model of them (E's (a)).

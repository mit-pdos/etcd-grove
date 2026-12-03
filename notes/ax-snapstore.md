# Batch A of the `etcd_safe` axiom retirement: snap and storage leaves (2026-12-03)

Branch `ax-snapstore/2026-12-03` (off `origin/lean`). Goal: retire trust-boundary axioms of
`etcd_safe` (`etc/tcb-collections/etcd-dist.txt`) by translating the Go code and proving it over
its callees' specs, the spec statements unchanged. Batch A as assigned: `snap.Snapshotter.DBFilePath`,
`snap.NewMessage`, `storage.NewBackendQuota`, `storage.OpenBackend`. The coordinator dropped
`storage.OpenBackend` the same day: etcd-grove-03 translated and proved it on `k8s-crash-scope/2026-12-01`
(#50). Its goose entries are 03's, so this branch does not touch them.

Go sources: the etcd fork at the `etcd` project's pin `d60ae0595` (`etc/goose.py`).

## Triage (easiest first, as assigned; the verdicts below come from reading the code and specs)

### `storage.NewBackendQuota`: blocked by its spec (an opaque premise)

Go (`server/storage/quota.go`): `quotaBackendBytes.Set(cfg)`. For a negative `cfg` it logs once
(`quotaLogOnce.Do`) and returns `&passthroughQuota{}`. Otherwise it returns
`&BackendQuota{be, DefaultQuotaBytes or cfg}`, after logging once (and a `humanize.Bytes` of `cfg`
inside the closure). Callees: the gauge's `Set`, `sync.Once.Do`, zap's `Info`/`Warn` and field
constructors, `humanize.Bytes` (spec `Spec/github_com/dustin/go_humanize/Bytes.lean`). Translating it
would add `NewBackendQuota`, `passthroughQuota.*`, `BackendQuota.Available` and `BackendQuota.Remaining`
to `storage.toml`'s `translate` (`BackendQuota.Cost` is translated already). `quotaLogOnce` needs
translating as well.

**Why it cannot be proved as stated.** The post is `apply.isQuota q`
(`Proof/.../etcdserver/apply/Contracts.lean`), whose first conjunct is a persistent triple saying that
`Available` returns **`true`** on the three request types. `BackendQuota.Available(v)` is
`cost == 0 || b.be.Size()+int64(cost) < b.maxBackendBytes` (quota.go). It returns true only if the
backend's current size plus the cost stays under the quota. The spec's only handle on that is the
premise `apply.backendUnderQuota`, an **opaque `Prop`** ("the backend stays under its quota",
a workload premise, D19h). No proof can get the size bound out of an opaque proposition, so
`Available`'s `true` cannot be derived from `Size()`'s spec. The axiom is the one place that
workload premise takes effect. Retiring it needs a decision, not a proof:

- (a) make `backendUnderQuota` a defined statement about the backend's size (for example a bound
  carried by the backend's `metricsInv`/size cell that `BackendQuota.Available` can read). That is a
  vocabulary and spec change, and it moves the workload assumption into the backend's invariant.
- (b) keep it as an assumption, but narrower: an axiom on `BackendQuota.Available` alone (the size read
  against the quota), with `NewBackendQuota` proved over it. That is a new axiom for an old one.

Under the batch's rules (no spec change, no new axiom without approval) it is **skipped**.

### `snap.NewMessage`: blocked by its spec (no size bound)

Go (`snap/message.go`): `&Message{Message: rs, ReadCloser: ioutil.NewExactReadCloser(rc, rcSize),
TotalSize: int64(proto.Size(rs)) + rcSize, closeC: make(chan bool, 1)}`. Callees: `proto.Size` (spec
`Spec/google_golang_org/protobuf/proto/SizeMessage.lean`), `ioutil.NewExactReadCloser` and
`exactReadCloser.Close`/`Read` (`pkg/v3/ioutil`, names only today: `ioutil.toml` would have to add
`NewExactReadCloser`, `exactReadCloser.*`), `make(chan bool, 1)`.

**Why it cannot be proved as stated.** The post's `msgIs m ml rc` (`msgRO`, `snap/Defs.lean`) includes
`0 ≤ sint.Z TotalSize`, and `TotalSize = int64(proto.Size(rs)) + rcSize`. The pre gives `0 ≤ rcSize <
2^62` but nothing that bounds `proto.Size(rs)`. It gives `msgOwn ml DFrac.discard st` at an arbitrary
`st`. `proto.SizeMessage.spec`'s form 1 (the only one that applies to `msgOwn`, which is `msgPtsC … false`)
says nothing about the result, and that is deliberate: a message that repeats one large entry wraps
negative (`notes/axiom-review/proto-size-wrap.md`). Form 2 needs `msgPtsCC` at a content `c` with
`c.resps = []`, and it pins the result only when `msgSize c < 2^63`. Even then
`int64(size) + rcSize` can overflow unless `msgSize c < 2^62`. The axiom's own docstring says it
**assumes** `proto.Size(rs) < 2^62` ("an assumption of this axiom"). To retire it, the spec would
have to take that bound as a premise (for example `msgPtsCC`-level content with no responses and
`msgSize c < 2^62`), and its one caller, `EtcdServer.createMergedSnapshotMessage`, would have to prove it.
That is plausible: the merged message is a `MsgSnap` whose snapshot `Data` is empty, so it measures
16-67 bytes, `notes/axiom-review/snap-stream.md`. But it is a spec change. **Skipped.**

The rest of `msgRO` looks provable from the translated body: the wrapper's `Close` returns whenever
`rc`'s does (`exactReadCloser.Close` returns `rc.Close()`'s error, or `ErrShortRead`, or nil), the
fields are written once, and `closeC` is fresh. `readerStreams rc Φ -∗ readerStreams rd Φ` for the
exact-size wrapper needs `exactReadCloser.Read` proved against `readerStreams`
(`backend/InvSnapshot.lean`), with an invariant on its `br` counter, which is a moderate amount of work.

### `snap.Snapshotter.DBFilePath`: provable without a new axiom or a spec change, but a long chain

Go (`snap/db.go`):
```go
func (s *Snapshotter) DBFilePath(id uint64) (string, error) {
	if _, err := fileutil.ReadDir(s.dir); err != nil { return "", err }
	fn := s.dbFilePath(id)            // filepath.Join(s.dir, fmt.Sprintf("%016x.snap.db", id))
	if fileutil.Exist(fn) { return fn, nil }
	if s.lg != nil { s.lg.Warn(...) }
	return "", ErrNoDBSnapshot
}
```
The spec's error disjunct carries `¬ dirReadOk ss`, and `dirReadOk` is an **opaque** `Prop`
(`snap/Defs.lean`). So the proof can never take that branch: it must show that `ReadDir` does not fail
and that `Exist` answers true. Both hold under the file extension's no-error environment: the pre's
`backend.fileAt` is `onFs`, at `theFs`'s instances, which carry `FsNoErrAll`. What the chain needs:

1. **Translation**: `snap.toml`'s `translate` gets `Snapshotter.DBFilePath` and
   `Snapshotter.dbFilePath`, and its `imports` get `fmt`, `path/filepath` and
   `go.etcd.io/etcd/client/pkg/v3/fileutil`. The `etcd` project is shared with the codec agent, so the
   edit stays inside the snap entry. `etc/goose.py` can run on the VM (`vmlake env …`, which has `go`;
   goose fetches its pinned toolchain), and the regenerated `Code/…/snap.lean` and
   `GeneratedProof/…/snap.lean` then have to be copied back.
2. **`fmt.Sprintf("%016x.snap.db", id)`**: a spec and proof in the pattern of
   `Spec/fmt/SprintfWalName.lean` (`fmt.wp_Sprintf_render` of Perennial with
   `[.dir (some 16) verb_x, .lit ".snap.db"]`), equal to `snap.snapDBName id` (`WalFs.hex16`). Small.
3. **`filepath.Join(sd, name) = sd ++ "/" ++ name`** for `sd = config.snapDirOf dd` and **any** `dd`.
   `isSnapshotter` gives only `∃ dd, sd = snapDirOf dd`, and etcd's default `DataDir`
   (`default.etcd`) is relative. The existing lemma `filepath.joinModel_name`
   (`Proof/path/filepath/Names.lean`) needs `CleanAbs sd`, absolute paths only. So this needs a new
   pure lemma: `cleanModel` of a cleaned path ending in a clean segment, joined with a clean segment.
   This is the fact the Go test `examples/etcd/snappaths` checks. Moderate, pure.
4. **`fileutil.ReadDir` with no error**. Its spec (`Spec/…/fileutil/ReadDir.lean`) allows any errno.
   No-error variants exist for `os.Open` of a directory (`os.Open.wp_dirSNE`, `Proof/os/NsSNE.lean`)
   and for `Close` (`os.File.Close.wp_dirSNE`), but not for `Readdirnames`. It needs, bottom up:
   - (4a) at the extension level, a `DirReadNext` step lemma under `FsStepSat (NoIoErr Sio)`
     (`IoCovers` covers `DirReadNext`, `GooseLang/Ext/Fs/Premises.lean:128`; `ErrnoZero` allows errno 0
     or `ENOENT`). In the pattern of `GooseLang/Ext/Fs/NoErrSpecsOpen.lean`'s `fstat_noErr`, but **state
     dependent**: NoIoErr forces errno 0 only when a success outcome exists in that state (a next name
     or the end, `Impl.lean:1107`). Showing that one exists needs the shared read's invariant (the names
     of the claim `N` unchanged since the read began). So it goes through `wp_ext_postS` with the fd's
     and the claim's resources, inside `TreeSharedRead.lean`'s reasoning. `ENOENT` is then refuted by
     `wp_osDirReadNextGenS'` with `P = osPathS …` (as `Proof/os/RemoveAllSub.lean:356` does). This is
     the hardest step and the least known.
   - (4b) `os.File.Readdirnames.wp_dirSNE`: `wp_dirS` (`Proof/os/NsS.lean:400`, about 150 lines) over (4a),
     with no error branch.
   - (4c) a no-error `fileutil.ReadDir` spec over `os.Open.wp_dirSNE`, (4b) and `Close.wp_dirSNE`
     (its loops are `ReadDir.wp_core`, reusable). It would be a second spec of `ReadDir`, in the
     manner of `ReadDirAbsent`/`OpenDirOk`. Whether that counts as a "twin" needs the coordinator's
     ruling: it states a different case, the environment's no-error premise, not a duplicate.
5. **`fileutil.Exist(fn)`**: `Exist.spec` over `os.Stat.wp_fileAnySW` (`Proof/os/StatNE.lean`, an error
   only under `¬ FsNoErrAt`, refuted by `FsNoErrAll`), with `fileAt`'s claim on the name. This is the
   case analysis `bootstrapBackend.existHolds.law` describes. Small.
6. **The proof** of `DBFilePath` over 1-5: read `s.dir` (`snapDirAddr ↦□ sd`); `fileAt`'s
   `child d b = snapDBPath sd id` gives `d = sd` and `b = snapDBName id`; the `Warn` branch is dead.
   Link: the server's `Link.lean` (`etc/link-lean-first-server.txt`, `etc/gen-link.py --server`).

Estimate: 2 and 5 small; 3 a few hundred lines of pure `cleanModel` reasoning; 4 the bulk (an
extension-level lemma whose state argument is not yet written anywhere, plus about 300 lines of
os/fileutil copies), with many VM build rounds. That is more than one session, with no new axiom and no
spec change. **Not started on this branch**: (4a) is the step to do first, as it carries the risk.

## The coordinator's rulings (2026-12-03) and what they hit

The rulings: go ahead with `NewMessage`, strengthening its precondition with the content bound
(`msgSize c < 2^62`) and recording that in the ledger first. Then go ahead with `DBFilePath`, with the
no-error `ReadDir` case folded into `fileutil.ReadDir`'s canonical spec. `NewBackendQuota` is parked.
Before changing any spec, I checked each chain to its leaves. Both stop at a need the batch's rules
forbid me to meet alone, so **no spec was changed and no ledger entry was written**.

### `snap.NewMessage`: needs a new axiom (an exact-size reader's stream law)

The size bound is easy. The caller already holds the merged message at its content
(`msgPtsCC ml DFrac.discard DFrac.discard false c`, `c.resps = []`, `c.csUfNil`, `msgSize c < 2^47`
by `msgSize_lt_of_ok`, in `EtcdServer__createMergedSnapshotMessage.lean`). The strengthened pre would
add `∃ c, msgPtsCC ml DFrac.discard DFrac.discard false c ∗ ⌜c.resps = [] ∧ msgSize c < 2 ^ 62⌝`, and
`proto.SizeMessage.spec`'s form 2 would then give `TotalSize ≥ 0`.

**The blocker** is another conjunct of the post's `msgRO` (`snap/Defs.lean`):
`□ (∀ Φ, backend.readerStreams rc Φ -∗ backend.readerStreams rd Φ)`, where `rd` is
`ioutil.NewExactReadCloser(rc, rcSize)`. `backend.readerStreams` is a trusted **opaque**
(`InvSnapshot.lean:96`, `opaque backend.readerStreams` in `etc/tcb-baseline.txt`). Every reader's
stream fact is an axiom over it: `io.Pipe` (`Spec/io/Pipe.lean`) and `io.MultiReader`
(`axiom io.MultiReader.wp_proof`). So no proof of `exactReadCloser`'s body can produce
`readerStreams rd Φ`.

Retiring `NewMessage` therefore needs **one new axiom** in `MultiReader`'s pattern, for example
`ioutil.NewExactReadCloser.wp_proof`: `NewExactReadCloser(rc, n)` returns an `io.ReadCloser` `rd`
with `□ (∀ Φ, readerStreams rc Φ -∗ readerStreams rd Φ)`. The wrapper's complete streams, those
ending in `EOF`, are `rc`'s complete streams of exactly `n` bytes; the others end in
`ErrShortRead`/`ErrExpectEOF`, which are not complete. That would trade one axiom for a smaller one,
and the rest of `NewMessage` (the bound, `Close` returning, the fields, `closeC`) would be proved.
Alternatively, `readerStreams` could be defined, which is a much larger change.
**Stopped: needs the coordinator's approval of that axiom.**

### `snap.Snapshotter.DBFilePath`: needs a new invariant of the file extension's semantics

Step (4a), the `DirReadNext` no-error lemma, was to be the first one. Going into it: `NoIoErr`
(`Premises.lean:239`) forces errno 0 (or `ENOENT`) only **when the state has a successful outcome**.
Otherwise it allows any errno (`PathErrno` is `True` for `DirReadNext`). A `DirReadNext` succeeds
(`Impl.lean:1107`) by returning a seen, unreturned name (`s b ∧ ¬ r b`) or by ending
(`∀ b, u b → present b → r b`). When neither holds, some name `b` is untouched since the read began
(`u b`), present, and never seen (`¬ s b`). Excluding that needs the invariant
**`u b ∧ present st j b → s b`** for every directory fd's read. `OsDirFd.note` (`Impl.lean:683`) looks
like it keeps that invariant: an operation that adds `b` also touches it. But no invariant records it.
`FsTreeWf` (`Ghost.lean:441`) says nothing about reads, and `wp_osDirReadNextGenS'`'s `hstart` knows
`u`/`s` only on the names of the caller's claim `N` (`DBFilePath`'s is `.only [b]`).

Retiring the axiom needs, in order:
- that invariant added to the extension's well-formedness, and proved preserved by every step of the
  semantics, including the crash, `metaDo` and `note`. This touches the extension's core lemma files
  (`Ghost.lean`, `TreeStepLemmas.lean`, `TreeShared*.lean`), which every `os` proof sits on;
- the step lemma (4a) through `wp_ext_postS`;
- then (4b)–(6) as triaged above.

There is no new axiom and no spec change, but it is an extension-level refactor, not a leaf proof.
`ReadDir`'s fold is possible. Its error branch would gain `⌜¬ FsNoErrOn (· = d)⌝`, which is what
`os.Stat.wp_dirSW` does, and its callers' `icases` patterns (`readWALNames`, `wal.Exist`, ...) would
need an extra `-`. But the fold only follows from (4a). **Stopped before starting the refactor:** it
touches shared extension files that every `os` proof depends on, which needs the coordinator's
go-ahead, and it is likely more than one session.

## State

- Nothing translated, no spec or proof changed, no baseline line removed.
- Waiting on the coordinator: approval of the exact-reader stream axiom (`NewMessage`); a go-ahead for
  the extension's directory-read invariant (`DBFilePath`); the `backendUnderQuota` decision
  (`NewBackendQuota`, parked).

# A torn `Save` in the WAL model: `walImg`, `walRead` and the fork's `ReadAll`/`Unsaved`

2026-12-10. Assigned by coordinator-E (mit-pdos/etcd-grove#84 7579404753) on our finding #84 7579375643: the
trusted-labelled `walRead` (`Proof/go_etcd_io/etcd/server/v3/storage/WalHist.lean:134`) keeps the entry records of
`walImg`'s torn `Save` (`GooseLang/Ext/AbsDisk/Impl.lean:115`), while the pinned fork's `ReadAll` drops entry records
no record follows. Reviewed in the `axiom` skill's manner, at `lean` `8db102427b`, the etcd fork at `94728676f`
(`etc/goose.py`'s etcd pin, `examples/go.mod`).

**Verdict: no soundness issue, and no change to `walRead`.** The torn image is not a history of the proved WAL:
the WAL's crash, proved over the Linux file extension, leaves a whole-operation prefix (`walImgS`), and the bytes
of a torn `Save` lie past the decoded stream as a pending run that `ReadAll` and `Unsaved` are proved to skip.
`walImg`'s torn case is wider than Go, but it is in no result's trust base. The proposed correction (`walRead`
dropping a trailing entries-only `Save`) would be wrong. In a history, `.save ⟨0,0,0⟩ es` is a **complete**
`Save` of entries with the empty hard state. Raft hands etcd such a `Ready` whenever it appends entries without
a new hard state, and Go reads it back with its entries.

## The decision, in the semantics-examples form

**Decision.** What the restart reads after a kill (or a power loss) between a `Save`'s entry records and its
state record.

**Lean names.**
- `walImg` (`AbsDisk/Impl.lean:115`, labelled `[Trusted definitions!]`): the crash image of a history `H` with
  `n` operations synced is `H.take j` (`n ≤ j ≤ |H|`), **or** `H.take j ++ [.save ⟨0,0,0⟩ (es.take k)]` when
  operation `j` is `.save h es`: its first `k` entry records, its state record lost.
- `walRead` (`WalHist.lean:134`, `[trusted meaning]`): folds every `.save h es` with `readEnt`, so it **keeps**
  the entries of any `Save` in the history, a trailing `.save ⟨0,0,0⟩ es` included.
- `walImgS` (`Proof/.../storage/WalNorm.lean:378`, not trusted): only `H.take j`.

**What Go does** (fork `94728676f`, `server/storage/wal/`):
- `Save` (`wal.go:1489-1531`) writes the entries and then a state record. That record is `st`, or `w.state` when
  `st` is empty and there are entries.
- `readAll` (`wal.go:557-621`) holds entry records in `pending` and counts them only once a later record follows.
  A `Save` torn before its state record therefore reads back as no `Save`.
- `Unsaved` (`unsaved.go:36-88`) answers `true` when the WAL holds no state record, no snapshot record above 0,
  and no entry record that another record follows.

**Measured.** `examples/axiomcx/walreadtorn/walreadtorn_test.go`, go1.27.3, at the pin. A child process writes
through the public API and dies without `Close` (a kill). The test then zeroes the last `Save`'s state-record frame
(found by walking the length words), or the file from each 512-byte sector boundary inside that `Save`'s records:
the byte prefixes a kill or an in-order sector-atomic power loss leaves. It then runs `Unsaved` and bootstrap's
read (`ValidSnapshotEntries`, `Open`, `ReadAll` with its one `Repair` on `io.ErrUnexpectedEOF`; and `OpenForRead`).

| history | image | `Unsaved` | `ReadAll` (hard state; entries) |
|---|---|---|---|
| `Save({T1 V1 C0}, 1..3)` | complete | `(false, nil)` | `{1 1 0}`; `[1 2 3]` |
| same | state record lost; or cut at 512, 1024, 1536, 2048 | `(true, nil)` | `{0 0 0}`; `[]` (at 1536 the write-mode read first gets `unexpected EOF`, `Repair`s, then reads this) |
| `Save(empty, 1..3)` | complete | `(false, nil)` | `{0 0 0}`; `[1 2 3]` |
| same | state record lost; or cut at 512 to 2048 | `(true, nil)` | `{0 0 0}`; `[]` (1536: after `Repair`) |
| `Save({1 1 0}, 1..2)`, `Save(empty, 3..4)` | complete | `(false, nil)` | `{1 1 0}`; `[1 2 3 4]` |
| same | second `Save`'s state record lost; or cut at 2048, 2560 | `(false, nil)` | `{1 1 0}`; `[1 2]` |

Log: `go test ./axiomcx/walreadtorn/ -v` (all three tests pass, 2.3s). Zeroing mid-sector, inside one frame, is
neither a kill nor a sector-atomic power loss. That image fails the read with a proto error, which the model
allows: an image outside the crash set fails the read, per `AbsDisk/Impl.lean`'s header and W1. The test leaves
that case out.

**Outcomes.**

| image | Go | `walImg` + `walRead` | the proved WAL (`walImgS`, pending run) |
|---|---|---|---|
| torn first `Save` | `Unsaved` true; reads `walFresh` | allows `[.save 0 (es.take k)]`, read with `k` entries: **excluded by Go** | history `[]`; `Unsaved`'s `true` allowed (`walBlank []`); reads `walRead [] = walFresh` |
| torn later `Save` | reads the prefix | allows the prefix plus `k` entries: **excluded by Go** | the prefix, read as Go reads it |
| complete `Save(empty, es)` | reads with `es` | reads with `es` | reads with `es` (`ReadAll.wp_proof`) |

**Evidence.** Measured, above. That the proved WAL's read agrees with Go is not assumed. It is
`WAL.ReadAll.wp_proof` (`Proof/.../storage/wal/WAL__ReadAll.lean:394`), whose post `walReadAllOk` is the
`walReadAt` fold, with `walReadAllOk_walRead` (`WalReadAllPost.lean:133`) tying it to `walRead`. The proved
`wal.Unsaved.wp_proof` is at `Proof/.../storage/wal/Unsaved.lean:120`.

## Step 3: does the proved `wal.Unsaved.spec` rule the torn image out of `d.H`?

**Yes, by proof. No trusted step is involved beyond the file extension's own crash semantics and W1.**

1. The WAL's crash obligation is `walCrashWal` (`wal/Crash.lean:115`), whose relation is `walStCrashS`
   (`wal/CrashPure.lean:101`). That relation is `walStCrash`, which carries `walImg`, **and** `walImgS` of every
   surviving WAL, so the new history is `H.take j`.
2. `walStCrashS` is proved from the byte-level crash condition `CrashTo` (`wal/Abs.lean:1403`). After the image
   `I` (`walImgS d.H d.m I`) the last segment holds `I`'s stream, then `PendStopW` (`Abs.lean:594`): a pending
   run of entry records (`pendDs Mr es`) and then a stop. A torn `Save`'s entry records are that pending run.
   They are bytes, not an operation of the history.
3. `wal.Unsaved.wp_proof` reads the records from the first segment and proves `unsaved_blank`
   (`wal/UnsavedDefs.lean:209`): `true` implies the history is blank. At a torn first `Save` the history is `[]`,
   which is blank, so the spec's `b = true → walBlank` is true there, and Go's `true` is an allowed outcome.
4. Every server-side use of `walRead` goes through the WAL ghost history. `walFilesFactsC`
   (`etcdserver/OpenWalDefs.lean:76`) says `walSrvHist d.H = Hs ∧ walRead Hs = some σ`. `walHistH_crash`
   (`storage/WalRecsH.lean:173`) hands the restart `walFilesC … σ' (Hs.take j)`, a whole prefix.
   `walDiskAt_crash_keepS` (`wal/CrashS.lean:54`) is the keep lemma with `walImgS`.

So `walRead` is evaluated only at whole-operation histories, where it is Go's read by proof. Our finding's
premise was wrong: it read `walImg` as what `d.H` can become, but the crash view proves the narrower `walImgS`.
The F12 lead's "lead #4" note ("walRead of an unsaved history ending in an entries-only record is not
`walFresh`") is about a history that never arises.

**What `Unsaved.spec` does not give at the torn first `Save`** (completeness, not soundness): `(true, nil)` is
guaranteed only with the clean token `walCleanI`. `walCrashCl` (`wal/Crash.lean:76`) mints that token only for a
WAL whose **pre-crash** history was `[]`, and a torn first `Save` had committed `[save]` before encoding. The
model then allows `(false, _)` there, as Go does for a torn `Type` byte (WT-1,
`nonissues/etcd-wal-torn-type-byte-unbootable.md`), though for sector-prefix tears Go measured `(true, nil)` every
time.

## Step 4: the reach walk, and why the proposed correction is wrong

**The proposed correction would make `walRead` disagree with Go on every complete entries-only `Save`.** The text
was: "`walRead` drops a trailing `.save ⟨0,0,0⟩ es`, as Go's `pending` does." `pending` is a byte-level notion
(entry records with no record after them). In a history, a trailing `.save ⟨0,0,0⟩ es` is a complete
`Save(empty, es)`: `Save` wrote its state record (`w.state`), and `ReadAll` returns `es` (table rows 3 and 5).
Raft's `Ready` carries an empty `HardState` whenever only entries changed, so this is etcd's ordinary steady-state
`Save`. Three consequences:
- `WAL.ReadAll.wp_proof` would no longer prove: its post would then say `ReadAll` returns fewer entries than the
  code does.
- Every statement that **gives** `walRead Hs = some σ` (posts) would assert a read Go does not make. Polarity: in a
  post, the narrower `walRead` would be a false claim.
- No change is needed for the torn case, which the history already excludes.

**Reach walk** (`/shared/tmp/ps2/f12/fpwalk.py`, and the root-definitions walk
`/shared/tmp/ps2/walread/rootdefs.py`, over `/shared/tmp/ps2/f12/tcbjson/robust-bootfresh.json`, built
2026-12-10 02:02Z on `robust-f12`, which is `lean` `8db102427b` plus F12's unbuilt-at-the-time edits):

| definition | axioms whose fingerprint reaches it | roots whose trust base (statement definitions) holds it |
|---|---|---|
| `walRead` | `bootstrap.wp_proof_dist`, `etcd_dist.Serve_dist.wp_proof` | 95 (`EtcdServer.*`, `etcdstart.*`, `etcd_all*`, `etcd_restart*`, `etcd_dist.Robust.Results.*`, ...) |
| `walFoldChkFrom`, `readEnt` | the two above plus `bootstrap.wp_proofOne`, `bootstrap.wp_proofUnserved` | 162 / 163 |
| `walImgS` | the same four | 216 |
| `walImg`, `walCrash`, `AbsDiskStep`, `absDisk_semantics`, `walStCrash` | none | none |

So `walRead` is trusted text for those axioms and roots, through `walFilesFactsC` in their pre- and
postconditions. Those uses are at WAL ghost histories, where `walRead` is proved to be Go's read. **`walImg` (and
the whole `AbsDisk` extension's semantics) is in no trust base.** `wal/Ghost.lean:26` says it: "Nothing of the
extension's steps or interpretation is used." Its `[Trusted definitions!]` label is stale since the WAL moved to
the file extension.

## Proposed (text only, nothing edited)

1. **`walRead`: no change.** Docstring only, untrusted in effect but in a `[trusted meaning]` block, so offered
   for E's nod:
   - its header's evidence "pin `b18c2d500` … W0's differential runs" → "the pin `94728676f`; its agreement with
     `ReadAll` at every history of the proved WAL is `WAL.ReadAll.wp_proof` (`walReadAllOk`,
     `walReadAllOk_walRead`)";
   - add: "a `.save h es` in a history is a complete `Save`. A torn one is not a history, since the crash leaves
     `walImgS`, so `readEnt` keeps the entries of every `Save` it folds, as `ReadAll` does once the state record
     follows them."
2. **`walImg`: drop its torn disjunct (so `walImg = walImgS`), or mark it superseded.** Either way it is a change
   in a file labelled trusted, so it needs approval, although it reaches no trust base (walk above). Dropping it
   would let the `_keep` lemmas of `wal/Crash.lean` give the prefix directly. Their users (`WalNoSaveCrash.lean:138`,
   `robust/CompRestCrash.lean:182`, `robust/WalStoreCrash.lean:98`) would lose a case they never needed.
   `walSaveAtomic.law` (`WalRecsH.lean:491`, "False today", unused) could then go. The cheaper option is
   proof-side only: those users switch to `walDiskAt_crash_keepS`, with no trusted text touched.
3. **For F12's route (a)** (E's (2)): the slot's WAL row needs no `walUnsavedH` with a trailing entries-only
   operation. A torn first `Save` is the history `[]`, read as `walFresh`. What the row lacks at that image is
   the clean token. `Unsaved.spec`'s `(true, nil)` clause needs `walCleanI`, and `walCrashCl` mints it only when
   the pre-crash history was `[]`. So the widening, if any, belongs there. It must still admit Go's
   `(false, err)` at a torn `Type` byte (WT-1): the composition takes `Unsaved`'s `false` or error branch at that
   image, where `ReadAll` then reads `walRead [] = walFresh`, or `Fatal`s at WT-1.

No `issues/` or `nonissues/` entry: Go behaves as its fork documentation says (`wal.go:557-561`,
`unsaved.go:30-35`). No semantics-examples entry: the WAL has no trusted extension of its own any more.
`examples/osfs/semantics/` (the file extension) has no torn-`Save` decision, and the AbsDisk extension, which is
no longer used, has no examples package.

## Decision (coordinator-E, #84 7579668309) and what was done

Accepted: no soundness issue, nothing to Upamanyu or Frans. (a) done: `walRead`'s header cites `94728676f` and
`ReadAll.wp_proof`, and says a history holds only complete `Save`s. (b) the proof-only form:
`walSaveAtomic.law` deleted (and the docstrings citing it in `WalRecsH.lean`, `InvWalCrash.lean` pointed to
`walImgS`/`walHistH_crash`); `walImg` itself not edited, `AbsDisk/Impl.lean`'s header and `walImg`'s docstring
saying it is in no trust base (`wal/Ghost.lean`'s header). **Not done, with reason:** moving
`WalNoSaveCrash.lean:138`, `robust/CompRestCrash.lean:182` and `robust/WalStoreCrash.lean:98` to
`walDiskAt_crash_keepS`. On reading them, all three are at a WAL with the empty history (`d.H = []`), where
`walImg [] 0 I` already forces `I = []` (no torn case: `H[j]?` is none; `walImg_nil`, `walImg_length_le`), and
they need what `walDiskAt_crash_keepS` does not give: the clean token (`walDiskAt_crash_clean_keep0`,
`walDiskAt_crash_clean_named_keep`) and the unnamed WAL's case. The switch would need new clean-token `S`
variants for no gain, so the review's suggestion was wrong there. (c) is the F12 lead's.

# W1's `Type` bytes: prove instead of trust (design, W1T-1, 2026-11-30)

Design only: no Lean edited. Branch `w1-typebytes/2026-11-30` (at W1's `425f6d34f0`). Background:
`w1-restate.md` §18 (the problem), §25-§29 (W1-E..W1-I: step 2 attempted and stopped), WIP patches
`/shared/tmp/w1/g-wip.patch`, `/shared/tmp/w1/i-wip.patch`. Go read at the pinned etcd fork `fc5c79be4`
(`server/storage/wal/{wal,repair,decoder}.go`; copies in `/shared/tmp/w1type/`). Line numbers are of this
branch, or of `wal.go`/`repair.go` at that revision.

## 0. Top findings

1. **No top-level statement changes, no axiom, no `sorry`, no new trusted `opaque`.** The only trusted text
   that changes is `W1.lean`'s premise, and it **shrinks** (bytes 8-9 no longer claimed). `WalDur`
   (`GooseLang/Ext/AbsDisk/Impl.lean:137`, trusted) is deliberately **not** touched (§4 (D)).
2. Two **package specs** change (weakened by a disjunct, ledger entry first): `wal.ValidSnapshotEntries.spec`
   (and `wal.validSnapshotEntries.spec`) gain a success alternative, `WAL.ReadAll.spec`'s atomic
   precondition weakens one conjunct. Their only consumer outside the WAL package is WalTester's
   `restartRead.wp_proof` (`WalTester/Proof/.../examples/etcd/wal/restartRead.lean:49-52`); the server's
   restart is the axiom `bootstrap.wp_proofRestart`, which does not use these specs and is unaffected (a
   `ReadAll` error there is `lg.Fatal`, an angelic exit). Neither spec is trusted, exported (both linked
   results are used by WalTester) or top-level. WalTester's `TopLevelRobustness` statement is unchanged.
3. **Go errors in §29's reachable case** (§3): `ReadAll` fails at the `Type`-0 record ("unexpected block
   type 0"), `Repair` keeps the record (it truncates *after* it), the second `ReadAll` fails again. So the
   design must let `ValidSnapshotEntries` return the dangling snapshot and let `ReadAll` fail: the new
   vocabulary is exactly what is needed to say so.
4. **A candidate nonissue for the coordinator** (not written: it is a model artifact, decide): in the
   per-byte crash model, a torn byte 9 (with byte 8 intended) leaves a `Type`-0 record that `Repair` never
   removes, so every later boot fails: the member never restarts. On real hardware bytes 8 and 9 are in one
   aligned 8-byte word (frames are 8-aligned, `encoder.go`'s padding), so a tear between them needs
   sub-word tearing; unreachable on the stock-ext4 configuration as far as we know. Liveness only (an exit is a safe
   run).

## 1. The goal

**W1 today** (`Proof/go_etcd_io/etcd/server/v3/storage/wal/W1.lean:10-27`): every frame a fresh reader
accepts has its *core* as of one moment, the core being `frameCore` (`:69`): the length word and **all**
record bytes, `Type` (bytes 8-9: tag `0x08`, type varint, one byte for types 1-6) included. The approved
English text (`w1-restate.md` §5) already says "length word, CRC field and `Data`"; the Lean says more.

**After:** the moment-clause covers `W1Bytes` = the core minus bytes 8-9 (the W1-G/WIP `TailAsOf` over
`W1Bytes`, `Abs.lean`/`TailCrashPure.lean` in `g-wip.patch`). Before/after of the trusted docstring:

- before (`:26-27`): "(Until W1's next step the core is all of the record's bytes, its `Type` field, bytes
  8-9 of every frame etcd writes, included: more than the approved text's bytes.)"
- after: "The core's bytes 8-9 (the record's `Type` field) are exempt: a torn type is proved harmless
  (`walTornI`, `w1-typebytes-design.md`)." And the bullet at `:43-51` ("a tear confined to the record's
  `Type` field ... W1 excludes that crash: the CRC evidence does not justify it ... the user's") becomes:
  "... passes the CRC as a record of type 0 (the byte under an unsynced frame is zero: `TypOk` from the
  writer, W1-P); W1 does not exclude it: `ReadAll` fails on it, `ValidSnapshotEntries` and `Repair` read
  past it, proved (`walTornI`)."

**New trust claim:** W1 now rests only on the CRC32-C no-collision evidence (W3), which covers length,
CRC and `Data` (the CRC of the torn `Data` must equal the torn CRC field), plus the "as of one moment"
strengthening already reviewed (§5's last paragraph). Nothing is claimed of bytes 8-9.

What a torn type can be (proved, not trusted): each of bytes 8, 9 is its intended value or the byte under
it, and under every unsynced frame that byte is 0 (`fallocate`'s zeros, `ZeroToEnd`+F-Z; W1-P's `TypOk`
from the writer; `dec_typ0`, `Codec.lean:43`). Byte 8 = 0 is field tag 0, which the decoder refuses (the
reader stops: harmless). Byte 8 intended, byte 9 = 0 is a **`Type`-0 record with the intended CRC and
`Data`**: accepted by the decoder (it checks no type), `StopAt` (`WalEncDecode.lean:279`). Only that case
needs the design. It occurs only above the last sync, so only in the last segment, after the history's
frames and the torn `Save`'s pending run (`PendStop`'s last conjunct becomes `StopAt`: `Abs.lean`, item 1
of §25, checked in W1-G).

## 2. The design: a persistent "torn" fact per incarnation

### 2.1 The pure fact (defs tier, `Abs.lean` beside `PendStop`)

```lean
/-- **The last segment's tail meets a `Type`-0 record** (the crash tore a frame's `Type` byte to 0): nothing
appended this generation, and the reader of the last file, after the history's frames (at the chain's CRC),
accepts a record of type 0 (after the torn `Save`'s pending entry records, `PendStop`). -/
def TailTorn (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : Prop :=
  lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length ∧
  ∃ y ∈ (walDecodeFrom C true lay.old lay.z0
      (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))).recs, y.typ = 0#64
```

Everything it reads is a generation constant of the layout (`old`, `z0`: "the last segment's bytes before
this generation's writes", "where the frames found at the generation's start end", `Abs.lean:80-87`) and of
`d`'s history, so it holds unchanged until the generation writes the last segment.

Dichotomy lemma (pure, from `WalAbsD.tailStop` with `PendStop`'s `StopAt`): either `TailTorn`, or the reader
accepts exactly the pending run then nothing (today's `FilesOk` end condition, `FilesAt.lean:40-42`). This
is what lets every existing proof keep its current argument in the not-torn branch.

### 2.2 The ghost (`Ghost.lean`)

A new ghost name `WalGS.γtz` (`Ghost.lean:111`), a ghost map `GMap (GoString × Nat) Unit`, built like the
claim keys' `walDirKeysAuth` (`Ghost.lean:880-890`):

```lean
/-- **Incarnation `i` of `dir` met a torn type** (persistent): the reader of its files meets a `Type`-0
record; fixed for the incarnation (no write-mode read can succeed on it). -/
def walTornI (dir : GoString) (i : Nat) : IProp GF :=
  letI := walAllG (W := W); iprop((dir, i) ↪[W.γtz]□ ())

/-- The authority, a copy of every element, and `Tc`: the directories whose current incarnation is torn. -/
def walTornAuth (Tc : GSet GoString) : IProp GF :=
  letI := walAllG (W := W)
  iprop(∃ (T : GMap (GoString × Nat) Unit) (I : GMap GoString Nat),
    ghostMapAuth W.γtz 1 T ∗ ([∗map] k ↦ _ ∈ T, k ↪[W.γtz]□ ()) ∗ walIncE' I ∗
    ⌜∀ dir, dir ∈ Tc ↔ T !! (dir, incOf I dir) = some ()⌝)
```

(`walIncE'`: whatever share of `γI` is left; `walDirKeysAuth` already holds the eighth `walIncE`, so this
needs a further split of the incarnations' fraction, or `walTornAuth` merged into `walDirKeysAuth`, which
already relates its map to `incOf I`: **preferred**, extend `walDirKeysAuth K` to `walDirKeysAuth K Tc`
with the second map, one `I`.) A retired incarnation's element stays and says nothing (as `walIncFact`,
`Ghost.lean:486`): the consumers are all at the current incarnation (`walDirIsI dir ic`, `walDiskAtI dir i`).

### 2.3 The invariant (`Inv.lean:2317`, `walInvBody`)

Put `Tc` in the existing claim-key bundle, so that the destructuring patterns of `walInvBody` keep their
arity (only the bundle's own users change):

```lean
(∃ K c Tc, walDirKeysAuth K Tc ∗ walCutAuth c ∗ ⌜DirKeysOk C Mr jr s Ls cl n K c ∧ TornOk C Mr s Ls Tc⌝)

def TornOk (C) (Mr) (s : AbsDiskState) (Ls : GMap GoString WalLay) (Tc : GSet GoString) : Prop :=
  ∀ dir ∈ Tc, ∃ d lay, s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ TailTorn C Mr d lay
```

Stability (each a lemma `tornOk_*`):
- **crash**: the next generation's invariant starts with `Tc = ∅` (`walInv_crash`/restart rebuild; the
  ghost is per generation; nothing carries over, nothing needs to).
- **`Create`/`Discard`**: bump the incarnation, so `dir ∉ Tc` after (`walDirKeysAuth_bump`'s pattern).
- **`Open`**: changes `unl` only, no layout field `TailTorn` reads: kept.
- **`ReadAll`**: on success it shows `dir ∉ Tc` before its first write (`ZeroToEnd`): the fold succeeded, so
  the reader met no `Type`-0 record (`Y = []`, W1-G's `walReadFiles_running`), contradicting `TailTorn`.
  After that `Tc` cannot gain `dir` (only a reader that meets a `Type`-0 record adds, and `TailTorn`'s first
  conjunct fails once the generation appended).
- **writes by a handle** (`Save`, `SaveSnapshot`, `cut`, `RecordSnapshotDrop`, `ReleaseLockTo`/purge): a
  handle exists only after a successful `ReadAll` (or `Create`), so `dir ∉ Tc`: vacuous.
- **`Repair`** (no handle, at `ic`): truncates the last file at the reader's stop (`repair.go:67-99`,
  `f.Truncate(lastOffset)`), which is after every accepted record, the `Type`-0 one included. New pure lemma
  `walDecodeFrom_take_stop`: the reader's records on `old.take lastOffset` are those on `old`; so
  `TailTorn` holds of the new layout (`old` truncated, `z0` unchanged). This is also what `Repair`'s own
  re-establishment of `WalAbsD` needs (finding 1 of §29).

### 2.4 Producer: `ValidSnapshotEntries` (and `validSnapshotEntries`)

At its commit point (`validSnapshotEntriesPinned.lean`, the invariant open, files pinned by the lock
token), case on the dichotomy (§2.1). Not torn: today's proof. Torn: insert `(dir, ic)` into `T` (or find
its copy), return `walTornI dir ic` in the post. `FilesOk`'s last conjunct becomes `StopAt` (W1-I's
`i-filesat.patch`: `filesAt_ok` concludes `FilesAt … ∨ r.typ = 0#64`; `filesAt_fail` concludes the
`Type`-0 head, §28 option (A), no `Unmarshal` fact needed); the `Or.inr` exits of VSE's loop
(`VseAttemptLemmas.lean:97`, `VsePure.lean:486`) are the torn branch.

Spec text, `Spec/go_etcd_io/etcd/server/v3/storage/wal/ValidSnapshotEntries.lean:61` (and
`validSnapshotEntries.lean:65` alike). Before:

```lean
(⌜err ≠ GoInterface.nil⌝ ∨ ∃ (d : WalDur) (ps : List Loc), ⌜o = some d⌝ ∗ sl ↦*□ ps ∗
  walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut))
```
After:
```lean
(⌜err ≠ GoInterface.nil⌝ ∨ ∃ (d : WalDur) (ps : List Loc), ⌜o = some d⌝ ∗ sl ↦*□ ps ∗
  (walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut) ∨
   WalFs.walTornI dir ic ∗ ∃ L, walSnapsAt ps L))
```
Docstring addition: "or the files hold a record whose `Type` a crash tore to 0 (`walTornI`): the loop has no
`default` arm (S/wal.go:1080-1114) and reads on past it, so its commit may be the torn `Save`'s; then the
list is any list of snapshot objects, and `ReadAll` on this incarnation fails (its premise)."

### 2.5 Consumer: `WAL.ReadAll`

`Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__ReadAll.lean:71-73`. Before:

```lean
AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI dir i d ∗
    ⌜some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut) ∧
      walOpenPos (d.H.map WalOpG.toM) s.1 ≤ d.unl ∧ walCommitMono (d.H.map WalOpG.toM)⌝ }> …
```
After:
```lean
AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI dir i d ∗
    ⌜walOpenPos (d.H.map WalOpG.toM) s.1 ≤ d.unl ∧ walCommitMono (d.H.map WalOpG.toM)⌝ ∗
    (⌜some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨ WalFs.walTornI dir i) }> …
```
Post unchanged. Docstring addition: "or the incarnation is torn (`walTornI`): then the read fails, at the
`Type`-0 record (S/wal.go:754-756, `default`: "unexpected block type")." Proof (`WAL__ReadAll.lean:686`
region): in the `walTornI` branch, `dir ∈ Tc` (agreement with `walTornAuth`), so `TailTorn`; the reader's
records from the start file are `… ++ pend ++ Y` with `Y`'s head of type 0 (W1-G's `walReadFiles_running`
with `Y`; the start file is at or before the last one, `walDecodeFiles_suffix`, `WalEncSuffix.lean:106`), and
the fold returns `unexpectedType` at it (`ReadAllPure`), so only the error arm is reachable. (The fold may
return another error earlier: also the error arm. `reopenAtRecord`'s re-read, wal.go:763-771, starts at a
record of an earlier file and reads to the end too.) The `walOpenPos`/`walCommitMono` conjuncts stay
required in both branches (cheap: the client has them from `Open`/the invariant).

`walTornI dir i` as an `IProp` inside the AU is persistent, so the tester can keep a copy across the
`Repair` retry.

### 2.6 `Repair`

Spec unchanged (`Spec/.../wal/Repair.lean`: post says nothing of bytes). Proof: `RepairFile.stop`
(`RepairDecode.lean:47`) becomes `StopAt` (finding 1 of §29: Repair's reader accepts the `Type`-0 record
and goes on); the truncation point is then the end of `pend ++ Y`'s frames, which the invariant's tail
(`WalAbsD.tailStop`, `Abs.lean:566`, with `PendStop`'s `StopAt`) already describes, since today it is the
end of `pend`'s; plus `tornOk_repair` (§2.3). Users: `Repair.lean:280`, `RepairReg.lean:81`, `RzRep`.

### 2.7 WalTester (`restartRead.lean`)

VSE's post now splits. Not torn: today's proof. Torn: `pr` is `walNewestPair L` (the loop, `:199`, over
`L`); `Open` as today; `ReadAll`'s premise from `walTornI dir ic` (the incarnation does not move: `Open` and
`ReadAll` take the same `ic`, `Open.lean:59`); its error arm → `Close` → `Repair` (same `ic`, `walTornI`
kept) → the second `ReadAll`'s premise again from `walTornI` → error → `readFail` (wal.go of the tester,
`examples/etcd/wal/wal.go:180-214`). `restart` returns `false` on `readFail` (`:424-427`): no panic, and this
path is already allowed by the tester's proof (an I/O error takes it today). Touches `restartRead.lean`
(`:199`, `:291-303`), maybe `RestartAu.lean` (`tInv_readAu`'s premise).

## 3. Row 3's marker and §29's reachable case

**The case** (§29): a received snapshot `s` (index above the commit) saved and synced (`SaveSnapshot`
syncs); then raft's `Save` (entries, then the state record whose commit reaches `s`) torn before its
fsync, an entry record's byte 9 torn to 0, the state record intact. In `d.H` the `Save` is lost
(`PendStop`), so `walValidSnaps` (row 3's, over `walLive`, `WalDisk.lean:35`) excludes `s`: it is
dangling (R3-33), and row 3's marker contract would drop it (`walNeedsDrop`, `walRestartHist`, the drop
record written after the read).

**What Go does** (read at `fc5c79be4`):
- `validSnapshotEntries` (wal.go:1058-1131): collects `s`, skips the `Type`-0 record (no `default`),
  reads the state record, keeps `s` (`s.Index ≤ state.Commit`): returns the dangling `s`.
- `Open(s)`, `ReadAll` (wal.go:567-760): matches `s`'s record (undecided), then at the `Type`-0 record
  first counts the pending entries before it (wal.go:617-659, "A record follows the pending entry
  records: they count"), then `default` → `unexpected block type 0`: **error**. It never writes (the
  `ZeroToEnd` and the drop record come after a successful read), so the marker (`RecordSnapshotDrop`) is
  never reached and no drop record is written.
- tester: `Close`, `Repair`: its loop accepts every record (CRC records only checked), reaches the end
  (`io.EOF` on the zeros: returns `true`, nothing changed; or `ErrUnexpectedEOF` on junk: truncates after
  the last accepted record, the `Type`-0 one kept); the second `ReadAll` fails the same way: `readFail`.

So the design handles it: VSE returns `walTornI`'s alternative, `ReadAll`'s premise is discharged by it and
its error is proved. Row 3's contracts are untouched: `walLive`/`walValidSnaps`/`walRestartHist`/
`walCommitMono` keep their text; the marker's obligations live on `ReadAll`'s success arm, which the torn
branch never reaches. `walNoDangling`-style facts (no dangling start after a successful read) are success-
arm facts too. The only interaction: `TailTorn`'s reader starts after the history's frames *including* a
drop record already in the history (drop records are ordinary frames of `segStream`), so nothing special.

## 4. Alternatives considered

- **(B) Strengthen `proto.UnmarshalWalRecord.spec`'s error post** from `UFail` (no record's encoding) to
  `decRec bs = none` (§28 (B)): true of Go, but a trust-boundary change reversing W3a's weakening, and it
  does not solve §29 anyway (it only fixes `filesAt_fail`'s end case; VSE still reads past an accepted
  `Type`-0 record). Rejected.
- **(C) Restrict the end frame to encodings** (§28 (C)): a writer fact that no empty-`Data` CRC record is in
  a torn run, keeping `filesAt_fail`'s exact form. Same objection: VSE's post still needs vocabulary for the
  torn tail. Rejected.
- **(D) A field of `WalDur`** (`torn : Bool`, set by the crash): pure, simpler plumbing (`ReadAll`'s premise
  stays pure), but `WalDur` is the trusted AbsDisk extension's state (`GooseLang/Ext/AbsDisk/Impl.lean:137`):
  a trusted-text change and new client-visible vocabulary (every `WalDur` client, the server's
  `InvWalCrash`). Rejected.
- **(E) A narrower trusted claim instead of a proof**: W1 says bytes 8-9 come back as of one moment together
  (they are in one aligned 8-byte word, sectors are 512-aligned): then byte 8 intended ⇒ byte 9 intended,
  and a torn type is always tag 0 (refused). Small, but still trust, and it needs a semantics example in
  `examples/osfs/semantics/` with evidence on the stock-ext4 configuration for sub-sector tearing (published SSD
  power-fault studies report shorn writes; not measured here). The user asked for a proof. Kept as the
  fallback if the ghost route proves too costly.
- **(F) Keep bytes 8-9 in W1** (§18 (b), what W1 lands with): the status quo.

Recommended: §2 (the per-incarnation ghost). It changes no trusted text but W1's shrink, no top-level or
trusted statement, and the two package specs gain disjuncts that say what Go does.

## 5. Staged plan (riskiest first)

All builds on a built worktree (fk-lean2 or a seeded one; none here: no `.lake/build`, no disk). Every stage
starts from `i-wip.patch`'s items 1-2 (W1-G/W1-I), which are its pure substrate.

0. **Feasibility, pure only (0.5-1 session).** `TailTorn`, the dichotomy lemma, `walDecodeFrom_take_stop`,
   "fold success ⇒ `Y = []`" (`ReadAllPure`). Count the destructuring sites of `walDirKeysAuth` and of the
   claim-key bundle in `walInvBody` (`grep -n 'walDirKeysAuth\|DirKeysOk'`): the cost driver of stage 1.
   Build: lean-check the pure files (`Abs`, `ReadAllDecode`, `ReadAllEnd`, `ReadAllFiles`, `ReadAllPure`,
   `RepairDecode` pure part).
1. **Ghost + invariant (1-2 sessions; riskiest: wide rebuild).** `WalGS.γtz` (its allocation where `WalGS` is
   built, per generation), `walTornI`, `walTornAuth` inside `walDirKeysAuth`, `TornOk` in `walInvBody`'s
   bundle, `tornOk_*` for crash/`Create`/`Discard`/`Open`/handle writes (all vacuous or unchanged). No spec
   changes. Build: **full** (`WalGS`/`walInvBody` are in every WAL client's cone: etcdserver, etcdstart,
   WalTester, walfs/crashlog/bboltfs tests); TCB collections `wal-fsext`, `wal-safe`, `wal-tester` must stay
   identical.
2. **Reader core + `FilesAt` + `Repair` (2 sessions).** Finish W1-G's ten users of
   `walReadFiles_running`/`_end` (§27 list), `FilesAt`/`FilesAtRun` (W1-I's patch), `RepairDecode` (both §29
   findings), `tornOk_repair`. Still no spec change (the torn case closed by `Tc` where needed). Build:
   `etc/importers.py --leaves` of the changed files (the WAL `Link`, WalTester).
3. **Ledger + the two spec changes (1-2 sessions).** Ledger entry (`notes/specs-only/ledger.md`): VSE's post,
   `ReadAll`'s premise (and `filesAt_fail`'s weakening, §28 (A)). VSE producer (`validSnapshotEntriesPinned`,
   `VseAttempt*`, `VsePure`), `ReadAll` consumer (`WAL__ReadAll.lean`), `Link` regenerated. **Hard stop
   before it** (package spec change: coordinator review of §2.4/§2.5's text).
4. **WalTester (1 session).** `restartRead.lean`, `RestartAu.lean`; `TopLevelRobustness` rebuilt unchanged.
5. **W1's trusted text (0.5 session + full build).** `W1.lean`'s `frameCore` → `W1Bytes` in the moment clause
   (the W1-G form), docstring per §1; `etc/tcb-report.py --check` on the WAL collections (the premise's text
   changes: the user reviews the before/after; a hard stop). Then gates, land via the coordinator.

Total: about 7-10 sessions. Stage 1 is the riskiest (wide rebuild, ghost allocation in the crash/restart
path); stage 3 is the only one with a review stop on a non-trusted spec; stage 5 the only trusted-text stop.

## 6. Open questions

1. Is changing `ValidSnapshotEntries`'/`ReadAll`'s specs acceptable (package specs used by WalTester only;
   not exported, not trusted)? Recommendation: yes, with the ledger entry.
2. `walTornAuth` merged into `walDirKeysAuth` (one incarnation share, fewer patterns) or separate (needs
   another split of `γI`'s fraction)? Recommendation: merged; stage 0 counts the sites.
3. The candidate nonissue of §0.4 (a torn type makes the member unbootable; `Repair` keeps the record):
   record it in `nonissues/` (reason: needs a sub-word tear, not seen on the stock-ext4 configuration), or not at all
   (a model artifact)? Recommendation: a nonissue, since the proof will now carry the case explicitly.
4. If stage 1's cost is high, fall back to (E) (a two-byte-atomicity claim with a semantics example) or to
   (F) (status quo)? That is the user's call (the goal was "prove").
5. Is `TailTorn`'s view only of the last segment enough everywhere? It is if no synced frame can have a torn
   type: a synced byte has one candidate (its synced value, written with the intended type), which the
   stage-0 lemma must confirm against `WalAbsD.intact` (`Abs.lean:546`) and `TailLast`'s synced part.

## 7. W1T-2 (2026-11-30): nonissue, stage 0

**START HERE.** Branch `w1-typebytes/2026-11-30`. Decided by etcd-grove-03 (2026-11-30): Q1 yes (the two
package-spec changes, ledger entry first, stage 3); Q2 merged into `walDirKeysAuth`; Q3 a nonissue.

- **Nonissue** written: `nonissues/etcd-wal-torn-type-byte-unbootable.md` (`blocks-proof: no`, liveness,
  needs a sub-word tear; indexes regenerated, `--check` clean).
- **Build**: none finished. The WAL leaves build (`/shared/tmp/w1/targets1.txt`, log
  `/shared/tmp/w1type/build1.log`) was still queued for a build slot when W1T-2 hit its context stop; the
  worktree's `.lake` is set up (`packages` symlink, `package-overrides.json` = manifest-d76f).
- **Stage 0, written but NOT CHECKED** (no build to check against): `/shared/tmp/w1type/TailTorn.lean.wip`, to
  go to `Proof/go_etcd_io/etcd/server/v3/storage/wal/TailTorn.lean` (new defs module, imports `Abs` and
  `WalEncFoldPend`, imported by nothing yet; not in the tree, not committed). First step for the next agent:
  copy it in, `etc/lean-check.py --packages=/shared/tmp/manifest-d76f.json -a` it, fix, commit. Contents: `PendStopT` (i-wip item 1's `StopAt` form of `PendStop`, kept
  apart so nothing else changes until stage 2 replaces `PendStop` by it), `PendStop.toT`, `TornAt`,
  `TailTorn` (§2.1's text, over `TornAt`), `walDecodeFrom_pend`, **`pendStopT_dichotomy`** (`PendStopT →
  TornAt ∨ PendStop`), `pendStop_not_tornAt`, `WalAbsD.not_tailTorn` (today's invariant: never torn, so
  stage 1 can start with `Tc = ∅` everywhere), `histRec_typ_ne_zero`, `foldlM_except_error`,
  `raStepP_typ0`, **`readAllFoldP_typ0`** (the fold fails on any record list holding a type-0 record: the
  design's "fold success ⇒ `Y = []`", contrapositive).
- **Q5: true.** A torn type is never among the history's frames: non-last segments are their streams,
  durable (`intact`, `lastSynced`); the last segment below `z0` is its stream (`TailLast`/`WinLast`'s
  `S.take z0 = old.take z0`); every history record is `TypOk` (`histRec_typ_ne_zero`); and an unsynced
  history frame that survived a crash was accepted with a nonzero type, so byte 8 is the tag (`dec_zero`)
  and byte 9 nonzero (`dec_typ0`), i.e. intended. So `TailTorn`'s view (the last segment from `z0`) is the
  only place a type-0 record can be. (The crash lemma's side of this is W1-G's `TailAsOf` over `W1Bytes`,
  stage 2/5; nothing here depends on it.)
- **Not done in stage 0**: `walDecodeFrom_take_stop` (Repair's truncation keeps the reader's records; no
  existing lemma about `decStep` on a truncated image: write it in stage 2 beside `RepairDecode`, where
  §29 finding 1 needs the same fact).
- **Stage 1 cost (the count)**: `walDirKeysAuth` is used in 8 files (47 occurrences: `Ghost`, `Inv`,
  `Crash`, `CreateKeys`, `DiscardS*`, ...), `DirKeysOk` in 46 files (138 occurrences): every proof that
  opens the invariant's claim-key bundle. Adding `Tc` to the bundle as §2.3 has it (`∃ K c Tc`,
  `⌜DirKeysOk … ∧ TornOk …⌝`) touches all 46 (each destructuring of the pure conjunct, each re-close);
  the 8 `walDirKeysAuth` files change for the extra map. To keep the 46 files' patterns, fold `TornOk`
  into the bundle **without** changing its arity: e.g. make `TornOk`'s map part of `walDirKeysAuth`'s
  existential and put `TornOk` inside `DirKeysOk` as a new last conjunct of its structure (if `DirKeysOk`
  is a structure, its users that build it with `⟨…⟩` still break; with field access they do not). Check
  `DirKeysOk`'s shape first. Rebuild breadth: `Ghost`/`Inv` are in every WAL client's cone (the WAL, etcdserver,
  etcdstart, WalTester, the fs tests): a full build.

## 9. Amendment (W1T-4, 2026-11-30): the writers' `dir ∉ Tc`

Supersedes §2.3's "writes by a handle ... vacuous" and §2.2/§7's placement of `Tc` (Q2: "merged into
`walDirKeysAuth`"). Found by W1T-3 (read-only): §2.3 gives a writer nothing to prove `dir ∉ Tc` from, and once a
write grows `d.H`, `TailTorn`'s first conjunct fails, so every step that changes `TailTorn`'s inputs on a member of
`Tc` breaks `TornOk`. Verified against the code below. **No trusted text, top-level statement, axiom or `sorry` is
needed to close it**; one internal spec gains a pure premise its only caller discharges.

### 9.1 No layout field says "this generation has written"

`TailTorn` reads `d.H`, `d.metadata`, `lay.cuts`, `lay.old`, `lay.z0`. Where they change (grep `old :=`/`z0 :=` over
the WAL proofs): `z0` only at the crash (`CrashPure.lean:59`) and at a cut (`Cut.lean:213`, `z0 := 0`, a fresh
segment); `old` at the crash, the cut (`Cut.lean:210`) and the fdatasyncs (`syncLayP`, `TailSyncLayP.lean:41`, the
fdatasync after `ZeroToEnd`; `syncLay` keeps it); `d.H`/`cuts` by `Save`/`SaveSnapshot`/`cut`/`RecordSnapshotDrop`.
`ZeroToEnd`'s truncate and growth change neither `old` nor `z0` (a window, `WinZero`). So "already written" is not a
field: `z0` stays the generation-start value until a cut, and the step that would make `old` zeros past `z0` is the
fdatasync *after* `ZeroToEnd`, itself a step on `dir` that needs `dir ∉ Tc`. Tying `Tc` to a layout field cannot work.

### 9.2 The fact: the tail registry's phase (`TornReg`)

The tails registry already records the phase. `walTailsRes`'s `T` (registered tails, `Inv.lean:1561`) and
`walLentRes`'s `M` (lent tails with their kind, `Inv.lean:1014`): `ReadAll` registers its tail *pending* (kind
`true`, `walPendTok`, at the commit opening `walInv_readCommitReg`, `WAL__ReadAll.lean:461`, before the read loop);
`ZeroToEnd`'s first step turns it into a lent token of kind `false` (`walLentRes_pendStopZ`, **its only use**:
`ZteWalTail.lean:196`; `walLentRes_pendStop` has no user); the fdatasync after `ZeroToEnd` gives the key
(`walLentRes_unpend`, `TailSyncPend.lean`). Every step that changes `TailTorn`'s inputs on `dir` holds `dir`'s key
or a kind-`false` lent token (the appends, `cut` and its resize, `Close`, the syncs, `ZeroToEnd`'s window, the
`ReadAll`/`ZeroToEnd` error exits after its first step, `TailSyncLayP.lean`), except the crash (resets `Tc`) and
`Repair` (keeps `TailTorn`, §2.3, `walDecodeFrom_take_stop`). The new invariant fact:

```lean
/-- A directory whose incarnation is torn has no tail registered, or only `ReadAll`'s pending one. -/
def TornReg (T : GMap GoString GName) (M : GMap GoString (GName × Nat × Bool)) (Tc : GSet GoString) : Prop :=
  ∀ dir ∈ Tc, T !! dir = none ∨ ∃ γ k, M !! dir = some (γ, k, true)
```

with §2.3's `TornOk` (`dir ∈ Tc → TailTorn` of its `d`, `lay`). How each site gets what it needs:

- **Key or kind-`false` holders** (every write): `walTailKey dir γ` gives `T !! dir = some γ` and `M !! dir = none`;
  `walLentTok` gives `M !! dir = some (γ, k, false)`; so `dir ∉ Tc` by `TornReg`, and `TornOk` says nothing of
  `dir` after the step. `TornReg` is kept: `T`/`M` change only on `dir`, which stays out of `Tc`.
- **`ValidSnapshotEntries`' insertion** (the only step adding to `Tc`): its caller holds `walUnlockedTok`, whose
  `walTailsFrag ∅` (`Ghost.lean:713-717`, `walTails_agree` `:941`) gives `T = ∅`: `TornReg` holds for the new member.
  (`Repair` holds `walUnlockedTok` too, `Spec/.../wal/Repair.lean:56`: `T = ∅` there as well.)
- **Registration** (`walTailsRes_registerPend`: `ReadAllRegPend`, `ReadAllRegCommit`, `HandlePend`, `TailCrashPend`):
  pending, allowed by `TornReg`.
- **Unregistration** (`Close`, `ReadAll`'s failure exits, `walFailIdle`): `T !! dir = none` after.
- **`Create`/`Discard`**: bump the incarnation, `dir` leaves `Tc` (§2.3).
- **The one proof obligation: pending to kind `false`** (`ZteWalTail.lean:196`). It needs `dir ∉ Tc`, i.e. (by
  `TornOk`) `¬ TailTorn d lay`. Evidence: `ReadAll`'s read loop succeeded, so the records it read hold no `Type`-0
  record (`readAllFoldP_typ0`, `TailTorn.lean`). `ZeroToEnd.specWalTail` (`Spec/.../wal/ReadAllTailCallees.lean`)
  gains a pure premise: the reader on the handle's exact tail bytes (`TailMetaR`) from the write position `o0`, at
  the chain value there, accepts no record of type 0. Its first step relates those bytes to `old` from `wr = z0` as
  it does today for `pendStop_of_tailLast` (`TailLast`'s `ByteOk.val_unw`), so `¬ TornAt lay.old lay.z0 _`, so
  `¬ TailTorn` and, with `pendStopT_dichotomy`, the `PendStop` that step derives today. Stage 2 needs this premise
  anyway (its `tailStop` gives only `PendStopT`). The premise is an internal callee spec's extra premise, discharged
  by its only caller `WAL__ReadAll` from its loop's success and the decoder's last file being the tail: a form the
  coordinator's rules let me decide.

Ruled out on the way: a persistent "clean" token `ReadAll` mints at its commit (an incarnation torn but not yet seen
by `ValidSnapshotEntries` would be minted clean, its read then fails, and a later `ValidSnapshotEntries` could not
insert it: VSE's post needs the torn branch); `TornOk` with an alternative "or written" (`ReadAll`'s premise needs
`TailTorn` itself, and the fdatasync after `ZeroToEnd` makes `old` zeros without any append); carrying a pure
`¬ TailTorn d lay` in `ReadAll` (the tail record `tailG`, `Inv.lean:201`, pins `d.H`, `cuts`, `wr`, not `old`/`z0`).

### 9.3 Placement: `Tc` goes with `T` and `M`, not with the claim keys

`TornReg` names `T`, `M` and `Tc` together; `T` is `walTailsRes`'s existential, `M` `walLentRes`'s, while §7/Q2 put
`Tc` in the claim-key bundle (`∃ K c`, `walInvBody`, `Inv.lean:2325`). Recommended (supersedes Q2):

- `walTailsRes C Mr s Ls F := ∃ T Tc, walTailsAuth T ∗ walTornAuth Tc ∗ ⌜TailsOnly …⌝ ∗ ⌜WalTailIdle …⌝ ∗
  ⌜TornOk C Mr s Ls Tc⌝ ∗ [∗map] … ∗ walLentRes T Ls Tc`, and `walLentRes T Ls Tc` adds `⌜TornReg T M Tc⌝`.
  `walInvBody`'s patterns and `DirKeysOk` are untouched.
- `walTornAuth` needs the incarnations to project `(dir, i)` to the current `Tc` (§2.2): its own share of `γI`.
  Split the keys' eighth (`walIncE`, `Ghost.lean:462`, also the pipeline reserve's) into two sixteenths for
  `walDirKeysAuth` and `walTornAuth` (a `walIncS`), adjusting `walDirKeysAuth`'s bump lemmas.
- Size: `walTailsRes`/`walLentRes` unfolded or passed in 23 files (51 unfolds), `walLentRes` named 162 times in 23
  files (one more argument, mechanical); `walIncE` 53 times in 15 files (only `walDirKeysAuth`'s uses change);
  `walDirKeysAuth`'s 8 files for the share. Against §7's count for the claim-key bundle (`DirKeysOk`, 46 files):
  fewer files, and no file that only opens the claim keys changes.

### 9.4 `DirKeysOk` as a structure

Not needed for this work (§9.3 adds nothing to it). If done anyway: anonymous constructors `⟨a, b, c⟩` and
`obtain ⟨a, b, c⟩ := h` keep working on a three-field structure; only `.1`/`.2.1`/`.2.2` projections of a
`DirKeysOk` hypothesis break (123 mentions in `Proof/`, `HDK` named in 13 files, mostly destructured whole). A fourth
field would break every constructor and pattern either way; named fields help only readers. Recommendation: leave
it.

### 9.5 Stage 1 as amended

`walTornI`/`walTornAuth`/`walIncS` (`Ghost.lean`, `WalGS.γtz` allocated per generation with the other names),
`TornOk`/`TornReg` (`Inv.lean`), `walTailsRes`/`walLentRes` reshaped, every `tornOk_*`/`tornReg_*` preservation
lemma (all trivial but the crash's reset and `Repair`'s, which waits for stage 2), `TailZeros → ¬ TailTorn`
(pure: `walDecodeFrom_zeros`, `WalEncDecode.lean:393`). With `Tc = ∅` at every insertion site until stage 3 (no
producer yet), stage 1 needs no `specWalTail` premise: `ZteWalTail`'s obligation is `dir ∉ ∅`. The premise comes
with stage 2 (where `PendStop` becomes `PendStopT`). Full build, TCB collections unchanged.

## 10. W1T-4 (2026-11-30)

**START HERE.** Branch `w1-typebytes/2026-11-30`.

- Stage 0 committed (`67867ed80d`): `TailTorn.lean` (W1T-2's text unchanged) checks (`etc/lean-check.py -a`; `lake
  build` of the module); `etc/tier-check.py --check` ok. Imported by nothing yet.
- Q5: its pure part is `histRec_typ_ne_zero` (checked). The rest (the full read = the history's records ++ the
  reader from `z0` on `old`) is W1-G's `walReadFiles_running` with `Y` (`/shared/tmp/w1/g-wip.patch`): stage 2, not
  cheap here.
- The design gap: closed on paper (§9): `TornReg` (the tail registry's phase) in place of a layout field; `Tc` moves
  to `walTailsRes`; one internal premise (`ZeroToEnd.specWalTail`, stage 2). No trusted text or statement change.
- Not started: stage 1 (§9.5). Decide first: §9.3's placement (supersedes Q2) and the `γI` sixteenth split.

## 11. W1T-5 (2026-11-30): stage 1, the ghost and its place in the invariant

**START HERE.** Branch `w1-typebytes/2026-11-30`. Stage 1 (§9.5, as decided by etcd-grove-03: §9.3's placement
and the `γI` split) is written; see the commit after `9a6599075b` (or, if none, the WIP patch
`/shared/tmp/w1type/stage1-wip.patch`).

- `Ghost.lean`: `WalGS.γtz` (allocated empty per generation in `walGhost_init`, which now also gives
  `walTornAuth ∅`); `walIncS` (a sixteenth of `γI`, `walIncE_split`); `walTornI`, `walTornAuth Tc` (§2.2, with
  its `walIncS`); `walTornAuth_bump`. `walDirKeysAuth` holds a `walIncS` now (was `walIncE`), its bump lemma
  gives a `walIncS` out.
- `Inv.lean`: `TornReg`, `tornReg_empty`, `TornOk` (defined, not yet in the invariant); `walTornRes T M :=
  ∃ Tc, walTornAuth Tc ∗ ⌜Tc = ∅ ∧ TornReg T M Tc⌝`, a conjunct of `walLentRes` (between `IdleZ0` and the
  map); `walTornRes_change` (stage 1: any step keeps it), `walTornRes_bump`, `walLentRes_bump`,
  `walTailsRes_bump`, `walKeysTails_bump` (the keys' and the tails' sixteenths as `walDirKeysAuth_bump`'s old
  eighth: `Discard`'s two commits, `DiscardR`/`DiscardS`, call it in place of `walDirKeysAuth_bump`).
  `walLentRes_init` takes `walTornAuth ∅` too; `walStart` (`Crash.lean`) holds `walLentAuth ∅ ∗ walTornAuth ∅`.
- **Forms decided (differ from §9.3's text):** (1) `Tc` lives inside `walLentRes` (with `M`, which `TornReg`
  needs), so `walLentRes T Ls` keeps its signature and none of its 162 mentions changed; (2) stage 1 carries
  the scaffold `⌜Tc = ∅⌝` and no `TornOk` conjunct: with nothing adding to `Tc`, `TornOk` is vacuous, and every
  site re-establishes `walTornRes` by `walTornRes_change`. Stage 3 replaces `Tc = ∅` by `TornOk C Mr s Ls Tc`
  (then `walLentRes` or `walTailsRes` gains `C Mr s`, and the genuine `tornReg_*`/`tornOk_*` preservation
  lemmas of §9.2 replace `walTornRes_change`: key and kind-`false` holders get `dir ∉ Tc` from `TornReg`;
  `ZteWalTail`'s pending-to-lent step from stage 2's `specWalTail` premise; `Repair` from
  `walDecodeFrom_take_stop`). §9.5's `TailZeros → ¬ TailTorn` is not written (no user until stage 2/3).
- Files changed: `Ghost`, `Inv`, `Crash`, `DiscardR`, `DiscardS`, `DiscardSInv`, `UnregLent`,
  `TailSyncPendE`, `ZteWalTail` (each `walLentRes` unfold: one pattern slot `Htr`, one `walTornRes_change`).
- No exported spec text, top-level statement, axiom or trusted text changed; no `sorry`.
- Verified: full build `20261130-124804-1206915` (all roots, green); `etc/tcb-report.py --check` (355 axioms, 0
  sorries, 86 opaques) and `--collection` `wal-fsext`/`wal-safe`/`wal-tester` `--check`: unchanged.
- Next (stage 2, §5/§9.2): `PendStop` → `PendStopT` with `specWalTail`'s new pure premise (no type-0 record from
  `o0`), discharged by `WAL__ReadAll`; then stage 3 (`ValidSnapshotEntries` inserts; `Tc = ∅` → `TornOk`).

## 12. W1T-6 (2026-11-30): STOPPED at stage 2's first step: VSE's torn case is not closable without stage 3

**START HERE.** Branch `w1-typebytes/2026-11-30`. Committed: §9.5's `TailZeros → ¬ TailTorn`
(`TailTorn.lean`: `walDecodeFrom_zeros_recs` (any number of zeros reads as no record: `.eof`, or `shortLen`
under 8), `tailZeros_not_tornAt`, `tailZeros_not_tailTorn`). Nothing else changed in Lean. The WIP patch
`/shared/tmp/w1type/i-wip.patch` still applies cleanly to the branch head (`git apply --check`), not checked here.

**The design step that is false (§5 stage 2: "still no spec change, the torn case closed by `Tc` where
needed").** Stage 2 turns the invariant's `tailStop` into the `StopAt` form (the WIP redefines `PendStop` in
`Abs.lean`), so torn layouts are in the invariant. `FilesOk` (option (A)) then has the `Type`-0 exit, and its
only consumer is `ValidSnapshotEntries` (`VseAttemptLemmas`, `VseAttemptPure`; the server does not use it). In
that exit VSE's current post (`walValidSnaps` of `d.H`) is false: Go's VSE ignores a `Type`-0 record and reads
on, and the torn `Save`'s later frames (its state record) can validate a dangling snapshot (§0.3, §3; restate
§29 finding 2). `Tc` cannot close it: nothing inserts into `Tc` before stage 3 (`Tc = ∅`), and `TornOk` is
`dir ∈ Tc → TailTorn`, never `dir ∉ Tc → ¬ TailTorn` (it cannot be: VSE is what inserts a torn `dir`).

**Options (decide):**
- **(b, recommended) a stage-2 scaffold**: keep `tailStop` strong (today's `PendStop`, which W1's still-trusted
  bytes 8-9 give at the crash) through stage 2; write every stage-2 lemma in its final, weak form (the reader
  core of the WIP over `PendStopT` (`PendStop.toT` at the callers), `FilesOk`/`FilesAt` with option (A),
  `RepairDecode`/`RepairFile.stop` as `StopAt`, `ZeroToEnd.specWalTail`'s premise and its discharge in
  `WAL__ReadAll`), and close each torn branch by the one lemma `WalAbsD.not_tailTorn` (`TailTorn.lean`). Stage 3
  then flips `tailStop` to `PendStopT` and replaces those uses by `TornOk` and the two spec changes. Needs a
  rename: the WIP's `PendStop` (weak) is stage 0's `PendStopT`; keep `PendStop` strong (the dichotomy's) and
  move the WIP's edits to `PendStopT`.
- (c) merge stages 2 and 3: the ledger entry and VSE's/`ReadAll`'s spec changes now (hard stop for review).
- (a) as planned is not closable.

## 13. W1T-7 (2026-11-30): stage 2 under option (b), the scaffold (decided by etcd-grove-03)

**START HERE.** Branch `w1-typebytes/2026-11-30`. `tailStop` stays today's strong `PendStop` (`Abs.lean` untouched);
the WIP's weak-`PendStop` edits are read as `PendStopT` (`(hab.tailStop hz).toT` at each use). Done and checked:
- **Reader core, final form:** `walDecodeFiles_running(_recs/_end)` over `StopAt`; `walReadFiles_running` concludes
  `∃ Y, head typ 0 ∧ (Y ≠ [] → TailTorn C Mr d lay) ∧ recs = … ++ pend ++ Y` (the torn link proved: `Y` is what the
  reader reads after the pending run at `z0`, `walDecodeFrom_pend`); `walReadFiles_running_end` with its `Z`.
- **`FilesAt`, option (A):** `FilesOk`'s end `StopAt`; `filesAt_ok … ∨ r.typ = 0`; `filesAt_fail`: the head of
  `rdRest` has `typ = 0`; `filesOk_running` takes `StopAt`; `walFilesAt`'s tail obtain is weak.
- **Scaffold lemmas (stage 3 replaces every use by `TornOk`):** `walReadFiles_running_strong` (`ReadAllFiles`),
  `walReadFiles_running_end_strong` (`ReadAllEnd`: `Z = []` since the pending run's records are entries), both from
  `WalAbsD.not_tailTorn`; `readFiles_typ` (`ReadAllLoop`), `readFiles_typ'` (`ReadAllInv`): no read record of `Type` 0.
  Users renamed to `_strong` (`ReadAllLoop` ×2, `ReadAllLoopP`, `ReadAllPure`, `ReadAllSegment`, `ReadAllWFPure`,
  `UnsavedDefs` ×2, `VsePure`, `WAL__ReadAll`); `vse_step`/`vse_exit_streams` take `hR0z : ∀ y ∈ R0.recs, y.typ ≠ 0`
  (closing the `Type`-0 exits), passed from `readFiles_typ'` in `validSnapshotEntriesPinned`.
- **Not done (stage 2's rest):** `RepairDecode` (`walRepairFile`: `PendStop` via `StopAt.of_ne`, `RepairFile.stop` as
  `StopAt`; users `Repair:280`, `RepairReg:81`, `RzRep`), `ZeroToEnd.specWalTail`'s pure premise and its discharge in
  `WAL__ReadAll`, and (optional) the `ReadAll` users' `Y = []` from the fold (`readAllFoldP_typ0`) instead of `_strong`.
  The WIP's `TailCrash*` edits (`/shared/tmp/w1type/split/06-09.diff`, the W1 bytes-8-9 exclusion) are stage 5's.

**Build `20261130-144531-1803090` (full): RED, one module.** `Unsaved.lean` (errors at 401, 402, 531, 570, 613, 638,
666, 726; its importers not built) is a seventh caller of `vse_exit_streams`/`vse_step` (or `filesAt_*`) that the
edit missed: pass it `hR0z` (from `readFiles_typ'`, as in `validSnapshotEntriesPinned`) and destructure the new
forms. Nothing committed; the whole diff (Lean and these notes) is `/shared/tmp/w1type/w1t7-wip.patch`
(`git apply` on `4e79a78ddd`). Next: fix `Unsaved`, rebuild, commit, the TCB checks, then `RepairDecode` and
`ZeroToEnd.specWalTail`.

## 14. W1T-8 (2026-11-30): `Unsaved` fixed, stage 2's reader part committed; `RepairDecode` written, unchecked

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = the commit after `32ee5bbe01` (notes only); Lean at
`32ee5bbe01` (W1T-7's work plus `Unsaved`, the seventh caller: `hR0z` from `readFiles_typ'` passed to
`vse_exit_streams` and the six `vse_step` calls). Full build `20261130-150439-1951825`: green (32140 jobs).
`etc/tier-check.py --check`: ok. `etc/tcb-report.py --check` (355 axioms, 0 sorries, 86 opaques) and the collections `wal-fsext`/`wal-safe`/`wal-tester` `--check`: unchanged (on `32ee5bbe01`).

**Uncommitted, unchecked (context limit): `RepairDecode` in final form**, the diff in the worktree and
`/shared/tmp/w1type/w1t8-repair-wip.patch` (on `32ee5bbe01`):
- `RepairFile` gains `typ : ∀ y ∈ rs, y.typ ≠ 0` and `stop : StopAt …` (weak); `RepairTorn C bs rs` (the reader
  accepts a record at the frames' end); `repairAt_ok` concludes `(… ∧ RepairAt …) ∨ RepairTorn`;
  `repairFile_unique` (`RepairPre`) closes its ends by `typ` against `stop`.
- `walRepairFile` reads `tailStop` as `(hpendS hz0).toT` and also returns `RepairTorn … → TailTorn C Mr d lay`
  (new `tornAt_of_pend`, `TailTorn.lean`); `Repair:280` closes `RepairTorn` by `WalAbsD.not_tailTorn` (scaffold,
  stage 3: `TornOk`); `RepairReg:81` destructures the extra conjunct. `RzRep` needs nothing.
- Next: `etc/lean-check.py -a` on `TailTorn`, `RepairDecode`, `RepairPre`, `Repair`, `RepairReg` (fix the
  `rw [hS, hSs, hc]` in the torn conjunct of `walRepairFile` if the generalizations differ), full build, commit.

**Then: `ZeroToEnd.specWalTail`'s premise (not started).** Under the scaffold `ZteWalTail`'s
`pendStop_of_tailLast` still uses the strong `tailStop`, so the premise has no user before stage 3. Its form is
open: `walTailP` does not expose the tail's bytes, so a pure premise "no `Type`-0 record from `o0`" needs the
bytes (or `old`/`z0`) as a new parameter of the spec, or the fact inside `TailMetaR`; decide before writing.

## 15. W1T-9 (2026-11-30): stage 2 done; the stage-3 plan (review stop: the coordinator reviews before any Lean)

**START HERE.** Branch `w1-typebytes/2026-11-30`. Stage 2 (option (b)) is committed and built: W1T-8's
`RepairDecode` work checked unchanged (`etc/lean-check.py -a` on `TailTorn`, `RepairDecode`, `RepairPre`, `Repair`,
`RepairReg`: 0 errors; no fix was needed) and the full build green (build id in STATUS's entry). Stage 3 is planned
below and **not started**. `ZeroToEnd.specWalTail`'s premise was deferred to here (etcd-grove-03, 2026-11-30).

### 15.0 A gap in §2.4 the plan must close first (the coordinator decides)

§2.4 says VSE's torn branch returns "any list of snapshot objects". But VSE's loop does not stop at the `Type`-0
record: it reads every record the reader accepts after it (wal.go:912-929), and its `SnapshotType` and `StateType`
arms call `pbutil.MustUnmarshalMessage`/`MustUnmarshalState`, which panic unless the bytes are an encoding
(`Spec/go_etcd_io/etcd/pkg/v3/pbutil/MustUnmarshalMessage.lean:30`). `PendStopT`/`StopAt` say nothing of the
records after a `Type`-0 head, so with `tailStop` weakened to `PendStopT` the torn branch of VSE is **not provable**
(the loop's `RecDec` premise, `ReadAllLoop.lean:38`, has no source past the head). `Unsaved` does not need it: its
switch (`Code/.../storage/wal.lean:2184-2240`, unsaved.go) returns at an entry, state or drop record and errs in its
`default` arm, so it never reads past a `Type`-0 record. Fix
(recommended, decide): the invariant's weak tail carries what the records past the pending run are:

```lean
/-- Every record the reader accepts from `off` at `c` is an encoding of its type, or of type 0
(a torn `Save`'s frames: their `Data` intact, a `Type` byte torn to the zero under it). -/
def RestEnc (C : WalCodec) (Mr : WalMarshal) (img : List w8) (off : Nat) (c : w32) : Prop :=
  ∀ y ∈ (walDecodeFrom C true img off c).recs, y.typ = 0#64 ∨ RecEnc Mr y
-- RecEnc Mr y: entry/state/snapshot/drop types have `data = Mr.enc… x` for some `x` (then `U.Ok Mr` gives `RecDec`)
def PendStopW C Mr img off c : Prop :=          -- `tailStop`'s stage-3 form, replacing `PendStopT` there
  ∃ es, RecsFit … ∧ recFrames … <+: img.drop off ∧ StopAt C true img off' c' ∧ RestEnc C Mr img off' c'
```

`PendStop → PendStopW` (the reader accepts nothing at `off'`: `RestEnc` vacuous), so every stage-3 producer that has
the strong form today (the crash, `CrashTo`, still from the trusted W1 until stage 5) gives it by `.toW`. **Stage 5
then owes `RestEnc` at the crash** from W1's `W1Bytes` moment clause (the torn `Save`'s frames, `Data` as of one
moment, CRC-checked): a new stage-5 obligation the design did not list. If it cannot be proved there, (E) of §4 is
the fallback. `TailTorn` and `TornAt` are unchanged.

### 15.1 The ledger entry (for `notes/specs-only/ledger.md`, written before the spec edits)

```markdown
## 2026-11-30: `ValidSnapshotEntries` may return a torn `Save`'s snapshots; `ReadAll` fails on a torn incarnation (W1 bytes 8-9)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/storage/wal/ValidSnapshotEntries.lean` (`wal.ValidSnapshotEntries.spec`'s
  post), `validSnapshotEntries.lean` (`wal.validSnapshotEntries.spec`'s post, alike), `WAL__ReadAll.lean`
  (`WAL.ReadAll.spec`'s atomic precondition); internally `FilesAt.lean`'s `filesAt_fail` (§28 option (A)).
- **Defect.** W1 (trusted) claimed a frame's bytes 8-9 (the record's `Type`) as of one moment; the CRC evidence
  does not cover them. Without that claim a crash can leave a record of type 0 (byte 8 intended, byte 9 the zero
  under an unsynced frame) with intact CRC and `Data`, which the decoder accepts. Go's `validSnapshotEntries` has no
  `default` arm and reads on past it: a torn `Save`'s state record can then keep a snapshot that `walValidSnaps` of
  the history excludes (the `Save` is lost in `d.H`), so VSE's post is false; `ReadAll` fails at it (`default`:
  "unexpected block type"), and `Repair` truncates after it, so the next `ReadAll` fails again.
- **Evidence.** `notes/axiom-review/w1-typebytes-design.md` §1, §3 (the reachable case, read at `fc5c79be4`), §12.
- **Change.** VSE's success post gains the alternative `WalFs.walTornI dir ic ∗ ∃ L, walSnapsAt ps L` (the
  incarnation is torn, the list is any list of snapshot objects); `ReadAll`'s atomic precondition takes
  `⌜some s = walNewestPair …⌝ ∨ WalFs.walTornI dir i` in place of the first conjunct, post unchanged.
  `filesAt_fail` concludes the `Type`-0 head instead of the end. The invariant: `Tc = ∅` becomes `TornOk`, the tail's
  stop `PendStopW`. Only client outside the package: WalTester's `restartRead` (its `TopLevelRobustness` statement
  unchanged). Neither spec is trusted, exported or top-level.
- **Decision.** (pending: etcd-grove-03's review of design §15.)
```

### 15.2 The spec texts, before/after (exactly §2.4/§2.5, checked against the files)

- `ValidSnapshotEntries.lean:60-61` and `validSnapshotEntries.lean:64-65`. Before:
  `(⌜err ≠ GoInterface.nil⌝ ∨ ∃ (d : WalDur) (ps : List Loc), ⌜o = some d⌝ ∗ sl ↦*□ ps ∗
  walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut))`. After:
  `(⌜err ≠ GoInterface.nil⌝ ∨ ∃ (d : WalDur) (ps : List Loc), ⌜o = some d⌝ ∗ sl ↦*□ ps ∗
  (walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut) ∨ WalFs.walTornI dir ic ∗ ∃ L, walSnapsAt ps L))`,
  and §2.4's docstring sentence.
- `WAL__ReadAll.lean:71-73`. Before: `AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI dir i d ∗ ⌜some s = walNewestPair
  (walValidSnaps (d.H.map WalOpG.toM) d.cut) ∧ walOpenPos (d.H.map WalOpG.toM) s.1 ≤ d.unl ∧ walCommitMono
  (d.H.map WalOpG.toM)⌝ }>`. After: `AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI dir i d ∗ ⌜walOpenPos (d.H.map
  WalOpG.toM) s.1 ≤ d.unl ∧ walCommitMono (d.H.map WalOpG.toM)⌝ ∗ (⌜some s = walNewestPair (walValidSnaps
  (d.H.map WalOpG.toM) d.cut)⌝ ∨ WalFs.walTornI dir i) }>`, and §2.5's docstring sentence.
- `Link.lean` (WAL, `etc/gen-link.py --walfs`) regenerated; the WalTester link unchanged in text.

### 15.3 The invariant: `TornOk` replaces `Tc = ∅`

`walTornRes T M` (`Inv.lean:1026`) is inside `walLentRes T Ls`, which sees neither `s` nor `C Mr`. Form (decided
here unless the coordinator prefers another): `walLentRes T Ls tt` with a predicate `tt : GoString → Prop` (the
directories whose layout is torn), `walTornRes T M tt := ∃ Tc, walTornAuth Tc ∗ ⌜(∀ dir ∈ Tc, tt dir) ∧ TornReg T M Tc⌝`,
and `walTailsRes C Mr s Ls F` passes `tt := tornIn C Mr s Ls`, `tornIn C Mr s Ls dir := ∃ d lay, s.wal !! dir = some d ∧
Ls !! dir = some lay ∧ TailTorn C Mr d lay` (so `TornOk` is `∀ dir ∈ Tc, tornIn … dir`). Lemmas that do not move `s`
or `Ls` take `tt` generically; the steps that do take `tornIn`'s change off `dir`. 169 mentions in 23 files gain one
argument (mechanical). (Alternative: `walLentRes C Mr s T Ls`; same count, but every lemma then names `s`.)

Preservation (each a `walTornRes_*` lemma replacing a `walTornRes_change` use: 15 in `Inv`, 1 each in `DiscardSInv`,
`TailSyncPendE`, `UnregLent`, `ZteWalTail`):
- key or kind-`false` holders (every write, `cut`, syncs, `Close`, purge, `ZeroToEnd`'s window): `dir ∉ Tc` by
  `TornReg` (`walTailKey`: `T !! dir = some γ`, `M !! dir = none`; `walLentTok`: kind `false`); `tornIn` changes only
  at `dir`.
- registration (pending), unregistration: `TornReg` as §9.2; `tornIn` unchanged (no layout or `s` change).
- `Create`/`Discard`: `walTornAuth_bump` (stage 1): `dir` leaves `Tc`.
- crash: fresh `walTornAuth ∅`.
- `Open`: `unl` only, `tornIn` unchanged.
- `Repair`'s truncate (`RepairTruncate`/`RepairFsync`, pending kind throughout): `tornOk_repair` from
  `walDecodeFrom_take_stop` (new, pure: the reader's records on `old.take lastOffset` are those on `old` when
  `lastOffset` is at or past the reader's stop), `z0` unchanged.
- **`ValidSnapshotEntries`' insertion** (the only producer, at its commit in `validSnapshotEntriesPinned`, invariant
  open, `walUnlockedTok` gives `T = ∅`): classical case on `TailTorn d lay`; torn: insert `(dir, ic)` into `γtz`
  (`walTornAuth_insert`, new), `TornReg` holds since `T = ∅`, return `walTornI dir ic`; not torn: return the pure
  `¬ TailTorn d lay`.
- **`ZteWalTail`'s pending-to-lent** (`walLentRes_pendStopZ`, `ZteWalTail.lean:196`): needs `dir ∉ Tc`, from
  `¬ TailTorn` (contrapositive of `TornOk`), from `specWalTail`'s premise (§15.4); then `pendStop_of_tailLast`
  gives today's strong `PendStop` by `pendStopT_dichotomy` (so the kind-`false` side, `TailSyncLayP`'s `hpv`,
  `walInvBody_pendStop`'s post, keep `PendStop`).

### 15.4 `ZeroToEnd.specWalTail`'s premise: inside the tail's metadata predicate (recommended)

`walTailP` existentially quantifies the bytes (`HandlePend.lean:129`), so a pure premise over them cannot be a
separate hypothesis of the spec without a new bytes parameter that `walTailP` would have to fix (a wider change).
The repository's pattern for facts about those bytes is the `tm` argument (`TailMetaRP`, `TailMetaE` carry a
`PendStop`). Recommended:

```lean
/-- `TailMetaR`, and the reader, from the write position `o0` at the chain value `c`, accepts no record of type 0. -/
def TailMetaRT [GooseExts] (c : w32) (o0 : Nat) (m : Fs.OsMeta) (bs : List Fs.ByteG) : Prop :=
  TailMetaR m bs ∧ ¬ TornAt walCodec (bs.map (·.1)) o0 c
```

and `specWalTail`'s pre takes `walTailP … [] k true (TailMetaRT (tailCrc Mr H md cuts) o0)` (`RepairTailDefs`
beside `TailMetaRP`; an internal callee spec, its only caller `WAL__ReadAll:806`). Discharge there: the loop
succeeded, so the fold met no `Type`-0 record (`readAllFoldP_typ0`) and the reader's records (at `:686`,
`walReadFiles_running_end` without `_strong`) give `Y = []`, so `¬ TornAt lay.old lay.z0 _`; the handle's bytes
from `wr = z0` are `old`'s (`drop_vals_of_tailLast`, as `pendStop_of_tailLast` uses). `ZteWalTail` turns it into
`¬ TailTorn d lay` at its first step. Rejected: the bytes or `old`/`z0` as a spec parameter (needs `walTailP` to
expose them: every user of `walTailP` changes).

### 15.5 Each scaffold use to replace

| site | stage-3 replacement |
|---|---|
| `ReadAllFiles:192` `walReadFiles_running_strong` (users `ReadAllLoop:148,236,252`, `ReadAllPure:113`, `ReadAllSegment:199`, `ReadAllWFPure:99`, `UnsavedDefs:133,202`, `VsePure:486`) | ReadAll's users: carry `Y` and close `Y ≠ []` by the fold's failure (`readAllFoldP_typ0`: the read errs); VSE's/`Unsaved`'s users: a `¬ TailTorn` hypothesis (VSE's not-torn branch; `Unsaved`: its `Type`-0 arm errs), then delete `_strong` |
| `ReadAllEnd:407` `walReadFiles_running_end_strong` (users `ReadAllLoopP:291`, `WAL__ReadAll:686`) | the weak `_end` with `Z`; `Z = []` from the fold's success (also gives §15.4's discharge) |
| `ReadAllLoop:231` `readFiles_typ`, `ReadAllInv:62` `readFiles_typ'` (users `validSnapshotEntriesPinned:196`, `Unsaved:359`) | VSE: from the commit's `¬ TailTorn` (not torn) or the torn branch (`hR0z` dropped there; the loop steps past type-0 records with `RestEnc`); `Unsaved`: its `Type`-0 exit returns an error |
| `Repair:310` (`RepairTorn → TailTorn`, closed by `WalAbsD.not_tailTorn`) | the torn branch proved: truncation at the stop after the `Type`-0 record, `tornOk_repair`; `TailMetaRP`/`TailMetaRWP`/`TailMetaE` weaken their `PendStop` to `PendStopW` (the truncated tail of a torn file) |
| `TailTorn:128` `WalAbsD.not_tailTorn`, `PendStop.toT` at `ReadAllFiles:133`, `ReadAllEnd:330`, `FilesAtRun:158`, `RepairDecode:299` | deleted; `tailStop` is `PendStopW` (`Abs.lean:566`), read directly |
| `tailStop` producers (`CrashStart:121`, `TailCrashRep:572`, `CreateLay`, `CutLay`, `TailSync*`, `SaveAbs`, `PurgePure`, `OpenUnl`, `RzStepPure`, `TailStepPure`) | pass-throughs unchanged; `CrashTo`'s last clause (`Abs.lean:933`) and `pendStop_transfer` weaken to `PendStopW` (the pre-crash `tailStop` is weak), `CrashStart` passes it; the crash's own torn frames still excluded by W1 until stage 5 |
| `vse_step`/`vse_exit_streams`' `hR0z` (`VseAttemptLemmas`, `VsePure`, `Unsaved` ×7) | the torn branch: a step lemma for a type-0 record (skip), and records past it decode by `RestEnc` + `U.Ok Mr`; post `∃ L, walSnapsAt ps L` |

### 15.6 WalTester (stage 4) and sizes

Stage 4 (`restartRead.lean`, 532 lines; `RestartAu.lean`): VSE's post splits at `:128-200`; torn: `pr` over `L`
(the newest-pair loop is generic in the list), `Open` as today (its spec takes any `s`), `tInv_readAu` takes the
`IProp` disjunction instead of the pure triple (`:303`), `ReadAll`'s premise from `walTornI dir 0` (persistent:
kept across `Close`/`Repair` and the second `ReadAll`), both fail, `readFail` (the path an I/O error already
takes); the empty-list case (`:193`, `hne`) handled as today's no-snapshot path. `TopLevelRobustness` unchanged.

Sizes (estimates): §15.0 `RestEnc`/`PendStopW` and their pure lemmas (`.toW`, dichotomy, transfer, `take_stop`)
~250 lines; §15.3 `walLentRes` argument (23 files, mechanical) + insertion/preservation lemmas ~300; §15.4
`TailMetaRT` + discharge ~150; §15.5 ReadAll users ~300, VSE torn branch (loop past the head with `RestEnc`, post
with `L`) ~400-600 (the riskiest part), `Unsaved` ~150, Repair torn branch ~200; Link and spec edits small. 2-3
sessions, full builds (`Inv`/`Abs` in every WAL client's cone); TCB collections `wal-fsext`/`wal-safe`/`wal-tester`
must stay identical (no axiom, no trusted text: `CrashTo`/`Abs` are defs). Order: §15.0 (pure, with the coordinator's
decision on `RestEnc`), §15.3 + §15.4 (invariant, build), then the ledger entry and the two specs with §15.5, then
stage 4.

## 16. W1T-10 (2026-11-30): stage 3 started (ledger, `tailStop`'s stage-3 form)

**START HERE.** Branch `w1-typebytes/2026-11-30`. §15 approved by etcd-grove-03 (2026-11-30): `RestEnc` inside
`PendStopW`; `TailMetaRT` for `ZeroToEnd.specWalTail`'s premise; the §15.2 spec changes. Done:

- `a0a7734e4e` the §15.1 ledger entry in `notes/specs-only/ledger.md` (decision recorded).
- `827f227a1d` §15.0's pure part: `RecEnc`, `RestEnc`, `PendStopW`, `restEnc_of_ne`, `PendStop.toW` (`Abs.lean`, after
  `pendStop_nil`); `PendStopW.toT`, `pendStopW_dichotomy`, `PendStopW.strong` (`TailTorn.lean`). Checked; full build
  `20261130-155615-2139252` green, `etc/tier-check.py --check` ok, `etc/tcb-report.py --check` and the collections
  `wal-fsext`/`wal-safe`/`wal-tester` match their baselines (355/12/18/11 axioms, 0 sorries). No spec text changed yet. `tailStop` itself is still the strong `PendStop`: switching it to `PendStopW` is the LAST step of
  stage 3 (it breaks `WalAbsD.not_tailTorn`, which the scaffold uses until §15.5 replaces them).
- **Stage-5 obligation (new, record kept here and in the ledger's decision):** `RestEnc` at the crash, from W1's
  `W1Bytes` moment clause; fallback §4 option (E), the user's call.

Not started, in order: (a) §15.3 `TornOk`: `walTornRes T M tt` / `walLentRes T Ls tt` (`Inv.lean:1026,1074`; 126
mentions in `Inv`, ~80 in 22 other files: `grep -c 'walLentRes\|walTornRes'`), `walTailsRes` passing
`tornIn C Mr s Ls`; each of the 19 `walTornRes_change` uses gets its side condition (key/kind-`false` holder:
`dir ∉ Tc` by `TornReg`, and `tornIn` changes only at `dir`). Suggest a generic
`walTornRes_change (h : ∀ Tc, TornReg T M Tc → (∀ d ∈ Tc, tt d) → TornReg T' M' Tc ∧ ∀ d ∈ Tc, tt' d)` first, then
one specialised lemma per step kind. (b) §15.4 `TailMetaRT` + its discharge in `WAL__ReadAll`. (c) VSE's torn
branch (riskiest: loop past the `Type`-0 head with `RestEnc` + `U.Ok Mr`), the insertion into `Tc`, the three specs
per §15.2, the §15.5 scaffold replacements, `Link` (`etc/gen-link.py --walfs`), then `tailStop := PendStopW`.

For `tornOk_repair` (§15.3, Repair's truncate) the pure `walDecodeFrom_take_stop` needs `decStep_of_append`
(`decStep_append`'s converse: an accepted step within a prefix is accepted on the prefix). A first attempt timed
out in `simp only at h hd` after `unfold decStep` (the `rcases hd :` form); WIP text
`/shared/tmp/w1type/decStep_of_append-wip.lean`. Try instead proving it from a "decStep reads only
`bs.take (off+len)`" lemma, or unfolding only `h` and rewriting `hd` with `decStep_eq`.

## 17. W1T-11 (2026-11-30): §15.3 begun, `Inv.lean` ported (WIP patch, not committed)

**START HERE.** Branch `w1-typebytes/2026-11-30`, Lean unchanged since `e60e0779d7` (builds as
`20261130-155615-2139252`). The §15.3 work is the patch `/shared/tmp/w1type/w1t11-tt-inv.patch` (Inv.lean only;
`git apply` it): `etc/lean-check.py -a` on `Inv.lean` gives 0 errors; its importers are not ported, so it was not
committed. What it does:

- `tornIn C Mr s Ls dir` (§15.3's), `tornIn_of_eq`, `TailTorn.congr` (H and metadata), `TornReg.upd dir` (the
  generic one-directory update of `TornReg`), a section `variable {tt : GoString → Prop}`.
- `walTornRes T M tt := ∃ Tc, walTornAuth Tc ∗ ⌜(∀ d ∈ Tc, tt d) ∧ TornReg T M Tc⌝`; `walLentRes T Ls tt`;
  `walTailsRes` passes `tornIn C Mr s Ls`. `walTornRes_change T T' M M' tt' (h : ∀ Tc, TornReg T M Tc → (∀ d ∈ Tc,
  tt d) → TornReg T' M' Tc ∧ ∀ d ∈ Tc, tt' d)`, `walTornRes_same`; `walTornRes_bump` over any `Tc` (the filter of
  `Tc` by unchanged incarnation).
- Every `walLentRes_*` keeps `tt` fixed (the `Ls`/`T`/`M` change only); new hypotheses: `walLentRes_mono`
  `(hTT : ∀ d, T !! d = none → T' !! d = none)`; `walLentRes_reg (htt : ¬ tt dir)` (caller `TailReg.lean:90`);
  `walLentRes_unpend (htt : p = true → ¬ tt dir)` (callers pass `p = false` today: `fun h => nomatch h`);
  `walLentRes_pendStop (htt : ¬ tt dir)` (caller `ZteWalTail`, from §15.4's `TailMetaRT`).
- Retargets for the `walTailsRes` level (where `s`/`Ls` change, so `tornIn s Ls` becomes `tornIn s' Ls'`):
  `walLentRes_tt tt' (h : ∀ d, tt d → tt' d)`; `walLentRes_tt_key dir γ (hT : T !! dir ≠ none) tt' (h : ∀ d ≠ dir, …)`
  (key held); `walLentRes_tt_lent dir γ k hT tt' h` (kind-`false` token held). `walTailsRes_mono` uses
  `walLentRes_tt` with `TailTorn.congr`.

Next, in order: (1) port the 22 importers (`grep -rln 'walLentRes\|walTornRes' Proof/.../wal`): helper lemmas
generic in `Ls` take `{tt}` (run `/shared/tmp/w1type/addtt.py tt FILE` to insert the argument after
`walLentRes (W := W) A B`, then add `variable {tt : GoString → Prop}`); at each of the ~30 `unfold walTailsRes`
sites that change `s` or `Ls` at `dir`, call `walLentRes_tt_key`/`_tt_lent` (or `walLentRes_tt` with
`tornIn_of_eq` where nothing changes at a torn directory: crash = fresh `∅`, `Create`/`Discard` after the bump);
then a full build and commit. (2) §15.4 `TailMetaRT`. (3) `decStep_of_append`, VSE's torn branch (§16).

## 18. W1T-12 (2026-11-30): §15.3's `TornOk` ported to every importer, committed

**START HERE.** Branch `w1-typebytes/2026-11-30`. W1T-11's `Inv.lean` patch is applied and its importers
ported: one commit (see STATUS's entry for its hash and the build id). `walTailsRes` carries `TornOk` through
`walLentRes T Ls (tornIn C Mr s Ls)`; `Tc` is still never inserted into (VSE's insertion is §15.5). What changed,
beyond §17's lemmas:

- `Inv.lean` new: `tornIn_ne`, `tornIn_ne'` (a step that changes only `dir`, `dir` not torn: `Create`),
  `tornIn_off` (the `fun d => d ≠ dir ∧ tornIn …` form `walLentRes_tt_key`/`_tt_lent` give, carried across a step
  at `dir`), `tornIn_lay` + `TailTorn.congr_lay` (a layout change keeping `z0`/`cuts`/`old`: `tailLay`,
  `syncLay`, `purgeLayP`), `not_tornIn_of_zeros` (F-Z), and the scaffold `WalsOk.not_tornIn` (from
  `WalAbsD.not_tailTorn`; goes with it at §15.5).
- The bump keeps who is torn: `walTornRes_bump`/`walLentRes_bump` return `tt` restricted to the directories whose
  incarnation the bump kept; `walTailsRes_bump`/`walKeysTails_bump` return the new `walTailsResP … P`
  (`walTailsRes` with `fun d => P d ∧ tornIn …`; `walTailsResP_weak` back). `walTailsRes_discard` takes
  `walTailsResP … P` with `¬ P dir` (`DiscardS` passes the bumped incarnation), so a torn `dir` leaves `Tc` as
  §15.3 planned; `DiscardR` weakens.
- Pattern at a key/kind-`false` holder's step (`TailAcc`, `CutAuLemmas`, `Append`, `TailSyncPend`): switch to
  `fun d => d ≠ dir ∧ tornIn C Mr s Ls d` by `walLentRes_tt_key`/`_tt_lent` while the key/token is in hand, then
  `walLentRes_tt _ (tornIn_off …)` at the new `s'`/`Ls'`. Layout-only steps (`TailAccW`, `TailSyncIdle`,
  `PurgeAuLemmas`): `walLentRes_tt _ (tornIn_lay (lay' := …) hl rfl rfl rfl)` (give `lay'`, or it unifies with `lay`).
- New hypotheses (internal): `walLentRes_pendStopZ (htt : ¬ tt dir)`; `walInvBody_pendStop`/`walInv_pendStop
  (hC : C.Ok)` (its `htt` from `WalAbsD.not_tailTorn`, a **scaffold** marked in `ZteWalTail.lean`, which §15.4's
  `TailMetaRT` replaces); `walTailsRes_cutPE (hnt : ¬ tornIn C Mr s Ls dir)` (from `HW.not_tornIn hC`, a
  **scaffold**: `syncLayP` changes `old`, so a torn pending tail's partial `ZeroToEnd` sync needs its own argument
  at §15.5); `walTailsRes_register` passes `not_tornIn_of_zeros`; `walLentRes_relend`/`_unregLent` give
  `TornReg.upd` their side conditions.

Next, in order: (1) §15.4 `TailMetaRT` (`RepairTailDefs`), `specWalTail`'s pre, the discharge at `WAL__ReadAll:806`,
and `ZteWalTail`'s `htt` from it (removing the `hC` scaffold there). (2) `decStep_of_append` and VSE's torn branch
(§16 (c)); the `walTailsRes_cutPE` scaffold with the other §15.5 replacements.

## 19. W1T-13 (2026-11-30): §15.4 `TailMetaRT` done, `ZteWalTail`'s scaffold gone; the `cutPE` scaffold designed

**START HERE.** Branch `w1-typebytes/2026-11-30`, one commit (see STATUS's entry); full build
`20261130-172555-2571206` green.

Done (§15.4, as approved; forms decided):
- `TailMetaRT c o0 m bs := TailMetaR m bs ∧ ¬ TornAt walCodec (bs.map (·.1)) o0 c` is in `HandlePend.lean`
  (beside `TailMetaR`, which the spec already imports), not `RepairTailDefs` (the spec would need a new import).
- `ZeroToEnd.specWalTail` (internal: its only user is `WAL.ReadAll`'s proof through `Link`; not exported).
  Before: `walTailP … o0 sz [] k true TailMetaR`. After: `walTailP … o0 sz [] k true (TailMetaRT (tailCrc Mr H md
  cuts) o0)` (and the docstring sentence). Nothing else in the spec changed.
- Discharge at `WAL__ReadAll` (the EOF branch, before `ZeroToEnd`): the weak `walReadFiles_running_end` gives
  `Zt`; `Zt = []` because every record the loop read has a non-zero type (`foldlM_raStep_typ_ne` on
  `RdLoopP.fold` for `accA`, `pendT` for `accP`), and the new clause of `walReadFiles_running_end`
  (`Y = [] → ∀ g, lay.segs.getLast? = some g → ¬ TornAt C (segImg g) lay.wr c`, from the new
  `Z = walDecodeFrom …` clause of `walDecodeFiles_running_end` and `walDecodeFrom_pend`) gives `¬ TornAt`.
  `walTailP_ofRead` is generic in `tm` now. The `_strong` use beside it stays (§15.5).
- `ZteWalTail`: `walInvBody_pendStop`/`walInv_pendStop` take `hnt : ¬ TornAt C (bs.map (·.1)) wr c` instead
  of `hC`; `¬ tornIn` from it by `tornAt_of_tailLast` (new; `TailLast` + `TailTorn` give `TornAt` on the handle's
  bytes at `wr`). New pure lemmas in `TailTorn.lean`: `walDecodeFrom_congr_ge`, `tornAt_congr`, `raStep_typ0`,
  `foldlM_raStep_typ_ne`.

### 19.1 The `walTailsRes_cutPE` scaffold (`hnt : ¬ tornIn C Mr s Ls dir`): its argument

`walTailsRes_cutPE` is used once, by `walInvBody_syncPE` (`TailSyncPendE.lean`), whose callers are
`wp_tailFsyncPE` with `p = false` (`FdatasyncLentE`: `Close` of a failed `ReadAll`'s tail, `walTailPE`'s token
is of kind `false`) and with `p = true` (`RepairFsync`: `Repair`'s fsync, pending token).

- **`p = false`**: no premise needed. The kind-`false` token gives `dir ∉ Tc` (`TornReg`), which is
  `walLentRes_tt_lent` (already in `Inv.lean`): retarget to `fun d => d ≠ dir ∧ tornIn …` with the token
  in hand, as `TailAcc`/`Append` do.
- **`p = true`** (Repair): `dir ∈ Tc` is possible (a torn incarnation is registered pending), and the step
  changes the layout to `syncLay_anyE`'s (`syncLayP` changes `old` to the synced tail's values). What is
  needed is `tornIn` preserved: `TailTorn d lay → TailTorn d lay'`. With `syncPE`'s commit premise as today
  (the strong `PendStop` on `g0`'s values at `wr`) the new layout is never torn, so a torn `dir` could not
  stay in `Tc` (fragments are persistent): the premise must be §15.5's `PendStopW` (Repair's truncate keeps the
  `Type`-0 record, `TailMetaRWP` weakened), and then `TornAt lay.old z0 c → TornAt lay'.old z0 c` follows from
  `lay'.old`'s values from `wr` being `lay.old`'s (`RepairTruncate` already replaced `old` by the truncated
  image, `tornOk_repair`) by `tornAt_congr`. So the `p = true` half is part of §15.5's Repair torn branch,
  not a separate design step: no change beyond §15.
- **Interim (internal, NOT applied: the session hit its context stop):** `hnt` becomes `p = true → ¬ tornIn
  C Mr s Ls dir`; the `p = false` case uses `walLentRes_tt_lent`, so the scaffold (`HW.not_tornIn`) remains only
  on Repair's path. Script, unchecked: `python3 /shared/tmp/w1type/cutpe.py` (edits `TailSyncPendE.lean`);
  then `etc/lean-check.py -a` on that file.

Next, in order: (1) §15.5's Repair torn branch (`decStep_of_append` → `walDecodeFrom_take_stop` →
`tornOk_repair`; `TailMetaRP`/`RWP`/`E` to `PendStopW`), which also removes the `p = true` scaffold above;
(2) VSE's torn branch and its insertion into `Tc` (§16 (c)); (3) the remaining §15.5 replacements, `Link`,
then `tailStop := PendStopW`.

## 20. W1T-14 (2026-11-30): lean merged; `cutpe.py` and the Repair torn branch not started (context stop)

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = the merge of lean `efa21ff170` (Perennial pin unchanged,
d76fe0fd5). Merge clean; `notes/status-history.md` rebuilt as lean's text whole plus this branch's 11 extra `- `
lines (STATUS keeps W1T-4..W1T-14's ten newest; lean's ten STATUS entries are among those lines). `gen-link --walfs`,
`copy-part --check`, `gen-init --check`: no differences. Full build `20261130-202129-2620055` green;
`etc/tier-check.py --check` ok; `etc/tcb-report.py --check` (355 axioms, 0 sorries, 86 opaques) and the collections `wal-fsext`/`wal-safe`/`wal-tester` (12/18/11 axioms, 0 sorries) match their baselines. Lean text unchanged since `3fb308c248`.

Not applied (the session hit its context stop after the merge build), both unchecked, both in `/shared/tmp/w1type/`:
- `cutpe.py`: §19.1's interim (`hnt : p = true → ¬ tornIn …`; `p = false` from `walLentRes_tt_lent`). Apply, then
  `etc/lean-check.py -a` on `TailSyncPendE.lean`.
- `pure.lean`: draft of the Repair torn branch's pure part, to append to `TailTorn.lean` (after `tornAt_congr`):
  `decStep_accept_len` (an accepted frame's length is the header's `8 + rb + pad`), `decStep_of_append` (proved in
  `decStep_append`'s style from `decStep_accept_len`, replacing the timed-out §16 attempt), `walDecodeFrom_off_ge`,
  `walDecodeFrom_take_stop` (records unchanged on `img.take t` for `t` at or past the reader's end offset).
  Notes for `tornOk_repair`: Go's `Repair` loop does not check `Type`, so in the torn case it reads past the
  `Type`-0 record and truncates at the decoder's final `lastOffset`, which is the end offset of `walDecodeFrom`
  from 0 (and so from `z0`): `walDecodeFrom_take_stop` with `t` equal to that offset keeps the `Type`-0 record, so
  `TornAt` (and `tornIn`) survives the truncate. `RepairAt`, the Repair loop's invariant, must then cover records
  past `rs` (today the scaffold at `Repair.lean:310`, `habs.not_tailTorn`, closes that case).

Next, in order: (1) apply `cutpe.py`, check; (2) `pure.lean`, check, commit; (3) §19's list: `tornOk_repair`,
`RepairAt` past `rs`, `TailMetaRP`/`RWP`/`E` → `PendStopW` (these are defs in `Proof/` that `Spec/.../RepairCallees.lean`
names: the spec text does not change but its meaning does, as §15.5 planned; confirm with the coordinator that this is
inside the approved §15); then VSE's torn branch (§16 (c)).

## 21. W1T-15 (2026-11-30): `cutpe.py` and `pure.lean` committed; the `TailMeta*` → `PendStopW` switch needs a decision

**START HERE.** Branch `w1-typebytes/2026-11-30`. Two commits on W1T-14's head:
- `walTailsRes_cutPE`'s `hnt` is now `p = true → ¬ tornIn …` (§19.1's interim, `cutpe.py` as drafted): the
  `p = false` case retargets `tt` by `walLentRes_tt_lent` (the kind-`false` token gives `dir ∉ Tc`), the scaffold
  (`HW.not_tornIn`) stays only on Repair's path. `-a` 0 errors; its only user is `walInvBody_syncPE` (same file).
- `TailTorn.lean`: W1T-14's `pure.lean` after `tornAt_congr` (`decStep_accept_len`, `decStep_of_append`,
  `walDecodeFrom_off_ge`, `walDecodeFrom_take_stop`). One fix: `walDecodeFrom_take_stop`'s case split is a
  `cases hs : decStep …` (the draft's `split` left `ht` unreduced). `-a` 0 errors.
Full build `20261130-211503-2710843` green; `etc/tier-check.py --check` ok; `etc/tcb-report.py --check` (355 axioms, 0 sorries, 86 opaques) and wal-fsext/wal-safe/wal-tester (12/18/11 axioms, 0 sorries) unchanged.

### 21.1 Why §19's step (3) did not start: the switch's consumer side, while `tailStop` is still `PendStop`

The decision (etcd-grove-03): `TailMetaRP`/`TailMetaRWP`/`TailMetaE` say `PendStopW` instead of `PendStop`. Producers
are easy (`walRepairFile` and `ZteWalTail`'s error arm have the strong form: `.toW`; `RepairTruncate` needs a
`PendStopW` congruence beside `pendStop_congr`, from `walDecodeFrom_congr_ge`). The consumer is the problem:
`TailMetaE`'s stop reaches `walInvBody_syncPE`'s commit premise (`FdatasyncLentE.lean:88`, `RepairFsync`), which
feeds `walAbsD_syncP` (`TailSyncLayP.lean:79`, and `syncLay_anyE`), which builds the synced layout's **`tailStop`,
still the strong `PendStop`**. So `syncPE` must turn `PendStopW` back into `PendStop` (`PendStopW.strong` needs
`¬ TornAt C (g0.bs.map (·.1)) lay.wr c`), and the only source is the invariant's scaffold (`HW.not_tornIn`:
`¬ tornIn dir`), which needs `TornAt` on the handle's values at `wr` → `TailTorn d lay`. That is
`tornAt_of_tailLast`'s converse; it exists for an exact tail (`TailLast`, `drop_vals_of_tailLast`), but
`syncPE`'s tail may be in a resize window (`TailZeros lay ∨ TailPend lay`, no `TailLast`), where the handle's
values past `wr` are not `old`'s. Options:
- **(a) reorder (recommended):** do §19's step (3) `tailStop := PendStopW` before the `TailMeta*` switch, or with
  it: `walAbsD_syncP`/`syncLay_anyE` then take `PendStopW` and nothing converts back; the `p = true` scaffold
  goes with §19.1's `tornIn` preservation (`tornAt_congr` on `syncLayP`'s `old` from `wr`).
- (b) prove the converse in a window from `TailPend` (`old`'s values from `wr` are `valAt … 0` of
  `segBytesX g0`'s candidates): unclear that `valAt … 0` is `g0.bs`'s value; a lemma of its own, then a scaffold
  use that (a) removes anyway.
- (c) `TailMetaE := … ∧ PendStopW … ∧ ¬ TornAt …`: the producers have `¬ TornAt` (ZeroToEnd's from `TailMetaRT`,
  Repair's from its scaffold); a second meaning change, undone by (a) later.
Not started either: `RepairAt` past `rs` and `tornOk_repair`. Note for them: Go's `Repair` truncates at the
decoder's last offset, past the `Type`-0 record, so its `PendStopW` on `take tg` needs `RestEnc` there, which only
the invariant's `tailStop := PendStopW` (with its `RestEnc`) can give: one more reason for (a) first.

## 22. W1T-16 (2026-11-30): option (a)'s plan, `tailStop := PendStopW` with the scaffold removal (decided by etcd-grove-03)

Superseded as the starting point by §23 (W1T-17). Branch `w1-typebytes/2026-11-30`. Option (a) of §21.1 (decided by etcd-grove-03, 2026-11-30): one
change, kept as a WIP patch (`/shared/tmp/w1type/w1t16-wip.patch`, against the branch head) until the full build is
green. The status of each step is in §22.2.

### 22.1 The plan, in dependency order (files under `Proof/.../storage/wal/`)

1. **`Abs.lean`**: `WalAbsD.tailStop : … → PendStopW …`; `CrashTo`'s last clause `PendStopW` (internal: no axiom
   names `CrashTo`); `pendStopW_congr` beside `pendStop_congr` (the same proof plus `RestEnc` through
   `walDecodeFrom_congr_ge`, which has to move down from `TailTorn` or be re-proved in `Abs`).
2. **`TailTorn.lean`**: delete `WalAbsD.not_tailTorn` and `pendStop_not_tornAt`'s use by it; keep `PendStopW.strong`.
3. **Pass-throughs** (no proof change expected): `OpenUnl`, `RzStepPure`, `TailStepPure`, `TailSyncIdle`, `PurgePure`,
   `PurgeFull`, `SaveAbs`. **New-layout producers**: `CreateLay` (vacuous: `z0 = 0`), `CutLay` (fresh segment: `.toW`
   of today's proof), `TailSyncWin` (`.toW` unless its proof reads the old `tailStop`).
4. **Readers** (the weak form was already used through `.toT`): `ReadAllFiles:133`, `ReadAllEnd:334`, `FilesAtRun:158`,
   `RepairDecode:299` → `PendStopW.toT`.
5. **The crash** (`TailCrashRep`): `pendStopW_transfer` (new, pure, ~150 lines): from `old`'s `PendStopW`, an image
   that agrees with `old` on every frame its reader accepts gets `PendStopW` (the reader's records on the image are a
   prefix of those on `old`, so a type-0 head and `RestEnc` carry over); `:278` (the induction's own recursion) and
   `:572`. `CrashStart:121`: passes the weak form to the post-crash layout's `tailStop`.
6. **`HandlePend`**: `TailMetaE` → `PendStopW`; `pendStop_of_vals` gets a `PendStopW` twin (or is generalized):
   `RestEnc` on `bs.take o0 ++ ys` from `ys`' values being `bs`'s or zero needs `walDecodeFrom`'s congruence on a
   zero suffix (`walDecodeFrom_zeros_recs`). **`RepairTailDefs`**: `TailMetaRP`/`TailMetaRWP` → `PendStopW`.
7. **`ZteWalTail`**: `pendStop_of_tailLast` → `PendStopW` (via `pendStopW_congr`); its success arm strengthens by
   `PendStopW.strong` with `TailMetaRT`'s `¬ TornAt` (as `walInvBody_pendStop` does today); its error arm gives
   `TailMetaE` the weak form directly.
8. **`TailSyncLayP`** (5 lemmas, `hpv : PendStop` → `PendStopW`), `walAbsD_syncP`/`syncLay_anyE`: the synced layout's
   `tailStop` is `hpv` transported (`pendStopW_congr`). **`TailSyncPendE`**: `walTailsRes_cutPE`'s `p = true` premise
   replaced by `tornIn` preservation (`TailTorn d lay → TailTorn d lay'` from `tornAt_congr`: `syncLayP`'s `old`
   agrees with `lay.old` from `wr`); `FdatasyncLentE`, `RepairFsync`, `TailCrashPend` follow. `Inv.lean`'s
   `WalsOk.not_tornIn` deleted.
9. **Repair torn branch** (`Repair.lean:310`, `RepairDecode`, `RepairReg`): `RepairAt` past `rs` (records after the
   `Type`-0 head: the loop does not check `Type`); `RepairTruncate`: `PendStopW` on `take tg` from
   `walDecodeFrom_take_stop` + the layout's `RestEnc`; `tornOk_repair` (the truncate keeps `TornAt`).
10. **ReadAll's users** (§15.5 rows 1-2): `walReadFiles_running_strong` (`ReadAllFiles:192`) and `_end_strong`
   (`ReadAllEnd:407`) deleted; `ReadAllLoop`, `ReadAllPure`, `ReadAllSegment`, `ReadAllWFPure`, `ReadAllLoopP`,
   `WAL__ReadAll` carry `Y`/`Z` and close `Y ≠ []` by `readAllFoldP_typ0`; `UnsavedDefs`/`Unsaved` by its `Type`-0
   arm's error.
11. **VSE** (§15.5 rows 3, 7; the riskiest): `readFiles_typ`/`readFiles_typ'` deleted; `VseAttemptPure`,
   `VseAttemptLemmas`, `VsePure`: a step lemma for a type-0 record, the records past it decoded by `RestEnc` +
   `U.Ok Mr`, `hR0z` dropped; `validSnapshotEntriesPinned`: the case on `TailTorn` at the commit, insertion into `Tc`
   (`walTornAuth_insert`), post `walTornI dir ic ∗ ∃ L, walSnapsAt ps L`.
12. **Specs** (§15.2 text, ledger a0a7734e4e): `ValidSnapshotEntries`, `validSnapshotEntries`, `WAL.ReadAll`; their
   proofs; `Link.lean` (`etc/gen-link.py --walfs`); outside the package: `Proof/k8s_io/.../store__GetList.lean`
   mentions `hR0z` (check), WalTester's `restartRead`/`RestartAu` (stage 4: VSE's split post).
13. Full build, `tier-check`, `tcb-report --check` + `wal-fsext`/`wal-safe`/`wal-tester`.

### 22.2 Status (W1T-16's context stop; nothing committed but this section and STATUS)

WIP patch: `/shared/tmp/w1type/w1t16-wip.patch` (`git apply` on the branch head; it holds every Lean edit below).
Checked = `etc/lean-check.py -a --fast` 0 errors (not yet `lake build`).

| step | file | status |
|---|---|---|
| 1 | `Abs.lean` | **checked**: `tailStop`, `CrashTo`'s last clause → `PendStopW`; `walDecodeFrom_congr_ge` moved here from `TailTorn`; new `pendStopW_congr` |
| 2 | `TailTorn.lean` | **checked**: `WalAbsD.not_tailTorn` deleted (`pendStop_not_tornAt` kept) |
| 2 | `Inv.lean` | **checked**: `WalsOk.not_tornIn` deleted (its one user, `TailSyncPendE:226`, is step 8) |
| 3 | `PurgePure`, `PurgeFull` | **checked**, unchanged |
| 3 | `OpenUnl`, `RzStepPure`, `TailStepPure`, `TailSyncIdle`, `SaveAbs`, `CreateLay`, `CutLay`, `TailSyncWin` | not checked: the check of these (through `lake setup-file`) first failed in `CutSynced.lean:180` (a `CrashTo` producer: `pendStop_nil` → `(pendStop_nil …).toW`, edited, not rechecked); stopped at the context stop |
| 3 | `CutSynced.lean` | edited (`:180` `.toW`), not checked; other `CrashTo` producers (`TailCrashPend`, `BootStart0`, `Cut`, `CleanupMoved`, `TailSyncPure`) may need the same |
| 4 | `ReadAllFiles:133`, `ReadAllEnd:334`, `FilesAtRun:158`, `RepairDecode:299` | comments only (`.toT` now resolves to `PendStopW.toT`); not checked |
| 5 | `TailCrashRep.lean` | edited, not checked: `restEnc_transfer` (new); `pendStop_transfer` → `pendStopW_transfer` (premises `StopAt` + `RestEnc`, post `PendStopW`); `:572` passes `RestEnc`. `CrashStart:121` not touched (expected pass-through) |
| 6 | `HandlePend.lean`, `RepairTailDefs.lean` | edited, not checked: `TailMetaE`, `TailMetaRP`, `TailMetaRWP` → `PendStopW`; `pendStop_of_vals` → `pendStopW_of_vals` |
| 8 | `TailSyncLayP.lean` | edited, not checked: the five `hpv` → `PendStopW`, `:171` `pendStopW_congr` |
| 7, 8-12 | `ZteWalTail` (`:81` `pendStop_of_tailLast` → `PendStopW`, `:423` `pendStopW_of_vals`), `FdatasyncLentE:88`, `TailSyncPendE:212,226`, `TailCrashPend`, `RepairFsync`, `RepairReg`, `Repair:310`, `RepairDecode:252`, every ReadAll/VSE/`Unsaved` user of the `_strong` scaffolds, the specs | **not started**; broken by steps 1-2 (`not_tailTorn` gone: `ReadAllFiles:204`, `ReadAllEnd` `_end_strong`, `Repair:310`) |

Next: finish step 3/5's checks, then 7 → 8 (`tornIn` preservation in `walTailsRes_cutPE` for `p = true`) → 9 (Repair) →
10 → 11 (VSE) → 12. The `_strong` scaffolds (`ReadAllFiles:192`, `ReadAllEnd:407`, `readFiles_typ(')`) no longer
compile once `not_tailTorn` is gone: their users are steps 10-11, so the tree does not build until step 11 is done.

## 23. W1T-17 (2026-11-30): steps 3-7 checked; step 8 stopped at `walTailsRes_cutPE`'s `p = true` premise

**START HERE.** Branch `w1-typebytes/2026-11-30` (Lean as of `4e4aa62e20`). Every Lean edit of option (a) so far is
uncommitted, in `/shared/tmp/w1type/w1t17-wip.patch` (`git apply` on the branch head; it supersedes W1T-16's
`w1t16-wip.patch`, which it contains). The tree does not build until steps 8-11 are done. Machine: `LAKE_OPTS=
--packages=/shared/tmp/manifest-d76f.json` for `etc/lean-check.py` (it takes no `--packages` flag).

### 23.1 Status per file (checked = `etc/lean-check.py -a --fast`, 0 errors; no `lake build` yet)

| step | file | status |
|---|---|---|
| 1-2 | `Abs`, `TailTorn`, `Inv` | checked (W1T-16) |
| 3 | `PurgePure`, `PurgeFull`, `SaveAbs`, `OpenUnl`, `RzStepPure`, `TailStepPure`, `TailSyncIdle`, `CreateLay`, `BootStart0`, `Cut` | checked, unchanged |
| 3 | `CutSynced` (`:180`), `CutLay` (`:209`), `TailSyncWin` (`:168`) | checked: `(pendStop_nil …).toW` |
| 3 | `TailCrash` (`:580`), `TailCrashW` (`:392`) | checked: `PendStop.toW ⟨es, …⟩` (the `CrashTo` last clause) |
| 3/5 | `TailCrashPend` (`:117`, `:122`), `TailCrashRep` (`:527`; W1T-16's `restEnc_transfer`/`pendStopW_transfer`), `CrashStart` | checked |
| 4 | `ReadAllFiles:133`, `ReadAllEnd:334`, `FilesAtRun:158`, `RepairDecode:299` | comments only; the files themselves are steps 9-10 (they still use `not_tailTorn`) |
| 6 | `HandlePend`, `RepairTailDefs` | checked |
| 7 | `ZteWalTail` | checked: `pendStop_of_tailLast` → `PendStopW` (`PendStop.toW` on the F-Z arm, `pendStopW_congr`); `walInvBody_pendStop`/`walInv_pendStop`'s post weakened to `PendStopW` (internal; its one user is the error arm, `pendStopW_of_vals`), so no strengthening by `PendStopW.strong` is needed |
| 8 | `TailSyncLayP` | checked (W1T-16's edits) |
| 8 | `FdatasyncLentE:88` (`hpv` → `PendStopW`), `TailSyncPendE:212` (`walInvBody_syncPE`'s premise → `PendStopW`) | edited, not checkable: `TailSyncPendE` imports `ReadAllFiles` (step 10), and `:226` still calls the deleted `WalsOk.not_tornIn` (§23.2) |
| not checked | `CleanupMoved`, `TailSyncPure` (named as `CrashTo` producers; not reached before the stop) | unknown |
| 9-12 | `Repair*`, ReadAll/VSE/`Unsaved` users, specs | not started |

### 23.2 The stop: §22.1 step 8's preservation premise (needs a decision)

`walTailsRes_cutPE` (`TailSyncPendE:99`) takes `hnt : p = true → ¬ tornIn C Mr s Ls dir`, discharged at `:226` by the
deleted `WalsOk.not_tornIn`. The plan replaces it by preservation, `TailTorn C Mr d lay → TailTorn C Mr d lay'`, for the
new layout `lay'` (`walTailsRes` needs `walLentRes T Ls' (tornIn s Ls')`; `walLentRes_tt` is monotone in `tt`, so
from `tornIn s Ls` the only missing case is `dir` itself). In `walTailsRes_cutPE` that is easy: add to the
continuation's premise `p = true → TailTorn C Mr d lay → TailTorn C Mr d lay'` and convert through
`fun d => tornIn s Ls d ∧ (d = dir → TailTorn C Mr d₀ lay')` (for `p = false` the token's `walLentRes_tt_lent` as now).
The gap is one level up: `walInvBody_syncPE` must prove it for `syncLay_anyE`'s layout, and
- F-Z arm: `tailZeros_not_tailTorn` (no torn source layout), fine;
- `TailPend` arm (`syncLayP`: `z0` and `cuts` kept, `old` = `old.take wr ++ (g0.bs.drop wr).map fst`): `TornAt` at
  `wr` carries over by `tornAt_congr` only if the handle's values from `wr` on are `old`'s (or at least still torn).
  `walInvBody_syncPE` knows only `PendStopW` of the handle's bytes; for the kind-`false` token (`ZeroToEnd` partway)
  the length word at `wr` may be zeroed, so the claim is false there, which is why it is `p = true` only.
  For `p = true` (Repair, `RepairFsync:80` → `wp_tailFsyncPE`, `FdatasyncLentE:42`, generic in `p`) the fact must
  come from Repair's truncate (`TailMetaRWP`, step 9: "the truncate keeps `TornAt`").

Options: (A) a premise of `wp_tailFsyncPE` for `p = true` relating the handle's `TornAt` at `wr` to the layout's: not
expressible there without the layout, so it would need the registry; (B) carry Repair's fact in the token:
for `p = true`, `LentOk`/`TornReg` records whether `dir` is torn, and `walInvBody_syncPE` gets the handle's `TornAt`
from `TailMetaRWP` (Repair's `PendStopW` on `bs.take tg` plus `walDecodeFrom_take_stop`) by a new conjunct of
`TailMetaE` for `p = true` (`TornAt (bs.map fst) wr c` when torn); (C) design step 9 first (Repair's torn branch) and
state step 8's premise in whatever form `tornOk_repair` naturally gives. The coordinator decides; recommended: (C), the cheapest
to try, since step 9 has to produce the fact anyway.

### 23.3 Next

1. Decide §23.2; then `walTailsRes_cutPE` (continuation premise), `walInvBody_syncPE`, `syncLay_anyE` (a conjunct
   `TailTorn d lay → … → TailTorn d L`), `FdatasyncLentE`, `RepairFsync`.
2. Check `CleanupMoved`, `TailSyncPure`.
3. Steps 9 → 12 of §22.1, then the full build and the checks of step 13.

## 24. W1T-18 (2026-11-30): option (C) analysed; STOPPED: §22.1 step 9 as planned is false in the model

**START HERE.** Branch `w1-typebytes/2026-11-30`, head `373c5ac52c` + this section. No Lean edit this session: the WIP
is unchanged, `/shared/tmp/w1type/w1t18-wip.patch` (= `w1t17-wip.patch`; `git apply` on the head). The tree does not build.

### 24.1 Status per file (as §23.1, plus)

`CleanupMoved`, `TailSyncPure`: checked (`lean-check -a --fast`, 0 errors, unchanged). Everything else as §23.1.

### 24.2 The stop: `Repair` may truncate inside the torn region, not only at the reader's end

§22.1 step 9 (and §21.1's note) plan `Repair`'s truncate at the reader's end `E = (walDecodeFrom C true bs fe ce).off`
(`fe`/`ce` the end of `RepairFile`'s frames and the chain's CRC there), via `walDecodeFrom_take_stop`. Not derivable:
`wp_Decode` allows a failed `proto.Unmarshal` (`GoFail`/`RecFail`) wherever the frame's data is no record's encoding
(`UFail C u := ∀ r, u ≠ C.encRec r`, `WalEncDecoder.lean:313`), even where the model's `decStep` accepts
(`C.decRec` is only a left inverse of `encRec`). Past a `Type`-0 head that is a live case (a frame whose `Type` byte
came back 0 need not be a canonical encoding), and `errUeAns_end` lets `errors.Is(err, io.ErrUnexpectedEOF)` answer
`true` on it. So `Repair` may truncate at any point `o'` of the reader's path from `fe` past the head (a stop,
`goDecode`'s `.stop`, still happens only at `E`: `decRecStep` stops iff `decStep` does there; a bad CRC record answers
`false`). Not a soundness finding: the truncate is still safe, only the plan's lemma is wrong.

Fix (pure, internal; no spec text): (1) `RepairAt C bs rs off c := (today's prefix form) ∨ (RepairTorn C bs rs ∧
RepPath C bs fe ce off c)`, `RepPath` the reader's path (refl; `decStep … = .accept r len c1 → RepPath (o+len) c1 …`);
`repairAt_ok` loses its `RepairTorn` exit (the nil case enters the path); `repairAt_stop` gives `off = E`;
`repairAt_fail` gives `off = fe ∨ (RepairTorn ∧ RepPath … off c ∧ fe < off)`. (2) `repair_decNorm`'s `errUeAns … (off =
fe)` → that disjunction; `repair_register`/`TailMetaRP` take `tg` on it. (3) a lemma `walDecodeFrom_take_path`: on
`img.take o'` (`o'` on the path from `o`), the reader from `o` reads the path's records, then stops at `o'` (eof): a
prefix of `img`'s records; from it `PendStopW` on `take tg` (the head is kept, `StopAt`; `RestEnc` of a prefix) and
`TornAt` kept (needs `decStep_take`: an accept whose frame ends by `t` is an accept on `take t`). `walDecodeFrom_take_stop`
stays (the `E` case).

### 24.3 Step 8 under option (C): the natural form needs the invariant (a decision)

What `Repair` can produce (with 24.2) is a fact about its handle's bytes against the image it registered: `TornAt C
gL.bs wr c → TornAt C (gL.bs.take tg) wr c`. `walInvBody_syncPE` needs `TailTorn C Mr d lay → TornAt C (g0.bs.map (·.1))
wr c` for the invariant's `lay` at the fsync, and nothing `wp_tailFsyncPE`'s caller holds names `lay.old` (`tailVar`
pins `H, md, cuts, wr, ino`; `walPendTok`'s `k` only `old`'s length). So the fact reaches `syncPE` only through the
invariant: for a kind-`true` token, a clause tying the handle's bytes to `lay.old` (e.g. `g0.bs.map (·.1) = lay.old.take
|g0.bs|` with `tg` on the path, kept by `wp_Trunc` and by nothing else, since Repair writes nothing in the window), or
§23.2's (B) (a `torn` bit in the token, `TailMetaE` for `p = true` gaining `torn → TornAt (bs.map (·.1)) wr c`). Both are
internal (invariant and internal specs `TailMetaE`/`wp_tailFsyncPE`/`wp_Trunc`; no exported spec text), but they are
(B), not (C). Recommended: the invariant clause (first form): `walInvBody_syncPE` then proves `TornAt` on `g0` from
`lay.old`'s by `walDecodeFrom_take_path`, and `TailMetaE` stays as it is.

### 24.4 Next

1. The coordinator decides 24.2's fix (recommended as written) and 24.3's form.
2. Then 24.2 (1)-(3) in `RepairDecode`/`RepairLoop`/`RepairReg`/`RepairTailDefs`/`Repair`, the chosen step-8 form, then
   §22.1 steps 10-13.

## 25. W1T-19 (2026-11-30): §24.2 implemented in the Repair files (decided by etcd-grove-03); step 8 not started

**START HERE.** Branch `w1-typebytes/2026-11-30`, head `78732480b7` + this section and STATUS. Every Lean edit since
W1T-16 is uncommitted, in `/shared/tmp/w1type/w1t19-wip.patch` (`git apply` on the head; it contains W1T-18's
`w1t18-wip.patch`). The tree does not build until steps 10-11 are done. Machine: `LAKE_OPTS=--packages=/shared/tmp/manifest-d76f.json`
for `etc/lean-check.py` (no `--packages` flag of its own).

Decisions (etcd-grove-03, 2026-11-30): §24.2 as written; §24.3's recommended form (an invariant clause for kind-`true`
tokens: the handle's bytes are `lay.old` truncated at a path point, kept by `wp_Trunc` alone). Both internal.

### 25.1 Status per file (checked = `etc/lean-check.py -a --fast`, 0 errors; no `lake build` yet)

| file | status |
|---|---|
| `TailTorn` | checked: `RepPath` (inductive, front step; `snoc`, `le`), `decStep_end_ne`, `walDecodeFrom_take_path` (the prefix's records are a prefix of the image's), `StopAt.take`, `PendStopW.take_path` |
| `ReadAllFiles` | checked over a **TEMP `sorry`** in the scaffold `walReadFiles_running_strong` (`-- W1T-19 TEMP`), there only so that its importers elaborate; step 10 deletes the scaffold. Never commit it |
| `RepairDecode` | checked: `RepairAt C bs rs off c` = prefix form ∨ (`RepairTorn` ∧ `RepPath` from the frames' end); `RepairEnd` (off = frames' end ∨ torn path); `repairAt_ok` (no torn exit), `repairAt_stop`/`repairAt_fail` → `RepairEnd`; `RepairEnd.path`/`.le`/`.nz`, `RepPath.nz`; `walRepairFile`'s `PendStop` conjunct → `∀ tg c', RepPath … tg c' → PendStopW … (take tg) wr c` (from the layout's `PendStopW`, `RestEnc` now kept) |
| `RepairLoop` | checked: `repair_decNorm`'s `errUeAns … (RepairEnd F.bs rs off c)` |
| `RepairReg` | checked: `repair_register` takes `tg ctg (htg : RepairEnd …)`, post `wr ≤ tg ∧ TailMetaRP … wr tg …` |
| `RepairTailDefs` | unchanged (already generic in `tg`) |
| `Repair` | checked: the loop's `hnext` without `not_tailTorn`; the truncate at `off` (`RepairEnd`), `hle` from `RepairEnd.le` |
| `RepairPre`, `RzRep`, `FilesAt`, `ReadAllPrefixDecode` (importers of `RepairDecode`) | not checked (use only `repairAt_next`/`walRepairFile`'s other conjuncts as far as grep shows) |
| everything else | as §23.1/§24.1 |

Forms decided (internal): `repairAt_stop` gives `RepairEnd`, not "off = the reader's end" (§24.2 said `off = E`; nothing
needs `E`: the truncate's target only has to be a path point); the path invariant is one `RepPath` from the frames' end at
the chain's CRC (not from `wr`); `PendStopW` on the truncated image is derived per path point inside `walRepairFile`.

### 25.2 Next

1. §24.3 (step 8): the clause on kind-`true` lent tails. Where: `LentOk`'s kind-`true` arm (`Inv.lean:958`) or the tail's
   `tailG … (F !! g.ino)` record in `walTailsRes` (`Inv.lean:1820`); it must name the handle's bytes, so first find where the
   invariant relates `F !! g.ino` to the file's `osBytes` (the fsync's `syncLayP` reads `g0.bs`). Then `wp_Trunc` keeps it
   (`PendStopW.take_path` / `walDecodeFrom_take_path` give `TornAt` on `take tg`: the path's first step is the torn head,
   `decStep_of_append`, then `tornAt_of_pend`); `walTailsRes_cutPE`'s `p = true` premise → the continuation's
   `TailTorn d lay → TailTorn d lay'` (§23.2), `walInvBody_syncPE`, `TailSyncPendE`, `FdatasyncLentE`, `RepairFsync`.
2. §22.1 steps 10-13 (the TEMP `sorry` goes with step 10).

## 26. W1T-20 (2026-11-30): STOPPED before any Lean edit: §24.3's clause ("`wp_Trunc` keeps `TornAt`") is false in the model

**START HERE.** Branch `w1-typebytes/2026-11-30`, head `a52c03cdb3` + this section and STATUS. No Lean edit this
session: the WIP is W1T-19's unchanged, saved again as `/shared/tmp/w1type/w1t20-wip.patch` (= `w1t19-wip.patch`,
`cmp`-identical; `git apply` on the head; it still holds the `-- W1T-19 TEMP` `sorry` in `ReadAllFiles`, never to be
committed). The tree does not build. Per-file status: as §25.1 (nothing moved).

### 26.1 The stop: Repair may truncate at (or before) the torn head, so the dir stops being torn while in `Tc`

§24.3 (approved form) needs, for a kind-`true` token, that the handle's bytes after `Repair`'s truncate to `tg` still
satisfy `TornAt … wr c` (so that `walInvBody_syncPE`'s new layout keeps `TailTorn`, and `TornOk`, `∀ dir ∈ Tc, tornIn …`,
survives the fsync). That holds only when `tg` is past the `Type`-0 head's frame. `RepairEnd` (W1T-19, from
`repairAt_fail`) also admits `tg` = the frames' end `fe` and every point of the path from `fe` up to the head's
start, and these are reachable in the model:

- `TornAt` from `z0 = fe` at the chain's CRC: the reader accepts the pending run `es` (possibly empty), then the head,
  whose bytes are `(C.encRec r).set 1 0#8` (`WalCodec.Ok.dec_typ0`: `decRec` reads them as `{r with typ := 0}`).
- No law says those bytes are some `C.encRec r'`, so `UFail C` of the head's frame is not refutable, and the trusted
  `proto.UnmarshalWalRecord.spec` (`Spec/google_golang_org/protobuf/proto/UnmarshalWalRecord.lean:41-42`) lets
  `Unmarshal` fail on it (`GoFail.here`/`RecFail`); `errUeAns` lets `errors.Is(err, io.ErrUnexpectedEOF)` answer `true`.
- `Repair`'s loop then truncates at the head's start (`repairAt_fail`: `RepairEnd … off`, `off = fe + |frames es|`;
  with `es = []`, `off = fe`, the first disjunct). On `take off` the reader meets only `es`: no `Type`-0 record.
- `dir` can be in `Tc` then: `ValidSnapshotEntries` inserts it (`T = ∅`), and `TornReg` allows `Repair`'s kind-`true`
  registration afterwards. `Tc` leaves only by an incarnation bump (`walTornAuth_bump`), and `walTornI dir i` is
  persistent (VSE's post hands it out, and `ReadAll`'s new §15.2 precondition accepts it in place of the newest-pair
  fact). So after such a `Repair` and its fsync, `TornOk` is false, and a later `ReadAll` given `walTornI dir i` on the
  now-untorn files would have to prove the newest-pair post it was excused from.

Not a soundness finding about Go: real `Unmarshal` (gogo/protobuf-go) accepts the head's `08 00 …` (a `Type` field of
value 0), so real `Repair` reads past it and truncates after it, as §15.1's ledger text assumed ("`Repair` truncates after
it"). It is the model being weaker than Go (D2: `Unmarshal` may fail on any non-encoding), which §24.2 found for points
past the head but which also covers the head itself. §15.3's `tornOk_repair` and §24.3's clause both miss it.

### 26.2 Options (the coordinator decides; each touches what this brief makes a hard stop, except as noted)

- **(A) A codec law: the head's bytes are an encoding.** `WalCodec.Ok` gains `enc_typ0 : ∀ r, TypOk r → … →
  ∃ r', (C.encRec r).set 1 0#8 = C.encRec r'` (with `dec_enc`, `r' = {r with typ := 0}`). Then `UFail` is refuted at the
  head, `Unmarshal` succeeds there, `Repair` cannot truncate before the head's end, and §24.3's clause holds as
  approved (`RepairEnd`'s path points before the head become unreachable: add `RepPath` past the head to `RepairEnd`'s
  torn disjunct). Trusted text (the codec's laws are the instantiated `walCodec`'s obligations; its evidence would need a
  Go example: walpb's `Record` with `Type` non-nullable is always marshalled with its field, `08 00` for 0 — to be
  checked on the pinned walpb, which is protobuf-go v2 since raft v3.7's retarget). Cheapest proof-wise.
- **(B) Repair bumps `dir`'s incarnation when it truncates a torn layout** (ghost only), so `dir` leaves `Tc`
  (`walTornAuth_bump`); needs `Repair`'s spec to release `walDiskAtI dir i` for `i+1` (a spec text change beyond §15.2),
  and its callers (WalTester) to follow.
- **(C) `Repair`'s precondition excludes torn incarnations** (a token VSE's torn branch consumes, or
  `walTornI dir i -∗ False` impossible for a persistent fact: so a token): spec text change (VSE and Repair).
- **(D) Weaken `TornOk` to "torn, or repaired below the head"** and give `ReadAll` a proof on such files: false, since
  `ReadAll` then succeeds and owes the newest-pair post its `walTornI` premise excused (needs a `ReadAll` spec change).

Recommended: (A), if the Go evidence holds (it matches the ledger's claim about real `Repair`); else (B).

### 26.3 Next (after the decision)

Under (A): the law and its example; `RepairEnd`'s torn disjunct strengthened (path past the head: `repairAt_fail` uses
`dec_typ0` + `enc_typ0` to refute `GoFail` at the head); then §25.2 step 1 as written (the kind-`true` clause in
`LentOk`'s `true` arm next to `RepOld`, which already ties the last segment's values from `wr` to `lay.old`: the clause
adds that the segment's length is a path point past the head), then §22.1 steps 10-13.

## 27. W1T-21 (2026-11-30): option (A) (decided by the user): `enc_typ0` is PROVED, no trusted text changes; the head's bytes still need an invariant conjunct

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (the Go test and this section). Lean is uncommitted,
`/shared/tmp/w1type/w1t21-wip.patch` (`git apply` on the head; = W1T-20's WIP + the law + `TornHead`; it still holds the
`-- W1T-19 TEMP` `sorry` in `ReadAllFiles`, never to be committed). The tree does not build (steps 10-11 pending).

### 27.1 Go evidence (`examples/stdlib/walpb/record_typ0_test.go`, `TestRecordTyp0`, passes)

On the pinned fork's walpb (examples/go.mod: `fc5c79be47b2`; `Record` is proto2, `Type *int64`, `Crc *uint32`, `Data
[]byte`) and the protobuf-go examples/go.mod selects: for every record type 1-6, Crc 0 / 7 / `0xfedcba98`, Data nil /
empty / 3 bytes / 300 bytes (72 shapes), `proto.Marshal` starts `08 <typ>`; with byte 1 set to 0, `proto.Unmarshal`
succeeds, gives the same record with Type 0 (Data's presence kept, no unknown fields), and `proto.Marshal` of it gives
the torn bytes back. For the 51 shapes the WAL writes (`recOf`) other than the CRC record without data, the torn bytes
equal the Lean transcription's `recEnc (recOf {r with typ := 0})`. The fact is true for every shape; nothing to stop on.

### 27.2 Where the fact lives: a proved law, no trusted text

`WalCodec.Ok` (`WalEncDecode.lean`) gains

    enc_typ0 : ∀ r, TypOk r → ¬ (r.typ = crcType ∧ r.data = []) →
      (C.encRec r).set 1 0#8 = C.encRec { r with typ := 0#64 }

proved for `walCodec` in `wal/Codec.lean` from the definitions (`recEnc`, `recOf`, the one-byte varints), as `dec_typ0`
is; `WalCodec.Ok` appears in no `Spec/` file. The trusted `proto.UnmarshalWalRecord.spec` is unchanged: its error
branch says `UFail walCodec bs` (`∀ r, bs ≠ walCodec.encRec r`), which `enc_typ0` refutes at a torn head
(`TornHead.not_recFail`). So the trust base claims nothing new: what was "bytes 8-9 tear together" (§26's would-be
trusted fact) is now a theorem about the model's encoder, and the trusted spec already says that `Unmarshal` does not
fail on an encoding. The exception (a CRC record without data: its zeroed bytes `08 00 10 <crc>` are a `RecC` encoding
but no `recOf r'`, since `recOf` gives a Type-0 record `Data`) is accepted by Go too (the test); it needs no law
because no torn head is one: CRC records start a segment, which `Create` and `cut` fsync before the rename (wal.go:182,
1090-1112). The coordinator's approval request (`/shared/tmp/w1type/enc_typ0-request.md`) is therefore an FYI.

### 27.3 The gap §26.3 did not see: the head's bytes are not in the invariant

`repairAt_fail` refutes `GoFail` at the head only if it knows the head's frame is `frame ((C.encRec y).set 1 0#8)`.
`TornAt`, `StopAt` and `PendStopW` say only that the reader *accepts* a Type-0 record there (`decRec`, a left inverse of
`encRec`, also accepts non-canonical bytes). New (in the WIP, `RepairDecode.lean`, checked): `TornHead C bs off := ∃ y,
TypOk y ∧ ¬ (y.typ = crcType ∧ y.data = []) ∧ (C.encRec y).length < 2^56 ∧ frame ((C.encRec y).set 1 0#8) <+: bs.drop
off`, `TornHead.not_recFail`, `TornHead.accept_typ`. Internal plan (no spec text):

1. `PendStopW` gains a fifth conjunct at its `StopAt` point `p`: `∀ r len c', decStep C true img p c' = .accept r len c'
   → TornHead C img p` (~40 `obtain` sites in 14 files; `PendStop.toW` vacuous; `pendStopW_transfer` from frame
   agreement, the prefix form transfers; `PendStopW.take_path`: kept when `tg` is past the head, vacuous otherwise).
   The crash owes it where stage 5 owes `RestEnc` (W1's `W1Bytes`: byte 9 of a Save record's frame read back 0 is
   `frame_set01` with `b9 = 0`; the record is an entry or state record).
2. `RepairEnd`'s torn disjunct: add `TornAt C bs fe c0 → TornAt C (bs.take off) fe c0` (`repairAt_fail`/`_stop`: on the
   path, the pending frames are encodings and the head is `TornHead`, so neither a failure nor a stop happens before the
   head's end; then `walDecodeFrom_take_path`).
3. §25.2 step 1 (the kind-`true` clause in `LentOk` next to `RepOld`), then §22.1 steps 10-13.

## 28. W1T-22 (2026-11-30): §27.3 items 1-2 done (WIP patch); item 3 (step 8) and steps 10-13 not started

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t22-wip.patch` (`git apply` on the head; = W1T-21's WIP + items 1-2; it still holds the
`-- W1T-19 TEMP` `sorry` in `ReadAllFiles`, never to be committed). The tree does not build: `TailSyncPendE:226` (step 8)
and steps 10-11. Decisions (etcd-grove-03, 2026-11-30): §27.3 items 1-3 approved as written, all internal.

### 28.1 What changed (checked = `etc/lean-check.py -a --fast`, 0 errors; no `lake build` yet)

| file | status |
|---|---|
| `Abs` | checked: `TornHead` moved here from `RepairDecode`; new `HeadAt C img off c` (a record accepted at `off` is a `TornHead`), `HeadAt.of_ne`; `PendStopW`'s fifth conjunct `HeadAt` at the stop point; `PendStop.toW` (vacuous), `pendStopW_congr` (the frame lies past `off`) |
| `TailTorn` | checked: `HeadAt.take` (an accept on the prefix is one on the image, and the head's frame, `len` long by `decStep_accept_len`, fits the prefix); `PendStopW.take_path` takes `hhead` |
| `TailCrashRep` | checked: `headAt_transfer` (the image agrees with `old` on the frame's core, `hag`; its padding is zero in `old`, so `hvals` makes it the image's); `pendStopW_transfer` carries `HeadAt` (premise after `RestEnc`); its caller passes the layout's |
| `RepairDecode` | checked: `RepairFile.head : HeadAt bs fe c0`; `RepairEnd` = `(off = fe ∧ ¬ RepairTorn) ∨ (RepairTorn ∧ RepPath fe c0 off c ∧ TornAt (bs.take off) fe c0)` (stronger than §27.3 item 2's implication: torn means the truncated file is torn); `repairFile_tornAt_path`, `repairTorn_not_stop`, `repairEnd_of_path`; `repairAt_stop`/`_fail` refute a stop/failure at a torn frames' end (`TornHead.not_recFail` on `RepairFile.head`); `walRepairFile` threads `HeadAt` from the layout's `PendStopW` |
| `TailCrashPend`, `HandlePend`, `RepairTailDefs`, `ZteWalTail`, `TailSyncLayP`, `CutSynced`, `CutLay`, `TailSyncWin`, `TailCrash`, `TailCrashW`, `CrashStart`, `RepairPre`, `RepairLoop`, `RepairReg`, `Repair`, `RzRep`, `FilesAt`, `ReadAllPrefixDecode`, `FilesAtRun`, `ReadAllFiles` (TEMP sorry), `ReadAllEnd` | checked, no edit needed this session |
| `TailSyncPendE` | fails only at `:226` (`WalsOk.not_tornIn`, deleted in W1T-16): item 3 / step 8. `FdatasyncLentE` waits on it |

Forms decided (internal): `HeadAt` as a named predicate (not an inline `∀`); `RepairEnd`'s torn disjunct states `TornAt` on
the truncated file outright; the head fact enters `Repair` as a `RepairFile` field. Stage 5 owes `HeadAt` at the crash
with `RestEnc` (W1's byte-9 tear: a Save record's frame read back with byte 9 = 0 is `frame ((encRec r).set 1 0)`, an
entry or state record, so not a CRC record without data); today every producer is `PendStop.toW` (vacuous) or the transfer.

### 28.2 Next

1. Item 3 (§25.2 step 1, §24.3's form): the kind-`true` clause in `LentOk` (`Inv.lean`, next to `RepOld`): the handle's
   bytes are `lay.old.take tg` with `tg` a `RepairEnd` point; kept by `wp_Trunc` (Repair writes nothing in the window).
   Then `walTailsRes_cutPE`'s `p = true` premise → the continuation's `TailTorn d lay → TailTorn d lay'` (§23.2),
   `walInvBody_syncPE` (`TornAt` on `g0` from `RepairEnd`'s torn disjunct, `TailTorn`'s `z0 = |stream|`), `TailSyncPendE`,
   `FdatasyncLentE`, `RepairFsync`.
2. §22.1 steps 10-13 (the TEMP `sorry` goes with step 10).

## 29. W1T-23 (2026-11-30): item 3's clause needs a form decision first (no Lean edit; WIP unchanged)

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t23-wip.patch` (identical to `w1t22-wip.patch`; still holds the `-- W1T-19 TEMP` `sorry` in
`ReadAllFiles`, never to be committed). The tree does not build: `TailSyncPendE:226` (step 8) and steps 10-11.
Per-file status is §28.1's, unchanged.

### 29.1 What item 3 needs that its approved form ("a kind-`true` clause in `LentOk`") does not give

1. **The codec.** "`tg` a `RepairEnd` point" (or any form of "`TornAt` at `z0` survives `take tg`") is relative to a codec and
   to the chain CRC `c = chainEnd C 0 (recsOfSegs C Mr d.metadata …)`, so to `C`, `Mr` and `s.wal !! dir`. `LentOk` and
   `walLentRes` take none of them (`walLentRes T Ls tt`; 24 files name `walLentRes`). Only `tt` (= `tornIn C Mr s Ls`, passed
   by `walTailsRes`) carries them.
2. **What is true when.** Facts found this session (all from the definitions):
   - an exact tail (`TailLast`) has `|g.bs| = |old|` and, by `ByteOk` (`w = s = false` past `wr`, `S.take z0 = old.take z0`,
     `wr = z0` under `RepOld`), `g.bs.map (·.1) = lay.old`: so at registration (`walLentRes_regPend`, `TailReg:135`) and at a
     crash-made layout the handle's bytes ARE `old`, and `TornAt` on them is `TailTorn`'s;
   - `Repair`'s truncate (`TailAccW:275`, `tailLay … (rzSeg g0 true tg n)`) keeps `z0`, `cuts`, `old` (`tornIn_lay … rfl rfl
     rfl`), so `TailTorn d lay` survives the truncate for free; what changes is the handle (`take tg`), and only
     `syncLayP` (`old' = old.take wr ++ (g0.bs.drop wr).map fst`) makes the layout's torn-ness depend on it;
   - `Repair` holds the handle's bytes `bs` at the truncate (`TailMetaRP Mr c o0 tg m bs`, `RepairTailDefs:42`, `o0 = wr`,
     `c` the tail CRC), so `RepairEnd`'s torn disjunct gives it `TornAt (bs.map fst) o0 c → TornAt ((bs.take tg).map fst) o0 c`
     there, in the invariant's own terms (`tailVar` pins `H, md, cuts, wr`, hence `c` and `z0`).
3. **Recommended form (T): the clause in `tornIn`, not in `LentOk`.** `tornIn C Mr s Ls d := ∃ dur lay g, s.wal !! d = some
   dur ∧ Ls !! d = some lay ∧ TailTorn C Mr dur lay ∧ (lay.segs.getLast? = some g → TornAt C (g.bs.map (·.1)) lay.z0 c)`.
   It names the codec and the CRC; `TornReg` already makes every registered torn dir a kind-`true` lent one, so it says
   exactly "Repair's handle stays torn". Cost: `Inv.lean`'s `tornIn_*` lemmas (only `tornIn_lay` needs a premise: the new
   last segment's bytes torn); its 9 call-site files (`Append`, `CutAuLemmas`, `PurgeAuLemmas`, `TailAcc`, `TailAccW`,
   `TailSyncIdle`, `TailSyncPend`, `TailSyncPendE`, `Inv`): the holders of the key or a kind-`false` token switch to the
   `d ≠ dir ∧ tornIn` form (`walLentRes_tt_key`/`_tt_lent`, as `cutPE`'s `p = false` arm already does); the kind-`true`
   truncate (`TailAccW`, generic in `ok`) takes the implication above as a premise of `walTail_truncFin`/the truncate
   supply (`TruncSupRep`), given by `Repair` from `RepairEnd`; `walInvBody_syncPE` then gets `TornAt` on `g0` directly
   (`tornAt_congr` from `wr = z0` for `TailTorn` of `syncLayP`'s layout; the F-Z arm by `tailZeros_not_tailTorn`), and
   `walTailsRes_cutPE`'s `p = true` premise becomes the continuation's `TailTorn d lay → tornIn` of `lay'`. Step 11's VSE
   insertion owes the handle clause from the exact tail (first bullet of 2).
   Alternative (L), the approved place: `walLentRes` gains `C Mr s` so `LentOk` can state it (24 files' signatures, the
   same truncate premise). Both internal; no spec text, axiom or trusted text.

### 29.2 Next

1. etcd-grove-03 confirms (T) (or (L)); then item 3 as in 29.1.3, step 8 (`walTailsRes_cutPE`, `walInvBody_syncPE`,
   `TailSyncPendE`, `FdatasyncLentE`, `RepairFsync`), §22.1 steps 10-13.

## 30. W1T-24 (2026-11-30): STOPPED before any Lean edit: (T)'s truncate premise cannot reach the truncate supply

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t24-wip.patch` (identical to `w1t23-wip.patch`; it still holds the `-- W1T-19 TEMP` `sorry` in
`ReadAllFiles`, never to be committed). The tree does not build: `TailSyncPendE:226` (step 8) and steps 10-11. Per-file
status is §28.1's, unchanged. Decision (etcd-grove-03, 2026-11-30): option (T) of §29.1.3.

### 30.1 The stop

Under (T), `tornIn` gets the handle clause `TornHandle C Mr d lay := ∀ g, lay.segs.getLast? = some g → TornAt C
(g.bs.map (·.1)) lay.z0 (tailCrc …)`. The clause is kept for free by every step but the end of the kind-`true` truncate:
`walTail_truncFin`'s continuation (`TruncSup:219`, the tail becomes `rzLand g0' tg n`, bytes `bs0.take tg`, where `bs0` =
`g0.bs` as the start found it). The start (`rzSeg`) keeps the bytes' values (`rsAnn` changes only `.2`). So
`walTail_truncSupR` (`TruncSupRep:171`), where `truncFinP` is built (`:301`), has to show `TornAt (g0.bs.map fst) wr c →
TornAt ((g0.bs.take tg).map fst) wr c` for the **invariant's** bytes `g0.bs`. The decided premise gives it for **Repair's**
bytes `bs` (`TailMetaRP`, from `RepairEnd`). The supply cannot show `g0.bs = bs`:
- the prefix (below `tg`): Repair keeps its half (`Hrest` in `wp_specRepTail`, `RepairTruncate:44`) and lends the supply
  one byte only (`repNZ`). This part could be fixed internally: lend the whole prefix half in `repTie`, with the
  nonzero-byte fact as a pure fact on it;
- the suffix (from `tg` on): the supply sees it only as the abstract `xs0` of `os.truncSup` (`Spec/os/File__TruncateAu.lean:97`,
  spec text: `∀ m0 xs0, … osBytes p (min m0.size tg) half xs0 -∗ …`). It learns `g0.bs.drop tg = xs0` from the invariant's
  half, but nothing ties `xs0` to Repair's `bs.drop tg`. Repair's half of the suffix goes to `wp_Truncate`, and the
  invariant has the other half, so there is no fraction left for the tie.
The torn case of `RepairEnd` needs only the prefix (it gives `TornAt ((bs.take tg).map fst)` outright). The non-torn case
(`tg = fe ∧ ¬ RepairTorn`) needs the suffix: if `dir ∈ Tc`, the frame at `fe` that `g0.bs` accepts as a type-0 head lies
past `tg`, and only the equality of the bytes there refutes it. A suffix-free form (`∀ zs, TornAt (ys ++ zs) → TornAt ys`)
is false in that case. So §29.1.3's "the truncate takes the implication as a premise of `walTail_truncFin`/`TruncSupRep`"
cannot be discharged without a spec-text change to `os.truncSup` (a hard stop), or more ghost state.

### 30.2 Options (the coordinator decides; all internal unless noted)

- **(B) A torn bit fixed when the tail is lent (recommended).** When the tail is registered and lent with kind `true`
  (`walLentRes_regPend`, `TailReg:135`), its bytes are exactly `old` (§29.1.2, first bullet), so `dir ∈ Tc` means
  `TornAt` on them. Record a bit `b` in the lend entry (`M : GMap GoString (GName × Nat × Bool × Bool)`, or a ghost variable
  next to the token), with `TornReg`'s kind-`true` alternative requiring `b = true` for `dir ∈ Tc`. Repair gets
  `b = true → TornAt (bs.map fst) o0 c` in its metadata (`TailMetaR*`). `repTie` lends the whole prefix half and carries
  `b = true → TornAt ((bs.take tg).map fst) o0 c` (from `RepairEnd`). The supply then needs only the prefix agreement.
  VSE's insertion (step 11) must then require `T !! dir = none` or `b = true`. Cost: the lend entry's type (the
  `walLentRes`/`LentOk` lemmas in `Inv.lean`, and every file that pattern-matches `M`'s entries), `TailReg`,
  `TruncSupRep`, `RepairTruncate`. The tornIn clause would then be redundant for the kind-`true` dir (`b` carries it), so
  (T) shrinks to "`tornIn` unchanged + `b`".
- **(G) Non-membership evidence taken just before the truncate.** In `wp_specRepTail`, before `Hb` is split, open the
  invariant (a fupd). Repair holds the whole half of `bs`, so `bs = g0.bs`, and the non-torn case gives `dir ∉ Tc`. To
  carry that to the supply, add an exclusive per-dir fragment of `walTornAuth` ("`dir ∉ Tc`", given up only by an
  insertion) held in `repTie`. Cost: a new ghost fragment and its rules in `walTornRes`, plus the changes listed for (B)
  in the Repair files.
- **(S) Spec change:** `os.truncSup` passes the caller's suffix (or a fraction of it) to the supply. This changes spec
  text in `Spec/os` (a hard stop; not recommended).

### 30.3 Next

1. etcd-grove-03 picks (B), (G) or another form; then item 3 in that form, step 8 (`walTailsRes_cutPE`,
   `walInvBody_syncPE`, `TailSyncPendE`, `FdatasyncLentE`, `RepairFsync`), and §22.1 steps 10-13.

## 31. W1T-25 (2026-11-30): STOPPED before any Lean edit: (B) as written needs Repair spec text; a (B') form that does not

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t25-wip.patch` (identical to `w1t24-wip.patch`; it still holds the `-- W1T-19 TEMP` `sorry` in
`ReadAllFiles`, never to be committed). The tree does not build: `TailSyncPendE:226` (step 8) and steps 10-11. Per-file
status is §28.1's, unchanged. Decision (etcd-grove-03, 2026-11-30): option (B) of §30.2, internal, no spec text beyond
§15.2/§15.4.

### 31.1 The stop: where Repair would carry "bit → `TornAt`"

(B) says Repair carries `b = true → TornAt walCodec (bs.map fst) o0 c` "in its metadata (`TailMetaR*`)", from the
registration (bytes = `old`) to the truncate. Checked against the code, Repair holds its tail only as
`walTailPO f fd name dir γ i H md cuts o0 sz k true off tm` between its specs, and the spec texts fix both pieces:
- `Spec/.../wal/RepairCallees.lean:49-51,55,65-67` (`os.File.Truncate.specRepTail`, `fileutil.Fsync.specRepTail`):
  `walTailPO … k true off (TailMetaRP Mr (tailCrc Mr H md cuts) o0 tg)` / `(TailMetaRWP Mr (tailCrc …) o0)`;
  `:73` `∃ k', walLentTokB dir γ k' true`. Also `ReadAllTailCallees.lean:50` (`walTailP … k true (TailMetaRT …)`) and
  `FdatasyncLentE.lean:45` (`walLentTokB … false`).
- `tm` (`TailMetaRP`/`TailMetaRWP`) has `Mr`, `c`, `o0` but cannot see the token's bit; `walTailPO`'s body
  (`RepairTailDefs:67`) sees the token and the bytes but has no `Mr`, so it cannot name `c = tailCrc Mr H md cuts`.
  Storing `c` in the lend entry instead does not help: Repair then cannot tie the stored `c` to its own `c`.
So the fact needs a new argument in those spec texts (`TailMetaRP … b`, or `walTailPO … b`): beyond §15.2/§15.4, a hard
stop. Nothing else in (B) fails.

### 31.2 (B'), recommended: the bit as the witness, the fact derived inside Repair's truncate proof

No spec text changes (only definition bodies and proofs under `Proof/`):
1. **Ghost** (`Ghost.lean`): the lend entry `GName × Nat × Bool × Bool` (the fourth: torn); `walLentTokB dir γ k p :=
   ∃ b, dir ↪[γl] (γ, k, p, b)` (signature unchanged, so every spec text stays); `walLentTokBB … b` the raw token, with
   the `_lookup`/`_insert`/`_delete` lemmas over it. `walAllG` takes any type: no `GFunctors` change.
2. **Invariant** (`Inv.lean`): `TornReg T M Tc := ∀ dir, (dir ∈ Tc → T !! dir = none ∨ ∃ γ k, M !! dir = some
   (γ, k, true, true)) ∧ (∀ γ k, M !! dir = some (γ, k, true, true) → dir ∈ Tc)` (the bit is `dir ∈ Tc`; `Tc` only grows
   by VSE's insertion, at `T = ∅`, so a registered dir's membership is stable); `LentOk`/`NotPend`/`ZerosOk`/
   `walLentRes` lemmas over the new entry; **(T)'s clause kept** in `tornIn` (`TornHandle C Mr d lay`: the last
   segment's bytes `TornAt` at `z0`, §30.1), because the fsync (`walInvBody_syncPE`) still needs `TornAt` on the
   handle's bytes and, with no spec text change, Repair cannot bring it there.
3. **Registration** (`TailReg:135`, `walLentRes_regPend`): `b := decide (dir ∈ Tc)`.
4. **Repair's truncate proof** (`RepairTruncate.lean`, the proof of `specRepTail`, which has `walAreaOk`): before the
   `Truncate` step, open the invariant (a fupd, no step): the token gives `b`; both halves give `bs = g0.bs`; with (T)'s
   clause and `TornReg`, `b = true ↔ dir ∈ Tc`, so `b = true → TornAt (bs.map fst) o0 c` (`c = tailCrc Mr H md cuts` by
   `tailVar` agreement). With `RepairEnd` (from `TailMetaRP`'s bytes): torn case `TornAt ((bs.take tg).map fst) o0 c`
   outright; non-torn case `¬ TornAt (bs …)` hence `b = false`. **`repTie`** (`TruncSupRep:98`, a `Proof` def) holds the
   raw token with `b`, the whole prefix half (in place of `repNZ`'s one byte; the nonzero-byte fact pure on it) and
   `b = true → TornAt ((bs.take tg).map fst) o0 c`.
5. **The supply** (`walTail_truncSupR`, `TruncSupRep:171`; `truncFinP`, `:301`; `walTail_truncFin`'s continuation,
   `TruncSup:219`, `TailAccW:275`): `dir ∈ Tc → b = true → TornAt` of Repair's prefix = `g0.bs.take tg`'s (prefix
   agreement): `TornHandle` of the truncated layout. The suffix is not needed.
6. **Step 8**: `walTailsRes_cutPE`'s `p = true` premise → the continuation's `TailTorn d lay → TailTorn d lay'`, from
   `TornHandle` (`tornAt_congr`, `wr = z0`; F-Z arm `tailZeros_not_tailTorn`); `walInvBody_syncPE`, `TailSyncPendE`,
   `FdatasyncLentE`, `RepairFsync`.
7. **Step 11**: VSE's insertion (`T = ∅`, so no entry for `dir` and `TornReg`'s second half holds) owes `TornHandle` from
   the exact tail (§29.1.2, first bullet).

Files that match on the entry (`GName × Nat × Bool`, `(γ, k, p)` patterns): `Ghost`, `Inv`, `TailSyncPendE`,
`UnregLent`, `ZteWalTail`, and the token users `FdatasyncPend`, `FdatasyncLentE`, `HandlePend`, `ReadAllFail`,
`ReadAllRegCommit`, `ReadAllPend`, `ReadAllRegPend`, `TailSyncPend`, `RepairReg`, `RepairFsync`, `RepairTailDefs`,
`TailLend`, `TailAccW`, `TailReg` (most only through `walLentTokB`, unchanged in signature). (T)'s `tornIn` call sites:
`Append`, `CutAuLemmas`, `PurgeAuLemmas`, `TailAcc`, `TailAccW`, `TailSyncIdle`, `TailSyncPend`, `TailSyncPendE`, `Inv`.
Order: 1 → 2 → 3 → 4/5 → 6 → steps 10-13.

Difference from (B) as decided: the fact is derived in Repair's truncate proof by an invariant opening, not carried in
`TailMetaR*`; (T)'s `tornIn` clause stays (not "tornIn unchanged"); the bit is an equivalence with `dir ∈ Tc`. All
internal; no spec text, axiom or trusted text. (G) of §30.2 would need the same opening plus a new ghost fragment.

### 31.3 Next

1. etcd-grove-03 confirms (B') (or allows the `RepairCallees`/`ReadAllTailCallees`/`FdatasyncLentE` text change of (B)
   as written); then 31.2 in its order, and §22.1 steps 10-13.

## 32. W1T-26 (2026-11-30): (B') begun (§31.2 items 1-2 in part); STOPPED: `TornReg`'s second half does not survive the bumps as §31.2 claims

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t26-wip.patch` (= W1T-25's patch plus this session's edits; still the `-- W1T-19 TEMP` `sorry` in
`ReadAllFiles`, never to be committed). The tree does not build. Decision in force: (B') of §31.2 (etcd-grove-03).

### 32.1 Done (WIP, checked with `etc/lean-check.py`)
- **Item 1, `Ghost.lean`: done, checks.** Entry `GName × Nat × Bool × Bool`; `walLentTokB dir γ k p := ∃ b, walLentTokBB …`
  (signature unchanged), `walLentTokBB dir γ k p b` the raw token, `walLentTokB_unfold` (rfl), timeless instances;
  `walLentTok_lookup`/`_insert`/`_delete` are now over `walLentTokBB` (an extra `b`): a user first destructs
  `walLentTokB` (`rw [walLentTokB_unfold]`, `⟨%b, Hl⟩`).
- **Item 2, `Inv.lean`: in progress, 20 errors left** (from 1337 on: the `walLentRes_*` lemmas that look up, delete or
  insert tokens, and `walTailsRes_bump`'s call at ~1916). Done: `LentOk` (`x.2.2.1`), `LentOk.kindFalse`, `NotPend`,
  `TornReg` as §31.2 (both halves, `∀ dir, (…) ∧ (…)`), `TornReg.upd` (hypothesis over both halves),
  `tornReg_empty T : TornReg T ∅ ∅` (was any `M`: false now), `walLentRes_mono`'s `walTornRes_change` argument,
  `walTornRes_bump` (new premise `hM : ∀ d γ k, M !! d ≠ some (γ, k, true, true)`), `walLentRes_bump` (new premise
  `hT : T = ∅`, from which `hM`: an entry's `LentOk` names `T`).

### 32.2 The stop (a design step false as stated, small)
§31.2 item 2 says "`Tc` only grows by VSE's insertion, at `T = ∅`, so a registered dir's membership is stable". False:
`walTornAuth_bump` / `walTornRes_bump` (Discard's commits, `walKeysTails_bump`, `DiscardS:282`, `DiscardR:412`) filter
`Tc` to the directories whose incarnation the bump kept, so a bumped `dir` with a kind-`true` bit-`true` entry would break
`TornReg`'s second half. Repair (recommended, internal, no spec text): at both bumps no tail is registered,
`walUnlockedTokX` holds `walTailsFrag ∅` (DiscardS has it as `Htf` at :280; DiscardR inside `Hu` after
`walUnlockedTokX_open`), so `walTailsRes_bump` and `walKeysTails_bump` take `walTailsFrag ∅ Lk` (and give it back), get
`T = ∅` by `walTails_agree`, and pass it to `walLentRes_bump` (done). Extra premises on internal lemmas, discharged by
their two callers: within "Forms decided" of the common rules, but it changes §31.2's argument, so reported.

### 32.3 Next, in order
1. Confirm 32.2's repair; `walTailsRes_bump`/`walKeysTails_bump` + the two Discard callers.
2. Finish `Inv.lean` (the token lemmas: destruct `walLentTokB`, carry `b`; insertions keep `b`, so `TornReg`'s
   second half is `TornReg.upd` with the same entry), then the entry users of §31.2 (`TailSyncPendE`, `UnregLent`,
   `ZteWalTail`, `Crash`), then items 3 (`TailReg`: `b := decide (dir ∈ Tc)`), 4/5, 6 and §22.1 steps 10-13.

### 32.4 Per-file table (changes over §28.1)
| file | state |
|---|---|
| `Ghost.lean` | item 1 done, checks |
| `Inv.lean` | item 2 partial, 20 errors (from :1337) |
| all others | as §28.1 (not touched this session) |

## 33. W1T-27 (2026-11-30): (B') items 1-3 and §32.2's bump repair done; next §31.2 items 4/5, 6

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t27-wip.patch` (`git apply` on the head; = W1T-26's patch plus this session's edits; still the
`-- W1T-19 TEMP` `sorry` in `ReadAllFiles`, never to be committed). The tree does not build: `TailSyncPendE:233` (step 8)
and steps 10-11. Decision in force: (B') of §31.2 with §32.2's repair (etcd-grove-03, 2026-11-30).

### 33.1 Done (checked with `etc/lean-check.py -a`, 0 errors per file)
- **§32.2's repair**: `walTailsRes_bump`/`walKeysTails_bump` take `walTailsFrag ∅ Lk` and return it (`walTails_agree`
  gives `walLentRes_bump`'s `T = ∅`). `walUnlockedTokX_open` (`DiscardR`) now also hands out `walTailsFrag ∅` and takes
  it back; `DiscardR:410-412,535`, `DiscardS:282` pass it.
- **`Ghost.lean`**: `walLentTokB_open`/`walLentTokB_close` (the bit out of / into `walLentTokB`).
- **`Inv.lean`, item 2 finished**: every lookup/delete/insert carries the bit (`walLentTokB_open`, `_close`); a kind change
  or relend keeps it; `walLentRes_lend` inserts bit `false`; `TornReg.upd`'s second half: vacuous for a deletion or a
  kind-`false` entry, `hh.2` for a kept entry. `walLentRes_lookup` now gives `LentOk T Ls dir (γ, k, p, false)` (`LentOk`
  reads no bit: `LentOk.bit`); `TailAccW:95`'s statement follows.
- **Item 3**: `walLentRes_regPend` opens `walTornRes` and inserts bit `decide (dir ∈ Tc)` (so `TailReg` needs no edit).
- Entry users: `UnregLent`, `ZteWalTail` (`walLentRes_pendStopZ`), `TailSyncPendE` (`walLentRes_relend`), `Crash`.

Forms decided (internal): the bit-free `false` in `walLentRes_lookup`'s `LentOk` (rather than `∃ b`); the open/close
lemmas; `walUnlockedTokX_open`'s extra conjunct.

### 33.2 Next, in order
1. §31.2 items 4/5 (`RepairTruncate`'s invariant opening, `repTie` in `TruncSupRep:98`, the supply `TruncSupRep:171,301`,
   `TruncSup:219`, `TailAccW:275`), then item 6 (step 8: `TailSyncPendE:233`, `FdatasyncLentE`, `RepairFsync`).
2. §22.1 steps 10-13 (the TEMP `sorry` goes with step 10).

### 33.3 Per-file table (changes over §32.4)
| file | state |
|---|---|
| `Ghost`, `Inv`, `DiscardR`, `DiscardS`, `UnregLent`, `ZteWalTail`, `TailAccW`, `TailReg`, `Crash` | check |
| `TailSyncPendE` | only `:233` (step 8) |
| all others | as §28.1 |

## 34. W1T-28 (2026-11-30): `TornHandle` in `tornIn` done; items 4/5's form worked out (no Lean commit)

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t28-wip.patch` (`git apply` on the head; = W1T-27's patch plus this session's edits; still the
`-- W1T-19 TEMP` `sorry` in `ReadAllFiles`, never to be committed). The tree does not build. Decision in force: (B') of
§31.2 with §32.2's repair (etcd-grove-03).

### 34.1 Done (checked with `etc/lean-check.py -a --fast`, 0 errors)
- **`Inv.lean`**: (T)'s clause (§31.2 item 2, which §33 had not yet added): `TornHandle C Mr d lay := ∀ g,
  lay.segs.getLast? = some g → TornAt C (g.bs.map (·.1)) lay.z0 (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf
  (histM d) lay.cuts)))` (TailTorn's CRC); `TornHandle.congr` (same `H`, `metadata`), `.congr_lay` (same `z0`, `cuts`,
  last segment); `tornIn := … ∧ TailTorn ∧ TornHandle`; `tornIn_lay` takes `hh : ∀ x, TornHandle x lay → TornHandle x lay'`;
  `walTailsRes_change`'s `htt` carries it.
- `PurgeAuLemmas:128` (`congr_lay` from `purgeLayP_getLast?`), `TailSyncIdle:389` (`syncTail` keeps the byte values).

### 34.2 Items 4/5: the form (internal; decide nothing new: follows §31.2)
The truncate's two invariant steps (the start `rzSeg`, `TruncSupRep:285`; the finish `rzLand`, `TruncSup:219`) go through
`walInvBody_tailW` (`TailAccW:155`), whose continuation turns `tornIn s Ls` into `tornIn s Ls'` by `tornIn_lay`
(`TailAccW:275`, now missing `hh`). `dir ∈ Tc` must give the new handle's `TornAt`; only the token's bit links `dir ∈ Tc` to
what the caller knows, so the bit has to enter `walInvBody_tailW`:
1. `TailAccW`: `walTailKeyLB dir γ ok bt` (`some (k, true)` ↦ `walLentTokBB dir γ k true bt`, else `walTailKeyL`), lemma
   `walTailKeyLB_of_ne (h : ∀ k, ok ≠ some (k, true)) : walTailKeyLB … = walTailKeyL …`. `walInvBody_tailW` takes `bt`, `Hk`
   and gives back `walTailKeyLB`; its continuation's pure premise gains `∀ k, ok = some (k, true) → bt = true → TailTorn C Mr
   d lay → TornHandle C Mr d lay → TornHandle C Mr d (tailLay lay pre g wr')`.
2. Inside, BEFORE the token goes back: change `HL`'s `tt` to `tt1 d := (d ≠ dir ∨ ((∃ k, ok = some (k, true)) ∧ bt =
   true)) ∧ tornIn s Ls d`: `ok = none` by `walLentRes_tt_key`, kind `false` by `walLentRes_tt_lent`, kind `true` by a new
   `walLentRes_tt_lentB` (`Inv.lean`, raw token `walLentTokBB … p b`, `hd : p = true → b = true → tt dir → tt' dir`, proof
   as `_tt_lent`'s: `TornReg`'s first half and the lookup give `p = b = true`). `walTailKeyL_same` is generic in `tt`. At
   `:275`: `walLentRes_tt` from `tt1` to `tornIn s Ls'` (`dir`: `TailTorn.congr_lay` + the premise).
3. Callers: `GrowSup` (4, kind `false`), `TailWriterW` (2), `TailWriterWNE`, `ReadAllSynced` (`none`): `bt := false`, `Hk`
   unchanged (`rfl`), premise `nomatch`. `walTail_truncSup` (`TruncSup:347`, generic `ok`, callers `none`/`(k,false)`): new
   premise `∀ k, ok ≠ some (k, true)`, `walTailKeyLB_of_ne`.
4. `truncFinP` gains `bt` (`walTailKeyLB`) and `∀ k, ok = some (k, true) → bt = true → TornAt walCodec ((bs0.take
   tg).map (·.1)) wr (tailCrc Mr H md cuts)` (so `Mr` too); `walTail_truncFin`'s premise from it (`z0 = wr` from `TailTorn`
   and `hS`; the CRC by `tailVar` agreement; `rzLand`'s bytes `bs0.take (min …)`).
5. `repTie` (`TruncSupRep:98`): the raw token `walLentTokBB dir γ k true b`, `tailVar`, the whole prefix half
   `osBytes i 0 half (bs.take tg)` with `repNZ`'s fact pure on it (`repTie_nz` from the prefix), and `b = true → TornAt
   ((bs.take tg).map fst) wr c`. The start's premise: the bytes' values unchanged (`rzSeg`); the finish's fact from repTie's
   by prefix agreement (`osBytes_agree` on `take tg`).
6. `RepairTruncate`: before splitting `Hb`, `walInv_open` (fupd, no step): `walLentRes`'s lookup gives `b`, the halves
   `bs = g0.bs`, `TornReg` + `tornIn` give `b = true → TornAt (bs.map fst) o0 c`; `RepairEnd` (in `hpv`): torn case outright,
   non-torn case `¬ TornAt` hence `b = false`. Needs an `Inv.lean` lemma exposing, from `walInvBody` + the raw token +
   the tail record's half, `b = true → TornHandle` of the invariant's layout (the `walInvBody_tailW` pattern, read-only).
Then item 6 (step 8) as §31.2.

### 34.3 Per-file table (changes over §33.3)
| file | state |
|---|---|
| `Inv`, `PurgeAuLemmas`, `TailSyncIdle` | check |
| `TailAccW` | fails at `:275` (`tornIn_lay`'s `hh`): 34.2 items 1-2 |
| `TailSyncPendE` | `:233` (step 8); not rechecked against the new `tornIn` |
| others naming `tornIn` (`Append`, `CutAuLemmas`, `TailAcc`, `TailSyncPend`, `CreateAuLemmas`, `DiscardSInv`) | not rechecked (generic lemmas only; expected to pass) |
| all others | as §33.3 |

## 35. W1T-29 (2026-12-01): §34.2 items 1-3 and 4 (the generic half) done; next item 5 (`repTie`), 6, then step 8

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t29-wip.patch` (`git apply` on the head; = W1T-28's patch plus this session's edits; still the
`-- W1T-19 TEMP` `sorry` in `ReadAllFiles`, never to be committed). The tree does not build. Decision in force: (B') of
§31.2 with §32.2's repair; §34.2's forms (approved, internal).

### 35.1 Done (each checked with `etc/lean-check.py -a --fast`, 0 errors)
- **`Inv.lean`**: `walLentRes_lookupB` (raw token `walLentTokBB … p b`; `walLentRes_lookup` now derived from it);
  `walLentRes_tt_lentB` (kind `true`, raw token, `hd : b = true → tt dir → tt' dir`).
- **`TailAccW.lean`** (item 1-2): `walTailKeyLB dir γ ok bt` (`some (k, true)` ↦ `walLentTokBB … true bt`, else
  `walTailKeyL`), `_of_ne`, `_none`, `_false`, `_true`, `walTailKeyL_toLB`/`walTailKeyLB_toL` (for `ok ≠ some (_, true)`),
  timeless; `walTailKeyLB_lookup`, `walTailKeyLB_same`, `walTailKeyLB_tt` (`tt1 d := (d ≠ dir ∨ ((∃ k, ok = some (k,
  true)) ∧ bt = true)) ∧ tt d`). `walInvBody_tailW` takes `bt`, `walTailKeyLB` in and out; its continuation's pure premise
  gains `∀ k, ok = some (k, true) → bt = true → TailTorn C Mr d lay → TornHandle C Mr d lay → TornHandle C Mr d (tailLay
  lay pre g wr')`; the `tornIn_lay` step is now direct (`tt1` → `tornIn s Ls'`).
- **`TruncSup.lean`** (items 3-4): `walInvBody_tailW_same` takes `bt` (default `false`); `truncFinP Mr dir γ ok bt …`
  holds `walTailKeyLB` and the fact `∀ k, ok = some (k, true) → bt = true → wr = (tailStream Mr H md cuts).length ∧
  TornAt walCodec ((bs0.take tg).map (·.1)) wr (tailCrc Mr H md cuts)` (the `wr = |tailStream|` half replaces §34.2's
  "`z0 = wr` from `TailTorn` and `hS`": `walTail_truncFin` has no `hS`); `walTail_truncFin` takes `bt`, returns
  `walTailKeyLB`, discharges the landed case's premise (`rzLand`'s bytes `bs0.take tg`, `z0` by `TailTorn`'s first
  conjunct and `tailStream_eq`). `walTail_truncSup` gains `hok : ∀ k, ok ≠ some (k, true)` (callers `TruncWalTail`,
  `ZteWalTail` pass `fun _ h => by cases h`), runs with `bt := false`.
- Callers with `bt := false`: `GrowSup` (also `walTail_growLand`/`_growUndone`'s `Hclose` statements gain the conjunct),
  `TailWriterW`, `TailWriterWNE`, `ReadAllSynced` (conversions `walTailKeyLB_none`, `walTailKeyL_toLB`/`_toL`).
- `ZteWalTail:223`: `tornIn`'s fourth conjunct in a pattern (W1T-28's clause).

### 35.2 Next, in order
1. **Item 5, `TruncSupRep`** (fails now: `walInvBody_tailW … (some (k, true))` at `:192` needs `bt`, `truncFinP` at
   `:301` needs `Mr bt` and the fact): `repTie` with the raw token `walLentTokBB dir γ k true b` (so `walTail_truncSupR`
   passes `bt := b`), the prefix half and `b = true → TornAt ((bs.take tg).map fst) wr c`, as §34.2 item 5; the start's
   premise (the `rzSeg` layout keeps the bytes' values); the finish's `wr = |tailStream|` is `hS`.
2. **Item 6, `RepairTruncate`** (`walInv_open` before splitting, the `Inv.lean` read-only lemma: `walInvBody` + raw
   token + tail half → `b = true → TornHandle`), as §34.2 item 6.
3. Step 8 (`TailSyncPendE:233`, `FdatasyncLentE`, `RepairFsync`); recheck `Append`, `CutAuLemmas`, `TailAcc`,
   `TailSyncPend`, `CreateAuLemmas`, `DiscardSInv` (W1T-28's fourth `tornIn` conjunct: patterns `⟨d', la', h1, h2, h3⟩`
   need a fourth slot, as `ZteWalTail:223`); then §22.1 steps 10-13.

### 35.3 Per-file table (changes over §34.3)
| file | state |
|---|---|
| `Inv`, `TailAccW`, `TruncSup`, `GrowSup`, `TailWriterW`, `TailWriterWNE`, `ReadAllSynced`, `TruncWalTail`, `ZteWalTail` | check |
| `TruncSupRep`, `RepairTruncate` | item 5/6 (not started) |
| `TailSyncPendE` | `:233` (step 8); not rechecked against the new `tornIn` |
| others naming `tornIn` (`Append`, `CutAuLemmas`, `TailAcc`, `TailSyncPend`, `CreateAuLemmas`, `DiscardSInv`) | not rechecked |
| all others | as §33.3 |

## 36. W1T-30 (2026-12-01): §34.2 items 5-6 and step 8 done (WIP); next §22.1 steps 10-13

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t30-wip.patch` (`git apply` on the head; = W1T-29's patch plus this session's edits; still the
`-- W1T-19 TEMP` `sorry` in `ReadAllFiles`, never to be committed). The tree does not build (steps 10-11). Decision in
force: (B') of §31.2 with §32.2's repair; §34.2's forms.

### 36.1 Done (each checked with `etc/lean-check.py -a --fast`, 0 errors)
- **Item 5, `TruncSupRep`**: `repNZ`/`osBytes_repNZ`/`repTie_nz` gone. `RepTieP Mr b H md cuts wr tg ys` (length,
  the nonzero byte as a pure fact on `ys`, `b = true → TornAt (ys.map fst) wr (tailCrc …)`); `repTie Mr dir γ k b … tg ys`
  holds the raw token `walLentTokBB … true b`, `tailVar`, the caller's prefix half `osBytes i 0 ½ ys` and `RepTieP`.
  `walTail_truncSupR` takes `b ys`, passes `bt := b`; the start agrees the prefix with the invariant's
  (`osBytes_agree`: `g0.bs.take tg = ys`), derives F-Z ⊥ nonzero byte purely, discharges the continuation's
  `TornHandle` premise by `rzSeg_vals` (new: `rzSeg` keeps the bytes' values); the finish's fact is `hS` and
  `RepTieP`'s third conjunct.
- **Item 6**: `walLentRes_tornB` (raw token + `walLentRes` → `b = true → tt dir`) and `walInvBody_tornB` (read-only:
  `walInvBody` + raw token + `tailVar` + the caller's meta/bytes halves → `b = true → TornAt (bs.map fst)
  |tailStream| (tailCrc …)`), both in `TruncSupRep.lean` (not `Inv.lean`: fewer rebuilds). `RepairTruncate`: destructs
  `walLentTokB` (`walLentTokB_open`), opens the invariant with `wp_notCrashed_acc` + `walInv_open ⊤` (no step), then
  `RepTieP` from `TailMetaRP`'s new fourth conjunct.
- **Gap found and filled (internal, Forms decided)**: §34.2 item 6 assumed `RepairEnd` reaches `RepairTruncate` "in
  `hpv`"; it does not (`TailMetaRP` held only `PendStopW` on `take tg`). `TailMetaRP` (a `Proof/` defs body; the spec
  text of `RepairCallees` is unchanged) gains `TornAt (bs.map fst) o0 c → TornAt ((bs.take tg).map fst) o0 c`, an extra
  premise on the internal spec `specRepTail` that its one caller discharges: `RepairReg` from a new conjunct of
  `walRepairFile` (`RepairDecode`), proved by the new pure `not_tornAt_pend` (non-torn arm of `RepairEnd`: nothing
  after the pending run) and `tornAt_take_pend` (torn arm).
- **Step 8**: `syncLay_anyE` (`TailSyncLayP`) gains `TailTorn d lay → TornHandle d lay → TailTorn d L ∧ TornHandle d L`
  (F-Z arm vacuous by `tailZeros_not_tailTorn`; `syncLayP` arm by `tornAt_congr`, `z0 = wr`, `TailWin`'s `wr ≤ |bs|`).
  `walTailsRes_cutPE` (`TailSyncPendE`): `hnt` gone; the continuation's pure premise gains `p = true → TailTorn d lay →
  TornHandle d lay → TailTorn d lay' ∧ TornHandle d lay'`, and `tornIn` of `dir` is carried to the new layout;
  `walInvBody_syncPE` passes `syncLay_anyE`'s conjunct. `FdatasyncLentE`, `RepairFsync`, `Repair` check unchanged.
- Rechecked, unchanged: `Append`, `CutAuLemmas`, `TailAcc`, `TailSyncPend`, `CreateAuLemmas`, `DiscardSInv`, `RepairReg`.

### 36.2 Next, in order
1. §22.1 step 10 (ReadAll's users; the TEMP `sorry` in `ReadAllFiles` goes with it), step 11 (VSE: the insertion into
   `Tc` owes `TornHandle` from the exact tail, §31.2 item 7), step 12 (specs §15.2, `Link`), step 13 (full build,
   `tier-check`, `tcb-report --check` + the three WAL collections).

### 36.3 Per-file table (changes over §35.3)
| file | state |
|---|---|
| `TruncSupRep`, `RepairTruncate`, `RepairTailDefs`, `RepairDecode`, `RepairReg`, `Repair`, `TailSyncLayP`, `TailSyncPendE`, `FdatasyncLentE`, `RepairFsync` | check |
| `Append`, `CutAuLemmas`, `TailAcc`, `TailSyncPend`, `CreateAuLemmas`, `DiscardSInv` | check (unchanged) |
| ReadAll's users, VSE, specs (§22.1 steps 10-12) | not started |
| all others | as §35.3 |

## 37. W1T-31 (2026-12-01): §22.1 step 10 begun (the scaffold and the TEMP `sorry` gone; WIP); next the rest of step 10, then 11-13

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t31-wip.patch` (`git apply` on the head; = W1T-30's patch plus this session's edits). **No `sorry`
left in the patch** (the `-- W1T-19 TEMP` one went with `walReadFiles_running_strong`). The tree does not build yet: the
files of 37.2 still name the deleted scaffold or the changed lemmas. No spec text changed yet (step 12 not started).

### 37.1 Done (each checked with `etc/lean-check.py -a --fast`, 0 errors)
- `ReadAllFiles`: `walReadFiles_running` gains `∀ y ∈ Y, y.typ = 0#64 ∨ RecEnc Mr y` (from `PendStopW`'s `RestEnc`,
  destructured directly instead of through `.toT`). The scaffold `walReadFiles_running_strong` (and the TEMP `sorry`)
  deleted; two honest replacements: `walReadFiles_running_no0` (premise: no record of the read has type 0; for
  `ReadAll`, from the fold's success by `readAllFoldP_typ0`) and `walReadFiles_running_nt` (premise `¬ TailTorn`; for
  VSE's not-torn branch and `Unsaved`).
- `ReadAllLoop`: `readFiles_dec` over the weak form (type 0: `RecDec` vacuous; `RecEnc` + `U.Ok` decode);
  `readFiles_md` now over `recs.takeWhile (·.typ ≠ 0#64)` (new pure `mem_takeWhile_append_head0`: past `Y`'s type-0 head
  `RecEnc` says nothing of metadata records); `readFiles_typ` takes `hnt : ¬ TailTorn`.
- `ReadAllInv`: `readFiles_ok'`'s second conjunct is `r ∈ recs.takeWhile (·.typ ≠ 0#64) → RecMd …` (VSE's users read
  only `.1`); `readFiles_typ'` takes `hnt`.
- `ReadAllPure` (`walReadFiles_running_no0`, premise from `hok` by `readAllFoldP_typ0`), `ReadAllWFPure`
  (`readFiles_hasMd` over the weak form: the metadata record is in the history part).

### 37.2 Next, in order (step 10's rest, then 11-13)
1. `ReadAllSegment:199` `readAll_segment_records` (users `readAll_crc_count:231`, `readAll_crc_lock:270`, and through
   them `readAll_crc_boundary`, `WAL__ReadAll:2368`): carry `Y` (`… ++ pendDs M es ++ Y.map …`); `readAll_crc_lock`
   gains `∀ x ∈ acc, x.typ ≠ 0#64` (from `RdLoopP.fold`: `raStep` errs on type 0, as `raStepP_typ0`) and splits as
   `split_crc_pend` does, past `Y` by its type-0 head; `readAll_crc_count` either the same premise on the whole read
   (`walReadFiles_running_no0`) or counted over the history part only: read its users first.
2. `ReadAllEnd:445` `walReadFiles_running_end_strong` (users `ReadAllLoopP:291`, `WAL__ReadAll:686`): the weak `_end`
   with `Z`; `Z = []` where the fold succeeded (`readAllFoldP_typ0`), as §15.4 (also its `TailMetaRT` discharge).
3. `WAL__ReadAll`: `hdec0`'s `.2` (`RecMd`) uses need `r ∈ R0.recs.takeWhile …`: new `rdLoopP_memTW` (from
   `RdLoopP.recs`, `rdRest_ok`, `accA ++ accP` all nonzero by `fold`/`pendT`, and `r.typ ≠ 0` from the arm); `:1171`
   (`(hR0 r hr).1.1`) unchanged.
4. `UnsavedDefs:133,202`, `VsePure:486`, `validSnapshotEntriesPinned:196`, `Unsaved:359` (`readFiles_typ'` now takes
   `hnt`) and the rest of step 11 (§15.5 rows 3, 7; §31 item 7); step 12 (§15.2 exactly); step 13.

### 37.3 Per-file table (changes over §36.3)
| file | state |
|---|---|
| `ReadAllFiles`, `ReadAllLoop`, `ReadAllInv`, `ReadAllPure`, `ReadAllWFPure` | check |
| `ReadAllSegment`, `ReadAllEnd`, `ReadAllLoopP`, `WAL__ReadAll`, `UnsavedDefs`, `Unsaved`, `VsePure`, `VseAttempt*`, `validSnapshotEntriesPinned`, specs | broken / not started (37.2) |
| all others | as §36.3 |

## 38. W1T-32 (2026-12-01): §37.2 items 1-3 done (WIP); STOPPED before step 11's VSE: `validSnapshotEntries.lean`'s §15.2 text does not match the file (a decision)

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t32-wip.patch` (`git apply` on the head; = W1T-31's patch plus this session's edits; **no
`sorry`**). The tree does not build yet (step 11's files). No spec text changed (step 12 not started).

### 38.1 Done (each checked with `etc/lean-check.py -a --fast`, 0 errors)
- `ReadAllSegment`: `readAll_segment_records` carries `Y` (head of type 0) from `walReadFiles_running`; new pure
  `split_pre_zero` (a non-type-0 record after non-type-0 records, in `X ++ Y` with `Y` headed by type 0, is in `X`);
  `readAll_crc_count` takes `h0` (no record of the read has type 0: `Y = []`); `readAll_crc_lock` and
  `readAll_crc_boundary` take `hacc : ∀ x ∈ acc, x.typ ≠ 0#64`.
- `ReadAllEnd`: `walReadFiles_running_end_strong` deleted; `walReadFiles_running_end_no0` (premise `h0`, `Z = []`).
- `ReadAllLoopP`: new `rdLoopP_typ_ne` (`accA ++ accP` has no type 0: `foldlM_raStep_typ_ne hL.fold`, `pendT`) and
  `rdLoopP_memTW` (an accepted record not of type 0 is in `R0.recs.takeWhile (·.typ ≠ 0)`); `rdLoopP_eof_wal` uses `_no0`.
- `WAL__ReadAll`: the unused `hendP` deleted; `readAll_crc_boundary … (rdLoopP_typ_ne hL)`; `hdec0`'s second half is
  `r.typ ≠ 0 → RecMd` (via `rdLoopP_memTW`), the metadata arm passes `metadataType ≠ 0`.
- `VsePure`: `vseOut_running` takes `hnt : ¬ TailTorn` (`walReadFiles_running_nt`).

### 38.2 The stop: §15.2's second item does not fit `validSnapshotEntries.lean`
§15.2 gives `Spec/.../validSnapshotEntries.lean:64-65` the same Before/After as `ValidSnapshotEntries.lean:60-61`.
The file's text is different: `specPinned`'s post is `(⌜err ≠ nil⌝ ∗ wal.vseErrIs err) ∨ (⌜err = nil⌝ ∗ ∃ ps, sl ↦*□ ps ∗
walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut))`, with no `o`, no `ic`, and no commit (the update is
committed and the segments pinned once, before the retry loop, in `walInv_openAll`, `VsePin.lean:93`). So "§15.2
exactly" cannot be applied there. Recommended (all else internal):
- `specPinned`'s last disjunct → `walSnapsAt ps (walValidSnaps …) ∨ ⌜TailTorn walCodec Mr d lay⌝ ∗ ∃ L, walSnapsAt ps L`
  (spec text, beyond §15.2 as written: the coordinator decides);
- the insertion into `Tc` at the commit, in `walInv_openAll` (internal): its post's pinned arm gains
  `⌜¬ TailTorn C Mr d lay⌝ ∨ walTornI dir ic` (`T = ∅` under the lock token, so `TornReg`'s halves hold; `TornHandle`
  from the exact tail, §31.2 item 7); `ValidSnapshotEntries`' proof combines it with `specPinned`'s post into §15.2's
  first item exactly. `Unsaved` (same `walInv_openAll`) drops the new conjunct.

### 38.3 Step 11's loop form (worked out, not written)
- `vse_step` (`VseAttemptPure:290`): `hFA : FilesAt … ∨ T`, `hz : ¬ T → ∀ y ∈ R0.recs, y.typ ≠ 0` in place of `hR0z`;
  concludes `FilesAt' ∨ T` (`filesAt_ok`'s type-0 exit: `T` by cases, else `hz`). VSE's loop invariant
  (`validSnapshotEntriesPinned:225`) `FilesAt ∨ TailTorn …`; `hR0` (`RecDec` of every record) unchanged.
- `vse_exit_streams` (`VseAttemptLemmas:62`): no `hR0z`; conclusion `⌜∃ rest, R0.recs = acc ++ rest ∧ ∀ y ∈ rest.head?,
  y.typ = 0⌝ ∨ (IoE ∗ notUeof)`. VSE's not-torn branch: `rest = []` by `readFiles_typ'`(`hnt`), then `vseOut_running`.
- `Unsaved` returns an error at a type-0 record (its `default` arm), so its arms pass `r.typ ≠ 0` (a `vse_step`
  variant), and `unsaved_blank` (`UnsavedDefs:133`) generalizes to a prefix `acc` of the read whose rest is headed by
  type 0 (the history and pending records have known nonzero types, so they are a prefix of `acc`); `running_typ`
  (`:202`) likewise over `acc`.

### 38.4 Next, in order
1. The coordinator decides 38.2. 2. 38.3 (`VseAttemptPure`, `VseAttemptLemmas`, `UnsavedDefs`, `Unsaved`,
`validSnapshotEntriesPinned`), `VsePin`'s insertion, `ValidSnapshotEntries`; step 12 (spec texts, `Link`, WalTester's
`restartRead`); step 13.

### 38.5 Per-file table (changes over §37.3)
| file | state |
|---|---|
| `ReadAllSegment`, `ReadAllEnd`, `ReadAllLoopP`, `WAL__ReadAll`, `VsePure` | check |
| `UnsavedDefs`, `Unsaved`, `VseAttemptPure`, `VseAttemptLemmas`, `validSnapshotEntriesPinned`, `VsePin`, `ValidSnapshotEntries`, specs | broken / not started (38.2-38.4) |
| all others | as §37.3 |

## 39. W1T-33 (2026-12-01): §38.2 decided and in the ledger; step 11's loop and `Unsaved` done (WIP); next `VsePin`'s insertion

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only; `b506165f36` the ledger
amendment). Lean is uncommitted, `/shared/tmp/w1type/w1t33-wip.patch` (`git apply` on the head; = W1T-32's patch
plus this session's edits; **no `sorry`**). The tree does not build yet (`VsePin`, `ValidSnapshotEntries`, then the
other two spec texts). One spec text changed so far: `validSnapshotEntries.specPinned` (the decided form, below).

### 39.1 Done (each checked with `etc/lean-check.py -a --fast`, 0 errors)
- Ledger: the 2026-11-30 W1 entry amended with `specPinned`'s before/after and the decision (`b506165f36`).
- `VseAttemptPure`: `vse_step` over `FilesAt ∨ T` with `hz : ¬ T → r ∈ R0.recs → r.typ ≠ 0` (`hR0z` gone);
  `vse_step_ne0` (`T := False`, premise `r.typ ≠ 0`) for `Unsaved`.
- `VseAttemptLemmas`: `vse_exit_streams` takes `FilesAt ∨ T`, concludes `⌜(∃ rest, R0.recs = acc ++ rest ∧ ∀ y ∈
  rest.head?, y.typ = 0) ∨ T⌝ ∨ (IoE ∗ notUeof)`.
- `UnsavedDefs`: `running_typ` deleted; `walTypKnown_ne0`, `segsPend_typ`, `prefix_of_typ0`; `unsaved_blank` takes
  `∃ rest, recs = acc ++ rest ∧ rest headed by type 0` (the history's records are a prefix of `acc`).
- `Unsaved`: the default arm is proved (`fmt.Errorf`, every file closed, `false`): the proof gains the callee
  `wp_Errorf : fmt.ErrorfErrs.spec` (Link: regenerate); `hdec0` by `vsLoop_ok`; arms by `vse_step_ne0`.
- `Spec/.../validSnapshotEntries.lean`: `specPinned`'s last disjunct `walSnapsAt ps (walValidSnaps …) ∨
  ⌜TailTorn walCodec Mr d lay⌝ ∗ ∃ L, walSnapsAt ps L` (decided), header sentence.
- `validSnapshotEntriesPinned`: loop invariant `FilesAt ∨ TailTorn walCodec Mr d lay`; `hR0z` under `¬ TailTorn`;
  the success end cases on `TailTorn` (torn: the new disjunct with `L := vseColl …`; else `rest = []` by
  `readFiles_typ'`, `vseOut_running … hnt`).

### 39.2 Next, in order
1. **`VsePin.walInv_openAll`** (`VsePin.lean:93`): the pinned arm gains `⌜¬ TailTorn C Mr d lay⌝ ∨ walTornI dir ic`.
   Needs (none exists yet): `Ghost.walTornAuth_insert` (`walTornAuth Tc` with `incOf I dir = ic`, from the
   `walIncS` agreeing with `walDirIsI`'s incarnation piece ⇒ `walTornAuth ({dir} ∪ Tc) ∗ walTornI dir ic`; a
   ghost-map insert or the existing persistent element), and an `Inv` lemma `walTornRes_insert` (TornReg's first
   half for `dir` from `T !! dir = none` under the lock token, the second unchanged; `tornIn s Ls dir` from
   `TailTorn` and `TornHandle`, the latter from the exact tail, §31.2 item 7), threaded through
   `walInvBody_pinAll` (or a wrapper after it, before `Hcl`). Insert before the commit's `Hcl`, after `pinAll`.
2. **`ValidSnapshotEntries`**: combine `specPinned`'s post with item 1's disjunct into §15.2's first item (spec
   text exactly §15.2), plus its docstring sentence.
3. **`WAL.ReadAll`** spec text (§15.2) and its proof's use of the atomic precondition; `etc/gen-link.py --walfs`
   (with `LAKE_OPTS`); WalTester's `restartRead` (its TOP-LEVEL statement unchanged).
4. Step 13: full build, `etc/tier-check.py --check`, `etc/tcb-report.py --check` + the three WAL collections.

### 39.3 Per-file table (changes over §38.5)
| file | state |
|---|---|
| `VseAttemptPure`, `VseAttemptLemmas`, `UnsavedDefs`, `Unsaved`, `validSnapshotEntriesPinned`, spec `validSnapshotEntries` | check |
| `Ghost` (`walTornAuth_insert`), `Inv`/`VsePin` (insertion), `ValidSnapshotEntries`, specs `ValidSnapshotEntries`/`WAL__ReadAll`, `WAL__ReadAll` proof, `Link`, WalTester | not started (39.2) |
| all others | as §38.5 |

## 40. W1T-34 (2026-12-01): §39.2 items 1-3 done in the WAL (WIP); next WalTester's `restartRead`, then step 13

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t34-wip.patch` (`git apply` on the head; = W1T-33's patch plus this session's edits; **no
`sorry`**). The WAL's files all check (`etc/lean-check.py --fast`, 0 errors); the tree does not build yet: WalTester's
`restartRead` (item 3's last part) is not adapted. `Link.lean` not yet regenerated.

### 40.1 Done (each checked with `etc/lean-check.py --fast`, 0 errors)
- `Ghost`: `walTornAuth_insertG`/`_insert` (insert `(dir, incOf I dir)`, or reuse the existing element;
  `Tc' = <[dir := ()]> Tc`), `walTornAuth_lookup` (`walTornI dir (incOf I dir)` and a quarter ⇒ `dir ∈ Tc`).
- `TailTorn`: `drop_vals_of_tailLast`, `tornAt_of_tailLast` moved down from `ZteWalTail` (unchanged).
- `Inv`: `tornHandle_of_idle` (§31.2 item 7: `TornHandle` of an idle torn tail, `WalAbsD.lastEx`);
  `walTornRes_insert` (`T !! dir = none`, `tt dir`); `walTailsRes_tornIns` (lock held: `¬ TailTorn ∨ walTornI dir
  (incOf I dir)`); `walTailsRes_tornLook`, `walTailsRes_tornOr` (`P ∨ walTornI` ⇒ `P ∨ tornIn`).
- `RepairPin`: `walInvBody_pinIdle`'s post gains `⌜¬ TailTorn C Mr d lay⌝ ∨ walTornI dir (incOf I dir)` (the
  insertion, after `walTailsRes_idle`, before the lock's quarter goes back); `walInvBody_pinLast` drops it.
- `VsePin`: `walInvBody_pinAll` takes and returns `walIncQ I0`, its disjunct at `incOf I0 dir`
  (`walLockedTokI_incQ_agree`); `walInv_openAll`'s pinned arm gains `⌜¬ TailTorn C Mr d lay⌝ ∨ walTornI dir ic`
  (the pin before the commit, so the AU's quarter fixes `ic`).
- `ValidSnapshotEntries`: spec text exactly §15.2 (and §2.4's sentence); proof: `specPinned`'s torn arm and the
  pin's disjunct give `walTornI dir ic ∗ ∃ L, walSnapsAt ps L` (the `¬ TailTorn` side contradicts).
- `WAL__ReadAll` spec: text exactly §15.2 (and §2.5's sentence, in the first paragraph).
- `ReadAllRegCommit`: `walInvBody_readReg` takes `P` and `⌜P⌝ ∨ walTornI dir i`, returns `⌜P ∨ (TailTorn ∧
  TornHandle)⌝` (of the registered `d`, `lay`; `walTailsRes_tornOr` before the registration); the law's proof passes
  `True`. `walInv_readCommitReg` takes `Pre Pre2`, the AU `⌜Pre d⌝ ∗ (⌜Pre2 d⌝ ∨ walTornI dir ic)` (opened before
  `readReg` now), its pure post gains a last conjunct `Pre2 dc ∨ (TailTorn ∧ TornHandle)`.
- `WAL__ReadAll` proof: `readAll_pre_of_ne0` (new: no type-0 record in the read ⇒ `Y = []` ⇒ not `TornAt` at
  `wr = z0`, against `TornHandle`); the three uses of the newest-pair premise get it from that (the eof branch by
  `rdLoopP_typ_ne`, the success by `readAllFoldP_typ0` on `hfold`); `hpre1` is now `openPos ∧ mono`.

### 40.2 Next, in order
1. **WalTester `restartRead`** (`WalTester/Proof/.../examples/etcd/wal/`; TOP-LEVEL statement unchanged): VSE's post
   (line ~102) is now `walSnapsAt ps (walValidSnaps …) ∨ walTornI dir ic ∗ ∃ L, walSnapsAt ps L`: fold it into
   `∃ L, walSnapsAt ps L ∗ (⌜L = walValidSnaps …⌝ ∨ walTornI (tWalDir e.area) ic)` and run the newest-pair loop over
   `L` (lines 120-200 name `walValidSnaps (d.H…) d.cut` ~8 times); `RestartAu.tInv_readAu` gains a persistent
   disjunct (AU pre `walDiskAtI … 0 d' ∗ ⌜P d'⌝ ∗ (⌜P2 d'⌝ ∨ walTornI … 0)`, from `□ (⌜P2 d⌝ ∨ walTornI … 0)`
   since `d' = d`); check VSE's `ic` there is `0` (ReadAll's `i`). `hnp1` (line 291) splits into `P` and `P2`.
2. `LAKE_OPTS=--packages=/shared/tmp/manifest-d76f.json etc/gen-link.py --walfs` (Unsaved's `fmt.ErrorfErrs`).
3. Step 13: full build, `etc/tier-check.py --check`, `etc/tcb-report.py --check` + the three WAL collections.

### 40.3 Per-file table (changes over §39.3)
| file | state |
|---|---|
| `Ghost`, `TailTorn`, `ZteWalTail`, `Inv`, `RepairPin`, `VsePin`, `ReadAllRegCommit`, `ValidSnapshotEntries`, `WAL__ReadAll`, specs `ValidSnapshotEntries`/`WAL__ReadAll` | check |
| WalTester `restartRead`/`RestartAu`, `Link` | not started (40.2) |
| all others | as §39.3 |

### 40.4 Spec texts changed on the branch (before/after)
- `ValidSnapshotEntries.spec`'s post: §15.2's first item, exactly.
- `WAL.ReadAll.spec`'s AU: §15.2's second item, exactly.
- `validSnapshotEntries.specPinned` (decided, §38.2/§39.1).
Internal (not spec text): `walInv_readCommitReg`, `walInvBody_readReg`, `walInvBody_pinIdle`, `walInvBody_pinAll`,
`walInv_openAll` gain the parameters/conjuncts above (forms decided under "internal lemmas").

## 41. W1T-35 (2026-12-01): §40.2 item 1 done, Link regenerated; full build RED in `Unsaved` (WIP); stopped at the context limit

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (notes only). Lean is uncommitted,
`/shared/tmp/w1type/w1t35-wip.patch` (`git apply` on the head; = W1T-34's patch plus this session's edits, the
regenerated WAL `Link.lean` included; **no `sorry`**). Full build `20261201-010843-3596898` fails in ONE module,
`Proof/go_etcd_io/etcd/server/v3/storage/wal/Unsaved.lean:195`; its importers were not built.

### 41.1 Done
- `RestartAu.tInv_readAu` (internal): takes `P P2 : WalDur → Prop`, `hP : P d` and `□ (⌜P2 d⌝ ∨ walTornI (tWalDir
  e.area) 0)`; its AU pre is `walDiskAtI … 0 d' ∗ ⌜P d'⌝ ∗ (⌜P2 d'⌝ ∨ walTornI … 0)` (ReadAll's shape). Checks.
- `restartRead.wp_proof`: VSE's post folded into `#HL : ∃ L, walSnapsAt ps L ∗ (⌜L = walValidSnaps …⌝ ∨
  walTornI (tWalDir e.area) 0)`; the newest-pair loop runs over `L`; `hnp1` = `openPos ∧ commitMono`, the persistent
  `Hnp2` (`some pr = walNewestPair (walValidSnaps (walOpenRaise pr dc)…) ∨ walTornI … 0`) from `HLt`, `hdH`, `hdcut`.
  VSE's `ic` and ReadAll's `i` are both `0`. Checks (`lean-check -a --fast`, 0 errors). WalTester's Spec files and
  top-level statement untouched by this session (the WIP's WalTester diff is these two proof files only).
- `etc/gen-link.py --walfs`: `wal.wp_Unsaved` gains `fmt.wp_ErrorfErrs` (the only change). All 68 gen-link modes
  (gates' loop) and `gen-btree-link` match. `etc/tier-check.py --check`: ok (204 known).

### 41.2 Next, in order
1. **`Unsaved.lean:195`**: `ihave %hstl := preceipt_lt _ $$ Hstp` fails: `Hstp` is now `⧖ d.H.length ∗ (⌜¬ TailTorn
   walCodec Mr d lay⌝ ∨ walTornI dir ic)` (`walInvBody_pinIdle`'s post, §40.1, RepairPin). Split it where it is
   introduced (`⟨Hstp, Htorn⟩`) and use `Htorn` wherever W1T-33's Unsaved needed the disjunct (or drop it if unused).
   W1T-34's "everything in the WAL checks" missed this file after the post changed.
2. Rerun the full build (all roots). Then `etc/tcb-report.py --check` + `--collection` the three WAL collections
   (`--check`): axioms/sorries/opaques must be unchanged. Tier-check once more.
3. If green with no sorry: commit Lean + Spec + `Link.lean`; record the spec before/afters below.

### 41.3 Spec before/afters (for the commit; texts as in the WIP, `git diff -- Spec`)
- `wal.ValidSnapshotEntries.spec` post: `walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut)` →
  `(walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut) ∨ WalFs.walTornI dir ic ∗ ∃ L, walSnapsAt ps L)`.
- `WAL.ReadAll.spec` AU pre: `⌜some s = walNewestPair (walValidSnaps …) ∧ walOpenPos … s.1 ≤ d.unl ∧ walCommitMono …⌝`
  → `⌜walOpenPos … s.1 ≤ d.unl ∧ walCommitMono …⌝ ∗ (⌜some s = walNewestPair (walValidSnaps …)⌝ ∨ WalFs.walTornI dir i)`.
- `validSnapshotEntries.specPinned` success: `walSnapsAt ps (walValidSnaps …)` → `(walSnapsAt ps (walValidSnaps …) ∨
  ⌜TailTorn walCodec Mr d lay⌝ ∗ ∃ L, walSnapsAt ps L)`.

## 42. W1T-36 (2026-12-01): stage 3 DONE and committed (`d09733d2b5`); next stage 5

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this notes commit on top of `d09733d2b5` (Lean + Spec + Link of
stages 3-4, one commit; nothing uncommitted).

- §41.2 item 1: `Unsaved.lean:165` splits the pinned case's last conjunct as `⟨#Hstp, -⟩` (the `¬TailTorn ∨ walTornI`
  disjunct of `walInvBody_pinIdle`'s post is unused there: `Unsaved`'s Type-0 arm already errs). Checks (`-a`).
- Full build `20261201-013003-3683095` (all roots, 32563 jobs): green. No `sorry` added (`git diff` has no `+…sorry`).
- `etc/tier-check.py --check`: ok (204 known). `etc/tcb-report.py --check`: matches (355 axioms, 0 sorries, 86 opaques);
  collections `wal-fsext` (12/0/2), `wal-safe` (18/0/3), `wal-tester` (11/0/2): match. Trust base unchanged.
- Files changed outside the WAL proofs: the three spec texts of §41.3 and WalTester's `restartRead`/`RestartAu` proofs
  (stage 4 of §15.6, done in W1T-35's WIP); no top-level statement (WalTester's included), axiom or trusted text.

Next: stage 5 (the crash owes `RestEnc`/`HeadAt`: W1's `W1Bytes`, §17 and §27-§28: a Save record's byte 9 read back 0
is `frame_set01` with `b9 = 0`; `CrashTo`'s `PendStopW` from the crash's own torn frames, no longer excluded by W1),
then the coordinator's review and the land stop.

## 43. W1T-37 (2026-12-01): the stage-5 design (for the user's review; no Lean edited)

**START HERE.** Branch `w1-typebytes/2026-11-30`, head `1354a2d33c` + this notes commit. Stage 5 is designed
below and **not started**. Verdict: the trusted claim on bytes 8-9 is **not needed** (it excludes no behaviour
the proof must exclude), but dropping it costs more than §5's "0.5 session": the proof uses it in one place
beyond the crash's own torn frames (43.3), which needs a new invariant conjunct and a new (proved) codec law.
Estimate **4-5 agent sessions**, the trusted edit last; every step before it builds against today's W1.

### 43.1 The trusted text, before and after

The only trusted text about bytes 8-9 is `Proof/go_etcd_io/etcd/server/v3/storage/wal/W1.lean` (the premise of
WalTester's `etcd_wal_safe.spec` through `TopLevelDefs.lean:44`, `tQ := W1 walCodec`; no other top-level statement
names W1: `git grep storage.wal.W1` finds only `Abs.lean` and that file). `GooseLang/Ext/Fs/Impl.lean` and the
OsFile semantics say nothing of WAL frames (the crash rule is per byte, `data_crash_candidates.go`); `W1Bytes`,
`RestEnc`, `HeadAt` occur only in `Proof/.../wal/` (defs tier, not trusted).

**Before** (as of `d09733d2b5`):

- `W1.lean:202-205`
  ```lean
  def AsOfW (cs : Nat → Cands) (v : Nat → w8) (o len : Nat) : Prop :=
    (∀ b, o ≤ b → b < o + len → v b = valAt (cs b) 0) ∨
    ∃ n, 0 < n ∧ ∀ b, o ≤ b → b < o + len →
      ∃ p, latestAt (cs b) n = some p ∧ v b = p.1 ∧ 0 < p.2
  ```
- `W1.lean:266` `def AsOfOne (f f' : OsFile) (o len : Nat) : Prop := AsOfW f.cand f'.cache o len`
- `W1.lean:270-276` `W1` applies `AsOfOne f f' p.2 (frameCore (fs.getD p.1 []) p.2)` to each accepted frame
  (`frameCore`, `:86`: `8 +` the record's size: length word and **every** record byte, `Type` included).
- Header `:25-29`: "(The core is all of the record's bytes, its `Type` field, bytes 8-9 of every frame etcd writes,
  included: more than the approved text's bytes. Kept so by the user's decision, 2026-11-30, `w1-restate.md` §30:
  exempting bytes 8-9 lets the reader accept a torn frame's `Type`-0 record and go on, which the WAL's specs cannot
  state.)"
- Header `:45-53`, the bullet "a tear confined to the record's `Type` field ... W1, which says the core is one
  moment's, **excludes that crash**: the CRC evidence does not justify it. ... The user decided (2026-11-30) to keep
  W1 as stated, not to weaken it to the `Data` bytes and prove the type field's case from wire facts (W3)."

**After** (the `w1-restate.md` §5 form; `W1` itself and `frameCore` unchanged):

```lean
/-- The bytes W1 is about in the frame core `[o, o + len)`: all but bytes 8-9 (in every frame etcd
writes, types 1-6, the record's `Type` field: its tag and one-byte varint). -/
def W1Bytes (o len b : Nat) : Prop := o ≤ b ∧ b < o + len ∧ b ≠ o + 8 ∧ b ≠ o + 9

def AsOfW (cs : Nat → Cands) (v : Nat → w8) (B : Nat → Prop) : Prop :=
  (∀ b, B b → v b = valAt (cs b) 0) ∨
  ∃ n, 0 < n ∧ ∀ b, B b → ∃ p, latestAt (cs b) n = some p ∧ v b = p.1 ∧ 0 < p.2

def AsOfOne (f f' : OsFile) (o len : Nat) : Prop := AsOfW f.cand f'.cache (W1Bytes o len)
```

(`AsOfW.congr`/`.weak`/`.of_last`/`.split_zero` and `W1Sat` restated over `B`; their proofs only shrink.) Header:
`:25-29` → "The core's bytes 8-9 (the record's `Type` field: its tag `0x08` and the one-byte type) are exempt: a
torn type is proved harmless (`w1-typebytes-design.md`): the reader reads it as a record of `Type` 0, `ReadAll`
fails on it, `ValidSnapshotEntries` and `Repair` read past it." The bullet `:45-53` → "a tear confined to the
record's `Type` field passes the CRC with no collision, as a record of another type. W1 says nothing of those two
bytes: the byte under an unsynced frame is zero (`fallocate`'s zeros, `ZeroToEnd`), so the torn type is 0 (or the
tag 0, which the decoder refuses), and the WAL's proof handles it (`TailTorn`, `walTornI`)." The approved English
text (`w1-restate.md` §5: "length word, CRC field and `Data`") then matches the Lean exactly.

**What shrinks.** No axiom, `sorry` or opaque: `etc/tcb-baseline.txt` and the `wal-fsext`/`wal-safe`/`wal-tester`
collections' lines stay identical (W1 is a definition; `--check` must still match). What shrinks is the meaning of
the premise `tQ` of `etcd_wal_safe.spec`: it claims nothing of 2 bytes per accepted frame (a weaker premise, a
stronger theorem); `etc/theorem-loc.py etcd_wal_safe` counts the same premise file, a few lines longer (`W1Bytes`).
The codec law of 43.4 is proved from the concrete decoder (`Codec.lean`), not trusted.

### 43.2 Where the crash is, what the invariant gives there

W1 enters at one place: `walInv_crash` (`Crash.lean:257`) → `walCrash_pure` (`CrashPure.lean:586`) →
`crashGood_exists` (`:478`) → `w1G_of_W1` (`Abs.lean:912`, W1 over the state to `W1G`, `:877`, over the ghost
candidates). `W1G` is consumed by the last segment's crash producers of `CrashTo` (each ends in `PendStop.toW`):

| producer | the tail | W1 used for |
|---|---|---|
| `crashTo_tailL` (`TailCrash.lean:400`, `tail_decode` `:524`, `.toW` `:580`) | exact (`TailCands`) | frames past the sync = intended |
| `crashTo_tailW` (`TailCrashW.lean:209`, `tail_decodeV` `:336`, `.toW` `:392`) | resize window (`TailShape`) | same |
| `crashTo_tailR` (`TailCrashRep.lean:557`, `hag` `:661`, `pendStopW_transfer` `:699`) | `RepOld`: Repair's truncate / `ReadAll`'s zeroing from `pendOff` | frames from `wr` on = `old`'s |
| `crashTo_tailP` (`TailCrashPend.lean:66`) | zero length word at `wr` | none |

and transported unchanged in form by `CutCrash` (`:204,236`), `PurgeW1` (`:103-126`), `RzW1` (`W1G.prefix`, `:76`),
`TailCrash.w1G_sync` (`:699`), `TailSyncIdle` (`:126`), `TailSyncWin`, `TailSyncLayP`, `WinCrash` (all: a frame
wholly as of the sync satisfies the narrower clause a fortiori).

What the invariant gives at the crash, without W1: `TailVals` (`TailCrashPure.lean:158`, from `TailCands.vals`/
`TailShape.vals`): every byte of the crashed tail is the intended stream's, or zero past `max so z0`. So bytes 8-9
of every frame past the sync are `{intended, 0}`, which is what the wire lemma (`decStep_frame_torn_stopAt`,
`WalEncDecode.lean:337`, from `dec_zero`/`dec_typ0`) needs. **The gap at the exact and window tails**:
`tail_frame_matchV` (`TailCrashPure.lean:307`) and `tail_decodeV` (`:426`) conclude "the reader accepts nothing at
`R.take j`" from the whole core; with `W1Bytes` they must conclude `PendStopW`'s last three conjuncts instead:
at the first frame not accepted intact, the reader stops or accepts `frame ((encRec y).set 1 0)` (`StopAt`,
`HeadAt`); past it, the reader keeps walking the intended boundaries (the length word and `Data` are covered, the
chain does not read the type for non-CRC records), each record intact or of `Type` 0 (`RestEnc`, needing
`RecEnc` of every writer record: a new `DsEnc` lemma beside `dsTyp_opDs`, `WalEncRecs.lean:353`). The
decomposition `R.take j = LI ++ chainRecs … (pendDs es)` is unchanged (any `j`).

### 43.3 Risk check: the one place W1's bytes-8-9 claim does real work

**The crash's own torn frames** (the question asked): yes, the per-byte crash rule leaves a frame whose type byte
is the zero under it while its length word, CRC and `Data` are the intended ones, so the tail stays decodable
past it; the proof above covers it from `TailVals`, no trust needed.

**The `RepOld` window** (`crashTo_tailR`) is the real gap. A crash between `Repair`'s `ftruncate` and its end, or
inside `ReadAll`'s `ZeroToEnd` from `pendOff`, leaves each byte from `wr` on as `old`'s (stamp 0) or a resize's
zero. Today W1 forces an accepted frame's whole core to be `old`'s, so the reader stops where `old`'s does
(`decStep_congr`). With `W1Bytes`, bytes 8-9 may be zero while the rest is `old`'s: a frame `old`'s reader rejects
could become accepted with byte 9 zeroed, and `old`'s bytes are not known to be a writer's (the invariant keeps
only `PendStopW` of `old`). Example the model admits with no further fact: `old`'s frame at its stop has tag `0x08`,
a byte 9 that is a varint continuation (`0x80`) making `decRec` fail, intact CRC and `Data`; zeroing byte 9 gives a
decodable record whose CRC matches: accepted, of `Type` 0, not a `TornHead` (so `HeadAt` fails). In reality
`old` past `z0` came from a crash over zeros, so byte 8 is `0x08` or 0 and byte 9 a writer type or 0; that fact must
be **kept in the invariant**:

```lean
/-- **Bytes 8-9 of every frame on the reader's path from `off` are a writer's or zero** (its accepted frames and the
frame it stops at): the length word zero, or byte 8 `0x08`/0 and byte 9 a non-CRC writer type or 0. -/
def Typ89 (C : WalCodec) (img : List w8) (off : Nat) (c : w32) : Prop := ∀ p ∈ readerPath C true img off c,
  leToU64 ((img.drop p).take 8) = 0 ∨
  (img.getD (p+8) 0 = 0x08#8 ∨ img.getD (p+8) 0 = 0) ∧
  (img.getD (p+9) 0 = 0 ∨ (TypOk' (img.getD (p+9) 0) ∧ img.getD (p+9) 0 ≠ 4))
```

(A sketch: `readerPath` = `acceptsFrom` plus the stop offset, `TypOk'` a byte in 1..6.) It survives mixing with zeros (0 is in every set), so a
`RepOld`-window crash re-establishes it for the new `old` without W1, and the crash proper gives it from `TailVals`
(every offset on the path is an intended boundary, a non-CRC record past the synced headers, or past the stream,
zeros). With the new codec law (43.4), zeroing bytes 8/9 of a frame satisfying `Typ89` rejects (byte 8, `dec_zero`)
or accepts exactly when the original is accepted, as `Type` 0 (byte 9); so `pendStopW_transfer`'s `hag` weakens to
`W1Bytes` and the stop, the head and `RestEnc` transfer. So the claim is replaceable: stage 5 does **not** weaken the
model and does not raise a statement question.

**The stock-ext4 configuration** (the semantics examples): the per-byte rule allows the bytes-8-9-only tear
(`data_crash_candidates.go`), but no measured mechanism produces it: sector/page tears are at 8-aligned offsets and
bytes 8-9 sit in one aligned word (§0 item 4); mechanism A (`data_torn_source_page.go`) tears at a source-page
crossing at any byte, but it keeps a write's prefix and loses its suffix, so a frame torn at `o+10` keeps its type
and loses its `Data` (rejected by the CRC). A type-only tear needs bytes 8-9 lost and 10+ landed, which none of the
examples allows on the stock-ext4 configuration. So today's claim excludes a crash the model admits and the stock-ext4 configuration (as measured) does not produce;
dropping it is a pure weakening of the premise, as §1 said. No soundness finding.

### 43.4 Steps (riskiest first) and estimate

Steps 1-4 need no trusted edit: the new `W1G` (over `W1Bytes`) follows from today's W1 (`w1G_of_W1` keeps
working: the narrower clause is implied), so the proof is finished and built before the hard stop.

1. **The crash's decoding (1.5 sessions; riskiest: the trichotomy lemma and its walk past a head).** A new
   `WalCodec.Ok` field, proved in `Codec.lean` from the Wire decoder (not trusted):
   `dec_typ_set : x.head? = some 0x08 → t.toNat < 128 → (decRec (x.set 1 t)).isSome = (decRec (x.set 1 0)).isSome`,
   the two records agreeing but for `typ ∈ {t, 0}` (equal if a later field 1 overrides). `TailAsOf` over `W1Bytes`;
   `tail_frame_matchV` → intact / torn head / rejected; `tail_decodeV`/`tail_decode` conclude the `PendStopW`
   tail (`StopAt`, `HeadAt`, `RestEnc`) and `Typ89`; `DsEnc` (writer records are `RecEnc`) and "records past
   the headers are not CRC records". Check: `etc/lean-check.py` on `Codec`, `WalEncDecode`, `WalEncRecs`,
   `TailCrashPure`.
2. **`Typ89` in the invariant (1.5 sessions + full build).** As `PendStopW`'s sixth conjunct (recommended: every
   producer is already a `PendStopW` producer) or a `WalAbsD` field beside `tailStop`. Producers: the three crash
   lemmas (step 3), `PendStop.toW` callers with a zero length word (`HandlePend.pendStopW_of_vals`, F-Z tails:
   `pendStop_zeroWord`), `RepairDecode:449`, `TailTorn.take` (`:432`), the congr/transfer lemmas (`Abs.lean:456`,
   `TailSyncLayP`, `TailSyncPendE`, `ZteWalTail`, `FdatasyncLentE`). Consumer: `TailCrashRep`'s
   `restEnc_transfer`/`headAt_transfer`/`pendStopW_transfer` (`:186-400`) over `W1Bytes` with `Typ89`.
3. **The producers (1 session).** `crashTo_tailL`/`_tailW` on step 1's lemma (no `.toW`), `crashTo_tailR` on step
   2's transfer; `W1G` over `W1Bytes` (`Abs.lean:877`), `w1G_of_W1` from today's W1, the transports (`CutCrash`,
   `PurgeW1`, `RzW1`, `w1G_sync`, `TailSync*`, `WinCrash`). Full build; collections unchanged.
4. **Hard stop: the trusted text (report the 43.1 before/after to the coordinator; the user reviews).**
5. **The trusted edit (0.5 session + full build).** `W1.lean` per 43.1, `w1G_of_W1` restated (one line),
   the Go example and `doc.go` (43.5) in the same commit; `etc/tcb-report.py --check` and the three collections;
   gates; land stop.

Total 4.5-5 sessions (one or two full builds: after step 3 and after step 5).

### 43.5 Go semantics examples that change

W1 has **no example of its own** today: `examples/osfs/semantics/doc.go:140-142` lists it under `premise_p1.go` (renamed 2026-12-05: `assumption_p1.go`)
("(etcd's crash theorems; pending review, D6 Q2, 2026-11-24) AsOfOne, AsOfW, W1Sat"), whose text is minibolt's P1
only. With the trusted edit (CLAUDE.md: same commit): a new `premise_w1.go` (`W1Premise`): a frame appended over
preallocated zeros, then a crash; Decision (not part of the semantics; a client premise of the WAL's crash
theorems); Lean `W1.lean`: `W1`, `W1Bytes`, `AsOfW`, `AsOfOne`, `W1Sat`; **allowed under the premise**: the frame as
of the sync (zeros), the intended frame, any mix the reader rejects, and the intended frame with bytes 8-9 from any
of their states (its type torn to 0: accepted as `Type` 0, proved harmless); **excluded**: a mix of the length word,
CRC field and `Data` (bytes other than 8-9) that the reader accepts and that is no one moment's; **why**: the WAL
relies on CRC32-C to reject a torn `Data` (`decoder.go:133-150`); assumed (W3), with the W4c CP1 runs as support,
nothing assumed of bytes 8-9. `doc.go`'s row moves from `premise_p1.go` (renamed 2026-12-05: `assumption_p1.go`) to `premise_w1.go`. No data/meta example
changes (the semantics is untouched). Optional evidence for `dec_typ_set` beside `record_typ0_test.go`
(`examples/stdlib/walpb/`): `proto.Unmarshal` of `08 t …` and `08 00 …` succeed together.

## 44. W1T-38 (2026-12-01): §43.4 step 1, first half: `dec_typ_set` and the trichotomy lemma (committed)

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this commit (on `cce4a92451`). Additive Lean only:
no existing statement or definition changed; `W1.lean` untouched (decided by etcd-grove-03: steps 1-3 build
against today's W1).

- `wal/Codec.lean`: **`walCodec_dec_typ_set`** (proved from `Wire.lean`'s decoder, no trust):
  for record bytes `x` with `x.head? = some 8#8` and `t.toNat < 128`, `decRec (x.set 1 t)` and `decRec (x.set 1 0)`
  succeed together, and their records are equal (a later field 1 overrides) or `r = {r' with typ := ofNat t}`
  with `r'.typ = 0`. Helpers `decodeLoop_typ`, `lastVarint_typ(_ne)`, `lastLen_typ`. It is a theorem about
  `walCodec`, **not yet a `WalCodec.Ok` field**: adding the field changes `WalEncDecode.lean` (most of the WAL
  rebuilds); do it in step 2, where `TailCrashRep`'s transfer (generic over `C`) first needs it, with the full
  build that step needs anyway (or take it there as a hypothesis the link discharges with this theorem).
- `wal/TailCrashPure.lean`: `TailAsOfB` (`TailAsOf` but bytes `o+8`, `o+9`: the `W1Bytes` form), `TailAsOf.toB`,
  and **`tail_frame_matchB`** (the trichotomy): under `TailVals`, `TailAsOfB` and `∀ y ∈ R, TypOk y`, a frame the
  reader accepts at a record boundary `p` is the intended frame, or `max so z0 ≤ p` and it is
  `frame ((encRec y).set 1 0)` (a torn head); byte 8 zeroed is refused (`dec_zero`). The crash's own torn
  frames need only `dec_zero`/`dec_typ0` (bytes 8-9 ∈ {intended, 0} from `TailVals`); `dec_typ_set` is for
  the `RepOld` transfer (step 2).
- Checks: `etc/lean-check.py -a` on both files, 0 errors; build of both modules
  `20261201-020245-3695776` green. No `sorry`, axiom or opaque added (TCB not rerun: no existing definition
  changed, nothing below the roots uses the new names yet).

**Next (rest of step 1).** `tail_decodeB` beside `tail_decodeV` (`TailCrashPure.lean`), same induction over
`ys`, hypotheses `hW` over `TailAsOfB` and `hty`, conclusion: `∃ j, jE ≤ j ≤ |R|, recFrames (R.take j) <+: img`,
`StopAt` and `HeadAt`-raw (an accepted record there comes from a torn head: `tail_frame_matchB`'s second case, then
`dec_typ0`) at `(|recFrames (R.take j)|, chainEnd c0 (R.take j))`, and `∀ y ∈ (walDecodeFrom C true img that c).recs,
y.typ = 0 ∨ y ∈ R.drop j` (walk past a torn head: `dec_typ0` keeps `crc` and `data`, so the chain after it is
`chainEnd (R.take (j+1))`, the next frame again by the trichotomy). The torn head's `TornHead` side conditions
(`¬(crcType ∧ data = [])`) come from `max so z0 ≤ p`: the records past the sync are no CRC records (a caller fact,
from the writer's records past the headers). Then `tail_decode` (exact tail) over `AsOf`→`TailAsOfB` (`.toB`),
the `DsEnc` lemma (writer records are `RecEnc`, beside `dsTyp_opDs`, `WalEncRecs.lean:353`), and the callers
(`crashTo_tailL`/`_tailW`) switch in step 3.

## 45. W1T-39 (2026-12-01): §43.4 step 1 done (committed, additive); step 2 begun (WIP)

**START HERE.** Branch `w1-typebytes/2026-11-30`, head = this notes commit, on `460000a279` (step 1's rest).
`W1.lean` and all trusted text untouched (decided by etcd-grove-03: unchanged until the user's review, §43.4 step 4).

**Done (commit `460000a279`, all in `wal/TailCrashPure.lean`, additive; module build `20261201-020839-3702111` green, no `sorry`):**
- `jE_le_of_frames`; `decStep_tornHead` (a torn head of a non-CRC record is accepted as `{y with typ := 0}`, same
  length, chain `crcNext c y`: `enc_typ0` + `decStep_frame`).
- `tail_walkB`: from a record boundary, under `TailVals`/`TailAsOfB`, every record the reader accepts is of `Type` 0
  or one of the records still to come (the walk past torn heads).
- **`tail_decodeB`** (and `tail_decodeB_cands`, over `TailCands`/`AsOf` via `.toB`): hypotheses as `tail_decodeV`
  plus `hty : ∀ y ∈ R, TypOk y` and `hnc : ∀ y ∈ R.drop jE, y.typ ≠ crcType`, `hW` over `TailAsOfB`; conclusion
  `∃ j, jE ≤ j ≤ |R|, recFrames (R.take j) <+: img`, `StopAt`, the raw `HeadAt` (`TornHead`), and every record
  accepted from there `typ = 0 ∨ ∈ R.drop j` (with `recEnc_recsOf`: `RestEnc`).
- `DsEnc`/`DsNoCrc` (+ `append`/`flatMap`), `recEnc_chainRecs`, `noCrc_chainRecs`, `dsEnc_{hdrDs,opDs,pendDs}`,
  `dsNoCrc_{opDs,pendDs}`, **`recEnc_recsOf`** (every record of a one-file WAL is `RecEnc`), **`noCrc_recsOf_drop`**
  (no CRC record past the three headers: the caller's `hnc`, `jE ≥ 3`). Placed in `TailCrashPure` (not
  `WalEncRecs`, as §43.2 said: `RecEnc` is declared in `wal/Abs.lean`).

**WIP (`/shared/tmp/w1type/w1t39-wip.patch`, applies to `TailCrashRep.lean` before `restEnc_transfer`; it
elaborates, proof `sorry`):** `Typ89At img p` (word zero, or byte 8 ∈ {`0x08`, 0} and byte 9 ∈ {0} ∪ 1..6 \ {4}),
`Typ89 C img off c` (on `acceptsFrom … off c` and the stop `(walDecodeFrom …).off`), `DecTypSet C` (the
`walCodec_dec_typ_set` statement over `C`; becomes a `WalCodec.Ok` field per decision (b)), and
**`decStep_congrB`**: the image accepts at `p`, agrees with `old` on the core but bytes `p+8`/`p+9`, which are
`old`'s or 0, `Typ89At old p` ⟹ `old` accepts at `p` with the same `len`, `c'`, record `r' = r ∨ r.typ = 0`. Proof
plan in its docstring. Note: `decStep_core_bound`/`decStep_congr` are reused; when `frameCore img p ≤ 9` byte 9 is
outside the core (then byte 8, if inside, is nonzero by `dec_zero` hence `old`'s); a forward lemma
`decStep_accept_rec` (accept ⟹ `decRec ((bs.drop (off+8)).take (frameCore bs off - 8)) = some r` and the CRC
branch) will make the unequal-byte-9 case short.

**Next (step 2, in order).** (1) Prove `decStep_congrB`. (2) `restEnc_transfer`/`headAt_transfer`/
`pendStopW_transfer` over `W1Bytes`-shaped `hag` + `hvals` + `Typ89` of `old` at the run's end (img's path stays on
`old`'s path, same chain values; `HeadAt`: `old`'s torn head has byte 9 = 0, so the image's whole core is `old`'s;
inside the pending run a torn entry frame is the image's stop, `TornHead` from the entry record); the transfer's
output also owes `Typ89` of the image (per byte `old`'s or 0: stable). Keep the old lemmas until the producers
switch. (3) Move `Typ89At`/`Typ89` to `Abs.lean` and make `Typ89` `PendStopW`'s sixth conjunct; `dec_typ_set` the
`Ok` field (`walCodec_dec_typ_set` discharges it, `Codec.lean`); fix the producers listed in §43.4 step 2
(`etc/importers.py --uses PendStopW … --files`: 15 files, `TailTorn` 9 uses, `Abs` 8). The `PendStop.toW` callers
need `Typ89At` at the stop: free for a zero length word, otherwise from the caller's image facts (check each
caller first: the riskiest part left). (4) Full build (all roots), tier check, TCB `--check` + the three
collections.

## 46. W1T-40 (2026-12-01): step 2 continued; the `PendStop.toW` caller survey (written first)

### 46.1 Survey: can each `PendStop.toW` caller supply `Typ89At` at the stop frame?

Verdict: **yes, every caller** (no design step false). Six are free (the length word at the stop is zero);
the third kind needs one new codec law, proved from the Wire encoder (not trusted), the bytes-8-9 analogue of
`enc_typ0`: **`enc_head : TypOk r → (C.encRec r).take 2 = [8#8, BitVec.ofNat 8 r.typ.toNat]`** (a type in
1..6 is the first field, tag `0x08`, one varint byte; `walRecEnc` = `recEnc (recOf r)`, the same `simp` as
`enc_typ0`'s proof). It becomes a `WalCodec.Ok` field beside `dec_typ_set` (forms decided).

| caller | the image at the stop | `Typ89At` from |
|---|---|---|
| `CutSynced.lean:180` | zeros from `off` (`decStep_zeros`) | word zero |
| `CutLay.lean:209` | zeros (`decStep_zeros`) | word zero |
| `HandlePend.lean:87` (`pendStopW_of_vals`, zero branch) | `pendStop_zeroWord` | word zero |
| `TailCrashPend.lean:122` (`crashTo_tailP`) | `decStep_zeroWord` | word zero |
| `TailSyncWin.lean:168` | zeros (`decStep_zeros_any`) | word zero |
| `ZteWalTail.lean:57` (F-Z branch) | `pendStop_zeroWord` | word zero |
| `TailCrashRep.lean:382` (`pendStopW_transfer`, `stop` arm) | the image stops at `off`, where `old` has an intact entry frame; each image byte `old`'s or 0 (`hvals`) | byte 8 ∈ {`0x08`, 0}, byte 9 ∈ {`entryType`, 0}: `enc_head` on the entry record (or word zeroed: then all 0) |
| `TailCrash.lean:580` (`crashTo_tailL`), `TailCrashW.lean:392` (`crashTo_tailW`) | replaced in step 3 by `tail_decodeB` (no `.toW`) | every offset on the path is an intended boundary `j ≥ jE` (bytes intended or 0, `TailVals`): `enc_head` + `noCrc_recsOf_drop` (no type 4 past the headers); at `j = |R|` all zero |

The other `PendStopW` producers (not `.toW`): `PendStopW.take_path` (`TailTorn.lean:420`, `RepairDecode:614`):
the take's path is the original's up to `tg`, then `tg` (word zero, past the end); `Typ89At` is monotone
under "each byte the same or 0" (0 is in every set, and a zero word stays zero), so it carries.
`pendStopW_congr` (`Abs.lean:456`): same bytes from `off`. `pendStopW_of_vals` (non-zero branch): congr.

### 46.2 START HERE (W1T-40's handoff)

Branch `w1-typebytes/2026-11-30`, head = this commit. `W1.lean` and all trusted text untouched. All additive,
in `wal/TailCrashRep.lean` (section `rep`, before `restEnc_transfer`), no `sorry`; module build green (46.3).

**Done (step 2, items 1-2 of §45's "Next", part):**
- `Typ89At` (first disjunct now the byte form `∀ j < 8, getD (p+j) = 0`, as `pendStop_zeroWord`'s `hz`: the
  six zero-word callers of 46.1 pass their `hz` as is), `Typ89`, `DecTypSet` (W1T-39's, kept).
- `decStep_accept_rec` (an accepted step: word ≠ 0, record bytes decode to `r`, the chain check),
  `decStep_congr_rec` (other record bytes decoding to `r` or `r` with another non-CRC type: same step).
- **`decStep_congrB` proved** (§45's plan; the unequal-byte-9 case via `DecTypSet` on `old`'s record bytes).
- `Typ89At.mono` (each of the ten bytes the same or 0), `Typ89.head`, `Typ89.next`.
- **`typ89_transferB`** (the image's `Typ89` from `old`'s, under the `W1Bytes`-shaped `hag`, `hvals`) and
  **`restEnc_transferB`** (`restEnc_transfer` with `hag` over `W1Bytes` + `hvals` + `Typ89` of `old`).

**Next.** (1) `headAt_transferB`: as `headAt_transfer`, but derive the whole-core agreement first: bytes
≠ 8, 9 from `hag`; byte 9 (in the core only if `x.length ≥ 2`) is `x[1] = 0` in `old` (the torn head's
`set 1 0`), so the image's is 0 by `hvals`; byte 8 (in the core only if `x ≠ []`): the image's is `old`'s
or 0, and 0 is refused (`decStep_accept_rec` + `dec_zero`); `old` accepts at `off` by `decStep_congrB`.
(2) `pendStopW_transferB` (copy `pendStopW_transfer`, hyps as `restEnc_transferB`'s, output also `Typ89` of
the image at its run end: `typ89_transferB`; in the `stop` arm (image stops inside `old`'s run) `Typ89At`
from the new codec law `enc_head` of 46.1 on the entry record, `Typ89At.mono`). (3) Step 3 of §45: move
`Typ89At`/`Typ89`/`DecTypSet` to `Abs.lean` (beside `PendStopW`), `Typ89` its sixth conjunct, `dec_typ_set`
and `enc_head` as `WalCodec.Ok` fields (`WalEncDecode.lean`; proofs in `Codec.lean`: `walCodec_dec_typ_set`,
`enc_head` by `enc_typ0`'s `simp`), then the producers (46.1's table; `etc/importers.py --uses PendStopW`).
(4) Full build, tier check, TCB `--check` + the three WAL collections.

### 46.3 Checks

`etc/lean-check.py -a` on `TailCrashRep.lean`: 0 errors. Module build of `TailCrashRep`
`20261201-021853-3723992`: green, no `sorry` outside Perennial's generated code. TCB not rerun: no
existing statement or definition changed and no root reaches the new names.

## 47. W1T-41 (2026-12-01): step 2 done (`headAt_transferB`, `pendStopW_transferB`); `walCodec_enc_head` proved; step 3 not begun

### 47.1 START HERE (W1T-41's handoff)

Branch `w1-typebytes/2026-11-30`, head = this notes commit, on `3ac9a3306f`. `W1.lean` and all trusted text
untouched; everything additive, no `sorry`.

**Done (commits `a1327adbd9`, `3ac9a3306f`):**
- `wal/TailCrashRep.lean` (section `rep`): **`headAt_transferB`** (calls `headAt_transfer` after deriving the
  whole-core agreement: byte 8 by `decStep_byte8_ne`, byte 9 is the torn head's 0 in `old`); **`pendStopW_transferB`**,
  hypotheses `pendStopW_transfer`'s with `hag` over `W1Bytes` plus `hts : DecTypSet C`, `hh : EncHead C` and
  `Typ89 C old` at `old`'s run end; conclusion **written out as the six-conjunct `PendStopW`** (the five, then
  `Typ89 C img` at the image's run end): in step 3, once `PendStopW` has the sixth conjunct, replace the
  conclusion by `PendStopW C Mr img off c` (same order, defeq). At an entry frame of `old`'s run the image stops
  (`Typ89At` by `typ89At_frame` + `.mono`), accepts the same frame (byte 9 = `old`'s: recursion), or byte 9 is 0:
  it accepts the torn head as `Type` 0 (`decStep_tornHead`) and stops there, `RestEnc`/`Typ89` from `old`'s at
  `off` (`pend_restEnc_typ89`, then the `…_transferB`s). Helpers: `EncHead` (the `enc_head` law as a
  hypothesis, as `DecTypSet`), `typ89At_frame`, `Typ89.cons`/`.of_stop`, `RestEnc.cons`, `pend_restEnc_typ89`,
  `decStep_byte8_ne`, `frame_set1`, `frame_getElem_pad`, `getD_of_drop_eq`, `drop_eq_of_getD`, `getD_frame_prefix`.
- `wal/Codec.lean`: **`walCodec_enc_head`** (`TypOk r → (walCodec.encRec r).take 2 = [8#8, ofNat 8 r.typ.toNat]`,
  proved by `enc_typ0`'s `simp`): with `walCodec_dec_typ_set` it discharges `EncHead walCodec`/`DecTypSet walCodec`.

**Next = step 3 (§46.2 item 3), then item 4.** (a) Move `Typ89At`, `Typ89`, `DecTypSet`, `EncHead` (and
`Typ89At.mono`, `Typ89.head/.next/.cons/.of_stop`) from `TailCrashRep` to `Abs.lean` beside `PendStopW`;
`Typ89` its sixth conjunct; `PendStop.toW` then needs `Typ89At img (stop)` (or take it as a hypothesis).
(b) `dec_typ_set`/`enc_head` as `WalCodec.Ok` fields (`WalEncDecode.lean`; `walCodec_ok` in `Codec.lean`
fills them with `walCodec_dec_typ_set`/`walCodec_enc_head`; check `git grep 'WalCodec.Ok where'` for other
constructors), then drop `hts`/`hh` from the `…B` lemmas (use `hC.dec_typ_set`, `hC.enc_head`).
(c) The producers, per §46.1's table: the 15 modules of `etc/importers.py --uses PendStopW
Proof/go_etcd_io/etcd/server/v3/storage/wal/Abs.lean --files` (8026 lines: Abs, TailCrashRep, TailSyncLayP,
TailSyncPendE, FdatasyncLentE, TailTorn, ReadAllFiles, ReadAllEnd, FilesAtRun, TailCrashPend, HandlePend,
RepairDecode, RepairTailDefs, TailCrashPure, ZteWalTail); `crashTo_tailR` switches to `pendStopW_transferB`
(its `hag` is then over `W1Bytes`, implied by today's), `crashTo_tailL`/`_tailW` to `tail_decodeB` (+ `Typ89` at
the crash from `TailVals`: every path offset an intended boundary past the headers, `enc_head` +
`noCrc_recsOf_drop`, or zeros); the old `pendStopW_transfer`/`headAt_transfer`/`restEnc_transfer` can go once
unused. (d) Full build, `etc/tier-check.py --check`, `etc/tcb-report.py --check` + the three WAL collections.

### 47.2 Checks

`etc/lean-check.py -a` on `TailCrashRep.lean` and `Codec.lean`: 0 errors. Module build of `TailCrashRep`
`20261201-022624-3732921`: green, no `sorry` in the repository's files. TCB not rerun: no existing statement or
definition changed, no root reaches the new names.

## 48. W1T-42 (2026-12-01): step 3 begun (WIP, uncommitted: `/shared/tmp/w1type/w1t42-wip.patch`); stopped at the context limit

### 48.1 START HERE

Branch head still `ad80d9cafd`; the work is the WIP patch (apply with `git apply`). Not committed: the
tree is red past the files below (the producers of 48.3 still call the removed `PendStop.toW`).

**Done, each `etc/lean-check.py -a` 0 errors:**
- `WalEncDecode.lean`: `WalCodec.Ok` fields `dec_typ_set`, `enc_head` (statements = `DecTypSet`/`EncHead`).
  `wal/Codec.lean`: `walCodec_ok` moved after `walCodec_dec_typ_set`/`walCodec_enc_head`, fills them.
- `wal/Abs.lean`: section "W1 type bytes, stage 5" before `PendStopW`: `Typ89At`, `Typ89At.mono`, `Typ89`,
  `DecTypSet`, `EncHead`, `acceptsFrom_accept` (from `TailCrashPure`), `Typ89.head/.next/.cons/.of_stop`,
  `getD_of_drop_eq`, `typ89At_frame` (from `TailCrashRep`; all `omit [GooseExts] in`). **`PendStopW` has the
  sixth conjunct** `Typ89 C img (run end) (crcAfter …)`. `PendStop.toW` REMOVED, replaced by
  `pendStopW_nil (h : no accept at off) (h0 : Typ89At img off)` and `pendStopW_zeros (hbs : drop = zeros)`;
  `Typ89At.congr`, `typ89_congr_ge`; `pendStopW_congr` carries the sixth conjunct.
- `TailTorn.lean`: `Typ89.take_path`; `PendStopW.take_path` takes `h89` (Typ89 at the run end) — its callers
  (`RepairDecode:614`-ish) must pass it (destructure the sixth conjunct).
- `TailCrashPure.lean`: **`tail_walk89`** (Typ89 along the crashed tail's path from any boundary `≥ jE`,
  proved, by `tail_walkB`'s induction + `typ89At_frame hC.enc_head`); **`tail_decodeB`/`_cands` conclude
  `Typ89` at `j`** too (sixth item). So 46.1's "`Typ89` at the crash from `TailVals`" is proved: no design
  step false.
- `CutSynced`, `CutLay`: `pendStopW_zeros`. `ReadAllFiles`, `ReadAllEnd`: unchanged, green.

### 48.2 Next, in dependency order (`/shared/tmp/w1type/chk.sh F…` checks wal/F.lean, terse)

`TailCrash` (crashTo_tailL: switch `tail_decode` → `tail_decodeB_cands`, result is PendStopW raw; or, the
smaller step, keep `tail_decode` and give `pendStopW`'s Typ89 from `tail_walk89`-style reasoning: decide),
`TailCrashW` (same, crashTo_tailW), `TailCrashPend:122` (`pendStopW_nil (decStep_zeroWord …) (.inl hz)`,
or add `pendStopW_zeroWord` beside `pendStop_zeroWord`), `RepairDecode` (take_path's `h89`), `FilesAtRun`,
`HandlePend:87` and `ZteWalTail:57` (`apply PendStop.toW; apply pendStop_zeroWord` → the zero-word lemma),
`RepairTailDefs`, `TailCrashRep` (drop `hts`/`hh` from the `…B` lemmas: `hC.dec_typ_set`/`hC.enc_head`;
`pendStopW_transferB`'s conclusion → `PendStopW`; line ~738 `(pendStop_nil …).toW` is in the old
`pendStopW_transfer`, delete it with `headAt_transfer`/`restEnc_transfer` once `crashTo_tailR` uses the
`B` form), `TailSyncWin:168` (zeros: `pendStopW_zeros`/`_nil`), `TailSyncLayP`, `ZteWalTail`,
`TailSyncPendE`, `FdatasyncLentE`. Then 47.1 (d): full build, tier check, TCB + three WAL collections.
Every `obtain ⟨es, …, hhd⟩` of a `PendStopW` needs a seventh name.

### 48.3 W1-usage verdict: not yet answerable (`crashTo_tailL`/`_tailW` still on the full `TailAsOf`; answered in §49.2).

## 49. W1T-43 (2026-12-01): step 3 done (§48.2 items 1-6); the W1-usage verdict

### 49.1 START HERE

Branch `w1-typebytes/2026-11-30`, head = this commit (W1T-42's WIP + §48.2, one commit). `W1.lean` and all trusted
text untouched; no statement, axiom, `sorry` or opaque changed. Done:
- `TailCrash.lean`: `lastRecs_typOk`, `lastRecs_drop_hdr`, `lastRecs_drop_noCrc_recEnc` (past the headers: no CRC
  record, each `RecEnc`); **`crashTo_tailL` on `tail_decodeB_cands`**, `PendStopW` built directly (its `RestEnc`
  from "type 0 or in `R.drop j`" + `RecEnc`). `TailCrashW.lean`: **`crashTo_tailW` on `tail_decodeB`** (`hW` via
  `TailAsOf.toB`).
- `TailCrashPend.lean`: `pendStop_zeroWord` → **`pendStopW_zeroWord`** (`pendStopW_nil … (.inl hz)`); its callers
  `crashTo_tailP`, `HandlePend`, `ZteWalTail`. `TailSyncWin`: `pendStopW_zeros`. `RepairDecode`: the local
  existential carries `Typ89` (zeros branch: `typ89At_zeros`; else `old`'s), passed to `PendStopW.take_path`.
- `TailCrashRep.lean`: `hts`/`hh` dropped from the `…B` lemmas (`hC.dec_typ_set`, `hC.enc_head`);
  `pendStopW_transferB` concludes `PendStopW`; `crashTo_tailR` uses it (its full-core `hag` weakened in place);
  `pendStopW_transfer`, `restEnc_transfer` deleted (`headAt_transfer` kept: `headAt_transferB` calls it).
- Checks: every file of `etc/importers.py --uses PendStopW … --files` 0 errors (`chk.sh`); full build, tier check,
  TCB (49.3).

**Next (§43.4 step 3's rest, then the hard stop of step 4).** Dead now: `tail_decode`, `tail_decodeV`,
`tail_frame_matchV` (`TailCrashPure.lean`; no caller outside it): delete. Then 49.2's list, so that the trusted
edit touches only `w1G_of_W1`.

### 49.2 W1-usage verdict

**No consumer needs bytes 8-9 any more**: the three crash producers take `TailAsOfB` (`tail_decodeB`, through
`TailAsOf.toB`) or the bytes-≠-8,9 agreement (`pendStopW_transferB`'s `hag`); the full forms are only *derived*,
and `tail_decode`/`tail_decodeV`/`tail_frame_matchV` (the full `TailAsOf` consumers) are dead. **But the §43
step-5 trusted edit would not need only `w1G_of_W1` to change today**: `W1G` is written over the trusted
`AsOfW` (`AsOfOneG`, `Abs.lean:1054`), so changing `AsOfW` to take `W1Bytes o len` breaks every place that
reads `AsOfOneG`/`AsOfW` in the `(o, len)` form:

| site | what it does |
|---|---|
| `Abs.lean:1054` `AsOfOneG`, `:1143` (`w1G_of_W1`, `AsOfW.congr`) | the definition; W1 → `W1G` |
| `TailCrashPure.lean:68` (`AsOfW.weak` → `AsOf`), `:142` `TailCands.asOf`, `:185` `.tailAsOf` | W1G → `TailAsOf` (exact tail) |
| `TailCrashW.lean:65` `TailShape.asOf`, `:312` | W1G → `TailAsOf` (window) |
| `TailCrashRep.lean:1195` | `crashTo_tailR`'s `hag` from `AsOfOneG` |
| `PurgeW1.lean:105,132`, `RzW1.lean:84` (`AsOfW.congr`) | transports |

The remaining step-3 work (§43.4: "`W1G` over `W1Bytes`, `w1G_of_W1` from today's W1, the transports") is
this table: define `AsOfOneG` with a local `W1Bytes`-shaped clause (not via `AsOfW`), prove it from today's
`AsOfW` in `w1G_of_W1`, and give `TailCands`/`TailShape` `…B` versions producing `TailAsOfB` directly. Then
step 5 changes `W1.lean` and the one proof of `w1G_of_W1`.

### 49.3 Checks

Full build `20261201-024731-3852541` (all roots): green, no `sorry` warning. `etc/tier-check.py --check`: ok (204
known). `etc/tcb-report.py --check`: matches (355 axioms, 0 sorries, 86 opaques); collections `wal-fsext` (12/0/2),
`wal-safe` (18/0/3), `wal-tester` (11/0/2): match.

## 50. W1T-44 (2026-12-01): §49.2 done; the trusted edit now touches only `W1.lean` and `w1G_of_W1`

### 50.1 START HERE

Branch `w1-typebytes/2026-11-30`, head = this commit. `W1.lean` and all trusted text untouched; no statement,
axiom, `sorry` or opaque changed. Done:
- **Deleted** (dead since §49): `tail_frame_matchV`, `tail_decodeV`, `tail_decode` (`TailCrashPure.lean`), and with
  them `TailAsOf`, `TailAsOf.toB`, `TailCands.tailAsOf` (an alias of `TailCands.asOf`). Comments naming them
  (`Inv.lean`, `TailCrash.lean`, `TailCrashPure.lean`'s header, `TailCrashW.lean`) now name `tail_decodeB`.
- **The proof's own W1 form** (`Abs.lean`, defs tier): `W1BytesG o len b` (the core but bytes 8-9; the copy of
  §43.1's `W1Bytes`, a different name so the trusted edit adds `W1Bytes` without a clash), `AsOfWB cs v B`
  (§43.1's after-`AsOfW`, verbatim but the name), `AsOfWB.congr`, `AsOfWB.weak`; **`AsOfOneG` is
  `AsOfWB … (W1BytesG o len)`**, so `W1G` claims nothing of bytes 8-9. `w1G_of_W1` proves it from today's W1
  (an inline `h1'`: the full core gives the core but 8-9).
- Moved over (§49.2's table): `TailCrashPure` (`AsOf` over the core but 8-9; `asOfOneG_asOf` by
  `AsOfWB.weak`; `TailCands.asOf` concludes `TailAsOfB`), `TailCrashW` (`TailShape.asOf` from `AsOfWB`,
  concludes `TailAsOfB`; `crashTo_tailW`'s `hW` is `TailAsOfB`), `TailCrash` (`crashTo_tailL`'s `hW`;
  `w1G_sync`), `TailCrashRep` (`crashTo_tailR`'s `hag` is the core-but-8-9 agreement that
  `pendStopW_transferB` takes), `PurgeW1` (`asOfOneG_durable`), `RzW1` (`W1G.prefix`, `AsOfWB.congr`),
  `CutCrash` (`w1G_durable`).
- **Goal check**: `git grep -n "AsOfW\b\|AsOfOne\b" -- Proof` lists only `W1.lean` (no other file names
  them, not even in comments; `w1G_of_W1` reads `AsOfOne` through `hw1`'s type).
- **The step-5 edit checked ahead** (not committed; `/shared/tmp/w1type/W1AfterTest.lean`): a scratch module
  importing `Abs` with 50.2's after-text in a namespace of its own, a copy of `W1`/`W1Sat` over it, and a copy
  of `w1G_of_W1` whose `h1'` is just `:= h1` (50.3): `etc/lean-check.py` 0 errors. So after the trusted edit
  `AsOfOne f f' o len` is definitionally `AsOfWB f.cand f'.cache (W1BytesG o len)`.

**Next: §43.4 step 5, the trusted edit (hard stop: the user reviews 50.2-50.4 first).**

### 50.2 `W1.lean`, before and after (re-checked against the file at this commit)

**Before, the header `:25-29`:**
```
says a mix that is no such moment (a frame partly changed since the sync, or mixed from several
changes) does not pass the reader. (The core is all of the record's bytes, its `Type` field, bytes
8-9 of every frame etcd writes, included: more than the approved text's bytes. Kept so by the user's
decision, 2026-11-30, `notes/axiom-review/w1-restate.md` §30: exempting bytes 8-9 lets the reader
accept a torn frame's `Type`-0 record and go on, which the WAL's specs cannot state.)
```
**After:**
```
says a mix that is no such moment (a frame partly changed since the sync, or mixed from several
changes) does not pass the reader. The core's bytes 8-9 (in every frame etcd writes, the record's
`Type` field: its tag `0x08` and the one-byte type) are exempt (`W1Bytes`): a torn type is proved
harmless (`notes/axiom-review/w1-typebytes-design.md`): the reader reads it as a record of `Type` 0,
`ReadAll` fails on it, `ValidSnapshotEntries` and `Repair` read past it.
```
(The approved text, `w1-restate.md` §5, "length word, CRC field and `Data`", then matches the Lean; the header's
`:10-11` paragraph quoting it stays.)

**Before, the bullet `:45-53`:**
```
* a tear confined to the record's `Type` field (a frame spanning a sector boundary, the type's
  varint before it and the data after) passes the CRC with no collision, as a record of another
  type. W1, which says the core is one moment's, **excludes that crash**: the CRC evidence does not
  justify it. In reachable states the byte under a fresh frame is a zero (`fallocate`'s zeros,
  `ZeroToEnd` and F-Z's fdatasync before any append, plan §2.4 item 2), so the torn type is 0,
  `ReadAll`'s "unexpected block type" error; but a stale `N.tmp` (`nonissues/etcd-wal-cut-reuses-stale-tmp.md`)
  has nonzero bytes under its headers, though it is fsynced before it is named `.wal`. The user
  decided (2026-11-30) to keep W1 as stated, not to weaken it to the `Data` bytes and prove the type
  field's case from wire facts (W3).
```
**After:**
```
* a tear confined to the record's `Type` field (a frame spanning a sector boundary, the type's
  varint before it and the data after) passes the CRC with no collision, as a record of another
  type. W1 says nothing of those two bytes (`W1Bytes`). In reachable states the byte under a fresh
  frame is a zero (`fallocate`'s zeros, `ZeroToEnd` and F-Z's fdatasync before any append, plan §2.4
  item 2), so the torn type is 0 (or the tag is 0, which the decoder refuses), and the WAL's proof
  handles it (`TailTorn`, `walTornI`); where the bytes under a frame are not zeros (the durable image
  in `Repair`'s window, `RepOld`), the invariant keeps them a writer's type or zero (`Typ89`).
```

**Before, the definitions `:199-266`** (`AsOfW` over `o len`, its lemmas, `AsOfOne`):
```lean
/-- The values `v` of the bytes `[o, o + len)` are those of the candidates `cs` **as of one
moment**: the last sync (each its candidate stamped 0), or a change `n > 0` by which each of them had
been changed (the candidate `valAt (cs b) n` reads, `latestAt`, is stamped in `(0, n]`). -/
def AsOfW (cs : Nat → Cands) (v : Nat → w8) (o len : Nat) : Prop :=
  (∀ b, o ≤ b → b < o + len → v b = valAt (cs b) 0) ∨
  ∃ n, 0 < n ∧ ∀ b, o ≤ b → b < o + len →
    ∃ p, latestAt (cs b) n = some p ∧ v b = p.1 ∧ 0 < p.2

/-- `AsOfW` reads `cs` and `v` only on the range. -/
theorem AsOfW.congr {cs cs' : Nat → Cands} {v v' : Nat → w8} {o len : Nat}
    (hcs : ∀ b, o ≤ b → b < o + len → cs b = cs' b) (hv : ∀ b, o ≤ b → b < o + len → v b = v' b)
    (h : AsOfW cs v o len) : AsOfW cs' v' o len := by
  rcases h with h | ⟨n, hn, h⟩
  · left; intro b h1 h2; rw [← hcs b h1 h2, ← hv b h1 h2]; exact h b h1 h2
  · right; refine ⟨n, hn, fun b h1 h2 => ?_⟩
    obtain ⟨p, hp, hvp, hp0⟩ := h b h1 h2
    exact ⟨p, hcs b h1 h2 ▸ hp, hv b h1 h2 ▸ hvp, hp0⟩

/-- **`AsOfW`'s weak form**: as of the last sync, or each byte `valAt (cs b) n` with some candidate
stamped in `(0, n]`. -/
theorem AsOfW.weak {cs : Nat → Cands} {v : Nat → w8} {o len : Nat}
    (h : AsOfW cs v o len) :
    (∀ b, o ≤ b → b < o + len → v b = valAt (cs b) 0) ∨
    ∃ n, 0 < n ∧ ∀ b, o ≤ b → b < o + len →
      v b = valAt (cs b) n ∧ ∃ q ∈ cs b, 0 < q.2 ∧ q.2 ≤ n := by
  rcases h with h | ⟨n, hn, h⟩
  · exact Or.inl h
  · right; refine ⟨n, hn, fun b h1 h2 => ?_⟩
    obtain ⟨p, hp, hvp, hp0⟩ := h b h1 h2
    obtain ⟨hpm, hpn⟩ := latestAt_mem hp
    exact ⟨by rw [valAt_latestAt, hp, hvp]; rfl, p, hpm, hp0, hpn⟩

/-! ### What `AsOfW` allows and excludes (sanity checks) -/

theorem latestAt_append_last (c0 : Cands) (x : w8) {s n : Nat} (hs : s ≤ n) :
    latestAt (c0 ++ [(x, s)]) n = some (x, s) := by
  simp [latestAt, List.filter_append, hs]

/-- **A frame each of whose bytes was last changed since the sync** is as of the latest of those
changes. -/
theorem AsOfW.of_last {cs : Nat → Cands} {v : Nat → w8} {o len n : Nat}
    (hn : 0 < n)
    (h : ∀ b, o ≤ b → b < o + len → ∃ c0 s, cs b = c0 ++ [(v b, s)] ∧ 0 < s ∧ s ≤ n) :
    AsOfW cs v o len := by
  right; refine ⟨n, hn, fun b h1 h2 => ?_⟩
  obtain ⟨c0, s, hc, hs0, hsn⟩ := h b h1 h2
  exact ⟨(v b, s), by rw [hc]; exact latestAt_append_last c0 (v b) hsn, rfl, hs0⟩

/-- **Allowed: a frame split across two changes whose second share of the core is all zeros**
(the data's trailing zeros; the padding is outside the core), the crash keeping the intended frame
after both were announced: the bytes `[o, o + k)` last changed by a change stamped `s1`, the rest of
the core by one stamped `s2 ≥ s1` with zeros. (`wal-tc3`'s W1, `WroteIn`, excluded it: the second
change wrote no nonzero byte of the core.) -/
theorem AsOfW.split_zero {cs : Nat → Cands} {v : Nat → w8} {o k len s1 s2 : Nat}
    (hs1 : 0 < s1) (h12 : s1 ≤ s2)
    (h1 : ∀ b, o ≤ b → b < o + k → ∃ c0, cs b = c0 ++ [(v b, s1)])
    (h2 : ∀ b, o + k ≤ b → b < o + len → v b = 0 ∧ ∃ c0, cs b = c0 ++ [(0, s2)]) :
    AsOfW cs v o len := by
  refine AsOfW.of_last (n := s2) (by omega) (fun b hb1 hb2 => ?_)
  by_cases hk : b < o + k
  · obtain ⟨c0, hc⟩ := h1 b hb1 hk
    exact ⟨c0, s1, hc, hs1, h12⟩
  · obtain ⟨hv, c0, hc⟩ := h2 b (by omega) hb2
    exact ⟨c0, s2, by rw [hc, hv], by omega, Nat.le_refl _⟩

/-- The bytes `[o, o + len)` of the crashed file `f'` are those of `f` **as of one moment**
(`AsOfW` of `f`'s candidates and `f'`'s page cache). -/
def AsOfOne (f f' : OsFile) (o len : Nat) : Prop := AsOfW f.cand f'.cache o len
```
**After** (`AsOfW` over a byte set `B`; `W1Bytes` new; lemmas restated over `B`, `split_zero` concluding over
`W1Bytes o len`; `W1` and `frameCore` unchanged):
```lean
/-- The bytes W1 is about in the frame core `[o, o + len)`: all but bytes 8-9 (in every frame etcd
writes, types 1-6, the record's `Type` field: its tag and one-byte varint). -/
def W1Bytes (o len b : Nat) : Prop := o ≤ b ∧ b < o + len ∧ b ≠ o + 8 ∧ b ≠ o + 9

/-- The values `v` of the bytes `B` are those of the candidates `cs` **as of one moment**: the last
sync (each its candidate stamped 0), or a change `n > 0` by which each of them had been changed (the
candidate `valAt (cs b) n` reads, `latestAt`, is stamped in `(0, n]`). -/
def AsOfW (cs : Nat → Cands) (v : Nat → w8) (B : Nat → Prop) : Prop :=
  (∀ b, B b → v b = valAt (cs b) 0) ∨
  ∃ n, 0 < n ∧ ∀ b, B b → ∃ p, latestAt (cs b) n = some p ∧ v b = p.1 ∧ 0 < p.2

/-- `AsOfW` reads `cs` and `v` only on `B`. -/
theorem AsOfW.congr {cs cs' : Nat → Cands} {v v' : Nat → w8} {B : Nat → Prop}
    (hcs : ∀ b, B b → cs b = cs' b) (hv : ∀ b, B b → v b = v' b)
    (h : AsOfW cs v B) : AsOfW cs' v' B := by
  rcases h with h | ⟨n, hn, h⟩
  · left; intro b hb; rw [← hcs b hb, ← hv b hb]; exact h b hb
  · right; refine ⟨n, hn, fun b hb => ?_⟩
    obtain ⟨p, hp, hvp, hp0⟩ := h b hb
    exact ⟨p, hcs b hb ▸ hp, hv b hb ▸ hvp, hp0⟩

/-- **`AsOfW`'s weak form**: as of the last sync, or each byte `valAt (cs b) n` with some candidate
stamped in `(0, n]`. -/
theorem AsOfW.weak {cs : Nat → Cands} {v : Nat → w8} {B : Nat → Prop}
    (h : AsOfW cs v B) :
    (∀ b, B b → v b = valAt (cs b) 0) ∨
    ∃ n, 0 < n ∧ ∀ b, B b → v b = valAt (cs b) n ∧ ∃ q ∈ cs b, 0 < q.2 ∧ q.2 ≤ n := by
  rcases h with h | ⟨n, hn, h⟩
  · exact Or.inl h
  · right; refine ⟨n, hn, fun b hb => ?_⟩
    obtain ⟨p, hp, hvp, hp0⟩ := h b hb
    obtain ⟨hpm, hpn⟩ := latestAt_mem hp
    exact ⟨by rw [valAt_latestAt, hp, hvp]; rfl, p, hpm, hp0, hpn⟩

/-! ### What `AsOfW` allows and excludes (sanity checks) -/

theorem latestAt_append_last (c0 : Cands) (x : w8) {s n : Nat} (hs : s ≤ n) :
    latestAt (c0 ++ [(x, s)]) n = some (x, s) := by
  simp [latestAt, List.filter_append, hs]

/-- **A frame each of whose bytes was last changed since the sync** is as of the latest of those
changes. -/
theorem AsOfW.of_last {cs : Nat → Cands} {v : Nat → w8} {B : Nat → Prop} {n : Nat}
    (hn : 0 < n)
    (h : ∀ b, B b → ∃ c0 s, cs b = c0 ++ [(v b, s)] ∧ 0 < s ∧ s ≤ n) :
    AsOfW cs v B := by
  right; refine ⟨n, hn, fun b hb => ?_⟩
  obtain ⟨c0, s, hc, hs0, hsn⟩ := h b hb
  exact ⟨(v b, s), by rw [hc]; exact latestAt_append_last c0 (v b) hsn, rfl, hs0⟩

/-- **Allowed: a frame split across two changes whose second share of the core is all zeros**
(the data's trailing zeros; the padding is outside the core), the crash keeping the intended frame
after both were announced: the bytes `[o, o + k)` last changed by a change stamped `s1`, the rest of
the core by one stamped `s2 ≥ s1` with zeros. (`wal-tc3`'s W1, `WroteIn`, excluded it: the second
change wrote no nonzero byte of the core.) -/
theorem AsOfW.split_zero {cs : Nat → Cands} {v : Nat → w8} {o k len s1 s2 : Nat}
    (hs1 : 0 < s1) (h12 : s1 ≤ s2)
    (h1 : ∀ b, o ≤ b → b < o + k → ∃ c0, cs b = c0 ++ [(v b, s1)])
    (h2 : ∀ b, o + k ≤ b → b < o + len → v b = 0 ∧ ∃ c0, cs b = c0 ++ [(0, s2)]) :
    AsOfW cs v (W1Bytes o len) := by
  refine AsOfW.of_last (n := s2) (by omega) (fun b ⟨hb1, hb2, _, _⟩ => ?_)
  by_cases hk : b < o + k
  · obtain ⟨c0, hc⟩ := h1 b hb1 hk
    exact ⟨c0, s1, hc, hs1, h12⟩
  · obtain ⟨hv, c0, hc⟩ := h2 b (by omega) hb2
    exact ⟨c0, s2, by rw [hc, hv], by omega, Nat.le_refl _⟩

/-- The bytes `[o, o + len)` but bytes 8-9 (`W1Bytes`) of the crashed file `f'` are those of `f` **as
of one moment** (`AsOfW` of `f`'s candidates and `f'`'s page cache). -/
def AsOfOne (f f' : OsFile) (o len : Nat) : Prop := AsOfW f.cand f'.cache (W1Bytes o len)
```
**Before, `W1Sat` `:280-285`:**
```lean
theorem W1Sat (C : WalCodec) (st st' : OsState)
    (h : ∀ i f f', st.fs.files !! i = some f → st'.fs.files !! i = some f' →
      ∀ b, f'.cache b = valAt (f.cand b) 0) :
    W1 C st st' := by
  intro j d _ k _ _ p _ i f f' _ hf hf'
  exact Or.inl (fun b _ _ => h i f f' hf hf' b)
```
**After:** its last line becomes `  exact Or.inl (fun b _ => h i f f' hf hf' b)`.

The header's first paragraph `:20-21` ("the frame's *core* (its length word and its record bytes, `frameCore`;
not its 0-7 padding bytes) came back **as of one moment** (`AsOfOne`, `AsOfW`)") gains "but bytes 8-9
(`W1Bytes`)" after "padding bytes)".

### 50.3 The proof change in the same commit

`Abs.lean`'s `w1G_of_W1`, the four lines
```lean
      have h1' : AsOfWB f.cand f'.cache (W1BytesG p.2 (frameCore f'.contents p.2)) := by
        rcases h1 with h | ⟨n, hn, h⟩
        · exact .inl fun b hb => h b hb.1 hb.2.1
        · exact .inr ⟨n, hn, fun b hb => h b hb.1 hb.2.1⟩
```
become `      have h1' : AsOfWB f.cand f'.cache (W1BytesG p.2 (frameCore f'.contents p.2)) := h1`. Nothing else in
`Proof/` changes (checked, 50.1).

### 50.4 The Go semantics example (same commit, CLAUDE.md)

New `examples/osfs/semantics/premise_w1.go`, `func W1Premise(dir string, rec []byte)` in `premise_p1.go` (renamed 2026-12-05: `assumption_p1.go`)'s form:
a `.wal` file preallocated (zeros) and synced, a frame (length word, record `08 t …`, CRC inside the record,
padding) written over it, then a crash. Comment: **Decision**: not part of the semantics; a client premise of
the WAL's crash theorems (`etcd_wal_safe.spec`'s `tQ`). **Lean**: `W1.lean`: `W1`, `W1Bytes`, `AsOfW`, `AsOfOne`,
`W1Sat` (a crash keeping every file as of its last sync satisfies it). **Allowed under the premise**: the frame
as of the sync (zeros), the intended frame, any mix the reader rejects, and the intended frame with bytes 8-9
from any of their states (its type torn to 0: accepted as `Type` 0, proved harmless). **Excluded**: a mix of the
length word, CRC field and `Data` (the core's bytes other than 8-9) that the reader accepts and that is no one
moment's. Without the premise (the semantics): any mix. **Why**: the WAL relies on CRC32-C to reject a torn
`Data` (`decoder.go:133-150`); assumed (the WAL W3 decision), the W4c CP1 runs as support; nothing assumed of
bytes 8-9. `doc.go`'s rows `:140-142`: `premise_p1.go` (renamed 2026-12-05: `assumption_p1.go`)'s second line pair "(etcd's crash theorems; pending
review, D6 Q2, 2026-11-24) AsOfOne, AsOfW, W1Sat" moves to a new row
`premise_w1.go  a torn WAL frame's core (but its Type)  W1, W1Bytes, AsOfW, AsOfOne, W1Sat (W1.lean)`
`               does not pass the reader (assumed, W3)`.
Optional evidence beside `examples/stdlib/walpb/record_typ0_test.go`: `proto.Unmarshal` of `08 t …` and `08 00 …`
succeed together (`dec_typ_set`).

### 50.5 What the final commit touches

1. `Proof/go_etcd_io/etcd/server/v3/storage/wal/W1.lean` (trusted): 50.2.
2. `Proof/go_etcd_io/etcd/server/v3/storage/wal/Abs.lean`: the proof of `w1G_of_W1` only (50.3).
3. `examples/osfs/semantics/premise_w1.go` (new) and `examples/osfs/semantics/doc.go` (the row): 50.4.
4. Notes: this file, STATUS. No `Link` regeneration (no spec or callee changes), no baseline change: re-run the
   full build, `etc/tier-check.py --check`, `etc/tcb-report.py --check` and the `wal-fsext`/`wal-safe`/
   `wal-tester` collections, all expected to match (W1 is a definition); `etc/theorem-loc.py etcd_wal_safe`
   counts the premise file a few lines longer.

### 50.6 Checks

Full build `20261201-032841-3975995` (all roots): green, no `sorry` warning. `etc/tier-check.py --check`: ok (204
known). `etc/tcb-report.py --check`: matches (355 axioms, 0 sorries, 86 opaques); collections `wal-fsext` (12/0/2),
`wal-safe` (18/0/3), `wal-tester` (11/0/2): match. Goal grep: only `W1.lean`.

## 51. W1T-45 (2026-12-01): §43.4 step 5, the trusted edit, committed (`c84d3a93af`); merge and gates left

### 51.1 START HERE

Branch `w1-typebytes/2026-11-30`. `c84d3a93af` is §50.2-50.4 exactly (approved by the user 2026-12-01):
`W1.lean` (`W1Bytes`; `AsOfW` over a byte set; lemmas restated; `AsOfOne` over `W1Bytes`; `W1Sat`'s line; header
text, the 50.2 paragraph re-wrapped to the file's width, words as 50.2), `Abs.lean`'s `w1G_of_W1` `h1' := h1`
(50.3), new `examples/osfs/semantics/premise_w1.go` (`W1Premise`) and `doc.go`'s row (50.4; gofmt, go vet clean).
No axiom, statement, `sorry`, opaque or `Link` changed.

**Next (the coordinator's split, 2026-12-01: W1T-45 stopped here near its context limit):** brief steps 2-4:
merge the newest lean (`git fetch https://github.com/mit-pdos/etcd-grove.git lean`; merge drivers configured
in this clone), build with a manifest matching the merged pin, full `etc/gates.sh` (log
`/shared/tmp/w1type/gates45.log`), then the landing summary (commits, gates, TCB, the trusted diff = `c84d3a93af`
alone, the three spec changes of stage 3, ledger entries) as §52 and a STATUS entry.

### 51.2 Checks

Full build `20261201-115837-4033287` (all roots, manifest `/shared/tmp/manifest-d76f.json`, pin `d76fe0fd5`):
green, no `sorry` warning. `etc/tier-check.py --check`: ok (204 known). `etc/tcb-report.py --check`: matches (355
axioms, 0 sorries, 86 opaques); collections `wal-fsext` (12/0/2), `wal-safe` (18/0/3), `wal-tester` (11/0/2): match.

## 52. W1T-47 (2026-12-01): lean merged, gates green (landing summary, brief)

Merged lean `8781ffdcc7` (pin `d76fe0fd5` both sides) as `aca9664153`. One conflict, `examples/osfs/semantics/doc.go`:
resolved by etcd-grove-03's decision: lean's `premise_w1_one_moment.go` (renamed 2026-12-05: `assumption_w1_one_moment.go`) (`W1OneMoment`) kept and updated to the new W1
(core but bytes 8-9, `W1Bytes`; a torn type allowed and proved harmless, the user's decision 2026-12-01; only the
zeros-over-zeros crash still excluded; allowed-outcome line for torn bytes 8-9 and the `record_typ0_test.go`
measurement folded in from ours); our `premise_w1.go` and its row deleted; gofmt, go vet clean. No other conflict.

Gates: `etc/gates.sh` all passed, log `/shared/tmp/w1type/gates47.log` (build ok, 32575 jobs, 1722s; tier, links,
goose, issues, bounds ok). TCB: matches `etc/tcb-baseline.txt` (355 axioms, 0 sorries, 86 opaques); collections 73
match, 0 differ. Since lean: 60 commits ahead; trusted diff = `W1.lean` + the example (`doc.go`,
`premise_w1_one_moment.go` (renamed 2026-12-05: `assumption_w1_one_moment.go`)); spec texts: `ValidSnapshotEntries`, `validSnapshotEntries`, `WAL__ReadAll`,
`ReadAllTailCallees` (the ledger's 2026-11-30 entry and its 2026-12-01 amendment); top-level statements: no diff.
The rest of the summary: the coordinator.

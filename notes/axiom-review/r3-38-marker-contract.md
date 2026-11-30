# R3-38: the WAL contract's text for the snapshot-drop marker (DRAFT, 2026-11-29; review fixes 2026-11-30)

Status: **draft, not in the tree**; F1-F3 approved by coordinator-E (#50 7265051616). Reviewed:
SOUND WITH FIXES, F1-F3 folded in below ("Review" at the end). The etcd pin is `fc5c79be47b2` (upamanyus/etcd branch
`goose-lean-snapdrop/2026-11-29`: `7de60dd3c` cut flush, `43a39056b` the marker, `fc5c79be4` the review's
fixes; `notes/wal-fsext-fork/README.md`, "Later WAL fixes"). The bug it fixes:
`notes/fork-readall-clearing-panic.md`. Below, `wal.go` = `server/storage/wal/wal.go`, `unsaved.go` =
`server/storage/wal/unsaved.go`, `bootstrap.go` = `server/etcdserver/bootstrap.go`, all at `fc5c79be47b2`.

Why not in the tree yet: adding a constructor to `WalOpG` breaks every exhaustive match on it (48 modules
of the main tree and `WalTester/` match `.save`/`.snap`), and the definitions that are proved models of
the Go code (`opDs`, `raStep`, `readAllFold`, `walOpBlank`, ...) change with proofs that must be redone
(`ReadAll`, `ValidSnapshotEntries`, `Unsaved`, `verifyRange`, the new `RecordSnapshotDrop`), so it is
not a mechanical edit. The text below is what those changes should be.

## Which definitions are trusted

- **Trusted meaning** (they appear in trust-boundary statements: `bootstrap.wp_proofRestart`'s contract
  `bootstrapRestartContract` through `srvFilesCH`/`walFilesC`/`wal.restartOk`, the crash contract, and the
  WAL tester's top-level result through its reference): `WalOpG`, `WalHist`, `walLastHS`, `readEnt`,
  `walSnapDisc`, `walFoldChkFrom`, `walKeep`, `walRead`, `walReadFrom`, `walReadCut`, `walReadR`, and the new
  `walLive`, `walCommitMono` (§7a), `walNeedsDrop`, `walRestartHist` (§11)
  (`WalHist.lean`'s "[trusted meaning]" tags), `walCommitLe` and `walIdxLe` (premises of the restart axiom,
  via `walFilesC`).
- **Vocabulary of proved specs** (the WAL's specs over `fsExt` are proved; a wrong text there makes a proof
  fail, it does not add trust): `walValidSnaps`, `walNewestPair`, `walLastIdx`, `walCutPos`,
  `walRelGuard`, `walReadAt`, `walReadAllOk`, `opDs`, `raStep`, `readAllFold`, `walOpBlank`/`walBlank`,
  `normOp`/`normFrom`. They still have to say what Go does, or the proofs cannot be redone.
  (To confirm with `etc/tcb-report.py --collection etc/tcb-collections/wal-safe.txt` after a build: the
  report lists the definitions the exported statements and axioms are written in.)

## 1. `WalOpG` (`Proof/go_etcd_io/etcd/server/v3/storage/WalOps.lean`)

Before:

```lean
inductive WalOpG (E : Type) where
  | save (h : HardStateM) (es : List E)
  | snap (m : SnapshotMetadataM) (al : Bool)
```

After:

```lean
/-- ... `drop h`: `RecordSnapshotDrop`'s `SnapDropType` record (R3-38), `h` the hard state the restart's
`ReadAll` read (its data: `snapDropMagic` then `h`'s encoding, wal.go:979-980); it says that every
snapshot record before it whose index is above `h`'s commit was dropped by a restart. -/
inductive WalOpG (E : Type) where
  | save (h : HardStateM) (es : List E)
  | snap (m : SnapshotMetadataM) (al : Bool)
  | drop (h : HardStateM)
```

The `Pos.Countable` instance encodes into `(HardStateM × List E) ⊕ (SnapshotMetadataM × Bool) ⊕
HardStateM`; `WalOpG.toM`/`toRaw` (`WalHist.lean`) gain `| .drop h => .drop h`.
Why: the record is a new element of the stream `ReadAll`, `ValidSnapshotEntries`, `verifyRange` and
`Unsaved` decode (wal.go:44-59 `SnapDropType` = 6; :673-687, :1092-1105, :1214-1217; unsaved.go:68), and it
is written by `RecordSnapshotDrop` (wal.go:973-988), one record, synced. `WalHist`'s docstring: "every
`Save`/`SaveSnapshot` since `Create`, and every `RecordSnapshotDrop` record, in record order; a cut,
`Close`, `Release` and `ReadAll` add nothing".

## 2. `walLastHS`, `walMustSync` (`WalHist.lean`)

Before:

```lean
def walLastHS (H : WalHist) : HardStateM :=
  H.foldl (fun p o => match o with | .save h _ => phsNext p h | .snap _ _ => p) hsZero
```

After:

```lean
def walLastHS (H : WalHist) : HardStateM :=
  H.foldl (fun p o => match o with | .save h _ => phsNext p h | .snap _ _ => p | .drop _ => p) hsZero
```

Why: `ReadAll`'s `state` is set only at a `StateType` record (wal.go:667-668); at a `SnapDropType` record
it decodes the drop's hard state into a local `drop` and leaves `state` (:673-687); `RecordSnapshotDrop`
does not touch `w.state` (:973-988), so `Save`'s `MustSync` (which compares with `w.state`) is unchanged:
`walMustSync` needs no change beyond `walLastHS`'s.

## 3. `readEnt`, `walSnapDisc`: unchanged. `walFoldChkFrom` (`WalHist.lean`)

Before:

```lean
def walFoldChkFrom (σ : StorContents) (H : WalHist) (d : Bool := false) : Option StorContents :=
  match H with
  | [] => some σ
  | .snap m _ :: H => walFoldChkFrom (walSaveSnap σ m) H (walSnapDisc σ d m)
  | .save h es :: H => do
      let st ← es.foldlM (readEnt σ.b) (σ.ents, d)
      walFoldChkFrom { σ with hs := phsNext σ.hs h, ents := st.1 } H st.2
```

After (one case added):

```lean
  | .drop _ :: H => walFoldChkFrom σ H d
```

Why: a drop record carries no entries and no hard-state change for the reader (wal.go:673-687 changes
neither `state` nor `ents` except by undoing a dropped start record's clearing, which §4's `walLive`
models by removing the record). The readers below never fold a `.drop` (they fold `walLive`), so the case
only makes the function total; the tester's reference does the same (`ref.go`'s `walFold`: `if o.drop {
continue }`).

## 4. The reader: `walLive` (new), `walKeep`, `walRead`, `walReadFrom` (`WalHist.lean`)

New:

```lean
/-- **A later drop record drops the snapshot record `m`**: one of `R` (the records after it) whose
commit is below `m`'s index (wal.go:680, :1097: kept only at `index ≤ drop.Commit`). -/
def walDropsAfter (m : SnapshotMetadataM) (R : WalHist) : Bool :=
  R.any fun o => match o with
    | .drop h => decide (uint.nat h.Commit' < uint.nat m.Index')
    | _ => false

/-- **The live history** (R3-38): the drop records removed, and every snapshot record a later drop record
drops. [trusted meaning] -/
def walLive : WalHist → WalHist
  | [] => []
  | .drop _ :: H => walLive H
  | .snap m al :: H => if walDropsAfter m H then walLive H else .snap m al :: walLive H
  | .save h es :: H => .save h es :: walLive H
```

`walKeep`: before `| .snap m _ => uint.nat m.Index' ≤ c | .save _ _ => true`; after, add
`| .drop _ => false` (never reached on `walLive`'s output; for totality).

`walRead`, before:

```lean
def walRead (I : WalHist) : Option StorContents :=
  walFoldChkFrom walFresh (I.filter (walKeep (uint.nat (walLastHS I).Commit')))
```

After:

```lean
def walRead (I : WalHist) : Option StorContents :=
  walFoldChkFrom walFresh ((walLive I).filter (walKeep (uint.nat (walLastHS I).Commit')))
```

`walReadFrom`, before:

```lean
def walReadFrom (I : WalHist) (k : Nat) : Option StorContents :=
  let c := uint.nat (walLastHS I).Commit'
  let rest := (I.drop k).filter (walKeep c)
  match walNewest rest with
  | none => none
  | some m => walFoldChkFrom ⟨walLastHS (I.take k), some (SnapshotM.mk [] m),
      entryID.mk m.Term' m.Index', []⟩ rest
```

After (only `rest` changes):

```lean
  let rest := (walLive (I.drop k)).filter (walKeep c)
```

`walReadCut`, `walReadR`: unchanged (in terms of the two). `walNewest`: add `| .drop _ => best`.

Why each is true of Go:
- The start: bootstrap's `ValidSnapshotEntries` keeps a snapshot record only if no later drop record's commit
  is below its index (wal.go:1092-1105) and it is at or below the last commit (:1110-1115); the newest of
  those is the start (bootstrap.go `newestSnapshotEntry`). That is the newest snapshot of
  `(walLive (I.drop k)).filter (walKeep c)`.
- The fold: `readAll` with the start `s` (wal.go:567-860): a start record above the commit saved before it
  clears the entries (:737-748) and is *undecided* until a state record with commit `≥ s.Index` (:669-671);
  a drop record whose commit is below `s.Index` while it is undecided restores the log read as if the
  record were absent (`alt`, kept beside `ents` by `appendEntry`, :623-630, :1633-1643; restored at
  :680-687 by `dropStart`, :1646-1652) and resets `match`, so a later record of the start matches again
  (else `ErrSnapshotNotFound`, :862-866). Removing the dropped record from the history (`walLive`) and
  folding the rest is that computation, **under `walCommitMono` (§7a, review F1)**: a decided start record
  is never dropped by a later drop record when the saved commits do not decrease and a drop's commit is the
  last saved one (the drop's commit is then at or above the deciding one), so every record a drop covers was
  undecided when the drop came, and `ValidSnapshotEntries` uses the same test (`drop.Commit < index`).
  Without it the reader and Go part ways (the review's counterexample, §7a).
- Non-start snapshot records: Go's `readAll` reads only the start's index; the reference model folds every
  kept record (`walSaveSnap`), which the existing proof (`walReadR_eq_openPos`, `walReadAllOk_walRead`)
  relates to Go's read from the start under `walCommitLe`. A dropped record is above the commit at its
  drop, hence never the start; removing it is what `ValidSnapshotEntries` does.
- Evidence: the WAL tester's reference with exactly this reader (`examples/etcd/wal/ref.go`'s `walRead`
  and `restartRead` skip `snap && (idx > c || dropped(h, i))` and `drop`, this commit), differential runs
  on the fork: 687 incarnations, 578 restarts checked, 0 violations (posix, 100 chains); the fork's
  `snapdrop_test.go` and `snapdrop_restart_test.go` (`TestRestartAfterDroppedSnapshotRecord`: the R3-38
  panic, end to end, fixed).

## 5. `walValidSnaps` (`WalDisk.lean`)

Before:

```lean
def walValidSnaps (I : WalHist) (k : Nat) : List (w64 × w64) :=
  (if k = 0 then [(W64 0, W64 0)] else []) ++
  (I.drop k).filterMap (fun o => match o with
    | .snap m _ => if uint.nat m.Index' ≤ uint.nat (walLastHS I).Commit' then some (m.Index', m.Term')
      else none
    | .save _ _ => none)
```

After:

```lean
def walValidSnaps (I : WalHist) (k : Nat) : List (w64 × w64) :=
  (if k = 0 then [(W64 0, W64 0)] else []) ++
  (walLive (I.drop k)).filterMap (fun o => match o with
    | .snap m _ => if uint.nat m.Index' ≤ uint.nat (walLastHS I).Commit' then some (m.Index', m.Term')
      else none
    | _ => none)
```

Why: `validSnapshotEntries` (wal.go:1058-1125) collects every snapshot record of the files from `k` on,
removes at each drop record those collected above its commit (:1092-1105), then keeps those at or below
the last commit (:1110-1115), in record order. `Create`'s `⟨0, 0⟩` record is never dropped (no commit is
below 0). A drop record of a purged file drops nothing any more in Go, and `walLive (I.drop k)` sees only
the records from `k` on: the same.

## 6. `walLastIdx`, `walCutPos`, `walLastSnapPos`, `walRelGuard`, `walIdxLe`, `walHasMaxIdx` (`WalDisk.lean`, `WalHistLemmas.lean`)

`walLastIdx`: both folds gain `| .drop _ => x`. Why: dropped records still raise `w.snapi` (wal.go:728-730,
every snapshot record read), and `RecordSnapshotDrop` changes neither `w.enti` nor `w.snapi`; a drop record
is not a `.snap`, so nothing else changes. (`walLastIdx` keeps counting dropped `.snap` records: they stay
in the history.)

`walCutPos`: unchanged. Why: no cut follows a drop record directly: `RecordSnapshotDrop` does not cut
(wal.go:973-988), and a cut only ends a `Save` or `SaveSnapshot` (their own records then precede it).

`walLastSnapPos`, `walRelGuard`, `walIdxLe`, `walHasMaxIdx`: unchanged as text (they quantify over `.save`
and `.snap` members; a `.drop` is neither). `walHasMaxIdx`'s `match` gains `| .drop _ => False`.

## 7. `walCommitLe`, `HistReadOk` (`WalHistLemmas.lean`, `InvWalCrash.lean`)

Before:

```lean
def walCommitLe (I : WalHist) : Prop :=
  walCommitLeFrom walFresh (I.filter (walKeep (uint.nat (walLastHS I).Commit')))
```

After:

```lean
def walCommitLe (I : WalHist) : Prop :=
  walCommitLeFrom walFresh ((walLive I).filter (walKeep (uint.nat (walLastHS I).Commit')))
```

Why: it is the reader's fold's `committed ≤ lastIndex` (R3-31); the reader is now over `walLive`.
`HistReadOk`: unchanged text. What it buys (DESIGN, "What it buys"): after the restart that drops `10@1`,
the history `Hs ++ [.drop {commit 5}]` keeps the record out of every extension's read, so `walCommitLe` of
the later prefixes (commit 13) holds, which R3-38 showed false without the marker.

## 7a. `walCommitMono` (new, `WalHist.lean`; review F1, required)

```lean
/-- **The saved commits never decrease, and a drop record's commit is the last saved one** (raft's `HardState`
commit never decreases; `RecordSnapshotDrop` writes the hard state `ReadAll` read). [trusted meaning] -/
def walCommitMono (I : WalHist) : Prop :=
  ∀ j (hj : j < I.length), match I[j] with
    | .save h _ => hsEmptyP h ∨ uint.nat (walLastHS (I.take j)).Commit' ≤ uint.nat h.Commit'
    | .drop h => h.Commit' = (walLastHS (I.take j)).Commit'
    | .snap _ _ => True
```

Where (approved by coordinator-E, #50 7265051616): a **precondition of the restart contracts, stated once**, as a
conjunct of `walFilesC`'s pure part beside `walCommitLe Hs` (`WalRecsCrash.lean`). That one place covers every
contract: `bootstrapRestartContract` (`InvRestart.lean`, both cases) and `bootstrapCrashContract`
(`InvCrashImage.lean:160`, both cases, its pre at :185, :212, and the crash image at :97) all take the files as
`srvFilesCH cfg.DataDir' id σ Hs D`, which is `walFilesC … Hs`. Before (the pure part):

```lean
    ⌜walSrvHist d.H = Hs ∧ walRead Hs = some σ ∧ walCommitLe Hs ∧ walIdxLe (2 ^ 61 - 1) Hs ∧
      d.metadata = walMetaEnc id cid ∧ d.sized = true ∧ (sized = true → walEntsSized d.H)⌝)
```

After:

```lean
    ⌜walSrvHist d.H = Hs ∧ walRead Hs = some σ ∧ walCommitLe Hs ∧ walCommitMono Hs ∧
      walIdxLe (2 ^ 61 - 1) Hs ∧ d.metadata = walMetaEnc id cid ∧ d.sized = true ∧
      (sized = true → walEntsSized d.H)⌝)
```

It is a precondition the proof discharges, never a premise of a top-level theorem. How we expect to discharge
it: the crash-aware durability invariant (`HistOkK`, `InvWalCrash.lean`) gains `walCommitMono Hs` for the whole
history (beside `HistReadOk Hs n` and `HistCommitMono Hs n`, which only bounds the crash prefixes' commits by the
last). It holds of `Create`'s empty history; each `Save` keeps it by raft's `ReadyRestFacts` (a `Ready`'s hard
state's commit is at least the one before, raft's `commitTo` only raising it; the same fact `histCommitMono_snoc`
already uses, `InvWalCrashPure.lean:72`); a `SaveSnapshot` keeps it trivially; `RecordSnapshotDrop`'s post gives
the drop's hard state as `walLastHS` of the history before it (§10); and a restart hands the history on
(`walRestartHist` keeps it: `walCommitMono (walRestartHist I)` from `walCommitMono I`), so the stopped or crashed
image's `walFilesC` gets it from the invariant (`walFilesAt_walFilesC` takes it as it takes `walCommitLe`; a crash
image is a prefix, and the property is prefix-closed). `HistReadOk`'s text is unchanged: the invariant carries
the new conjunct, the trusted text states it once.

Counterexample without it (the review's `TestTraces`, "decr: decided start dropped"; it meets the contract's
pre, `walCommitLe`, `walReadFacts`, `walRead I = some`):
`I = [Save(C1; 1..6@1), Snap(4@1), Save(C4), Save(C2), Drop(C2), Save(C5), Snap(4@1)]` (the `Drop(C2)` the one
Go's own restart wrote). The drafted `walRead`: base 4, entries `[5, 6]`, commit 5; Go: base 4, entries `[]` (the
first `4@1` was decided by `C4`, so `ReadAll`, wal.go:675-687, does not undo its clearing, while `walLive`
removes it). Modelling "undecided" exactly in `walLive` fails the other trace ("…, no 2nd rec": Go starts at 0
and the model would fold the decided `4@1`), because `ValidSnapshotEntries` removes every record above a drop's
commit, decided or not: no reader text agrees with Go on such histories, so the premise excludes them.

Why raft's writes satisfy it: raft never lowers the commit in a `HardState` (`raftLog.commitTo` only raises it;
an empty hard state is not written, `hsEmptyP`); a restart resumes from `walLastHS` (`RestartNode` from the
read hard state, `loadState`); the contracts exclude `ForceNewCluster` (which rewrites the log); and
`RecordSnapshotDrop` writes the hard state `ReadAll` read, `walLastHS` of the history before it (wal.go:850-854,
`proto.Clone(state)`; §10). The callers prove it from raft's invariant and `RecordSnapshotDrop`'s post.

## 8. Encoding and the ReadAll fold (proved models; `WalEncRecs.lean`, `WalEncFold.lean`)

- `WalMarshal` gains `encDrop : HardStateM → List w8` (= `snapDropMagic ++ encState h`, wal.go:979;
  `snapDropMagic = "\xffwal-snapdrop\x00"`, :994), `WalUnmarshal` gains `decDrop` (`UnmarshalSnapDrop`,
  :999-1009: `none` without the magic or on a protobuf error), and a type `snapDropType = 6`.
- `opDs`: add `| .drop h => [(snapDropType, M.encDrop h)]`.
- `raStep`: the state `RAState` gains `undecided : Bool`, `alt : List EntryM`, `altDisc : Bool`,
  `altOk : Bool`, `snapSinceDrop : Nat`; the entry branch also steps `alt` (wal.go:623-630,
  `appendEntry`); the state branch decides (:669-671); a new branch for `snapDropType` (:673-687: `decDrop`
  failure is an error; reset `snapSinceDrop`; if undecided and the start's index is above the drop's commit,
  `ents, disc := alt, altDisc` or `.error .sliceOutOfRange` when `¬ altOk`, `matched := false`); the
  snapshot branch raises `snapSinceDrop` and, at a start record above the commit, opens `alt` (:731-748).
- `readAllFold`'s success also returns `drop? : Option HardStateM` in write mode: `some hs` iff
  `matched ∧ snapSinceDrop > hs.Commit'` (:850-854).
- `walReadAt`: `((walLive (I.drop k)).filter …)`, as `walReadFrom`.
- `walOpBlank` (`wal/UnsavedDefs.lean`): add `| .drop _ => False` (unsaved.go:68: a drop record makes
  `Unsaved` return `false`).
- `normOp`/`normFrom` (`WalNorm.lean`): a drop record is written as is.
- `histCut`/`histCutRest`: a drop op is one record.

## 9. `ReadAll`'s spec (`Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__ReadAll.lean`)

The read is unchanged in form (`walReadAllOk (d.H.map WalOpG.toM) d.cut s σ`, now over `walLive` through
`walReadAt`). The handle gains the pending drop the read decided. New definition (`WalDisk.lean`):

```lean
/-- **A read from position `k` leaves a drop pending** (`ReadAll`'s `w.drop`, wal.go:850-854): after the
last drop record of `I.drop k`, a snapshot record above the last commit. -/
def walNeedsDropFrom (I : WalHist) (k : Nat) : Bool :=
  ((I.drop k).reverse.takeWhile (fun o => match o with | .drop _ => false | _ => true)).any
    fun o => match o with
      | .snap m _ => decide (uint.nat (walLastHS I).Commit' < uint.nat m.Index')
      | _ => false
```

```lean
/-- **A restart's read leaves a drop pending** (review F3: from the start of the history). -/
def walNeedsDrop (I : WalHist) : Bool := walNeedsDropFrom I 0
```

Post (success arm), added: `walDropPend w (if walNeedsDropFrom (d.H.map WalOpG.toM) k then some
(walLastHS (d.H.map WalOpG.toM)) else none)` for the `k` of `walReadAllOk` (the post's `∃ k` has to be
named for it: Go's `snapSinceDrop` runs over the files read, from the start's file; `k = 0` is not provable in
general). This is a proved spec, so the `k` adds no trust. Clients use the bridging lemma (the naming
invariant; review (2b)):

```lean
theorem walNeedsDropFrom_open (I : WalHist) (k : Nat) (s : w64 × w64) :
    k ≤ walOpenPos I s.1 → some s = walNewestPair (walValidSnaps I k) → ¬ walHasMaxIdx I →
    walNeedsDropFrom I k = walNeedsDrop I
```

Why `k` does not matter for the histories the WAL writes: a cut names its next file `max(w.enti, w.snapi) + 1`
(wal.go:1266-1272), `w.snapi` covering every snapshot record written or read, so every snapshot record before
the read file `F` has an index below `name(F) ≤ s.Index ≤ c` and is not above the commit. The review tried to
break it (`TestEarlierFile`: a dangling `8@1`, then an overwrite lowering `enti`, a cut, `Snap(7)`, segments of
200-600 bytes): the next file is named 9, `Open` at 7 reads the file holding `8@1`, and Go writes the drop.
Measured: `walNeedsDropFrom I k ≠ walNeedsDropFrom I 0` on no image (`needsKNeq = 0`), purges included (a purge
removes a prefix; a drop only looks back). `TestEarlierFile` (`examples/axiomcx/walmarker/`): `Save(C3; 1..3@1),
Snap(8@1), Save(C3; 4..5@1), Save(C7; 6..7@1), Snap(7@1), Save(C7)` under segments of 200, 300, 400 and 600
bytes: the cut after the overwrite names the next file `0000000000000001-0000000000000009.wal` (above `8`, by
`w.snapi`), `Open` at `7@1` reads the file holding `8@1` (or the only file, at 600), Go writes the drop each time
(`wroteDrop = walNeedsDrop = true`), and the next restart's read equals `walRead` (asserted). The handle's
representation (`walOpenWF`'s field list) gains the `drop` field: `w.drop ↦ p` with `p = null` iff the
pending drop is `none`, else `p ↦ hs` (`proto.Clone(state)`, a fresh `HardState`).

## 10. `RecordSnapshotDrop` (new: `Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__RecordSnapshotDrop.lean`)

```lean
/-- **`w.RecordSnapshotDrop()`** (wal.go:973-988): under `w.mu`, nothing when no drop is pending; else
encode the `SnapDropType` record of the pending hard state (`walpb.Record{Type: 6, Data: magic ++
marshal(hs)}`) and `sync` (fdatasync of the tail), then clear the pending drop. Success: the history
`I ++ [.drop hs]`, synced to its length; error (an encode or sync error): the handle failed
(`walSyncFailedF`, as `Save`'s), the history `I` or `I ++ [.drop hs]` (a write the sync did not make
durable). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (P : WalPbIn GF) (Mr : WalMarshal) :
    Prop :=
  ∀ (w : Loc) (dir : GoString) (i : Nat) (pd : Option HardStateM) (Q : WalDur → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
      walOpenWFI P Mr w dir i ∗ walDropPend w pd ∗
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI dir i d }> @ walAuMask, ∅
        <{ WalFs.walDiskAtI dir i
             { d with H := d.H ++ (match pd with | some hs => [WalOpG.drop hs] | none => []) },
           COMM Q d }> }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
      go!"RecordSnapshotDrop")) (Val #()))
  {{ (err : GoInterface), RET #err; ∃ d : WalDur, Q d ∗
      ((⌜err = GoInterface.nil⌝ ∗ walOpenWFI P Mr w dir i ∗ walDropPend w none ∗
          WalFs.walSyncedLb dir i (d.H.length + (if pd.isSome then 1 else 0))) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ walSyncFailedF Mr w dir)) }}
```

(The binders follow `WAL__Save.lean`'s; the error arm's history follows how `Save`'s spec states a failed
sync, which this draft did not re-check.) `Save` (when it writes, wal.go:1505), `SaveSnapshot` (:1565) and
`cut` (:1242) end with `walDropPend w none`: they take `walDropPend w _` and clear it. (Review, proof-only:
`Save`'s early `ErrSaveBatchTooLarge`, wal.go:1492, and `SaveSnapshot`'s `ValidateSnapshotForWrite` error
return before the clear, so state the `walDropPend w none` on success, or after the write point; harmless,
nothing is written on those arms.)

## 11. bootstrap (`openWALFromSnapshot`, bootstrap.go:826-866): the restart and crash contracts

`openWALFromSnapshot` is not translated (the restart branch is the axiom `bootstrap.wp_proofRestart`,
`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapRestart.lean`), so the change is to the axiom's text.
New definition (`WalHist.lean`; review F3: no read position):

```lean
/-- **The history after a restart's read** (R3-38): bootstrap's `RecordSnapshotDrop` appends the drop
record of the hard state read when the read left one pending (bootstrap.go:856-858). -/
def walRestartHist (I : WalHist) : WalHist :=
  if walNeedsDrop I then I ++ [.drop (walLastHS I)] else I
```

It is written once, in `wal.restartOk`'s body (`WalApi.lean`), so that every contract whose post is `bootOkR`
gets it: `bootstrapRestartContract` (`InvRestart.lean`, both cases) and, review F2 (required),
`bootstrapCrashContract` (`InvCrashImage.lean:160`, both cases: crash images are exactly where a dangling record
arises, so Go writes the drop there; left as it was, that contract claimed the history `Hs` where Go leaves
`Hs ++ [drop]`). Their posts' text `bootOkR cfg γ id N dir σ Hs …` stays; `wal.restartOk`, before:

```lean
  iprop((∃ (h : WalH GF), ⌜h.w = w⌝ ∗ storage.walOpen h 1 ∗ walHistH h Hs true ∗ ⌜walRead Hs = some σ⌝ ∗
      walMetaIs h id cid ∗ ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗ walPurgeRight h ∗
      (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc Hs.length)) ∗
    ⌜walReadFacts σ⌝)
```

After:

```lean
  iprop((∃ (h : WalH GF), ⌜h.w = w⌝ ∗ storage.walOpen h 1 ∗ walHistH h (walRestartHist Hs) true ∗
      ⌜walRead Hs = some σ⌝ ∗ walMetaIs h id cid ∗ ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗ walPurgeRight h ∗
      (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (walRestartHist Hs).length)) ∗
    ⌜walReadFacts σ⌝)
```

The read is the same (pure lemma to prove; true for every `I`):

```lean
theorem walRead_restartHist (I : WalHist) : walRead (walRestartHist I) = walRead I
```

since the drop's commit is `walLastHS I`'s, so it drops only records `walKeep c` already removes, and
`walLastHS` ignores it; the same argument gives `walCommitLe (walRestartHist I) ↔ walCommitLe I`, keeps
`walIdxLe`, and `walCommitMono (walRestartHist I)` from `walCommitMono I`. Why not `∃ k` (the first draft's
`walRestartHist Hs k`): under `∃ k` the post says only `Hs' = Hs ∨ Hs' = Hs ++ [.drop (walLastHS Hs)]`
(`k = |Hs|` always witnesses `Hs`), so row 3 could not conclude that the dangling record was dropped, which is
the point; and Go writes exactly when `walNeedsDrop Hs` (§9's naming argument; 0 disagreements measured).

The `Fatal` on `RecordSnapshotDrop`'s error is an exit (`AngelicExit`), as the read's. A crash between
`ReadAll` and the drop record's sync leaves `Hs` or `walRestartHist Hs` (the crash contract's `walFilesC` at
either; the next restart writes the record again when it is still needed). A second restart in a row writes
nothing (`snapSinceDrop` resets at the drop; `walNeedsDropFrom`'s `takeWhile` stops there). Both contracts'
docstring sentence "`bootstrap` writes no record on this contract's images" becomes "writes at most the drop
record, exactly when `walNeedsDrop Hs`".

## 12. `Unsaved` (`Spec/.../wal/Unsaved.lean`), `verifyRange`, `cut`

- `Unsaved`'s spec text is unchanged; `walBlank` changes through `walOpBlank` (§8).
- `verifyRange` (wal.go:1164-1235, `Verify`'s): a drop record with a bad magic is an error (:1214-1217).
  Whatever spec covers it gains that case.
- `cut` (7de60dd): `encoder.flush` before `Truncate` (wal.go:1243-1249). The spec's text is unchanged (the
  final file is the same); the proof's steps change (`WAL__cut.lean`, `WAL__cutTail.lean`), and the crash
  premise W1 loses the case of a torn frame at the truncate's moment.

## Open points (resolved by the review)

1. **Monotone commits**: the premise `walCommitMono` (§7a, F1).
2. **The read position of `walNeedsDropFrom`**: named in `ReadAll`'s proved post, bridged to `walNeedsDrop`
   by `walNeedsDropFrom_open` (§9); the trusted text uses no `k` (§11, F3).
3. **The tester's `needsDrop` over the whole image**: agrees with Go on every image the WAL writes, by the same
   naming argument (`needs0Neq = 0` in every run, purges included).

## What is left

- Put §1-§8 in the tree and repair the matches (48 modules), re-prove `ReadAll` (new fold state),
  `ValidSnapshotEntries` (the drop branch), `Unsaved`, `Save`/`SaveSnapshot`/`cut` (the `drop` field
  cleared; `cut`'s flush), the WAL's ownership predicates (the struct's new `drop` field: every
  `WAL` points-to and allocation), and prove `RecordSnapshotDrop` (§10).
- Change the trusted text (§7a `walCommitMono` in `walFilesC`, §11 `wal.restartOk`; approved, #50 7265051616),
  with `walRead_restartHist`; add `walCommitMono` to the durability invariant (`HistOkK`) and discharge it there.
- Re-prove the WAL tester's reference against the new `walRead`/`walReadFrom` (`WalTester/Proof/.../walRead.lean`
  and the oracle's encoding: `walOp` has a new field `drop`, `oracle.go`'s kind 2).
- Row 3: `rnRestartAllocK_dangling` / `rnDurK_save.law` over the history with the drop record (DESIGN,
  "What it buys").

## The harness

`examples/axiomcx/walmarker/` (`walmarker_test.go`, the review's harness with assertions added; `README.md`):
`go test ./axiomcx/walmarker/` from `examples/` runs a short random run (40 sessions), the traces and
`TestEarlierFile` in about 20 s; `-walmarker.n 600 -walmarker.seed 38` (and `-walmarker.torn`, `.smallseg`,
`.purge`, `.nonmono`) the review's long runs. Rerun 2026-11-30: default run 267 pre-images, 40 drops, 0 of every
mismatch count; seed 3 with purges and 400 B segments, 150 sessions: 994 pre-images, 150 drops, 16 purges, 0.

## §F4 `walFiles` (and `walRecs`) over `walLive` (2026-11-30; approved by coordinator-E, #50 7265599791)

Found while putting §1-§8 in the tree (`WalRecs.lean`'s `walRecs_closeAU`). `walFiles` (`WalRecs.lean`, the
graceful files of a closed WAL) and the sealed layer-2 records `walRecs` state the history's **eager fold**
(every snapshot record applied). Once a history holds a drop record, the eager fold applies the snapshot
record it dropped and `walRead` does not, so the two disagree and `walRecs_closeAU` (which gives `walFiles`'s
`walRead` conjunct from `walRecs`' eager fold, `walRead_of_fold`) cannot be proved.

Before (`walFiles`'s pure part; `walRecs`' likewise, with `h.md` for the metadata):

```lean
    ⌜walRead (walSrvHist d.H) = some σ ∧ walFoldChkFrom walFresh (walSrvHist d.H) = some σ ∧
      d.metadata = walMetaEnc id cid ∧ d.sized = true ∧
      (sized = true → walEntsSized d.H) ∧ walCommitLeFrom walFresh (walSrvHist d.H)⌝)
```

After (the `walRead` conjunct unchanged; `walLive` applied to the server's view, `walLive (walSrvHist d.H)`,
since `walLive` is over the model's operations; `walSrvHist` is a map, so this is the coordinator's
`walSrvHist (walLive d.H)`):

```lean
    ⌜walRead (walSrvHist d.H) = some σ ∧ walFoldChkFrom walFresh (walLive (walSrvHist d.H)) = some σ ∧
      d.metadata = walMetaEnc id cid ∧ d.sized = true ∧
      (sized = true → walEntsSized d.H) ∧ walCommitLeFrom walFresh (walLive (walSrvHist d.H))⌝)
```

Why not (a), `walNoDrop (walSrvHist d.H)` in `walRecs`: a dropping restart's history keeps its drop record
(`walRestartHist`), so `walRecs` would be unreachable on exactly R3-38's path. Direction: the eager fold of the
live history is what the restarted WAL's later `Save`s and `SaveSnapshot`s extend (`walLive_snoc_save`,
`walLive_snoc_snap`: a record appended after every drop record is kept), and `walRead_of_fold` holds over it.
With no drop record (every graceful history before R3-38) `walLive H = H` (`walLive_noDrop`): the text means
what it did.

`walBaseLb` (persistent, a prefix `H0` of the monoList history) folds `walLive (walSrvHist H0)` too. Base
monotonicity from a prefix to the whole history fails across a later drop record (a prefix ending before it
applies the record the drop removes), so `walFold_prefix_b` and `walRecs_baseLb_le` were removed: neither had a
user (the posts that produce `walBaseLb`, `InvWal.lean`, have no consumer of it either). Restarting the monoList
at a fresh ghost name is not needed for this; it would be if a client ever compares a base lower bound with
records across a restart.

## Review (2026-11-30; `/home/ubuntu/.claude-C/jobs/3ed02d4d/tmp/rev-marker/review.md`, session-local)

**Verdict: SOUND WITH FIXES.** F1 required (as drafted, the restart axiom was false for some `Hs` its pre
admits), F2 required, F3 strongly advised; all three folded in above (§7a, §9, §11). Method: the `axiom` skill's
steps 1-4 (step 5, a Lean counterexample, does not apply to a draft), with a Go transcription of the drafted
Lean (`walLive`, `walDropsAfter`, `walRead`, `walCommitLe`, `walNeedsDropFrom`, `walRestartHist`,
`walFoldChkFrom`/`walLastHS` skipping `.drop`) run against the real WAL at `fc5c79be47b2`, restarted as
`openWALFromSnapshot` does (the newest of `ValidSnapshotEntries`, `Open`, `ReadAll`, `Repair` once,
`RecordSnapshotDrop`), every prefix image restarted on a copy.

Differential runs (per image meeting the pre: Go's read = `walRead I`; history after the restart `I` or
`I ++ [.drop (walLastHS I)]`; Go's decision = `walNeedsDropFrom I 0` = `walNeedsDropFrom I k`;
`walRead I' = walRead I`; `walCommitLe I'`):

| run (seed) | sessions | restarts | pre-images | Go err | drops written | read mism | hist/needs/lemma/cle | torn (bad) | drop-torn (bad) |
|---|---|---|---|---|---|---|---|---|---|
| mono, torn (38) | 600 | 830 | 3925 | 59 | 545 | 0 | 0/0/0/0 | 2733 (0) | 1090 (0) |
| mono, torn, 400 B segments (2) | 600 | 872 | 4067 | 49 | 624 | 0 | 0/0/0/0 | 2778 (0) | 1248 (0) |
| mono, 400 B segments, purge (3) | 600 | 815 | 3953 | 43 | 545 | 0 | 0/0/0/0 | n/a | 1090 (0) |
| non-mono, torn (4) | 600 | 857 | 3230 | 27 | 511 | 0 | 0/0/0/0 | 2710 (0) | 1022 (0) |
| non-mono, 400 B segments (9) | 1500 | 2033 | 8033 | 57 | 1272 | 0 | 0/0/0/0 | n/a | 2544 (0) |

("Go err" is allowed: bootstrap's `Fatal`. The random non-mono generator never hit F1's narrow pattern; the fixed
trace does.)

Traces (`TestTraces`, at the fixed text):
- **R3-38**: `[Save(C5; 1..6@1), Snap(10@1), R, Save(C6; 7..13@2), Save(C13), R]`: the first restart writes
  `Drop(C5)`; the second reads base 0, entries 1..13, commit 13 = `walRead`; `walCommitLe` holds.
- **R3-34**: `[Save(C5; 1..12@1), Snap(10@2), R, Save(C15; 8..15@3), R]` reads base 0, entries 1..15 (8..15@3),
  in agreement: the revived record of R3-34 no longer arises.
- Pass: a dangling record re-received and then decided (`…Drop(C5), Snap(10@2), Save(C10), Save(C12; 11..12)`);
  a drop then a valid re-save of the same index; two restarts in a row; R3-34's crash-restart-crash.
- **F1's counterexample** (decreasing commits, §7a): fails without `walCommitMono`, excluded with it.
- Old F1 (R3-31): the pre still fails, as before. Old F1 (stale `w.drop`): fixed in Go by `fc5c79be4`
  (`Save` wal.go:1505, `SaveSnapshot` :1565, `cut` :1242 clear `w.drop`).
- A crash inside `RecordSnapshotDrop` (its record truncated or zeroed, twice per drop written): every image
  restarted to `walRead I`, history `I` or `I ++ [drop]`.
- A drop record whose covered snapshot was purged: the same in Go and in `walLive` (a drop only looks back, a
  purge removes a prefix); 0 mismatches in the purge run.

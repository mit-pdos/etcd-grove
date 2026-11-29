# R3-38: the WAL contract's text for the snapshot-drop marker (DRAFT, 2026-11-29)

Status: **draft, not in the tree.** The etcd pin is `fc5c79be47b2` (upamanyus/etcd branch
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
  `walSnapDisc`, `walFoldChkFrom`, `walKeep`, `walRead`, `walReadFrom`, `walReadCut`, `walReadR`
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
  folding the rest is that computation. A decided start record is never dropped by a later drop record
  when the commits the history saves do not decrease (the drop's commit is the last commit read, at or
  above the deciding one): **condition**, see "Open points" (1).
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

Post (success arm), added: `walDropPend w (if walNeedsDropFrom (d.H.map WalOpG.toM) k then some
(walLastHS (d.H.map WalOpG.toM)) else none)` for the `k` of `walReadAllOk` (the post's `∃ k` has to be
named for it: Go's `snapSinceDrop` runs over the files read, from the start's file). The handle's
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
`cut` (:1242) end with `walDropPend w none`: they take `walDropPend w _` and clear it.

## 11. bootstrap (`openWALFromSnapshot`, bootstrap.go:826-866): the restart contract

`openWALFromSnapshot` is not translated (the restart branch is the axiom `bootstrap.wp_proofRestart`,
`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapRestart.lean`), so the change is to the axiom's text.
New definition (`WalHist.lean`):

```lean
/-- **The history after a restart's read** (R3-38): bootstrap's `RecordSnapshotDrop` appends the drop
record of the hard state read when the read left one pending (bootstrap.go:856-858). -/
def walRestartHist (I : WalHist) (k : Nat) : WalHist :=
  if walNeedsDropFrom I k then I ++ [.drop (walLastHS I)] else I
```

`bootstrapRestartContract` (`InvRestart.lean`): both cases' posts `bootOkR cfg γ id N dir σ Hs …` become
`∃ k, bootOkR cfg γ id N dir σ (walRestartHist Hs k) …` (the read position Go read from; or state it with
`walOpenPos Hs s.1` for the start `s`, which is what `Open` selects), and `wal.restartOk`'s body
(`WalApi.lean`) holds the WAL at that history, synced to its length:

```lean
iprop((∃ (h : WalH GF), ⌜h.w = w⌝ ∗ storage.walOpen h 1 ∗ walHistH h Hs' true ∗ ⌜walRead Hs' = some σ⌝ ∗
    walMetaIs h id cid ∗ ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗ walPurgeRight h ∗
    (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc Hs'.length)) ∗ ⌜walReadFacts σ⌝)
```

(`Hs'` = `walRestartHist Hs k`.) The read is the same (lemma to prove, pure):

```lean
theorem walRead_restartHist (I : WalHist) (k : Nat) : walRead (walRestartHist I k) = walRead I
```

since the drop's commit is `walLastHS I`'s, so it drops only records `walKeep c` already removes, and
`walLastHS` ignores it. The `Fatal` on `RecordSnapshotDrop`'s error is an exit (`AngelicExit`), as the
read's. A crash between `ReadAll` and the drop record's sync leaves `Hs` or `Hs'` (the crash contract's
`walFilesC` at either; the next restart writes the record again when it is still needed, DESIGN "Crash
points"). The contract's docstring sentence "`bootstrap` writes no record on this contract's images"
becomes "writes at most the drop record".

## 12. `Unsaved` (`Spec/.../wal/Unsaved.lean`), `verifyRange`, `cut`

- `Unsaved`'s spec text is unchanged; `walBlank` changes through `walOpBlank` (§8).
- `verifyRange` (wal.go:1164-1235, `Verify`'s): a drop record with a bad magic is an error (:1214-1217).
  Whatever spec covers it gains that case.
- `cut` (7de60dd): `encoder.flush` before `Truncate` (wal.go:1243-1249). The spec's text is unchanged (the
  final file is the same); the proof's steps change (`WAL__cut.lean`, `WAL__cutTail.lean`), and the crash
  premise W1 loses the case of a torn frame at the truncate's moment.

## Open points

1. **Monotone commits.** `walLive` drops a record at a later drop record whose commit is below its index;
   Go undoes only an *undecided* start record. They agree when no state record with a commit at or above the
   record's index comes between it and the drop record, which holds when the saved commits never decrease
   (the drop's commit is the last read). Raft's `Save`s never lower the commit, but `walLastHS` (`phsNext`)
   does not enforce it: the restart contract needs it as a fact of `Hs` (from the durability invariant,
   like `walCommitLe`), or `walLive` must model "undecided" exactly.
2. **The read position of `walNeedsDropFrom`.** Go's `snapSinceDrop` runs over the files `Open` selected
   (from the start's file). A snapshot record above the commit in an earlier, unread file is not seen.
   The spec has to name the `k` of `walReadAllOk` (the post's existential) for it.
3. The tester's reference (`examples/etcd/wal/ref.go`, this commit) computes `needsDrop` over the whole
   image (`needsDrop(im)`), not from the read position; it agreed with Go on every run, but (2) says where
   they could differ (a purge between the dangling record and the start).

## What is left

- Put §1-§8 in the tree and repair the matches (48 modules), re-prove `ReadAll` (new fold state),
  `ValidSnapshotEntries` (the drop branch), `Unsaved`, `Save`/`SaveSnapshot`/`cut` (the `drop` field
  cleared; `cut`'s flush), the WAL's ownership predicates (the struct's new `drop` field: every
  `WAL` points-to and allocation), and prove `RecordSnapshotDrop` (§10).
- Change the restart axiom's text (§11), with `walRead_restartHist`, and review it (the `axiom` skill).
- Re-prove the WAL tester's reference against the new `walRead`/`walReadFrom` (`WalTester/Proof/.../walRead.lean`
  and the oracle's encoding: `walOp` has a new field `drop`, `oracle.go`'s kind 2).
- Row 3: `rnRestartAllocK_dangling` / `rnDurK_save.law` over the history with the drop record (DESIGN,
  "What it buys").

# The torn WAL's target (TORN, branch `torn-wal/2026-12-07`)

Step 1 of `/shared/tmp/coord-03/tornlaw-plan.md`: carry, across a crash, which records the reader may accept
past a torn head (`RestEnc`/`PendStopW`'s target, `WalLay.tgt`), and relate them to the pre-crash history
(`WalLay.pre`). This file records what is specific to that work.

## Zero-byte operations grow `d.H` (TORN-3, 2026-12-07)

**Finding.** One operation adds to `d.H` and writes no byte: `Save(hs, [])` with `hs` empty. `WAL.Save.spec`'s
atomic update appends `(WalOpG.save hs es).toRaw` in every case (`Spec/.../storage/wal/WAL__Save.lean`), while
`wal.Save` returns early on an empty batch (the proof's shortcut, `Proof/.../wal/WAL__Save.lean`, "nothing
written"); `opDs (.save h [])` is `[]` when `hsEmptyP h` (`WalEncRecs.lean`). No other operation does: a
snapshot and a drop write one record each, a cut writes a new segment's header, and nothing else appends to
`H`. etcd's raft loop calls `Save` on every `Ready`, so a generation that crashes before writing anything can
still have grown `d.H` by such operations (the server's "crashed inside the torn boot's window" case).

So "under the guard (nothing appended this generation), `d.H <+: lay.pre`" is false: `d.H` gains zero
operations that `lay.pre` (the pre-crash history, fixed for the generation, as the persistent `walPreH`
ghost of the plan's step 3 will be) does not have.

Such an operation is invisible to everything the reader computes: no records, `walLastHS` unchanged
(`phsNext p h = p` for an empty `h`), so `histN`'s normalization of the operations after it is unchanged.

**Fix chosen: compare the histories with the zero operations erased.** `walNzH H := H.filter (¬ walZeroOp ·)`
(`walZeroOp o`: `o.toM = .save h []` with `hsEmptyP h`). The invariant becomes "under the guard,
`walNzH d.H <+: walNzH lay.pre`", and the target is related to the records of `d.H ++ X`,
`X = (walNzH lay.pre).drop (walNzH d.H).length` (positions of `d.H` stay aligned with the layout's cuts).
The alternative, extending `lay.pre` at each zero operation, keeps an exact prefix in the WAL but makes `pre`
change within a generation, which a persistent `walPreH` cannot follow; it would push the same erasure into
the spec anyway. Both need the lemma "erasing zero operations past the last cut leaves the last segment's
records unchanged".

**Change to the approved spec text** (ledger entry 2026-12-07, amended there): in the torn disjunct,
`d.H <+: H0` becomes `walNzH d.H <+: walNzH H0`, and `H0.drop d.H.length` becomes
`(walNzH H0).drop (walNzH d.H).length`. For the server (`tornLaw`), zero operations change none of
`walCommitMono`, `walDropOk`, the snapshot records past the prefix, or `walValidSnaps`, so the derivation of
the plan's (c) goes through on `walNzH H0`.

## The guard flips at a commit, not at a write (TORN-3, 2026-12-07)

`CrashTo`'s target as TORN-2 planned it, `walTgt (if G then lay.tgt else crashTgtL …)` with
`G := lay.z0 = |segStream d …|`, depends on `d`; `Save`'s commit (`SaveAbs.crashTo_snoc`) appends an
operation before any byte is written, so `G` can turn false at the commit while the crash images are those
of before it (records of `lay.tgt` past the torn head), and `lay.tgt ⊆ crashTgtL d' …` does not follow.

**Fix.** The old tail's target is `oldTgt lay := if TailZeros lay then [] else lay.tgt` (F-Z: `lay.old` is
zeros past `z0`, nothing to read there). `tailStop` targets `walTgt (oldTgt lay)`; `CrashTo` targets
`walTgt (if G then oldTgt lay else crashTgtL …)`. A commit that adds a record runs under F-Z
(`walAbsD_snoc`'s premise, `Append`'s `hZ`), so at the flip the old target is `[]`. `crashTo_tailL` (F-Z)
gives the `else` form (both `[]` under `G`); `crashTo_tailR` (`RepOld`, so `G`) passes `tailStop`'s target
through; at the crash, `crashLay`'s new `tgt` is the target at the image, and where the new `old` is zeros
past `z0` (`TailZeros` of the new layout) `pendStopW_zeros` gives any target.

## Item 1 landed on the branch: `WalLay.tgt` and the switch-over (TORN-3, 2026-12-07)

`WalLay.tgt`; `oldTgt`, `NoAppend`, `crashTgtL`/`crashTgtR`/`crashTgt` (`Abs.lean`); `CrashTo`'s default target is
`crashTgt C Mr d lay`; `tailStop` targets `walTgt (oldTgt lay)`; `crashLay` takes the new `tgt`
(`crashTgtR d lay I`); `crashTo_tailL`/`crashTo_tailW` keep `tail_decodeB`'s membership; `crashTo_snoc` takes
`TgtSnoc` (`crashTgt_snoc`, from `WalAbsD` and `Append`'s F-Z); `crashTo_congr_lay`/`_fo` and the decoders'
old condition `h0` are generic in the target; `crashOkA_same` takes `z0`/`old`/`tgt` equal.

The `walAbsD_syncP` WIP `sorry` is closed by TORN-4 (next section).

## Item 2: `WalLay.pre` and `TgtPre` (TORN-3, 2026-12-07)

`WalLay.pre`; `walZeroB`/`walNzH`, `RecOfOp` (type and data among `opDs Mr (normOp p o.toM)` for some
state `p`), `TgtPre`, and `WalAbsD.tgtPre : NoAppend → TgtPre` (`Abs.lean`):

    TgtPre Mr d lay := ∀ y ∈ lay.tgt, walNzH d.H <+: walNzH lay.pre ∧
      ∃ o ∈ (walNzH lay.pre).drop (walNzH d.H).length, RecOfOp Mr y o

Guarded by a record of `tgt` (so `cutLay`, `tgt := []`, and `Create` hold it vacuously), and only by
`NoAppend` (not F-Z: zeros carry `tgt` along harmlessly). Kept: a commit while nothing is appended writes
nothing, which `walNzH` erases (`walAbsD_snoc`); the crash sets `pre := crashPre d lay` (`lay.pre` if
nothing was appended, else `d.H`) and proves it in `crashTo_start`, through `lastSegRecs_suffix`
(`SegPre.lean`: the last segment's records past a prefix `I`'s are records of the writing operations of the
suffix). Positions are never compared, only membership in `(walNzH pre).drop |walNzH d.H|`, so neither the
zero operations nor the image's being shorter than `d.H` need an equality of records.

Left for step 4/5: `RecOfOp` is per state record of a `save` *normalized* against an unknown state `p`
(a `Save` of entries with an empty state writes `p`'s state record), so the torn disjunct's
`walOpVse o = walOpVse o'` must compare the reader's op with `o'` normalized (`normOp p o'.toM`), not
raw: one more refinement of the approved text to settle at step 5.

## The handle's reader-stop names the layout's target (TORN-4, 2026-12-07)

**What changed.** `walAbsD_syncP`'s `tailStop` (`TailSyncLayP.lean`) no longer has a `sorry`: the handle's reader-stop
fact (`hpv`) is `PendStopW … (walTgt lay.tgt)` for the layout being synced. The target reaches the handle through
**the lent token**, not through a new `(dir, inc)` ghost:

- The lent map's entries carry the layout's target: `LentE := GName × Nat × Bool × Bool × List WalRec`
  (`Ghost.lean`); the raw token `walLentTokBT dir γ k p b t`, `walLentTokT dir γ k p t` (target named),
  `walLentTokB`/`walLentTokBB` hide it (every existing user unchanged in statement).
- `walLentRes`' per-entry fact is `LentOkT` = `LentOk` ∧ `LentTgt Ls dir t` (`∀ lay, Ls !! dir = some lay →
  lay.tgt = t`, `Inv.lean`). A step that replaces a lent tail's layout keeps `tgt` (`walLentRes_insert_same`'s
  `ht`, an auto-param `rfl`; `walLentRes_insert_sameL`'s, `walTailKeyL(B)_same`'s, `walTailsRes_cutPE`'s and
  `syncLay_any(E)`'s new conjunct `L.tgt = lay.tgt`); registrations record `lay.tgt` (`walLentRes_regPend`,
  `walLentRes_lend`; `walTailsRes_registerPend`, `walInvBody_readReg`, `walInvRegisterPendLaw` hand out
  `walLentTokT … true lay.tgt`); `walLentRes_lookupT`/`lookupBT` read it back.
- `TailMetaE`/`TailMetaRP`/`TailMetaRWP` take the target `T` (`PendStopW … (walTgt T)`); `walTailPE` and
  `walTailPO` hold `∃ t, walLentTokT … t ∗ … tm t m bs` (`walTailPO`'s `tm` reads `t`).
- The origins derive the target from the invariant's `tailStop` (`walTgt (oldTgt lay) ⊆ walTgt lay.tgt`,
  `walTgt_oldTgt`, `TailCrashPend.lean`): `pendStop_of_tailLast` (ZeroToEnd's first step, `walInvBody_pendStop`,
  which returns `walLentTokT … false t` with `t = lay.tgt` by `LentTgt`) and `walRepairFile` (Repair's registration,
  `repair_register`). The consumer `walInvBody_syncPE` takes `walLentTokT … t` and its lookup gives `lay.tgt = t`.

**Why not the `(dir, inc)` ghost for this.** A persistent `(dir, inc) ↦ (pre, tgt)` needs the invariant to tie
`Ls`' layouts to the ghost at the current incarnation, re-proved at every step that changes `Ls` (~24 `WalsOk` step
lemmas, ~45 files that rebuild `walTailsRes`), and the handle to know its incarnation. Every state that holds a
reader-stop fact already holds a lent token whose entry the invariant ties to the layout (`LentOk`: `k = |old|`),
and those ties are maintained by the ~20 `walLentRes_*` lemmas of `Inv.lean`. The `(dir, inc)` ghost remains the
plan's step-3 `walPreH` (for `ValidSnapshotEntries`, which reads the invariant directly, not through a handle).

**Open: two `sorry -- TORN WIP`**, both the same bookkeeping fact: the lent token's target after a sequence of
resize steps is the one before. `ZeroToEnd.wp_specWalTail`'s error post (`ZteWalTail.lean`) and
`os.File.Truncate.wp_specRepTail`'s success post (`RepairTruncate.lean`): the token goes into `growTie`/`repTie`,
whose steps (`walInvBody_tailW`, `walTail_truncSup(R/G)`, `walTail_fallocSup`, `truncFinP`) hold it as
`walTailKeyL(B) dir γ ok bt`, where `walLentTokB`/`walLentTokBB` hide `t`; the fragment never changes, but the
existential loses which `t` it is. **Fix (mechanical, ~100 edits in 8 files):** `walTailKeyL`'s `ok` becomes
`Option (Nat × Bool × List WalRec)` (`some (k, p, t)` ↦ `walLentTokT dir γ k p t`, `walTailKeyLB`'s true case
`walLentTokBT … bt t`), through `TailAccW`, `TruncSup`, `TruncSupRep`, `GrowSup`, `TailWriterW(NE)`, `ReadAllSynced`,
`ZteWalTail` (`growTie`), `RepairTruncate` (`repTie`).

## Step 4's plan (TORN-4, 2026-12-07)

The fold over what `validSnapshotEntries` reads on a torn tail: the records of the history's segments (`I = d.H`),
the pending entry run, then records each of type 0, an entry record, or in the target `T` with `TgtPre` (each a
`RecOfOp` of an op of `X = (walNzH pre).drop |walNzH d.H|`). Statement (`VsePure.lean` or a new `VseTorn.lean`):

    vseOut U (recs(I) ++ pend ++ rest) = walValidSnaps ((histM d) ++ os) d.cut
      with ∀ o ∈ os, ∃ o' ∈ X, ∃ p, walOpVse o = walOpVse (normOp p o'.toM)

Proof: (i) classify each record of `rest` (`vseHsStep`/`vseCollStep` ignore types 0, entry, crc, metadata:
`vseColl_neutral`); a target record `(y.typ, y.data) ∈ opDs Mr (normOp p o')` is a state record (`os` gets
`save p' []`, `p'` its decoded state, not empty), a snapshot record (`snap m al`) or a drop record (`drop h`), each
an op whose `opDs` is that one record and which `normOp` fixes; (ii) the non-neutral records of `rest` are then
`os.flatMap (opDs Mr)`, which `vseOut` folds as the last segment extended by `os`; (iii) `vseOut_segs` on
`Ss.dropLast ++ [Ss.getLast ++ os]` (its `normH` premise from (i)) gives `walValidSnaps`. `vseOut_pend` drops the
pending run. Needs `walOpVse` (forgets a save's entries) and the pre-approved normalized comparison (ledger
amendment). ~250-400 lines.

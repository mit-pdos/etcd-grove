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

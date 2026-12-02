# `ReleaseSnapDBs` / `SaveDBFrom` and the snapshot directory: second review (AR-7)

Date 2026-12-02. Reviewer: AR-7 (an `axiom`-skill agent, read-only, for etcd-grove-03), at `k8s-crash-scope` @ `8f3260f864`.
Verdict: `snap.Snapshotter.ReleaseSnapDBs.wp_proof` refuted with the public lemma `storage.snapHeld_restart` (case 1),
sound while that lemma is gated; fix (a) approved by coordinator-E and implemented on branch `ar7-snapheld` (`94365971`);
case 3 (`SaveDBFrom`'s "kept" file) harmless, its docstring corrected. The verdict as AR-7 wrote it follows.

# AR-7 verdict: ReleaseSnapDBs / SaveDBFrom and the snapshot directory (k8s-crash-scope @ 8f3260f864)

Read-only review. Go evidence: /shared/tmp/ar7/cx/cx_test.go and its output, /shared/tmp/ar7/go-test.out.
No Lean counterexample was built: the brief said no edits or builds. Below, "provable" means the
derivation is written out from the statements at 8f3260f864.

## Verdicts

| Axiom / law | Verdict |
|---|---|
| `snap.Snapshotter.ReleaseSnapDBs.wp_proof` | **REFUTED with the public lemma `storage.snapHeld_restart`** (case 1). It survives only while that lemma is gated |
| `snap.Snapshotter.SaveDBFrom.wp_proof` | **SOUND WITH CAVEATS** (case 3 is a docstring misdescription and does no harm) |
| `storage.storage.Release` | a proved theorem over `ReleaseSnapDBs`. It inherits case 1 and is the call a refuting program would make |
| `snapDir_take`, the crash law, `snapDir_init` | proved lemmas; sound as lemmas. `snapDir_take`'s safety argument for `ReleaseSnapDBs` is what case 1 breaks |

## Case 1 (a taken file before its rename): a real refutation, through `snapHeld_restart`

The prior review (`releasesnapdbs.md`) accepted this argument: no caller of `ReleaseSnapDBs` holds
`Rm j` for a held `j`, because `R'` (the only thing that makes `Rm j`) is sealed in
`storage.snapHeld`, and only `OpenSnapshotBackend` opens the seal, after its rename. The seal on
`import all` is enforced by `etc/import-all.txt`. But commit 2b8cc05bef (R3-34 S2, 2026-11-29) added
`storage.snapHeld_restart : snapHeld p D R' ⊢ fileAt p D ∗ R'` as a **public theorem** in
`Proof/go_etcd_io/etcd/server/v3/storage/SnapHeld.lean`. `rafthttp/Net.lean` imports that module
publicly. No gate covers the theorem; its docstring makes an outside-the-logic claim ("No Release runs
in between"). So any client opens the seal before the rename.

The derivation, using the server's own instances (`Rm = snapRmM γt`, and `snapRmM γ j` is
`monoNatLbOwn γ (j+1)`):
1. `SaveDBFrom(sd, 5)` saves index 5 (in `M` and `E`).
2. `snapDir_take` at 5, with `R = monoNatAuthOwn γt 1 c` (`c ≤ 5`) and
   `R' = monoNatAuthOwn γt 1 6`, using `snapRmM_take`. This step is exactly as in
   `NewServerR.lean:392`.
3. `snapHeld_restart` returns `fileAt (snapDBPath sd 5) D` and the authority at 6. From the
   authority, `snapRmM γt j` follows for every `j ≤ 5`.
4. `ReleaseSnapDBs(6)` (or `storage.Release(6)`): its precondition `□ ∀ j < 6, Rm j` holds.
5. `os.Rename(snapDBPath sd 5, backend path)`: `os.Rename.spec` takes `fileAt src D ∗ bPath γ dst` and
   returns `err = nil`. Then `if err != nil { panic }` is provable dead code.

Go actually panics. With the fork's snap package (`examples/go.mod` replaces), `TestTakenThenReleased`
fails with:
`panic: rename of the taken file failed: rename .../0000000000000005.snap.db .../db: no such file or directory`.

The proof at NewServerR has `fileAt j` and `monoNatAuthOwn γt 1 (j+1)` unsealed side by side, which is
exactly the position of step 3. Real etcd renames first (bootstrap → `recoverSnapshotBackend` →
`OpenSnapshotBackend`), so **no existing result is wrong**. What is broken is that the axioms, together
with a public lemma, prove a program Go crashes on.

**Fix (minimal):** stop `snapHeld_restart` from being a public unseal. Either:
- (a) make `bootstrapRestartContract` / `bootstrapCrashContract` take `snapHeld` and open it only inside
  `OpenSnapshotBackend`'s proof, which is the existing gated opener; or
- (b) move the lemma into a module that `import all`s `SnapHeld`, and add an `allow … SnapHeld
  NewServerR` line to `etc/import-all.txt`. That keeps the meta-argument but makes it gated and visible.

Option (a) restores the reviewed argument as it was.

## Case 2 (a pending file a crash brings back after a release removed it): body-proof-only

After the crash, `j ∈ E ∖ M`. Its name is held by nobody: the crash law drops that index's new slot,
and `ReleaseSnapDBs` consumed the old `fileAt`. Only a holder of the name's claim can assert anything
about the file there. Go's two remaining operations on such a name are both covered:
- `SaveDBFrom(j)` gets `ErrExist` and keeps the file. The model says "kept", and the post `snapSaved j`
  is true.
- `ReleaseSnapDBs` removes the file. Its post asserts only that the invariant is kept, and the
  invariant is unchanged.

`snapDir_take` at `j` is impossible because `Rm j` is in the invariant, so no proof can open that file.
No false fact can be derived; only a body proof (which needs a claim for the `os.Remove`) gets stuck.

## Case 3 (a saved, removed index written again by `SaveDBFrom`): body-proof-only, a docstring caveat

The model's "a saved index is kept, no ghost step" is false of Go when `j ∈ E ∖ M` and the file is
absent: `os.Link` succeeds and Go creates a new file, possibly holding a different image `D'`. This is
harmless for the same reason as case 2:
- the claim on the name is held by no one (it was dropped at the release or at the rename's `fileFree`,
  which `OpenSnapshotBackend` discards);
- the post `snapSaved j` is true;
- the file can never be taken (`Rm j`), and a later `ReleaseSnapDBs` removing it changes nothing in
  the logic.

The caveat is the docstring: it should say that at a saved index whose file is gone, Go writes the file
again and the axiom forgets it. More importantly, **any fix that gives the invariant a claim on
`E ∖ M` names must also change `SaveDBFrom`**: it then has to step on that claim, writing the file,
which leaves the name with any contents.

## The KC-13 body route (not a soundness fix)

To prove `ReleaseSnapDBs`'s body, the invariant should keep a claim on every canonical name. For an
`E ∖ M` name, that is a claim on "present or absent, any contents, any crash" (a `fileAnyDur`-like
predicate). Then:
- `OpenSnapshotBackend` (or a new law `snapDir_return`) gives the rename's `fileFree src` back to the
  invariant;
- `SaveDBFrom` at an `E ∖ M` name steps on that claim;
- the crash law keeps the `E ∖ M` slot instead of dropping it.

Case 1 still needs the held window excluded inside the logic. The cleanest way is for the take to leave
`j` in a held set `H` with no `Rm j`. The counter is raised and `□ Rm j` stored only at the return, after
the rename. The invariant then refutes `Rm j` for held `j`, for example by keeping a fragment of the
counter's authority at a value ≤ `j` until the return. That replaces the meta-argument entirely, but it
changes the interface of `snapDir_take` and `snapRmM_take`. This is the owner's call; I did not attempt it.

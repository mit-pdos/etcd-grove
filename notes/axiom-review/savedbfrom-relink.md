# `snap.Snapshotter.SaveDBFrom.implOk`: a second save of an index whose file was taken

Reviewed 2026-12-28 on `lean` at `3b35ae6ed1b`. **Verdict: false of Go**, checked both ways in
`examples/axiomcx/savedbrelink`.

## The defect

The snapshot directory's invariant, `snapDirBody`, holds the claim on an index's file name while the index is unsaved (in `F`)
or its file is present (in `M`). When the file is taken (`snapDir_take`), the index leaves `M`, stays in the saved set `E`,
and the invariant keeps only `□ Rm i`. The claim is now the taker's. `OpenSnapshotBackend` renames the file onto the
backend's path, and the taker's claim then says that the name is free.

In Go the name really is free, so another `SaveDBFrom` of that index links a new file there. The axiom's precondition asks for
no claim on the name, and its docstring's ghost steps cover a link at an index not saved before, or a kept file, but not this one.

## The program

`Run`: save index 5, `os.Rename` its file onto `db`, save index 5 again, and panic if `os.Stat` finds the index's path.

- Go: it panics (`TestSecondSaveAfterTake`).
- Lean: `saved_again_never_a_file` (`Contradiction.lean`) proves from the axiom that `os.Stat` always returns an error. `#print axioms`:
  Lean's three and `SaveDBFrom.implOk`. The proof opens the sealed `snapHeld` with `import all`, as `OpenSnapshotBackend`'s own proof does;
  no public lemma opens it. It calls `os.Rename` directly, not through `OpenSnapshotBackend`.

## What a repair must do

Returning the claim to the directory after the rename's call is too late: another save can link the name as soon as the rename
takes effect. The claim has to go back in the rename's atomic step.

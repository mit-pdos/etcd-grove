# `snap.Snapshotter.ReleaseSnapDBs.implOk`: a release of a file that was taken and not renamed yet

Reviewed 2026-12-28 on `lean` at `3b35ae6ed1b`. **Verdict: false as stated**, checked both ways in `examples/axiomcx/snaprelheld`.
It is a defect of the axiom: etcd does not run the counterexample's order (below).

## The defect

The axiom asks for `Rm j` of every index `j` below the snapshot's, and its docstring says that no caller holds `Rm i` of a file that is
taken, because the taker's resource is sealed in the token. That is not so. `snapDir_takeQ` makes `□ Rm i` when it takes the file, and
its `Q` lets the taker keep it. The taker can then call `ReleaseSnapDBs` while it holds the file's claim, which still says that the file is there.

## The program

Index 5 is saved. Take its file, release the files below index 6, rename index 5's file onto `db`, and panic if the rename fails.

- Go: it panics (`TestReleaseOfATakenFile`): the release removed the file.
- Lean: `released_taken_file_renamed` (`Contradiction.lean`) proves that the rename returns nil. `#print axioms`: Lean's three and
  `ReleaseSnapDBs.implOk`. The proof opens the sealed `snapHeld` with `import all`, and it calls `os.Rename` directly, not
  `OpenSnapshotBackend`.

## Can etcd release an index between the take and the rename?

No, by reading the pinned server (`a8f0b4b4eb9a`):

- `ReleaseSnapDBs` has one caller, `storage.Release` (`storage/storage.go:81`), which has two: `applySnapshot` (`etcdserver/server.go:1153`),
  with the index of the snapshot it has just opened, and `snapshot` (`server.go:2191`), with the applied index.
- Both run inside `applyAll`, a job of the server's FIFO scheduler (`server.go:785`, `:867`), which runs one job at a time.
- The running server takes and renames a file only in `OpenSnapshotBackend`, called by `applySnapshot` (`server.go:1101`) in the same job,
  and it has returned before line 1153.
- The other caller of `OpenSnapshotBackend`, `RecoverSnapshotBackend`, runs at boot (`bootstrap.go:557`), before the server exists.

`SaveDBFrom` runs on the peer handler's goroutines, so it can overlap both.

## What a repair must do

A held file's removal has to be refuted by a resource: the taker gives the directory something that contradicts `Rm i`, and gets it back
when the rename is durable. The seal of the token cannot do it.

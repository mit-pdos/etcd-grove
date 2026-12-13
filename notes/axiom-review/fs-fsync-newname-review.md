# Review: a file fsync commits its creation (commitCreated), 2026-12-04

Independent review of `bbolt-f1f2/2026-12-04` @ `652096bc82` (the Linux file extension's `Fsync`
also commits the synced file's creation entry, `OsState.commitCreated`, `GooseLang/Ext/Fs/Impl.lean`;
`examples/osfs/semantics/meta_file_fsync.go`). Committed verbatim as the coordinator relayed it, with
headings; the author's responses follow.

**Verdict: SOUND WITH CAVEATS.** No execution found where the model makes a name durable and ext4 on
the stock-ext4 configuration can lose it.

## Chain

`ext4_sync_file` → `ext4_fsync_journal` waits `commit_tid = datasync ? i_datasync_tid : i_sync_tid`;
`__ext4_new_inode` sets both tids to the creating handle's transaction T0 (`ialloc.c:1345`);
`ext4_create` adds the dirent with that same handle (`namei.c:2820-2833`); tids only grow; jbd2
commits/replays in order, so T0 and everything before it are durable; entries the model forces
through `Follows` took effect before the create began, so they are in T0 or earlier.

## Scenarios tried

Rename after create, unlink, truncate, op sharing T0: model same or weaker than ext4.

## Depends on

No read-only fs (fsync returns 0 without commit), one journal for all roots (already assumed by
`DirSync`).

## Proof impact

`TreeFrame.committed` equality → `CommitGrows`; consumers `TreeFrame.trans` and `treeCtx_frame` need
only `CommitGrows`.

## Caveats

1. fdatasync with no data change not measured;
2. wording "only a directory fsync commits…" false of ext4 — reword as model choice;
3. forward hazard if link/linkat/O_TMPFILE modelled as `.create` of an existing inode;
4. raw replay output not committed;
5. build `Tests.lean:711` and `NoIoErr.lean:107` (rely on unfolding).

## Responses (author, 2026-12-04)

1. Measured: `empty-fdatasync` in `fs-newname/` (create, `fdatasync`, nothing written), 5 runs: the
   name (0 bytes) at the sync's own flush and at every later point, 0 violations
   (`fs-newname/results.md`, `raw/runs-2026-12-04-empty-fdatasync.log`).
2. Reworded in `Impl.lean`'s `Fsync` comment and `meta_file_fsync.go`: the model commits no other
   name, a conservative choice; ext4 may commit more.
3. Guard added to `CreatesFile`'s docstring.
4. Raw output committed: `fs-newname/raw/` (the printed replay summaries; images and logs not kept).
5. Rebuilt on the VM with the touched modules, `GooseLang.Ext.Fs.Tests` and `GooseLang.Ext.Fs.NoIoErr`
   included (see the branch's STATUS entry for the result).

# `OsFile.szCrash`: the proof that needs it, a minimal program, and its crash evidence

For the user's review of commit `37a88a324f` ("etcd-dist D6 C-I1", 2026-11-25; on
`int-b2-fix/2026-11-28` @ `3ce80bc0c6`), the change of the trusted file semantics
`GooseLang/Ext/Fs/Impl.lean`: `OsFile.szCrash` and `CrashFile`'s third size clause. A crash leaves a
file at its size at its last sync, or at a size a change since gave it: **an `ftruncate`'s (or
`O_TRUNC`'s) target exactly**, any size from old to new for a `pwrite` or `fallocate`; with a change
in flight, an `ftruncate`'s target. Before it, any size between the smallest and the largest since
the last sync (`data_sizes_since_sync.go`). It removes crash outcomes only: the semantics claims more
of the kernel. Packet asked by coordinator-E (#50, 2026-11-28 17:52Z): (a) the proof that fails
without it, with a minimal Go program; (b) evidence beyond ext4's source. Session S7, 2026-11-28.

## (a) The proof that needs it

**Not the commit's own Lean.** In `37a88a324f` itself nothing proved used the clause (its note:
"no proof constructing a crash broke but the tests' witnesses"); the commit moved a size clause out
of the then-opaque crash premise `BoltCrashWhole` (C-I1, `Proof/go_etcd_io/etcd/server/v3/storage/
backend/CrashInterim.lean`: "a file of `I` at a size it had at a sync, or the target of a `Truncate`
completed or in flight") into the file extension, as the second C-I1 review had asked ("the size part
is a kernel fact that belongs in `CrashFile`"). So the trust did not appear from nothing: before, it
was a premise of the trusted `dbCrash` axiom; now it is the extension's, measured.

**The consumer: bbolt's crash proof**, `Proof/go_etcd_io/bbolt/Crash/` (Upamanyu, 2026-11-25, after
`37a88a324f`: `029d487e15` "whole-page crash sizes from the exact sizes in the ghost state
(`OsMeta.xs`)", `31ea32240e`, `7c588de36e`):

* `bDur_okS` (`Crash/Ok.lean`): every crash image of bbolt's file in a state satisfying the durability
  predicate `BDur` is `bOk`, i.e. `bGood D f` in the idle phase, and `bGood` (`Crash/Good.lean`) has
  `f.size % 4096 = 0`: the next generation's `fileHoldsDef` (`Inv/FileImg.lean`: "the file's size is
  whole pages") that `Open`'s proof uses (`Open/Facts.lean` `openOK_lfOK`'s `hsz`, the mapping's
  facts; `Open/Mode.lean` `open_bDur`'s `hal`).
* The step that needs the rule: `bDur_view_al`, idle case, `bGoodU_bGood h1 (h2 hcs)`, where `hcs :
  s.CrashSize f.size` comes from `crashSeen_crashSize` (`Proof/os/CrashSt.lean`) through
  `crashSeen_xs` (`GooseLang/Ext/Fs/CrashFiles.lean`), which destructs `CrashFile`'s third clause
  (`sz = f.size ∨ sz = f.sizeLo ∨ f.szCrash sz ∨ …isTrunc → sz = c.target`) and `MetaOk.xs` (the fs
  ghost state's `OsMeta.xs` mirrors `szCrash`, `GooseLang/Ext/Fs/Ghost.lean`). `IdleOk`'s `XsAl` says
  the known crash sizes are whole pages (`DB.grow`'s truncate adds its page-aligned target).
* **The goal that fails without it.** In `DB.grow`'s window (`Truncate(32768)` done, `Sync` not yet,
  file synced at `16384`: `sizeLo = 16384`, `sizeHi = 32768`), the old `CrashFile` admits `sz = 20007`.
  The idle case of `bDur_view_al` then needs `20007 % 4096 = 0`: **`bDur_okS` is false over the old
  semantics**, not merely unproved. What holds there is `bDur_okSU` (`bOkU`, `bGoodU`: no whole pages).

**Go-level consequence.** We know of no failure of bbolt itself on an unaligned size: `DB.grow`
compares the target with the file's size and truncates up (`sz <= fileSize` returns early), pages are
written by `pwrite`, and every page a meta names lies below the synced size. The rule is needed by
the proof's invariant (whole pages in `fileHoldsDef`, which `Open`'s and `mmap`'s specs assume), not
by a known panic of bbolt. The alternative to the semantics change is a proof change: weaken
`fileHoldsDef` to allow a partial last page and re-prove `Open`.

## The minimal Go program

`examples/osfs/semantics/data_truncate_grow_whole_pages.go` (indexed in `doc.go`):

```go
f, _ := os.Create(dir + "/db")
f.Truncate(16384); f.Sync()   // size 16384
f.Truncate(16384 + 4096*4)    // DB.grow
f.Sync()                      // crash before this Sync returns; restart:
fi, _ := os.Stat(dir + "/db")
if fi.Size()%4096 != 0 { panic("torn grow") }
```

Over the old semantics the panic is reachable (a crash may leave 20007); over `szCrash` it is not.
The kernel claim itself is `data_truncate_size_exact.go` (16384 synced, truncates to 20007 and 32768:
only those three sizes).

## (b) Evidence

Already recorded before this note: ext4's source (`ext4_setattr` sets `i_disksize` in one journal
handle, `data_truncate_size_exact.go`), and two measurements on the stock-ext4 configuration of 2026-11-25:
`notes/axiom-review/fs-config/trunc-size.sh` (40 power losses during a loop of non-aligned truncates:
every size the synced one or a target, all 8 seen; counts per size not kept) and the fifth C-I1
reviewer's (40 power losses of a mix with appends: in the model's set; its script is not in the tree).

New (this note), on fk-lean1 (Linux `7.0.0-1017-aws`, x86-64; `check.sh` passed: ext4 defaults,
`commit=1`), a dm linear table frozen at random moments (`dmsetup suspend --nolockfs`), each copy
recovered by a kernel mount:

| run | workload | crashes | outcome | raw output (`fs-config/out/`) |
|---|---|---|---|---|
| `trunc-size.sh` | ftruncates of a file synced at 16384 to 8 non-aligned targets (4097 to 40961), no sync | 200 | every size a target: 4097 ×28, 16384 ×21, 18000 ×39, 20007 ×20, 24581 ×18, 28673 ×26, 32768 ×26, 40961 ×22; exit 0 | `trunc-size-2026-11-28.txt` |
| `trunc-grow.sh grow` | `DB.grow`'s shape without its sync: up a page at a time 16384 → 278528, 10 ms apart, back to 16384 | 200 | 0 unaligned, every size a target (16 distinct, 32768 to 278528, 7 to 17 each); exit 0 | `trunc-grow-grow-2026-11-28.txt` |
| `trunc-grow.sh mixed` | appends (delayed allocation), an in-place write, ftruncates down, up, same size (C1) | 200 | every size in `szCrash`'s set, all four truncate targets: 16384 ×43, 18000 ×50, 20007 ×62, 40961 ×45; none in (22384, 40961) or past 45961 (the old rule allowed any size in [16384, 45961]); no append's size seen (writeback did not run within the 10 ms before the next truncate); exit 0 | `trunc-grow-mixed-2026-11-28.txt` |
| `trunc-grow.sh bolt` | bbolt itself (fork pin), commits of 3000-byte values, `DB.grow` with its `fsync` | 100 | 0 unaligned, 0 open or read failures; sizes 2 MiB ×2, 4 MiB ×6, 8 MiB ×9, 16 MiB ×20, 33566720 ×63 | `trunc-grow-bolt-2026-11-28.txt` |

What the runs can and cannot show: a freeze catches the device between journal commits (`commit=1`),
so a size outside the set would show as a recovered size no change gave; none appeared in 700
crashes (800 with the first mixed run). Over the old rule every one of these outcomes was already allowed: **the old semantics was
not wrong, only weaker** (the joint review's finding, below). `bolt` rarely hits `DB.grow`'s window
(its `fsync` follows the truncate at once); it confirms the real program's sizes, and `grow` covers
the window by leaving the sync out (a first `grow` run, which fsynced at 16384 after each loop, saw only
16384 in 150 crashes, since each fsync committed the journal at that size; it was replaced).

Scripts: `notes/axiom-review/fs-config/trunc-size.sh` (unchanged), `trunc-grow.sh` (new; modes `grow`,
`mixed` and `bolt`), workload `examples/osfs/semantics/truncgrow/` (built statically, `CGO_ENABLED=0`, Go
1.27.1, bbolt the examples module's fork pin).

## The joint review's conditions (#50, 18:04Z; `int2-joint-review/2026-11-28`, section C)

The independent joint review found that `szCrash` excludes no size reachable on the stock-ext4 configuration, and that only
bbolt's crash proof needs it (`XsAl`: whole-page sizes between `DB.grow`'s `Truncate` and its
`Sync`), which (a) above confirms. Its conditions:

* **(C1) a mixed-workload measurement, committed with its raw output and cited from the example**:
  `trunc-grow.sh mixed` (above), raw output `fs-config/out/trunc-grow-mixed-2026-11-28.txt`, cited
  from `data_truncate_size_exact.go`.Done: 200 crashes, all in the set. Limit: no
  append's intermediate size was caught (the pwrite half of the rule is `data_sizes_since_sync.go`'s,
  measured there); what the run shows is that truncates amid delayed-allocation appends and an
  in-place write still land exactly. (A first run of 200 had the same shape, 52/33/58/57, but exited 1
  on a script bug that flagged mixed's unaligned targets; fixed and rerun, its output not kept.)
* **(C2) `trunc-size.sh`'s raw output saved**: done, `fs-config/out/trunc-size-2026-11-28.txt` (the
  2026-11-28 run of 200; the 2026-11-25 run of 40 kept only its summary in the example).
* **(C3) the rule pinned to C**: done in `data_truncate_size_exact.go` ("Configuration"): claimed for
  the stock-ext4 configuration only, not with `fast_commit`, `inline_data`, `data=journal` or `nodelalloc` (none measured). The
  trusted text in `Impl.lean` already scopes every rule to the stock-ext4 configuration (its header); a sentence naming these
  four in `OsFile.szCrash`'s docstring is left to the semantics' owner (this note is read-only on Lean).

Configuration caveat: the runs used fk-lean1's AWS kernel (`7.0.0-1017-aws`); the stock-ext4 configuration's table named
`7.0.0-38-generic` (since 2026-11-29, S7e: the stock-ext4 configuration's kernel row reads "any 7.0.* build, as `check.sh`
checks" and names both builds measured, `fs-config/README.md`). `check.sh` accepts any `7.0.*` (and passed: ext4 defaults, 4 KiB blocks,
`data=ordered`, `delalloc`). This machine (`systemd-nspawn`, no loop devices) cannot run them.

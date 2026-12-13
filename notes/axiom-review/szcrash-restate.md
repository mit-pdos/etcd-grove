# `OsFile.crashSizes`: the restatement of `sizeLo`/`sizeHi` + `szCrash` (2026-11-28)

Request: Upamanyu via coordinator-E (`/shared/tmp/coord-03/szcrash-ask.md`): replace `sizeLo`,
`sizeHi` and `szCrash` by one field, the set of sizes a crash may leave the file at. Branch
`fs-szcrash-evidence/2026-11-28` (based on `feaf2f0790`). Rides with `row3-integ`.

**Status: full build passes, TCB baseline unchanged; (3) reviewed (S7r: sound, with concerns; S7e section).**

## (1) The trusted text, before and after

The exact diff is `git diff feaf2f0790 -- GooseLang/Ext/Fs/Impl.lean` on this branch (170 lines),
over `OsFile` (field and docstring), `ofDisk`, `land`, `synced`, `CrashFile` and the header
paragraphs (the crash rule and writeback's zeroing). In short:

- `OsFile`: `sizeLo : Nat`, `sizeHi : Nat`, `szCrash : Nat → Prop := fun _ => True` become
  `crashSizes : Nat → Prop` (a set as its predicate: there is no Mathlib, so no `Set`). The docstring
  keeps the stock-ext4 pinning and the 700-crash evidence citation.
- `ofDisk img sz`: `crashSizes := fun s => s = sz` (`{sz}`).
- `synced`: `crashSizes := fun s => s = f.size` (`{f.size}`).
- `land c e sz`: `crashSizes := fun s => f.crashSizes s ∨ (if c.kind.isTrunc then s = sz else
  min f.size sz ≤ s ∧ s ≤ max f.size sz)` (the old `szCrash` rule, unchanged).
- `CrashFile`'s size clause, before:
  ```lean
  (f.sizeLo ≤ sz ∨ ∃ t c, inflight t = c ∧ c.ino = i ∧ c.target ≤ sz) ∧
  (sz ≤ f.sizeHi ∨ ∃ t c, inflight t = c ∧ c.ino = i ∧ sz ≤ c.target) ∧
  (sz = f.size ∨ sz = f.sizeLo ∨ f.szCrash sz ∨
     ∃ t c, inflight t = c ∧ c.ino = i ∧ (c.kind.isTrunc → sz = c.target))
  ```
  after:
  ```lean
  f.crashSizes sz ∨
    ∃ t c, inflight t = c ∧ c.ino = i ∧
      (if c.kind.isTrunc then sz = c.target
       else ∃ s, f.crashSizes s ∧ min s c.target ≤ sz ∧ sz ≤ max s c.target)
  ```
  `sz ≤ maxBytes` kept.
- Zeroing clause: `f.sizeLo ≤ b ∧ img b = 0` becomes `(∃ s, f.crashSizes s ∧ s ≤ b) ∧ img b = 0`.
- Ghost (untrusted): `OsWf.sizes` is `f.crashSizes f.size ∧ ∀ s, f.crashSizes s → s ≤ maxBytes`;
  `MetaOk.lo`/`hi` are `∀ s, f.crashSizes s → m.lo ≤ s` / `→ s ≤ m.hi` (two fields, the request's
  conjunction split, to keep the field names); `OsFile.CrashSz f s := f.crashSizes s`.

### Which TopLevel statements read the changed text, and what the vocabulary diff covered

Every statement whose spec module imports `GooseLang/Ext/Fs/Impl.lean` (`etc/importers.py`): 45 of them
(36 spec modules), so all of them rest on `OsFile`/`ofDisk`/`land`/`synced`/`CrashFile` through the
semantics. The vocabulary diff (`etc/theorem-tcb.py` on `feaf2f0790` and on this branch, compared by
`/shared/tmp/int-2/delta/cmp.py`'s method; output `/shared/tmp/s7d/`) **does not see that change for
any of them**: theorem-tcb writes out the statement's premises and this repository's axioms, not the
Fs extension's trusted semantics (`Impl.lean` is base). The six TCBs that name `OsFile` or
`CrashFile` (`crash_robust` of walfs and of crashlog, `dirswap_crash_robust`,
`k8s_robust_single_process`, `etcd_kv_safe_nocrash`, `putget_safe`) name them as types without their
definitions. So, for **all 45**, the change to the trusted text is the before/after of (1), given by
hand there; the diff covers only what lies outside `Impl.lean`:

- **Covered** (41, both trees, by `--file` for the two `crash_robust`): unchanged but for one
  docstring, `XsAl` (`bbolt/Crash/Dur.lean`, "mirrors `OsFile.szCrash`" → "`OsFile.crashSizes`"), in
  `putget_safe`, `etcd_kv_safe_nocrash`, `k8s_robust_single_process`. `crash_robust` (walfs,
  crashlog): TCBs identical. `BoltCrashWhole` (`CrashPremise.lean` (renamed 2026-12-05: `CrashAssumption.lean`), changed, (2)) is in none of the 41
  TCBs.
- **Not covered** (theorem-tcb finds no theorem: statements without a proof yet): `etcd_robust`,
  `etcd_robust_nocrash` (`etcd/dist`), `putgetK_safe` (`etcd/dist/putgetk`), `hraft_robust`
  (Dsverify `hraftnet`). The first three import `CrashPremise.lean` (renamed 2026-12-05: `CrashAssumption.lean`) and `bbolt/Crash/Dur.lean`; what
  they can see changed is (1)'s trusted text, `BoltCrashWhole`'s premise and `XsAl`'s docstring
  ((2)'s list), nothing else (`git diff feaf2f0790` touches no other definition outside the
  extension that a statement names). `hraft_robust` reaches `Impl.lean` only (net programs, no file).

## (2) Equivalence

Checked in a standalone Lean model, `szcrash-restate/Equiv.lean` (no imports; checked with `lean
Equiv.lean`, toolchain v4.34.1, `028d22b21f`). It drives the old record (`size`, `sizeLo`,
`sizeHi`, `szCrash`) and the new one (`size`, `crashSizes`) by the same `ofDisk`/`synced`/`land`
and proves, on every pair reached from a boot:

- **Landed changes, none in flight** (`adm_iff`): the old clause admits exactly `crashSizes`. The
  invariant: `sizeLo`, `sizeHi`, `size` are all in `szCrash`, and `szCrash ⊆ [sizeLo, sizeHi]`; so
  the old range bounds and the old `sz = size ∨ sz = sizeLo` disjuncts add nothing to `szCrash`, and
  `szCrash` is `crashSizes` by construction (same rules).
- **Zeroing** (`zero_iff`): `sizeLo ≤ b ↔ ∃ s ∈ crashSizes, s ≤ b`, since `sizeLo` is the least
  crash size.
- **One change in flight** (`admI_iff`): equal, for both kinds. For a `pwrite`/`fallocate` with
  target `tg`, the old clause admits `[min(sizeLo, tg), max(sizeHi, tg)]`; the new admits the union
  over crash sizes `s` of `[min(s,tg), max(s,tg)]`, intervals all containing `tg`, so an interval,
  from `min(sizeLo, tg)` to `max(sizeHi, tg)`: the same. A crash-size set with holes (after a
  truncate) does not leave holes in it. For an `ftruncate`: a crash size or exactly `tg`, both.
- **Where the in-flight form differs: only with two changes in flight on one file**, which the
  semantics never reaches (a change's first step is stuck while another is in flight on the file;
  the ghost's `OsWf.infl_one`). There the old clause could take its lower bound from one change, its
  upper from another and its third disjunct from a third: e.g. sizes all 50, a truncate to 0 and a
  `pwrite` to 100 in flight: old admits all of `[0, 100]`, new admits `0` and `[50, 100]`. So the new
  form is **tighter there and nowhere looser**: `admI2_tighter` (two changes in flight, any kinds and
  targets: every size the new clause admits the old one admits) and `admI2_strict` (that example:
  size 25 admitted by the old clause only).
- **The truncate rule** is not new in this restatement (it came with `szCrash`, `37a88a324f`); against
  the rule before it (any size in `[sizeLo, sizeHi]`), a landed or in-flight `ftruncate` no longer
  admits the sizes strictly between its old size and its target. Example and evidence:
  `examples/osfs/semantics/data_truncate_size_exact.go` (measured, the stock-ext4 configuration; 700 crashes,
  `notes/axiom-review/fs-szcrash-evidence.md`).

Statement-vocabulary changes outside the extension (to report in the vocab diff):
- `Spec/go_etcd_io/bbolt/CrashPremise.lean` (renamed 2026-12-05: `Spec/go_etcd_io/bbolt/CrashAssumption.lean`), `BoltCrashWhole`'s premise
  `f.sizeLo = f.size → f.sizeHi = f.size →` becomes `(∀ s, f.crashSizes s → s = f.size) →`:
  equivalent on reachable states (both say no size other than the current one since the sync).
- `Tests.durFile` (the witness of `boltCrashWhole_exists`, `p1_crash_exists`) takes the file's size
  instead of `sizeLo` (both crash sizes; a theorem's witness, not a statement).
- `P1Sat.p1_untouched`: `4096*j+80 ≤ f.sizeLo` becomes `∀ s, f.crashSizes s → 4096*j+80 ≤ s`.

## (3) Fresh review

Done by S7r (fresh), 2026-11-29: `/shared/tmp/s7r/review.md`. What came of it: "S7e" below.

### Evidence added 2026-11-29 (S7e; fk-lean2, Linux `7.0.0-1017-aws`, `check.sh` passed, `commit=1`)

`notes/axiom-review/fs-config/trunc-grow.sh`, new modes (workload `examples/osfs/semantics/truncgrow`),
raw output `fs-config/out/trunc-grow-<mode>-2026-11-29.txt`. **Every recovered size is in the model's
set; no counterexample.**

| mode | workload | crashes | sizes seen | model's set |
|---|---|---|---|---|
| `szcx` | S7r's (append, truncate up while the size lags, truncates down, write past the end, `fdatasync`) | 200 | 16384 ×200 | `[16384, 30100] ∪ {40961}` |
| `pwinfl` | a 32 MiB `pwrite` at 16384, `syncfs` every 2 ms forcing writeback while it runs | 150 | 16384 ×20, 4194304 ×3, 6291456 ×6, 8388608 ×55, 10485760 ×54, 12582912 ×11, 16777216 ×1 | `[16384, 33570816]` |
| `trinfl` | a synced 32 MiB+1234 file truncated to 20007 (frees 8193 blocks), back up, rewritten in place, `fdatasync` | 150 | 33555666 ×150 | `{33555666, 20007}` |

Limits: `szcx` and `trinfl` caught only the synced size (their unsynced windows are short against
`commit=1`), so they show no excluded size appears, not that the other allowed ones do; `pwinfl` caught
six intermediate sizes, all page-aligned stops of writeback within the write. A freeze cannot tell
whether a call was in flight.

## S7e (2026-11-29): the review's concerns

**Verdict (S7r): SOUND, with concerns** of precision and documentation, not soundness; on reachable
states the restatement admits exactly what the old rule did (`Equiv.lean`).

- **C1 (precision): the in-flight rule takes any crash size as the lower end**, not the current size:
  after `Truncate(16384); Sync(); Truncate(40960)` and an in-place `pwrite` in flight, the model allows
  `[16384, 40960]`, ext4 only 16384 or 40960. Inherited from the old rule (`admI_iff`); no client needs
  better. **Not done: a proposal for the user**: with a change `c` in flight, admit a crash size of
  `(f.land c c.hi c.target)` ("as if the change in flight had landed whole"), tighter and sound by the
  review's invariant `[i_disksize, i_size] ⊆ crashSizes`. Recorded in `data_inflight_pwrite_size.go`'s
  note.
- **C2 (examples): done.** New `examples/osfs/semantics/data_inflight_pwrite_size.go` (a crash size to
  the target, `CrashFile`'s non-`isTrunc` in-flight branch) and `data_inflight_truncate_size.go` (an
  `ftruncate` in flight, crash before it lands: a crash size or the target exactly), each with decision,
  Lean names, outcomes, evidence (kernel source and the runs above); `data_sizes_since_sync.go`'s
  headline and its `doc.go` row now state the whole rule (synced size, truncate targets, pwrite and
  fallocate ranges); `doc.go` rows for the two new files.
- **C3 (kernel of the evidence): done.** `fs-config/README.md`'s the stock-ext4 configuration kernel row read `7.0.0-38-generic`;
  it now reads "Linux 7.0, any 7.0.* build, as `check.sh` checks" and names both builds measured
  (`7.0.0-38-generic`, `7.0.0-1017-aws`); `fs-szcrash-evidence.md`'s caveat points to it. The examples
  citing the 2026-11-28/29 runs already name `7.0.0-1017-aws`.

## Handoff (S7b, 2026-11-28, stopped at the context limit)

**Ported (edited, not yet compiled):** `Impl.lean` (all of the above), `Ghost.lean` (`OsWf.sizes`,
`CrashSz`, `crashSz_*`, new `OsFile.sizes_land`/`sizes_synced`/`sizes_ofDisk`, `MetaOk.lo/hi`,
`metaOk_ofDisk`, `osInit_wf_coh`), `Bridge.lean` (`crash_byte`, `crash_keeps`, `crash_size` restated),
`Write.lean` (`metaOk_announce`'s `hsz`/`hsc`, the landing's lo/hi goals, `hfin`), `Facts.lean`
(`osWf_setFile*`), `CrashFiles.lean` (`crashSeen_crashed`, `crashSeen_xs`, statement kept),
`Truncate.lean`, `Falloc.lean`, `Specs.lean`, `Tests.lean` (`crashFile_of`, `wr_facts`, `fXY_facts`,
`CacheCand`, `sectorWhole_*`, `durFile`); outside: `Proof/os/FsyncMask.lean`, bbolt
`Crash/View.lean` (`crashCands_cand`), `Crash/Dur.lean` (doc), `osfs/bboltfs/CrashOk.lean`
(`kc_cand`), `P1Sat.lean`, `Spec/.../CrashPremise.lean`, `Spec/os/WriteLong.lean` (doc). Go
examples updated: `data_sizes_since_sync.go`, `data_truncate_size_exact.go`,
`data_writeback_tail_zeros.go`, `data_resize_chunks.go`, `data_truncate_grow_whole_pages.go`,
`data_maxbytes.go`, `truncgrow/main.go`, `doc.go` (comments only; not gofmt-checked: no `go` here).

**Left:** (a) the build result below, and fix what fails (other `MetaOk`/`OsWf.sizes` constructions
in the Fs extension proved by `omega` over `sizeLo`/`sizeHi` may surface: Open/Falloc/TruncateBig);
(b) run `Equiv.lean`; (c) full build, `etc/tcb-report.py --check` (axiom count should be unchanged),
the TopLevelRobustness vocab diff vs lean (`/shared/tmp/int-2/delta/`); `bDur_okS` should go through
unchanged; (d) the fresh review (3).

**Build state:** first build (all `GooseLang.Ext.Fs.*` modules, commit `c634704fcd`) running on
fk-lean2, host worktree `/home/ubuntu/eg/wt/fs-szcrash-evidence/2026-11-28` (client log
`/shared/tmp/s7b-build1.log`). Result: see below.

**Build 1 result (fk-lean2, `c634704fcd`, 23:15): failed, 29 errors, unfixed.** Only two modules
were reached (the rest wait on `Ghost`): `Impl.lean` compiled clean.
- `Ghost.lean` 325, 337, 344, 352: the new `OsFile.sizes_land` (325: `omega` in the `split`) and the
  `crashSz_land_same`/`crashSz_land_trunc` proofs (337, 344: type mismatch, `CrashSz` now a def over
  `crashSizes`, unfold it first; 352: `left` on an un-unfolded goal).
- `Tests.lean` (does **not** import `Ghost`: move `sizes_land`/`sizes_synced`/`sizes_ofDisk` to
  `Impl.lean`'s neighbourhood or a module both import): 240-243 (`fMix`'s crash size: unfold to `Or`
  first), 280-285 and 382 (other destructurings of `CrashFile`'s old three-part size clause not
  yet ported), 309 (`fApp`'s `split <;> omega`), 324 (anonymous constructor on the new clause),
  426/438/451 (the missing lemmas), 674/680/694/785 (more old-clause uses: `omega` over the removed
  bounds, a projection of `crashSizes`).
Client log `/shared/tmp/s7b-build1.log`.

## Handoff (S7c, 2026-11-28, stopped at the context limit)

**Done:**
- The 29 errors of build 1 fixed (`5d1f3224c1`): `sizes_land`/`sizes_synced`/`sizes_ofDisk` moved to a
  new module `GooseLang/Ext/Fs/CrashSizes.lean` (imports `Impl`; `Ghost` and `Tests` import it);
  `OsFile.crashSz_land_same` takes `hf : f.crashSizes f.size` (an untrusted lemma of `Ghost`; its two
  callers, `Truncate.lean` and `Write.lean`, pass `hszs.1`); `Tests.lean`'s old three-part size clauses
  ported (`crash_mix`, `crash_after_sync`, new `fApp_crashSizes`, `crash_wb_tail_zero`,
  `crash_trunc_size_exact`, `CacheCand`'s `.2.2` uses). **Build 2** (fk-lean2, every
  `GooseLang.Ext.Fs.*` module): **passes**, Open/Falloc/TruncateBig included, no further breakage.
- `Equiv.lean` checks (`lean Equiv.lean`, toolchain v4.34.1; no imports) (`028d22b21f`): `adm_iff`
  (landed: the set equals the old fields' set), `admI_iff` (one change in flight: equal, truncate and
  not), `zero_iff`, and new `admI2_tighter` (two in flight: new ⊆ old) and `admI2_strict` (strict:
  file at 50, `ftruncate(0)` and a `pwrite` to 100 in flight, size 25 old-only). `Inv` renamed `Rel`
  (clash with core's `Inv`).

**Build 3** (fk-lean2, `028d22b21f`, the importers mentioning the changed names plus every `Proof`/`Spec`
file mentioning `crashSizes`/`CrashFile`/`CrashPremise`): **failed, 1 error, unfixed**:
`Proof/go_etcd_io/etcd/server/v3/storage/wal/CrashTakeSeg.lean:168:29`: `Nat.le_trans hok.lo …`, where
`MetaOk.lo` is now `∀ s, f.crashSizes s → ti.meta.lo ≤ s`: apply it to the size in question (likely
`hok.lo _ h` with `h` a crash-size membership). Modules downstream of it were not reached. Log
`/shared/tmp/s7c-build3.log` (build 2: `/shared/tmp/s7c-build2.log`).

**Left:** (a) fix `CrashTakeSeg.lean:168` and rebuild build 3's targets (command in the log's first
lines; `bDur_okS` not yet reached/confirmed); (b) full build on fk-lean2, `etc/tcb-report.py --check`,
the TopLevelRobustness vocab diff vs lean (`/shared/tmp/int-2/delta/`); (c) `gofmt -l` on the edited Go
examples (list in S7b's handoff); (d) sections (1) and (2) final text (add `admI2_tighter`/`admI2_strict`
to (2)); (e) the fresh review (3).

## Handoff (S7d, 2026-11-29)

**Done:** `CrashTakeSeg.lean:168` fixed (`da4a974d42`: `hl` is now `∃ s, f.crashSizes s ∧ s ≤ b`, so
`hok.lo s hs`). The importers of `Impl.lean` are essentially the whole build (3418 leaves), so step 1's
rebuild was the full build: **full build passes** (fk-lean2, every default target, 31211 jobs, 0 errors,
log `/shared/tmp/s7d-build4.log`). `bDur_okS` goes through unchanged (`Crash/Ok.lean` untouched;
`Crash/Dur.lean` changed in one docstring only). `etc/tcb-report.py --check`: **matches the baseline**
(364 axioms, 0 sorries, 90 opaques). `etc/gen-raft-tla.py --check` and `etc/copy-part.py --check`
(with the pinned Perennial): pass (0 differ). `gofmt -l` on the edited Go examples
(`examples/osfs/semantics/*`, `truncgrow/main.go`): clean. Vocabulary diff and its coverage: (1),
"Which TopLevel statements read the changed text". Sections (1), (2) final.

**Left:** (3) the fresh review; the post to Upamanyu is drafted in `/shared/tmp/s7/post.md` (not posted).

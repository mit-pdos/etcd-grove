# K-1: the backend keeps `KeepB`/`KeepBc` (design survey, 2026-12-03, agent K-1 of etcd-grove-03)

Read-only survey; no Lean edited, nothing built. Paths are under `/shared/etcd-grove-p4/` unless noted; `crash/` is
`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/`, `bk/` is
`Proof/go_etcd_io/etcd/server/v3/storage/backend/`, `es/` is `Proof/go_etcd_io/etcd/server/v3/etcdserver/`.
Nothing named `Kb`/`Kbc`/T10 is defined on `lean` (its `notes/STATUS.md` has no T10 entry) or in this worktree: the
only "definitions" are the binders and the slot's parameters (`es/SrvKeep.lean:219-253`, docstring: "T10's: fixed
definitions in the specs, never binders").

## 1. What each consumer needs

The keeps enter through `memberKbOf id KeepB L k = memberRestartFacts ∗ dbCrashKeep k.γb k.i0 k.Dl k.Dn ∗ KeepB L k`
and `memberKbcOf id KeepBc L k = memberRestartFacts ∗ KeepBc L k` (`crash/MemberKeepSlot.lean:42-52`), which are the
slot's `Kb`/`Kbc` (`srvKeepAt`: `.first n s true` holds `Kb k`, `.restart true true` `Kb k`, `.restart true false`
and `.stopped` `Kbc k`; `es/SrvKeep.lean:229-253`).

| consumer | phase | needs from the keep |
|---|---|---|
| `hNS` = `NewServer.crashAware_dist.law … (memberKbOf KeepB) (memberKbcOf KeepBc)` (`Spec/.../dist/NewServerDistCanonical.lean:582-600`) | `.first … true`, `.restart true true` on success; any phase on error | PRODUCED by the callee: `KeepB L k` must be what the backend's crash-mode open (and `OpenSnapshotBackend`) leaves while the backend keeps committing; `KeepBc L k` what an error path's `be.Close()` leaves (`.restart true false`). Docstring 578-581: at `Kb = False` the law is false. |
| P6 running case, `memberGen_crash_law_holds` (`crash/MemberCrash.lean:986-992`) | `.restart true true` via `memberKeepR` (748-753) | `hB1 : memberImage.law cfg id KeepB` (828-842) and `hB1n : memberDbNamed.law KeepB` (851-858); `dbCrash` on the `dbCrashKeep` held in `memberKeepR` itself. |
| P6 stopped case, `memberGenS_crash_law_holds` (`crash/MemberBoot.lean:218-268`) | `.restart true false`, `.stopped` via `memberKeepRc` (131-135) | `hBc : bkImage.memberBackend.law cfg id KeepBc` (`crash/BackendImage.lean:273-290`): from `KeepBc L k ∗ crashed ∗ crashRest … [] false V'`: the inode `i0` that `db` names after the crash, taken out of the crash rest, then (given `memberDurOut`, snap-dir path/call shares, the claim on `db`) `memberImageRowsR k dd σ i A D m` = `bkImg k.γ k.ρo i A D m ∗ fileHolds (backendPathOf dd) D ∗ ∃ c, snapRowB2 … ∗ monoNatAuthOwn k.γm 1 c` (124-127). |
| B4 `memberFirstCrash.law` (`crash/MemberCrash.lean:808-821`) | `.first n s e`, `.restart false _` via `memberKeepFOf` | Through `memberKeepFOf`, B4 sees `Kb k` in `.first n s true` (backend opened, raft not yet durable). Its post is `memberFirst ∨ memberRestart`; from a `.first … true` slot it must discard or reuse `KeepB L k` (e.g. the backend file as T3's leftover). So `KeepB` must not be needed for B4's post, only droppable. No law of KeepB is in B4's text. |
| `memberKeepR`/`Rc` pure rows (P3-2) | restart | `srvKNOk … k ∧ kvCongr k.ρo.rd.kv C.γk`: from the slot's key (`memberKrOk`), not from the keeps. |
| `memberStop.law` (`crash/MemberBoot.lean:186-196`) | open → stopped at `DB.Close` | not used by A (route (c), no stop law); would need `KeepB ⇒ KeepBc` across bbolt's crash-mode `DB.Close` (`<<dbCrashKeep γ i0 Dl Dn>> db.Close() <<fileHoldsMDur i0 Dn>>`). |

So non-vacuity needs ONE pair (`KeepB`, `KeepBc`) at which all of `hNS`, `hB1`/`hB1n` (or their replacement) and
`hBc` are provable. `hNS` forces honesty (the keep is what the code produces); the crash laws force strength.

## 2. Candidates that exist

- **The backend's crash mode** (`bk/InvBackend.lean:1896-1945`): `BMode.crash i0 KB` with `cmtInvK γ P W Pk i0 KB`,
  whose body holds `∃ Dc Dl, dbCrashKeep γ.db i0 Dl Dc ∗ KB Dl Dc ∗ …`, or after a stop
  `bStopped γ ∗ ((∃ Dl Dn, dbCrashKeep … ∗ KB Dl Dn) ∨ (recTok γ ∗ ∃ Dl Dn, KB Dl Dn))` (1926-1936); `KB` is the
  client's payload, timeless, moved by `kbStepK` (1912). The open: `bbolt.kvGlue_OpenC` (`bk/newBackend.lean:397-413`)
  puts the record and `KB D D` in the handoff `recInv γ i0 D KB gh` (`bk/NewAlloc.lean:552-553`), from which the
  commit invariant is built (559ff). `newBackend.wp_core` (148) takes the mode.
- **The payload** `bkPayload γ ρ Dl Dn = □ bkImgAny γ ρ Dl ∗ □ bkImgAny γ ρ Dn` (`crash/BackendImage.lean:86-87`)
  and its client laws `kbStep.law`/`kbSync.law` (100-108; proposed, the server's proof via mvcc's
  `mvccImage_commit.law` + the batch lock's image row: not proved).
- **The record's laws** (`bk/CrashLaws.lean`): `dbCrashKeep` (65), `_take`/`_putSame`/`_putStep`/`_new`/`_close`
  (84-155), `dbCrash` (170: the record + crash rest under `BoltCrashWhole` give `fileHoldsM i0 D'`),
  `fileHoldsMDurC_crash` (205). The premise `bbolt.BoltCrashDb` (`Spec/go_etcd_io/bbolt/CrashPremise.lean:123`) is
  in `etcdCQ` (P6's `hA1`), non-vacuous (`boltCrashWhole_exists`, CrashLaws 52).
- **The closed file**: `fileHoldsMDur i D` (`Spec/go_etcd_io/bbolt/ApiCrash.lean:226`), crash law
  `fileHoldsMDur_crash` (`bk/FileDur.lean:229`, needs `Named V'.now i`), the name's crash promise `nameCrash h j b P`
  (`FileDur.lean:110`) with `nameCrash_crash` (208), `durNamed` (161).
- **The image rows**: `bkImg`/`bkImgAny`/`bkTermRow` (BackendImage 60-82), `crashImage_ofR` (185) from
  `memberImageRowsR` to `srvCrashImageAt`.
- **The snapshot counter**: `srvSnapKeepK` holds only `monoNatLbOwn k.γm` (`es/SrvKeep.lean:150-152`); the
  authority `monoNatAuthOwn k.γm 1 c` that `memberImageRowsR` needs is in neither the slot nor `memberKeepR`: the
  only place left for it is `KeepB`/`KeepBc` (memberBackend.law's docstring, BackendImage 265-268, says so).
- `memberKeepRc`'s intended instance (lead's decision 2026-11-26, `crash/MemberBoot.lean:120-129`):
  `fileHoldsMDur k.i0 k.Dn` + `bkPayload`'s `□ bkImgAny` of `k.Dn` + the name's crash promise.
- Not candidates: `examples/mvccfull/Writer.lean:193` `bkKeep` (another example's), `srvKeepRow`/`srvDurKeep`
  (raft's and the WAL's, already in the slot beside the keeps).

## 3. Proposal

**Fix first: the open record cannot be in the slot.** `memberKbOf` (and `memberKeepR`) own `dbCrashKeep k.γb k.i0
k.Dl k.Dn` exclusively, at the witness's fixed `Dl`/`Dn` (`SrvKN` fields, `es/SrvKeep.lean:129-130`); the running
backend's `cmtInvK` owns the same record and moves `Dl`/`Dn` at every commit. Both cannot hold it: `hNS` at today's
`memberKbOf` is provable only if every commit reopens `srvKeepInv` to re-pick the witness (no such design) or the
backend runs in `plain` mode (then the crash has no record). So, as `BackendImage.lean:22-25` and
`MemberBoot.lean:128-129` already plan: drop `dbCrashKeep` from `memberKbOf` and `memberKeepR`; `memberKeepRc`
becomes `memberKeepR` at `KeepBc`; the record lives in `KeepB` through the backend's invariant.

Sketch (a defs module `crash/BackendKeep.lean`, imported by `MemberKeepSlot.lean`; or `es/` beside `SrvKeep.lean`
if the etcdserver's `NewServer` proof must name it, which `hNS` does: prefer `es/SrvBackendKeep.lean`):

```lean
/-- the client payload the server runs the backend with (crash mode's `KB`) -/
def srvKB (k : SrvKN GF) (Dl Dn : Data) : IProp GF :=
  bkPayload k.γ k.ρo Dl Dn ∗ ∃ c, ⌜c ≤ bkFloor Dn + 1⌝ ∗ monoNatAuthOwn k.γm 1 c   -- counter auth rides with Dn
/-- open backend keep: the commit invariant (crash-aware form) and the durable name of `db` -/
def KeepB (L : GooseLocalGS GF) (k : SrvKN GF) : IProp GF :=
  ∃ (γ : BNames) P W Pk γt, ⌜γ.db = k.γb⌝ ∗ cmtInvKc γ P W Pk k.i0 (srvKB k) γt L ∗ token γt ∗
    nameCrash (namesH k) k.J go!"db" (durNamed k.i0)
/-- closed backend keep: the durable file, its image, the counter, the name -/
def KeepBc (L : GooseLocalGS GF) (k : SrvKN GF) : IProp GF :=
  onFs (fileHoldsMDur k.i0 k.Dn) ∗ srvKB k k.Dn k.Dn ∗ nameCrash (namesH k) k.J go!"db" (durNamed k.i0)
```

(`cmtInvKc`: `cmtInvK` with a crash disjunct `∨ token γt`, as `srvKeepInv` has (`es/SrvKeep.lean:276-279`), so the
crash handler can take the record out with `crashed` and close with the token: today's `cmtInvK` is a plain `inv`
whose second disjunct needs `bStopped`, which a crash does not give. `nameCrash`'s exact `NamesH` argument to be
read off `FileDur.lean:110`; `bkFloor` the backend data's consistent index, whatever `memberImageRowsR`'s
`c ≤ …` row and `snapRowB2` want.)

| obligation | from | status / estimate |
|---|---|---|
| `hBc` at `KeepBc` | `nameCrash_crash` (the `db` entry, `Named`), `fileHoldsMDur_crash`, `bkImgAny` of `k.Dn` for `bkImg`, the counter; the snap-dir row `snapRowB2` from `srvSnapKeepK` + counter | open, all pieces proved; ~200-300 lines |
| P6 running case at `KeepB` | **rebase onto `memberBackend.law` at `KeepB`** (as the stopped case already is, MemberBoot 246-268), dropping `hB1`/`hB1n`/`dbCrash`-in-`memberKeepR`; `hB(open)`: open `cmtInvKc` with `crashed`, `dbCrash` under `hA1`, payload's `□ bkImgAny` of the surviving data | open; restatement of `memberGenS_crash_law_holds`'s hyps (internal) ~100 lines; the law's proof ~300-400 |
| `cmtInvKc` (crash disjunct on the commit invariant) | `bk/InvBackend.lean` and every `cmtInvK` open (`notCrashed` refutes the token side) | open; a backend-internal change, unsized (every commit/stop proof opens `cmtInvK`): 300-800 lines; risk: does `newBackend`'s spec have `notCrashed` in scope? |
| `kbStep.law`/`kbSync.law` at `srvKB` (the payload moves with commits) | mvcc's `mvccImage_commit.law` (proposed), the batch lock's image row; the counter auth must move only when `Dn`'s index moves | open, the hardest: T10's main proof; unsized (>1k) |
| `hNS` at the new `memberKbOf`/`memberKbcOf` | the crash-aware `NewServer` proof (A), with the backend opened in `BMode.crash k.i0 (srvKB k)` and the name's promise from `OpenSnapshotBackend`'s `renamedDur` | open (task A, 2.5-4.5k lines, B4 §4); `KeepBc` on the error path: `backend.Close` at crash mode |
| B4 at `.first … true` | drop `Kb k` (or keep the file as T3's leftover) | no new law: affine drop |

## 4. Soundness / vacuity signs

1. **(alarming) P6's running case rests on a law false in real runs.** `memberGenS_crash_law_holds` takes
   `hB1 : memberImage.law cfg id KeepB`, whose post includes `memberImageB σ i ∧ memberImageBoot k.γ i`
   (`crash/MemberCrash.lean:842`), each documented **"False in some runs as stated"** (B2: crash between `SaveSnap`
   and the rename onto `db`, 801-804; B3: `i = 0` after the first `Save`, 806-809), "replaced by T4's restatement"
   (ledger 2026-11-25). Both windows are in `.restart true true` or `.first … true`, where an honest `KeepB` holds; so
   no `KeepB` that `hNS` can produce satisfies `hB1`, and A (`∀ KeepB KeepBc, hcrash → hNS → …`,
   `crash/EtcdBootCOff.lean:61-70`) is vacuous until the running case moves to `memberBackend.law` (whose
   `memberImageRowsR` has no B2/B3 row). Not new as text, but it means "pick `Kb`/`Kbc`" alone cannot close A.
2. **(alarming) `memberKbOf` owns the record the backend's commit invariant owns** (§3): `hNS` at today's
   `memberKbOf` is not provable for a backend in crash mode; with `plain` mode the open keep has no record for the
   crash. Today's binder form hides this conflict: `hNS` is a hypothesis.
3. The binder form is otherwise as noted (gap 2): `∀ KeepB KeepBc` with `hcrash` trivial at `False` and `hNS`
   false there; A is honest only once instantiated. Recommendation: state A's successor at the definitions, never
   at binders (as `SrvKeep.lean:219` already says), so `hNS` and `hcrash` must be discharged at the same keeps.
4. `KeepBc := False` would satisfy `hBc` trivially and is consistent with `hNS` only if no run reaches
   `.restart true false`/`.stopped`; route (c) has no stop, but `NewServer`'s error path after `newRaftNode`
   (deferred `be.Close()`, then `log.Fatal`; a crash may follow the exit) reaches `.restart true false` unless the
   error post leaves the phase at `.restart true true`. Decide explicitly; do not let `False` in by default.
5. B4 reads `Kb k` only through `memberKeepFOf`; fine, but if `KeepB` gains the counter authority, B4's first-start
   post must not need `monoNatAuthOwn k.γm` again (P3's `memberFirst` allocates its own `γm`): check when wiring.

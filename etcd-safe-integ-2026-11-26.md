# etcd-safe-integ: pre-integration of the three etcd_safe branches (2026-11-26)

Branch `etcd-safe-integ/2026-11-26`: base `etcd-safe-f7-fork/2026-11-26` @ `37fd5d261b` (Perennial
`da0a82c26`, lean `adc6c9ca2d` merged), with `etcd-safe-t10b/2026-11-26` @ `9f2a8ff9ea` and then
`etcd-safe-crash-b4move/2026-11-26` @ `16fdd8add3` merged in. Not landed.

## Handoff INTEG-1

**Merge state.** Both merges are committed (`1b0ff6698e` t10b merge, `449ff48895` b4move merge), then `fa6fc1dc72`
(FieldAssumptions binders, regeneration). Pin stays `da0a82c26`.

**Conflicts and resolutions (t10b merge).**
- `etc/goose.py`: the etcd fork pin. f7-fork had `d26dd5da6` (ttlkeys, on `df6af0c36`), t10b had `251a430ce`
  (discardfix chain, also on `df6af0c36`). Combined as **`30df685e4`** (`d26dd5da6` cherry-picked cleanly onto
  `251a430ce`), branch `goose-lean-discardfix-ttlkeys`, in `/shared/etcd` (worktree `/shared/etcd-fork-integ`).
  **NOT PUSHED**: `upamanyus/etcd` refuses kaashoek (https 403, no SSH key). The user must push
  `goose-lean-discardfix-ttlkeys` (30df685e43e2270c63b6cddc7aa183f905b07b0a) to `upamanyus/etcd`; until then
  `goose.py --check` and the examples' Go builds need `ETCD_SRC` and a git `insteadOf` to a local mirror (below).
  bbolt's pin is t10b's (`2f6fcfff`, the base's moved on one side only).
- `examples/{,k8s/{all,compactor,dist,etcd3}/}go.mod`: the replaces moved to
  `v3.0.0-20261126202330-30df685e43e2`; `go.sum`: the union of both sides without the 2026-11-24..26 fork lines,
  plus the new version's `h1:` sums (from `go mod download` of the local commit; they will match GitHub's once
  pushed, the content and commit time being the same). `go list ./...` passes in `examples` and `k8s/dist`.
- `Proof/os/{CrashStSpec,Rename}.lean`, six WAL proofs (`FdatasyncIdle`, `FdatasyncLentE`, `FdatasyncPend`,
  `RepairFsync`, `TailFdatasync`, `TailFdatasyncNE`): the pin's tactic structure (ours: `try wp_auto`,
  `wp_stub …fsFsync.impl`, `wp_for`, `wp_errnoErr`, the extra `#Hnb #Hap` binders) with t10b's lemma calls,
  `wp_start` patterns and `icases` (`_g` lemmas with `I Tok Ok hacc`, `HI`/`#Hil`, `ic`); t10b's new
  `os.File.Sync.wp_proof_crash{S,I}` taken, `os.OpenFile.wp_proof_crashS` without `[os.file.FieldAssumptions]`.
- `etc/axiom-tok-allow.txt`: t10b's (the base equalled ours in both hunks). `etc/dist-axiom-diff-allow.txt`: ours
  (the WatchOn_dist block; both removed a stray `=========`). `dist/client/Results.lean`: docstring, t10b's.
- PkgTables: regenerated.

**Conflicts (b4move merge).** `dist/crash/MemberCrash.lean`: the move (memberDurKeep/memberWalKeep to
`SrvKeep.lean`) with t10b's `walHistH_crash` docstring; `notes/axiom-review/README.md`: both rows.
Then, as K-7: `[net.FieldAssumptions]`/`[os.file.FieldAssumptions]` dropped from the incoming `BootSkel`,
`MemberCrashBoot`, `storage/syncDir` (Proof and Spec: the binder only), `wal/Unsaved`, `os/NsSNE`.

**Regeneration at `da0a82c26`** (to fixpoint, two rounds): goose (with `--src etcd=` the combined commit): no file
changed; gen-init: eight PkgTables (`etcd/all`, `dist/{client,putget,putgetk,server}`, `leaseexpiryN`,
`k8s/all`: one conjunct line each, both sides' packages); gen-link `--server`: `wp_NewServerRAt` loses its os
`FieldAssumptions` binders; gen-specs-pkginit, gen-driver-boottable, kitgen, copy-part, gen-raft-tla, every other
gen-link mode, btree link, gen-k8s-deep, gen-pbschema: no change (all `--check` 0).

**Build (fk-lean1).** BUILD_RESULT

**Tree setup on fk-lean1.** `~/eg/wt/etcd-safe-t10b` checked out detached at the branch (bare repo
`~/eg/etcd-grove.git`, ref `refs/heads/etcd-safe-integ/2026-11-26`), `.lake/package-overrides.json` pointing at
`~/eg/perennial-da0a82c26` (new worktree of `~/eg/perennial.git`, `.lake` copied from `perennial-a706aeb9a`,
built). The etcd fork pins are in the mirror `~/eg/scratch/etcd-integ-pins` (checkout `~/eg/scratch/etcd-integ-src`
at 30df685e4). Script `~/eg/scratch/integ-build.sh` (build, then gates and tcb unless `nogates`), logs
`~/eg/logs/integ/`. To run gates there before the fork is pushed, export
`GOPRIVATE=github.com/upamanyus/etcd GIT_CONFIG_COUNT=1
GIT_CONFIG_KEY_0=url.$HOME/eg/scratch/etcd-integ-pins.insteadOf
GIT_CONFIG_VALUE_0=https://github.com/upamanyus/etcd ETCD_SRC=$HOME/eg/scratch/etcd-integ-src` (the script does).

**Superseded base.** The lead merged the fork into `etcd-safe-full-f9/2026-11-26` @ `7936f73336`; a new
session redoes the t10b and b4move merges onto that, reusing the resolutions above (the combined etcd pin, the
go.mod/go.sum recipe, the proof hunks, the K-7 binder removals). This branch is reference only.

**Not done.** Gates (`GATES_FAILFAST=0`) and `tcb --check` (stopped at the coordinator's request, context limit);
no proof fixes; the fork push.

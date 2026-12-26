# Step 5c and the repair of what the later steps bring (rafthttp's two timeouts), 2026-12-25

`startEtcdOrProxyV2.spec` (from step 9), `Main.spec` and `Stage1.etcdMain_linked` (from step 10) had contradictory preconditions: they took `embed.ownRaftTimeouts`, the full
ownership of two variables that `rafthttp`'s package fact has already given away as `startCell`s. A proof of them said nothing. With this file no landed step has such a spec.
The frozen branches are not edited: the repair is applied in the landing's merge commit. This file adds to `LANDING.md` and changes nothing else in it.

Replayed on the branch `p2-su-landcells/2026-12-25` (local, never to land), from the trial's step 5b (01e8b2dbd32). Scripts: `/shared/tmp/ps2/p2-su-landcells/` (`replay4.py`, `land4.py`).

## What to do
- **After step 5b, land step 5c**: `p2-su-raftcells`, 20c2ea7e6e4. It merges with no conflict. Four specs that are on `lean` already change (`Config.AddFlags`, `newConfig`,
  `configFromCmdLine`, `config.parse`); `ownRaftTimeouts` is deleted.
- **At steps 6, 9, 10, 11 and 16**: the files of the table conflict in addition to `LANDING.md`'s. Resolve the hunks with `side.py` as the table says. Run points 3 and 4 of the routine.
  Then, before the generators (point 5), run `patch -p1 --no-backup-if-mismatch < cells-N.patch`. If a hunk is rejected, stop: a file was resolved by the other side.
- **Every other step**: nothing. Steps 7, 8, 12 to 15 and 17 to 21 were replayed with `LANDING.md` alone, and the repair survives each merge.

Below, `etcdmain/` and `embed/` are under `{Proof,Spec}/go_etcd_io/etcd/server/v3/`.

| # | More conflicts | Side | The patch changes |
|---|---|---|---|
| 5c | none | - | no patch |
| 6 | `examples/etcd/dist/server/ParseArgs.lean`, `Proof/etcdmain/config__parse.lean` | `lean` | those two; `ParseGetLoggerLinked`, `StartState`; `startEtcdOrProxyV2` (spec and proof) |
| 9 | `startEtcdOrProxyV2.lean`, spec and proof | `branch` | those two |
| 10 | `Proof/etcdmain/config__parse.lean`, `Proof/etcdmain/startEtcdOrProxyV2.lean`, `Spec/etcdmain/newConfig.lean` | `branch` | those three; `Main` (spec and proof), `StartEtcdDefs` (`memberStart.law`), `StartValidate`, `startEtcd`; `crash/robust/MemberStart.lean`, `crash/m1/EtcdMainLinked.lean` |
| 11 | none | - | `crash/m1/EtcdMainLinked.lean`, which this step takes whole from 660516580d6, so without the repair |
| 16 | `crash/m1/EtcdMainLinked.lean` | `branch` | that file, one comment |

`start-timeouts.patch` is still needed at step 10; apply it when `LANDING.md` says, before `cells-10.patch`. At step 12, `side.py branch` on `EtcdMainLinked.lean` is still right.

## The interim statement, steps 6 to 8
There `startEtcdOrProxyV2.spec` lists the packages it needs one by one and has no `isPkgInit etcdmain`, so nothing in it gives `rafthttp`'s fact. It takes `embed.raftTimeouts` (the two
`startCell`s, persistent) beside `embed.varsInit`. From step 9 it takes `isPkgInit etcdmain`, and the proof gets the `startCell`s from it.

## Do the reviewers' statements change?
**No review packet quotes a statement that changes.** Searched: `notes/axiom-review/` of the packet branch (45650add003) and the requests of batch, maininit, tracing, preface, httpproxy,
http1, lisnone, errlog, envis and the Serve repair, for every spec, law and definition the repair touches. The names appear only in plans, tables and call-graph outputs. Two notes:
- `startup-packet/enable-tracing.md`, point 7, says that `startEtcdOrProxyV2.spec` will take another table of the package state (`pkgInitOff grpcFixers g`). It does not quote the spec.
  This stays possible: the callees now take the package state too, but for every table.
- `rafthttp-timeouts/README.md` keeps coordinator-E's open obligation (the load and the store through main's flag values). The repair does not settle it.

A reviewer who reads a frozen branch itself sees the old text of these statements. The landed text is the patched one:

| # | Branch | Statements in it that land with another text |
|---|---|---|
| 6 | p2-su-cfg (Frans) | `config.parse.spec`, `configFromCmdLine.spec`, `newConfig.spec`, `Config.AddFlags.spec`, `parse_GetLogger.law`, `parseArgs_of`, `ownStart`, `startEtcdOrProxyV2.spec` |
| 7 | p2-su-parseip | no new one: `lean`'s old text of the four specs of step 5c |
| 9 | p2-su-rest | `startEtcdOrProxyV2.spec` |
| 10 | p2-su-start | `Main.spec`, `memberStart.law`, `Stage1.etcdMain_linked`, and step 6's again |
| 11, 12, 13, 15, 16 | p2-su-batch, close, v3c, http1, maininit | no new one: copies of some of step 6's and 10's |
| 21 | p2-su-preface | no new one: `lean`'s old text of the four specs of step 5c |
| 8, 14, 17 to 20 | the others | none: the old predicate is not in them |

No initializer statement changes (Frans's open question on step 16), no axiom, no trusted definition and no Goose configuration.

## Checks
| # | Commit | Build | Trust rows and collections against the trial's same step | Gates |
|---|---|---|---|---|
| 5c | 08002da3f74 | full, 85939 jobs | none differs | not run |
| 6 | fc5b6e9b0c0 | full, 86025 | none differs | the expected failures only |
| 7 | 3b7811dbeb9 | full, 86087 | none differs | not run |
| 9 | 487a0b55f3d | full, 86115 | none differs | not run |
| 10 | 79bbf3eed1e | full, 86231 | none differs | the expected failures only |
| 11 | efde453c496 | full, 86235 | none differs | not run |
| 12 | 8d33a7d74a4 | full, 86253 | none differs | not run |
| 16 | cc8e10822db | full, 86575 | none differs | not run |
| 21 | e7e5a5b245c | full, 86601 | none differs, also against `gates21.log` | the expected failures only |

- Not built: 8 (04a95f6939d), 13 (9483f3d38c1), 14 (b92b195748a), 15 (e19071df52d), 17 (54089731863), 18 (f848630f9fc), 19 (b0e5f03b142), 20 (46a162bedda). No resolution there touches the repair.
- The expected failures are the trial's: the trust rows and collections that no landing has recorded yet, and `pin-check`'s six approved lines.
- `ownRaftTimeouts` is in no Lean file of any commit from 5c on. At every step only the repair's own files differ from the trial's tree (15 files at steps 6 to 9, 22 from 10).
- The last tree is c9b7d127e7a with d48fe7de602 and 2d13b51aa70 applied. The one difference is where the ledger's entry stands; its lines are the same.
- **Landing direction** (`lean` merged into the branch), at steps 6 to 12 and 16, by `LANDING.md` and this file: the tree is the replay's, but for the order of the entries in
  `notes/STATUS.md`, `notes/status-history.md` and `notes/specs-only/ledger.md`. Step 5c, merged both ways without the generators: the ledger's order only.

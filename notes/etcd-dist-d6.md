# etcd-dist D6: a member machine that crashes and restarts (spec phase, 2026-11-24)

Branch `etcd-safe-d6/2026-11-24`. Plan: `notes/etcd-dist-plan.md` §12 "D6". The member machine runs
`server.MainDeployment(d, i)` (`examples/etcd/dist/server/server.go`, `MainLogger`): `NewServer(cfg)`, then
the peer handler, `Start`, `ReadyNotify`, gRPC. After a crash (`OsCrash`: a power loss, or a kill followed
by `sync`; `notes/restart-vs-crash.md` explains why a kill without `sync` is outside the model) the same
program runs again; `bootstrap` takes the restart branch when the WAL exists (`haveWAL`,
`bootstrap.go:77`).

Lean written in this phase (statements and definitions only; no proof, no axiom, no `sorry`; all three built on the VM, 2026-11-24):

| file | tier | what |
|---|---|---|
| `Proof/go_etcd_io/etcd/server/v3/etcdserver/InvCrashImage.lean` | defs | `wal.crashImage`, `srvCrashImageAt`, `srvCrashImage`, `bootstrapCrashContract` |
| `Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServerCrash.lean` | spec | `NewServer.specC` |
| `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/MemberGen.lean` | defs | `MemberCl`, `memberFirst`, `memberRestart`, `memberGen`, `atCtx`, `memberPc`, `memberGen_crash.law` (`raftTorn`, `readyCrashTorn.law` retired by T7, 2026-11-25) |

## 0. Findings that shape D6

1. **A torn WAL `Save` breaks raft's safety, and the model admits it.** `WAL.Save` writes the entry
   records, then the state record (`wal.go:1122-1129` at the WAL fork `8c28a4296`), and the model's crash
   image of a WAL keeps "the first `k` entry records of operation `j` when it is a `Save` (its state record,
   written last, lost)" (`walImg`, `GooseLang/Ext/AbsDisk/Impl.lean:115`). Raft's durable-state model calls
   such a state unsafe (`RaftState.wcommit`'s docstring, `Protocol/RaftState.lean:40-46`: a commit below
   `wcommit` may count a superseded conf change as pending), and `issues/raft-commit-lost-with-entries-kept.md`
   is the failing test (two conf changes in one torn batch: two leaders commit different entries at one
   index). So raft's crash law needs a third case beside `readyCrashEnter`/`nodeCrash`, the torn batch,
   and it holds only when the kept prefix has no conf-change entry (`readyCrashTorn.law`). In a static
   cluster (no workload of `etcd_safe` changes membership: `Workload`, `TopLevelDefs.lean:95-118`) the only
   batch with conf changes is each member's **first** `Ready` (raft's `Bootstrap` appends the bootstrap
   log and commits it in memory). *Inference, not tested:* a member whose first `Save` is torn restarts
   with the bootstrap conf changes in its log above commit `0`; a heartbeat carrying `min(Match, committed)`
   can then commit a prefix of them, leaving it a voter in a partial configuration (e.g. `{self}`). That is
   the bootstrap instance of the existing issue; a test should decide it before it gets a `nonissues/` or
   `issues/` file. `issues/raft-commit-lost-with-entries-kept.md` says `blocks-proof: no`: for D6 it blocks
   (Q1).
2. **The backend can be ahead of the WAL after a crash.** The apply thread commits the backend (synced)
   while the raft loop's commit-only `Save`s are not synced (`wal.go:1119`, `MustSync`;
   `restart-vs-crash.md` Q1(c)). The graceful image's `i ≤ σ.commit` (`wal.stopImage`, `WalApi.lean:606-611`,
   and the premise of `bootstrapRestartContract`, `InvRestart.lean:696-718`) is false of crash images.
   `srvCrashImageAt` drops it; `NewServer.specC`'s proof must handle the replay of entries at or below
   the consistent index (the apply thread skips them).
3. **A crash during the first boot leaves leftovers.** `bootstrap` opens the backend (`bootstrapBackend`,
   `bootstrap.go:78`, `OpenBackend` creates the file and writes the meta bucket) before it creates the WAL
   (`bootstrapStorage` → `bootstrapNewWAL`). A crash in between restarts on the fresh path
   (`haveWAL` false) with a backend file present (`beExist`, `bootstrap.go:256`; `schema.Validate` runs on
   it) and possibly `wal.tmp` (removed by `Create`) and the snapshot directory. `NewServer.specG` takes
   `wal.bootRes cfg` (the area fresh) and `bootstrapContract` a fresh directory: both must accept such
   leftovers (task T3). The raft side is fine: no `Ready` was saved, so the durable state is still
   `RaftState.init`, and `nodeBoot` is persistent (`InvNodeRule.lean:181-187`).
4. **The crash premise must imply `W1`.** `walInv_crash` takes `Q st st' → W1 C st st'`
   (`storage/wal/Crash.lean:256-257`); `etcdFsSem` has `Q := True` (`etcdstart/FsExts.lean:62`), and
   `Net/Statement/NetFsBridge.lean`'s `CrashBootWp` hard-wires `fun _ _ => True` (`:115`). D4a/D4c must give
   member machines a crash premise with `W1 walCodec` (the WAL tester's `tQ`,
   `WalTester/.../wal/Adequacy.lean:60`), and, once real bbolt has a crash proof, bbolt's `P1` analogue.
   `W1` is a world premise pending the owner's review (`W1.lean`'s header).

## 1. The per-generation predicate (`memberGen`)

`memberGen C cfg id` (`MemberGen.lean`) is what generation `L` of member `id` starts `NewServer(cfg)` from:

* **Global, persistent, heap-free**: `etcdstart.clusterFacts C.γ C.γk issued cnt wn fs gen`
  (`etcdstart/AllocN.lean:196`: `srvRaftLogInv`, `idClusterInv`, the reserved id 0, `srvPropMint`,
  `srvRdCtxInv`, `kvInv`), allocated once by `clusterAllocN` (`:230`).
* **First generation** (`memberFirst`): D7's `memberSlice` (`AllocN.lean:212`: the prefix's key
  `(pfx, 0)`, `nodeBootG`, `raftState … RaftState.init`, `nodeVacant`, the snapshot directory's map, the
  wait slot, fresh store names, `idPfxTok`) and `wal.bootRes cfg` (from the file extension's start
  resources: `fsStartRes`, `NetFsBridge.lean:63`). `memberBoot_of_slice` (`AllocN.lean:304`, adds
  `bootMarshal`, which is per-heap and comes from the program's package initialization) gives
  `NewServer.specG`'s rows.
* **Later generations** (`memberRestart`): `etcdstart.memberRestartFacts γ' ρo id` (persistent,
  `etcdstart/Restart.lean:87`: the same cluster facts at the old incarnation's names `ρo`, `idPfxInv`, a
  registered key) and `srvCrashImage γ' ρo id dd` (`InvCrashImage.lean`). The durable ghost state is the
  image's: `raftState γ.cl id S` and `nodeVacant` (exclusive, global, survive the crash inside the run's
  crash invariant, as kvnet's `kdFileInvK`), the committed-log lower bound `srvRLogLb`, the backend's
  image facts (`imageRestAt`, `imageStOk`, `mvccImage`), the membership at `i` (`confAt`), the WAL's slot
  (`wal.crashImage`: `StorageHolds S σ`, `walReadFacts σ`, `σ.b ≤ i`, the snapshot certificate), the
  files (`srvFiles dd id σ D`, at the new generation) and the snapshot directory's invariant (at the new
  generation).
* **Rebuilt from the crash frame** (`memberGen_crash.law`, kvnet's `kvGen_crash`,
  `KvNet/.../kvnet/TopBoot.lean:135`): from the run's `Keep`, `£ 1`, `crashed`, `Fs.crashRest Q …` and
  `Fs.osInv (L := L')`: open the run's durability invariant with its token (raft's state `S` and the
  WAL/backend ghost records), run `walInv_crash` (`Crash.lean:256`) and `walBootCrash`
  (`BootCrash.lean:320`; `BootFo` from `bootFo_of`, `HistFo.lean`), the backend's crash (interim axiom A1
  below), the snapshot directory's crash, `crashRest_treeWf`/`crashRest_treeS`; choose raft's case by
  what the WAL image kept (enter / discard / torn: `readyCrashEnter`, `nodeCrash` `InvNodeRule.lean:745`,
  `readyCrashTorn.law`); turn the new generation's WAL resources into `walFiles` (all synced: a new
  generation starts with every byte durable) and the backend's into `fileHolds`, i.e. `srvFiles`.
  `memberPc` (`kvPc`'s shape) is the predicate `CrashBootWp` is stated at, once D4c generalizes it.

## 2. `NewServer` from any reachable file state

**Proposal: one restart spec, `NewServer.specC`** (`NewServerCrash.lean`): `NewServer.specR`
(`NewServerR.lean`, graceful) with `srvDiskImageAt` → `srvCrashImageAt` and `bootstrapRestartContract` →
`bootstrapCrashContract`; the post unchanged. The crash image differs from the graceful one in four rows
(`InvCrashImage.lean`'s header): no `i ≤ σ.commit`; `walReadFacts σ` carried (so the contract no longer
trusts it: this retires the trusted I1-I4 promise for crash restarts once C6's `walReadCut_*` lemmas give
it from the WAL's crash image); the vacancy unarmed; any registry. The graceful image is an instance
(`srvDiskImageAt ⊢ srvCrashImageAt` up to `walReadFacts`), so `specR` can be derived from `specC` and
retired. A first start stays `NewServer.specG` (Go takes the other branch and the post differs:
`srvBuiltG`, `leaseTTLRowR`), generalized for leftovers (finding 3); the member's program reaches one
or the other through `memberGen`'s disjunction, decided by the files.

Callee facts it needs that do not exist:

| fact | status | plan |
|---|---|---|
| `bootstrapCrashContract` | premise (as `bootstrapRestartContract` today) | #34 stage 5 proves the restart branch: ask it to prove `bootstrapCrashContract` (the generalization costs `recoverSnapshot`'s `beExist`/`ci` cases, which Go has) and derive the graceful one |
| `bootstrapContract` / `wal.bootRes` with first-boot leftovers | not stated | T3: weaken `wal.bootRes` to "no WAL, possibly `wal.tmp`" and the backend path to "absent or holding only what `bootstrapBackend` writes"; `schema.Validate` on such a file |
| `srvFiles` from the crash frame | missing | T5: `walInv_crash` + `walBootCrash` (proved, WAL tester) → `walFiles` at the new generation; needs a lemma "a new generation's `walDiskAt` is all synced" (`walSyncedLb d.H.length` from `fileStart`) |
| `walReadFacts σ` of a crash image | missing (C6) | T5: from `walImg` and the history invariant (`walReadCut_wf`, `_last_le`, `_b_le_commit`, `_snapAtBase`; `notes/wal-crash-handoff/restart-wal-interface.md` §2) |
| bbolt file after a power loss | **no proof for real bbolt** (only minibolt: `osfs/bboltfs/DBCrash.lean`, `BootP1.lean`) | interim axiom A1 |
| `storage.OpenBackend` on a crashed file | axiom today (`storage/OpenBackend.lean:64`), but its pre is the concrete `fileHolds` (S5, sound in the strict sense): **no new axiom needed** once A1 gives `fileHolds path D'` at the new generation | — |
| snapshot directory's invariant after a crash (`snapDirInv`) | missing | T6: a crash lemma for `snapDirInv` (renames into `snap/`, `.snap.db` files; `SaveDBFrom`'s directory sync, `snap/db.go:57-64`) |
| `NewServer.specC`'s replay below the consistent index | missing | T4 (the restart invariant, §4) |

## 3. Raft's durability across a crash

**What exists.** Raft's API already has the crash law (2026-11-21/22, `notes/raft-crash-law-design.md`,
route 1): `raftState γ id S` (the durable state, exclusive, `InvNode.lean:733`), `nodeVacant`/
`nodeVacantA`/`nodeCrashTok`/`nodeArm` (`:738-764`), `readyEnter` = live half ∧ crash half
(`readyEnterLive`, `readyEnterCrash`, `:1100-1128`), `readyCrashEnter` (`:1130`), `nodeCrash`
(`InvNodeRule.lean:745`). The storage contract is about `MemoryStorage` (`isNode`'s storage key,
`nodeCommitLb`, `nodeAppliedLb`); raft's proof never sees the WAL. `StorageHolds S σ`
(`NodeApiVocab.lean:136`) says which records restart a node at `S`: same term and vote, the log from the
base, and a stored commit anywhere in `[wcommit, commit]` (so unsynced commit-only `Save`s are covered).

**What connects raft to the WAL in the server.** `rnDurInv` (`InvWal.lean`, R2b-1): an invariant holding
the loop's view and `walAsViewed` (the WAL's records `walRecs` with `ViewOk`: `StorageHolds` of the
durable state); `raftState` is the loop's (`rnDrv`, `InvRaftNode.lean:609`), entered after the `Save`
(`rnPendEnter`). For crashes it must become kvnet's pattern (`kdFileInvK`/`kdFileState`,
`KvNet/.../kvnet/BootLemmas.lean:50` `kd_boot_choose`): one invariant per generation holding
`raftState S`, raft's crash token and the WAL's durable ghost record, or `crashed ∗ token`. Its body, per
WAL state: (a) idle: the synced records hold `S`; (b) between `Save`'s writes and `enter`: the records
hold `S'` once synced; before, any `walImg` of the history at the synced mark, which is `S` (nothing
kept), `S'` (all kept) or `raftTorn S es k` (entries kept, state record lost). The crash then picks
`nodeCrash` / `readyCrashEnter` / `readyCrashTorn` (D6.3). Raft v3.7's leader self-ack after persistence
(`raft.go:851-857`) and etcd's `Advance` after `Save` (`etcdserver/raft.go`) are why no acknowledged
entry is outside the synced records: the existing `readyEnter` discipline already encodes that
(messages leave after the enter, `readyLeaderMsgs` only at role leader).

**kvnet's storage** (`KdStorage*.lean`, `PersistLemmas.lean`) writes one file atomically (`durable`'s
rename), so it never needed the torn case; etcd's WAL does.

**The gap** is `readyCrashTorn.law` (`MemberGen.lean`), with the premise "no conf-change entry in the
kept prefix", proved inside raft's protocol (`raft_crash` of the design note, with the log edited:
`appendEnts` of a prefix; the safety argument: a torn prefix adds no conf change above `wcommit`, so
`ConfI1` (`Protocol/StepC.lean:177`) is kept, and the entries are the batch's, a leader's at their
terms; term and vote regress only to their synced values). The first `Ready` (bootstrap conf changes)
is excluded by the premise: Q1.

## 4. The restart invariant

Graceful: `InvRestart.lean` (`srvDiskImageAt`, `restartNames`, `bootOkR`), `notes/restart-plan.md`,
`BuiltRestart.lean` (`srvBuiltR`). For a crash, the member's local invariants are rebuilt by
`NewServer.specC` from the image and the global facts as in the graceful restart, with three crash-only
obligations (crash hazards: `notes/restart-vs-crash.md`, which under the "restart = crash after sync"
assumption excludes P1-P9):
1. **Replay below the consistent index**: raft restarts at the WAL's commit `σ.commit`, possibly below `i`;
   the apply thread must skip entries `≤ i` (`applyEntryNormal`'s `index <= ci`) and the restarted
   `srvBuiltR` is at `restartKV ρ.rd.kv A` with `|A|` reaching `i`, not `σ.commit`. Today's restart proof
   assumes `i ≤ σ.commit` (`wal.restartOk_start`).
2. **The backend's received-snapshot case** (`RecoverSnapshotBackend`, `storage/backend.go:106-121`): a
   WAL snapshot above the backend's index with a `.snap.db` present. `wal.crashImage` keeps `σ.b ≤ i`; a
   crash inside a received snapshot's install can violate it (Q3).
3. **`ReadyNotify`** (`server.go`'s TODO): serving clients only after the restarted member applied its own
   publish entry. Not needed for safety (a member that serves earlier answers linearizably through
   read-index), only for the program's comment; leave out of D6.

## 5. The request-id generator after a crash

Requirement on the issue record (D4b designs it): **an id issued by any incarnation of member `id`
before a crash is never issued again by a later incarnation** (the cluster's claims map `issued`
keeps every claim forever: `idClusterInv`, `idutil/Defs.lean:543`). The ghost side is ready:
`idPfxInv gen p` is persistent and global (`:588`), so it survives; `idIncarnation_alloc` (`:1011`) gives
a fresh key `(p, inc)` from `idClusterInv` alone; `memberRestartFacts_alloc` (`etcdstart/Restart.lean:227`)
builds the new incarnation's names. What is missing is only the trusted side: today `IdIssueState`
survives a crash unchanged and has no crash interpretation (`IdIssue/Impl.lean:40,77`;
`nonissues/etcd-request-id-restart-reuse.md`: Go's clock-seeded counter can reuse ids across restarts,
so the record must exclude reissue, as the plan's D4b says). D6 needs from D4b: a crash interpretation
that keeps the issued ids, with `idIssueFragD id g` facts of dead generators still refuting a reissue.

## 6. Proof tasks

Sizes are rough Lean lines. "Now" = can start on this branch's statements.

| task | files | size | depends on | start |
|---|---|---|---|---|
| T1 raft torn law: `readyCrashTorn_law_holds` | `Proof/go_etcd_io/raft/v3/` (`Protocol/Enter.lean`'s `raft_crash` + a torn variant; `InvNode.lean` law) | 600-1200 | Q1's decision only for the bootstrap batch | now |
| T2 the server's crash-aware durability invariant: `rnDurInv` → per-generation invariant with raft's crash token, the WAL's synced/named records and the batch-phase cases; `rn_enter` under `notCrashed` | `etcdserver/InvWal.lean`, `InvRaftNode.lean`, `EtcdServer__run.lean`, `raftNode__start*` | 1500-3000 | T1's statement | now |
| T3 first start with leftovers: `wal.bootRes` weakened, `bootstrapContract`'s fresh case over an existing backend file | `WalApi.lean`, `InvBoot.lean`, `NewServer.lean` (spec text), #34 | 400-800 + #34 | owner sign-off (spec change) | after sign-off |
| T4 `NewServer.wp_proofC` (from `NewServer.wp_proofR`): crash image, replay below `ci` | `Proof/.../etcdserver/NewServerC.lean`, `BuiltRestart.lean` | 1500-2500 | `bootstrapCrashContract` premise | now |
| T5 WAL crash → `srvFiles` and `walReadFacts` | `storage/wal/` (new `SrvCrash.lean`), `WalRecs.lean` | 800-1500 | none | now |
| T6 snapshot directory crash lemma | `etcdserver/api/snap/` | 300-600 | none | now |
| T7 `memberGen_crash_law_holds` (assembly of T1, T2, T5, T6, A1) and `memberGen` first | `dist/crash/MemberCrash.lean` | 600-1000 | T2, T5, T6 statements | after T2's statement |
| T8 the member machine's `CrashBootWp` (program: `serverProg d i`) | `dist/crash/MemberBoot.lean` | 300-600 | D2 translation of `dist/server`, D4c | later |
| T9 #34 stage 5 generalized to `bootstrapCrashContract` | #34's files | +300 over stage 5 | #34 | with #34 |

## 7. Interim axioms proposed (none added in this phase; each needs the owner)

* **A1. bbolt's file after a power loss** (retired by bbolt's crash proof over `fsExt`, starting from
  `osfs/bboltfs`). At the backend's interface: each successful `backend` commit gives a persistent
  durable record `backend.dbDurLb γB D` (the committed data `D` is synced: etcd's backend commits with
  `fdatasync`, bbolt's `tx.Commit` writes pages, syncs, writes the meta, syncs); the crash law:
  `backend.dbCrashKeep γB path -∗ crashed -∗ Fs.crashRest Q … V' ={E}=∗ ∃ D', ⌜D' = D_last ∨ D' = D_next⌝ ∗
  backend.fileHolds (L := L') path D'` where `D_last` is the last committed data whose commit returned
  and `D_next` the one in flight. Sound because bbolt's meta-page switch is atomic under its checksum
  (its `P1`, `BootP1.lean`, measured for minibolt) and etcd commits every batch with a sync; the known
  restart hazard (`nonissues/bbolt-restart-reuses-pages-of-unsynced-commit.md`) needs a kill without
  `sync`, outside the model. `issues/bbolt-init-not-crash-safe.md` (a crash inside the first
  `init`) must be refuted or the axiom restricted to files past `init`; review with the `axiom` skill.
* **A2 (only if Q1 is answered "assume")**: no torn first batch, i.e. `readyCrashTorn.law` for the
  bootstrap batch. Not recommended: it is false of Go (finding 1); the fork fix of Q1 is.
* `bootstrapCrashContract` stays a premise of `NewServer.specC` (as today's contracts), retired by T9.

## 8. Open questions (for the lead / owner)

* **Q1 (the torn bootstrap batch; recommendation (a))**: (a) fix the fork so that `Save` is atomic across a
  crash: always end a `Save` with a state record, and have `ReadAll` drop entry records after the last
  state record (they belong to an unfinished `Save`; nothing was acknowledged from them, since
  messages leave after `Save` returns); the WAL's `walImg`/`walRead` then read a torn `Save` as none, and
  T1 is not needed; (b) prove T1 and add a test-backed `issues/` entry for the bootstrap variant, with a
  premise excluding it; (c) restrict the theorem. (a) is a Go change with its own `issues/` report.
* **Q2**: `W1` becomes a premise of every member machine's crash (finding 4); it is pending review. Decided by the lead: into the semantics (`etcdCQ`), not a top-level premise; owner packet below (§Q2 packet).
* **Q3**: the received-snapshot crash window (`σ.b > i` with a `.snap.db`): extend `wal.crashImage` or
  show etcd's order (`SaveDBFrom` synced before `SaveSnap`) excludes it.
* **Q4**: the storage registry across a crash. `ρ.rd.raft` names the registry (`SrvRaft.reg`), and
  `restartNames` keeps it; a crash's new heap needs a fresh registry (or a proof that a registry naming
  dead locations is harmless). `memberRestart` leaves the registry name free (`γ' = {C.γ with reg := r}`);
  T4 decides.
  **Decided (T4, 2026-11-24): a fresh registry name per generation, at `M = ∅`.** The crash law
  (`memberGen_crash.law`, T7) allocates `memStorRegAuth ∅` at a fresh `r` and the generation runs at
  `γ' = {C.γ with reg := r}`; the old generation's authority is not carried across the crash (it names
  dead locations, and keeping it would need it inside the run's crash invariant). `NewServer.specC` is
  unchanged: it quantifies over `γ` and `M`, and its post is at `γ`, whatever its `reg`. What this
  asks of T7: the global facts it hands `specC` (`srvRaftLogInv`, `kvInvM`, `srvPropMint`,
  `srvRdCtxInv`, the image's `srvRLogLb`/`confAt`/`walSnapCert`, `restartNames ρo ρ`) at `γ'`, i.e. their
  bodies must not read `reg` (the cluster's facts are already per-member-registry: `memberGOk`).
* **Q5**: D4b's crash interpretation (§5).

## §Q2 packet: `W1` as `etcdFsSem`'s crash premise (for the owner, 2026-11-24)

**Today.** `etcdFsSem := Fs.fsSemWithS etcdSQ (fun _ _ => True)` (`examples/lib/etcdstart/FsExts.lean`): a member's
crash is any `OsCrash` (any byte-wise mix of each unsynced byte's candidates). The WAL's crash proof
(`walInv_crash`) needs `W1`, which the single-machine WAL tester assumes as its crash premise (`tQ`,
`WalTester/.../wal/Adequacy.lean`); `etcd_safe` cannot use the WAL proof without it.

**With this change** (branch `etcd-safe-crashskel/2026-11-24`, trusted lines in `FsExts.lean`):
```lean
abbrev etcdCQ : Fs.OsState → Fs.OsState → Prop := fun st st' => WalFs.W1 walCodec st st'
@[reducible] def etcdFsSem : ExtSemantics Fs.fsExt := Fs.fsSemWithS etcdSQ etcdCQ
```
`W1` (`Proof/go_etcd_io/etcd/server/v3/storage/wal/W1.lean`, unchanged): every WAL frame a fresh reader accepts
after a crash has its core as of one change. The crash corollary and the skeleton use it
(`etcdNetExtsCrashInterp` with `fs_crash_interpS etcdSQ etcdCQ`; `EtcdBootC`'s `CrashBootWpG etcdCQ`). New semantics
example `examples/osfs/semantics/premise_w1.go` (indexed in `doc.go`).

**Why.** The WAL's recovery is correct only if a torn frame is rejected, which etcd delegates to the CRC
(`decoder.go:133-150`); the semantics allows any mix. In the semantics, not a top-level premise (the lead's decision):
the same place as the existing step premise `etcdSQ` (no I/O error), and no theorem whose machines never crash sees
it (the single-process theorems, `etcd_safe_nocrash`, `putget_safe`: `Robust []` has no crash step; they rebuilt
unchanged).

**Risk.** Review `notes/axiom-review/w1-etcdfssem.md` (suspect, by design): `W1` excludes real crashes beyond CRC
collisions: an intended frame whose zero tail is still in the encoder's buffer (real on the stock-ext4 configuration; for etcd byte-identical
to an allowed later crash image), and a torn `Type` field over stale nonzero bytes (not produced by etcd's file
handling). It covers every `.wal` file on a member's machine, so it is a claim about the deployment's programs
(only etcd's member runs there), not about Linux. Satisfiable (`W1Sat`), so no execution is cut short by it.

**Recommendation.** Accept for `etcd_safe` as the WAL tester's premise reused (rule: reuse audited premises), and keep
the planned restatement to the CRC-only target (*no CRC-32C collision on the `Data` of a frame over zeros*,
`notes/wal-fsext-plan.md`, "W1's target") as the follow-up that removes the two excluded real-crash classes.

## 9. T4 status (2026-11-24, branch `etcd-safe-d6t4/2026-11-24`)

`NewServer.wp_proofC` (`Proof/.../etcdserver/NewServerCrash.lean`), WIP, not linked (built on the VM 2026-11-24 with `NewServerR`, the only `sorry` the case below): over
`NewServer.specRAt` (`NewServerRAt.lean`: `specR` with `bootstrap`'s contract at the image,
`bootstrapAtR`; `NewServer.wp_proofRG` now proves it, and `specR` follows, `NewServer.specR_of_RAt`).

* `i ≤ σ.commit`: proved (`srvCrashImageAt_disk`, `bootstrapAtR_of_crash`).
* `σ.commit < i`: `sorry`. Where the graceful proof needs `|A| ≤ σ.commit` (`|A| = i`):
  `restart_idx` → `NodeStartSpecR`'s `A₀.length ≤ σ.commit` and `bootLen ≤ σ.commit` →
  `rnBootPre .restart` (`bootstrappedRaft.newRaftNode.spec`), `replaySeed_facts` (needs `|A₀| ≤ σ.last`),
  and `isRaftNode`'s `rnRestartOk` (`|a0| ≤ commit0`), used by `raftNode.start` (`rnRestartOk_a0_le` →
  `rnStopImage`'s `a0 ≤ σ.commit`, `onStop`) and by the apply side (`rnRestartOk_winAbove` →
  `EtcdServer.run`/`applyAll`'s "a `Ready`'s snapshot is above the backend's log").
* The last is **false after a crash** (inference from the code, not tested): a follower applies
  committed entries before its `Save` (raft v3.7 hands unstable committed entries; `raft.go`'s `applyc`
  before `Save`), so its backend can be past even the WAL's last index `σ.last`; restarted, a leader's
  snapshot at `k ∈ (σ.last, i]` is restorable (raft's `restore` rejects only a snapshot whose entry it
  holds), `applySnapshot` checks only `k > appliedi` (and `appliedi` restarts at `σ.b`), so the backend
  goes back from `i` to `k` (`OpenSnapshotBackend`, `kv.Restore`). Probably not a linearizability bug
  (a linearizable read waits for `appliedi ≥` the leader's commit `≥ i`), but the apply-side window
  must admit it. Plan: drop `|a0| ≤ commit0` from `rnRestartOk` (keep `snap0 ≤ |a0|`), restate the
  window as "snapshot above `appliedi`, possibly at or below the backend's index" through
  `applyAll`/`ApplyAllSnap` (the backend's index may move down at a snapshot inside the replay window),
  `replaySeed_*` over `min(|A₀|, σ.last)`, `rnStopImage` without `a0 ≤ σ.commit` (so the graceful stop
  image drops `i ≤ σ.commit` too: one image), then `specRAt` over the crash image.
* `specR` from `specC`: **not as stated**. `specC` needs `walReadFacts σ` in the image (the graceful
  image lacks it: the restart contract promises it after `bootstrap`) and the crash contract, which is
  stronger than the restart one (all `i`, not only `i ≤ σ.commit`); and the graceful image's vacancy
  is armed (`nodeVacantA`), which cannot be unarmed into the crash image's `nodeVacant`. `specR`
  derives from `specC` once `wal.stopImage` carries `walReadFacts`, #34 proves `bootstrapCrashContract`
  (giving the restart one), and the crash image holds the vacancy armed (next bullet). Today both are
  instances of `specRAt` instead.
* Vacancy: `specC` arms the image's `nodeVacant` with `nodeVacant_armD`, dropping raft's crash token,
  as the graceful boot does; a generation that must survive its own crash needs that token kept (T2/T7:
  arm in the crash law and keep the token in the generation's invariant, i.e. the image carries
  `nodeVacantA`, or `specC`'s post returns `nodeCrashTok`).

### T4 round 2 (2026-11-24)

* `specC`'s post returns raft's crash token (`∃ x, nodeCrashTok γ.cl id x`, beside the old post;
  lead's decision): the proved case arms with `nodeVacant_arm`. `MemberGen` names `specC` only in
  prose; T7 takes the token into the generation's invariant.
* `NewServer.wp_proofRAt` (`NewServerR.lean`) is linked (`etcdserver_NewServer+RAt`, server `Link.lean`
  regenerated); `wp_proofC` gets its `NewServer+C` entry once its `sorry` is gone.
* **The backend-ahead case, scoped (not started).** The snapshot regression is a non-issue for clients
  (`nonissues/etcd-crash-backend-ahead-snapshot-regress.md`, branch `etcd-safe-snapreg`), but the proof
  must model it, and the apply side's ghost state is monotone where Go's backend is not:
  `applyAll.specSnapM` takes the snapshot strictly above the ghost applied index `g` (`= |a0|` in the
  window) and installs the snapshot's image as the KV state at `g`; the mvcc API's history
  (`mvccImage`, `kv.Restore`'s spec) and the ghost applied log `A` (`srvAppliedOwn`, lower bounds given
  to readers) only grow. Admitting a snapshot at `k ∈ (ai, g]` means a second ghost track for the
  backend (its index `ci ≤ g` and data `model(A.take ci)`, regressing at such a snapshot, re-applied
  up to `g` before the ghost moves) through `applyAll`, `ApplyAllSnap`, `applyEntries`/`applyEntryNormal`
  (the skip `index ≤ ci` now against the backend's track), `kv.Restore`/`lessor.Recover` at a lower
  revision, and `rnRestartOk`/`raftNode.start` (`|a0| ≤ commit0` dropped), `replaySeed_*` (`|A₀|` may
  pass `σ.last`), `NodeStartSpecR`/`rnBootPre`, `rnStopImage` (then the graceful stop image drops
  `i ≤ σ.commit` too). Estimate: several thousand lines over the server's largest proofs.
* **Recommended instead (a fork change, proof-driven, rule 14):** in `applySnapshot`, when the
  snapshot's index is at or below the backend's consistent index (only inside a restart window, after a
  crash), do not swap the backend: advance `appliedi`/`appliedt`/`confState` to the snapshot's and
  keep the backend, which already holds every entry up to `ci ≥ k` (the replay skips them). Go then
  never regresses the backend, `specSnapM`'s branch at `k ≤ g` is a skip (as `applyEntryNormal`'s
  `index ≤ ci`), and the monotone ghost state stays. What remains after it is the raft-side
  generalization (`rnRestartOk`, `replaySeed`, `NodeStartSpecR`, `rnStopImage`), smaller. Needs the
  lead's decision (a fork change, with a `nonissues/` cross-reference).

### T4 round 3 (2026-11-24): the fork guard

**Packet (changes verified etcd behavior; untrusted, a fork change under rule 14).**
* *Today* (pin `6b942d23f`): after a crash left a follower's backend ahead of its WAL, `applySnapshot`
  installs a leader snapshot at `k ≤ ci` like any other: it swaps in the snapshot's database and
  recovers lease, mvcc, alarm, auth and membership from it, moving the backend from `ci` back to `k`
  (not client-visible: `nonissues/etcd-crash-backend-ahead-snapshot-regress.md`).
* *With this change* (fork `goose-lean-slicessort-on-fmtattrs-snapguard` @ 8aa40fd5c, on `6b942d23f`):
  ```go
  <-toApply.notifyc
  if ci := s.consistIndex.ConsistentIndex(); toApply.snapshot.Metadata.GetIndex() <= ci {
      lg.Info("backend already covers the snapshot; keeping it", ...)
      ep.appliedt = toApply.snapshot.Metadata.GetTerm()
      ep.appliedi = toApply.snapshot.Metadata.GetIndex()
      ep.diskSnapshotIndex = ep.appliedi
      ep.memorySnapshotIndex = ep.appliedi
      ep.confState = toApply.snapshot.Metadata.ConfState
      return
  }
  ```
  Not done on this path, and why not needed: the backend swap and the stores' recovery (the backend
  and the stores built from it already hold every entry up to `ci ≥ k`); `storage.Release` (only
  frees older WAL files and `.snap.db`s; the next snapshot releases them); `cluster.Recover` and the
  transport's peers (the membership is the backend's); `NewUberApplier` (nothing it reads changed);
  `ep.replayConf` stays (the backend is still the bootstrap one, which is what it describes). Raft's
  storage applied the snapshot in the raft loop as before.
* *Why*: the proof's apply-side ghost state (the applied log, mvcc's history) is monotone; Go no longer
  moves the backend back, so the crash restart needs no regressing ghost track.
* *Risk*: a snapshot at `k ≤ ci` with a conf state different from the backend's membership at `ci`
  (conf changes in `(k, ci]`): `ep.confState` takes the snapshot's, and the replay of those entries'
  conf changes (applied to raft regardless of `ci`) brings it to `ci`'s, as at any restart. Tests:
  `TestApplySnapshotBelowBackend` (new; fails without the guard), the etcdserver snapshot unit tests
  (`TestSnapshot*`, `TestMergedSnapshot*`, `TestPurge*`, `TestConcurrentApplyAndSnapshotV3`) and the
  integration tests `TestSnapshotAndRestartMember`, `TestRestartMember`, `TestV3StorageQuotaAfterSnapshot`,
  `TestV3AlarmsDuringSnapshotInstall`, `TestV3AuthSerializableGetDuringSnapshotRestore` pass (go1.27.3).
* *Recommendation*: keep (pin bumped); combine with the WAL torn-save fork fix (`goose-lean-fmtattrs-tornsave`
  @ 768ecf158) when that lands.

**Proof plan after the guard.** `applySnapshot.specSnapM` keeps its meaning with `hle` made strict
(`ciEff < k`, which its callers have: `ci ≤ g < k` in `applyAll.specSnapM`), the new branch refuted
there (needs `ConsistentIndex`'s spec in the walk, reading `ciEff γ st.k`). A second spec
`applySnapshot.specKeep` for `k ≤ ci` (post: `ep` moved, everything else kept) serves the crash
window: `applyAll.specSnapM`'s premise `g < k` gets a sibling case `ai < k ≤ ciEff` (then `g` stays,
the snapshot is a skip). Then the raft side: `rnRestartOk` without `|a0| ≤ commit0`, `rnRestartOk_winAbove`
weakened to "above `appliedi`, or at or below the backend's index" (both cases now handled),
`replaySeed_*` over `min(|A₀|, σ.last)`, `NodeStartSpecR`/`rnBootPre` without `|A₀| ≤ σ.commit`,
`rnStopImage` without `a0 ≤ σ.commit` (and `wal.stopImage` without `i ≤ σ.commit`), then
`specRAt` over the crash image and `wp_proofC`'s `sorry` gone.

**Build after the pin bump (VM, 2026-11-24):** every server module up to `SnapApplyWalk` builds; the
only break is `SnapApplyWalk.lean:308` (`applySnapshot_walk`), at the guard's new code after
`<-toApply.notifyc`: it must read `s.consistIndex.ConsistentIndex()` (as `applyEntryNormal`'s
`tail_skip` does, `wp_ci_get hC γ ci b st Hp`, with the apply state's `Pci`/`Hci`/`Hinv`/`Hst`/`Hbe`)
and refute `k ≤ ciEff γ st.k` from a strict `hle`. So `applySnapshot_walk` and `wp_proof_snapM` take
`consistentIndex.ConsistentIndex.spec` (Link: `consistentIndex__ConsistentIndex` in
`EtcdServer__applySnapshot`'s line) and `specSnapM`'s `hle` becomes `<` (its callers' `ci ≤ g < k`).

### T4 round 4 (2026-11-24): `applySnapshot.wp_proofKeep` builds; the remaining steps scoped

**Built (VM, `fec7d8cf82`):** the server's `Link` and `Results` with the fork guard: `applySnapshot`'s
`specSnapM` (strict `ciEff < k`) and `specKeep`, both proved. `NewServer.wp_proofC` keeps its one
`sorry` (`NewServerCrash.lean`, the case `σ.commit < i`).

**What the five steps of "Proof plan after the guard" turn out to need** (read off the code, nothing
written yet). Each item is more than its line in the plan says:

1. **`applyAll`'s keep case is not only `applySnapshot.specKeep`.** After the guard, `applyAll` runs its
   whole tail at `k`: `applyEntries` (nil), `Trigger(k)`, both `notifyc` receives, `raftAdvancedC`,
   `snapshotIfNeededAndCompactRaftLog` (`specNoop`: disk = memory = applied = `k`, which `specKeep`
   gives), and the `msgSnapC` merge. The merge is reachable: the snapshot's `Ready` can also carry this
   node's election in a later term (`node.run` keeps stepping while a `Ready` is pending), so
   `m.GetTerm() == apply.raftTerm` can hold. With `ci > k`, `createMergedSnapshotMessage` takes its
   window branch (`replayConf != nil`, the bootstrap backend: `specKeep` leaves `replayConf`), which
   needs the payload's `replayTerms` facts (`replayImageMetadata`, `rnReplayJob γ terms rt n`), as the
   batch's merge does (`mergedCreate_window_replay`). **`rnApSnap` carries only `taReplayField`**, so
   `raftNode.start`'s snapshot hand-off must also give `rnReplayJob` for the snapshot payload
   (`terms = nil.appendEntries(rd.Entries)`, `raft.go:232-236`). The keep tail is then the batch's tail
   (`wp_proofBatch`, ~600 lines, its merge branch included) at `ms = []`, `ai = k`, with the payload's
   two-receive `notifyc` and its `srvFrozenAt`/`srvFrozenBelow` in place of `srvFrozenTerms`. Two ways
   to write it: a copy of that tail in a new `applyAll.specKeep`; or one proof, `specBatch` taking
   either no snapshot or a kept one with no entries. The second needs the run's keep arm to rebuild
   `specBatch`'s precondition at `A'` (as `run_job_body` does) and a receive lemma over either notify.
   The run's side is simple: in the window (`|A| < k ≤ |A₀|`) the ghost log stays `A₀`
   (`ghostOf_in`, `A' <+: A₀`), so `applyResR … A'` differs from `applyResR … A` only in Go's rows
   (`ai`, the term, `ep.confState`, `srvSnapState`, the cursor, `epReplayCfg`, whose second disjunct
   holds in the window).
2. **`rnRestartOk`'s `|a0| ≤ commit0`** feeds `rnRestartOk_winAbove` (the run's `hwin`) and
   `raftNode.start`'s `rnStopImage` (`rnRestartOk_a0_le`, two uses). With item 1 the run needs no
   `hwin` (`k ≤ |ghost|` is the keep case), and `rnStopImage`/`wal.stopImage` drop their commit bound
   (item 4), so the conjunct can go.
3. `replaySeed_*`: not yet read beyond its header (`replaySeed_facts` reads the replayed terms off
   the WAL's entries up to `|A₀|`, which may pass `σ.last`).
4. **`NodeStartSpecR`/`rnBootPre`'s `|A₀| ≤ σ.commit` is raft's.** It is the configuration point of
   raft's own `RestartNode.spec` (`a ≤ σ.commit`, `Spec/go_etcd_io/raft/v3/RestartNode.lean`), which a
   backend ahead of the WAL breaks (etcd hands raft the backend's conf state at `i`). Changing raft's
   spec is not needed: the server's membership is fixed (`srv_confAt_simple`: the configuration
   after any committed prefix is `Membership.simple cfg`), so the composition can give `RestartNode`
   the point `a' = min |A₀| σ.commit` (the conf state reports the same `m`; `confAt γ a' m` from
   `srv_confAt_simple` over the committed `A₀`). What then moves is the driver's view index:
   `nodeConfig ⟨a', m⟩`, not `⟨|A₀|, m⟩`. The conf entries in `(a', |A₀|]` come back from raft and
   are re-applied to raft (`ApplyConfChange` at or past the view's index) instead of skipped: the
   view's bridge (`NodeBridge`, `rnView`, `applyConfChange`) must accept that, over the same `m`.
   Then `rnStopImage` drops `a0 ≤ σ.commit` and `wal.stopImage` drops `i ≤ σ.commit` (whose
   consumers are the restart proofs: item 5).
5. `specRAt` over the crash image: `srvCrashImageAt_disk` without `hc`, then `wp_proofC` is
   `specRAt`'s instance in both cases (the proved case's pattern), and the `NewServer+C` Link entry.

**Size.** Item 1 is a new proof of about the batch tail's size plus a change to `raftNode.start` (its
snapshot hand-off); item 4 reaches the node bridge's view proofs. This is several sessions of work,
not one: the plan's "smaller" was against the regressing-ghost alternative (several thousand lines).

**2026-11-24, step 1 (`rnApSnap`'s replay terms): blocked on a raft law.** What the snapshot payload
must carry is `rnReplayJob γ terms rt k`: for a `MsgSnap` this node sent at the payload's term `rt`,
with `k < |a0|`, the payload's `terms` cover `|a0|` with `a0`'s last term. At a snapshot `Ready`
`raftNode.start` resets `terms` to `nil.appendEntries(rd.Entries)` (`raft.go:232-236`). Until now it got
the fact from `rnReplayState.empty` (`|a0| ≤ k`, i.e. `rnRestartOk_winAbove`), which a kept snapshot
(`k < |a0|`) breaks. The tool for the other case exists, `ReplayJob.lean`'s `rnReplayJob_of_history`
(the runs describe the durable state `S`'s entries above `k`, which after the reset they do: `S` is the
snapshot at `k` and `rd.Entries`), but its premise is raft's leader completeness through the node API:
`sentMsg … sm` (a `MsgSnap` at term `rt`, from this node) `⊢ ⌜DurAgrees S (a0.map toLE)⌝`, for `S` the
node's durable state at the `Ready` whose `HardState` term is `rt`, `a0` committed. No API law says
this: the raft proof has leader completeness at the protocol level (`TraceSimFacts.allFacts_leaderCompleteness`,
`TracedRaftStepRecvUT.leaderComplete_of`), and the API only `snapshotLeader` (`sentMsg_localSnapshotLeader`,
`snapshotLeader_terms_ne`). It is true of Go: a leader at `rt` holds every committed entry, and its log
at a `Ready` of term `rt` is its log at its election (a candidate's log does not change during its
term; a node elected in a later `Ready` of the same term was a candidate at this one). Without it the
fact is false of a follower: after a power loss its log can hold, at an index the backend applied, an
entry that a later leader overwrote (the overwrite applied before its WAL `Save`, `raft.go:240` before
`:264`).

The same law is what step 3 needs: after a crash the initial replay terms come from the WAL's entries
up to `σ.last`, which may hold such a stale entry at an index `≤ |a0|`, so `replaySeed_facts`'s
"`terms` give `a0`'s last term" is false without the same-term-leader premise.

**Next:** a raft API law, proved in the raft proof, roughly
`raftState γ id S ∗ isCommittedLogLb γ l ∗ snapshotLeader γ id S.hs.term ⊢ ⌜DurAgrees S l⌝` (or
in the form `rnReplayJob_of_history` takes, over the `Ready` whose hard-state term the leader's), with
its interface regenerated (`etc/api/raft.txt`). Then steps 1 and 3 discharge `rnReplayJob` by
`rnReplayJob_of_history`. Needs a decision: who proves it (raft-proof work), and its exact form.

**2026-11-24, step 3 (the configuration point `a' = min |A₀| σ.commit`): does not work; blocked on raft's
`RestartNode`.** Round 4's item 4 assumed that giving raft an earlier configuration point only makes the
conf entries in `(a', |A₀|]` re-applied to raft. Go does not re-apply them: `applyConfChange` calls
`s.r.ApplyConfChange(cc)` only when `shouldApplyV3` (`server.go:2078`), false at or below the
consistent index, so in the replay window raft's view stays at `a'`. The next conf entry `k > |A₀|`
then needs `node.ApplyConfChange.spec`'s `skippedIn γ l a' k` (`InvNodeRule.lean:594`): every conf
entry in `(a', k)` decided `.skip`. The ones in `(a', |A₀|]` were decided `.apply` (the server's rule
applies every v1 conf entry, `srvRule`; conf entries are not confined to the boot log, `ccBootOk`
only makes them no-op adds), so the premise is false. The view has to be at `|A₀|`, as etcd's
`bootstrap` makes it (the backend's conf state at `i`), so raft's `RestartNode.spec` must take
`a ≤ |l|` for a committed log `l` (the backend's, `confAt γ a m` already names it) in place of
`a ≤ σ.commit`. Inside the raft proof that premise is `RInv`'s `a ≤ commit` and its
`cfgFold … ((fp ++ log).take a) = some (stOf m)` (`RestartNode.lean:795-810`): the configuration is a fold of the node's
own log up to `a`, which a node whose log ends below `a` (`σ.last < |A₀|` after a power loss) does not
hold. Changing it means changing raft's dynamic-configuration invariant (the configuration point
ahead of the node's own log), not a local edit: a raft-proof design task of its own.

**State of the five steps:** step 1 needs the leader-completeness law (above); step 3 needs raft's
restart with a configuration point past its stored log (this entry); steps 2, 4 and 5 depend on them.
Nothing else landed this round; the last green build is `fec7d8cf82`.

## P11, P10: `etcd_safe`'s crash skeleton on `Robust`'s thread bound (2026-11-24, branch `etcd-safe-crash/2026-11-24`)

* **P11, the bridge.** Perennial (pin `b3f2fc48`) has `goose_dist_mixed_crash_adequacy_below` (the thread
  bound on the execution, `DistCrashNstepsBelow`), so no Perennial change was needed. `Net/Statement/
  DistCrashAdequacy.lean` gains the thread-bound forms beside the old ones (`CrashBootWpET`, `crashPreET`,
  `nodeStart_of_crashBootET`, `robust_of_dist_crash_adequacyT`; with the file extension `CrashBootWpGT`,
  `crashBootWpET_of_GT`, `robust_of_dist_crash_adequacy_fsT`), as `robust_of_distBootILT` for the all-stable
  bridge: an execution of `n` steps below `threads` threads runs at `threadBound = threads` and `max (n+1) lo`
  receipts. `robust_of_dist_crash_adequacy_etcdNet` (`etcdstart/NetExtsCrash.lean`) is restated over it:
  crashing machines `Net.CrashBootWpGT etcdCQ (etcdIdCrashRest C) threads lo bound`, their first generation at
  `threadBound = threads`, stable machines `Net.DistBootWpSLT threads lo bound`.
* `EtcdBootC`/`EtcdBootCBad`/`etcd_safe_of_boot` (`dist/TopLevelRobustness.lean`) at `threads := etcdThreads`,
  `bound := etcdSteps`, no receipt floor (`srvLevelK` and `2^28 - 1` gone), matching `etcd_robust.spec`.
* **P10.** `EtcdBootCBad`'s member obligation is from the generation's empty package state (`emptyPkgs`,
  which the crash gives back), not `True`. `etcdBootCBad_holds` (`dist/BootBad.lean`), proved from
  `serverBadWp`/`clientBadWp`/`nodeBadWp` (the three boot proofs' WPs factored out of `serverBootBad` &c.,
  which now apply them) and `crashBootBad_of_wp`; `etcd_safe_of_bootWF (Hctx) (HS : EtcdBootC)`. Same `Hctx`
  hypothesis as the no-crash side.

## Crash interim axioms (2026-11-24, branch `etcd-safe-crash/2026-11-24`)

Each reviewed by a fresh `axiom`-skill agent given the statement and the Go code; reports in
`notes/axiom-review/c-i{1,2,3}-*.md`. None is used by a proof yet.

* **C-I1** (`Proof/go_etcd_io/etcd/server/v3/storage/backend/CrashInterim.lean`, four axioms over the opaque
  `dbCrashKeep γ path Dl Dn` and `dbSyncs γ path`): `dbCrashKeep_new` (from `dbSyncs`, `bPath`, `dbHalf` and a
  fresh write transaction at the committed `D`: the record `(D, D)`), `dbCrashKeep_half` (the half lent to
  one atomic update; a change moves the fallback), `dbCrashKeep_close`, `dbCrash` (under the crash premise
  `BoltCrashWhole`, from the record, `crashed`, `crashRest … Dx` and the new generation's name claim at
  `path`: `fileAtF path D'` with `D' = Dl ∨ D' = Dn`, `crashRest … (i :: Dx)`). The lead's
  `dbDurLb γ D` is not needed: the record carries the fallback. Review: `_half` and `dbCrash` refuted as
  first stated, fixed (one-step lending; the name's commit in `dbSyncs`; `BoltCrashWhole` for torn
  `Truncate` sizes and FNV mixtures). **Open**: `dbSyncs`' producer (bbolt's persistent `NoSync`/
  `NoGrowSync` fields and the directory sync; until then the laws are vacuous) and `BoltCrashWhole`'s
  statement (a world premise for the owner, as `W1`); a closed database (defrag, the snapshot install)
  has no law.
* **`issues/bbolt-init-not-crash-safe.md`: not refuted.** The fork's `needsInit` covers a crash before
  `init`'s first sync; between its two syncs the model can tear both metas, `Open` fails, etcd's
  `newBackend` panics. Now `blocks-proof: yes`; C-I1 is restricted to opened databases. Proposed fork fix:
  `needsInit` also reinitializes a four-page file whose pages 2-3 are the first write's and whose metas
  are each zero or invalid.
* **C-I2** `bootstrapCrashContract.law` and **C-I3** `bootstrapLeftContract.law`
  (`Proof/go_etcd_io/etcd/server/v3/etcdserver/CrashInterim.lean`): **laws (`abbrev … : Prop`), not
  axioms**, because both are false of the pinned etcd (`bc2b5f4d0`: torn `Save`s read back, unsaved WALs
  restarted) and true only of the torn-`Save` fork `768ecf158`; each becomes an axiom when the pin moves
  (the fix's P0, with layer 1 re-proved over the fork's `Save`). C-I2 review: refuted as first stated
  (unguarded `γ`/`dir`/`id`; an unsaved WAL beside an applied backend), fixed (the deployment's names as
  hypotheses, as `bootPremiseR`; `γ.cl.bootLen ≤ σ.commit` added to `bootstrapCrashContract`). C-I3
  review: survives, suspect (`walAreaUnsaved` wider than `wal.Unsaved`: restate over the history; the
  opaque data-area disjunct removed, so only WAL leftovers are covered).
* **Findings for T3/T4/T7.** (1) An unsaved WAL beside a backend that applied the bootstrap batch is
  likely reachable with the fork's fix (raft hands out the committed bootstrap batch before its `Save`,
  etcd applies before `Save`, the backend commits on its timer; code reading, no Go test yet): the fix's
  fresh branch is then wrong; neither law covers it. A Go test and an `issues/` file are next; a fork fix:
  `DiscardUnsaved` only at consistent index 0. (2) `srvCrashImageAt` requires `γ.cl.bootLen ≤ i`, false of a
  crash after the first `Save` and before the backend's first commit (`i = 0`): `memberGen_crash.law` needs
  that case.

### The combined fork head and the decisions after the first reviews (2026-11-24)

* **Fork head for `etcd_safe`: `upamanyus/etcd` `goose-lean-crashfixes` @ `71295dd6d`** = the applySnapshot
  guard (`goose-lean-slicessort-on-fmtattrs-snapguard` @ `8aa40fd5c`) merged with the WAL torn-`Save` fix
  (`goose-lean-fmtattrs-tornsave` @ `768ecf158`), both on `bc2b5f4d0`, plus the directory sync after the
  database renames of defrag and the snapshot install (`nonissues/etcd-backend-rename-without-dir-sync.md`;
  decision (b) of the coordinator). Not bumped in `etc/goose.py` here: done at integration.
* **Which change makes each law true.** C-I2 (`bootstrapCrashContract.law`): the torn-`Save` fix (`ReadAll`
  drops an unfinished `Save`, `DiscardUnsaved` removes unsaved WALs, so a WAL with `bootLen ≤ σ.commit` reads
  as complete `Save`s); the applySnapshot guard is not needed by `bootstrap` (it is the raft loop's). C-I3
  (`bootstrapLeftContract.law`): the torn-`Save` fix's `DiscardUnsaved`. C-I1's name durability: the dir-sync
  change for the two renames; a fresh `bolt.Open`'s name is durable once `bootstrapNewWAL` syncs a directory
  (the model's `DirSync` commits every logged operation).
* **`dbSyncs`' producer (for T7, a law to prove once `dbSyncs` is a definition):** for etcd's three paths,
  from bbolt's persistent fields `NoSync = false`/`NoGrowSync = false` (`Inv/Bolt.lean`) and a commit lower
  bound covering the operation that made `path` name the database's inode: a fresh `Open` (covered by the
  WAL's first directory sync), defrag's and the snapshot install's renames (covered by the fork's new
  syncs). Not stated in Lean yet: `dbSyncs` stays opaque, so C-I1 is vacuous until T7 writes its definition
  and this law (the definition changes what the C-I1 axioms say: they are re-reviewed then).
* `BoltCrashWhole` (the opaque crash premise on `Q`): accepted by the coordinator as a trusted item of the
  final packet, like `W1`.

### Re-review of the restated set (2026-11-24, a fresh `axiom`-skill agent)

C-I1: `dbCrash` false of the model before the commit point (the new meta's bytes are crash candidates from
its `pwrite`) and `dbSyncs` unsound once produced (renames undo a persistent durable name): both fixed (the
record announces the commit in flight, `dbCrashKeep_announce`; `dbSyncs` split into persistent `dbOpts` and
exclusive `dbNameDur`, not returned by `_close`); `BoltCrashWhole` now takes the inodes it covers, still opaque
(to be defined for the owner packet); `_new`, `_half`, `_close` survive. C-I2 survives. C-I3 survives but is
too narrow (its new case is unreachable on one file system; the backend leftovers are what T3 must cover) and
depends on the WAL's whole-sector premise. Reports: `notes/axiom-review/c-i{1,2,3}-*.md`. The last C-I1 fixes
were not re-reviewed again.

### Third review of C-I1 (2026-11-25)

No panicking program; `dbNameDur` (path-indexed) would make `dbCrash` false once produced: removed. The
record now names γ's inode `i0` (`dbCrashKeep γ path i0 Dl Dn pd`, from `boltIno` at `_new`), `dbCrash` gives
`fileHoldsM i0 D'` under `Named V'.now i0` (the caller derives which inode `path` names from the file
extension's crash facts). `BoltCrashWhole` stays opaque, with the weak forms in its docstring (to be
defined for the owner packet). Open: the in-flight txid's receipt. Final C-I1: `dbCrashKeep_new`,
`dbCrashKeep_announce`, `dbCrashKeep_half`, `dbCrashKeep_close`, `dbCrash`; opaque `dbOpts`, `dbCrashKeep`,
`BoltCrashWhole`. `notes/axiom-review/c-i1-bbolt-crash.md`.

### Fourth review of C-I1 (2026-11-25)

No refutation. A stale-announcement gap fixed (`_close` only with nothing announced; `dbCrashKeep_clear` with a
fresh write transaction); `BoltCrashWhole` restricted in its docstring (open database, no extending write since
the last sync; the size part to move into the file extension); `dbOpts`' producer: `Open`'s postcondition. The
last fix is not re-reviewed. Final C-I1: `dbCrashKeep_new`, `_announce`, `_half`, `_clear`, `_close`, `dbCrash`.

### Checkpoint (2026-11-25, end of the crash-axioms session; branch `etcd-safe-crash/2026-11-24`)

**Done.** P11 (crash bridge on `Robust`'s thread bound) and P10 (`etcdBootCBad_holds`, `etcd_safe_of_bootWF`),
no axiom or sorry. C-I1 in Lean (`Proof/go_etcd_io/etcd/server/v3/storage/backend/CrashInterim.lean`), final
set: `dbCrashKeep_new`, `dbCrashKeep_announce`, `dbCrashKeep_half`, `dbCrashKeep_clear`, `dbCrashKeep_close`,
`dbCrash`, over the opaque `dbOpts` (persistent), `dbCrashKeep γ path i0 Dl Dn pd` (exclusive) and the crash
premise `BoltCrashWhole I`. C-I2/C-I3 as laws (`bootstrapCrashContract.law`, `bootstrapLeftContract.law`,
`Proof/.../etcdserver/CrashInterim.lean`), not axioms: false at the pinned etcd, true of the fork head
`goose-lean-crashfixes` @ `71295dd6d`. Four reviews of C-I1, two of C-I2/C-I3 (`notes/axiom-review/c-i*`).

**Open, for the next agent.**
1. Re-review `dbCrashKeep_close` (now only with `pd = none`) and the new `dbCrashKeep_clear` (the fix of the
   fourth review's stale-announcement gap): not reviewed yet.
2. Write `BoltCrashWhole` out as a definition: only while the file is an open bbolt database with no extending
   write since its last sync; a validating meta page equals the page's page-cache contents at some moment since
   the last sync (FNV-64 collision as an explicit probabilistic premise); check some `Q` refining `OsCrash`
   satisfies it; a stock-ext4 example in `examples/osfs/semantics/`. Move the size part (an extending
   `ftruncate` crashes to the old or the target size) into the file extension's `CrashFile` (a trusted change).
3. `dbOpts`' producer: in bbolt `Open`'s postcondition behind γ's ghost names (not an entailment from persistent
   field cells), with `UnsafeNoFsync = false` from the Go configuration. Until then all C-I1 laws are vacuous.
4. The in-flight txid's receipt: the fourth review found it backed (receipts are global); optionally carry it
   in the record (`announce` taking it).
5. C-I2/C-I3: become axioms only after the pin moves to `71295dd6d` and the WAL's layer 1 is re-proved over the
   fork's `Save`; C-I3 to be widened to the backend leftovers (T3) and restated over the WAL history
   (`walAreaUnsaved`); its dependence on the WAL's whole-sector premise to be stated.
6. Handed to another agent (not this session): the torn-`Save` fix's fresh-start hole (an unsaved WAL beside a
   backend that applied the boot entries) and the bbolt `init` fork fix. Done: "Torn-Save fix: fresh-start
   hole" below (fork head `goose-lean-crashfixes2` @ `d49d01a07`).
7. T4/T7 finding: `srvCrashImageAt`'s `γ.cl.bootLen ≤ i` excludes a crash between the first `Save` and the
   backend's first commit.
8. Not run: `etc/tcb-report.py --check` (needs a local full build; no result uses the new axioms, so the
   baseline should not move).

### Torn-Save fix: fresh-start hole (2026-11-25)

**The hole (tested).** The raft loop sends a Ready's committed entries to the apply thread before
it saves the Ready (`raftNode.start`, `server/etcdserver/raft.go:250-276` at `71295dd6d`), and raft
(synchronous storage writes) hands out the bootstrap conf changes as committed in the first Ready.
So the backend can commit members and consistent index `n` before the first `Save` is durable. A
crash then leaves an unsaved WAL beside an applied backend; `goose-lean-crashfixes` (`71295dd6d`)
discarded the WAL and bootstrapped fresh over that backend. No panic, members and raft's
configuration right, but the bootstrap entries are replayed at or below the consistent index, where
`applyConfChange` does not call `ApplyConfChange` (`server.go:2078`): `ep.confState` stays the
fresh snapshot's empty one, is written to the backend (`beHooks.SetConfState`), and every raft
snapshot the member makes and sends (`server.go:2158`, the merged snapshot `server.go:1013`) has
`ConfState{}`; raft v3.7's `restore` rejects a snapshot not naming the receiver, so a follower that
needs one from this member never catches up (liveness; no safety violation found: a follower sends
nothing before its first `Save` returns). Test: `TestBootstrapUnsavedWALAppliedBackend`
(`server/etcdserver/bootstrap_unsaved_applied_test.go`: a real `NewServer`, the first `Save` held,
the bootstrap entry applied and committed, the data dir copied as the crash image) at `730b7bf62`:

```
control:   {members:1 raftVoters:[6e17..] backendCS:[6e17..] snapshotIndex:33 snapshotCS:[6e17..]}
restarted: {members:1 raftVoters:[6e17..] backendCS:[]     snapshotIndex:33 snapshotCS:[]}
```

Fork-only (upstream has no `DiscardUnsaved`), so no `issues/` file.

**The fix (decision: discard the backend with the WAL).** `bootstrap` (`8ceb22f8d`): when
`wal.Unsaved`, remove `member/snap/db` (absent is fine) and fsync `member/snap`, then
`DiscardUnsaved`. Until its first `Save` completed the member sent nothing, so whatever the backend
applied (the bootstrap entries, or more if a leader's append was stepped before the first Ready) is
fetched again from raft. Order: backend first, so a crash in between leaves the WAL unsaved and no
backend, and the next start discards again (tested: the restart from that image matches the
control). For the laws: C-I2/C-I3's fresh case now holds a fresh backend too (no `beExist` leftover
from an applied boot); T3's "first start with leftovers" keeps only the pre-WAL leftovers
(`bootstrapBackend` before `bootstrapNewWAL`, consistent index 0).

**bbolt's init (`issues/bbolt-init-not-crash-safe.md`).** `upamanyus/bbolt`
`v1.5.0-init-crashsafe` @ `19e0771` (on v1.5.0 `e7a8b2d`, the version etcd's `go.mod` names): `init`
syncs the freelist and root pages before writing the metas; a writable `Open` re-initializes a file
of at most four pages whose every byte is zero or `init`'s and which is not `init`'s whole image
(covers before the first sync, between the two syncs, and the old single write's leftovers).
`TestOpen_InterruptedInit` fails at v1.5.0 (one case panics), passes with the fix. The etcd fork uses
it through `replace go.etcd.io/bbolt => github.com/upamanyus/bbolt v0.0.0-20261125003757-19e0771281fa`
in `go.mod`, `server/go.mod`, `etcdutl/go.mod`, `tests/go.mod`; `TestBackendOpensInterruptedInit`
(`server/storage/backend`) panics without it.

**Port to the verified bbolt: done (2026-11-25, P13):** `upamanyus/bbolt` `goose-lean-init-crashsafe` @ `ea5656d`
(on `7d335aa3`), pinned in `etc/goose.py`, `Open.spec` unchanged (`Open/InitPartial.lean`). What follows is the state before it. The proof verifies `upamanyus/bbolt` @
`ca88bb6a` (`etc/goose.py`), 17 commits past v1.5.0 (`git log v1.5.0..ca88bb6a`: the goose forms,
the bbolt#1311 fix, the two-sync `init` 3207bac and `needsInit` 42c80a7, the `Open` sync c5a6065,
the entry limit, the leaf split, ...). Its `init` already syncs in two steps; its `needsInit` accepts
only zero metas over a subset of the data pages, so the window between the two syncs stays open
there. The port is the widened check (every byte zero or `init`'s image, not the whole image; about
25 lines replacing `metasZero`), then `DB__init`/`Open`'s proofs and `SpecPlan/Spec/go_etcd_io/bbolt/Open.lean`.
Until it lands, the binary etcd runs (v1.5.0 + this fix) and the verified bbolt differ by those
17 commits, as they did with v1.5.0.

**Combined fork head:** `upamanyus/etcd` `goose-lean-crashfixes2` @ `d49d01a07` = `71295dd6d`
(snapshot guard, torn-`Save` fix, directory syncs) + `730b7bf62` (the test) + `8ceb22f8d` (backend
discard) + `d49d01a07` (bbolt `replace` and its backend test). Tests (go1.27.3): every package of
`server/etcdserver/...` and `server/storage/...` passes but `storage/wal`, whose whole suite runs past
`go test`'s 10-minute default (the byte-mix tests; the package neither imports bbolt nor changed since
`71295dd6d`), where the torn-`Save` tests pass (`TestTornSaveReadsAsNoSave`,
`TestSaveEntriesEmptyHardStateWritesState`, `TestUnsaved`, `TestRestartWithEntriesButNotCommit`);
`etcdutl/...` passes; bbolt `go test -short .` passes (`tests/failpoint` fails the same at v1.5.0: it
needs a gofail build).
Not bumped in `etc/goose.py`.

### C-I1 finished (2026-11-25, branch `etcd-safe-crash/2026-11-24`)

* **`BoltCrashWhole` written out** (a definition, still a premise on `Q`, `dbCrash`'s `hQ`): for a file of `I` whose
  size has not changed since its last sync and with nothing in flight past its end, a meta page of the crash image that
  validates (`boltMetaValidates`: magic, version, FNV-64a checksum, on the raw little-endian bytes, not importing
  bbolt's internal `Model/Meta`) is, on its 56 checksummed bytes, the slot as of one change (`valAt`): only the FNV-64a collision, as
  minibolt's P1. Satisfiable from every reachable state with a crash (`boltCrashWhole_exists`, over `Tests.durCrash`,
  moved from `P1Sat.lean` into `GooseLang/Ext/Fs/Tests.lean`).
* **The size part moved into the file extension** (trusted change, **pending the user's review**): `OsFile.szCrash`
  (the sizes a crash may leave: the synced size, an `ftruncate`'s/`O_TRUNC`'s target exactly, every size a `pwrite` or
  `fallocate` passed through) and `CrashFile`'s third size clause (with a change in flight, an `ftruncate`'s target).
  ext4 sets a truncate's `i_disksize` in one journal handle. Example `examples/osfs/semantics/data_truncate_size_exact.go`
  (indexed in `doc.go`; `data_resize_chunks.go` narrowed to `fallocate`), measured on the stock-ext4 configuration by
  `notes/axiom-review/fs-config/trunc-size.sh` (40 power losses, every size a target) and by the reviewer (a mix with
  appends, 40 more). Test `Tests.crash_trunc_size_exact`. It removes behaviours only: no proof constructing a crash
  broke but the tests' witnesses (`crashFile_of` takes the new clause, by default from `sz = f.size`/`f.sizeLo`).
* **`dbOpts`' producer**: `storage.OpenBackend.spec`'s post (an axiom) gains `⌜cfg.UnsafeNoFsync' = false⌝ -∗
  backend.dbOpts γ.db`; `dbOpts` moved to `backend/DbOpts.lean` (importable). Not yet in `OpenSnapshotBackend`'s spec
  (the snapshot install's reopen): for T7.
* **`dbCrashKeep_close`** now also takes (and gives back) a live write transaction begun at `Dn`, any pending changes
  (`wView Dn S G`; fifth review: suspect without it; sixth: survives, and proposed `wView` over `wr Dn` for defrag).
* Reviews: fifth (whole final set: no refutation, `_close` suspect, fixed) and sixth (`_close`: survives), in
  `notes/axiom-review/c-i1-bbolt-crash.md`. Final C-I1: `dbCrashKeep_new`, `_announce`, `_half`, `_clear`, `_close`,
  `dbCrash`, over `dbOpts` (opaque, produced), `dbCrashKeep` (opaque), `BoltCrashWhole` (defined).
* **Build**: a full VM `lake build` at `37a88a324f` (28052 jobs): every module built but one,
  `SpecPlan.Spec.PkgInit.go_etcd_io.etcd.server.v3.etcdserver.api.membership` (`failed to synthesize IsPkgInit …
  pkg_id.encoding.binary`), a generated SpecPlan package initializer that imports nothing this change touched (by
  inspection; not rebuilt at the base). Not done: interfaces (`etc/gen-interface.py etc/api/backend.txt`, new
  `DbOpts`) not regenerated (needs a local build); `etc/tcb-report.py --check` not run (axiom names unchanged).

## The WAL crash facts rest on `W1` (integration round 2, 2026-11-25, branch `etcd-safe-main/2026-11-24`)

**What rests on `W1`.** Every WAL crash fact `etcd_safe` uses comes from `walInv_crash` (the WAL tester's crash
lemma), which takes `W1 walCodec` as the crash premise (`etcdFsSem`'s `etcdCQ`, §Q2): C-I2's `walReadFacts σ` of a
crash image (`InvCrashImage.lean`, `bootstrapCrashContract.law`) and T5's `srvFiles`/`walReadFacts` at a new
generation (table above). None holds without it. `W1` today is the stronger statement of `W1.lean` (every frame a
fresh reader accepts after the crash came back as of one change); its target, the planned restatement
(`notes/wal-fsext-plan.md`, "W1's target"), is **no CRC-32C collision on the `Data` of a frame whose bytes under it
were zero**: the CRC does not cover a record's `Type`, so a frame written over another frame's stale bytes can come
back as a record of the stale type with a valid CRC (`nonissues/etcd-wal-record-type-outside-crc.md`), and only a
frame written over zeros is protected by the CRC alone. So under the target the proof also needs that **the WAL
writes every frame over bytes that are durably zero**.

**The torn-`Save` fix creates no frame over stale bytes** (checked by reading the fork at `e94f33b50`, `goose-lean-fmt1c-crashfixes`, the pin of branch `etcd-safe-main-pin/2026-11-24`; no
test written for this property). `WAL.Save` (`wal.go`, `Save`/`saveEntry`/`encodeState`) writes only by appending
through the encoder at its current offset: the entry records, then the state record (`encodeState`, the hard state
given, or `w.state` when it is empty and there are entries), then `sync` when `MustSync`, then `cut` past
`SegmentSizeBytes`; it never seeks back. The encoder's offset starts where `readAll` in write mode left it, and that
is where the fix moved the cut: the dropped entry records of an interrupted `Save` (`pending`) are cut with the tail
(`endOff = pendOff`, the CRC chain `pendCRC`), and the region from `endOff` on is zeroed (`fileutil.ZeroToEnd`:
`Truncate` then `Preallocate` to the old length) **and made durable** (`fileutil.Fdatasync`, `wal.go:723-729`)
before the encoder is created, and the directory synced (`wal.go:730-735`). So the next `Save`'s frames, written
where the torn `Save`'s entry frames were, lie over durable zeros, as the frames after an ordinary torn tail did
before the fix (the same zeroing, at `LastOffset`). The other places a frame is written: a new segment (`cut`: the
pipeline's `N.tmp`, created with `O_TRUNC` and preallocated, `file_pipeline.go:75-91`; its headers synced before
the rename to `.wal`, and appends after that sync over its preallocated zeros), and `Create` (a fresh temporary
directory, removed first if left; `DiscardUnsaved`, new in the fix, renames an unsaved WAL to that directory, which
`Create` removes). The one torn frame the WAL can still produce is `cut`'s `Truncate` at the file offset inside a
frame the page writer has not flushed: pre-existing, and excluded by `W1` as stated (`AsOfW.not_rz_window`, resize
zeros write no frame); under the target it is a frame over zeros too. Not checked here: `Repair` (not on the
member's path) and `ReleaseLockTo`'s renames (no frame written).

## 9b. T1's result (from branch `etcd-safe-walfix-p6`, numbered there §9) (2026-11-24, branch `etcd-safe-d6t1/2026-11-24`)

**Go.** `issues/raft-bootstrap-entries-kept-small-appends/bootstrap_torn_test.go` (copied into the raft
module root): 1, 3 and 5 members bootstrapped as etcd does (`NewRawNode` + `Bootstrap(peers)` on an
empty `MemoryStorage`), etcd's `raftConfig` (PreVote, CheckQuorum, `MaxSizePerMsg` 1 MiB,
`MaxInflightMsgs` 512), each `Ready` handled as doc.go says; member 1's first `Ready` torn at a random
prefix (entries kept, `HardState` and the rest dropped), restart with `NewRawNode` from its storage;
300 random schedules each (ticks, deliveries, drops, partitions, campaigns, proposals).
`TestBootstrapTornFirstReady` and `TestBootstrapTornAnyReady` (the latter: every member may also crash
before, after or in the middle of any later `Ready`) **pass** at the verified fork d2c16c5, upstream
`main` ae830f4 and v3.7.0: no index committed twice; member 1 rejoins as a voter of the whole
configuration once healed, unless every member lost its bootstrap `Ready` (always, for one member: a
single-member cluster whose bootstrap `Save` is torn never elects again; liveness). Measured in
`TestBootstrapTornAnyReady`: 47 torn **later** batches held bootstrap conf entries (a member whose first
`Save` was torn gets the rest of the bootstrap log in a later batch), and 13 torn batches kept entries
above a nonzero stored term; both are outside the premise the lead chose, and both were safe.

With `MaxSizePerMsg` 1 the same setting is **unsafe**: `TestRestartWithPartOfBootstrapEntries` (3
members, two keep only index 1 of their bootstrap batch) commits two entries at index 3: a member that
lost its bootstrap `HardState` commits the bootstrap log one entry per append, applies a prefix of the
bootstrap conf changes, and elects itself in that prefix's configuration. Recorded as
`issues/raft-bootstrap-entries-kept-small-appends.md` (`blocks-proof: no`: etcd's 1 MiB covers its
bootstrap log). So "a torn bootstrap batch is harmless" holds for etcd only because an append carries the
whole bootstrap log, a fact about `MaxSizePerMsg` and the peers' contexts that raft's proof never uses.

**Lean: `readyCrashTorn.law` is not provable as stated** (by reading the definitions; no proof attempted):

1. *The bootstrap disjunct.* `raftState`'s body (`ownDurGhost`, `Protocol/GhostState.lean:3119`) carries
   `durI1 γ S S.wcommit` (`:3048`): in a dynamic cluster (every node-API cluster with a `confAt`, so
   etcd's: `RestartNode.lean:406`) no two conf entries of the log lie at or above `wcommit`.
   `raftTorn RaftState.init es k` has `wcommit = 0` and the first `k` bootstrap conf entries: false for
   `k ≥ 2`. And `RestartNode.spec` restarts only at `γ.bootLen ≤ σ.commit`
   (`Spec/go_etcd_io/raft/v3/RestartNode.lean:93`), so such a state could not be restarted anyway; making
   it restartable is a new protocol argument that must use `MaxSizePerMsg` ≥ the bootstrap log's size
   (the Go test above shows it false otherwise).
2. *Entries above the durable term.* `durPers` (`:2963`) bounds every log entry's term by `S.term`
   (`:2970`). A batch that raised the term (a follower's first append from a new leader: one `Ready`
   with the new `HardState` and entries of the new term) torn keeps entries of a term above
   `st.durable.term`, and `raftTorn` keeps the stored term (it must: `StorageHolds` reads the state
   record). The no-conf-entry premise does not exclude it; Go reaches it (13 runs above).
3. *No torn content in `readyEnter`.* The law's only source for the batch is `readyEnter … st st' ms`,
   whose crash half (`readyEnterCrash`, `InvApi.lean:2721`) is a wand entering the whole of
   `st'.durable`; the facts a torn state needs (the entries' records, `batchOk`'s `durPers` of the batch)
   are inside it. A torn law needs a third conjunct of `readyEnter`, built by `RawNode.Ready`'s proof from
   a new protocol lemma (`raft_crash_torn` beside `raft_crash_enter`, `Protocol/Enter.lean:2302`), i.e.
   raft's API and its `Ready` proof change, not only a defs-tier law.

**Minimal restatements, and the recommendation.**
* (R-a, recommended; Q1 (a)) Delete `readyCrashTorn.law`: fix the WAL fork so that a torn `Save` reads as
  no `Save` (every `Save` with entries ends with a state record; `ReadAll` drops entry records after the
  last state record), and have etcd bootstrap again (`StartNode`) when the WAL holds no state record (a
  crash between `wal.Create` and the first `Save`, or a torn first `Save`): raft's state is then
  `RaftState.init`, `nodeBoot` is persistent, and the existing `nodeCrash` covers it. Without the second
  half, etcd's restart after a crash before its first `Save` (`haveWAL` true, empty storage) calls
  `RestartNode` at `σ.commit = 0 < bootLen`, which `RestartNode.spec` excludes, torn or not.
* (R-b) Keep a torn law for later batches only: premise `(∀ e ∈ es.take k, ¬ IsConfEnt e ∧ uint.Z e.Term' ≤
  uint.Z st.durable.term)`, plus obstacle 3's API change (sizing: the note's 600-1200 lines, unchanged).
  Not usable for etcd as is: etcd's WAL can tear a term-raising batch (obstacle 2), so T2 could not
  discharge the premise; removing it needs `durPers`'s term bound weakened (new Leader-Completeness
  reasoning: a restarted node's log may run past its term).

## 10. The torn-`Save` fix (Q1 (a)): Go done, plan for the Lean (2026-11-24, branch `etcd-safe-walfix/2026-11-24`)

**Where the code lives.** One fork pin carries everything: project `etcd` of `etc/goose.py` (rev
`bc2b5f4d0`, upamanyus/etcd branch `goose-lean-fmtattrs`) translates the WAL with its bodies over
`fsExt` (since 2026-11-15; `goose-lean-walfs2`'s `8c28a4296` and `goose-lean-walfs3-fp9`'s `d3feef9bc` are
ancestors of `bc2b5f4d0`, checked with GitHub's compare) and the server. Project `etcd-wal` (`WalTester/`)
has no pin: it translates the tester in `examples/etcd/wal` and imports the `etcd` project's
translations. So the change flows through one fork branch, one `rev` in `etc/goose.py` and the
pseudo-version in `examples/go.mod`/`go.sum` (`notes/wal-fsext-fork/bump-go-mod.sh`).

Fork branch **`goose-lean-fmtattrs-tornsave`** (upamanyus/etcd), one commit on `bc2b5f4d0`:
`768ecf158` "wal, etcdserver: a Save a crash interrupts reads back as no Save" (wal.go +65/-6, new
`unsaved.go`, bootstrap.go +10, two test files).

**Go behavior before (at `bc2b5f4d0`).**
* `WAL.Save` writes the entry records, then `saveState(st)`, which writes **nothing** for an empty
  `HardState` (`raft.IsEmptyHardState`): every `Ready` whose `HardState` did not change (a leader
  appending proposals, a follower's append that moves no commit) is a `Save` of entry records only.
  `raft.MustSync` is true whenever there are entries, so such a `Save` is synced (or cut, which syncs).
  Commit-only `Save`s (no entries) may stay unsynced.
* `readAll` applies every decoded entry record (truncating the log at a lower index), and in write mode
  zeroes the tail from the end of the last valid record. A crash in a `Save` after its entry records
  (a kill once the page writer has flushed, a power loss before the fsync) restarts with them under the
  previous `HardState`: issue `raft-commit-lost-with-entries-kept`. A torn *conflicting* append even
  overwrites earlier, durable entries in the read (shown by `TestTornSaveReadsAsNoSave` before the fix:
  `2/2 B` replaces `1/2 b`).
* `bootstrap` takes the restart branch as soon as `wal.Exist` (`bootstrap.go:77`): a crash between
  `wal.Create` (in `bootstrapNewWAL`) and the first `Save` restarts raft with `RestartNode` on an empty
  log and no configuration.

**The design, as implemented** (refined from the lead's (1)-(3)):
1. `Save` with entries always ends with a state record: `st`, or the current `w.state` when `st` is
   empty (a new `encodeState`; `saveState`, which skips empty states, stays for `cut`'s header and for
   commit-only `Save`s). After `Create`, `w.state` is the empty `HardState`, so a state record may be
   empty; it still counts as a record.
2. `readAll` holds decoded entry records in `pending` and applies them (the old code, unchanged) when
   **any** later record arrives; at the end the trailing entry records are dropped. In write mode the
   tail is zeroed and synced from the offset before the first dropped record, and the encoder continues
   the CRC chain from before it (`pendOff`, `pendCRC`), so the next `Save` writes over them; `w.enti`
   counts only applied entries. "Any later record" rather than "a later state record": the same for a
   WAL the fork writes (a `Save`'s entry records are always followed by its own state record, and all
   records of one `Save` are in the tail: `cut` runs after the state record), and simpler to state:
   *a WAL reads as its records with the trailing run of entry records removed*.
3. `wal.Unsaved(dir)`: read from the first segment (`0-0`), no state record, no snapshot record above
   index 0, no entry record followed by another record (it reads `walFresh`). `wal.DiscardUnsaved(dir)`:
   if so, rename `dir` to `dir.tmp` (Create's temporary directory, which `Create` removes) and sync the
   parent; one atomic step, after which `Exist` is false. `bootstrap` calls it before
   `bootstrapBackend` and clears `haveWAL` when it discarded; an unreadable WAL is kept (the restart path
   reports it as before). A WAL with a snapshot record and no state record (a joining member that crashed
   between `SaveSnap` and its first `Save`) is not unsaved: today's restart path, outside `etcd_safe`'s
   static cluster.

**Soundness checks (by reading; the tests below exercise 1-3).**
* *Nothing is acknowledged from a `Save` before its fsync.* Raft v3.7 self-acks a leader's entries only
  after persistence (on `Advance`, `stepsOnAdvance`); a follower's responses go out after `Save`
  (`etcdserver/raft.go`, the `!islead` branch); a leader's pre-`Save` sends are appends and heartbeats,
  not acks. So a torn `Save` is a crash before the `Save`, a case raft's crash law already has
  (`nodeCrash`).
* *Every `Save` with entries is synced* (`MustSync` with entries; `cut` syncs), so only the last one can
  be torn; unsynced commit-only `Save`s write only a state record, whose loss is covered by
  `StorageHolds` (a stored commit in `[wcommit, commit]`).
* *Snapshots*: `SaveSnapshot` is synced and writes no entry; the raft loop's `SaveSnap` precedes its
  `Save`, so a torn `Save` after it is the existing "crash between `SaveSnap` and `Save`" case.
* *The apply thread receives a `Ready`'s committed entries before its `Save`* (`r.applyc <- ap`), so after
  a torn (or skipped) `Save` the backend can be ahead of the WAL: finding 2, unchanged. For the first
  `Ready` this means a re-bootstrap after a torn first `Save` can meet a backend holding the applied
  bootstrap conf changes (consistent index `n`): T3 must cover it (finding 3 grows by this case).
* *Force-new-cluster* (`AppendAndCommitEntries`, `Save(&HardState{}, ents)`) now writes the read
  `HardState` after its entries: the same durable meaning.
* *Not upstream-compatible as is*: a WAL written by an earlier etcd may end with a synced, acknowledged
  entry-only `Save`, which the new `ReadAll` drops; an upstream version needs a format marker (a new
  record type, or a version in the metadata). For the fork every WAL is written by the fixed code.

**Go tests** (go1.27.3, `GOWORK=off`, in `server/`):
* `server/storage/wal/torn_save_test.go`: `TestTornSaveReadsAsNoSave` (four torn batches, two
  overwriting index 2; the read keeps the last full `Save`, and a later `Save` with an empty `HardState`
  writes over the torn records), `TestSaveEntriesEmptyHardStateWritesState`, `TestUnsaved` (created, torn
  first `Save`, first `Save`, state only, snapshot; `DiscardUnsaved` then `Create` again), and
  **`TestRestartWithEntriesButNotCommit`**: raft's scenario with five `RawNode`s (PreVote,
  CheckQuorum), node 1 persisting every `Ready` to a real WAL, its crash a `Save` with the entry
  records written and synced and no state record, its restart `Open`+`ReadAll` into a fresh
  `MemoryStorage`. **Fails without the wal.go change** exactly as the issue (`expected "1/4 EntryNormal
  \"y\"", actual "2/4 EntryNormal \"\""`, index 4 committed on nodes 3 and 1); passes with it (node 1
  restarts at index 1, node 2 rejects its pre-vote). `TestTornSaveReadsAsNoSave` and
  `TestSaveEntriesEmptyHardStateWritesState` also fail without it.
* `server/etcdserver/bootstrap_unsaved_test.go`: **`TestBootstrapUnsavedWALBootstrapsFresh`**: a
  single-member new cluster; the first `bootstrap(cfg)` creates the WAL and the backend; "crash" (close,
  no `Save`); the second `bootstrap` must take the fresh branch (`haveWAL` false, one peer: `StartNode`);
  after a `Save` of the bootstrap batch the third takes the WAL (commit 1, one entry). **Fails without
  the bootstrap.go change** (the unsaved WAL taken as a saved one; no peers); passes with it.
* Suites: `go test ./etcdserver/ ./storage/ ./storage/schema/ ./storage/backend/` pass; `etcdutl`'s
  `go test ./...` (snapshot restore and migrate write WALs) passes; `go test ./storage/wal/...
  -skip TestWALByteMix` passes after two existing tests were updated in the same commit:
  `TestRepairWriteTearLast` (its 1024-byte cut now keeps 20 one-entry `Save`s, not 40: each also
  writes a state record) and `TestWALTypeTearStale` (it pinned the misread of
  `nonissues/etcd-wal-record-type-outside-crc.md`: a torn state record whose Type byte reads as
  `EntryType` replaced the committed entry 2; now that record and the batch's entry are trailing entry
  records, dropped, and entry 2 reads as written). `TestWALByteMix` (failing by design: synthetic
  stale-byte Type tears, `nonissues/etcd-wal-record-type-outside-crc.md`), `-short`, same 8,563,550
  images at `bc2b5f4d0` and with the fix: wrong content stale+0 808 → 321, stale-shifted 50 → 52 (all of
  the known class: a Type byte outside the CRC, `03`→`05`, a state record read as a snapshot record;
  the fork's `O_TRUNC` excludes the stale bytes it needs), 0 over zero old bytes as before.

**Phase 2 (Lean): the plan, with sizes (rough Lean lines).**

| step | what | files | size |
|---|---|---|---|
| P0 | push done; `etc/goose.py` project `etcd` `rev` → `768ecf158` (comment: this section); `examples/go.mod`/`go.sum` (`bump-go-mod.sh`); `etc/goose.py --project etcd`, `--check`. Translations that change: `wal.lean` (`readAll`, `Save`, new `encodeState`, `Unsaved`, `DiscardUnsaved`: `wal.toml` translates `*`), `etcdserver.lean` only if `bootstrap` is translated (today names-only: its contract is `bootstrapContract`/`bootstrapCrashContract`) | `Code/`, `GeneratedProof/` | generated |
| P1 | `Save`: the state record with entries (`encodeState` split off `saveState`); the history op `.save h es` keeps its meaning (`phsNext` of an empty `h` and of `w.state` agree) | `WAL__Save`, `WAL__saveState*`, `SaveRecs`, `SavePure`, `SaveAbs` (≈2,000 lines today) | 150-300 |
| P2 | the crash image: `walImg` loses its torn disjunct (`I = H.take j` only; a strengthening of the proved crash law, no trusted text added: `walImg` is the statement's vocabulary in `GooseLang/Ext/AbsDisk/Impl.lean`); the record-level image keeps "records of `H.take j`, then a prefix of operation `j`'s entry records", which the read now drops | `TailCrash*`, `Crash`, `CrashPure`, `WalEncSegsImg`, `WalEncSuffix`, `WalHistLemmas` (`walImg_*`) | 400-800 |
| P3 | `readAll`: the `pending` buffer, the flush at any non-entry record, the cut point (`pendOff`, `pendCRC`), `enti` from applied entries; the fold lemma "decoded records with the trailing entry run removed" | `WAL__ReadAll` (1,901), `ReadAllInv`, `ReadAllLoop`, `ReadAllPend`, `ReadAllReg*`, `ReadAllEnd`, `ReadAllZero`, `ReadAllTail`, `ReadAllWF*`, `WalEncFold` (≈8,000 ReadAll lines today) | 800-1,500 (the largest) |
| P4 | `Unsaved` (a decode loop like `validSnapshotEntries`) and `DiscardUnsaved` (a directory rename and `syncDir`, as `Create`'s `renameWAL`): specs (true ⇒ every crash image reads `walFresh`; after the discard, `wal.bootRes`'s "no WAL, possibly `wal.tmp`") and proofs | new `storage/wal/Unsaved*.lean` | 600-1,200 |
| P5 | the server: `bootstrapCrashContract` and `bootstrapContract` gain the discard branch (a crash image whose WAL is unsaved boots the fresh branch); `memberGen`'s first-start disjunct reached from such an image; **delete** `raftTorn` and `readyCrashTorn.law` (`MemberGen.lean`); T1 (600-1,200) is gone and T2 loses its torn case; T3 covers the new leftovers (`wal.tmp`, a backend with the applied bootstrap batch) | `MemberGen.lean`, `InvCrashImage.lean`, `NewServerCrash.lean`, `WalApi.lean`, `InvBoot.lean`; #34's stage 5 if it proves `bootstrap` | 300-600 (+T3) |
| P6 | the WAL tester: Go `walImgs` (`examples/etcd/wal/ref.go:200`) drops the torn images (its `k` loop); its Lean (`walImgs.lean`, `RestartPure`, `ReadsBack`, `checkRestart`); rerun its Go crash tests | `examples/etcd/wal/`, `WalTester/Proof/.../wal/` | 150-400 |
| P7 | interfaces (`etc/gen-interface.py`), `etc/tcb-report.py --check` (no axiom change expected), the issue files' `blocks-proof:` (yes once D6's proof uses the fork fix) | | — |

Total about 2,400-4,800 changed lines, net of T1 and T2's torn case it saves; P3 is the critical path
and P2/P4/P6 can run beside it once P0 lands. The upstream-report candidate is recorded in the two
issue files' `## Fix` sections (an etcd fix, with the format caveat above); an etcd-side issue file of
its own (the WAL keeps a torn `Save`'s entries, with `TestRestartWithEntriesButNotCommit` against the
real WAL) is the natural report if the lead wants one.

### Phase B progress (P6, branch `etcd-safe-walfix-p6`)

- 2026-11-24: E0 (`WalNorm.lean`), E1 mostly written (not compiled), E3's pure core begun
  (`WalEncFoldPend.lean`). **Hard stop**: `encodeState` of an empty `w.state` needs `proto.Marshal` to
  return a non-nil empty slice, which `proto.MarshalPb.spec` (trusted) does not say; write-up and the
  proposed change in `notes/wal-p6-handoff.md`, "The hard stop".
- 2026-11-24 (session 2): the coordinator's answer applied (`proto.MarshalPbNonNil.law`, the
  undischarged non-nil fact; `walStIn` for `w.state`). Compiled bottom-up through `WalEncFoldPend`
  (**E3's fold lemma `readAllFoldP_append`**), `Abs`, `Handle`, `Inv`, `SaveHandle`, `saveState`. E2's
  design settled (`notes/wal-p6-handoff.md`, "E2 settled"): `PendStop` in `CrashTo` and `tailStop`,
  ghost image `d.H.take j`, W1 needed for the pending-tail crash. Next: `CrashPure`/`TailCrash*`.
- 2026-11-25 (session 3): **E2 compiles** (the crash image a prefix of `d.H`, `PendStop`, `LastDec`); W1 for a
  pending run (`pendStop_transfer`, used for a repaired tail); E3's pure layer (the running decode, its end,
  `readAllFoldP_wal`, `readAll_success` over the new fold); `VsePure` over normalized histories; the
  release/open positions invariant under normalization. Left: `WAL__ReadAll` (E3 proper), `TailPend` with a
  pending run, `RepairReg` (E4), then `Save`/`encodeState`/laws and the rest (`notes/wal-p6-handoff.md`,
  "Session 3").
- 2026-11-25: the hard stop resolved: Upamanyu approved (#8, 00:38Z) `proto.MarshalPb.spec`'s post
  `⌜l ≠ null → d ≠ slice.nil⌝` (trusted text, this one change); `proto.MarshalPbNonNil.law` deleted, the
  `ZeroStLaw`/`walStMarsh` proofs take the spec.
- 2026-11-25 (session 4): **E3's `WAL__ReadAll` loop** over `pending` (`02067e4964`, `f8518a494c`): the
  forward-determinism plan (`DecReach`: `Reach`, `reach_det`, `reach_files`; `RdLoopP`; `rdLoopP_eof_wal`:
  `pendOff = wr`, `pendCRC` the chain's CRC), the flush as an inline range loop, the write-mode exit's
  `endOff`/`endCRC`. Left in the file: `ZeroToEnd`'s zero word at `wr` with a pending run (item 2, `TailPend`
  with a pending run) and `w.state`'s provenance (`CloneStLaw`).
- 2026-11-25 (session 5): item 2 (`TailPend` := `RepOld`; **premise removed** from our `ZeroToEnd.specWalTail`:
  the zero length word at `wr`) and `WalPbIn.CloneStLaw` (proved for raftpb over `proto.ClonePb.spec` and
  `proto.MarshalPb.spec`; no axiom): `WAL__ReadAll` builds. `wal.Link` regenerated; it fails only in
  `RepairReg` (E4: `Repair` truncates at `wr + |pending run|`, the specs `*.specRepTail` and
  `walTail_truncSup` to generalize; `notes/wal-p6-handoff.md`, "Repair with a pending run").
- 2026-11-25 (session 5, later): E4's `Repair` with a pending run done (truncate at `LastOffset` ∈ `[wr, size]`,
  the run kept; fsync and put-back by the pending token, the synced layout `TailPend` past a run; our specs
  `os.File.Truncate.specRepTail`/`fileutil.Fsync.specRepTail` restated, `os.File.Truncate.specAu`'s closure
  widened, all ours and proved); `WAL__Save` over the normalized op. **`wal.Link` builds** (real `lake build`,
  kernel-checked); its axioms (`#print axioms` of all 254 linked results) are exactly the
  `wal-fsext.txt` baseline, no `sorry`. `etc/tcb-report.py --check` itself needs a full build of the
  worktree (965+ stale modules of other parts), not run. Left: the WalTester consumers of `CloneStLaw`,
  `Unsaved`/`DiscardUnsaved` (new functions, no spec yet), E5.
- 2026-11-25 (session 5, end): WalTester over `CloneStLaw`/`ZeroStLaw` (its Link regenerated, `Adequacy`);
  its `TopLevelRobustness` builds. **Hard stop at P4**: `DiscardUnsaved`'s post (no WAL at `dir`) is
  unreachable in the trusted abstract disk (no step removes a WAL, a crash never drops a named one); two
  steps proposed (`"WalUnnamed"` at the rename, `"WalDiscard"` at the parent's fsync), with the minimal
  program and the real code: `notes/wal-p6-handoff.md`, "The hard stop: `DiscardUnsaved`". `Unsaved`
  needs no semantics change (its spec proposed there).
- 2026-11-25 (session 6): **`Unsaved` specified and proved** (`Spec/.../wal/Unsaved.lean`, `Proof/.../wal/Unsaved.lean`,
  pure `UnsavedDefs.lean`; linked as `walfs.wal.wp_Unsaved`, no new axiom): `true` ⇒ a WAL at `dir` whose history
  is blank (`walBlank`: `Save`s of nothing, snapshots at index 0), prefix-closed (`walBlank_take`, every crash
  image). `walInv_openAll` also returns the step bound `⧖ |H|` (the first segment's sequence below `2^64`).
  **`DiscardUnsaved`: the approved order relaxation ("lower bounds read while present") is not enough**:
  `bootstrap` re-`Create`s the WAL in the same generation after the discard, so a persistent fact of the
  discarded WAL (`walNamed`, `walSyncedLb`) would read as a fact of the new one (`walGhost_raiseNamed` would
  name a WAL that a crash may still drop). The facts need the WAL's incarnation.
- 2026-11-25 (coordinator's decision): incarnations go in a follow-up **P6b** (`notes/wal-p6-handoff.md`,
  "P6b"), with the tester's torn-free `walImgs` (d6 plan's P6). **`DiscardUnsaved` stays unspecified in P6's
  landing**: P5's owner (`bootstrap`'s discard branch) needs its spec from P6b. P6 otherwise done:
  `issues/raft-commit-lost-with-entries-kept.md` `blocks-proof: yes` (the fork fix in `## Fix`); no interface
  step (removed on `lean`); ready for the full build, `tcb --check` and the gates.
- 2026-11-25 (coordinator-E, #50): P6 stays off `lean` (the one `etcd_safe` packet). Re-pinned to `e94f33b50`
  (`goose-lean-fmt1c-crashfixes`; its WAL identical to `2bd3048d7`'s): no WAL proof changes; `bootstrap`,
  `applySnapshot`, `OpenSnapshotBackend` bodies change (integration round 2). W1: the crash facts rest on it
  alone; no `Save` frame over stale bytes (`notes/wal-p6-handoff.md` START HERE).


### P8 progress (T5, branch `etcd-safe-p8`; `notes/wal-p8-handoff.md`)

- 2026-11-25 (session 1): the T5 lemmas are built. `storage/WalCrashRead.lean` proves I1-I4 of any read
  `walRead I` from `walIdxLe (2^61-1) I` and `walCommitLe I`, and that both conditions pass to prefixes.
  `storage/wal/CrashS.lean` adds the crash view with whole operations (`walCrashWalS`, `walImgS`) and its keep
  lemma, plus **`walInv_crashS.law`** (statement only). `storage/WalRecsCrash.lean` adds `walFilesC` and
  `walFilesC_crash`. `etcdserver/SrvCrash.lean` adds `walReadFacts_of_read`/`_of_take`, `srvFilesC` and
  `srvFiles_srvFilesC`. No axiom and no `sorry`.
  Three proposals to T2/T4 are in the handoff: the crash image takes `srvFilesC`, because a crash keeps the
  abstract synced mark; T2's crash callback returns `j` and a wand from `walRead … = some σ`; and T2's
  invariant keeps `walIdxLe`/`walCommitLeFrom`.
  One P6 change discharges the law: `crashTo_start`/`CrashGood`/`walCrash_pure` return `walImgS`, which
  they already construct.
- 2026-11-25 (session 2): the coordinator's decisions (1)-(3) are done as commits on `etcd-safe-p8`. (1)
  `8244ae66c1`+`1dce32d84a`: `walCrashWal` is over `walStCrashS`, so `walInv_crash` gives whole-operation
  images and `walInv_crashS.law` is gone (pushed alone first, for P6b). (2) `cb9d0ce180`: `srvFilesC` in
  `srvCrashImageAt`, `bootstrapCrashContract` and C-I2 (copies of `etcd-safe-crash`'s files). (3)
  `64aa0b94eb`: T2's crash law over `walRecsH_crash`, with `HistReadOk` (per-prefix `walCommitLe`) in
  `rnDurBodyK` and `walReadFacts σ` in the post (copies of `etcd-safe-d6t2`'s files). All of it builds, with
  no axiom and no `sorry`. Left for T2: maintain `HistReadOk` in its steps and at allocation.
## T6: the snapshot directory across a crash (design, 2026-11-24, branch `etcd-safe-d6t6/2026-11-24`)

**What the directory holds at this pin** (fork `8c28a4296`, `server/etcdserver/api/snap/`): only database
snapshots `<index>.snap.db` and `tmp*` temporaries. There is no `SaveSnap`/`Load`/`LoadNewestAvailable`:
`snapshotter.go` has `New` and `ReleaseSnapDBs` only; the raft snapshot lives in the WAL's snapshot record
and the backend. `bootstrapSnapshot` (`bootstrap.go:211-252`) removes `tmp*`, `db.tmp*` and `*.snap` files at
every start.

**etcd's crash handling, read at the pin: safe.** `SaveDBFrom` (`db.go:39-99`): `CreateTemp(dir,"tmp")`,
copy, `Fsync(f)`, `os.Link(tmp, <i>.snap.db)` (never replaces: `ErrExist` keeps the old one and syncs the
directory again), `Remove(tmp)`, `fsyncSnapDir(dir)`, then returns; the receiver processes the `MsgSnap` (and
the WAL's snapshot record is written) only after. So a `.snap.db` the WAL can name is durable, whole, under
its name. A crash before the directory sync leaves (a) nothing, (b) the `tmp*` (removed at the next start), or
(c) the linked name, whole (the file was synced before the link). `ReleaseSnapDBs` (`snapshotter.go:45-78`)
removes `.snap.db` files below the snapshot index with no directory sync: after a crash a removed file may
**reappear**, harmless (it is below the applied snapshot; the next `ReleaseSnapDBs` removes it again;
`DBFilePath` looks up by exact index). Nothing for `issues/`.

**Why the lemma cannot be stated over today's `snapDirInv` alone** (two gaps, both in a trusted vocabulary):
1. *Durability is not recorded.* `snapDirInv`'s files are `backend.fileAt (snapDBPath sd i) D` (the name's
   claim naming an inode whose bytes hold `D`), with no claim that the bytes and the name's entry are
   synced. The new generation can keep a file only if it was durable, so the invariant has to say so:
   `SaveDBFrom`'s axiom (`Spec/.../snap/Snapshotter__SaveDBFrom.lean`, trusted) puts a file into `M` only
   after its two syncs, which is what Go does, but its post (the invariant) does not carry it.
2. *No crash disjunct.* The invariant is `inv snapDirN (snapDirInv …)` over the old generation's file
   ghost state; after a crash its contents must be taken out and the invariant closed, which needs the
   WAL's shape (`walInv`: `body ∨ crashed L ∗ walCrashTok`). `snapDirInv` is sealed (`@[no_expose]`) and
   is the vocabulary of three axioms (`SaveDBFrom`, `ReleaseSnapDBs`, `storage.Release`): changing its
   body is a trusted change.

**Proposed trusted change (packet to write after the lead's go-ahead):** `snapDirInv`'s body becomes
`snapDirIs p γd ∗ ((∃ M E, … as today, each file `fileAtDur` …) ∨ (crashed L ∗ snapCrashTok γd))`, with
`fileAtDur path D` = `fileAt path D` plus "every byte durable and the name's entry durable" (the file
extension's durable view, as `fileStart`/`osShared`'s logged entries); the axioms' statements unchanged
(they hold the invariant, and inside one generation the crash disjunct is excluded by `notCrashed`).
Removed files are not tracked (their reappearance after a crash leaves `M` unchanged).

**The law (statement, `Proof/.../rafthttp/SnapDirCrash.lean`, to write once the shape above is decided):**
```lean
abbrev snapDir_crash.law (Q : Fs.OsState → Fs.OsState → Prop) : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Fs.Hist) (R : Fs.Roots) (D : List Ino) (sd : GoString) (γd : GName)
    (img : w64 → backend.Data → IProp GF) (Rm Rm' : w64 → IProp GF),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    ⊢ (letI : HeapGS .hasLC GF := ⟨G, L⟩; inv snapDirN (snapDirInv sd γd img Rm)) -∗
      snapCrashTok γd -∗ crashed (hC := L.goose_crashGS) -∗ □ (∀ j, Rm j ={⊤}=∗ Rm' j) -∗
      Fs.osSharedInv (L := L) R -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) D true V' -∗
      snapDirNames (L := L') sd V' ={⊤}=∗
      ∃ D' : List Ino,
        (letI : HeapGS .hasLC GF := ⟨G, L'⟩; inv snapDirN (snapDirInv sd γd img Rm')) ∗ snapCrashTok γd ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) (D' ++ D) true V'
```
`snapDirNames L' sd V'`: the new generation's claims on the directory's `.snap.db` names (carved by the
member's restart from `osShared L' R V'`, as the WAL's `BootCrash` carves its area's); `Rm → Rm'` is the
caller's (T7: a removed index `j` is below the backend's consistent index, which the crash image's counter
`γm` covers: `c ≤ i + 1`). `γd` is kept (persistent ghost names survive a crash), so the restarted member's
`snapSaved γd j` facts still hold. Size: the law's proof ~300-500 lines over `crashRest_take_runs_keep`
(bytes), the names' log (entries durable), `osInv_alloc` at `L'`; the trusted change adds ~50 lines and the
three axioms' docstrings.

**T6 review outcome (2026-11-24): the go-ahead's "axioms' statements unchanged" does not suffice**
(`notes/axiom-review/snapdir-crash.md`). A crash between `SaveDBFrom`'s `os.Link` and its directory sync leaves a
linked, whole file whose index the atomic axiom never recorded (its name still claimed free), so the new
generation cannot re-establish `snapFree` and `snapDir_crash.law` is unprovable. Needed (a further trusted
step, for the lead/owner): `SaveDBFrom` linearized at the link (the index into `M`/`E` there, bytes durable,
entry not), its post a persistent `snapDurable γd i`; the body's `E \ M` case `Rm i ∨ ¬ snapDurable`; T2 carries
"the WAL's snapshot index is `snapDurable`". `snapDir_take` becomes a crash-token update (two callers). No Lean
change made on this branch yet.

**T6, second design round (2026-11-24, after the lead's approval of "linearize at the link"):**
- *Durability needs no new name and no axiom statement change*: let the saved map `E` mean **saved and durable**.
  The ghost steps of `SaveDBFrom` become: at the link, the index enters `M` only (bytes durable, entry not); at
  the directory sync, it enters `E`. `snapSaved γd i` (the post, unchanged) then *is* `snapDurable`; raft's
  `snapLocal` (elements of `γd`) only gets stronger. Body: `M ∩ E` files `fileAtDur`; `M \ E` files pending
  (bytes durable, entry maybe not); `E \ M` has `Rm i` (as today); `snapFree` over the indices in neither `E`
  nor `M`. After a crash, a pending file that survived stays in `M` (its certificate is persistent), one that
  vanished frees its name. The `ErrExist` branch syncs and adds the kept index to `E`. T2's "the WAL's snapshot
  index is durable" is the receiver's `snapSaved` (`netSnapRecv`), already there.
- *The crash disjunct's token has no name to live at.* `inv snapDirN (body ∨ crashed L ∗ tok)` needs `tok`
  exclusive and owned by the crash frame (`Keep L`), so that the crash law finds the body still there (the WAL's
  `walCrashTok` is at a name in `WalGS`). `snapDirInv sd γd img Rm` has only `γd`, whose ghost map's key and value
  types (`w64`, `Unit`) are shared with raft's `snapLocal`, every key a possible index. Options: (a) a fifth
  parameter `γk` of `snapDirInv` (25 uses in 19 files, threaded through `bootOk`'s and the restart's statements);
  (b) `snapDirIs p γd` (trusted, `snap/Defs.lean`) carries the token's name, allocated by `snapDirOwn`'s update;
  (c) `E`'s key type `Option w64` (`none` the token), changing raft's `snapLocal` type. Recommendation (b): one
  trusted line next to the one changed, no signature ripple.

**T6 decisions, round 3 (2026-11-24, the lead's delegation; each with its one-line why):**
1. *The crash token's name: an existential handle, not `snapDirIs`.* (b) as approved turned out impossible
   without an axiom: a persistent `snapDirIs p γd` duplicates its `∃ γk`, so two copies need not agree on `γk`,
   and agreement needs a cell at a name known from `γd` (none: `γd`'s map type is raft's). Decision: the
   user-facing handle becomes `snapDirInvH sd γd img Rm := ∃ γk, inv snapDirN (snapDirInvK sd γd γk img Rm)`,
   `snapDirInvK`'s body `snapDirIs ∗ (body ∨ crashed L ∗ token γk)`; `snapDir_init` returns the handle and
   `token γk` (the crash frame's `Keep`), which owns its own copy of the same `inv`. Why: the crash law opens the
   `inv` named in `Keep` (same `γk`, so its token refutes the crashed side), and a handle of another generation
   is a different proposition (the body is at the ambient generation), so no stale handle can be used. Cost: the
   text `inv snapDirN (snapDirInv …)` becomes `snapDirInvH …` at 25 sites (19 files, 7 of them `Spec/`, four
   axioms' statements among them: a renaming of the same claim).
2. *Durability: `E` = saved and durable* (approved). Representation: `M ∩ E` files `fileAtDur`, `M \ E` pending.
   `fileAtDur path D` = `fileAtF` with (i) the name's claim history committed (`osCommitLb h.next`, the shared
   mode's committed prefix, `TreeCommit.lean`) and (ii) the bytes durable (every `ByteG` a `durB`, size bounds
   collapsed). (ii) needs a durable variant of bbolt's sealed `fileHoldsM` (`Spec/go_etcd_io/bbolt/Api.lean`,
   `fileHoldsMDef` in `Inv/FileImg.lean`): `fileHoldsMDur i D ⊢ fileHoldsM i D`, a new law in bbolt's API
   (`etc/api/bbolt.txt`), outside T6's package. Why not avoid it: without durable bytes a surviving file's bytes
   may be any mix of candidates, which is no bbolt image, so the law cannot give `fileAt` at `L'`.
3. *`snapDir_take` becomes `|NC={⊤}=>`* (`inv_nc_acc` on `snapDirInvK`), its two callers use `wp_ncfupd`.

**Status: implementation not started on this branch.** (2) adds a law to bbolt's API and (1) touches 19 files;
both are best done together with the law's proof, by the helper that writes it, since the exact shape of
`fileAtDur` is decided by what `crashRest_take_runs_keep`/`RegionCrashed` let that proof conclude. The law's
statement (with (1)'s names): from `Keep := inv snapDirN (snapDirInvK sd γd γk img Rm) ∗ token γk` at `L`,
`crashed L`, `□ (∀ j, Rm j ={⊤}=∗ Rm' j)`, `osSharedInv L R`, `crashRest Q L L' D true V'` and the new
generation's claims on the directory's names, `={⊤}=∗ ∃ γk' D', Keep at L' (with `img`, `Rm'`) ∗ crashRest …
(D' ++ D) …`. Proof plan: open the old `inv` (token refutes the crashed side), take the body, close with
`crashed L ∗ token γk`; per file of `M` take its runs from `crashRest` (`osCrash_take_runs_keep`): a `M ∩ E` file
is durable so it survives whole (`FileCrashedR` + durable bytes), its name kept (`RegionCrashed` with the
committed bound); a `M \ E` file survives whole or not at all (bytes durable, entry maybe), its name then free;
rebuild `fileAt`/`fileFree` at `L'` from the claims (`crashRest_treeS'`'s `osShared L'`), `E` kept (`γd`
persists), `Rm'` from `Rm`, allocate the new `inv` and token.

**T6, round 4: what the implementation found (P7, 2026-11-25, branch `etcd-safe-p7`; no Lean written yet).**
Reading the file extension's crash machinery (`crashRest_region'`, `RegionCrashed`, `crashRest_take_runs_keep`,
`osFileStart`) against round 3's plan, three gaps the plan did not see, each needing a fact the body or the boot
must carry, and two simplifications:

1. *The directory's inode across a crash (gap, the largest).* The new generation's claims (the law's premise) are
   on the directory `J'` that `sd` resolves to in the crashed tree `V'.now`; the old files are named at the old
   directory `J`. `sd = dd/member/snap` is two components below the data directory's root `dd`
   (`osPathS`: a root, then a spine of fractional claims on `member` and `snap`); nothing in today's body says
   those two entries are committed, so `J' = J` is unprovable (a crash could, in the ghost state, undo `member`
   or `snap`). Go is safe: `TouchDirAll(MemberDir())` and `TouchDirAll(SnapDir())` sync the parent
   (`fileutil.go:49-85`, F-N2), and ext4 commits the whole journal. Fix: the spine durable, `∃ n, osCommitLb n`
   with every entry of both spine claims below `n`, carried in `snap.snapDirOwn` (it holds the spine already);
   source: `bootFs.touchMember.law`'s post (`bootFs.dirFresh`, an unproved law whose `TouchDirAll.spec` gives
   `osCommitLb n`, `h'.next ≤ n` for `member`) and `TouchDirAll(SnapDir())`'s post in `bootstrapSnapshot` (`snap`).
   The law then proves `lookupH R V' sd = some (.dir J)` (`lookup_joinPath`) and takes `J'` with
   `⌜lookupH R V' sd = some (.dir J')⌝` from its caller.
2. *Free names durable at the first start (gap).* `snapFree`'s claims must be free after every crash, else a
   stray at an unsaved index has no certificate and no `Rm`. For later generations this is free (claims
   `namesOf V'`, nothing logged). For the first, `bootstrapSnapshot` carves them from `TouchDirAll(SnapDir())`'s
   new directory claim, whose history is unconstrained in `TouchDirAll.spec`. Fix: `TouchDirAll.spec`'s
   success post adds that every entry of the new directory's claim writing a name other than `.touch` is below
   `n` (true: `mkdir` is entry `x`, `hJ.next = x + 1`, and `n = x + 1`; `IsDirWriteable` writes `.touch` only);
   `carveFree` turns it, with `osNames_histCoh`, into "every crash leaves the name free" (`DurAt` below).
3. *A pending file removed before its directory sync (gap in the ghost steps).* `ReleaseSnapDBs` may remove a
   file between `SaveDBFrom`'s link and its sync; the removal is not durable, so the file may reappear at an index
   in neither `E` nor `M`. Fix (ghost step of `ReleaseSnapDBs`/`Release`, a docstring change): the removed
   index joins `E` with its `Rm j` (given). So `E` is "durable in `M`, or removed with `Rm`", which is all the
   crash law and T2 need (`snapSaved` + a refutation of `Rm` still finds the file in `M`).
4. *Simplification: no new bbolt law.* `fileHoldsMDur i D` is definable outside bbolt from its public API:
   `osMeta i 1 m ∗ osBytes i 0 1 (bs.map durB) ∗ ⌜m.maps = ∅ ∧ m.size = bs.length ∧ m.lo = m.hi = m.size ∧
   boltImage bs D ∧ bs.length ≤ boltMaxMapSize⌝ ∗ boltImageRcpt bs`, and `fileHoldsM_of_image` (exists) gives
   `fileHoldsM`. One small API law is needed instead: `boltImageRcpt` at generation `L` gives it at `L'` (its
   body is `fileRcpt`, a time receipt, global).
5. *Simplification: one durability predicate.* `nameCrash h j b P := ∃ n, osCommitLb n ∗ ⌜∀ K, (∀ xe ∈ h.ents,
   xe.1 < n → K xe.1) → P (h.valAfter j K b)⌝`, the form `RegionCrashed` concludes: durable file `P = (· = some
   (.file i))`, pending file `P v = (v = none ∨ v = some (.file i))`, free name `P = (· = none)`.
6. *The law's `Rm → Rm'`* must be a plain persistent wand `□ (∀ j, Rm j -∗ Rm' j)`, not `={⊤}=∗`: the body
   keeps `□ ∀ i, … → Rm i` for every index, which no update over infinitely many indices can rebuild.

Trusted text these change: `snapDirInv`'s body (round 3's shape plus 1-3), `snap.snapDirOwn` (1), the
docstrings of `SaveDBFrom`/`ReleaseSnapDBs`/`storage.Release` (3), and the statement of the unproved law
`bootFs.touchMember.law` (1, through `bootFs.dirFresh`). Proved-spec changes: `TouchDirAll.spec` (2),
`snapFree`/`snapFreeAll` (2). Size estimate now 1500-2000 lines.

**T6, round 4 checkpoint (P7, 2026-11-25).** The coordinator took (b) for gap 1: no spine durability in
`snapDirOwn`; the law takes `lookupH R V' sd = some (.dir J)` (and the persistent `snapDirKept`) as T7's
obligation (Go: `TouchDirAll`'s parent syncs). Gaps 2 and 3 and simplifications 4-6 as above (3 recorded as
`nonissues/etcd-snapdb-removed-before-dirsync.md`). `snapDir_crash_law_holds` proved
(`etcdserver/SnapDirCrash.lean`); `bootFs.touchMember.law` untouched.

**2026-11-24, the leader-completeness law: statement and proof route (nothing written in Lean yet).**

*Use.* `rnReplayJob_of_history` (`ReplayJob.lean`) takes, at the `Ready` that hands the payload (durable
state `S` after its `Save`, `rt` its hard state's term, `S.term = rt` when the hard state is non-empty):
`□ ∀ sm, ⌜sm.msg.Type' = MsgSnap ∧ sm.msg.Term' = rt ∧ n < |a0|⌝ -∗ sentMsg γ.node.cl N γ.id sm -∗
⌜DurAgrees S (a0.map toLE)⌝`, with `a0` committed before the restart (`srvRLogLb γ.srv a0`). The
`raftNode.start` side holds `raftState γ.node.cl γ.id S` (exclusive) at that point and must make this
persistent implication before giving `S` up.

*Statement (raft API, `Spec/go_etcd_io/raft/v3/Api.lean`, proved in `InvNode.lean`).* Roughly:
`raftState γ id S ⊢ raftState γ id S ∗ □ (∀ l, isCommittedLogLb γ l -∗ snapshotLeader γ id S.term -∗
⌜DurAgrees S l⌝)`, with `l` committed **before** the witness is made (a committed log that grows later
in a higher term can overwrite `S`'s uncommitted tail, so the law must take the commit witness at the
`raftState`'s time, e.g. as a hypothesis of the persistent implication's construction:
`raftState γ id S ∗ isCommittedLogLb γ l ⊢ raftState γ id S ∗ □ (snapshotLeader γ id S.term -∗
⌜DurAgrees S l⌝)`). `sentMsg_localSnapshotLeader` turns the sent `MsgSnap` into `snapshotLeader γ id rt`.

*Why it is true.* A node with `S.term = T` that leads `T` was a candidate at `T` (a follower at `T`
cannot campaign in `T`): its log from its campaign on only grows during `T`, so `S`'s log extends the
campaign log `F0` of `isCamp γ id T F0` (or is it). Leader Completeness (`Protocol/LeaderCompleteness.lean`:
`lc_core`, for entries committed in terms `< T`; `cq_agree` for the same term) puts every entry committed
before `T` in any full log with records that reaches `F0`'s last entry; with equal terms at an index,
the logs agree there (log matching over records, `full_match`).

*What the proof needs from the ghost state (to find or add, in `Protocol/GhostState.lean`):*
(i) from `ownDurGhost γ id S` (`durPers`) and `isLeader γ id S.term`: `S`'s log reaches the last entry of
`id`'s campaign log for `S.term` (the durable log at the campaign, and append-only while the term lasts:
the durable ghost's history at the term); (ii) `logRecs γ base0` of `S`'s full log (records, from
`durPers`); (iii) `isCommittedLogLb γ l` as commit-quorum facts `cq γ t n F` at terms `≤ T` (the
`reCommit` authority's justification, `raftCommitInv`); (iv) the votes table (`votesTbl`) inside the
invariant (`lc_core` takes it), so the law is a view shift opening the cluster invariant (`↑N ⊆ E`).

*Scope.* A raft-proof task: (i) is the open part. If the durable ghost keeps no per-term history
linking `S` to the campaign, it has to be added to `durPers` and kept by every `Ready`'s *enter*
(`StepGhost`), which reaches raft's step proofs. Estimate: several hundred lines in the protocol
layer, plus the API statement and its interface (`etc/gen-interface.py etc/api/raft.txt`), the RaftTla
copies (`etc/gen-raft-tla.py`) and, if `RaftNoAx`'s closure reaches `InvNode`, `etc/copy-part.py`. Not
started in this session: its context is spent on scoping (items 1-4 above).

**2026-11-24, the leader-completeness law: item (i) answered, and the stated form is false (nothing
written in Lean).**

*(i): no.* `durPers γ id S E` relates `S`'s log to nothing of `id`'s campaign: `E.camps` enters only as
a term bound (`∀ T, camps T isSome → T ≤ S.term`), the vote-time logs (`E.vlogs`) only to the
acknowledgements' histories, `klOkD` gives the term's winner without its log, `commitIn`/`isCommitted`
only bound `S`'s committed prefix. With `isLeader γ id S.term` nothing says `S`'s full log reaches the
last entry of `F0` (`isCamp γ id S.term F0`). So a campaign link has to be added to `durPers` (below).

*The stated form is false.* `raftState γ id S ∗ isCommittedLogLb γ l ⊢ raftState γ id S ∗ □
(snapshotLeader γ id S.term -∗ ⌜DurAgrees S l⌝)`, witness at `raftState`'s time: a leader commits
entries of its own term before it persists them (raft v3.7: its own `MsgAppResp` waits in
`msgsAfterAppend` until its storage append, `raft.go:855-863`, so two followers' acks commit an entry in
a 3-voter cluster), and `node.run` steps those acks while a `Ready` is pending. Run: `id` campaigns at
`T`; the `Ready` with hard-state term `T` and log `F0` is entered (`raftState γ id S`, `S.term = T`,
`S`'s log `F0`); `id` wins, appends `e` at `n = |F0|+1`, sends the `MsgApp`s with the next `Ready`; the
followers ack; `id` commits `e` before that `Ready` is entered. Now `isCommittedLogLb γ l` with
`l[n-1] = e`, `raftState γ id S` still, `snapshotLeader γ id T`, and `S`'s log ends at `n-1`:
`DurAgrees S l` is false. Leader completeness covers only entries committed at terms **below** `T`
(`lc_core`'s `t < T`; for `t = T`, `cq_agree` compares two leader logs, and `S`'s is not one that
contains the commit).

*What the server's use has.* `rnReplayJob_of_history`'s `a0` was committed **before the restart**, and
`rt` is a term this node leads **after** it, so `a0`'s certificates are at terms the node cannot lead
any more. A sound pair of laws (to decide; not started):

- (L1, at the witness) `raftState γ id S0 ∗ isCommittedLogLb γ l ⊢ |={E}=> raftState γ id S0 ∗
  cmtBefore γ id S0.term l`, `cmtBefore` sealed and persistent: `l` is a prefix of a commit quorum's
  log `cq γ t n G` (or within the bootstrap log), and every campaign of `id` existing now is at a term
  `≤ S0.term` (the camp fragments are minted only at *enter*, so `ghostMapAuth γc ½ E.camps` bounds
  them).
- (L2) `cmtBefore γ id T0 l ∗ raftState γ id S ∗ snapshotLeader γ id S.term ∗ ⌜T0 < S.term⌝ ⊢
  |={E}=> raftState γ id S ∗ ⌜DurAgrees S l⌝` (raft-side: `DurAgrees` is the server's, so restated over
  `plogTermAt S.base S.ents`).

L2's proof: `t < T` is `lc_core` plus `full_match`, given (i'); `t = T` is excluded by L1's campaign
bound (`T`'s leader is `id`, `isLeader_unique`, whose campaign at `T > T0` did not exist at the
witness); **`t > T` needs a new protocol lemma**: a commit quorum at `t` existing before `id`'s
campaign at `T < t` excludes `id` winning `T` (a voter of both acked `(t, n)` before voting at `T`;
its event history is sorted by term, `EvsOk`/`voteEv`), which no existing lemma states (`tbl_voter` and
`lc_core` take `t < T` only). The server must also supply `T0 < rt` (its restart's durable term below
the term it leads after the restart): a third fact, or L1's campaign bound read with a
`snapshotLeader` obtained later.

(i') The campaign link: a `durPers` conjunct `∀ F0 k, E.camps !! S.term = some (F0, k) → F0 <+: fp ++
S.ents` (or: `S`'s full log has `F0`'s last entry), kept by every *enter* (`cut_durPers`,
`Protocol/Enter.lean`: the cut's log is the node's in-memory log, which for a candidate or leader of
its term extends its campaign log, a volatile-side fact to find in `ownRaftGhost` or add), by
`durPers_rebase`, the restart (`raft_restart`) and the allocation (`RaftState.init`).

*Estimate.* (i') a few hundred lines in `Protocol/GhostState.lean`/`Enter.lean` (one `durPers`
conjunct reaches every proof that rebuilds `durPers`), the `t > T` lemma a few hundred in
`Protocol/LeaderCompleteness.lean`, L1/L2 with sealing in a defs module beside `InvNode` (as
`DurableLogView.lean`), plus the interface, RaftTla copies and RaftNoAx copies. Needs a decision on
the form (L1/L2, and how the server gets `T0 < rt`) before writing it.

Checkpoint 2026-11-24: leader-completeness law stopped at the design (above); no Lean changed; last
green build still `fec7d8cf82`.

**2026-11-24, L1/L2 approved; stopped again before Lean, on `T0 < rt` (the approval's stop condition).**

*`T0 < rt` cannot come from L1's campaign bound.* `snapshotLeader γ id rt` (`isLeader`) and
`sentMsg … sm` are persistent, so they hold for a term `id` led in an *earlier lifetime*, and the
server's `rnReplayJob` quantifies over every sent `MsgSnap` at `rt`, old ones included. With `rt = T0`
L2 is false: `id` leads `rt`, commits `e` through the followers before saving it (the run above),
crashes; it restarts with `S0` (`S0.term = rt`, no `e`); L1 is taken there (`T0 = rt`; `e`'s
certificate is at `t = rt` with leader `id`, and `t ≤ T0` holds); `S = S0`, `snapshotLeader γ id rt`
from before the crash, `DurAgrees S l` false. So L2 needs `T0 < S.term` from outside: either the server
narrows `rnReplayJob` to snapshots sent in the current lifetime and gets `rt > T0` from that, or raft
gives a lifetime-scoped leadership fact (a third law). Decision needed; nothing is written.

*What the rest needs (read off the code; for whoever continues).*

(A) The campaign link. A pure `E.camps` link is false (a candidate that loses `T` becomes a follower at
`T` and the winner's `MsgApp` can cut its campaign log), and a leader can become a follower at its own
term (CheckQuorum step-down, `becomeFollower(r.Term, None)`; and every restart). Proposed:
`campLink γ id camps T F := ∀ F0 k, ⌜camps !! T = some (F0, k)⌝ -∗ ⌜F0 <+: F⌝ ∨ ∃ L, isLeader γ L T ∗ ⌜L ≠ id⌝`.
- `campOwn` (`GhostState.lean:585`): the follower case becomes `campLink γ id camps s.term F` (today
  `True`); the leader case adds `⌜∃ k, camps !! s.term = some (F0, k)⌝` (true at the win,
  `Refinement.lean:937-979`, where `F0` is the candidate's own map entry).
- Maintenance: same-term log changes of a follower come from messages with `m.src ≠ id` and
  `isLeader m.src m.term` (`step_app_accept`, `snap_restore`, `snap_fastfwd`, `heartbeat` already
  take `m.src ≠ id`), giving the right disjunct; a term change leaves no camp at the new term
  (`Hcamps_ok`); a leader stepping down keeps `F0 <+: F`. Sites: `Hcown` in `Refinement.lean` (~10),
  `StepGhost.lean` (~8), plus every step that frames `Hcown` across a follower's log change.
- `durPers` gets `campLink γ id E.camps S.term (fp ++ S.ents)`: `cut_durPers` (`Enter.lean:372`, from
  `campOwn` at the cut's virtual maps), `durPers_rebase` (same full log), the restart (`Enter.lean`
  ~1566/1882: the follower's `campOwn` from it), `durPers_init` (`Facts.lean:799`, empty map).
- At L2: `isLeader γ id T` gives `isCampK γ id T F0 k`; the fragment against `raftState`'s half of the
  camps authority (`durShares`) gives `E.camps !! T = some (F0, k)`; the right disjunct contradicts
  `isLeader_unique`. So `F0 <+: fp ++ S.ents`.

(B) The `t > T` exclusion. A voter `v` of both the commit quorum (ack `(t, n)`, minted before the
witness) and `id`'s winning quorum at `T < t` (vote via `votesTbl_just`). Needed changes:
- `voteEv` carries `⌜EvSorted (L0 ++ [Aev.vote T d F])⌝` (as `ackEv` does), from `EvsOk` at *enter*.
  Then `ackEv`'s `La` and the vote's prefix are comparable (`mono_list_lb_valid`) and sorting puts
  the vote event in `La`.
- `EvsOk` gets a vote clause (`Aev.vote T d F ∈ evs → (voted !! T).isSome`), and `ackEv` carries
  `□ ∀ T' d F, ⌜Aev.vote T' d F ∈ La⌝ → ∃ c, isVote γ v T' c`, minted at *enter* from `durFrags`.
- `cmtBefore` (L1) then records, for the certificate's quorum, `∃ c, isVote γ v T' c ∗ ⌜c = id → T' ≤ T0⌝`
  for every vote event of each acknowledgement's `La`, proved at the witness (`votesTbl_just` →
  `isCamp γ id T'` → `raftState`'s camps authority → `T' ≤ T0`). At L2 the vote at `T` for `id` agrees
  with it (fragments of `v`'s vote map), so `T ≤ T0 < T`.

(C) L1 also needs `isCommittedLogLb γ l` back to a raft certificate: `isCommitted γ L` with
`strip L = l`, then `cq γ t n G` covering `|L|` (or the bootstrap log), from `raftCommitInv`.
(D) L2: `t < T` by `lc_core` + `full_match` on `fp ++ S.ents` (reaching `F0`'s last entry,
`prefix_camp_last`); `t = T` by `isLeader_unique` and `cmtBefore`'s `c = id → t ≤ T0`; `t > T` by (B).

*Size.* (A) and (B) both change step-level invariants (`campOwn`, `voteEv`, `ackEv`, `EvsOk`), which
reach `Refinement.lean` (5800 lines) and `StepGhost.lean`/`Enter.lean`: about 1-2k lines and several
VM builds of the raft tree, then (C)-(D) and the API, interface and copies.

Checkpoint 2026-11-24: no Lean changed; waiting on the `T0 < rt` decision; last green build `fec7d8cf82`.

**2026-11-24, L1/L2 implementation, round 1: steps (A), (B), (C) written; L2's `t > T` case is
not what (B) gives in raft's dynamic mode.**

*Written (Lean).*
- (A) `campLink γ id camps T F` (`Protocol/GhostState.lean`: `⌜∀ F0 k, camps !! T = some (F0, k) →
  F0 <+: F⌝ ∨ ∃ L, isLeader γ L T ∗ ⌜L ≠ id⌝`, with `campLink_none`/`_prefix`/`_leader`/`_cand`). Not
  inside `campOwn` but a conjunct of its own of `ownLogGhost` (`"#Hclink"`, at `W.camps`, `s.term`,
  `fp ++ s.log`, every role), so that a leader stepping down keeps it with no new `campOwn` fact; and
  the last conjunct of `durPers` (at `E.camps`, `S.term`, `fp ++ S.ents`). Kept by: `ownLogGhost_upd`
  (its log-change obligation gains a last conjunct: the full log extended, or a higher term, or
  `∃ L ≠ id, isLeader L s.term`; `ownLogGhost_mono'` gives the first, `step_app_accept` and
  `step_snap_restore` the third from the message's `isLeader m.src`), `ownLogGhost_stepDown`, the
  campaign (`campLink_cand`), the win and `pappend` (prefix), `cut_durPers`, `durPers_rebase` (its
  output gains the link), the restarts (both), `durPers_init`.
- (B) `EvsOk` gains a fourth clause (every vote event's term in `voted`); `AcksEvs` (Enter) is now
  `EvsOk`'s last two clauses; `voteEv` carries `⌜EvSorted (L0 ++ [vote])⌝`; `ackEv` carries
  `∀ T d F, vote T d F ∈ L → ∃ c, isVote γ v T c` (minted in `mint_one` from `durFrags`'s vote
  fragments). `ownEvs_ack`/`ownEvs_vote` (unused) deleted.
- (C) `api_committed_cert` (`InvApi.lean`): `clusterInv ∗ isCommittedLogLb γ l ={E}=∗ ⌜l = []⌝ ∨ ∃ P,
  ⌜l <+: strip P ∧ IdxOk P⌝ ∗ isCommitted γ.raft P ∗ (boot log ∨ ∃ t n G ldr, cq γ.raft t n G ∗
  ⌜P = G.take n⌝ ∗ isLeader γ.raft ldr t)`.

*The gap: (B) does not close `t > T` when the cluster is dynamic.* (B)'s argument takes a voter `v` in
both the commit quorum at `t` and `id`'s winning quorum at `T`. In the static mode `CfgAt.overlap`
gives one. In the dynamic mode (`γ.reDyn = some _`, the unified API's clusters, the server's) the two
quorums are of the configurations at `G.take a` and `F0.take kw`, which overlap only when their conf
counts differ by at most one (`CfgAt.overlap_adj`); `lc_core` needs `lc_far_newer`/`lc_far_older` and
its induction for the far cases. The mirror for `t > T`:
- campaign config ≥ 2 newer: `campDyn`'s witnesses are at terms ≤ `T < t`, so `lc_core` at `t` puts
  their conf entries in `G` past `a`: two of them, against `ConfI1 G a` (no timing needed);
- commit config ≥ 2 newer: `cqDyn`'s witnesses (certs at `t' ≤ t`) of two conf entries past `kw`:
  `t' < T` → `lc_core` puts them in `F0` past `kw`, against the campaign's I1; `t' = T` → a cert of
  `id` at `T` that existed at the witness, so `T ≤ T0`; `T < t' ≤ t` → the same argument again, by
  induction on the witness's `a`.
So the timing facts (every cert in the `cqAt` tree: its leader is not `id` or its term is `≤ T0`;
every ack of its quorum: the vote events before it are for `(T', c)` with `c = id → T' ≤ T0`) are
needed for the whole witness tree, not only the top certificate: `cmtBefore` must be a recursive
predicate over `cqAt`'s structure (as `cqAt` is, `termination_by` the config index), proved at L1 by
the same recursion, and L2's `t > T` case is a new theorem of `lc_core`'s size. Estimate 600-1000
lines in `Protocol/LeaderCompleteness.lean` plus the recursive `cmtBefore`.

A cheaper alternative, if the server can discharge it: L2 with a premise that every committed
prefix has one membership (the server's `srv_confAt_simple`), e.g. `□ ∀ k m, confAt γ k m -∗ ⌜m =
m0⌝`; then both quorums are of `m0` and (B)'s single-voter argument works. It needs a bridge from
the API's `confAt` (`decFold`) to the internal `CfgAt` of `G.take a`/`F0.take kw`. Decision needed.

*Built (VM):* the protocol layer, `InvApi`, the modules that unfold the changed definitions
(`DurableLogView`, `InvRawnode`, `CommitWit`, `Term0`, `TraceSimFacts`, `TracedRaftStepPropBundle`)
and raft's `Link`, `Linked`, `Results`: 3475 jobs, green. RaftTla copies regenerated
(`etc/gen-raft-tla.py`, 8 written), RaftNoAx/KvNet copies (`etc/copy-part.py`); `etc/tier-check.py
--check` ok. No axiom, no `sorry`, no spec or top-level statement changed.

Not written: `cmtBefore`, L1, L2, the API laws, the T0-lifetime law ("a term this node leads in its
current lifetime is > its restart term": it falls out of the same camps bound as L1's, `durPers`'s
`camps T isSome → T ≤ S.term` at the restart state, plus `campLink`; not yet stated).

*Next lemma (whichever option is chosen), exact statement:* L1,
`raftState γ id S0 ∗ isCluster γ N ∗ isCommittedLogLb γ l ⊢ |={E}=> raftState γ id S0 ∗ cmtBefore γ id S0.term l`
(`↑N ⊆ E`), from `api_committed_cert` and, for the certificate's leader `ldr`, `isCamp γ ldr t F0`
(`cq_base`, `leadFull_camp`) against `raftState`'s half of the camps authority (`durShares`):
`ldr = id → t ≤ S0.term`.

**2026-11-24, L1 and L2 proved (`Proof/go_etcd_io/raft/v3/LeaderCompleteLaw.lean`, exposed in `Api.lean`,
listed in `etc/api/raft.txt`).** No axiom, no `sorry`, no spec or top-level statement changed.

- `cmtBefore γ id T0 l` (sealed, persistent; body `cmtBeforeR` over raft's names): `l = []`, or
  `l <+: strip γ.reBoot`, or `l <+: strip (G.take n)` for a commit certificate `cqAt γ t n G a c q`
  (`0 < n`) whose leader `ldr` has `ldr = id → t ≤ T0`, and every quorum member's acknowledgement at `t`
  has a recorded history (`ackBefore`: a sorted event list holding the ack, every vote event in it for
  some `c`, with `c = id → T' ≤ T0`).
- `confFixed γ E m0 := □ ∀ l, isCommittedLogLb γ l ={E}=∗ confAt γ l.length m0` (the fixed-membership
  premise; the server discharges it with `srv_confAt_simple γ l l.length le_refl E ..`).
- `durLogAgrees S l` (raft's copy of the server's `DurAgrees`, the same body).
- **L1** `raftState_cmtBefore (γ N E) (HE : ↑N ⊆ E) id S0 l :
  raftState γ id S0 ∗ isCluster γ N ∗ isCommittedLogLb γ l ⊢ |={E}=> raftState γ id S0 ∗ cmtBefore γ id S0.term l`
  (from `api_committed_cert`; the leader's and the votes' timing from `durPers`'s camps bound against
  `durShares`'s camps authority; the votes through the vote table, threaded with `bigSepM_fupd_thread`).
- **L2** `raftState_cmtBefore_agree (γ N E) (HE : ↑N ⊆ E) m0 id T0 S l : uint.Z T0 < uint.Z S.term →
  isCluster γ N ∗ confFixed γ E m0 ∗ cmtBefore γ id T0 l ∗ raftState γ id S ∗ snapshotLeader γ id S.term ⊢
  |={E}=> raftState γ id S ∗ ⌜durLogAgrees S l⌝`. `campLink` gives `F0 <+: fp ++ S.ents` (`id`'s
  campaign log at `S.term`); then `t < T` by `lc_core` + `full_match`, `t = T` by `isLeader_unique` and the
  mark, `t > T` by a voter of both quorums (`quorums_meet`: static `CfgAt.overlap`; dynamic, both
  configurations are `cfgOf m0` by `confFixed` + `confAt_agree`, then `D.adj` at one prefix), whose vote
  at `T` for `id` is in the marked history (`ev_vote_mem`, sorting) against `T0 < T`. Re-checked against
  the commit-before-save run: it needs `T0 = rt`, which the premise excludes.

**The lifetime law (task 3): not written; it is not derivable over the current API.** Every leadership
fact the API has (`snapshotLeader`, `sentMsg`, `isLeader`) is persistent and carries no lifetime: after a
restart at `S0.term = T0` the node still has `snapshotLeader γ id T0` and its old `sentMsg` MsgSnaps at
`T0`, and `raftState` does not hold the node's role. `durPers`'s camps bound and `campLink` say that a
campaign the node *makes* after the mark is at a term `> T0`, but nothing the server receives tells a
current-lifetime MsgSnap from an old one. What it needs is a raft-side fact on the messages a `Ready`
hands out (e.g. with each MsgSnap at `rt`, a persistent `ledSince γ id T0 rt` with `T0 < rt`, where `T0`
is the restart mark), i.e. a change to `node.Ready`/`isReadyChan_recvAu`'s post (and `RestartNode`'s, for
the mark), which this task may not touch. Decision needed.

**Left for the server:** (1) narrow `rnReplayJob` (`InvRaftNode.lean:2140`) to MsgSnaps with `T0 < rt`
(given the lifetime fact above), then discharge `rnReplayJob_of_history`'s premise with L2 (L1 taken at
`raftNode.start`'s restart with `l = a0`); (2) discharge `confFixed` by `srv_confAt_simple`
(`srvRaftLogInv` is persistent: `iintro !> %l #Hl; iapply srv_confAt_simple γ l l.length (Nat.le_refl _) E hC hL $$ Hinv Hl`).

*Built (VM, `25c7bb088e`):* `LeaderCompleteLaw`; raft's `Link`, `Linked`, `Results`, `Api`; the server's
`ReplayJob`; and the `RaftTla`, `RaftNoAx` and `KvNet` copies of `LeaderCompleteLaw`, `Api` and `Link`:
7626 jobs, green. `etc/gen-raft-tla.py --check`, `etc/copy-part.py --check`, `etc/tier-check.py --check`
and `etc/api-check.py etc/api/raft.txt --check` pass. This branch has no `interface/` directory.
Not rebuilt: the rest of `Api`'s 2675 importers. They gain one import, and none of the new names
clashes with an existing one (checked by grep).

Checkpoint 2026-11-24: L1 and L2 done. **Next statement:** the lifetime fact (above), which needs a
decision on changing `node.Ready`'s post. Then the server's `rnReplayJob` narrowing.

**2026-11-24, T4 round 5: the lifetime law (decision: change the API's posts).** No axiom, no `sorry`, no
new premise on any API spec.

*Raft side (built, VM).*
- The attachment's term floor: `StorNames.t0 : w64` (default `0`; `Defs.lean`), set by `RestartNode` to
  the stored term `σ.hs.Term'` (in the `storKeyNames` tuple too). Raft's queue invariant gets
  `LifeOk s l` as `XfOk`'s last conjunct (`InvRaftPhys.lean`): `t0 ≤ s.term`, `t0 < s.term` at a leader
  or candidate, and `t0 < m.Term` for every queued `MsgSnap`. Kept by: `raft.wp_store_stateC`'s new
  premise `Hrt0` (leader/candidate past `t0`: `becomeCandidate` from `ownRaftPhysC_t0` before its
  `reset(term+1)`; `becomeLeader`'s new spec premise `uint.Z s.gh.sn.t0 < uint.Z s.term`, which
  `stepCandidate` gets from its candidate role), `send`'s `SendOk` `MsgSnap` clause (new last conjunct
  `t0 < s.term`; `maybeSendSnapshot`'s new premise, which `maybeSendAppend` gets from its leader role),
  the queue pushes (`Hxq`'s new last conjunct), `XfOk.term_le` (term raised), `XfOk.drain` (a `Ready`),
  and `newRaft`/`NewRawNode`/`setupNode`'s new premise `uint.Z sn.t0 ≤ uint.Z hs.Term'` (callers:
  `RestartNode` `le_refl`, `StartNode` `0 ≤ 0`).
- `handoutOrigins` (`InvRawnode.lean`) gains `⌜∀ q ∈ ms, MsgSnap → uint.Z sn.t0 < uint.Z q.st.msg.Term'⌝`
  (from `LifeOk` at the hand-out), so `readyGot`'s statement is unchanged: the fact is inside the sealed
  `readySnapSources` it already gives.
- **The mark** (`InvNode.lean`, sealed, persistent): `nodeStartTerm (n : NodeH) (T0 : w64)`, body
  `⌜n.names.sn.t0 = T0⌝`; `nodeStartTerm_agree`.
- **The lifetime fact** (`InvNodeRule.lean`): `readySnapSources_startTerm γ n id term ms bound installed T0 :
  readySnapSources γ n id term ms bound installed ∗ nodeStartTerm n T0 ⊢
  ⌜∀ q ∈ ms, q.st.msg.Type' = MsgSnap → uint.Z T0 < uint.Z q.st.msg.Term'⌝`.
- **Posts changed:** `RestartNode.spec` only: `nodeStartTerm n S.term` after `nodeArm n γ x` (clients'
  patterns gain one slot: kv, kvreconf (2), kvdurable, kvnet (KvNet's own `StartNode.lean`), the
  server's `newRaftNode`). `StartNode.spec` unchanged (a first start's `rnReplayJob` is vacuous,
  `a0 = []`). Internal specs changed: `raft.send` (`SendOk`), `raft.maybeSendSnapshot`,
  `raft.becomeLeader` (and its untraced/traced wrappers), `newRaft`, `NewRawNode`, `setupNode`.
- RaftNoAx's own `newRaft.lean` patched by hand (the same two edits).

*Server side (written; see the build line below).*
- `rnBootPost`'s restart arm gives `nodeStartTerm n S.term`; `rnRestartOk`'s restart disjunct carries
  `nodeStartTerm γ.nl γ.t0` (`NodeStartLinked`: `γw.t0 = σ.hs.Term' = S.term`, `StorageHolds`).
- `rnReplayJob` narrowed to this run's `MsgSnap`s: its premise takes `rnMessageSource γ ⟨ml, sm⟩` (which
  `rnSnapMsg` carries; `applyAll` passes `%m Hsrc`). `ReplayJob.lean`: `rnReplayJob_lifetime`
  (`rnRestartOk γ ∗ rnMessageSource γ ⟨ml, sm⟩ ⊢ ⌜MsgSnap → a0 ≠ [] → uint.Z γ.t0 < uint.Z sm.msg.Term'⌝`),
  and `rnReplayJob_of_history` now takes `rnRestartOk γ` and its premise only at `uint.Z γ.t0 < uint.Z rt`.
- `srv_confFixed` (`ReplayJob.lean`): `srvRaftLogInv γ ⊢ confFixed γ.raft.cl E (Membership.simple γ.raft.cfg)`
  for `↑srvConfN ⊆ E`, `↑srvLogN ⊆ E`.

*Not done: `rnReplayJob_of_history`'s premise from L2.* Its premise is a persistent wand returning a pure
fact (`□ ∀ sm, … -∗ sentMsg … sm -∗ ⌜DurAgrees S a0⌝`), but L2 (`raftState_cmtBefore_agree`) is an
update that needs the exclusive `raftState γ id S` (its camps authority identifies the leader's campaign
record). So L2 cannot be fed into that premise as stated. Two ways: (a) a raft law of the wand form
`raftState γ id S ∗ … ⊢ |={E}=> raftState γ id S ∗ □ (snapshotLeader γ id S.term -∗ ⌜durLogAgrees S l⌝)`
(needs, from the authority at the update, a persistent fragment of the camps entry at `S.term`, and for
an absent entry a persistent "no campaign at `S.term`" fact: a change to `durShares`'s camps ghost);
or (b) the producer (`raftNode.start`'s snapshot hand-off) applies L2 at its update with a
`snapshotLeader` it obtains first, which needs the `MsgSnap` in hand, i.e. reorder the job's
quantifier. Decision needed (raft-proof work for (a)).

*Built (VM, `e3572c99c0`):* raft's `Link`, `Linked`, `Results`, `Api` (3474 jobs); the server's `Link` and
`ReplayJob`, kv/kvreconf/kvdurable `Link`, `RaftTla`'s raft `Link`, `RaftNoAx`'s raft and kvdurablenoax
`Link`, `KvNet`'s kvnet `Link` (13763 jobs); every module naming a changed name (`etc/importers.py
--uses` for `rnRestartOk`, `rnReplayJob`, `rnReplayJob_of_history`, `rnBootPost`, `RestartNode`,
`StorNames`, `XfOk`, `handoutOrigins`: 102 modules, plus `etcdstart.Restart` and `NewServerCrash`; 5495
jobs): all green. `etc/gen-raft-tla.py --check`, `etc/copy-part.py --check`, `etc/tier-check.py --check`,
`etc/api-check.py etc/api/raft.txt --check` pass. Not rebuilt: the rest of `Defs.lean`'s cone (9156
modules; `StorNames` gains a defaulted field, which only its two constructions and `storKeyNames_agree`
enumerate). `etc/tcb-report.py --check` not run (needs a local build).

*Left for `wp_proofC`:* step 1 (the snapshot payload's `rnReplayJob` by `rnReplayJob_of_history`) needs
the L2 bridge above; step 3 (raft's restart configuration point past the stored log: the other branch's
option D); steps 2, 4, 5 after them; `NewServerCrash.lean`'s `sorry` (the case `σ.commit < i`) stays.

Checkpoint 2026-11-24: the lifetime law proved and exposed (`e3572c99c0`); next decision: the L2
bridge's form (a) or (b) above.

**2026-11-24, decision: option (b) for the L2 bridge (L2 applied at the producer, not a raft ghost
change). Not started; the next agent's starting point.**

*Where the `MsgSnap` is in hand.* Not at `rnApSnap`'s production (`raftNode.start`'s snapshot hand-off):
the payload's `rnReplayJob` quantifies over `MsgSnap`s that reach `applyAll` later through `msgSnapC`,
from this `Ready` or a later one. The raft loop has the `MsgSnap` in hand where `processMessages` puts it
on `msgSnapC` (`rnSnapMsg`, built from `rnRawMsgs` after the WAL `Save`, `rn_enter`), and there it holds
`raftState γ.node.cl γ.id S'` (the busy driver's durable state after the batch is entered). So (b) is:
1. At that point, for a `MsgSnap` `sm` of the `Ready` (`rnMessageSource`), with `nodeStartTerm γ.nl γ.t0`
   from `rnRestartOk` and `readySnapSources_startTerm` (`t0 < sm.term`), `sentMsg_localSnapshotLeader`
   (`snapshotLeader γ id sm.term`), and `sm.term = S'.term` (to check: the `Ready`'s hard-state term is
   the leader's term while it sends; a later step-down raises `S'.term`, then `snapshotLeader` is at an
   older term and L2 does not apply: that case must be shown unreachable at the merge, or the fact
   carried only when the terms agree), apply L2 `raftState_cmtBefore_agree` with `cmtBefore γ id t0 a0`
   (L1 at `raftNode.start`'s restart, `raftState_cmtBefore` with `l = srvLE … a0`, kept in the loop's
   persistent restart data next to `rnRestartOk`) and `confFixed` (`srv_confFixed`). Result:
   `⌜DurAgrees S' (a0.map toLE)⌝`.
2. Carry it in `rnSnapMsg` (a new pure conjunct `sm.msg.Term' = S'.term → DurAgrees S' a0` with `S'`
   existential), and change `rnReplayJob`'s premise to take that conjunct instead of
   `rnMessageSource`.
3. Open question that decides whether (b) works: `rnReplayJob_of_history` needs `replayRunsDescribe runs S n`
   for the **same** `S` as the `DurAgrees`; the payload's runs describe the durable state at the snapshot
   `Ready` (`S` = the snapshot at `k` plus `rd.Entries`), while step 1 gives `DurAgrees` at the `MsgSnap`'s
   `Ready`. Needed: both durable states agree on `(n, |a0|]`, i.e. log monotonicity of the node's durable
   log within a term between the two `Ready`s (a leader's log only grows), or produce the job at the
   merge from the `MsgSnap`'s own `S'`. If neither holds, (b) is blocked and option (a) is the fallback:
   report before starting it.

Next statement to write (`ReplayJob.lean`, server): `rnReplayJob_of_snapMsg` — from `rnRestartOk γ`, the
persistent L1 mark `cmtBefore γ.node.cl γ.id γ.t0 (srvLE γ.srv γ.a0)`, `srvRaftLogInv`, and
`raftState γ.node.cl γ.id S'` with `rnMessageSource γ ⟨ml, sm⟩`, `sentMsg … sm`, `sm.msg.Type' = MsgSnap`,
`sm.msg.Term' = S'.term`, `γ.a0 ≠ []`: `|={E}=> raftState … S' ∗ ⌜DurAgrees S' (γ.a0.map EntryModel.toLE)⌝`
(L2 instantiated; `↑srvClusterN ∪ ↑srvConfN ∪ ↑srvLogN ⊆ E`).

**2026-11-24, option (b): blocked; the S/S' question has no answer over raft's current API and ghost
state. No Lean changed; last green build `e3572c99c0`.**

*What the payload's job needs.* `rnReplayJob_of_history` needs `DurAgrees S_P a0` at the durable state
`S_P` the payload's runs describe: the state after the payload's own `Ready` `P` (`raftTerm = rt` is
`P`'s hard-state term). The `MsgSnap` at `rt` comes from a `Ready` `M` that can be before `P`, `P`
itself, or after `P` (the loop runs ahead of `applyAll`; `applyAll` merges any queued `MsgSnap` with
`m.Term == apply.raftTerm`). L2 holds only at a state `S` with `snapshotLeader γ id S.term` in hand.

*(1) Relating `S_P` and `S_M`: fails.* In Go, if `id` leads `rt` then at `P`'s hand-out `id` is already
a candidate or leader at `rt` (a node at term `rt` campaigns only at `rt + 1`), and from then on its log
only grows, so `S_P` and `S_M` agree below `|a0|`. None of this is visible from `raftState`: the server
sees each `Ready`'s entries, not the node's role, and a follower's durable entry at an index `≤ |a0|` can
change within a term (overwrite by the term's leader). Inside raft, `durPers` at `S_P` gives `campLink`
only for a campaign record that exists in the entered maps at `P` (`E_P.camps !! rt`). When it is `none`
(a follower at `rt` that never voted at `rt`), nothing in the ghost state stops a record at `rt` from being
added later: `PromFresh` only asks that the key be absent, and `durPers`'s camps bound allows `T ≤ S.term`.
The vote map has the same gap (`voted !! rt = none`). Ruling it out needs "no campaign record is ever
added at a term at or below a durable term that had none". That is a persistent fact about the future
(closing the camps map up to the durable term), which means new campaign ghost state in raft.
`EvSorted` and the term registry (`TermsOk`) do not provide it.
*(2) Moving the production site: fails alone.* The payload goes on `applyc` before the `Save` and before
*enter*, so `raftState` is still `S_{P-1}`. After *enter* (before the `notifyc` sends, which `applyAll`
receives before the merge), the loop holds `raftState S_P`. `notifyc`'s deposit can carry a pure fact made
there, so the job could be discharged from it. But L2 still needs `snapshotLeader γ id rt` at that point,
which exists only if `id` already leads `rt` at `P`. A payload of a candidate `Ready` that wins later is
the same gap as (1).
*(3) Server-side ghost state: fails.* A record per `MsgSnap` of `DurAgrees S_M` does not reach `S_P` (as
in (1)); the server cannot observe raft's camps.

*The same gap blocks every later step, not only the kept snapshot.* The batch `Ready`s keep `replayPending`
through `rnReplayState.appendEntries`. Its premise `above` (entries past `|a0|`) comes from `Ha0p`
(`rnRestartOk_a0_le`: `|a0| ≤ commit0`, `raftNode__start.lean:232`, `:1354`). Dropping `|A₀| ≤ σ.commit`
(the crash case) removes that, and after a crash the WAL's entries `≤ |a0|` can be stale (round 4,
step 3). So the crash window needs the history form (runs describe `S_P`, then L2 at `S_P`) for every
payload.

*Two ways forward (a decision for the lead; neither started):*
- (a) raft ghost: the camps map closed up to the durable term, i.e. a persistent "no campaign of `id` at
  `T`" for `T ≤ S.term` with no record. Then the law `raftState γ id S ⊢ |={E}=> raftState γ id S ∗
  □ (snapshotLeader γ id S.term -∗ ⌜durLogAgrees S l⌝)` holds, made at *enter* and deposited in
  `notifyc`. This is new campaign ghost state in raft, which this task excluded.
- (b') a fork change plus a raft law over the existing ghost state. In `raft.go`, set `ap.raftTerm` only
  on a `Ready` whose role is leader (`islead`), else `0`. A `MsgSnap` is then merged only with a leader
  `Ready`'s payload (liveness only: an unmerged `MsgSnap` is reported failed and resent). Raft's `Ready`
  post (`readyGot`/`readyLeaderMsgs`) gains `⌜roleAfter st.role ss = StateLeader⌝ -∗ snapshotLeader γ id
  (phsNext st.hardState h).Term'`. At a leader, `campOwn` already holds the `isCamp`; the win's certificate
  is `leadLogOwn`'s term record. Server: after *enter* of a leader `Ready`, L2 at `S_P` (with `t0 < rt`
  from `LifeOk`'s leader clause, to be exposed with it); `DurAgrees S_P a0` goes in `notifyc`'s deposit;
  the job reads it. The loop keeps `replayHistoryMatches runs S n` (runs describe the current durable
  state above the cursor) through `appendEntries`'s cut (`appendEntries_nonempty`'s `hcut`), the snapshot
  reset and `after`, in place of `replayPending`. The seed is the WAL's entries, which are `S_0`'s.
  Estimate: the fork change and its test, one raft `Ready` law, the loop's replay invariant reworked in
  `raftNode__start.lean` (2000 lines; three `Ready` arms) and `replaySeed_facts`, and `applyAll`'s two
  `notifyc` receives.

Checkpoint 2026-11-24: (b) blocked as above. **Next statement** (once (a) or (b') is chosen): for (b'),
raft's `readyLeaderMsgs` widened to `⌜roleAfter st.role ss = StateLeader⌝ -∗ readyMsgs γ N id ms ∗
snapshotLeader γ id (phsNext st.hardState h).Term' ∗ ⌜uint.Z n.names.sn.t0 < uint.Z (phsNext st.hardState
h).Term'⌝`. For (a), the raft law above.

**2026-11-24, option (a): the campaign map closed up to the durable term; `raftState_leadAgree` proved;
the replay job's premise in the law's form.** No axiom, no `sorry`, no new top-level premise, no Go change.

*The closure fact (raft, `Protocol/`).* A closure value on the existing campaign map, no new resource:
- `campNone := ([], W64 (2^64-1))` and `isCampNone γ c T := ∃ γc, ⌜γ.reCamp !! c = some γc⌝ ∗ T ↪[γc]□ campNone`
  (`Ghost.lean`, persistent): node `c`'s campaign map key `T` is closed, for good. `isCampNone_campK`:
  `isCampNone γ c T -∗ isCampK γ c T F k -∗ False` (a record's commit index is within its log;
  `campNone_ne`).
- A promise `Prom.close T` (`GhostState.lean`): fresh when the key is free, `promNeed` trivial, entering
  it inserts `campNone` (`mint_one`) and mints `isCampNone`; `durFrags`' camps part is `campFrag`
  (`isCampK ∨ (⌜x = campNone⌝ ∗ isCampNone)`).
- The cut closes the node's term's key when it has none (`Enter.lean`: `cutClose V πc s.term`, the
  pending list with `.close s.term` appended iff `(virt V πc).camps !! s.term = none`; `ownLogGhost_close`,
  `campOwn_close`, `campLink_close`). This is raft's fact: a node campaigns only at `term + 1`.
- `durPers γ id S E` gains a last conjunct `⌜uint.Z S.term = 0 ∨ (E.camps !! S.term).isSome⌝`
  (`cut_durPers` takes `(W.camps !! s.term).isSome`). With the map's fragments (persistent), the key of
  every durable term is final: a record or `campNone`.

*The law* (`LeaderCompleteLaw.lean`, exposed by `Api.lean`):
`raftState_leadAgree (γ N E) (HE : ↑N ⊆ E) m0 id T0 S l : uint.Z T0 < uint.Z S.term →
isCluster γ N ∗ confFixed γ E m0 ∗ cmtBefore γ id T0 l ∗ raftState γ id S ⊢
|={E}=> raftState γ id S ∗ □ (snapshotLeader γ id S.term ={E}=∗ ⌜durLogAgrees S l⌝)`.
It reads the key's fragment through the slot (`Enter.durShares_frags`); in the wand, a record is
the leader's campaign record (`isCampK_agree`) and `campLink` + `cmtBefore_core` (L2's core) give the
agreement; `campNone` refutes the leadership. **The wand is an update, not pure** (as the notes' form
had it): L2's core opens the vote table (`lc_core`) and the membership (`confFixed`) at the time the
leadership is shown, so no pure form is provable.

*Server (built only as far as noted below).* `rnReplayJob`'s conclusion is now `|={⊤}=> ∃ runs r, …`
(`applyAll` `imod`s it; `rnReplayState.job` `imodintro`s); `rnReplayJob_of_history`'s premise is
`□ ∀ sm, … -∗ sentMsg … sm ={⊤}=∗ ⌜DurAgrees S (a0.map toLE)⌝`; new `rnReplayJob_premise_of_lead`
(`ReplayJob.lean`): the law's wand at `S` with `S.term = rt` gives that premise
(`sentMsg_localSnapshotLeader`).

*Built (VM, raft at `efec220057`):* raft's `Link`, `Linked`, `Results`, `Api`, `DurableLogView`, the
protocol modules, `RaftTla`/`RaftNoAx` raft `Link`, `RaftNoAx` kvdurablenoax `Link`, `KvNet` kvnet
`Link`, the server `Link` (before the server edits): 13236 jobs, green. `gen-raft-tla --check`,
`copy-part --check`, `tier-check --check`, `api-check etc/api/raft.txt --check` pass.
*Built (VM, with the server edits):* the server's `Link` and `ReplayJob`: 9494 jobs, green.

*Not done (next, in order).* Nothing of `wp_proofC`'s steps closed yet; its `sorry`
(`NewServerCrash.lean:77`) stays.
1. **L1 at the restart.** In `raftNode.start` (restart arm, where `rnRestartOk`'s `nodeStartTerm γ.nl γ.t0`
   and `raftState γ.node.cl γ.id S0` with `S0.term = γ.t0` are in hand): `raftState_cmtBefore` with
   `l = γ.a0.map EntryModel.toLE` (its `isCommittedLogLb` from `srvRLogLb`; note `srvLE` prefixes `γ.pre`),
   kept as a persistent `cmtBefore γ.node.cl γ.id γ.t0 (γ.a0.map toLE)` in the loop's restart data.
2. **The law at each *enter*.** After `rn_enter`/`rn_enterS` (`raftNode__start.lean:721, :1540`), with
   `raftState … S'`: if `uint.Z γ.t0 < uint.Z S'.term`, `raftState_leadAgree` (with `srv_confFixed`) gives
   `□ (snapshotLeader … S'.term ={⊤}=∗ ⌜durLogAgrees S' (a0.map toLE)⌝)`.
3. **The deposit.** `rnApR` (batch) and the snapshot's `isNotify2` first-send deposit carry
   `∃ S, ⌜replayRunsDescribe runs S n ∧ S.term = rt⌝ ∗ (⌜t0 < rt⌝ -∗ law-wand at S)` for the payload's runs;
   the loop keeps `replayHistoryMatches runs S n` (runs describe the current durable state above the
   cursor) in place of `replayPending` through `appendEntries`' cut, the snapshot reset and `after`.
4. `rnReplayJob` then takes the deposit (received before the merge) instead of being a payload
   field; `applyAll` discharges it with `rnReplayJob_of_history` + `rnReplayJob_premise_of_lead`.
5. T4 round 4's steps (drop `|A₀| ≤ σ.commit`, step 1, step 2), the merge of
   `origin/raft-restart-confpoint/2026-11-24`, then `wp_proofC` and its Link entry.

Checkpoint 2026-11-24: raft (a) and the law done; server job in the law's form. **Next statement:** item 1,
`rnRestart_cmtBefore` (server, `ReplayJob.lean`): `rnRestartOk γ ∗ raftState γ.node.cl γ.id S0 ∗
⌜S0.term = γ.t0⌝ ∗ srvRaftLogInv … ∗ srvRLogLb γ.srv γ.a0 ⊢ |={⊤}=> raftState … S0 ∗ cmtBefore γ.node.cl
γ.id γ.t0 (γ.a0.map EntryModel.toLE)`.

**2026-11-25, option (a), item 1 closed; item 3's pure lemmas proved.** No axiom, no `sorry`, no new
top-level premise, no Go change.

*Item 1, L1 at the restart (done, `c62ac989e4`).* Made at the producer, not in `raftNode.start` (whose
loop state has moved past `S0` by then): `NodeStartLinked`'s restart arm holds `raftState γr.cl cv.ID' S`
with `σ.hs.Term' = S.term` (`StorageHolds`), `isCluster` and the image `isCommittedLogLb (A₀.map toLE)`
(already there for `replaySeed_facts`), and applies `raftState_cmtBefore`. The mark goes in the restart
data: `rnRestartOk`'s restart disjunct gains `cmtBefore γ.node.cl γ.id γ.t0 (γ.a0.map EntryModel.toLE)`.
New (`InvRaftNode.lean`): `rnRestart_cmtBefore (γ) : rnRestartOk γ ⊢ ⌜γ.a0 ≠ []⌝ -∗ cmtBefore γ.node.cl
γ.id γ.t0 (γ.a0.map EntryModel.toLE)`. Built (VM): `NewServerCrash`, `NodeStartLinked`, `ReplayJob`,
`AuthCompRows` and their cones (4993 jobs), green.

*Item 3's pure lemmas (`ReplayCoverage.lean`; built with the server's `Link`, 9494 jobs, green).*
- `replayHistoryMatches_append rs S S' n k first rest idx (h : replayHistoryMatches rs S n)
  (hcut : replayCutIndex rs first.index k) below here : replayHistoryMatches ((first :: rest).foldl
  replayAddEntry (replayRetain rs k first.index)) S' n`, with `below : ∀ ci t, n < ci → ci < first.index →
  plogTermAt S' ci = some t → plogTermAt S ci = some t` and `here : ∀ ci t, n < ci → first.index ≤ ci →
  plogTermAt S' ci = some t → ∃ e ∈ first :: rest, e.index = ci ∧ e.term = t` (`appendEntries_nonempty`'s
  output; replaces `rnReplayState.appendEntries`' `above`, i.e. `Ha0p`).
- `replayHistoryMatches_same rs S S' n m h (hb : S'.base = S.base) (he : S'.ents = S.ents) (hm : n ≤ m)`
  (an empty batch, the tick arm).
- `plogTermAt_next_batch S term vote commit first rest idx (hb : uint.Z S.base.index' < uint.Z
  first.index) (hwf : PlogWf S'.base S'.ents)` with `S' := S.next term vote commit none ((first ::
  rest).map toM)`: `below ∧ here` (without the cursor). `hwf` from `raftState_logView` at the entered
  `S'`; `hb` from `rnReadyData`'s `p.Commit' < first.index` plus `S.base.index ≤ p.Commit'` (to find:
  `rnLoopTokP`/`durPers`; else take it from raft's `Ready` post).
  For a snapshot `Ready`: `S.next … (some sn) es` has the base/ents of `{S with base := snapId, ents :=
  []}.next … none es` (by `rfl` on the fields), and `replayHistoryMatches [] {base := snapId, ents := []}
  n` holds for `n ≥ snapIdx` (no entry above), so the lemma applies after the reset.

*The design for items 2-4 (read off the code; not started).* The job is `applyAll`'s precondition
(`taReplayBatch`, `EtcdServer__run.lean:1436` from the payload's field) and is used only after
`<-apply.notifyc` (`EtcdServer__applyAll.lean:214`, the merge at :481). So:
- `rnReplayState γ view n` → `rnReplayState γ view S n := ∃ runs, view ↦*□ runs ∗ ⌜replayHistoryMatches
  runs S n⌝`, `S` the loop's durable state (`rnLoopTokP`'s); the seed is `replaySeed_facts`' `DurAgrees`
  form (the WAL's entries are `S0`'s); `.advance` by `replayHistoryMatches_after`, `.appendEntries` by
  the lemmas above, with `S'` the receive's (`rn_ready_recv` names it before the `Save`).
- The payload (`rnApN`, `rnApSnap`, `InvRaftLoop`'s copy): `∃ S, rnReplayHist γ ap.replayTerms' S n ∗
  ⌜S.term = ap.raftTerm' ∨ uint.Z ap.raftTerm' = 0⌝` in place of `rnReplayJob`, and the same `S` in the
  `notifyc` deposit: `isNotify γnc ap.notifyc' (rnApR γ F ce ∗ rnLeadLaw γ S)` with `rnLeadLaw γ S :=
  ⌜γ.a0 ≠ [] ∧ uint.Z γ.t0 < uint.Z S.term⌝ -∗ □ (snapshotLeader γ.node.cl γ.id S.term ={⊤}=∗
  ⌜durLogAgrees S (γ.a0.map toLE)⌝)` (the snapshot's `isNotify2`: on the first send).
- Item 2: after `rn_enter`/`rn_enterS` (`raftNode__start.lean:721, :1540`), `raftState_leadAgree` with
  `rnRestart_cmtBefore`, `srv_confFixed` and `isCluster` (from `rnEnvOk`'s `srvClusterOk`) gives
  `rnLeadLaw γ S'`; the `notifyc` sends deposit it.
- Item 4: `taReplayBatch` carries the history; `applyAll` builds `rnReplayJob` after the receive by
  `rnReplayJob_of_history` + `rnReplayJob_premise_of_lead` (its law premise made conditional as above).

Checkpoint 2026-11-25. **Next statement:** `rnReplayState` over the durable state, `def rnReplayState
(γ : RNNames GF) (view : GoSlice) (S : RaftState) (n : Nat) : IProp GF := iprop(∃ runs, view ↦*□ runs ∗
⌜replayHistoryMatches runs S n⌝)`, with `rnReplayState.appendEntries` re-proved over
`replayHistoryMatches_append`/`plogTermAt_next_batch` (`S → S'`), then the loop invariant of
`raftNode.start` (`Hhistory`) at `rnLoopTokP`'s `S`.

## 10T2. T2: the server's crash-aware durability invariant (2026-11-24, branch `etcd-safe-d6t2/2026-11-24`)

After §9 (the torn-batch law retired; the WAL fork fix makes a torn `Save` read as none), T2 states the
per-generation invariant that ties raft's durable state to what a crash can leave of the WAL.

**What a crash leaves.** `walSaveAtomic.law` (deleted 2026-12-10: false of `walImg`'s torn case and unused, the crash view giving `walImgS`; `notes/axiom-review/wal-torn-save-read.md`) (`storage/WalRecsH.lean`, pure, the fork fix's obligation
on the WAL re-proof; false of today's model): every image `I` of a history `H` at synced mark `n`
(`walImg`) reads, from every purge position, as a complete prefix `H.take j`, `n ≤ j ≤ |H|`. So the
invariant only has to say what each complete prefix from a synced lower bound reads as.

**The invariant** (`etcdserver/InvWalCrash.lean`, `rnDurInvK γn id νk h`): `rnDurInv`'s rows (the loop's
view, now `WalViewK = WalView × Option (WalView × GName)`, half; the handed log's authority; the
records as the view says, with their certificate), plus the records' history (`walRecsH`, a new
sealed variant of `walRecs` exposing the history, `storage/WalRecsH.lean`, with `walRecs_iff_H`), a
synced lower bound (`walSyncedLb`), every snapshot record of the history certified (`walHistCerts`),
the handed logs committed (`rnLogLbsK`), the pure crash fact `CrashReadsHold Hs n (crashOk vk)`
(every prefix `j ∈ [n, |Hs|]` reads records holding the view's durable state within its handed log, or,
while a batch is pending, the state before it), and kvnet's crash split: `raftState (durOf vk) ∗
rnPendK` (the pending batch's *enter* record, recognized by a saved proposition) or `crashed ∗ token tk`.
The WAL rows stay outside the split because the WAL contract's atomic updates commit without
`notCrashed`. The stop's taken state is `rnDurInv`'s plus a persistent mark (`rnTakenK`).

**Steps (statements, `abbrev … .law`)**: `rnDurK_alloc`, `rnDurK_save` (deposit at the `Save`'s commit),
`rnDurK_saveSnap`, `rnDurK_enter` (after the `Save` returned: the sync's lower bound, or a commit-only
batch, whose older prefixes still hold the entered state since `RaftState.next` keeps `wcommit`),
`rnDurK_ownSnap`, `rnDurK_take`, `rnDurK_crash`; and the WAL contract with the history and the sync
bound, `walSaveH.law`/`walSaveSnapH.law` (`storage.Save.spec`'s post already has the bound; the
server's `isWalStorage` drops it).

**Proved** (`InvWalCrashLaws.lean`): `rnDurK_crash_law_holds` (open with the crash token, borrow the
records for the WAL's crash `Φ`, then `nodeCrash` or `readyCrashEnter` by which state the read prefix
holds; the image's certificate by `walRead_snapSrc` + `walHistCerts_snapCert`).

**Remaining (plan)**: (1) the other laws' proofs, each `rnDur_*_au`'s proof plus the crash fact's pure
step lemmas: `walRead (Hs ++ [snap m])` = `walRead Hs` when `m` is above the last commit (received
snapshot); the new save prefix reads as the fold (`walRead_of_fold`); `walOwnSnap_holds` for every
prefix; the commit-only lemma from `RaftState.next`. (2) `walSaveH.law`/`walSaveSnapH.law` in the
contract (`isWalStorage`'s two fields over `walRecsH`, `walRecs_saveAU` with the history; the old
`walSaveSized_spec` derived). (3) The loop's integration: `raftState` leaves `rnDrv`/`rnBusyN`/
`rnPendEnter` for the invariant (the loop keeps only its view half), `raftNode__start`'s `Ready`
handling calls `rnDurK_save` at the `Save` and `rnDurK_enter` after it (with `notCrashed` and two
credits), `newRaftNode` keeps the arm's crash token (`nodeVacant_arm` instead of `nodeVacant_armD`) for
the run's `Keep`, and `rnDurInv` is replaced by `rnDurInvK` in the run's and stop's specs. Estimated
well above 3k lines across `InvRaftNode`, `raftNode__start` (2039 lines), `EtcdServer__run`, `NodeStart`,
`newRaftNode` and the WAL contract. (4) Open: the stop's taken state (`rnTakenK`): a member whose
server stops gracefully and then crashes has its image in the stop's post, not in the crash's `Keep`;
T7 must exclude it (the member never stops its server) or route the stop image to the crash.

### P5 checkpoint (2026-11-25, branch `etcd-safe-p5`; `notes/wal-p5-handoff.md`)

On round 3 (`57e4d118b7`, then `5a1c41d945` with P7) with d6t2 merged. **Proved** (no `sorry`, no axiom):
the pure steps of `HistOkK` (`InvWalCrashPure`: `Save`, a received and an own `SaveSnap`, *enter*, the
allocation at a first start, `histOk_fresh`, and at a restart, `histOk_restart`); the laws
`rnDurK_{save,saveSnap,ownSnap,enter,take,alloc}` and `walSave{,Snap}H` (`InvWalCrashSteps`; with P8's
`rnDurK_crash`, every step of `rnDurInvK`); the storage contract's `Save`/`SaveSnap` over `walRecsH` with the
history and the synced bound (`isWalStorage`, `RnNewStorage`'s laws, `walSaveRn_spec`, `walSaveSnapH_spec`;
the old record forms derived: `walSaveRnR_spec`, `walRecs_au_toH`); the boot slots with the history
(`walOpenedH`; `wal.bootOk`: `walFresh`, `[]`; `wal.restartOk`: the synced mark at `|Hs|`, the index bound
and the eager commit bound; `wal.Create.specSrv`'s post; `wal.{boot,restart}Ok_startK`). The approved text
said the reader's `walCommitLe`; the slot states the eager fold's `walCommitLeFrom walFresh Hs`, which implies
it and which `histOk_save` needs (ledger, 2026-11-25). Built: the 49 importer leaves on `4167bcf956` and after merging `5a1c41d945` (exit 0).
**Left**: the integration (handoff, "Plan" step 4): `rnDurInvK` in place of `rnDurInv` in `isRaftNode` and
the loop, allocated in `newRaftNode` after `StartNode`/`RestartNode`, the loop's `Save`/*enter*/`SaveSnap`,
the stop's take, the apply thread's own snapshot.

**P5 checkpoint 2 (2026-11-25, `etcd-safe-p5`, P6b `2d2f3cc470` merged).** The restart-independent integration
is in and builds: `rnDurInvK` in `isRaftNode`/`rnWalTokA`; allocated in `bootstrappedRaft.newRaftNode` after
`StartNode` (`rnDurK_alloc_fresh`) and, behind the one hypothesis `hRestartAlloc : rnRestartAllocK.law`, after
`RestartNode`; the loop's `Save`/*enter*/`SaveSnap`, `onStop`'s take, `EtcdServer.snapshot`'s own snapshot and
`SnapApplyWalk`'s read through the K laws. One labelled `sorry`, **P5-RESTART**, in `rnRestartAllocK_law_holds`
(`walHistCerts` of the restart's history; switches with #50's decision on the restart slot). Changes the proof
needed (handoff, "State"): `HistCommitMono` in `HistOkK` and the commit-bounded commit-only *enter*; the
storage contract's `Sync` gives `walSyncedLb` at `Save`'s length bound, and a snapshot `Ready`'s *enter*
follows etcd's explicit `Sync`; the snapshot directory's durability `WalNamesK.sd` is the trivial one until
T6. Built: the change's 58 importer leaves (fk-lean2, 14,036 jobs, exit 0); `etc/tier-check.py --check` ok.
`etc/tcb-baseline.txt` still lacks the P5-RESTART `sorry` (needs a local build to update).

## T7: the member's crash law (plan, 2026-11-25, branch `etcd-safe-t7`; etcd-grove-03)

Base `etcd-safe-p5` @ `f353cbb2fb` (round 3 `5a1c41d945`, P6b `2d2f3cc470`, P5's T2 integration). File
`dist/crash/MemberCrash.lean` (defs tier: it imports only defs and the proved defs-tier laws).

**The law as it stands** (`MemberGen.lean`): `memberGen_crash.law C cfg id Keep Q` — for generations `L`, `L'`
at the statement's Go context, `Keep L -∗ £ 1 -∗ crashed L -∗ Fs.crashRest Q L L' [] false V' -∗ Fs.osInv L'
={⊤}=∗ memberGen (at L') C cfg id`. `Keep` and `Q` are parameters: T7 chooses `Keep` (`memberKeep`, what a run
of a generation keeps for its crash) and proves the law for it under a premise on `Q`. `memberGen` =
`clusterFacts ∗ (memberFirst ∨ memberRestart)`, `memberRestart` = `memberRestartFacts γ' ρo id ∗
srvCrashImage γ' ρo id dd` (`InvCrashImage.lean`).

**Inputs** (source; status):

| input | what T7 uses | source | status |
|---|---|---|---|
| T1 raft torn law | — | `readyCrashTorn.law` (`MemberGen.lean`) | **retired**: the torn-`Save` fix (Q1 (a), fork `e94f33b50`) makes a torn `Save` read as none; T7 deletes `raftTorn`/`readyCrashTorn.law` (P5 plan step) |
| T2 raft + WAL records | `raftState S`, `nodeVacant`, `StorageHolds S σ`, `walReadFacts σ`, `σ.b ≤ |l|`, `DurAgrees S l`, `walSnapCert`, `walSnapDur`, `isCommittedLogLb l`, and the WAL's borrowed `walRecsH`/`walSyncedLb` for the files | `rnDurK_crash.law` / `rnDurK_crash_law_holds` (`InvWalCrashLaws.lean`) | **proved**; its second disjunct `rnTakenK` (the stop took the records) must be excluded by `Keep` (decision D-T7-3 below) |
| T2 allocation | — (the run's, not the law's) | `rnRestartAllocK.law` | named hypothesis of `newRaftNode` (P5-RESTART `sorry`), consumed as stated by T8's run, not by T7 |
| T5 the WAL's files | `walFilesC` at `L'` from `walCrashWal`, the old `walDiskAtI`/`walSyncedLb`/`walNamed` | `walFilesC_crash` (`storage/WalRecsCrash.lean`); `walInv_crash` (`storage/wal/Crash.lean`, premise `Q → W1`); `walBootCrash` (`BootCrash.lean`) | **proved** |
| T5 read facts | `walReadFacts σ` | `walReadFacts_of_take`; T2's post already carries it | **proved** |
| T6 snapshot directory | `snapDirKeep` at `L'` | `snapDir_crash.law` / `snapDir_crash_law_holds` (`SnapDirCrash.lean`) | **proved**, with two premises owed by T7: `lookupH R V' sd = some (.dir J)` and `snapDirKept R V' sd` (item 2 below) |
| A1 bbolt after a power loss | `bbolt.fileHoldsM i0 D'`, `D' ∈ {Dl, Dn, pd}` | `backend.dbCrash` (C-I1, `storage/backend/CrashLaws.lean`) | **proved** (2026-11-26, the C-I1 swap: the six interim axioms are theorems of bbolt's crash proof; `dbCrash` now concludes `fileHoldsMDur`, which `fileHoldsMDur_holds` weakens to `fileHoldsM`), premise `Q → BoltCrashWhole (· = i0)`; its record `dbCrashKeep` is made by `dbCrashKeep_new` at boot, used by no run yet |
| `Q`'s premise | `Q → W1 walCodec` and `Q → BoltCrashWhole I` | `etcdCQ` (`etcdstart/FsExts.lean`) has `W1` only | **open**: `BoltCrashWhole` accepted for the packet, not yet in `etcdCQ`; T7's theorem takes `hQ` |
| the backend's image across a crash | for each of `Dl`, `Dn`, `pd`: a committed prefix `A` with `i = ai0 + |A|`, `imageRestAt`, `imageStOk`, `mvccImage`, `confAt i m`, `srvRLogLb A`, `σ.b ≤ i`, `bootLen ≤ i` (all of `srvCrashImageAt`'s backend rows) | none: the apply thread's commits must deposit them beside `dbCrashKeep` (an invariant of the run, "D6.4") | **open, no task owns it** (proposed T10 below) |
| the backend file's name after the crash | `Named V'.now i0` and `config.backendPathOf dd` naming `i0` in `V'` (`backend.fileHolds`) | the name's commit (`dbOpts`, the WAL's first directory sync, the fork's syncs after the renames; `renamedDur` from `OpenSnapshotBackend`, not persistent as stated: add the instance) | **open** (C-I1's note: "the caller derives which inode `path` names from the file extension's crash facts") |
| the request ids | `memberRestartFacts γ' ρo id` (persistent, global) | the generation's boot (`memberRestartFacts_alloc`) kept in `Keep`; D4b's `idIssue` crash interpretation for the new incarnation | facts **proved**; D4b's crash interpretation open (Q5), not T7's |

**Obligations** (what T7 proves, in order):
1. **`memberGen` first** (the predicate both the first boot and the crash law produce and `NewServer` consumes):
   (a) delete the torn law; (b) the rows the next generation's `Keep` needs that today's `memberRestart` drops:
   the snapshot directory's crash token (`srvCrashImageAt` holds only the handle `snapDirInvH`; the next
   crash law needs `snapDirKeep`, i.e. the token, with the same `γk`), raft's crash token (`specC` returns
   it: T4 round 2), the WAL area's `walInv`/`walCrashTok` at `L'` (from `walInv_crash`/`walBootCrash`), and
   the durable spine of `sd` (item 2). (b) changes `srvCrashImageAt` (shared with `NewServer.specC`, T4):
   **reported, not done** (D-T7-2).
2. **P7's two premises from `TouchDirAll`**: a persistent durable spine `osPathDur R sd J` (each component's
   claim held at a discarded fraction, with `nameCrash` at its directory: what `TouchDirAll`'s post gives,
   `h'.next ≤ n` and `osCommitLb n`, plus `osNames_histCoh`); `osPathDur_crash`: with `crashRest`,
   `lookupH R V' sd = some (.dir J)`; `osPathDur_agree`: every spine of `sd` at the same roots ends at `J`, so
   the fixed-root form of `snapDirKept` holds. P7's `snapDirKept` quantifies over the roots `R0` of any
   `osSharedInv R0` and is a plain wand (no update): unprovable as stated (two shared invariants' roots agree
   only under an update), see D-T7-1.
3. **The assembly** `memberGen_crash_law_holds` for `memberKeep`: open `rnDurInvK` (T2), inside its `Φ` the
   WAL's crash (`walInv_crash`, `walBootCrash`, `walFilesC_crash`: T5), the backend (`dbCrash`: A1, and the
   image invariant: open), the snapshot directory (`snapDir_crash_law_holds` with item 2), the new
   registry (`memStorRegAuth ∅` at a fresh name, Q4's decision), then `srvCrashImageAt` at `ρo`.

**What blocks 3** (each needs a decision or a task outside T7; found by reading, 2026-11-25):
* **B1 the backend's image invariant** (above): `Keep` must carry, for the data a crash can leave, the image
  facts; nothing in the run records them. A task of its own (T10: the apply thread deposits each commit's image
  facts next to `dbCrashKeep`; `dbCrashKeep_new`/`_announce` at its commit points).
* **B2 Q3, the received-snapshot window**: between the WAL's `SaveSnap` (synced) and the apply thread's
  rename of `<k>.snap.db` to `db` (`OpenSnapshotBackend`), a crash leaves `σ.b = k > i` (the old `db`);
  Go recovers by opening the `.snap.db` at restart (`recoverSnapshot`). `srvCrashImageAt`'s `σ.b ≤ i` is then
  false: the image (and `bootstrapCrashContract`) needs the `.snap.db` case (shared spec: T4's).
* **B3 `γ.cl.bootLen ≤ i`** (C-I1 checkpoint item 7): after the first `Save` and before the backend's first
  commit `i = 0`; `srvCrashImageAt` and `bootstrapCrashContract` exclude it (shared spec).
* **B4 the first generation's boot phases**: a crash before `newRaftNode` allocates `rnDurInvK` (after
  `bootstrapBackend`, `wal.Create`, an unsaved first `Save`) must give `memberFirst` (with T3's leftovers), so
  `Keep` is a disjunction over the boot's phases (kvnet's `kd_boot_choose`); `memberFirst`'s slice is consumed
  by `NewServer.specG` by then. Needs T3 and T8's boot.
* **B5 `Keep` out of the run** (T8): `NewServer.spec{G,C}`'s posts return raft's crash token only; `rnDurInvK`'s
  token and names, `snapDirKeep`, the WAL area's `walInv`/token, `dbCrashKeep`, the durable spine must come out
  of `NewServer` into the member's program.

**Decisions taken in T7 (D-T7-*)**:
* D-T7-1 `snapDirKept` at fixed roots: T7 proves `□ ∀ dq j, osPathS R sd dq j -∗ ⌜lookupH R V' sd = some (.dir j)⌝`
  (the law's own `R`); P7's `snapDirKeptF` should take `R0 := R`, and `old_dir` get `R0 = R` from the two shared
  invariants and `crashRest` (`crashRest_roots`, T7 proves it). A premise of P7's law weakened: ledger entry
  2026-11-25; not edited here (shared law statement).
* D-T7-2 `srvCrashImageAt` carries `snapDirKeep` (handle and token) instead of `snapDirInvH`, and `NewServer.specC`'s
  post returns the token (as raft's crash token): T4's spec; reported.
* D-T7-3 the stop excluded: `Keep` holds `token νk.ν.stop` (the member's program never stops its server, so the run
  never takes it); `rnDurK_crash`'s `rnTakenK` case is refuted by it. Asks of T8: the run's specs do not need the
  stop token (or route the graceful stop's image to the crash, §10T2 (4)).
* D-T7-4 the durable spine is persistent: the boot discards a fraction of the claims on `member` (in `dd`) and `snap`
  (in `member`) after `TouchDirAll` (`gElem` persist; Go never writes those names again: `DiscardUnsaved` renames
  `member/wal`, the bootstrap fix removes `member/snap/db`, both other claims). Asks of T8: the discard at boot.

**Order**: (1a) delete the torn law; (2) `osPathDur` and its lemmas (proved now); (1b)/(3) after B1-B5's decisions.
Estimate for (3) once unblocked: the table's 600-1000 lines for the assembly alone, plus T10 (B1, 800-1500) and T8.

### T7 status and handoff (2026-11-25, session 1; branch `etcd-safe-t7`)

**Done** (built on fk-lean2 in the P8/P5 worktree, `lake build …dist.crash.MemberCrash`, 4497 jobs, exit 0; no
axiom, no `sorry`; `etc/tier-check.py --check` ok, the new file is defs tier):
* (1a) `raftTorn`/`readyCrashTorn.law` deleted from `MemberGen.lean` (no user; T1 retired by the torn-`Save` fix).
* (2) `dist/crash/MemberCrash.lean`: `osSpineDur`/`osPathDur` (persistent durable paths), `osPathDur_root`,
  `osPathDur_child` (from `TouchDirAll`'s post: the claim at a discarded fraction, `h.next ≤ n`, `osCommitLb n`),
  `osSpineDur_crash`/`osPathDur_lookup` (**T6's premise `lookupH R V' sd = some (.dir J)`**, from `crashRest`),
  `osPathDur_agree`, `snapDirKeptR`/`snapDirKeptR_of` (**T6's `snapDirKept` at the law's roots**), `crashRest_roots`
  (two shared invariants of the crashed generation agree on their roots: what `old_dir` needs for the restatement);
  `rnTakenK_stop` (D-T7-3: T2's crash law's stop case refuted by the stop's token).
* Ledger entries (2026-11-25): T6's `snapDirKept` unprovable as stated (D-T7-1); `srvCrashImageAt`'s three
  gaps (D-T7-2, B2, B3). Neither statement edited.

**Next, in order** (each waits on the decision named):
1. D-T7-1 approved → in `SnapDirCrash.lean`: `snapDirKeptF := snapDirKeptR`'s body, `old_dir`'s three callers
   get `R0 = R` from `memberCrash.crashRest_roots` (move it, or `osPathDur`'s file, below `SnapDirCrash` if the
   import direction requires: `MemberCrash` imports `SnapDirCrash` today).
2. The producer side of `osPathDur R sd J` (T8's boot): after `bootFs.touchMember` (`member`) and
   `bootstrapSnapshot`'s `TouchDirAll(SnapDir())` (`snap`), persist a fraction of each claim (`gElem` persist,
   `DFrac.update_discard`) and apply `osPathDur_root` (the data directory is a root?) then `osPathDur_child`
   twice (`dd` is a root of the shared invariant, P7 round 4 gap 1, so `sd`'s spine is `[member, snap]`).
3. B1 (the backend's image invariant): a design note first (who deposits the image facts at each backend
   commit; `dbCrashKeep_new`/`_announce`/`_clear` at the apply thread's commit points; the facts must cover
   `Dl`, `Dn` and `pd`).
4. (done, session 2: see below) The WAL+raft part of the assembly.
5. B2/B3/D-T7-2 decided (T4's `srvCrashImageAt`) → the image assembly; B4 (T3, T8's boot phases) → the
   `memberFirst` case; B5 (T8) → `memberKeep` as a definition and the law proved.

### T7 status and handoff (2026-11-25, session 2; branch `etcd-safe-t7`)

**Done** (built on fk-lean2, `lake build …dist.crash.MemberCrash`, 4499 jobs, exit 0, no warning in the file;
no axiom, no `sorry`; tier and API checks ok):
* `storage/WalRecsHGen.lean` (new, imports `WalRecsH` with `import all`, so nothing above rebuilds):
  `walRecsH_gen`, the records at one generation are the records at another (both at the statement's Go
  context: `go.Semantics` is over a `GoLocalContext`, so the generations are `{L with goose_go_local_context
  := lctx}`, i.e. `etcd_dist.atCtx`). `walFilesC` needs no such lemma: T5's `walRecsH_crash` states it at the
  new generation directly, so the callback runs at `L'` and only the records cross.
* `MemberCrash.lean`, section `durDefs` (one `HeapGS` each; see the pitfall below): `memberDurKeep` (T2's
  invariant, `token νk.tk`, `nodeCrashTok`, the stop's `token νk.ν.stop`: D-T7-3), `memberWalKeep h` (`walInv` at
  `walCodec`/`walSrvMr`, `walCrashTok`, `osSharedInv h.R`), `memberWalCrashW h W'` (`walCrashWal`, `W'`'s lock
  token), `memberWalCrash h W'` (that and the WAL directory's call permission's half), `memberDurOut` (T2's
  outputs: `raftState`, `nodeVacant`, the image facts, `walSnapCert`, `walSnapDur`, the committed log);
  `memberDurOut_gen` (`.rfl`).
* `memberWal_crash`: `walInv_crash` at the member's WAL, first of the crash lemmas (`D = []`): `W'`,
  `memberWalCrashW` at `L'`, `W'.roots = h.R ∧ TreeWf h.R V'.now`, the crash rest with the area's files.
  The new generation's `walStart`/boot files are dropped: `memberGen`'s restart case holds only the files
  (`srvFilesC`), so `walBootCrash` is **not** needed by T7 (the restarted server's area is `bootstrap`'s crash
  contract's business; noted, not a blocker of T7).
* `memberDur_crash` (T2 + T5): `memberDurKeep` at `L`, `isCluster`, **one** credit, `crashed` at `L`,
  `memberWalCrash` at `L'` ⊢ `∃ S σ l, walFilesC (L') {h.toWalA with W := W'} id cid σ true ∗ memberDurOut (L)`.
  `rnTakenK_stop` now needs no credit (the contradiction is pure under the later, `▷ ⌜False⌝`), so the
  law's single `£ 1` goes to T2. **But `snapDir_crash.law` also takes a `£ 1`**: the assembly needs a second
  credit, which `Keep` must carry (`£ 1` in `memberKeep`, deposited by T8; B5's) unless T6's law is
  restated credit-free (its body is not timeless).

**Pitfall (cost three builds).** In a statement over two generations, `G : GooseGlobalGS`, `L`, `L'` are all
local instances (a binder of class type is one, brackets or not), so a predicate written directly in the
statement gets instances Lean picks (`nodeCrashTok`'s `InvGS` came out as `invGS (goose_irisGS G L')`), not
the law's (`… ⟨G, atCtx L⟩`), and `iapply`/`$$` fails with `IntoWand` on syntactically equal-looking
terms. Fix: name each generation's resources by a definition over one `[hG : HeapGS]` and use it at
`(hG := ⟨G, atCtx L⟩)`; predicates over `GooseGlobalGS` alone (`walCrashWal`) are fine.

**Next, the assembly** (`memberGen_crash_law_holds`, one named hypothesis per blocker). Design:
* `Keep L := memberKeep KeepF KeepB L`, two abstract keep pieces (parameters) for the blocked parts:
  `clusterFacts …` (persistent) `∗ £ 1 ∗ (KeepF L ∨ memberKeepR KeepB L)`, where `memberKeepR` =
  `∃ h νk γn ρo r cid …, memberDurKeep ∗ memberWalKeep h ∗ dbCrashKeep … ∗ snapDirKeep … ∗ osPathDur R sd J ∗
  memberRestartFacts γ' ρo id ∗ KeepB L ∗ ⌜h.toWalA = etcdWalArea … ∧ h.md = walMetaEnc id cid ∧ h.dir =
  srvWalDirOf dd ∧ …⌝`. The equation `h.toWalA = etcdWalArea …` is needed: `memberWalKeep`/`walInv_crash` are at
  `h.ext`, the law's `crashRest` at the ambient `ExtSemantics`; `cases h` + `subst` makes `h.ext` the ambient
  `inferInstance` definitionally.
* Named hypotheses (each an `abbrev memberCrash.<name>.law : Prop` with a docstring naming its blocker):
  - **B4** `memberFirstCrash.law KeepF`: `KeepF L` (and the crash's inputs) `={⊤}=∗ memberFirst` at `L'`.
  - **B1** `memberImage.law KeepB`: `KeepB L`, the backend's `fileHoldsM i0 D'` (from `dbCrash`) and
    `memberDurOut` give the image rows `srvRLogLb A`, `i = ai0 + |A|`, `imageRestAt`, `imageStOk`, `mvccImage`,
    `confAt`, `v3ConfStateIs`, `memStorRegAuth M`, and the backend's `fileHolds (backendPathOf dd) D`
    (the backend file name: B1's too).
  - **B2** `σ.b ≤ i` and **B3** `bootLen ≤ i`: two pure hypotheses over B1's outputs (as stated they are false
    in some runs, ledger 2026-11-25; T4's restatement of `srvCrashImageAt` replaces them).
  - **D-T7-1**: `snapDirKept` from `snapDirKeptR` (the ledger's restatement makes it `snapDirKeptR_of`).
  - **D-T7-2**: the snapshot directory's row of `srvCrashImageAt` (`snapDirInvH … ∗ monoNatAuthOwn γm 1 c`)
    from `snapDir_crash`'s `snapDirKeep` at `L'`.
  - **A1** `∀ st st', Q st st' → BoltCrashWhole (· = i0) st st'` (and `W1`), a plain hypothesis on `Q`
    until `etcdCQ` has it.
* Order of the proof: `memberWal_crash` → `dbCrash` (`Dx` = the WAL's `D`) → `crashRest_treeWf'`,
  `crashRest_treeS'` (`V'.2 = []`, `osShared L' R V'`; the WAL directory's call permission's half out of
  `osCallPerms`) → `osPathDur_lookup` → `snapDir_crash_law_holds` (its `snapDirOwn`/`snapSlot`s from the
  shared claims of `dd`'s directories at `L'`: still to write, D-T7-4) → `memberDur_crash` → the image
  hypotheses → `memberRestart` at `L'` (`memberRestartFacts`, `clusterFacts` moved to `L'`: check they are
  generation-free by `.rfl`, as `memberDurOut_gen`).

### T7 status and handoff (2026-11-25, session 3; branch `etcd-safe-t7`)

Coordinator's ask: write `memberGen_crash_law_holds` with one named hypothesis per blocker (B4, B1, B2, B3, D-T7-1,
D-T7-2, A1), the extra `£ 1` in `Keep` (T8's obligation); then D-T7-4's slots; check the facts carry over.

**Done** (built on fk-lean2, `…dist.crash.MemberCrash`, exit 0; no axiom, no `sorry`):
* `memberClusterFacts` (wrapper over one `HeapGS`) and `memberClusterFacts_gen` (`.rfl`): the cluster's facts carry
  over.
* `memberRestartFacts_gen`: a restart's facts carry over **except `idPfxInv`**, which is heap-level (its invariant
  holds the generators' `prefix` field points-to on the old heap). New blocker **B6**, ledger 2026-11-25
  ("`memberGen`'s restart case asks for the old incarnation's `idPfxInv`…"): as stated, `memberRestart` is
  unprovable after any crash. The lemma takes the new generation's `idPfxInv` as an input; the assembly takes it as
  the named hypothesis B6.

**Not done: the assembly.** Two plumbing facts found while reading its inputs, which fix `Keep`'s pure rows:
* (instances, B7, internal to T7's `Keep`, no spec change) Three file-system instance sources meet: the law's ambient
  `[ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]` (its `crashRest`), the WAL's `h.ext/h.semOk/h.has` (`walInv`,
  `walInv_crash`), and the backend's and snapshot directory's `theFs GF = some c` (`onFs`: `dbCrashKeep`'s
  `bbolt.fileHoldsM`, `snapDir_crash.law`'s `crashRest` at `c`'s instances; `theFs` is a `Classical.choice`). `Keep`
  must carry `⌜h.toWalA = etcdWalArea …⌝` and `⌜theFs GF = some ⟨‹_›, ‹_›, ‹_›, fa, fsa, ne⟩⌝` (ambient ones), and the
  proof `cases`/`subst`s them before applying each crash lemma.
* (D-T7-4) `snapDir_crash.law` takes `snapDirOwn (snapDBPath sd)` and `[∗list] i ∈ snap.allW64, snapSlot sd J V' i`
  at `L'` (each slot: `osInv`, `osSharedInv R`, `osPathS R sd dq J`, a call permission share, the claim on index `i`'s
  name `osNames J (.only [snapDBName i]) 1 …`, `PathFits`). They come from `osShared L' R V'` (`crashRest_treeS'`):
  the whole claim `osNames J (.except []) 1 (namesOf V' J …)` of `sd`'s directory split into `.except snapDirNames`
  and the `2^64` singletons (a lemma over `snap.allW64` by induction, no `[∗list]` materialized: never `iframe` it),
  the path `osPathS R sd dq J` from the claims of `dd` and `member` (fractions split off `osShared`'s whole claims
  along `osPathDur`'s spine), and the call permission from `osCallPerms R`.

**Next, in order:**
1. `memberKeep C cfg id KeepF KeepB L := memberClusterFacts ∗ £ 1 ∗ (KeepF L ∨ memberKeepR KeepB L)` (`£ 1` for
   `snapDir_crash.law`: T8's obligation), `memberKeepR` with the rows of session 2's design plus B7's two pure rows and
   `memberRestartFacts γ' ρo id`.
2. The hypotheses, each an `abbrev memberCrash.<name>.law : Prop` with its blocker in the docstring: `memberFirstCrash`
   (B4), `memberImage` (B1), `memberImageB` (B2, pure, "false in some runs as stated; replaced by T4's restatement"),
   `memberImageBoot` (B3, likewise), `snapDirKeptOf` (D-T7-1: `snapDirKeptR ⊢ snapDirKeptF` at the law's roots),
   `memberSnapRow` (D-T7-2: `snapDirKeep` at `L'` gives the image's snapshot row), `memberPfx` (B6: the new
   generation's `idPfxInv`), `hA1 : ∀ i0 st st', Q st st' → BoltCrashWhole (· = i0) st st'` (A1, until `etcdCQ`), and the
   law's own premise `Q → W1 walCodec` (not a blocker).
3. The proof, in session 2's order, with D-T7-4's split lemma (above) proved first in `MemberCrash.lean`.

### T7 status and handoff (2026-11-25, session 4; branch `etcd-safe-t7`)

**Done** (`dist/crash/MemberCrash.lean`; built on fk-lean2, `…dist.crash.MemberCrash`, 4515 jobs, exit 0; tier check ok; no axiom, no `sorry`):
* **D-T7-4's split** (`section slots`): `snapSlots_of` (induction over an index list: each index's fresh claim
  plus half of the remaining path/call shares gives `snapCrash.snapSlotF`), `snapDir_split` (the new generation's
  whole claim `osNames J (.except []) 1 (namesOf V J (.except []))` with a path share and a call share ⊢ every
  index's slot over `snap.allW64`, the claim on `db` (for B1), and the `.except snapDirNames` claim with shares,
  i.e. `snap.snapDirOwn`'s body). Over `WalFs.osNames_split_only`; `allW64` is never unfolded and no context
  search runs next to its `[∗list]` (every step frames by name).
* **`memberKeep`** (`section keep`): `memberClusterFacts ∗ £ 1 ∗ (KeepF L ∨ memberKeepR C cfg id (KeepB L))` at
  `⟨G, atCtx L⟩`; `memberKeepR` = `∃ k : MemberKN`, pure rows (`k.γ = {C.γ with reg}`, `k.h.dir = srvWalDirOf dd`,
  `k.h.md = walMetaEnc id k.cid`, `k.γ.snapLoc id = some k.γd`, `∃ c, theFs GF = some c`), `memberRestartFacts`,
  `memberDurKeep`, `memberWalKeep`, `dbCrashKeep γb (backendPathOf dd) i0 Dl Dn pd`, `memberSnapKeep` (snapDirKeep
  at the image's `img`/`Rm`), `osPathDur h.R (snapDirOf dd) J`, `KeepB k`.
* **Named hypotheses**: `memberFirstCrash.law` (B4), `memberImage.law` (B1, with B2/B3's bounds as its pure
  output `memberImageB σ i ∧ memberImageBoot γ i`, each a named def whose docstring says "false in some runs as
  stated; replaced by T4's restatement"), `memberPfx.law` (B6), `snapDirKeptOf.law` (D-T7-1). A1 and W1 are plain
  premises on `Q` of the theorem.

**Decisions (session 4).**
* B7 needs no row for the WAL: `h.has.sem_eq` and the ambient `HasExt.sem_eq` give `h.ext = ‹_›` (as
  `snapDir_crash_law_holds` does); `FsSemOk`/`HasExt` are `Prop`s (`Subsingleton.elim`). Only `∃ c, theFs GF = some c`
  is kept (the `onFs`-wrapped resources and `snapDir_crash.law` need `c`).
* B2/B3 are not separate hypotheses: as standalone `∀ σ i` entailments they would be false outright (making the
  law vacuous), so they are B1's pure output, named (`memberImageB`, `memberImageBoot`).
* D-T7-2 needs no hypothesis for this law: the image's snapshot row is `snapDirKeep_handle`'s handle at `L'` plus
  the counter authority `monoNatAuthOwn γm 1 c`, `c ≤ i+1`, which B1 returns (`memberImageRows`). The token is
  dropped (D-T7-2 stays a defect for the *next* crash, T4/T8).
* Q4 (fresh registry): `memberRestartFacts` fixes `ρo.rd.raft = ⟨γ', [], 0⟩`, so the image at a fresh `r'` needs
  `ρo' := ρo` with `rd.raft := ⟨{γ' with reg := r'}, [], 0⟩` and a transport lemma (the bodies don't read `reg`:
  `Alloc3.lean`'s `*_reg` are `entails_refl`; expect `.rfl` up to the pure row).

**Next: `memberGen_crash_law_holds`** with
`(hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (hA1 : ∀ i0 st st', Q st st' → BoltCrashWhole (· = i0) st st')
(hB4 : memberFirstCrash.law C cfg id KeepF Q) (hB1 : memberImage.law cfg id KeepB) (hB6 : memberPfx.law)
(hD1 : snapDirKeptOf.law) : memberGen_crash.law C cfg id (memberKeep C cfg id KeepF KeepB) Q`. Steps:
1. `cases L`/`cases L'` and the context equations so `atCtx L` is `L` definitionally.
2. First case: `hB4` (with the law's credit), frame the cluster facts (`memberClusterFacts_gen`).
3. Restart case: `obtain` `k.h`'s instances equal to the ambient ones (sem_eq), then `memberWal_crash` (D = []),
   `dbCrash` (`Dx` = the WAL's `D`, `i0 ∉ Dx` and `Named V'.now i0`: **still open**, from the backend file's
   durable name: add to `memberKeepR` as a durable path of `backendPathOf dd` — `osPathDur` gives the spine
   but not the file entry; a `nameCrash` for `db` in `J` is what's needed — or into B1's keep),
   `crashRest_treeS'` (→ `osShared L' R V'`), `osPathDur_lookup`, `snapDirKeptR_of` + `hD1`.
4. **The path at `L'`** (T7's own, not yet written): `osPathS R sd (own q) J` at `L'` from `osShared`'s
   `[∗list] j ∈ dirsOf V'` whole claims along `osPathDur`'s spine (claims `.only [c]` split off each spine
   directory; the directories pairwise distinct and in `dirsOf V'`, from `TreeWf` and the walk). Then
   `snapDir_split` at `L'` and `snap.snapDirOwn` via `onFs_some`.
5. `snapDir_crash_law_holds` (second credit from `memberKeep`), `memberDur_crash` (the law's credit; the WAL
   directory's call permission's half from `osCallPerms R`), `hB1`, `hB6` + `memberRestartFacts_gen`, the Q4
   transport, and `srvCrashImageAt` assembled (`srvFilesC`: `walFilesC` with `a.dir = h.dir`, `B1`'s `fileHolds`).

### T7 status and handoff (2026-11-25, session 7; branch `etcd-safe-t7`)

**`memberGen_crash_law_holds` proved** (`dist/crash/MemberCrash.lean`, out of its comment; built on fk-lean2,
`lake build …dist.crash.MemberCrash` green, 4515 jobs; `#print axioms`: `propext`, `Classical.choice`, `Quot.sound` and
the reviewed interim axiom C-I1 `backend.dbCrash`, no `sorry`, nothing new). Statement unchanged from session 6:
`(hQ) (hA1) (hB4) (hB1) (hB1n) (hB6) (hD1) : etcd_dist.memberGen_crash.law C cfg id (memberKeep C cfg id KeepF KeepB) Q`.

* The blocker (T6's `img` of the old generation) closed by the coordinator's option (a) (ledger 2026-11-25, decision
  recorded): `mvcc.api.mvccImage_gen` (`EtcdBackend.lean`, `.rfl` inside the sealed module: `⧖` is global ghost
  state), `srvImageM_gen` (`etcdserver/ImageOn.lean`), and T6's `snapDir_crash.law` takes `img img'` with
  `□ (∀ j Dt, img j Dt -∗ img' j Dt)`. Both generation laws fix the Go context (`{L with goose_go_local_context :=
  lctx}`): `go.Semantics` takes a `GoLocalContext`. Only importer of the T6 law: `MemberCrash`.
* `etc/tier-check.py --check` ok. `etc/api-check.py etc/api/backend.txt --check` reports one error that predates this
  session (`MemberCrash` imports `backend.CrashInterim`, not importable; the C-I1 interim axioms' module).
* **Left for T8/T10**: the named hypotheses: B4 `memberFirstCrash.law` (T8's boot phases), B1 `memberImage.law` and
  `memberDbNamed.law` (T10's backend image invariant and the `db` file's durable name), B6 `memberPfx.law`, D-T7-1
  `snapDirKeptOf.law`, `hQ` (W1) and `hA1` (bbolt's crash premise, until `etcdCQ` has it); T8 builds `memberKeep`
  (the second later credit, `KeepB`, the spine `member/snap` with its root rows) and applies the law; D-T7-2 stays
  a defect for the next crash (T4/T8); C-I1 (`dbCrash`) is interim.

### T7 status and handoff (2026-11-25, session 6; branch `etcd-safe-t7`)

**`memberGen_crash_law_holds` written, stopped one step short** (`dist/crash/MemberCrash.lean`, the last section, in a
block comment marked WIP so the file builds; no axiom, no `sorry`). With the comment removed, `lean-check` on fk-lean2
(`etcd-safe-p8` worktree) elaborates every step of the session-5 plan and reports **one error**: the snapshot row of
`srvCrashImageAt`. Statement: `(hQ) (hA1 : ∀ i0 st st', Q st st' → BoltCrashWhole (· = i0) st st') (hB4) (hB1) (hB1n)
(hB6) (hD1) : etcd_dist.memberGen_crash.law C cfg id (memberKeep C cfg id KeepF KeepB) Q`.

* **The blocker** (ledger 2026-11-25, "T6's `snapDir_crash.law` keeps the image predicate `img` of the old
  generation"): the kept `snapDirKeep`'s `img = srvImageM γ.authOn γ` is at the old generation's `HeapGS`, the image
  wants the new one's; `mvccImage` is `@[no_expose]` and takes the `HeapGS`, so no `.rfl`. Proposed: an mvcc API law
  `mvccImage_gen` and `img → img'` in T6's law. **Decision needed** before T7 can finish.
* New, compiled (outside the comment): `memberRestartFacts_cluster` (the restart facts give `ρo.rd.raft = ⟨γ,[],0⟩`,
  `c0 = 0` and `isCluster γ.cl srvClusterN`), `memberRestartFacts_reg` (the facts at a fresh registry, term-level:
  `BI.sep_mono (pure_mono …) .rfl`), `crashImage_of` (the image `srvCrashImageAt` at the fresh registry from
  `memberDurOut`, `memberImageRows`, `walFilesC`, the handle and `ghostMapAuth r' 1 ∅`; its `srvImageM` at
  `{γ with reg := r'}` **is** `.rfl`: the registry is not read).
* Recipe learnt (for the rest of the proof): destructure `L`, `L'` (`⟨fl, lc, nh, gs, th, cr⟩`), `subst` the context
  equations, then `letI hG : HeapGS .hasLC GF := ⟨G, L0⟩` (without it `imod` finds no `BIFUpdate`); pass every
  generation-`L'` instance explicitly (`(hG := ⟨G, L1⟩)`, `(L := L1)`), never an anonymous constructor of `FsCtx` at
  `L1` (`theFs` at `L1`: `backend.theFs_eq GF (hG := …) (S := Sc) …`; `FsCtx`'s `hG` is a structure parameter, so
  `theFs` at `L0` is not `theFs` at `L1`); `iexact` unifies only reducibly, so a row equal by unfolding goes through
  `iapply (show P ⊢ P' from .rfl)` (or `have e : P ⊢ P' := .rfl` before `unfold`). `srvClusterN_rnDurKN` is not
  imported here: its proof is inlined.
* Checking: `/shared/tmp/t7-chk.sh [-a] [--goal L:C]` copies the file to fk-lean2's `etcd-safe-p8` worktree and runs
  `etc/lean-check.py` there (seconds per edit).

### T7 status and handoff (2026-11-25, session 5; branch `etcd-safe-t7`)

**Done** (`dist/crash/MemberCrash.lean`, no axiom, no `sorry`; build evidence below):
* The two open items of session 4, decided:
  - **The backend file's durable name goes in B1's keep `KeepB`**, as the named hypothesis `memberDbNamed.law
    KeepB` (crash rest in, `V'.now.entry J "db" = some (.file i0)` out, `KeepB` and the crash rest back). Why not
    `memberKeepR`: the record `dbCrashKeep` holds the claim on `db` (`bPath`), so no `nameCrash` can sit beside it
    (`nameCrash_crash` needs the claim); the name's commits are the backend's run's (bbolt's `Open`, the snapshot
    rename's `renamedDur`), which T10's invariant tracks. T8 only threads `KeepB`. The theorem gets one more
    hypothesis than session 4's list (`hB1n`).
  - **The path at `L'`** (`snapClaims_new`): from `osShared`'s whole claims, the spine `dd/member/snap` at the
    fraction `1` (claims `.only [member]`, `.only [snap]` split off `jd`'s and `jm`'s) and `J`'s whole claim. For it,
    `memberKeepR` now keeps the **concrete spine** `osSpineDur k.jd [member, snap] k.J` (not `osPathDur`; T8 builds
    it the same way, `osSpineDur_snoc`), with pure rows (T8's, from the boot's roots): `(dd, jd) ∈ R`,
    `(h.r, h.jr) ∈ R`, `h.r ≠ dd`, `IsUnder h.r h.dir`, `snapDirOf dd = joinPath dd [member, snap]`, and
    `∀ i, PathFits (snapDBPath sd i)` (`snapDir_split`'s premise). `MemberKN` gains `jd`.
* Pure geometry (`section geom`): `walk_two`; `notInArea` (no file of `J` is in a WAL area directory: `J`'s parent
  `jm` is a child, the area `jr` a root; what `walInv_crash`'s `hD` and `snapDir_crash.law`'s disjointness need);
  `mem_dirsOf`; `spineDirs` (`jd`, `jm`, `J` in the tree, pairwise distinct); `namesOf_only_cur`.
* `osCallPerms_two` (the data directory's and the WAL area's whole call permissions, at the keys of paths below
  them), `osCallPerm_halve`, `root_ne_nil`.
* `memberWal_crash` generalized to files `D` taken before it (`hD : ∀ i ∈ D, ¬ InAreaDir V'.now h.jr i`), its
  post gains `∀ i ∈ D', InAreaDir V'.now h.jr i`.
* `memberImage.law` (B1) returns `memberDurOut` (the image needs raft's state and vacancy after it).

**Next: `memberGen_crash_law_holds`** (`(hQ) (hA1) (hB4) (hB1) (hB1n) (hB6) (hD1) : memberGen_crash.law C cfg id
(memberKeep C cfg id KeepF KeepB) Q`), in this order (each step's lemma exists unless marked *new*):
1. `intro L L' V' hL hL'`; `obtain ⟨fl, lc, nh, gs, th, cr⟩ := L` (and `L'`), `simp only at hL hL'`, `subst` (as
   `BootBad.serverBadWp`), so `atCtx L` is `L` up to whnf. `iintro Hk Hlc #Hcr Hrest #Hosi` (`crashed`, `osInv`
   persistent). `iunfold memberKeep at Hk`; `⟨#Hcf, Hlc2, (HF | HR)⟩`; `memberClusterFacts_gen` for the cluster row.
2. First case: `hB4 L L' V' rfl rfl $$ HF Hlc Hcr Hrest Hosi`; `memberGen` = facts ∗ `ileft`.
3. Restart case: `iunfold memberKeepR`; `⟨%k, %hk, #Hrf, Hdur, Hwal, Hdb, Hsnap, #Hsp, HKB⟩`. Destructure `k` and
   `k.h` (`WalH` = `⟨⟨ext, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γ, md, γh⟩`),
   `subst` `ext = S` (`has.sem_eq.symm.trans` the ambient's; `semOk`/`has` are proofs, defeq), likewise `c`
   (`⟨S, ok, has, fa, fsa, ne⟩`); `hfs' : theFs (hG := new) = some c := hfs` (defeq: `theFs` ignores `hG`);
   `haveI := inj`.
4. Old generation: `iunfold memberWalKeep at Hwal` → `⟨Hwi, Hwt, #Hsh⟩`; `osSharedInv_rootsOk` → `RootsOk R`;
   `crashRest_treeWf'` → `TreeWf R V'.now`; `osSpineDur_crash … [member, snap] jd J $$ Hsh Hrest Hsp` → walk;
   `walk_two` → `jm`, `h1`, `h2`.
5. `hB1n L L' k Q [] false V' $$ HKB Hrest` → `hdb`; `dbCrash … (hA1 i0) [] (by simp) V' ⟨J, _, hdb⟩ ⊤ $$ Hdb Hcr Hrest`
   → `D'`, `fileHoldsM i0 D'`.
6. `memberWal_crash L L' h Q hQ V' [i0] (notInArea hwf h1 h2 hrR hdb …) ⊤ … $$ [Hwi Hwt Hsh] Hcr Hrest` → `W'`, `Dw`.
7. `crashRest_treeS' … (Dw ++ [i0]) …` → `V'.2 = []`, `osShared (L := L') R V'` (`⟨#Hsh', -, Hperms, -, Hall⟩`),
   crash rest at `true`. `snapClaims_new … hwf hRok hdR hsd h1 h2 $$ Hsh' Hall` → path `1`, `J`'s claim.
   `osCallPerms_two R dd r sd dir … hrne.symm (isUnder from hsd: isUnder_joinPath) hunder $$ Hperms`;
   `osCallPerm_halve` for the WAL's half.
8. `snapDir_split … 1 1 ⊤ … hfit $$ Hosi Hsh' Hp Hcs HJ` → slots, `db`'s claim, `q' qc'` path/perm, `.except` claim;
   `rw [← Qp.half_add_half q', ← Qp.half_add_half qc']`, `osPathS_frac`/`osCallPerm_split`; `snapDirOwn` (`unfold;
   rw [onFs_some hfs']`), the slots as `snapSlot` (`have hslot … onFs_some hfs'`, `simp only [hslot]`; never
   `iframe` next to the list).
9. `osPathDur` at the old generation from the spine and the rows (`unfold osPathDur; iexists dd, jd, [member, snap]`);
   `osPathDur_lookup` → `lookupH`; `snapDirKeptR_of` + `hD1` + `onFs_some hfs` → `snapDirKept`.
   Disjointness for `snapDir_crash.law`: `x ∈ Dw` by `notInArea` (with `hwp`), `x = i0` by uniqueness at `J`
   (`db` ≠ `snapDBName i`: `bootSnap.snapDBName_length`). Apply `snapDir_crash_law_holds L L' c c Q true V' (Dw ++
   [i0]) R J sd γd img Rm Rm …` with `Hlc2`, `Hsnap`, `Hcr`, `□ (∀ j, Rm j -∗ Rm j)`, the kept, `Hsh ∗ Hrest`, the own
   and slots → `snapDirKeep` at `L'` (keep its handle: `snapDirKeep_handle`).
10. `memberRestartFacts` → `ρo.rd.raft = ⟨γ, [], 0⟩` and `isCluster γ.cl srvClusterN` (*new* small lemma: unfold,
    `srvRaftLogInv` → `srvClusterOk` → `isCluster`); `memberDur_crash … ⊤ CoPset.subseteq_top srvClusterN_rnDurKN $$
    Hdur Hcl Hlc [Hwc Hcw]` → `S σ l`, `walFilesC`, `memberDurOut`. Watch the pitfall: `memberDur_crash`'s
    `isCluster` was elaborated with instances Lean picked; if `$$` fails, wrap it as `memberIsCluster` over one `HeapGS`.
11. `hB1 L L' V' k S σ l D' q'.half qc'.half hD' $$ HKB Hdo Hfm Hp2 Hc2 Hdbc` → `memberDurOut`, `memberImageRows`,
    the bounds.
12. Registry (Q4): `ghost_map_alloc_empty (K := Loc) (V := MemStorNamesRec)` → `r'`; `γ' := {γ with reg := r'}`,
    `ρ' := {ρo with rd := {ρo.rd with raft := ⟨γ', [], 0⟩}}`; *new* `memberRestartFacts_move` (as
    `memberRestartFacts_gen`, plus `rw [hr]` and the `*_reg` transports, `entails_refl`, of `Alloc3.lean`:
    `srvRaftLogInv`, `kvInv`, `srvPropMint`, `srvRdCtxInv`; `srvRLogLb_reg` for the image), with `hB6 L' ρo`.
13. `memberRestart` at `L'`: `iright; iexists ρ', γ'`, `⟨r', rfl⟩`-style pure row (`γ = {C.γ with reg := r}`),
    `srvCrashImageAt γ' ρ' id dd S σ i A D m ∅`: rows from `memberDurOut` (`.rfl` across generations,
    `memberDurOut_gen`), `memberImageRows`, the bounds, `srvFilesC` (`walFilesC` at `{h.toWalA with W := W'}`, `a.dir =
    h.dir = srvWalDirOf dd`), the snapshot row (`snapDirKeep_handle` at `L'` + the counter authority; `srvImageM`
    at `γ'` is `srvImageM` at `γ` if it does not read `reg`, else a transport lemma).

Build evidence (session 5): fk-lean2, worktree `etcd-safe-p8` at `f27b5f6d36`, `lake build
…dist.crash.MemberCrash`: `[4515/4515] Built …MemberCrash`, `Build completed successfully (4515 jobs)`, exit 0;
one linter warning (`walk_two`: the `walk` argument of the inner `simp only` is unused). Helper:
`/shared/tmp/t7-build.sh` (pushes `HEAD` as `etcd-safe-p8` to fk-lean2 and builds the module; log
`/shared/tmp/t7-build.log`).

## T10 design: the backend's image across a crash (2026-11-25, branch `etcd-safe-t10`; design only)

Base `etcd-safe-t7` @ `7f26ddec0a`. Discharges T7's `memberImage.law cfg id KeepB` and `memberDbNamed.law KeepB`
(B1), with B2 and B3. Draft statements: `dist/crash/BackendImage.lean` (defs tier, definitions and `abbrev` laws
only; checked with `etc/lean-check.py` on fk-lean2's `etcd-safe-p8` worktree, `/shared/tmp/t10-chk.sh`, 0 errors).
No proof, no axiom, no `sorry`, no shared statement edited.

### 1. The invariant

**Where it lives.** Not in `memberKeepR` (T7): the record `dbCrashKeep` is used at *every* commit
(`dbCrashKeep_announce`, `_half`), so the running backend must hold it, and the crash frame gets it back only
through an invariant with a crash token (the `walInv`/`rnDurInvK`/`snapDirInvK` shape). The natural place is
the backend's commit invariant `cmtInv` (`backend/InvBackend.lean`), which already holds the committed data's
`dbHalf γ.db Dc` (the half `dbCrashKeep` absorbs) and is opened at each commit point:

* `cmtBody` becomes, for a crash-tracked backend (opened with `dbOpts`, etcd's default),
  `∃ Dl Dc pd, dbCrashKeep γ.db i0 Dl Dc pd ∗ KB Dl Dc pd ∗ fkRd … ∗ cmtRegs … Dc` (or `bStopped`), and
  `cmtInvK := inv cmtN (cmtBody ∨ crashed ∗ token γk)`; `KB` is the client's **crash payload** (a parameter of
  the backend's names, as `W`/`Pk` are), untracked backends (tests, `mvccfull`, defrag's temporary) take
  `KB := True` and the old body.
* The backend applies three **client laws** on `KB` (`kbAnnounce.law`, `kbLand.law`, `kbSync.law`, drafted):
  (a) at `unsafeCommit`'s hook step, after `OnPreCommitUnsafe` and before bbolt's `Commit` (with
  `dbCrashKeep_announce`): `KB Dl Dn none ∗ CV S ==∗ KB Dl Dn (some S) ∗ CV S`, `CV S` the batch lock's view of
  the session's data `S` (the lock's `W`, `Pk`, the readers' quarter, the hook's keys, the tracked buckets: what
  `obsWand` already gets); (b) at the commit point inside `dbCrashKeep_half`: `KB Dl Dn (some S) ⊢ KB Dn S none`
  (ghost); (c) after the commit returned, holding the fresh write transaction (`t.tx = begin(true)`): the
  **resync** `KB Dl Dn pd ==∗ KB Dn Dn none`, with the record's resync derived from C-I1 as
  `_clear; _close; _new` (no new axiom; needs C-I1's record without the path, below).
* The server's payload: `KB Dl Dn pd := bkPayload γ ρ Dl Dn pd ∗ ciFloorAuth γc (ciOf Dl)` (drafted:
  `bkPayload`, every data a crash can leave is an image, `bkImgAny`; `ciFloorAuth` a monotone counter at the
  stored index of the fallback, raised by (c), whose lower bound `ciFloorLb γc j` the own snapshot's `SaveSnap(j)`
  takes after its `ForceCommit`: B2's own-snapshot case). Beside it, in the **server's** crash-aware invariant
  (`bkKeepInvK`, T10's, the token in `KeepB`): the durable name of `db` (below), the snapshot directory's removal
  counter's authority `monoNatAuthOwn γm 1 c` with `c ≤ max(ciOf Dl, σ.b) + 1` (the apply thread keeps a
  fraction-free view through the invariant instead of owning it), and which backend (`γb`, `i0`) is current.

**What each commit deposits.** The image facts `bkImg γ ρ i A S m` of the announced data `S` (rows of
`srvCrashImageAt`: `srvRLogLb A`, `i = ai0 + |A|`, `imageRestAt`, `imageStOk`, `mvccImage`, `confAt`, the
membership row) at the hook step, from: (i) mvcc's **`mvccImage_commit.law`** (proposed, mvcc API: the writer's
resource `W` at a commit's hook step gives `mvccImage S σ.log σ.crev u` for mvcc's state `σ`, `σ.pending = none`;
the generalization of `mvccImage_snapshot.law`, whose AU already fires at `Snapshot`'s commit), (ii) **the image
row of the batch lock's invariant** (`batchLockInv`, T10's new row): whenever the batch lock is free, the stored
index's mirror `mm.1 = i` comes with a committed prefix `A` reaching `i`, mvcc's state at the KV model of `A`
and the tracked buckets at `restModel … A`. The apply thread re-establishes the row at each `Unlock` (it holds
`srvRLogLb A` and the applied log; the row is what it already knows at quiescence, `stop_imageAt`, made true at
every unlock).

**Specs it touches** (shared = T4's / the lead's / another owner's; own = T10's):

| spec / definition | change | owner |
|---|---|---|
| C-I1 `dbCrashKeep` and its six axioms (`backend/CrashInterim.lean`) | the record drops `path` and the claim `bPath` (the crash law never used the name: it takes `Named V'.now i0`); `_new` stops consuming `bPath`, `_close` stops returning it. Needed: the snapshot install renames onto `db` while the old backend still commits (Go's `applySnapshot` closes the old backend only after `kv.Restore`), so the record cannot hold the name. A weakening of preconditions; **needs an `axiom`-skill re-review** | shared (C-I1's owner, the lead) |
| `cmtBody`/`cmtInv`, `newPostK`, `backend.New.spec`, `storage.OpenBackend.spec`, `OpenSnapshotBackend.spec` (their `γ` gains `KB`, `γk`, the post a `dbCrashKeep`-backed invariant) | new crash-aware body; the open's post gives the token | shared (backend's API, `etc/api/backend.txt`) |
| `batchTxBuffered.unsafeCommit`/`commit`/`Commit`, `backend.ForceCommit`, `backend.Close` (`bStopped`), `backend.Snapshot` proofs | apply (a)-(c) and the record laws | T10's (proofs inside the backend) |
| mvcc `mvccImage_commit.law` | new API law | shared (mvcc API) |
| `batchLockInv` (`etcdserver/InvApply.lean`) | the image row | T10's (server internals) |
| `applyEntryNormal`, `applyConfChange`, the deferred `SetConsistentIndex`, the compactor's unlocks, `applySnapshot` | keep the row at every unlock; the install's record swap | T10's |
| `raftNode.start`'s `SaveSnap` (T2's `rnDurInvK` records) | each saved snapshot index `j` with `ciFloorLb γc j ∨ snapSaved γd j` | T2's invariant (coordinate) |
| `srvCrashImageAt`, `wal.crashImage`, `bootstrapCrashContract`, `NewServer.specC` | restated (§2) | **shared: T4's** |
| `memberKeepR`, `MemberKN` (T7) | the `dbCrashKeep` row and the fields `γb i0 Dl Dn pd` leave `memberKeepR` (they move into `KeepB`) | T7's |
| `memberImage.law`, `memberDbNamed.law`, T7's `dbCrash` step | replaced by `memberBackend.law` (drafted) | T7's |

### 2. How it gives T7's laws; B2, B3; the restatement of T4

**`memberBackend.law cfg id KeepB`** (drafted; replaces `memberImage.law`, `memberDbNamed.law` and T7's own
`dbCrash` step, step 5 of session 5's plan): `KeepB L k` (the token of `bkKeepInvK` and of the backend's
`cmtInvK`), `crashed`, `memberDurOut` (for `σ`), the crash rest with nothing taken, the new generation's claim on
`db` and path/call shares ⊢ `∃ i0 i A D m, ⌜V'.now.entry J "db" = some (.file i0)⌝ ∗ crashRest … [i0] … ∗
memberDurOut ∗ memberImageRowsR k dd σ i A D m`. Proof: open both invariants with their tokens (record and
payload out); the durable name of `db` (below) gives the entry; `dbCrash` (C-I1, premise `BoltCrashWhole`) gives
`fileHoldsM i0 D'`, `D' ∈ {Dl, Dn, pd}`; the payload gives `bkImg … D'`; `fileHoldsM` with the new claim gives
`fileHolds (backendPathOf dd) D'`; the counter's authority and its bound with `σ` give `snapRowB2`. T7's proof then
loses its `hB1`, `hB1n` and the `dbCrash` call, and takes `hB1' : memberBackend.law cfg id KeepB`.

**The durable name of `db`** (what `memberDbNamed.law` asked): a `nameCrash`-style promise about the name `db` in
`member/snap` (`backend/FileDur.lean`: `CrashLeaves h J "db" P n` with `osCommitLb n`), kept in `bkKeepInvK`:
`P = (· = some (.file i0))` from the first boot's directory sync (`bootstrapNewWAL`'s; C-I1's notes) and after the
install's `syncDir` (`renamedDur`, which `OpenSnapshotBackend.spec` already gives); **inside the install window**
(the rename issued, its sync not returned) `P = (· = some (.file iOld) ∨ · = some (.file iNew))`, so the keep is a
disjunction over two records (the old backend's, still committing to an inode that may lose its name, and the new
one's, made by `_new` at its open). The rename is one directory entry change: in the crashed tree either `db`
names `iOld` and `<k>.snap.db` names the snapshot's file again, or `db` names `iNew`; the law picks the record by
the entry.

**B2 (the received-snapshot window).** Go's order: the transport saves `<k>.snap.db` durably (`SaveDBFrom`,
`snapSaved γd k`), raft's `Ready` carries the snapshot, the raft loop `SaveSnap`s `k` (synced), the apply thread
waits for it (`<-apply.notifyc`) and runs `OpenSnapshotBackend` (counter to `k + 1`, rename, `syncDir`). A crash
after the `SaveSnap` and before the rename's sync leaves `σ.b = k > i` (the old backend). Invariant (T2's records,
deposited at `SaveSnap`): every saved snapshot index `j` has `ciFloorLb γc j` (own snapshot: `ForceCommit` at
`j` returned before `SaveSnap`, so the fallback's index is `≥ j` after the resync) or `snapSaved γd j` (received).
So after a crash `σ.b ≤ i` or `snapSaved γd σ.b`, and: before the install's take, the file is still in T6's
invariant (`c ≤ σ.b`); after it, if the rename did not survive, the file is back under its name and T10's keep
(which received it from `snapHeld` through `OpenSnapshotBackend`) hands it to the image (`c = σ.b + 1`,
`fileAt … ∗ □ srvImageM … σ.b Ds`). That is `snapRowB2` (drafted).

**B3 (`bootLen ≤ i`).** Reachable values of `i` after a crash once the first `Save` is durable (else B4's first
case, the fork's discard): `0` (no commit since the boot: the meta keys never written, `UnsafeUpdateConsistentIndex`
never saves `0`) and every `k` inside the bootstrap batch (the backend's timer commit between two bootstrap
`AddMember`s, each its own `LockInsideApply` cycle). `restModel c0 boot (A)` is defined for any prefix (`restBootBk`
has empty member buckets, `memBoot` is in memory only), so the image at `i < bootLen` is meaningful: drop the row.
Two leftovers for T4/T3 (not T10's): at `i = 0`, `imageRestAt`'s meta clause must accept absent keys, and a file
whose buckets `NewServer` has not yet committed (a crash after the first `Save` but before the buckets'
commit, if reachable) is T3's backend leftover, not an image.

**New finding (membership row).** `applyConfChange` calls `beHooks.SetConfState` *before* the change's
`AddMember`/`RemoveMember` takes the batch lock with `LockInsideApply` (which moves the stored index): a timer
commit in between stores the new `confState` with the old index `k - 1` (`OnPreCommitUnsafe` writes a dirty
`confState`). `∀ cs, v3ConfStateIs D cs → confStateIs cs m` at `m = confAt (k - 1)` is then false. Not a Go bug
(the restart reapplies entry `k`; in `etcd_safe`'s static cluster only the bootstrap batch has conf changes),
so no `issues/` file; a spec defect (ledger 2026-11-25, "T10"). Weakened row: `confRowW` (the configuration at
`i` or at `i + 1`). A Go test would confirm the window.

**The restatement of T4's `srvCrashImageAt` T10 needs** (exact text: `srvCrashImageAtR`, `wal.crashImageR`,
`snapRowB2`, `confRowW` in the draft file):
1. `wal.crashImage cl S σ i` → `wal.crashImageR cl S σ` (drop `σ.b ≤ uint.nat i`);
2. drop `⌜γ.cl.bootLen ≤ uint.nat i⌝`;
3. `⌜∀ cs, v3ConfStateIs D cs → confStateIs cs m⌝` → `confRowW γ.cl i D m`;
4. the snapshot row `⌜γ.snapLoc id = some γd ∧ c ≤ uint.nat i + 1⌝` → `⌜γ.snapLoc id = some γd⌝ ∗ snapRowB2 γ dd σ i γd c`.
And correspondingly in `bootstrapCrashContract`: drop `σ.b ≤ uint.nat i` and `γ.cl.bootLen ≤ uint.nat i` from its
premise (keep `γ.cl.bootLen ≤ σ.commit`), add the `.snap.db` case (`recoverSnapshot` opens `<σ.b>.snap.db` when
the backend's index is below it: `beExist`/`ci` cases, T9's), accept absent meta keys at `i = 0`. D-T7-2 (the
snapshot directory's token) is independent and stays as proposed.

### 3. Draft statements

`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/BackendImage.lean`, namespace `bkImage`: `confRowW`,
`bkImg`, `bkImgAny`, `bkPayload`, `kbAnnounce.law`, `kbLand.law`, `kbSync.law` (over an abstract `KB` and the
backend's `CV`), `wal.crashImageR`, `snapRowB2`, `srvCrashImageAtR`, `memberImageRowsR`, `memberBackend.law`.
Not drafted (internal to sealed modules, written with their proofs): `cmtBodyK`/`cmtInvK` (backend), the
`batchLockInv` row, `bkKeepInvK`, `mvccImage_commit.law`.

### 4. Estimate and risks

| piece | lines |
|---|---|
| C-I1 restatement (record without `path`) + derived resync lemma + re-review | 50-100 |
| backend: crash-aware `cmtInv` with `KB`, the opens' posts, `unsafeCommit`/`ForceCommit`/`Close`/`Snapshot` re-proved, the backend-level crash lemma | 800-1400 |
| mvcc `mvccImage_commit.law` and its proof inside mvcc | 300-600 |
| server: `batchLockInv`'s image row kept at every unlock (normal entries, conf changes, the deferred index moves, the compactor), `bkKeepInvK` (name, counter, current backend), the install window, `SaveSnap`'s floor/`snapSaved` deposit | 1000-1600 |
| `memberBackend_law_holds` and T7's adaptation | 200-400 |
| total | **2400-4100** |

**Riskiest step: the image row of `batchLockInv` at every unlock.** Today the image is proved only at quiescent
points (the graceful stop, `Snapshot` from the apply thread between entries). At an arbitrary unlock the apply
thread may be inside an entry: the conf-change window above (already forces a weakened spec), entries whose
index moves without the lock (`applyEntryNormal`'s deferred `SetConsistentIndex`, a rejected conf change's
`SetConsistentIndex`: harmless only if the entry wrote nothing), and the compactor's own batch cycles after the
index moved (covered by `mvccImage`'s unfinished-compaction bit, to be checked). Second risk: the install window
(two records, the name's disjunctive crash promise, the `.snap.db` file moving between T6's invariant and T10's
keep). Third: C-I1's restatement must survive review. Do first: a Go test of the conf-change window, then the
row's statement against `applyConfChange`'s proof.

### T10 status and handoff, session 2 (2026-11-25, branch `etcd-safe-t10`)

**Done (the order's step 1; built on fk-lean2, `BackendImage`, `NewServerCrash`, `etcdserver.CrashInterim`: 4521 jobs, 0 errors).** The two approved restatements (coordinator-E, #50 comment 2026-11-25T15:22:46Z,
items 2 and 8; ledger entries marked approved, a new C-I1 entry listing `_new` loses a premise, `_close` returns
less):
* C-I1 without the name: `backend/CrashInterim.lean` (`dbCrashKeep γ i0 Dl Dn pd`; `bPath` gone from `_new`'s
  premises and `_close`'s result; the review's docstring fixes, and `memberDbNamed.law`'s). The install window has
  one record (the fork syncs the directory before it opens the new file): §1's "disjunction over two records" is
  superseded; the `db` name's crash promise inside the window is `iOld ∨ iNew` with only the old record, the
  received file still `snapHeld`/`fileAt … Ds`.
* T4's `srvCrashImageAt` (`etcdserver/InvCrashImage.lean`): `wal.crashImageR`, `confRowW`, `snapRowB2` moved there
  from the draft (the draft `dist/crash/BackendImage.lean` keeps only T10's own definitions and laws);
  `bootLen ≤ i` dropped. `bootstrapCrashContract`: two cases, the backend kept (`σ.b ≤ i`, no `bootLen ≤ i`) and
  the `.snap.db` recovery (`i < σ.b = j`, the caller gives `<j>.snap.db` holding an image `Ds` at `j`, the post at
  `(j, Ls, Ds)`). `σ.b ≤ i` could not be dropped outright: with only the old backend file in the pre, Go opens the
  `.snap.db` when it exists and the post at the old `D` would be false. "Absent meta keys at `i = 0`" needed no
  change: `imageRestAt` already accepts them (`encMeta 0 = none`).
* Fixed what they broke: `srvCrashImageAt_disk` (`NewServerRAt.lean`) now returns the graceful image or the crash
  image with the reason (`¬ (i ≤ σ.commit ∧ σ.b ≤ i ∧ bootLen ≤ i ∧ conf strict)`); `NewServer.wp_proofC`'s one WIP
  `sorry` (T4's, unlinked) takes all the non-graceful cases; `bootstrapAtR_of_crash` takes the first case;
  `memberCrash.crashImage_of` builds the weakened rows from T7's strict ones. The C-I2 law's docstring says the new
  case needs its own `axiom`-skill review before the law becomes an axiom.

**The riskiest step, refined by reading the protocol (no Lean yet).** The image row belongs in the apply protocol's
invariant `consInv` (`InvApply.lean`), not in `batchLockInv`: the protocol's state `s = (k, p, eff, pending)`
already says what a commit stores (`commitOk s m`: `eff ≤ m ≤ p`, `commit_save_au`), and the steps that move it are
few (`hook_set_au`, `writes_done`, `skip_done`, `ci_advance_au`, `ci_swap_au`, the freeze). Proposed row, in
`flightInv`'s `false` branch (and kept through the `pending` one): `∃ A, srvRLogLb A ∗ ⌜uint.Z s.p = ai0 + |A|⌝ ∗
⌜∀ m, eff ≤ m ≤ p → the KV model and `restModel` of `A`'s prefix at `m` are `A`'s⌝` (the entries in `(eff, p]` wrote
nothing). Then at a commit `commit_save_au`'s `Ψ` gets the image index `m` with a prefix whose models are the batch's;
`mvccImage_commit.law` and the hooks' keys (`CV S`) give `S`'s image. Obligations: `skip_done` takes "entry `i` is
model-neutral" from its callers (`applyEntryNormal`'s no-write paths, a rejected conf change); `writes_done` takes the
new `A` (the apply thread's `kvApplied`); `confRowW` absorbs `SetConfState` before `LockInsideApply`. The row keeps
`consInv`'s openers (`consInv_open`/`_close`) unchanged if it is added inside `consInvAt`/`consFrozen` with its own
accessor lemmas. Next session: write the row and re-prove the five step lemmas in `InvApply.lean`, then their callers.

**Handoff order** (coordinator, relaying the etcd_safe lead, #50 15:29Z; ledger entries marked approved, not yet
applied). On this branch, before the riskiest step, as they touch the same statements; `NewServer.specC`'s proof is
the lead's `sorry` (T4): edit only its statement and move its callers.
1. **D-T7-2:** `srvCrashImageAt` holds `snapDirKeep` (handle and token), and `NewServer.specC` returns the token.
2. **B6 (a):** `memberRestartFacts` drops `idPfxInv`; `NewServer.specC` allocates a fresh one under the new
   incarnation's names; T7's `memberPfx.law` hypothesis goes.
3. **D-T7-1:** `snapDirKept`/`snapDirKeptF` restated at the law's own `R`; P7's `old_dir` gets `R0 = R` from
   `crashRest_roots`; T7's `snapDirKeptOf.law` hypothesis goes.
4. Then the riskiest step above (the image row in `consInv`), then the design's order.
Base: merge `etcd-safe-main-r4/2026-11-25` (the lead's r3 + d6t4b + t7) once the lead posts its head.


### T10 status and handoff, session 3 (2026-11-25, branch `etcd-safe-t10`)

Base: `etcd-safe-main-r4/2026-11-25` not posted yet (no such branch on origin); not merged.

**Done** (order items 1 and 3; ledger entries marked applied):
* **D-T7-2**: `srvCrashImageAt`'s snapshot row holds `snapDirKeep` (handle and token). New `srvSnapKeep γ id dd`
  (`InvCrashImage.lean`: `∃ γd γm, ⌜γ.snapLoc id = some γd⌝ ∗ snapDirKeep …` at the image's `img`/`Rm`);
  `NewServer.specC`'s post returns it beside raft's crash token, in both outcomes. `srvCrashImageAt_disk`'s graceful
  case returns it (the graceful image keeps the handle, `snapDirKeep_handle`), `NewServer.wp_proofC`'s graceful branch
  frames it (its WIP `sorry`, T4's, unchanged: the non-graceful case keeps the whole image). T7: `crashImage_of` and
  `memberGen_crash_law_holds` pass the new generation's `snapDirKeep` whole (the token is no longer dropped). The
  post's `γm` is existential: T8 ties it to `memberKeepR`'s `k.γm` when it builds the keep.
* **D-T7-1**: `snapCrash.snapDirKeptF` at the law's roots; `old_dir` at `R`; the step lemmas take the law's
  `osSharedInv R` and get `R0 = R` from `crashRest_roots` (moved from `MemberCrash.lean` into `SnapDirCrash.lean`).
  `memberCrash.snapDirKeptR` has `snapDirKeptF`'s body (converted by `iunfold` in the assembly); **T7's
  `snapDirKeptOf.law` (`hD1`) is gone.**

**Build** (fk-lean2, `MemberCrash`, `NewServerCrash`, `CrashInterim`: 4520 jobs, exit 0; tier check ok; no axiom
or `sorry` added: `NewServer.wp_proofC`'s one WIP `sorry` (T4's) unchanged and absorbs nothing new). T7's theorem's
hypotheses now: `hQ`, `hA1`, `hB4`, `hB1`, `hB1n`, `hB6` (D-T7-1's `hD1` gone; D-T7-2 needed none, its token is now
kept).

**Next session, in order** (crash work off the critical path since #50 16:48Z): B6 waits on D7/T8's decision; then
P5's certificate route (below, approved); then the `consInv` image row.

**Not done, stopped (hard rule):**
* **B6 (a)** does not go through as approved: `idPfxInv`'s names are a persistent element of the cluster's `gen` keyed
  by the prefix alone, and a new incarnation keeps `gen` and the prefix, so no fresh `idPfxInv` can be allocated at
  them; any fix restates idutil's shared definitions (ledger, B6 entry, options (a') and (b)). `memberRestartFacts` and
  `NewServer.specC` unchanged; **T7's `memberPfx.law` stays.** Needs D7/T8's decision.

**Handed off (budget):**
* **P5's item (a)** (lead, #50 16:06:56Z; ledger entry "the crash image's WAL row names its history"): (1) `walFilesC`
  names `Hs = walSrvHist d.H` (users: `WalRecsCrash`, `WalRecsH`, `InvRestart` (`srvFilesC`), `SrvCrash`,
  `StopShutdown`, `InvCrashImage`, `MemberCrash`; try in place: `walFilesC a id cid σ Hs sized` with
  `⌜walSrvHist d.H = Hs⌝`, `srvFilesC` keeps `∃ Hs` for the graceful slot and a named variant `srvFilesCH … Hs` for
  the crash image); (2) `srvCrashImageAt`'s files row `∃ Hs, srvFilesCH … Hs ∗ walHistCerts γ.cl sd Hs` (`sd`: the
  snapshot directory's durable indices, as `WalNamesK.sd`; T7 from `rnDurK_crash.law`, whose post must gain the
  certificates: not on `etcd-safe-p5`, so a hypothesis of `memberGen_crash_law_holds`); (3)
  `bootstrapCrashContract`'s two cases: the pre's image row's `walHistCerts` handed to the post unchanged, the post
  naming the opened WAL's history `Hs`; (4) `bootstrapRestartContract`, `srvDiskImageAt` certificate-free.
* **The image row in `consInv`** (order item 4; design in session 2's handoff; ledger entry "the backend's image row
  lives in the apply protocol's `consInv`", approved, internal).
* **C-I2 `.snap.db` review (sound, `notes/axiom-review/c-i2-snapdb.md`) followed up**: the case-2 argument added to
  `bootstrapCrashContract.law`'s docstring and the header's fork updated to the pin `e94f33b50`; the two caller
  obligations on `snapRowB2` recorded on it: (1) the file `<σ.b>.snap.db` in the `c ≤ σ.b` branch is kept by the
  directory's invariant (saved, its `Rm` refuted by the counter at `c ≤ j`; the fork's `purgeFile` no longer purges
  `.snap.db`, `a4d2bb172`), to be taken with `snapDir_take` at the restart; (2) its stored index is `j` by the image
  certificate's `imageRestAt`. No ledger entry needed (nothing could not be kept).


### T10 status and handoff, session 4 (2026-11-25, branch `etcd-safe-t10`)

**Merged `bbolt-crash/2026-11-25` @ `249a3f60fe`** (the bbolt-crash lead's C-I1 restatement, reviewed sound in
`notes/axiom-review/c-i1-monotone.md`, `c-i1-takeput.md`): bbolt's prefix-ordered `BoltCrashWhole`
(`Spec/go_etcd_io/bbolt/CrashPremise.lean` (renamed 2026-12-05: `Spec/go_etcd_io/bbolt/CrashAssumption.lean`)), `dbCrashKeep γ i0 Dl Dn` (no `pd`), `_take`/`_putSame`/`_putStep`
over `dbHalfV`, `dbCrash` with its mask premise; `Tx.Commit.spec` versioned. No textual conflict; followed up toward
the lead's statements: T7's `MemberKN.pd` removed (and `memberImage.law`'s third disjunct); the draft
`dist/crash/BackendImage.lean`: `bkPayload γ ρ Dl Dn`, `kbStep.law` at the commit point (the image of `S` given
there, with `CV S` framed into `Tx.Commit`'s update) replacing `kbAnnounce.law`/`kbLand.law`, `kbSync.law` without
`pd`. The "T10 design" section's announce step above is superseded by this.

**B6: options** (analysis only; the lead decides). Facts that fix the choice: (i) the cross-incarnation freshness
of ids is the issue record's (`GooseLang/Ext/IdIssue`): its crash keeps every entry as `id ↦ none`, and the restart
already gets `idIssueCrashStart hL hL'` in its crash rest (`etcdstart/NetExtsCrash.lean`), which turns an old
`idIssueFragAt hL id g` into `idIssuePastAt hL' id`; `idIssueFrag_past` refutes a new issue of it. So every option
needs one crash step converting `idPfxBody`'s `Ip` facts into past facts at `L'`. (ii) `Gp` (generators by heap
`Loc`) is used only by `NewGenerator` for `idClusterOk`'s clause 3 (distinct generators among a prefix's keys); a new
heap reuses `Loc`s, so clause 3 must be restricted to keys of one incarnation (`k.2 = k'.2`), which makes it
trivial (a key is `(p, inc)`), and `Gp` with its heap points-to can go, if `Ip` tags each id with its incarnation.
* **(a') per-incarnation names.** `gen` keyed by `IdKey` (or `p ↦ γpi`, a per-prefix map `inc ↦ (γip, γgp)` whose
  authority the member keeps: a new key needs an authority, and `gen`'s is the cluster's, allocated once); a fresh
  `idPfxInv` per incarnation allocated by `NewServer.specC` (B6(a) as approved), seeded at the crash with past facts
  for the earlier keys' ids, read out of the old invariants (persistent, open-and-close at `⊤`). Statements:
  `idPfxInv`'s argument becomes a key in `NewGenerator.spec`, `NewServer{,R,Crash}.spec`, `NewServerDist`
  (internal specs, no top-level change), `memberRestartFacts`, the `Alloc*` files. Cost ~600-900 lines (two-level
  names, five spec files and their callers, the seeding). Risk: the seed must cover every earlier key, kept by the
  keep across many crashes.
* **(b) crash-aware `idPfxInv` at the same names.** A cancellable invariant (its token in the member's keep); the
  crash law cancels it at `L`, keeps the authorities, converts `Ip`'s entries (`(inc, g)`: current or past) and
  re-allocates it at `L'` with the same `(γip, γgp)`. `idPfxInv gen p`'s form unchanged, so no spec statement
  changes; `idPfxBody`, `idKeyGenFacts`, `idClusterOk` clause 3, `NewGenerator`/`Next` (217 + 461 lines, the
  body-opening parts), the `Alloc*` files (the token) do. T7's `memberPfx.law` is proved by the crash law. Cost
  ~350-500 lines. Risk: low; the keep gains a token (T8).
* **(c) a generation-free `idPfxInv`** (new). The body holds no heap fact: `Ip : id ↦ (inc, g)` with
  `idIssueElemAt hL id (if inc = cur then some g else none)` at the record's current names `hL`, kept in a ghost
  register (`cur`, with an incarnation ↦ record-name map whose elements are persistent, so `Next` reads
  `cur = gooseIdIssueGS L` from its own key); `Gp` dropped by (ii). Then `idPfxInv` carries over by `.rfl` like the
  other restart facts (`memberRestartFacts_gen` with no exception), nothing is re-allocated, and the crash step is a
  ghost update of the one invariant (`idIssueCrashStart` turns each entry past, `cur` moves to `hL'`). Statements as
  (b) (none at the spec level), plus the register's allocation in `Alloc*`. Cost ~400-600 lines (the register is the
  new part). Risk: medium, in the register's protocol (who holds which half when `Next` and the crash step run).
* **Recommendation: (b)**: it changes no spec statement, uses the extension's crash rest as designed
  (`IdIssue/Crash.lean`'s header names `idPfxBody`), and its only new ownership is a cancel token in the keep.
  (c) is cleaner (no keep row, `memberRestartFacts_gen` without exception) but its register is a new protocol;
  take it only if T8 prefers no token. (a') costs the most and changes five specs. Under all three, clause 3's
  restriction and `Ip`'s incarnation tag are the same first step (`NewGenerator`, `Next`), doable before deciding.

**Build (unfinished at handoff):** fk-lean1, worktree `~/eg/wt/etcd-safe-t10` (moved from `etcd-safe-n7kv-nc2`), targets `MemberCrash`, `BackendImage`, `NewServerCrash`, `backend.CrashInterim` at `6887489844`, started 23:2xZ via `/shared/tmp/fklean1-check.sh`; log `/shared/tmp/t10-s4-build.log` (exit 1: one error, `BackendImage.lean:83` `Decidable (S = Dn)` in `kbStep.law`; fixed after the build with `open Classical in`, as C-I1 opens `Classical`, not rebuilt). Next session: rerun the same command with `FKLEAN_HOST=fk-lean1` (incremental) and fix what fails.

**Next session:** after the lead's B6 decision, that change; P5's certificate route and the `consInv` image row as in
session 3's handoff, the image row now at `kbStep.law`'s commit point (inside `Tx.Commit`'s update, C-I1's
`_take`/`_putStep`).

### T10 status and handoff, session 5 (2026-11-26, branch `etcd-safe-t10`)

**Step 1 (green):** session 4's targets (`MemberCrash`, `BackendImage`, `NewServerCrash`, `backend.CrashInterim`) at
`689a8b5e62` rebuilt incrementally on fk-lean1 (`FKLEAN_HOST=fk-lean1 /shared/tmp/fklean1-check.sh /shared/etcd-grove-t10
etcd-safe-t10 <targets>`): only `BackendImage` recompiled, exit 0 (`/shared/tmp/t10-s5-build1.log`).

**Step 2: B6's shared first step** (commit `7e8b4e3a3f`; ledger 2026-11-26), in `idutil` only (`Defs`, `NewGenerator`,
`Generator__Next`):
* `idPfxBody`'s ids' map is `Ip : id ↦ (inc, g)`; each entry holds `idIssueFragD id g`, `g ↪[γgp]□ inc` and its element;
  `idKeyGenFacts`' elements are `id ↪[γip]□ (k.2, g)`.
* `idClusterOk`'s clause 3, restricted to keys of one incarnation, is `k = (k.1, k.2)`: dropped (five clauses now; the
  `Hok.2…` projections in `Next` and `idIncarnation_alloc` shifted).
* `Gp` could **not** be dropped. The issue record is keyed by `Loc`, so `Next` still needs a way to tell, inside one heap,
  which incarnation a generator `g` belongs to (an id already issued by `g` must be its own key's). `Gp` is kept for that,
  but re-scoped as `Gp : Loc ↦ inc`, with heap fact `∃ v, prefix ↦□ v` and its name `γgp` per allocation of the
  invariant: `idPfxInv gen p := ∃ γip γgp, p ↪[gen]□ γip ∗ inv idPfxN (idPfxBody γip γgp)`. So `gen : w64 ↦ GName`,
  `idPfxTok` carries only `γip`, and `idPfxInv_alloc` allocates `γgp`. `idGen` holds the opened invariant with
  `g ↪[γgp]□ γi.inc` (registered by `NewGenerator`), replacing `idPfxInv γi.gen γi.pfx`. Its first four components are
  unchanged (`SrvRaftLog` reads them). No spec statement's text changes.
* For B6 (b), the re-allocation at the crash keeps `γip`'s authority and allocates a fresh `γgp` (empty `Gp`). The body
  also gains the past disjunct `idIssuePastD id` (to be added: an instance-free `idIssuePastAt` like `idIssueFragD`), and
  `Next` refutes it with `idIssueFragAt_past`.

**Build at handoff: running, result not seen.** fk-lean1, the 36 modules mentioning the changed names
(`etc/importers.py --uses …`, list in `/shared/tmp/t10s5/users.txt`) plus `BackendImage`, `NewServerCrash` and
`backend.CrashInterim`; log **`/shared/tmp/t10-s5-build2.log`** (ends `EXIT n`). `Defs`' cone is 2346 modules. Next session:
read the log. If it is unfinished, rerun the same command (incremental) with `FKLEAN_HOST=fk-lean1`:
`/shared/tmp/fklean1-check.sh /shared/etcd-grove-t10 etcd-safe-t10 $(cat /shared/tmp/t10s5/users.txt) <the three>`.
Fix what fails. The likely spots are `Next`'s new agreement steps (the `ig.2`/`ig.1` projections of literal pairs in
`bigSepM_lookup_acc`'s `Φ`, and `rcases ig'` under `hIp`) and `NewGenerator`'s `∃ v` frame.

**B6:** the lead (coordinator-E) had not answered on #50 by this session. Recommended option: (b).
### T10 status and handoff, session 6 (2026-11-26, branch `etcd-safe-t10`)

**Session 5's build** (`/shared/tmp/t10-s5-build2.log`) failed once, `Restart.lean:196` (`idKeyFact_pfxOk`
destructured `idClusterOk` into six parts; five since B6's first step). Fixed by name: `Defs.lean` has
`idClusterOk.issued/pfx/gen/domR/domF` and `idClusterOk.mk` (outside the instance-carrying `section ghost`, or
they pick up `[GooseExts] …`); `Restart.lean`, `Next`, `NewGenerator`, `Lemmas` and `Defs` itself use them. The
other positional reads left are IPM patterns over `idGen` (`SrvRaftLog`, `Lemmas`), whose trailing pattern
absorbs the rest. Build 1 (`/shared/tmp/t10-s6-build1.log`) got past `Restart` but failed in `Next` on the
section-variable problem (fixed since), and its target `backend.BackendImage` was misnamed: the module is
`Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendImage`.

**B6 (b)** (etcd-grove-03 on #50, 00:33Z; the coordinator says the lead confirmed). Ledger 2026-11-26, "B6 (b)"
(it says why a `cinv` with a keep token cannot work: `Next` holds only the persistent `idGen`). Applied, **not
yet built green**:
* `GooseLang/Ext/IdIssue/Specs.lean`: `idIssueDeadAt hL` (the record's full authority), `idIssueCtx_dead`,
  `wp_IdIssue_live` (the update may give up with `idIssueDeadAt`), instance-free `idIssuePastD`/`idIssueDeadD`
  with `_eq` and `idIssueFragD_pastD`. `Crash.lean`: `idIssueCrashStart_dead`, `idIssue{Frag,Past}D_crash_pastD`.
* `idutil/Defs.lean`: `idPfxIdFact γgp id ig := (FragD id g ∗ g ↪[γgp]□ inc) ∨ PastD id`; `idPfxBody γip γgp :=
  GpPart ∗ (IpPart ∨ idIssueDeadD)`. `NewGenerator` uses only `GpPart`; `Next` uses `wp_IdIssue_live` (dead →
  give up; past entries refuted by `idIssueFragD_pastD`).
* `idutil/PfxCrash.lean` (new, defs tier): `idPfxInv_crash L L' gen p : idPfxInv(L) -∗ idIssueCrashStart(L,L')
  ={⊤}=∗ idPfxInv(L')`.
* `dist/crash/MemberGen.lean`: `memberGen_crash.law` gains `[HasExt idIssueExt]` and the hypothesis
  `idIssueCrashStart (gooseIdIssueGS L) (gooseIdIssueGS L')` (before `osInv L'`). `MemberCrash.lean`:
  `memberPfx.law` deleted, `hB6` dropped, the restart case reads the old `idPfxInv` out of `memberRestartFacts`
  and applies `idPfxInv_crash` (L, L' as the tuples `⟨fl, lc', …⟩`, `⟨fl', lc', …⟩`; `memberRestartFacts_gen`
  wants it at `atCtx L'`, defeq). Whoever applies `memberGen_crash.law` must pass the issue record's crash rest
  (`etcdstart/NetExtsCrash.lean`, `etcdNet_crashStart_split`).

**Build at handoff: build 3 running, result not seen** (fk-lean1, at `b663695717`: Specs/Defs/Next/NewGenerator/PfxCrash, **not** the
MemberGen/MemberCrash commit `80abc88fff`): log **`/shared/tmp/t10-s6-build3.log`** (ends `EXIT n`). Next
session: read it, then rerun with MemberGen/MemberCrash added (incremental, `FKLEAN_HOST=fk-lean1`):
`/shared/tmp/fklean1-check.sh /shared/etcd-grove-t10 etcd-safe-t10 $(cat /shared/tmp/t10s5/users.txt)
Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendImage
Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerCrash Proof.go_etcd_io.etcd.server.v3.storage.backend.CrashInterim
Proof.go_etcd_io.etcd.pkg.v3.idutil.PfxCrash Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrash`.
Likely spots: `PfxCrash` (the `pure_forall` step building `Hall`, `ghost_map_lookup`'s instance under
`letI … idIssueAllG`, `inv_alloc`'s mask `⊤ \ ↑idPfxN` while the old invariant is open), `Next`'s dead branch
(`rw [idIssueDeadD_eq]` rewrites the IPM context) and the `rotate_left`s after `icases … (A | B)`, `MemberCrash`'s
`icases Hrf with ⟨⟨-, -, -, -, #Hp, -⟩, -⟩` (the fifth row of `memberRestartFacts` is `idPfxInv`).
No axiom, `sorry`, trusted text or top-level change.


### T10 status and handoff, session 7 (2026-11-26, branch `etcd-safe-t10`)

**B6 (b) built green.** Session 6's build 3 failed only in `GooseLang/Ext/IdIssue/Crash.lean` (lines 132, 146,
154: `rw [idIssue…D_eq]` with two `GooseLocalGS` in scope synthesized `L'` where the goal had `L`). Fixed by
naming the generation, `(L := L)`/`(L := L')`. Then `idutil/PfxCrash.lean`: iunfold takes its names
comma-separated; `go.Semantics` depends on the local context, so `idPfxInv_crash` takes one instance per
generation, `[semL : @go.Semantics _ L.goose_go_local_context go_gctx]` and `semL'` (no section `GoLocalContext`),
and `MemberCrash` passes `(semL := sem) (semL' := sem)` (both generations at `lc'` there); `(Mg !! id).isSome`
from `Option.isSome_iff_exists.2 ⟨ig, hI⟩`. `MemberCrash` reads `idPfxInv` with `memberRestartFacts`' flat pattern
`⟨-, -, -, -, #Hp, -⟩` (the fifth row). Build 5 (`/shared/tmp/t10-s7-build5.log`, fk-lean1, head `67af957a84`):
session 6's rerun targets (`/shared/tmp/t10s5/users.txt` plus `BackendImage`, `NewServerCrash`, `CrashInterim`,
`PfxCrash`, `MemberCrash`) all green. `etc/tier-check.py --check` ok. No axiom, `sorry`, trusted text or
top-level change. Nobody applies `memberGen_crash.law` yet; whoever does passes the issue record's crash rest
(`etcdstart/NetExtsCrash.lean`, `etcdNet_crashStart_split`).

**Next T10 items** (not started): P5's certificate route and the `consInv` image row (session 3's approvals).

### T10b status and handoff, session 1 (2026-11-26, branch `etcd-safe-t10b/2026-11-26`)

Assigned by coordinator-E (#50, 15:00Z): T10 item 2 (P5's certificate route) with the P5-RESTART `sorry`, T10
step 2 (the no-lock outcomes' model fact, mode `on`), T10 step 3 (the server's row, closing `NewServer.wp_proofC`'s
non-graceful case). Base `etcd-safe-crash-r6/2026-11-26` @ `8cdf5ff75f` with `etcd-safe-p5r/2026-11-26` @
`8c9642a9b2` merged (`ada6d74e2c`, clean). The brief's `plans/etcd-safe-crash-left.md` is in no branch and no
worktree on this host or fk-lean1; this session worked from this file's T10 sections and `notes/wal-p5-handoff.md`.

**Item 2 is blocked by the graceful restart (no Lean changed).** `rnRestartAllocK_law_holds` (the `sorry`) is
reached through `bootstrappedRaft.newRaftNode.wp_proof` from `NewServer.wp_proofRG`, the one proof behind both
restarts: `NewServer.wp_proofR` (graceful: `bootstrapRestartContract`, image `srvDiskImageAt`) and, through
`specRAt`, `NewServer.wp_proofC` (crash). `wp_proofRG` takes the WAL's history from `wal.restartOk`
(`wal.restartOk_startRK`, `NewServerR.lean:362`) and must hand `rnRestartAllocK` the certificates of every
snapshot record in it (`walHistCerts γ.cl sd Hs`, at `sd := fun _ => True` there, `bootstrappedRaft__newRaftNode.lean:223`).
The planned route (session 8's "Item 2", the lead's 2026-11-25T16:06:56Z conditions) gives them on the crash path
only: the crash image's files row and `bootstrapCrashContract`'s pass-through. On the graceful path nothing holds
them: `srvDiskImageAt` has only `wal.stopImage`'s `walSnapCert cl σ` (the records' own snapshot), the graceful
contract and slot stay certificate-free by the lead's condition, and the graceful stop's image is built from
`rnDurK_take.law`'s `walRecs h σ` and the closed WAL's `walFiles` (`StopShutdown.lean:680`), neither of which names
the history. So the route, done as planned, leaves the `sorry` in place (moved to the graceful case). Two ways on:
* **(A) the image route on both paths**: the graceful image carries the history's certificates too. Needs
  `rnDurK_take.law` to return the history with `walHistCerts` (the body has them, `InvWalCrash.lean:295`), the
  closed WAL's files naming their history (`raftNode.stop`'s `rnWalClosed`, the WAL's `Close` over the history),
  `StopShutdown`, and `srvDiskImageAt`'s body (a premise of `Spec/.../NewServerR.lean`, so a spec's meaning: the
  lead's call). Then `walFilesC`/`srvFilesC` name the history in both images, `wal.restartOk` names the opened
  history (the files' history: a claim of both contracts), and the certificates ride in the image, not the
  contracts. Large (raft loop stop, WAL close, server stop).
* **(B) P5's invariant needs no certificate of the restart's history** (recommended; P5's files only, no image,
  contract or trusted text change). `rnRestartAllocK.law` already takes `walSnapCert γn.cl σ`, the restart read's
  own certificate. At a restart nothing is pending (`HistReads σ Hs`), so every later read of `Hs ++ X` is based
  at `σ`'s base or at a snapshot record of `X`. The body's `walHistCerts γn.cl νk.sd Hs` becomes "the certificate
  of the restart read's base, and `walHistCerts` of the records after the allocation point `k`" (`k = 0` at a first
  start, where the two coincide); `walHistCerts_snapCert` gets that case; `rnDurK_crash.law`'s post drops
  `walHistCerts … Hc` (P5 session 6's addition for the image route; T7's `memberDur_crash` drops it today). Then
  the `sorry` is `walSnapCert` passed through, and `walFilesC`, the images, C-I2 and `wal.restartOk` stay as they
  are. Needs the pure lemma (reads of an extension of a restarted history are based at `σ`'s base or later), in
  `InvWalCrashPure.lean`.
Asked of the lead: (A) or (B). C-I2's text is unchanged on this branch (no before/after to record).

**Steps 2 and 3: not started** (not reachable this session). Step 2's applier part changes the `Pre` disjunct of
`cPost` (`apply/Contracts.lean:102`) into one with the step's no-effect fact, which `cPost` cannot state (it has no
step arguments): the component posts that produce `Pre` restate it, `cPost` reaches 16 `Spec/` files and 46 `Proof/`
files. The brief's trust rule makes that a stop-and-report before any `Spec/` text changes. Step 3 needs step 2's
fact at every `skip_doneR` site, and closing `NewServerCrash.lean:81` needs `wp_proofRG` for images that are not
graceful ones (the backend's index above the WAL's commit, `confRowW`'s second case, `snapRowB2`'s `.snap.db` case),
which the row alone does not give.

**Build**: fk-lean1, `~/eg/wt/etcd-safe-t10b` (seeded with `cp -a` from `etcd-safe-f7-runauth`, same Perennial pin
`a706aeb9a`); sync and build with `/shared/tmp/t10b-rb.sh [targets]` (`GATES=1` for `etc/gates.sh`; logs
`~/eg/logs/t10b-{build,gates}.log` there). The merge's full build and gates: see the STATUS entry of this session.

No axiom, `sorry`, trusted text, top-level premise or top-level statement changed.

**Handoff T10b-1** (stopped at the context rule; head = this commit, pushed):
* Item 2 (P5-RESTART): blocked, waiting on the lead's choice (A) or (B) above. C-I2 unchanged.
* Steps 2 and 3: not started (reasons above).
* The merge with p5r (`ada6d74e2c`) is **unbuilt**; no full build or gates ran.
* fk-lean1 seed copy **in progress at handoff**: `cd ~/eg/wt && cp -a etcd-safe-f7-runauth/.lake etcd-safe-t10b/`
  (source `~/eg/wt/etcd-safe-f7-runauth/.lake`, 63 GB, Perennial `a706aeb9a`; destination `~/eg/wt/etcd-safe-t10b/.lake`,
  a worktree of `~/eg/etcd-grove.git` checked out at `ada6d74e2c`; then `rm -rf .lake/lean-check`). Disk was 52 GB free
  at 17 GB copied: check `df -h ~` once it ends (about 6 GB left after it). If the copy is incomplete, `rm -rf` the
  destination's `.lake` and redo it.
* Sync and build: `/shared/tmp/t10b-rb.sh [targets]` (diff vs `ada6d74e2c`, deletes removed files; flock
  `~/eg/build.lock`, `MemoryMax=55G`, `--packages=.lake/package-overrides.json`); `GATES=1` runs `etc/gates.sh`
  (with `LAKE_PACKAGES`/`LAKE_OPTS` set). Logs `~/eg/logs/t10b-{build,gates}.log`. Delete read-only `.ilean`s on
  `permission denied`.
* Next: once the copy ends, the full build of the head, then gates in full; then item 2 by the lead's choice.

**T10b session 3** (2026-11-26): **(B) built; the P5-RESTART `sorry` is gone.**
* Fixes: `InvWalCrashPure.walFold_snapFrom`'s save case (`refine ih _ _ hA' ?_ h; exact hτ`: the fold's state after a
  save is a new record, `SnapFrom` holds by defeq); `InvWalCrashSteps`, both `walHistCertsK_snoc` calls at a snapshot
  record: `(by rw [walLastHS_snoc_snapP]; exact Nat.le_refl _)`.
* **`MemberCrash.lean:415`**: the one-token edit, approved by the lead through the coordinator: the trailing `-` pattern
  for `rnDurK_crash.law`'s dropped `walHistCerts … Hc` conjunct removed (`… #Hsd, #Hl⟩`). Nothing else in MemberCrash,
  `backend/CrashInterim.lean` or `NewServerCrash.lean` changed. No `Spec/`, `TrustedCode/` or axiom names
  `rnRestartAllocK.law` or `rnDurK_crash.law` (`git grep`).
* Full build green on fk-lean1 (29666 jobs). Gates (with `remote-check.sh`'s env: `PERENNIAL_CHECKOUT`, the caches under
  `~/eg/cache`; without it the Go and gen-init sections fail on the missing `/shared/tmp`): links, copy-part, **tcb (371
  axioms, 0 sorries: matches the baseline, nothing to update)**, all 69 collections match, goose, gen-init, tier, api,
  bounds 389, premisefix, k8s ok. `tcb-report --reuse --roots newRaftNode`: 2 roots, no `sorry`. The P5-RESTART
  `sorry` was in no baseline (none lists a `sorry`), so `--check --update` changes nothing.
* **Gates still failing, not from this change** (none names a file of it; they come with the merged full/crash lines):
  `mode` (20 unclassified lit-modes: `NewServerCrash.lean`, `NewServerRAt.lean`, `AuthViewDist`, `MemberLessor`,
  `MainLogger`, `MemberSplit`, `etcdstart/Start.lean`: entries for `etc/mode-allow.txt`), `featuregate` (the allow list
  names the etcd fork's old pseudo-version `20261124070122-df6af0c36a6b`, the programs now hit `20261125101634-251a430ce042`),
  `model-param` (117 rule-1 binders of the dist `wp_proof`s, `etcdInterceptorOk*`/`grpc*SvcAt`), `errdesc-check`
  (`KVGetDist.lean`, `WatchDist.lean` unreviewed). Owner: whoever lands the integration line.

**Handoff T10b-2** (session 2, 2026-11-26; stopped at the context rule; head = this commit, pushed). **(B) written, UNBUILT.**
Coordinator chose (B). No `Spec/`, `TrustedCode/`, image, contract or axiom text changed; no new `sorry` or axiom. What changed:
* `InvWalCrash.lean`: pure defs `SnapFrom σ0 X τ` (the read has `σ0`'s base and snapshot, or a snapshot record of `X` at its
  base) and `CertBaseK σ0 k Hs` (`k ≤ |Hs|`, `HistReads σ0 (Hs.take k)`, every prefix past `k` has last commit at least
  `Hs.take k`'s); `walHistCertsK cl sd Hs n := ∃ σ0 k, ⌜k ≤ n ∧ CertBaseK σ0 k Hs⌝ ∗ walSnapCert cl σ0 ∗ walSnapDur sd σ0 ∗
  walHistCerts cl sd (Hs.drop k)` (persistent). The body's `walHistCerts γn.cl νk.sd Hs` is now `walHistCertsK … Hs n`;
  `rnDurK_alloc.law` takes `walHistCertsK γn.cl sd Hs n`; `rnRestartAllocK.law` gains the premise `walSnapDur sd σ`
  (needed: the crash post gives `walSnapDur νk.sd σ`, and the law is ∀ `sd`); `rnDurK_crash.law`'s post drops
  `walHistCerts γn.cl νk.sd Hc` (the brief's choice).
* `InvWalCrashPure.lean`: **the lemma** `walRead_ext_snapFrom (hr : HistReads σ0 H0) (hc : c(H0) ≤ c(H0 ++ X))
  (h : walRead (H0 ++ X) = some τ) : SnapFrom σ0 X τ` (with `c(H) = uint.nat (walLastHS H).Commit'`), plus
  `walFold_snapFrom`, `snapFrom_mono`, `certBaseK_read`, `certBaseK_snoc`, `certBaseK_restart`.
* `InvWalCrashLaws.lean` (now imports `InvWalCrashPure`): `snapFrom_snapCert`, `walHistCertsK_snapCert`; the crash proof
  uses the latter (`n ≤ j`), no `Hhcj`. `walHistCerts_take`/`walHistCerts_snapCert` now unused (delete if still so).
* `InvWalCrashSteps.lean`: `walHistCertsK_snoc` (commit premise: save `rw [walLastHS_snoc_saveP, hlast]; exact Hcmono`,
  snapshots `walLastHS_snoc_snapP`), `walHistCertsK_mono` (enter's `max n (pos+1)`), `walHistCertsK_alloc`,
  `rnRestartWal_snapDurTriv`; fresh alloc and **`rnRestartAllocK_law_holds` without the `sorry`**.
* `bootstrappedRaft__newRaftNode.lean` (the law's one caller, `sd = fun _ => True`): `rnRestartWal_snapDurTriv` gives
  `walSnapDur` and is passed to `hRestartAlloc`.
* **Risk**: `MemberCrash.lean:415` (not ours to edit) destructs the crash post with a trailing `-` for the dropped
  conjunct (`… #Hl, -⟩`). If it no longer elaborates, either the owner drops the `-`, or put a placeholder conjunct back
  (ask the coordinator; do not edit MemberCrash here).
* **fk-lean1 at handoff**: seed copy `cp -a etcd-safe-f7-runauth/.lake etcd-safe-t10b/` still running (47 of 62 GB),
  with a watcher that, when it ends, deletes read-only `.ilean`s and `.lake/lean-check` in the destination. The remote
  worktree `~/eg/wt/etcd-safe-t10b` is still at `ada6d74e2c` (the head's Lean; head differs only in notes).
* **Next commands**: (1) once `pgrep -f "^cp -a etcd-safe-f7-runauth"` is empty: check `du -sh` of the destination
  (≈62 GB), delete `~/eg/wt/etcd-safe-f7-runauth` (merged, ours), `df -h ~`. (2) Head build BEFORE syncing (B): on
  fk-lean1 in the worktree, `flock ~/eg/build.lock systemd-run --user --scope -q -p MemoryMax=55G lake build
  --packages=.lake/package-overrides.json` (env as in `/shared/tmp/t10b-rb.sh`). (3) `/shared/tmp/t10b-rb.sh
  Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps Proof.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedRaft__newRaftNode
  Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrash`, fix; then full build and `GATES=1
  /shared/tmp/t10b-rb.sh`; `etc/tcb-report.py --check --update` (with `LAKE_OPTS`) should lose `rnRestartAllocK_law_holds`'s
  `sorry`; list it; update STATUS; push.

### T10 step 2 (`cPost` restatement), session 1 (2026-11-26, branch `etcd-safe-t10b/2026-11-26`)

**G1** (the lead's question: is T10's commit invariant generic in its payload, or a separate crash-mode backend
bundle?). Generic, one bundle. `kbStep.law`/`kbSync.law` (`dist/crash/BackendImage.lean`) are stated over an
abstract payload `KB : Data → Data → IProp GF` and the backend-supplied `CV`; T10's design ("T10 design", §1)
makes `KB` a parameter of the backend's names, as `W`/`Pk` are, with `cmtBody` gaining `dbCrashKeep ∗ KB` and
`cmtInvK` the crash token, and untracked backends (tests, `mvccfull`, defrag's temporary) taking `KB := True`
and the old body. No second backend bundle is planned: the record absorbs only the half of bbolt's `boltState`
that `cmtInv` already holds (`dbHalf γ.db Dc`, `InvBackend.lean:1763`); the batch lock's half (`ownDB`, what
the server's bundle reaches through `mvccBackend`/`bkWT`) is untouched. So the apply path's specs carry it at
the cost of the names gaining `KB`/`γk`: no `Spec/` file names `cmtInv` (8 `Proof/` files do, all inside the
backend), and the apply path's specs take the backend through `mvccBackend E.γ 1 B (E.Pk B)`, opaque in the
names. B4's `specGK`/`specCK` then need the server's backend opened with the server's payload (`bkPayload ∗
ciFloorAuth`), not a different bundle; the cost is where the server's `γ` is built (`OpenBackend.spec`'s post).

**Handoff T10s2-1** (session 1 stopped at the context rule; head = this commit, pushed). Plan: the draft
`/shared/tmp/coord-03/t10-step2-cpost-draft.md` §4 with the lead's conditions (#50, 15:27Z); ledger entry
"Applied, (2): `cPost` restated" (under 2026-11-26 "the skip paths' model fact").

*Done (stages 1-2), built on fk-lean1 (the seven modules, `lake build` targets, green):*
* ledger entry (conditions (a)-(c) recorded; `bootClusterRows.spec` "strengthens an unproved law", Go evidence);
* `apply/Contracts.lean`: `cPost b Pre Post φ`, `cPost_of_pre … φ h`, `cPost_mono`; `isCluster`/`isClusterRest`
  rows `cPost b Pre Post (restSetVersion b s r = r)`, `(restUpdateAttrs b ⟨id, attr.Name', cus⟩ r = r)`, `True`;
* `apply/Chain.lean`: `mPostV … Pre Post φ`; `kvPost`/`kvPostF … Pre Post (N := fun _ => True)` with `Pre` disjunct
  `Pre ∗ ⌜oc.logAfter log = log ∧ N oc⌝` (default stated in the docstring, condition (b)); `kvPostF_backend`
  (takes `N`); `cmpTriple`'s `Pre ∗ ⌜(if chainCompacts c then cmpRevAfter crev rev else crev) = crev⌝`;
  `applierSpec`'s cluster row `mPostV … (cr.eff v3 rs = rs)`;
* `apply/InvUber.lean`: `dispatchNoEff` (before `cmpAdmit`); `apply/GrantRest.lean`: `applyNoEff`,
  `applyNoEff_skipped`, `_rejected`, `_of_dispatch`;
* `apply/WriteLemmas.lean`: `mPostV_of … φ`; `apply/ApplyLemmas.lean`: `cPost_if … φ`;
* `auth/Steps.lean`: `adminOut_keep` (`err ≠ nil ∨ ∀ st o, R st o → o = .same` ⊢ `authOwn M hs` from `adminOut`),
  in place of the draft's `adminOut_errKeep` (it also covers `AuthEnable`/`AuthDisable`).

*Facts found* (in the ledger entry): `AuthEnable` has a pre-lock return with `err = nil` (`store.go:273-276`), so
its fact is `en = true`, not the draft's `err ≠ nil`; `AuthDisable` has one too (`store.go:308-310`), fact `en =
false` (condition (c): not `⌜False⌝`). For both, `(Post ∨ Pre)` must move inside `∃ en` (the `specT`'s
`∃ en, ⌜en = b0⌝ ∗ …`). `Authenticate` takes no batch lock at all and its post keeps `authOwn M hs` in both
disjuncts: leave its `(Post ∨ Pre)` unchanged (no fact needed). `UserChangePassword`, `UserGrantRole`,
`RoleRevokePermission` have no pre-lock return: `err ≠ nil` holds vacuously (their proofs never return `Pre`
with the lock taken: check, else the fact is the `.err` outcome's).

*Left, by stage (the tree above the defs does not build until stage 5 is done):*
3. **auth store**: `Spec/.../auth/authStore__{AuthEnable,AuthDisable,RoleAdd,RoleDelete,RoleGrantPermission,
   RoleRevokePermission,UserAdd (spec, specSure),UserChangePassword,UserDelete,UserGrantRole,UserRevokeRole}.lean`
   (`Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)`, enable/disable as above); `auth/LatestTie.lean`'s `specT` (303-441)
   and `specTB` (446-490) rows and the `spec_of_T`/`specT_of_TB` lemmas (522-730); the method proofs (the
   pre-lock sites end in `iapply csContract_noWrite $$ Hcs`: frame the pure fact there, e.g. `RoleAdd.lean:64`);
   `authStore__UserAdd_tieSure`, `InvAuth` (1 site); then `apply/AuthSteps.lean`/`AuthStepsX.lean` (`isAuthSteps`
   rows, 11 + 6, restated in place, condition "no parallel rows"), `AuthDerive`, `AuthApplyLatest`,
   `AuthApplyLatestRevoke`, `AuthLemmas`, `newAuthApplierV3`.
4. **applier methods and dispatch**: the backend proofs `applierV3backend__{Put,Txn,DeleteRange}` (`Pre` with the
   outcome's `logAfter = log`: `txn.Put`'s lease-not-found, `txn.Txn`'s read-only/`checkTxn` disjuncts),
   `__LeaseRevoke` (+ the three `LeaseRevoke` specs with explicit `N := fun o => revokeIds rq true o T = T ∧ ∀ t,
   revokeRest T rq true o (grantRest t rq true o rs) = rs`, from the lessor's `id ∉ L`), `__Compaction` (+ its
   spec; the `ErrCompacted` return, `rev ≤ crev`), `__Cluster{VersionSet,MemberAttrSet}`, `__DowngradeInfoSet`
   (`mPostV_of` with the row's fact), the `__Auth*`/`__Role*`/`__User*` applier methods (use `adminOut_keep`); the
   wrappers (`applierV3Corrupt__*`, `applierV3Capped__*`, `quotaApplierV3__*`, `authApplierV3__*`,
   `newApplierV3{Backend,Capped,Corrupt}`, `newQuotaApplierV3`: pass-through); `CompactArm`, `Results` (alarm chain);
   then `DispatchKVL`, `DispatchAdmin`, `uberApplier__dispatch` (+ its spec: `apply.cPost v3 Pre Post
   (apply.dispatchNoEff c rq v3 log crev T rs o)`).
5. **Apply levels and server**: `uberApplier__Apply` (+ spec: `apply.cPost v3 Pre Post (apply.applyNoEff rq v3 x
   x' T rs out)`), `ApplyRec`, `ApplyKVL`, `ApplyAdmin`, `ApplyAdminL` (mode `on`: `∧ st' = st`, `cPost` inside
   `∃ hs' st'`), `ApplyFnKVL`, `ApplyFnAdmin`, `ApplyFnAdminL`, `M2ApplyDraft` (if built); then
   `etcdserver/AdminEntryOn.lean`, `ModeSpecs.lean`, `EtcdServer__applyEntryNormal.lean` (the `(if v3 then
   iprop(Post ∨ Pre) else Pre)` wrappers become `cPost v3 Pre Post (…)`; destructure only). `ImgRow.lean`'s
   `srvImgModelOn` is step 3's.
   Then: full build, `etc/gates.sh` in full (base failures: `mode`, `featuregate`, `model-param`, `errdesc-check`),
   `etc/tcb-report.py --check` unchanged.

**Handoff T10s2-2** (session 2 stopped at the context rule; stage 3 = `3a851dec04`, pushed).

*Stage 3 done* (lean-checked on fk-lean1, `-a`, 0 errors each): the 11 `Spec/.../auth/authStore__*` admin specs
(`Post ∨ (Pre ∗ ⌜err ≠ GoInterface.nil⌝)`; `AuthEnable`/`AuthDisable`: `(Post ∨ (Pre ∗ ⌜en = true⌝))` /
`⌜en = false⌝` inside `∃ en`, docstrings say so); `LatestTie` specT/specTB rows and `spec_of_T`/`specT_of_TB`;
the method proofs (`InvAuth.csContract_noWriteF … (h : φ)` at the pre-lock sites, `(by nofun)` for `err ≠ nil`;
Enable/Disable's split moved after `iexists en`); `UserAdd_tieSure`; `isAuthSteps` (11 rows) and `isAuthStepsX`
(5 rows) restated in place; `AuthDerive`, `AuthApplyLatest{,Revoke,Put,Txn}`, `AuthLemmas`, `newAuthApplierV3` green.
`kvPostFL` (`AuthApplyLatest`) gained `N` (default `fun _ => True`) and `kvPostF`'s `Pre` disjunct.
**Open design point for stages 4-5**: the mode-`on` step specs (`AuthSteps`' `*.stepSpec`, `AuthStepsX`'
`stepSpecX`/`fuelSpecX`) still post `mPost` (`Post ∨ Pre`); their proofs drop the fact with
`apply.orPre_forget` (`Contracts.lean`, 16 sites, right after each `wp_apply HM`). For `ApplyAdmin(L)`'s
mode-`on` `st' = st`, these step specs must carry `Post ∨ (Pre ∗ ⌜φ⌝)` (φ the row's) up to `adminDone`, where
`auth.adminOut_keep` turns it into an unchanged authority; decide that form (a `φ` on the step specs' post, not
on `mPost`, which the axiom-side `authReqContract` path also uses) before stage 5.

*Stage 4*: a lean-check (`-a`) of every `applierV3backend__*`, `applierV3Corrupt__*`, `applierV3Capped__*`,
`quotaApplierV3__*`, `authApplierV3__*`, `newApplierV3*`, `newQuotaApplierV3`, `CompactArm` printed no file
with errors (its summary filter printed nothing at all: re-run it unfiltered before trusting that). None of
the stage-4 spec changes are made yet: `applierV3backend__Compaction` spec (`ErrCompacted`, `rev ≤ crev`), the
three `LeaseRevoke` specs' explicit `N`, `__Cluster{VersionSet,MemberAttrSet}`/`__DowngradeInfoSet` via
`mPostV_of` with the row's fact, `Results` (alarm chain), then `DispatchKVL`, `DispatchAdmin`,
`uberApplier__dispatch` (+ spec `apply.cPost v3 Pre Post (apply.dispatchNoEff c rq v3 log crev T rs o)`).
Note `kvPostFL` is used by `DispatchKVL` (lines 142-198) and `AuthApplyLatest{Put,Txn}`.

*Stage 5*: unchanged from T10s2-1's list, plus the step-spec point above. Then full build, gates in full,
`tcb --check`. `AuthSrv.lean` fails `setup-file` today (an import above the defs does not build yet).

**Handoff T10s2-3** (session 3 stopped at the context rule; head = this commit, pushed).

*The step-spec decision (coordinator, 2026-11-26), done*: the admin step specs carry the store's no-lock fact,
as the rows do. `apply/Chain.lean`: `mPostF E c a log Pre Post φ` (`kvOwn ∗ chainResAny ∗ (Post ∨ (Pre ∗ ⌜φ⌝))`)
and `mPostF_backend`, beside `mPost` (kept: `mPostW` in the `Spec/.../applierV3backend__*` files and the getters/
`Authenticate` use it; changing its arity would have touched those `Spec/` files, outside the plan's list).
`AuthSteps` (11 `stepSpec`s), `AuthFuel` (11 `fuelSpec`s), `AuthStepsX` (5 `stepSpecX`, 5 `fuelSpecX`; not
`Authenticate.specX`, which keeps the authority anyway): `mPostF … (err ≠ GoInterface.nil)`; `AuthEnable`/
`AuthDisable`: `∃ en, mPostF … (en = true)` / `(en = false) ∗ enabledVerdict ∗ adminOut…` (moved inside `∃ en`).
The 16 `orPre_forget` sites are gone and `orPre_forget` is deleted (`Contracts.lean`).
`AdminChain`: `AdminReq.result … err k` takes the no-lock fact `k` (`⌜k → err ≠ nil⌝`; `authEnable`: `⌜k → en =
true⌝` inside `∃ en`; `authenticate`: none); `adminTriples`' post is `applyTok ∗ applyErrIs err ∗ W ∗ ∃ k : Prop,
mPostF E c (.ok ai) log Pre Post k ∗ ar.result … err k`; the four layer wrappers and `applierAdmin_backendX` (explicit
continuations, `k := err ≠ nil` / `en = true`; `Authenticate`: `k := True`) follow. New `AdminReq.result_keep (hk :
k) : ar.result Own γa (.on γa) hs resp err k ⊢ Own γa hs` (what stage 5 uses for `st' = st`). Lean-checked
(`-a`, 0 errors): `AuthSteps`, `AuthStepsX`, `AuthFuel`, `AdminChain`.

*Stage 4, next*: `DispatchAdmin.lean` (spec line ~135 and `adminDone` line ~99; six `iunfold apply.mPost at Hpost`
sites, 537-880, become `mPostF` with `%k`): `adminDone Own γa M hs rq v3 ar k` (`ad.result … v.Err' k`), the
`adminSpec` post `∃ o (k : Prop), … cPost v3 Pre Post k ∗ … adminDone … k` (with `v3 = false`: `k := True`, the
authority as it was). Then the rest of stage 4 as in T10s2-2 (first re-run the method files' lean-check unfiltered),
`uberApplier__dispatch` (its `mPost` site, line 647), `newAuthApplierV3`/`newApplierV3{Capped,Corrupt}`/
`newQuotaApplierV3`/`authApplierV3__{UserGet,RoleGet}`/`quotaApplierV3__LeaseGrant` (they use `mPost`, unchanged:
check they still build). *Stage 5*: `ApplyAdmin`'s `adminOut … k`, `ApplyAdminL`'s `adminSpecL` (`∃ k`, `cPost v3
Pre Post k`), then `AdminEntryOn`: `cPost v3 Pre Post (st' = st)` inside `∃ hs' st'`, from `result_keep` in the
`Pre` branch (choose `hs' := hs`); the rest of T10s2-1's stage-5 list. Not yet run: full build, gates, `tcb --check`.

**Handoff T10s2-6** (session 6 stopped at the coordinator's context rule; head = this commit, pushed; no `sorry`, no
new axiom). **Full `lake build` on fk-lean1: EXIT 0** (flock, MemoryMax=55G).

*Done (green)*: `DispatchKVL` (range site: `Post ∨ (Pre ∗ ⌜oc.logAfter log = log ∧ True⌝)` by `chainStep_logAfter_of`,
which moved from `uberApplier__dispatch` to `DispatchLemmas`; revoke site: `revokeNoEff` at `restAfter_other`);
`quotaApplierV3__*`, `authApplierV3__*` (there is no `quotaApplierV3__LeaseRevoke` file); stage 5: `uberApplier__Apply`
(`cPost_mono` + `applyNoEff_of_dispatch` / `applyNoEff_rejected`), `ApplyKVL` (`applyNoEff`, grant identities by
`authKVKind`), `ApplyRec`/`ApplyFnKVL` (`cPost v3 Pre Post (applyNoEff …)` moved inside `∃ x' out`; skip: `applyNoEff_skipped`),
`ApplyAdmin`/`ApplyAdminL`/`ApplyFnAdmin`/`ApplyFnAdminL` (`adminOut … ar k out`, `∃ … (k : Prop)`, `cPost v3 Pre Post k`;
rejected/skipped `k := True`), `ApplyTieOn` (`adminOutX_on_noExtraE` also gives `err ≠ nil → outState st o = st`;
`adminOut_model` takes `k` and posts `k → st' = st`), `NoSpaceDeadAdminOn` (`k` threaded), `AdminEntryOn`
(`cPost v3 Pre Post (st' = st)` inside `∃ hs' st'`), `EtcdServer__applyEntryNormal` (the three `_win` wrappers restated;
call sites destructure the moved conjunct; local `cPost_true_orPre` forgets the fact where `tail_on` uses `Hout`: step 3
reads it there), etcdserver `Results` (`server_apply_admin_not_nospace_on` takes `k`).

*Not run*: `etc/gates.sh` in full (`GATES_FAILFAST=0`; base failures `mode`, `featuregate`, `model-param`,
`errdesc-check`), `etc/tcb-report.py --check` (expect unchanged). Then STATUS update.

**Handoff T10s2-5** (session 5 stopped at the context rule; head = this commit, pushed; WIP, no `sorry`, no axiom).
Last build: the stage-4 targets plus the `quotaApplierV3__*`/`authApplierV3__*`/`newAuth`/`newQuota` modules
(`/shared/tmp/t10b-s4targets.txt`, `/shared/tmp/t10b-g2.txt`) on fk-lean1, exit 1.

*Done (built green)*: `applierV3Corrupt__LeaseRevoke` (Pre site `⟨trivial, revokeIds_rejected, revokeRest_rejected⟩`),
`applierV3backend__Txn` (read-only site: `txnChs = []`), `newApplierV3Backend`, `newApplierV3Corrupt` (`simp
[chainCompacts]`), `AuthLemmas` (`auth_reject_kvPost`/`auth_pass_kvPost` take `N`, the reject one `hN`),
`authApplierV3__LeaseRevoke`, `AuthApplyLatest` (`auth_reject_kvPostFL` takes optional `N`, `hN := by trivial`),
`AuthApplyLatestRevoke` (`auth_pass_kvPostFL_nil` takes `N`), `uberApplier__dispatch` (`simp_all` gone: local
lemmas `restAfter_kind`, `chainStep_logAfter_of`, `dispatchNoEff_plain`, `dispatchNoEff_rest`; `noeff` = plain
kinds / rejected grant / compaction (`hcr`); cluster sites in `cpost_gen` through `dispatchNoEff_rest`; Range
site's fact by `chainStep_logAfter_of`; revoke site inlined), `CompactArm`, `newAuthApplierV3`,
`newQuotaApplierV3`. **`Chain.grantPost` changed** (needed by dispatch's grant site): its `mPostW … Pre Post`
is now `mPostW … iprop(Pre ∗ ⌜∃ e, o = .rejected e⌝) Post` (the Pre disjunct only at a rejection);
`applierV3{backend,Corrupt,Capped}__LeaseGrant`, `quotaApplierV3__LeaseGrant` adjusted, green.

*Failing (first error each)*:
- `DispatchKVL.lean:747`: `icases: cannot destruct Pre` (the grant row: the new `grantPost` Pre disjunct `Pre ∗
  ⌜∃ e, o = .rejected e⌝`; do as `uberApplier__dispatch`'s `noeff` grant alternative); `:954`: application type
  mismatch (not looked at; likely the same change).
- `uberApplier__Apply.lean:61`, `ApplyAdmin.lean:44` (also `:63`, `:122`): stage 5, not started.
- `Results.lean`: edited, not yet built: `chain_put`/`chain_deleteRange`/`chain_txn` now post `(Post ∨ (Pre ∗
  ⌜oc.logAfter log = log⌝))` (converted from the `kvPostF` fact's `.1`), `chain_revoke` `(Post ∨ (Pre ∗
  ⌜oc.logAfter log = log ∧ revokeNoEff rq T rs oc⌝))`. Check it once `DispatchKVL` builds.
- Not built (behind the failures): `quotaApplierV3__LeaseRevoke` and the rest of `Link`'s closure.

*Then*: stage 5 (`ApplyAdmin`/`ApplyAdminL`, `AdminEntryOn` with `result_keep`, `uberApplier__Apply`, the server),
full build, gates in full, `tcb --check`.

**Handoff T10s2-4** (session 4 stopped at the context rule; head = this commit, pushed; WIP: the files marked
failing do not build yet, no `sorry`, no axiom). Last build: the stage-4 targets (`/shared/tmp/t10b-s4targets.txt`,
`lake build` on fk-lean1).

*Done (built green)*: `DispatchAdmin` (`adminDone … k`, `adminSpec` post `∃ (o) (k : Prop), … cPost v3 Pre Post k`,
the six admin sites `%k` from `adminTriples`' `mPostF`; v3 = false: `k := True`); `Spec/.../uberApplier__dispatch`
(post `cPost v3 Pre Post (dispatchNoEff c rq v3 log crev T rs o)`); `Spec/.../applierV3backend__Compaction`
(`Post ∨ (Pre ∗ ⌜cmpRevAfter crev rev = crev⌝)`, cmpTriple's form) and its proof; `Chain.lean`: new
`revokeNoEff rq T rs o := revokeIds rq true o T = T ∧ revokeRest T rq true o rs = rs` (simpler than T10s2-1's
`∀ t, … grantRest …`: for a revoke `grantRest` is the identity), the applierSpec revoke row's `kvPost … (revokeNoEff
rq T rs)`; the three `Spec/.../{applierV3backend,applierV3Corrupt,authApplierV3}__LeaseRevoke` with that `N`;
`applierV3backend__LeaseRevoke` (local `kvPost_backend` takes `N`); `Spec/.../applierV3backend__{ClusterVersionSet,
ClusterMemberAttrSet,DowngradeInfoSet}` (`mPostV … (restSetVersion v3 v rs = rs)` / `(restUpdateAttrs v3 mm rs = rs)`
/ `True`) and their proofs (unchanged); `applierV3backend__Put`, `applierV3Capped__{Put,Txn}`,
`applierV3Corrupt__{Put,Txn,DeleteRange}` (the `Pre` sites `iright; iframe HPre; ipureintro; (first | exact ⟨rfl,
trivial⟩ | …)`); `DispatchKVL` (`kvSpecL` post `cPost v3 Pre Post (o.logAfter log = log ∧ revokeIds rq v3 o T = T ∧
revokeRest T rq v3 o (restAfter rq v3 rs) = rs)`; applierKVL's revoke row `… (revokeNoEff rq T rs)`; `fin_kvL` and the
revoke site derive it with `revokeIds/Rest_nonRevoke`, `restAfter_other`); `Spec/.../uberApplier__Apply` restated
(`cPost v3 Pre Post (applyNoEff rq v3 x x' T rs out)`, stage 5's spec).

*Failing (first error each)*:
- `applierV3Corrupt__LeaseRevoke.lean:47`: unsolved goals (the Pre site's pure fact: now `revokeNoEff` of the
  rejected outcome: `revokeIds_rejected`, `revokeRest_rejected`; the `first | … | simp_all […]` did not close it).
- `applierV3backend__Txn.lean:218`: unsolved goals (second `Pre` site, the read-only path: `logAfter = log` of its
  outcome; `:179` site passes).
- `newApplierV3Backend.lean:304`: unsolved goals (its revoke row now needs `revokeNoEff`; not yet looked at).
- `newApplierV3Corrupt.lean:299`: unsolved goals (the `mPreRest_reject` site: rejected outcome's fact, as Corrupt
  LeaseRevoke).
- `authApplierV3__LeaseRevoke.lean:61`, `:105`: `iapply` cannot apply `kvPost …` (the inner/outer `kvPost` now with
  `N := revokeNoEff rq T rs`: pass `N` explicitly / the auth rejection's `Pre` site gets the rejected fact).
- `AuthApplyLatestRevoke.lean:151`: `iapply` cannot apply `kvPostFL …` (same: its spec now ends `(apply.revokeNoEff rq
  T rs)`).
- `uberApplier__dispatch.lean`: the new local macros `noeff` (`simp_all [dispatchNoEff, dispatchCrev, revokeIds,
  grantIds, revokeRest, grantRest, restAfter, ClusterReq.eff, Outcome.logAfter, revokeNoEff]`), `cpost_fin`,
  `cpost_gen φ` (header, ~line 125-160): `noeff`'s `simp_all` fails ("Tactic `simp` failed with a nested error") at
  357, 389, 419, 512, 533, 561, 582, 619, 786, 877; 698: `icases: cannot destruct Pre` (the grant site's `HPP` is not
  `Post ∨ (Pre ∗ ⌜_⌝)`: check the grant row's post). Replace `noeff`'s `simp_all` by a targeted proof: `dispatchNoEff`
  is `⟨logAfter, dispatchCrev_nonCmp, grantIds_nonGrant + revokeIds_nonRevoke, fun t => grantRest_nonGrant +
  revokeRest_nonRevoke + restAfter_other⟩` for most kinds (as `grant_same` does), the method's fact for
  compaction/revoke/grant/cluster.
- `uberApplier__Apply.lean:61` (stage 5), `ApplyAdmin.lean:44` (stage 5): not started.
- Not reached (downstream of the failures): `Results` (alarm chain, its revoke post `(Post ∨ Pre)` at line 436 will
  need `(Pre ∗ ⌜… revokeNoEff …⌝)`), `newAuthApplierV3`, `newQuotaApplierV3`, `CompactArm`, `quotaApplierV3__*`,
  `authApplierV3__*` other than LeaseRevoke.

*Then*: steps 3-5 of the plan (`ApplyAdmin`/`ApplyAdminL`, `AdminEntryOn` with `result_keep`, the rest of stage 5),
full build, gates in full, `tcb --check`.

### T10 step 3, session 1 (2026-11-26, branch `etcd-safe-t10s3/2026-11-26`; design)

Base `etcd-safe-t10b/2026-11-26` @ `9f2a8ff9ea` (step 2 done). Build: fk-lean2, `~/eg/wt/etcd-safe-p5`
(repurposed, Perennial overrides at `a706aeb9a`), sync and build with `/shared/tmp/t10s3-rb.sh [targets]`
(`CHECK=1`: `etc/lean-check.py`; `GATES=1`: gates; logs `~/eg/logs/t10s3-{build,gates}.log` there).

**What step 3 is.** Two parts, of very different size. (A) The server's row: `consInv γ` at the server's
`srvImgRow` (session 9's plan, item 3): `isServer`/`isServerM` pass it, the call sites switch to the `R`
lemmas, the skip sites read step 2's fact. (B) Closing `NewServer.wp_proofC`'s `sorry`: the restart proof
(`wp_proofRG`) over the non-graceful images (`σ.commit < i`, `i < σ.b` with the `.snap.db`, `i < bootLen`,
`confRowW`'s second case). (A) does not give (B): (B) is T4's open list ("Not done (next, in order)" items
2-4 of the option-(a) entry, and round 4's steps: the replay state over the durable state and its deposits,
`applyAll`'s keep case, `rnRestartOk` without `|a0| ≤ commit0`, `rnStopImage`/`wal.stopImage` without the commit
bound), plus T10's three image cases. Order: (A) first (each group builds green), then (B) by T4's list.

**The row the server uses.** Mode off: `srvImgRow γr.raft (srvImgModel γr)` (`ImgRow.lean`). Mode `on`: the
same row over `srvImgModelOn` (to define beside it: the models at `kvModelOn`), passed where the mode is known
(`isServerM`, `AppliedOn`, `AuthCompRows`), not in `isServerCI` alone. As a bundle: `srvImgRowT γ M : TRow GF`.

**Bundle: yes** (session 10's alternative). `structure TRow GF where IR; tl : ∀ a b, Timeless (IR a b)`
(`InvApply.lean`), `consInv γ (Rw : TRow GF := TRow.triv)`, the generic sections over `{Rw : TRow GF}` with
the global instance `TRow.timeless`: no instance argument, so `Rw` unifies from `inv applyN (consInv γ Rw)`.
Named `Rw`, not `R`: nine of the files already bind an `R`. Mechanical, untrusted, no statement of a
`Spec/` file. The 22 `(IR := fun _ _ => True)` sites become `(Rw := TRow.triv)`; they can drop the
argument where it then unifies. Written, not checked: `/shared/tmp/t10s3-trow.patch` (handoff below).

**A finding for (A): the row at the restart's allocation.** `consInv_allocR` takes `□ IR 0 m0.1` (the state
`⟨k = 0, p = m0.1, eff = 0⟩`). At the server's row that says the models are constant over `[0, m0.1]`: true at
the first boot (`m0.1 = ai0`, `srvImgRow_nil`), false at a restart with a non-empty applied prefix. What the
protocol needs at `k = 0` is only the row at the stored index (`commit_save_auR`'s `k = 0` case reads it at
`mm.1`; Go's `UnsafeSave` stores nothing new while `ci = 0`). Fix (choose when doing the allocation's callers):
allocate at `eff = m0.1` (`⟨0, m0.1, m0.1, false⟩`; `commitOk` then pins the stored index, as Go does), which
changes the boot packets' `applyThread γ ⟨0, m0.1, 0, false⟩`; or read the row at `(if k = 0 then p else eff, p)`.

**Order of files (A).** 1. `InvApply` (`TRow`) and the 21 users (the patch). 2. `ImgRow`: `srvImgRowT`,
`srvImgModelOn`. 3. `InvApplier`/`AppliedOn`/`AuthCompRows` (`isServer`, `isServerM`) at the row; the call
sites: `writes_done` → `writes_doneR` (`srvImgRow_at` at `A ++ ms.take (j+1)` in `EtcdServer__apply`, `A ++ [m]`
in `applyEntryNormal`), `skip_done` → `skip_doneR` (`srvImgRow_skip`; the fact from `cPost`'s `Pre` disjunct:
replace `applyEntryNormal`'s local `cPost_true_orPre` in `tail_on` by a use of the fact; `applyConfChange`'s wand's
`ccValidOn = false`), `ci_swap_au` → `ci_swap_auR` (`SnapApplyOpen`), `consInv_alloc` → `consInv_allocR`
(`bootstrapBackend`), the boot packets carry the row. 4. Then (B).

**Handoff T10s3-1** (session 1 stopped at the coordinator's context rule; notes only, no Lean changed on the
branch; no `sorry`, no axiom).
* *Host*: fk-lean2 (`ssh -i /shared/aws ubuntu@ec2-54-152-19-40.compute-1.amazonaws.com`), tree
  `~/eg/wt/etcd-safe-p5` (a worktree of `~/eg/etcd-grove.git`, now detached at `9f2a8ff9ea`; the branch is also
  pushed to that bare repo), `.lake/package-overrides.json` pointing at `~/eg/perennial-a706aeb9a` (the t10b pin,
  `lake-manifest.json`'s rev). Disk after the build: 63G free.
* *Script*: `/shared/tmp/t10s3-rb.sh [targets]` syncs this worktree's changes against `9f2a8ff9ea` (tar over ssh)
  and runs `lake build` there under `flock ~/eg/build.lock` and `MemoryMax=55G`, `LEAN_NUM_THREADS=10`
  (`CHECK=1`: `etc/lean-check.py` on the args; `GATES=1`: `etc/gates.sh`; log `~/eg/logs/t10s3-build.log`). When the
  base moves, change its `BASE=`.
* *Build state*: `NewServerCrash` and the server's `Link` at `9f2a8ff9ea` built green on that tree (10083 jobs,
  EXIT 0), so the next checks are incremental.
* *Next*: apply `/shared/tmp/t10s3-trow.patch` (`git apply`; the `TRow` bundle in `InvApply.lean`, `Rw` in its 21
  users, written by perl/python edits and **not yet checked**), then `CHECK=1 t10s3-rb.sh` on `InvApply.lean`,
  `InvServer.lean`, then build the 22 files' modules plus the server's `Link`; then the design's order, item 2.

**T10 step 3, session 2 (2026-11-26): steps 1-2 done, step 3 stopped (a `Spec/` change).**
* *Step 1, `TRow`*: the patch applied with two fixes in `InvApply.lean`: `TRow.triv` is an `abbrev`
  (as a `def`, `TRow.triv.IR a b` did not reduce to `True` for `IntoWand` at the trivial corollaries
  `writes_done`, `skip_done`, `ci_swap_au`, `consInv_alloc`), and `consInv_timeless` keeps its
  `Timeless (□ Rw.IR a b)` helper. The 22 files plus the server's `Link` and `NewServerCrash` built green
  on fk-lean2 (10094 jobs). Commit `ca9fbbfa4d`.
* *Step 2*: `srvImgRowT γ M : TRow GF` (and `srvImgRowT_IR`) in `ImgRow.lean`, which now imports `InvApply`;
  `srvImgModelOn γr A` (the mode-`on` KV model, `crevOf`, `kvLeasesOn` and `restModel` at `pre ++ A`, and
  the auth state after `A`, what `dbImageOn` is of) and `srvImgRowM on γr` (the row by mode) in
  `KVModelM.lean`, **not** `ImgRow`: `kvModelOn`'s module `KVAuthModel` imports `InvApplier`, which
  `isServer`'s row needs `ImgRow` under (an import cycle otherwise). Lean-checked; commit `19b44496c8`.
* *Step 3, STOP: the row cannot be allocated without a `Spec/` change.* `consInv` is allocated in
  `bootstrapBackend` (`consInv_alloc`, `bootstrapBackend.lean:214`), and `bootstrapBackend.spec`
  (`Spec/.../etcdserver/bootstrapBackend.lean:68`) returns `bootBackendRows cfg bk γA cil d` at the default
  `Rw := TRow.triv`, as `bootstrap.spec` returns `bootOk … b` at it. The invariant's row is fixed when it
  is allocated, and the server's row `srvImgRowT γr.raft M` names the `ServerRaftNames` (`pre`, `ai0`, the
  log's names), which do not exist at `bootstrapBackend` (it takes no names; `bootstrap.spec` takes only
  `γ : SrvRaft`). So `isServer`/`isServerM` cannot hold `consInv γ (srvImgRowT …)` until the boot specs
  carry a row. Ways on, for the lead: (i) `bootstrapBackend.spec`/`bootstrap.spec` take a row `Rw` with a
  premise `□ Rw.IR 0 0` (and the restart's specs the row at `(0, m0.1)`), the raft names allocated before
  `bootstrap` in `NewServer`'s proof; or (ii) the row over a ghost name allocated at `bootstrapBackend`
  and bound to the raft names later (`IR e p := ⌜(e, p) = (0, 0)⌝ ∨ ∃ γr, bound γb γr ∗ srvImgRow γr …`),
  the name in `bootBackendRows`'s post; both change a `Spec/` statement.
* *`consInv_allocR`'s restart problem*: not chosen (its callers are behind the same stop). For the record,
  the fix with fewer statement changes is reading the row at `(if k = 0 then p else eff, p)` inside
  `consInv` (`InvApply` only: `consInv`, `consInv_open`/`_close`, `skip_doneR`, `commit_save_auR`), where
  allocating at `eff = m0.1` changes `applyThread γ ⟨0, m0.1, 0, false⟩` in the boot packets
  (`bootBackendRows`, `bootOk`, `InvRestart`) and so `bootstrapBackend.spec`'s meaning.

**Handoff T10s3-2.** Branch `etcd-safe-t10s3/2026-11-26` @ `19b44496c8` (pushed). Done: steps 1, 2.
Left: step 3 (`isServer`/`isServerM` at the row) and step 4 (the call sites, `cPost_true_orPre`'s
replacement), waiting on the lead's choice of (i)/(ii) above; then (B). The script's `BASE=9f2a8ff9ea`
still holds (the remote tree is that commit plus this branch's files).
No axiom, `sorry`, `Spec/` or trusted text changed.

### T10 step 3 (B), session 1 (2026-11-26, branch `etcd-safe-t10s3b/2026-11-26`; plan)

Base `etcd-safe-t10s3/2026-11-26` @ `0fd28cd373` ((A) steps 1-2). Build: the local host (32 cores),
worktree `/shared/etcd-grove-t10s3b`, Perennial `/shared/perennial-a706aeb9a` through
`/shared/tmp/t10s3b-manifest.json` (`--packages=`), `.lake/build` seeded from `/shared/etcd-grove-b4move`.
(B) closes `NewServer.wp_proofC`'s `sorry` (`NewServerCrash.lean`). The raft side of round 4's step 3
(the configuration point past the stored commit) is in: `raft-restart-confpoint/2026-11-24` (option D) is
an ancestor of the base.

**The order, and the files each item touches.** None is one of (A)'s (`InvApply`, `ImgRow`, `KVModelM`,
the `bootstrap*` specs and proofs, `isServer`/`isServerM`). The `Spec/` files the items reach are named:
each is a stop until approved.

* **B1 (option (a) item 2): the law at each *enter*.** `rnLeadLaw γ S` (persistent: `□ (⌜a0 ≠ [] ∧ t0 <
  S.term⌝ -∗ □ (snapshotLeader … S.term ={⊤}=∗ ⌜durLogAgrees S (a0.map toLE)⌝))`) and `rnLeadLaw_enter`
  (`rnRestartOk`, `isCluster`, `srvRaftLogInv`, `raftState S` ⊢ `|={⊤}=> raftState S ∗ rnLeadLaw γ S`, by
  `raftState_leadAgree`, `srv_confFixed`, `rnRestart_cmtBefore`): `ReplayJob.lean`. Its uses after
  `rn_enter`/`rn_enterS` (`raftNode__start.lean`) come with B3, where the law has somewhere to go.
  No `Spec/` change.
* **B2 (item 3, the loop's part): the replay state over the durable state.** `rnReplayState γ view S n :=
  ∃ runs, view ↦*□ runs ∗ ⌜replayHistoryMatches runs S n⌝` (`InvRaftNode.lean`), its `.empty`/`.advance`/
  `.appendEntries` over `ReplayCoverage.lean`'s lemmas (`replayHistoryMatches_append`/`_same`/`_after`,
  `plogTermAt_next_batch`); the loop invariant (`Hhistory`) at `rnLoopTokP`'s `S` (`raftNode__start.lean`),
  the seed (`NodeStart.lean`, `NodeStartLinked.lean`: `replaySeed_facts`' `DurAgrees` form), the worker
  (`ReplayWorkerTerms.lean`). `rnReplayState` is named in no `Spec/` file. No `Spec/` change.
* **B3 (item 3, the deposit) — `Spec/` change.** `rnApN`'s `notifyc` deposit `rnApR γ F ce ∗ rnLeadLaw γ S`
  and the payload's `∃ S, ⌜replayRunsDescribe runs S n ∧ S.term = rt⌝` (`InvRaftNode.lean`, `InvRaftLoop.lean`,
  `raftNode__start.lean`, `EtcdServer__run.lean`). The apply side reads the deposit through
  `applyAll.spec*`, whose precondition states it: `Spec/go_etcd_io/etcd/server/v3/etcdserver/
  EtcdServer__applyAll.lean:94` (`isNotify γnc nc (dvView ρ.raft dv (ghostOf rp (A ++ unapplied ai ms)))`,
  which must carry `rnLeadLaw γn S` for the payload's `S`) and the snapshot spec's `:237`
  (`isNotify2 γnc nc (… walSnapRec …) True`) and `:246` (`taReplayField ap`, which item 1 of round 4
  replaces by the job). A payload field cannot carry the law instead: it is made at the *enter*, after
  `r.applyc <- ap` (`raft.go:240`) and the `Save`, so only the `notifyc` send (after the enter) can hand it over.
* **B4 (item 4): `applyAll` builds `rnReplayJob` after the receive** (`rnReplayJob_of_history` +
  `rnReplayJob_premise_of_lead`): `EtcdServer__applyAll.lean` (proof), `InvApplyAll.lean` (`taReplayBatch`
  carries the history). Needs B3's spec.
* **B5 (round 4 item 1): `applyAll`'s keep case — `Spec/` change.** `applyAll.specSnapM`'s premise
  `uint.Z g < uint.Z sv.Metadata'.Index'` (`Spec/…/EtcdServer__applyAll.lean`, the A8 premise) gets the
  sibling case `k ≤ g` (a new `applyAll.specKeep`, or the premise dropped and the post split), with
  `rnApSnap`'s replay job (`taReplayField` → the job, B3). Proof: the batch tail at `ms = []`
  (`EtcdServer__applyAll.lean`), the run's keep arm (`EtcdServer__run.lean`).
* **B6 (round 4 item 2): `rnRestartOk` without `|a0| ≤ commit0` — `Spec/` change.** `InvRaftNode.lean`
  (`rnRestartOk`, `rnRestartOk_a0_le`, `rnRestartOk_winAbove`), `raftNode__start.lean` (two uses),
  `NodeBridge.lean`, `EtcdServer__run.lean`; `raftNode.onStop.spec`'s precondition states the bound:
  `Spec/…/raftNode__onStop.lean:56` (`⌜γ.a0.length ≤ uint.nat p.Commit'⌝`), to drop (with B7).
  `Spec/…/EtcdServer__run.lean:60-92` names it in prose only.
* **B7 (round 4 item 4's tail): `rnStopImage`/`wal.stopImage` without the commit bound.** `InvRaftNode.lean`
  (`rnStopImage`), `WalApi.lean` (`wal.stopImage`, `_intro`, `_elim`: drop `uint.nat i ≤ σ.commit`), and
  their consumers `StopImage`, `StopShutdown`, `raftNode__onStop`, `NewServerR`, `NewServerRAt`,
  `BuiltRestart`, `InvRestart`, `InvCrashImage`, `InvWalCrashSteps`. Proof/ only, given B6's spec change.
* **B8 (T10's image cases) and `wp_proofC`.** `NewServer.specRAt` (`NewServerRAt.lean`, Proof/) over the
  crash contract's two cases (`bootstrapCrashContract`, `InvCrashImage.lean`: the `.snap.db` case
  `i < σ.b` with `snapRowB2`, `i < bootLen`, `confRowW`'s second case) in place of the restart contract,
  and `wp_proofRG` over it (`NewServerR.lean`, `NewServerRAt.lean`, `BuiltRestart.lean`); then
  `wp_proofC` is `specRAt`'s instance (`NewServerCrash.lean`) and its Link entry. The restart contract
  `bootstrapRestartContract` is `InvRestart.lean`'s, `bootstrap`'s spec (A)'s: B8 uses the crash contract
  (`bootstrapCrashContract.law`, already with both cases) and does not edit `bootstrap*`.

**Where this session stops.** B1 is written but not green (below); B2 is the next Spec-free item, but
it is useful only with B3/B4: `rnReplayState.job` (`ReplayWorkerTerms.lean`, used at
`raftNode__start.lean:1484` for the payload) reads the job off `replayPending`, which a replay state over
`S` alone no longer gives, so B2 either keeps `replayPending` beside `replayHistoryMatches` until B3/B4,
or waits for them. B3, B5 and B6 each change a `Spec/` file (above), so they wait on approval; B4 and B7
follow them.

**Handoff T10s3b-1** (stopped at the coordinator's context rule; notes only on the branch, no Lean changed;
no axiom, `sorry`, `Spec/` or trusted text changed).
* *Tree*: `/shared/etcd-grove-t10s3b` (worktree of `/shared/etcd-grove`, branch `etcd-safe-t10s3b/2026-11-26`
  off `0fd28cd373`). `.lake/packages/` holds symlinks: `Qq`, `batteries`, `iris` to
  `/shared/etcd-grove/.lake/packages/*`, `perennial` to `/shared/perennial-a706aeb9a` (the pin).
  `.lake/build` copied (`cp -a`) from `/shared/etcd-grove-b4move` (55G).
* *Manifest*: `/shared/tmp/t10s3b-manifest.json` (a copy of `/shared/tmp/b4move-manifest.json`: the
  base's manifest with `perennial` as a path at `/shared/perennial-a706aeb9a`). Pass it to every lake
  command and lake-running script (`--packages=`, `LAKE_OPTS=--packages=…`).
* *Build*: `cd /shared/etcd-grove-t10s3b && flock /shared/tmp/local-build.lock systemd-run --scope -q -p
  MemoryMax=60G lake build --packages=/shared/tmp/t10s3b-manifest.json
  Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerCrash Proof.go_etcd_io.etcd.server.v3.etcdserver.Link`
  (log `/shared/tmp/t10s3b-build.log`).
* *Build state*: that build ran with B1's edit in `ReplayJob.lean`: 10083 of 10084 jobs done, the one
  failure `ReplayJob.lean:148` (below), so `ReplayJob`'s importers (`NewServerCrash`, the `Link`, ...) are
  not yet built at the branch head; with the edit reverted the next build compiles `ReplayJob` and its cone
  only.
* *B1, not green*: the lemma is saved as `/shared/tmp/t10s3b-b1.patch` (`git apply` it; `rnLeadLaw`,
  `rnLeadLaw_persistent`, `rnLeadLaw_enter`, appended to `ReplayJob.lean`). First error: `ReplayJob.lean:148:15:
  Unknown identifier Hfix` at `rw [hγ] at Hfix` (an Iris hypothesis, not a Lean one). Fix: `subst`-free, e.g.
  `have hfix := srv_confFixed (GF := GF) γr ⊤ (by simp) (by simp); rw [hγ] at hfix` before `ihave #Hfix :=
  hfix $$ Hinv`; then check the rest with `etc/lean-check.py` (`LAKE_OPTS=--packages=…`; see the memory note
  on path manifests: check the shared Perennial checkout's revision before and after).
* *Next*: B1 green, then the lead's decision on B3/B5/B6's `Spec/` changes (the exact lines above); B2 by
  that decision.

### T10 step 3 (B), session 2 (2026-11-26, branch `etcd-safe-t10s3b/2026-11-26`)

Scope: only the items with no `Spec/` change (B1, B2); B3, B5, B6 wait for the lead.

**B1 done.** `/shared/tmp/t10s3b-b1.patch` applied (`rnLeadLaw`, `rnLeadLaw_persistent`, `rnLeadLaw_enter`,
`ReplayJob.lean`), with the handoff's fix: `have hfix := srv_confFixed (GF := GF) γr ⊤ …; rw [hγ] at hfix`
before `ihave #Hfix := hfix $$ Hinv`. Built with `ReplayJob`, `NewServerCrash` and the server's `Link`
(exit 0, log `/shared/tmp/t10s3b-build2.log`); with B2 (below) again green, 10084 jobs (`/shared/tmp/t10s3b-build3.log`).

**B2: the layer done, the switch left for B3/B4** (it pays off only there: the history form's consumers
are B3's payload and B4's job; `rnReplayState.job`, the one consumer today, reads `replayPending`).
Added, no old user changed:
* `ReplaySeed.lean`: `replaySeed_history` (pure): from `StorageHolds S σ`, `PlogWf S.base S.ents` and the
  slice's order (the same premises as `replaySeed_pending`), `replayHistoryMatches (σ.ents … foldl
  replayAddEntry []) S σ.b`.
* `ReplayWorkerTerms.lean`: `rnReplayHist γ view S n := ∃ runs, view ↦*□ runs ∗ ⌜replayPending runs γ.a0 n
  ∧ replayHistoryMatches runs S n⌝` (persistent), with `.state` (⊢ `rnReplayState γ view n`, so `.job`
  still applies), `.describe` (⊢ `∃ runs, view ↦*□ runs ∗ ⌜replayRunsDescribe runs S n⌝`: B3's payload),
  `.intro` (the seed from both facts), `.advance` (same `base`/`ents`, `a ≤ b`: `replayHistoryMatches_same`),
  `.empty` (premise: `S` has no term above `n`), `.appendEntries` (`S` to `S'`, premises `below` (`S'`
  keeps `S`'s terms below the batch's first index, all of them for an empty batch) and `here` (the batch's
  terms from its first index): `plogTermAt_next_batch` gives both at `S.next … none (es.map toM)`),
  `.after` (`replayHistoryMatches_after`); the old `.after`'s pure part is now `replayPending_after`, shared.

**What B3/B4 switch** (in order; each is Proof/ only, given B3's `Spec/` change):
1. `InvRaftNode.lean`: `rnWorkerStartTok`'s seed (line ~2482) `rnReplayState γ terms γ.snap0` →
   `∃ S, rnReplayHist γ terms S γ.snap0` tied to the driver's start state (the `S` of `rnLoopTokP`'s
   `rnDrv` at the first Ready), and `rnLoopTokP` exposes its `S` (a parameter, or the loop's
   `Hhistory` moved inside it), so the loop invariant can name it. (`rnReplayHist` then moves down to
   `InvRaftNode.lean` beside `rnReplayState`, or `rnWorkerStartTok` moves up; `ReplayWorkerTerms` is
   above `InvRaftNode`.)
2. The seed: `NodeStartLinked.lean:202` (first start: `runs = []`, `.empty`'s premise from the boot
   state) and `:494`/`:502` (restart: `replaySeed_history S σ Hhold hseed.2.1 (hseed.1.imp …)` beside
   `replaySeed_pending`, then `.intro`); `NodeStart.lean:147`'s field.
3. The loop, `raftNode__start.lean`: `:156` `.advance` → `rnReplayHist.advance` (same log); `:158`
   `"#Hhistory" ∷ rnReplayHist γ view S (rnLogOf γ L').length` at `rnLoopTokP`'s `S`; the snapshot
   arm `:523/:526` (`.empty` at the installed snapshot's state, then `.appendEntries`); the entries arm
   `:1368` (`.appendEntries` with `below`/`here` from `plogTermAt_next_batch` at the entered state, its
   `PlogWf` from raft's `raftState_logView`), `:1376` (the join), `:1405` (`.after`), and `:1484`
   (`rnReplayState.job` via `.state` until B4; with B3, `.describe` for the payload's `∃ S,
   replayRunsDescribe runs S n ∧ S.term = rt`).
4. B4: `rnReplayState.job` retires (`rnReplayJob_of_history` + `rnReplayJob_premise_of_lead` in
   `applyAll`), and `replayPending` leaves `rnReplayHist` (and `rnReplayState` with it).

No axiom, `sorry`, `Spec/` or trusted text changed.

### T10 step 3 (B), session 3 (2026-11-26, branch `etcd-safe-t10s3b/2026-11-26`)

**Item 1 (B3's prerequisite): `rnReplayHist` moved down into `InvRaftNode.lean`** (after `rnReplayState_persistent`),
with all its lemmas (`_persistent`, `.state`, `.describe`, `.intro`, `.advance`, `.empty`, `.appendEntries`, `.after`)
and `replayPending_after`; names and statements unchanged. To make that legal without a cycle: `replayRunsDescribe`
moved verbatim from `ReplayJob.lean` to `ReplayHistory.lean`, which now imports `ReplayLookup` instead of `ReplayJob`
(so `ReplayHistory`/`ReplayCoverage` sit below `InvRaftNode`); `InvRaftNode` imports `ReplayCoverage` and
`Spec/…/replayTerms__after`; `ReplayWorkerTerms` and `ReplaySeed` import `ReplayJob` (the cone they had). So B3 can
name `rnReplayHist` in `rnWorkerStartTok`. Build: `ReplaySeed`, `ReplayWorkerTerms`, `NewServerCrash`, the server's
`Link` (`/shared/tmp/t10s3b-s3-build2.log`); `etc/tier-check.py --check` ok.

**Item 2 (B8): depends on B3-B7 in part. What each image case of the `sorry` (`NewServerCrash.lean`) needs:**
* *`σ.commit < i`* (the backend past the WAL's commit): B6 (`rnRestartOk` without `|a0| ≤ commit0`), B7
  (`rnStopImage`/`wal.stopImage` without the commit bound), B5 (`applyAll`'s keep case: a snapshot at or below the
  backend's index), and `restart_idx`'s `|A| ≤ σ.commit` gone from `NewServerR`. Waits for them.
* *`confRowW`'s second case* (stored `confState` one conf change ahead): independent of B3-B7. `m' = m` follows
  from `srv_confAt_eq_simple` at `i` and `i + 1` (the server's membership is `simple cfg` at every committed index),
  given a committed log at least `i + 1` long, which needs a new raft API law `confAt_committed` (`confAt γ k m ⊢ ∃ l,
  isCommittedLogLb γ l ∗ ⌜k ≤ |l|⌝`, from `confAtU`'s committed log). Written and saved, not applied:
  `/shared/tmp/t10s3b-confAt-committed.patch` (`InvApiDec.confAt_committed_impl`, `InvNodeRule.confAt_committed`). An
  API addition to raft (`etc/api/raft.txt` lists `InvNodeRule`); it rebuilds all of raft's importers and its copies
  (`RaftTla`, `RaftNoAx`, `KvNet`: `etc/gen-raft-tla.py`, `etc/copy-part.py`), hence deferred. Then
  `srvCrashImageAt_disk` (`NewServerRAt.lean`) takes `srvRaftLogInv ⟨γ, [], W64 0⟩` and drops the conf conjunct from
  its `¬ (…)`.
* *`i < bootLen`* (the backend inside the bootstrap batch): **needs a row the crash image does not carry.** The
  crash contract asks `γ.cl.bootLen ≤ σ.commit`; the graceful proof gets it from `bootLen ≤ i ≤ σ.commit`
  (`restart_idx`, `bootstrapAtR_of_crash`). Nothing in `srvCrashImageAt` gives it (`walReadFacts` does not), so the
  image (and its producer `MemberCrash.lean`, which this session leaves alone) needs `⌜γ.cl.bootLen ≤ σ.commit⌝`, or
  a raft fact `bootLen ≤ S.commit` for a node's durable state. For the lead (ruled 2026-11-27: B4 rev 3's premise
  `γ.cl.bootLen = γ.boot.length`, below).
* *`i < σ.b`* (the `.snap.db` recovery): independent of B3-B7 (the backend restarts at `j = σ.b ≤ σ.commit`), but
  not an instance of `specRAt`: the post is at `(σ, j, Ls, Ds)` and the files are `srvFilesC σ D` plus the snapshot
  file, so it needs a second hinge (`specRAt` at the snapshot file's image: `srvRLogLb` of `Ls`'s tail and `confAt j`
  from `srvImageM γ j Ds`; in the `c ≤ σ.b` branch the file out of `snapDirKeep` by `snapDir_take`, with the
  invariant returned for `srvSnapKeep`) and `wp_proofRG` generalized over the two file shapes (`NewServerR.lean`).
  Large; not started.

**Item 3:** of B1-B8, B1/B2 were done (session 2); B4 and B7 follow B3/B6; nothing else is independent of the three
`Spec/` changes beyond item 2's `confRowW` piece.

**Handoff T10s3b-3** (stopped at the context rule).
* *Tree, manifest, build*: as Handoff T10s3b-1.
* **The lead approved B3, B5 and B6** (#50, 22:14Z), each with a ledger entry (`notes/specs-only/ledger.md`) first,
  under these conditions: (1) no `Spec/` file that an `axiom` states may change in meaning (`bootstrapDist`,
  `bootstrapOne`, `NewServerDist`, `NewAuthStore` (which names `applySnapshot.specSnapM` in a docstring), and any
  other); a docstring cross-reference may change. (3) No axiom's statement may unfold to a changed `Proof/`-tier
  definition: `rnRestartOk` (B6), `isNotify`/`isNotify2`/`taReplayField` (B3), any `specKeep` split (B5); check
  with the TCB report's constants (`etc/tcb-report.py`), not only grep.
* *Next*: B3 (ledger entry, then `Spec/…/EtcdServer__applyAll.lean:94/:237/:246` and session 2's switch list), B4,
  B5, B6, B7; then B8 as above.

No axiom, `sorry`, `Spec/` or trusted text changed.

### T10 step 3 (B), session 4 (2026-11-26, branch `etcd-safe-t10s3b/2026-11-26`)

**Does (B) need (A)'s row?** No: B3-B8 can close `NewServer.wp_proofC`'s `sorry` with `consInv` at `.triv`.
`NewServer.specC` *consumes* the image: `srvCrashImageAt` carries every backend fact the restart uses
(`imageRestAt … i (pre ++ A) D`, `mvccImage D (kvModel A)`, `confRowW`, and in the snapshot window
`snapRowB2`'s `□ srvImageM γ.authOn γ j Ds`, the receiver's certificate), and its post (`srvBuiltR`, hence
`isServer`) is at the default row. The row's only consumer is the crash law that *produces* the next
generation's `srvCrashImageAt` (`dist/crash/BackendImage.lean`'s `bkImg`, the "image rows T10 owes T7").
Inside (B) the row appears only as `□ Rw.IR` obligations of `consInv` (`skip_doneR`, `wp_ci_swapR`,
`consInv_allocR`), all `True` at `.triv`; the facts B1-B4 need (the replayed entries are `A`'s:
`durLogAgrees`, the replay job) are raft's log agreement, and B5's keep case reads the snapshot's image off
raft's snapshot certificate, not off the row. When (A) lands, `isServer` at the row makes the restart
allocate it at the image's `(eff, p)`, from the same `srvCrashImageAt` facts: (A)'s boot-spec change,
shared by the graceful and crash branches through `specRAt`, which does not undo (B)'s work.
(Separately, B8's case `i < bootLen` needs `⌜γ.cl.bootLen ≤ σ.commit⌝` in the crash image, session 3 item 2: a
conjunct of `srvCrashImageAt` (or a raft law), not `consInv`'s row; still for the lead.)
**Ruled (the etcd_safe lead, 2026-11-27):** B8 uses the premise `γ.cl.bootLen = γ.boot.length` as in B4 rev 3 (C-I2 and
C-I2-K, met from `#Hsrl`/`srvClusterOk`; branch `etcd-safe-crash-b4r/2026-11-26` @ `700f58c79f`, `notes/etcd-dist-b4.md`
§R3.1, finding K-4), so that there is one form; not a new conjunct of `srvCrashImageAt` nor a raft law.

**STOP under condition (3): B3, B5, B6 (and B7) each change a definition an axiom's statement unfolds to.**
Checked in Lean, not by grep: `/shared/tmp/t10s3b-chk/AxCheck.lean` imports the 54 modules declaring an `axiom` in
the cone of `InvRaftNode`/`InvApplyAll`/the two `Spec/` files (`etc/importers.py`), walks each of the 149 repository
axioms' types through repository definitions' bodies (as `etc/tcb-report.lean`'s `statementDefs`), and reports the
targets reached; `AxPath.lean` prints the path. Hits (output `/shared/tmp/t10s3b-chk/out.txt`):
* `etcd_dist.NewServer_dist.wp_proof` (`dist/NewServerDist.lean:74`) reaches `rnRestartOk`, `rnApP`, `rnApN`,
  `rnApSnap`, `rnApR`, `rnReplayJob`, `isNotify`, `isNotify2`, `rnStopImage`: path `NewServer.specG_dist → srvBuiltG →
  isRaftNode → rnRestartOk` and `isRaftNode → isRNApplyc → rnApP → rnApN`.
* `etcd_dist.Serve_dist.wp_proof` (`dist/ServeDist.lean:72`) reaches `wal.stopImage`: `Serve_dist.spec →
  etcdstart.memberUpL → srvStopRight → srvDoneInv → srvDiskImage → srvDiskImageAt → wal.stopImage`.
* No axiom reaches `EtcdServer.applyAll.spec*`, `raftNode.onStop.spec`, `taReplayField` or `taReplayBatch`
  (condition (1) holds for `EtcdServer__applyAll.lean` and `raftNode__onStop.lean`).
So B6 (`rnRestartOk`), B3 (`rnApN`'s deposit), B5 (its `rnApSnap` job) and B7 (`rnStopImage`, `wal.stopImage`) each
change what `NewServer_dist`'s or `Serve_dist`'s axiom means. No Lean changed. Ways on, for the lead: (a) the axioms'
meaning may follow (they stand for proofs to come, and the change makes the server's invariant true of a crash
restart); (b) frozen copies (`rnRestartOkG`, ...) for the axioms' side, the proofs on new definitions, and a bridge
where the two meet (`isRaftNode` and `srvDiskImageAt` are shared by the proved graceful path, so the copy reaches far).

**B3's plan has the protocol's direction wrong.** `isNotify γ ch R` (`NotifyC.lean`) carries `R` from the
*receiver* to the sender (`notifyMatch 1 true` holds `R`; `notify_recv_au` deposits it, `notify_send2_au` hands it to
the raft loop): it is how the apply thread returns the view (`dvView`) to the driver. A raft-to-apply deposit at the
send after the *enter* needs a protocol whose first send deposits (as `isNotify2`'s `S1`): a new `isNotifyD γ ch Q R`
(send 1 deposits `Q`, the receive takes `Q` and deposits `R`), `rnApN`'s and `rnApplyTok_recv`'s (`InvRaftLoop.lean:96`)
`notifyc` at it, `start_notify`/`wp_notify_send1` at `raftNode__start.lean:1337,1735,1887`, the receive at
`EtcdServer__applyAll.lean:215` (proof). The job is used after that receive (`:481`), so the deposit can be the job
itself, built on the raft side from the history and `rnLeadLaw` (B4 then has nothing to do on the apply side):
`applyAll.specBatch`'s `taReplayBatch ap γn rt n` becomes `taReplayTermsAddr ap ↦□ terms` and its `notifyc`
`isNotifyD γnc nc (rnReplayJob γn terms rt n) (dvView …)`.

**B6 cannot go first.** Dropping `|a0| ≤ commit0` breaks `rnRestartOk_winAbove`'s second conjunct, which
`NodeBridge.lean:576` (`Hab`) feeds to `applyAll.specSnapM`'s A8 premise `g < sv.Index`: B5's keep case replaces it.
And `rnRestartOk_a0_le`'s two uses (`raftNode__start.lean:232,2067`) feed `raftNode.onStop.spec`'s
`⌜γ.a0.length ≤ p.Commit'⌝` and `rnStopImage` (B7). The order stays the handoff's: B3, B4, B5, B6, B7.

**Handoff T10s3b-4** (stopped: condition (3), and the context rule). Branch at this commit; tree, manifest, build as
T10s3b-1 (the head's Lean unchanged since session 3, its build green). Waiting on the lead's choice of (a)/(b) above;
then B3 per the corrected design (new `isNotifyD`, the job deposited at send 1), B4 (trivial), B5, B6, B7, B8.
No axiom, `sorry`, `Spec/`, trusted or Lean text changed.

### T10 step 3 (B), session 5 (2026-11-27, branch `etcd-safe-t10s3b-a/2026-11-27`; draft under option (a))

Branch off `7ff538e61d` (session 4's head), same tree and manifest as Handoff T10s3b-1. The lead had not answered
session 4's (a)/(b); the user approved going on under **(a)** (the axioms' meaning follows the changed definitions)
as a draft, with every change in an axiom's meaning recorded below for the lead and Upamanyu.

**B3, part 1 done (built green, 10367 jobs: `NewServerCrash`, the server's `Link`, and the 54 axiom-declaring
modules of the unfolding check; log `/shared/tmp/t10s3b-s5-b4.log`).** Commit `40f3dbc3c9`.
* `NotifyCD.lean` (new): the deposit-first notify. `isNotifyD γ ch Q R` (the sender's: send 1 deposits `Q`, the
  receive takes it and deposits `R`, send 2 takes `R`), `isNotifyDR γ ch Q R := ∃ Q0, □ (Q0 -∗ Q) ∗ isNotifyD γ ch Q0 R`
  (the receiver's view, so the apply side can restate `Q` over its own copy of the field), `isNotifyDR_of`,
  `start_notifyD`, `notifyD_send1_au`/`_send2_au`/`_recv_au`, `wp_notifyD_send1`, `wp_notifyD_receive` (post `Q`).
* `rnApN` (`InvRaftNode.lean`): `notifyc` at `isNotifyD γnc ap.notifyc' (rnReplayJob γ ap.replayTerms' ap.raftTerm' n)
  (rnApR γ F ce)`; the payload's own `rnReplayJob` conjunct is gone. `rnApplyTok_recv` (`InvRaftLoop.lean`) likewise.
* `Spec/…/EtcdServer__applyAll.lean`, `applyAll.specBatch` (ledger entry 2026-11-27 first): `taReplayBatch ap γn rt n`
  → `taReplayField ap`; `isNotify γnc nc R` → `isNotifyDR γnc nc (taReplayBatch ap γn rt n) R`. The proof receives
  the job at `<-apply.notifyc` (`wp_notifyD_receive`), before its one use (the merge).
* `EtcdServer__run.lean`: the batch lemma's spec the same; the payload's `isNotifyD` turned into the spec's
  `isNotifyDR` over `ap_ptr`'s `replayTerms` field (`isNotifyDR_of`).
* `raftNode__start.lean`: `start_notifyD` moved after the replay view `next` is computed (a ghost step; the channel
  is untouched in between), the two first sends deposit the job (`wp_notifyD_send1 … $$ [… $Hjob]`), the second sends
  `notifyD_send2_au`. **The job is still `rnReplayState.job` of `replayPending`** (the old evidence): part 2 replaces it.
* `ReplayJob.lean` (built, not yet used): `rnLeadLaw_enterE` (B1's lemma at any mask holding `srvClusterN`,
  `srvConfN`, `srvLogN`; the law's wand stays at `⊤`), `rnReplayJob_of_lead` (`rnReplayHist γ view S n`,
  `rnRestartOk`, `rnLeadLaw γ S`, `S.base.index ≤ n`, `S.term = rt ∨ rt = 0` ⊢ `rnReplayJob γ view rt n`), and
  `rnDurK_leadLaw` (the law at the loop's *enter*: opens the WAL's crash-aware invariant `rnDurInvK`, whose body holds
  `raftState … (durOf vk)`, with `notCrashed`, a credit and the loop's `rnWalViewK νk vk`; gives `rnLeadLaw γ (durOf vk)`).
* Checks: the unfolding check (`AxCheck5.lean`, below), `etc/tier-check.py --check` ok. No axiom, `sorry`, trusted
  text or axiom statement changed.

**B3 part 2 (next): the job from the history and the law** (`raftNode__start.lean`, entries arm; then the seeds).
1. The loop's `Hhistory` from `rnReplayState γ view n` to `rnReplayHist γ view S n` at the driver's durable state
   (session 2's switch list, items 1-3: `rnWorkerStartTok`'s seed, `rnLoopTokP` exposing `S`, the seeds in
   `NodeStartLinked.lean:202,494,502`/`NodeStart.lean:147`, the snapshot arm `:523/:526` (`.empty`, `.appendEntries`),
   the entries arm's `.appendEntries` (with `below`/`here` from `plogTermAt_next_batch` at the entered state `S'`),
   the join and `.after`). `rnReplayHist.state` keeps `rnReplayState.job` usable meanwhile.
2. At the entries arm's *enter* (`raftNode__start.lean:~1575`): `wp_auto_lc 2` → `3`; right after
   `rnDurK_enter_law_holds`, `rnDurK_leadLaw γ E.γr.raft hγ γ.walK γ.wal.h ((⟨S', p', none, …⟩ : WalView), none)` with
   `Hdur`, `Hnc`, the third credit, `Hwv` (`rnWalView` unfolds to `rnWalViewK`), `#Hrok`, and `srvRaftLogInv E.γr.raft`
   + `hγ` from `rnEnvOk_logInv E γ $$ Henv`, `isCluster` from its `srvClusterOk` (as `InvRaftNode.lean:1398`):
   `#Hlaw : rnLeadLaw γ S'`.
3. At the two first sends (`:1739`, `:1891`): the deposit `rnReplayJob_of_lead γ next S' rt' n hb hrt $$ Hhist Hrok
   Hlaw` in place of `#Hjob` (built before `start_notifyD`, which only fixes `Q`; delete that `ihave`). `hrt` from
   `Hrt'` (`rt' = 0 ∨ rt' = p'.Term'`) and `S'.term = p'.Term'` (the entered view's `ViewOk`, as `:1600` reads
   `S.term = p.Term'` off `HσvOk`); `hb : S'.base.index ≤ n`.
Then B4 has nothing left (the job reaches `applyAll` already), B5, B6, B7 in that order (session 4).

### Option (a): axiom meaning changes (T10s3b, for the lead and Upamanyu)

Under (a) an axiom whose statement unfolds to a definition (B) changes keeps its text and means the new definition.
Checked in Lean, not by grep: `/shared/tmp/t10s3b-chk/AxCheck5.lean` (session 4's `AxCheck.lean` with the new names
added to the targets) walks every repository axiom's type through repository definitions; run with
`lake env --packages=/shared/tmp/t10s3b-manifest.json lean --run /shared/tmp/t10s3b-chk/AxCheck5.lean` after building
the 54 modules it imports (output `/shared/tmp/t10s3b-chk/out5.txt`). Of the 149 axioms, only
`etcd_dist.NewServer_dist.wp_proof` (`Proof/…/examples/etcd/dist/NewServerDist.lean`, statement `NewServer.specG_dist`)
and `etcd_dist.Serve_dist.wp_proof` (`ServeDist.lean`) reach any definition (B) touches.

*Why (a) is sound for these two, in general.* Both are the interim transport boundary (`notes/etcd-dist-plan.md`): each
restates a spec proved in one process (`NewServer.specG`/`specGAt`, proved by `NewServer.wp_proofG`/`wp_proofGAt`; the
server's `Serve` proof) with rafthttp's transport across machines assumed. The definitions (B) changes are the server's
internal protocol between its raft loop and its apply thread (`isRaftNode`'s payload invariant) and its stop image; they
are not about the transport. The one-process proofs are re-checked against each changed definition (the server's `Link`
and every axiom module build green at each step), so the axioms keep asserting, across machines, exactly what is proved
in one process of the same definitions. What a change can cost is a *client* of the axiom that used the old meaning: none
did for the changes so far (the dist proofs build unchanged).

*Direction* (the lead's rule, 2026-11-27, #50: weaker is pre-approved; stronger or incomparable needs an adversarial
review and Upamanyu): per row below, argued in `notes/t10s3b-axiom-packet.md`. Every verdict "equivalent" rests on
`srvBuiltG`'s `γn.a0 = []` (`ServerOn.lean:182`), which makes `rnReplayJob ⊣⊢ True` and `replayPending runs [] n` just
`replayLayout runs`; inside the channel invariants (`isRNApplyc`, `notifyc`) a change is otherwise incomparable, not
"positive". **Net, Today (`7ff538e61d`) vs `66991db961`: `NewServer_dist` is stronger**, by the `rnWorkerStartTok`/
`rnLoopTok` row alone (the seed now covers the driver's durable state `γ.s0`).

| Axiom | Definition | Old | New | Why still faithful |
| --- | --- | --- | --- | --- |
| `NewServer_dist` (path `specG_dist → srvBuiltG → isRaftNode → isRNApplyc → rnApP → rnApN`) | `rnApN` (B3, done; **equivalent** in this axiom, `a0 = []`; incomparable in general: a channel payload) | the payload on `applyc` carries `rnReplayJob γ ap.replayTerms' ap.raftTerm' n`; `notifyc` is `isNotify γnc ap.notifyc' (rnApR γ F ce)` | no job conjunct; `notifyc` is `isNotifyD γnc ap.notifyc' (rnReplayJob …) (rnApR γ F ce)`: the job is deposited at raft's first `notifyc` send and taken at the apply thread's receive | It describes the Go handoff as it is: raft.go sends `ap` on `applyc` before its WAL `Save`, and sends on `notifyc` after it (the follower after `processMessages`, the leader at once); `applyAll` reads `apply.replayTerms` only after `<-apply.notifyc` (the merge). The replay terms and raft term are fixed in `ap` at the send, as before; only the time the *evidence* about them changes hands moves later, to a point the Go code synchronizes on. Same channel, capacity, send/receive counts: the protocol states (`notifyDMatch`) are `NotifyC.lean`'s plus the deposit `Q` at `(1, false)`. |
| same | `isNotify` → no longer reached; `isNotifyD`, `notifyDInv`, `notifyDMatch` (new, B3) now reached | — | as above | new definitions, reached only through `rnApN` |
| same | `rnReplayJob` (reached; unchanged so far) | — | — | its statement is unchanged; part 2 changes only its *proof* (history + `rnLeadLaw`) |
| same (`isRaftNode → rnRestartOk`) | `rnRestartOk` (B6, not done; positive in `isRaftNode`: expected **weaker**) | restart data with `|a0| ≤ commit0` | to drop that bound | to fill in at B6: a crash restart's backend can be past the WAL's commit (`σ.commit < i`); the bound is false there |
| same (`rnApP → rnApSnap`) | `rnApSnap` (B5, not done) | `taReplayField`-style, A8's `|a0| < |pre ++ A'|` | the job, the keep case | to fill in at B5 |
| same | `rnStopImage` (B7, not done; inside `rnDoneEsc`'s invariant: expected **incomparable**) | the stop image's `i ≤ σ.commit` | dropped | to fill in at B7 |
| `Serve_dist` (`Serve_dist.spec → memberUpL → srvStopRight → srvDoneInv → srvDiskImage → srvDiskImageAt → wal.stopImage`) | `wal.stopImage` (B7, not done; inside `srvDoneInv`'s invariant: expected **incomparable**) | `uint.nat i ≤ σ.commit` | dropped | to fill in at B7 |
| `NewServer_dist`; `RNNames` also `NewPeerHandler_dist`, `Serve_dist`, `PeerServe_dist` | `RNNames` (B3 part 2, done; **equivalent** for the three axioms that read no `s0`) | no durable-state label | a label `s0 : RaftState` beside `a0`/`t0`/`commit0`/`snap0` | A label only: read by `rnLoopTok` and `rnWorkerStartTok` alone; every `∃ γ` an axiom states gains a free field, every `∀ γ` ranges over the same names with one more label. No Go state is described differently. |
| `NewServer_dist` (`… → rnLoopTok`, `rnLoopTokP`) | `rnLoopTok`, `rnLoopTokP` (B3 part 2, done; with the seed row below, **stronger**: the driver's `S` is now `γ.s0`, shared with the seed) | the driver at some durable state `S` (`∃ S` inside `rnLoopTokP`) | `rnLoopTokP γ L p b S` takes `S`; `rnLoopTok` starts the driver at `γ.s0` | As the Go code: `bootstrap` reads the WAL, `RestartNode` restores raft's durable state from it (`RaftState.init` at `StartNode`), and the loop's first `Ready` comes from that state; `rnToks_of_start`/`_of_restart` prove it at both boots. |
| `NewServer_dist` (`… → rnWorkerStartTok`) | `rnWorkerStartTok` (B3 part 2, done; positive: **stronger**, needs review) | the seed `rnReplayState γ terms γ.snap0` (`replayPending`: the backend's last term) | `rnReplayHist γ terms γ.s0 γ.snap0` (`replayPending` and the runs describe `γ.s0` above `snap0`) | Stronger and true of the Go: `initialReplayTerms` is `replayTermsFromStorage` of the WAL's entries above its snapshot, which are `γ.s0`'s (`StorageHolds`), so every term `γ.s0` has there is in the runs (`replaySeed_history`; fresh: no entries, `replayHistoryMatches_init`). |

| `NewServer_dist` (`… → rnWorkerStartTok → rnReplayHist`; found by session 8's rerun, `out6b.txt`) | `rnReplayHist` (B3 part 2) | not reached | reached through `rnWorkerStartTok`'s seed | the seed's row above: the runs describe `γ.s0` above `snap0`, true of `initialReplayTerms` (`replaySeed_history`) |
| `NewServer_dist` (`… → rnApP → rnApSnap`) | `rnApSnap` (**equivalent** in this axiom: `rnReplayJob ⊣⊢ True` at `a0 = []`; incomparable in general, a `notifyc` deposit; B5 step 1, sessions 8-9; built green, `NewServerCrash` and `Link`, session 9; axiom modules rebuilt and `AxCheck6` rerun session 10, `out6c.txt` = `out6b.txt`) | `notifyc`'s second send deposits `True` | it deposits `rnReplayJob γ ap.replayTerms' ap.raftTerm' (rnLogOf γ A').length` | As the Go: raft.go sends `ap` on `applyc` before the WAL `Save`, and `notifyc` twice after it; `applyAll` reads `apply.replayTerms` only after its own `<-apply.notifyc` (the merge). The terms and raft term are fixed in `ap` at the send; only the evidence moves to the second send (the job is made at the *enter*, `rnReplayJob_of_lead`). Same channel, counts and first deposit. |
| `NewServer_dist` (`… → rnWorkerStartTok → rnReplayHist`) | `rnReplayHist` (**weaker: pre-approved by the lead 2026-11-27 (#50)**; equivalent in this axiom at `a0 = []`; B6 part 1, session 10; also `rnReplayHistP`, not reached by an axiom) | the seed's runs satisfy `replayPending runs γ.a0 n ∧ replayHistoryMatches runs S n` | `replayHistoryMatches runs S n` alone | **Weakens** the axiom: `rnWorkerStartTok` is in `NewServer.specG_dist`'s *post* (`srvBuiltG`'s start packet, which `raftNode.start` consumes), positively (`∃ terms, … ∗ rnReplayHist …`), so the axiom now gives a conjunct less. The dropped conjunct (`replayPending`: while the cursor is below `|a0|`, the backend's last term is in a run) is still true of Go's `initialReplayTerms` (`replaySeed_pending`, kept), merely no longer stated; nothing consumed it since session 7 (the job is `rnReplayJob_of_lead`, over `.describe`). Dropping it removes `.empty`'s `|a0| ≤ n` premise, which B6's restart without A8's bound needs. |

No axiom reaches `EtcdServer.applyAll.spec*`, `EtcdServer.applySnapshot.spec*` (`specSnapM`, generalized in B5 step 1; `specKeep`), `taReplayField`, `taReplayBatch`, `raftNode.onStop.spec` or `rnLeadLaw`
(condition (1) holds for the `Spec/` files B3 and B5 changed; session 10's rerun, `/shared/tmp/t10s3b-chk/out6c.txt`, 149 axioms). (Until session 8 this line also named `rnReplayHist`:
wrong since session 6, which put it in `rnWorkerStartTok`; the session-8 rerun found it, row above.)

**Handoff T10s3b-5.** Branch `etcd-safe-t10s3b-a/2026-11-27` (pushed), tree `/shared/etcd-grove-t10s3b` (switched to
it), manifest and Perennial as Handoff T10s3b-1. Head built green (log `/shared/tmp/t10s3b-s5-b4.log`), so the next
checks are incremental: `lake build --packages=/shared/tmp/t10s3b-manifest.json <Module>` under `flock` and
`systemd-run --scope -p MemoryMax=60G`. Done: B1, B2's layer, B3 part 1 (protocol, Spec change, lemmas). Next: B3 part 2
(the three steps above), then B5, B6, B7, each with its row in the table above filled in and the unfolding check rerun;
then B8 as below. No axiom, `sorry`, trusted text or axiom statement changed.

**B8, what it still needs** (unchanged from session 3, item 2): (i) `σ.commit < i`: B5, B6, B7 and `restart_idx`'s
`|A| ≤ σ.commit` dropped in `NewServerR`; (ii) `confRowW`'s second case: the raft API law `confAt_committed`
(`/shared/tmp/t10s3b-confAt-committed.patch`, a *proved* law, `InvApiDec.confAt_committed_impl`, so allowed; it rebuilds
raft's importers and its copies `RaftTla`/`RaftNoAx`/`KvNet`: `etc/gen-raft-tla.py`, `etc/copy-part.py`), then
`srvCrashImageAt_disk` over `srvRaftLogInv`; (iii) `i < bootLen`: the lead's decision (`⌜γ.cl.bootLen ≤ σ.commit⌝` in the
crash image, or a raft law); left; (iv) `i < σ.b` (the `.snap.db`): a second hinge for `specRAt` and `wp_proofRG` over
both file shapes, large, not started.

### T10 step 3 (B), session 6 (2026-11-27, branch `etcd-safe-t10s3b-a/2026-11-27`; draft under option (a))

**B3 part 2, step 1 (the loop's replay state at the driver's durable state): the threading done.**
* *Why a new label.* The loop's replay view must describe the driver's durable state `S`
  (`rnReplayHist γ view S n`). Its seed lives in `rnWorkerStartTok` (beside the `replayTerms` field) and the
  loop's starting `S` in `rnLoopTok` (the driver's); both are made from the boot's `S` (`NodeStartLinked`), but
  the two tokens share only `γ`, which named no durable state, so the seed's `S` and the loop's could not be tied
  (no ghost name either: each token's existential is its own). Hence `RNNames.s0 : RaftState`, the restart
  point's durable state, a label beside `a0`/`t0`/`commit0`/`snap0` (ledger entry 2026-11-27, "the restart
  point's durable state as a label").
* `InvRaftNode.lean`: `RNNames.s0`; `rnLoopTokP γ L p b S` (the durable state a parameter, no longer `∃`);
  `rnLoopTok γ L := ⌜…⌝ ∗ ∃ p, rnLoopTokP γ L p false γ.s0`; `rnWorkerStartTok`'s seed
  `rnReplayHist γ terms γ.s0 γ.snap0` (was `rnReplayState γ terms γ.snap0`).
* `Spec/…/newRaftNode.lean`: parameter `s0`, post `γ.s0 = s0`; `Spec/…/bootstrappedRaft__newRaftNode.lean`: post
  `γw.s0 = (bt.view γr).S`. Proofs: `newRaftNode.lean` (the constructors), `bootstrappedRaft__newRaftNode.lean`
  (passes `(bt.view γr).S`). No axiom states either spec (`/shared/tmp/t10s3b-chk/AxCheck6.lean`).
* `NodeStart.lean`: `rnToks_of_start`/`_of_restart` take `γ.s0 = RaftState.init`/`γ.s0 = S`; the installer
  takes `rnReplayHist`. `NodeStartLinked.lean`: both seeds in the history form (first start:
  `replayHistoryMatches_init`, new in `ReplaySeed.lean`; restart: `replaySeed_history` beside
  `replaySeed_pending`).
* `raftNode__start.lean`: the loop invariant `HI` binds `S` (`Htok ∷ rnLoopTokP γ L' p b S`); **its `Hhistory` is
  still `rnReplayState`** (the seed through `rnReplayHist.state`): step 2 switches it.
* **New lemmas, built, not yet used** (`InvRaftNode.lean`, after `rnReplayHist.after`): `rnReplayHistP γ view P n`
  (the history at every durable state satisfying `P`), `.state`, `.elim` (at an `S'` with `P S'`), `.after`;
  `replayBatchP S n es S'` (the batch's `below`/`here`), `rnReplayHist.appendEntriesP` (`appendEntries` with
  those premises deferred into `P`), `replayBatchP_next` (pure: the premises at `S' = readyDurable S p' none es`
  from `PlogWf S'` and the batch past `S`'s base). `ReplayJob.lean`: `rnDurK_leadLaw` also returns
  `⌜PlogWf (durOf vk).base (durOf vk).ents⌝` (`raftState_logViewE` inside the invariant).
* *Why deferred premises.* The Go code extends the replay view (`terms.appendEntries(rd.Entries)`,
  `terms.after(...)`) **before** the WAL `Save` and raft's *enter*; the facts that tie the new view to the
  entered state `S'` (its log well formed: raft's, only inside `rnDurInvK` after the *enter*) come after. So the
  view carries `replayBatchP S n es` until the *enter*, where `rnDurK_leadLaw` gives both the law and `PlogWf S'`.

**Step 2 (next), the exact edits** (`raftNode__start.lean`; lines at this commit):
1. `HI` (`:158`): `"#Hhistory" ∷ rnReplayHist γ view S (rnLogOf γ L').length`; seed `:156`
   `rnReplayHist.advance γ initial γ.s0 γ.s0 _ _ hbase rfl rfl $$ Hseed`.
2. Entries arm: `:1369` `rnReplayHist.appendEntriesP` (drop nothing else: same `order`, `above`); the join
   `:1375` over `rnReplayHistP γ next (replayBatchP S (rnLogOf γ L').length es) (rnLogOf γ (L' ++ ce)).length`
   (careful: `P`'s `n` is the *old* cursor, the view's the new); `:1404` `rnReplayHistP.after`; `:1419`
   `rnReplayHistP.state` until the deposit moves (or delete `Hjob` there at once).
3. At the *enter* (`:1575`): `wp_auto_lc 3`; after `rnDurK_enter_law_holds`, before `Hwv` is wrapped:
   `icases rnEnvOk_logInv E γ $$ Henv with ⟨%HEnR', #HRL'⟩`, `isCluster` from `HRL'`'s `srvClusterOk` (as
   `InvRaftNode.lean:1398`), `imod rnDurK_leadLaw γ E.γr.raft HEnR' γ.walK γ.wal.h (⟨S', p', none, srvLE γ.srv
   (L' ++ ce)⟩, none) $$ [$Hdur $Hnc $Hlc3 $Hwv $Hrok $HisCl $HRL'] with ⟨Hnc, Hwv, #Hlaw, %Hwf'⟩`. Then
   `replayBatchP_next S S' p'.Term' p'.Vote' p'.Commit' es _ (by rw [HSeq]; rfl) (by rw [HSeq]; rfl)
   (Hentries.1.imp fun h => h.2) hb Hwf'`, `hb` from `HσvOk` (`StorageHolds S σv`: `S.base.index ≤ σv.b ≤
   σv.commit`, `σv.hs = p`) and `Hentries.2` (`p.Commit' < first.index`); `.elim` gives `#Hhist : rnReplayHist γ
   next S' n'`.
4. The two first sends (`:1739`, `:1891`): `rnReplayJob_of_lead γ next S' rt' n' hb0 hrt $$ Hhist Hrok Hlaw` in
   place of `$Hjob` (`hrt` from `Hrt'` and `S'.term = p'.Term'`; `hb0 : S'.base.index ≤ n'`).
5. The loop posts (`iexists (L' ++ ce), …, next, _`): `Hhistory` is `Hhist` at `S'` (the driver's new `S`).
6. The snapshot arm (`:523-526`): `.empty` at `Sb := {S with base := ⟨snap term, snap index⟩, ents := []}`
   (no term above the snapshot index `= (rnLogOf γ A').length`, `hlenA`), `appendEntriesP` from `Sb`; at its
   *enter* (`:768`, `wp_auto_lc 3`) `rnDurK_leadLaw` for `PlogWf S'` and `replayBatchP_next Sb S' …` (`S'.base =
   Sb.base`, `S'.ents = (Sb.next … none es).ents`: both `rfl` after `HSeq`). **Open**: its `hb` (the batch past
   the snapshot index): not in `rnReadySnap`; look in raft's `readySnap` for it, else ask (a raft API law).
7. The tick branch and the stop exits carry `Hhistory` unchanged.

**Handoff T10s3b-6.** Branch `etcd-safe-t10s3b-a/2026-11-27` (pushed), tree `/shared/etcd-grove-t10s3b`, manifest and
Perennial as Handoff T10s3b-1. Done this session: step 1 above (built green: `NewServerCrash` and the server's `Link`, 10085 jobs, log `/shared/tmp/t10s3b-s6-b4.log`; the 54 axiom-declaring modules of the unfolding check NOT rebuilt since: build them (as session 5) before rerunning `AxCheck6`). Next: step 2's edits 1-7 above (the
snapshot arm's `hb` the one unknown), then rerun the unfolding check (`/shared/tmp/t10s3b-chk/AxCheck6.lean`, session 6's
targets added: `rnWorkerStartTok`, `rnLoopTok`, `rnLoopTokP`, `RNNames`, the two `newRaftNode` specs; output `out6.txt`),
then B5, B6, B7 with their table rows, then B8 as in Handoff T10s3b-5. No axiom statement, `sorry`, premise or trusted
text changed; `Spec/` changes: the two `newRaftNode` specs (ledger first).

### T10 step 3 (B), session 7 (2026-11-27, branch `etcd-safe-t10s3b-a/2026-11-27`; draft under option (a))

**B3 part 2, step 2 (the loop's `Hhistory` over `rnReplayHist`): written; one error left, fixed but not rebuilt.**
* *The snapshot arm's open premise is not open*: "a snapshot Ready's entries start above the snapshot index" is
  already in raft's `readySnap … (some l)` (`InvNode.lean:883`): `LogIndicesOk (snapId l.snap) es` (entry `k` at
  `snap.Index + k + 1`), destructured in `raftNode__start.lean` as `Hli` (and used there already for
  `MemoryStorage.Append`'s `h1`). No new raft law, premise or axiom: `hbS` is `Hli 0 first.toM`.
* `raftNode__start.lean` edits: the seed `rnReplayHist.advance γ initial γ.s0 γ.s0 _ _ hbase rfl rfl`; `HI`'s
  `Hhistory : rnReplayHist γ view S (rnLogOf γ L').length`; entries arm `rnReplayHist.appendEntriesP`, the join over
  `rnReplayHistP γ next (replayBatchP S (rnLogOf γ L').length es) …`, `rnReplayHistP.after`; the old
  `rnReplayState.job` `ihave` deleted; at the entries arm's *enter* (`wp_auto_lc 3`): `rnEnvOk_logInv`, `isCluster`
  from `srvClusterOk`, `rnDurK_leadLaw` (with `Hlc3`), `hbE` (from `HσvOk`: `S.base ≤ σv.base`, `σv.b ≤ σv.commit`,
  `σv.hs = p`, and `Hentries.2`), `replayBatchP_next`, `rnReplayHistP.elim` → `#Hhist`, `hb0`, `hrtE`, and `#Hjob :=
  rnReplayJob_of_lead …` there (the two first sends keep `$Hjob`); the snapshot arm: `Sb` (`obtain ⟨Sb, hSb⟩`, the
  snapshot's id as base, no entries), `rnReplayHist.empty γ Sb`, `appendEntriesP` from `Sb`, at its *enter*
  (`wp_auto_lc 3`) `rnDurK_leadLaw` for `PlogWf S'`, `hbS`, `replayBatchP_next Sb S' …`, `.elim` → `#Hhist`; the six
  loop posts `iframe Hhist`.
* *Build* (`lake build … raftNode__start`, log `/shared/tmp/t10s3b-s7-b1.log`): the snapshot arm and everything up
  to `:1673` elaborated; the one error, `:1673`, was `rnReplayJob_of_lead … $$ Hhist Hrok Hlaw` with `Hlaw : rnLeadLaw γ
  (durOf (⟨S', …⟩, none))` (not syntactically `S'`). Fixed in this commit by `ihave #HlawS : rnLeadLaw γ S' $$ [] · iexact
  Hlaw` (defeq: `durOf (v, none) = v.S`), **not rebuilt** (the coordinator's context stop).

**Handoff T10s3b-7.** Branch `etcd-safe-t10s3b-a/2026-11-27` (pushed), tree `/shared/etcd-grove-t10s3b`, manifest and
Perennial as Handoff T10s3b-1. Next, in order: (1) rebuild `Proof.go_etcd_io.etcd.server.v3.etcdserver.raftNode__start`
(if `iexact` refuses the defeq, `simp only [durOf] at Hlaw` before it); then `NewServerCrash` and the server's `Link`
(the `rnReplayState.job`/`rnReplayHist.state` uses left elsewhere, if any, are unaffected: only the loop changed);
(2) build the 54 axiom-declaring modules and rerun `/shared/tmp/t10s3b-chk/AxCheck6.lean` (output `out6.txt`); no
definition an axiom reaches changed this session (only `raftNode__start.lean`'s proof), so no new table row is
expected; (3) B5, B6, B7 with their rows; B8 as in Handoff T10s3b-5. No axiom statement, `sorry`, premise, trusted
text or `Spec/` file changed this session.

### T10 step 3 (B), session 8 (2026-11-27, branch `etcd-safe-t10s3b-a/2026-11-27`; draft under option (a))

**Step 1 done: `raftNode__start`, `NewServerCrash` and the server's `Link` green** (commit `156b46619f`, 10085 jobs,
log `/shared/tmp/t10s3b-s8-b4.log`). `iexact` refused `durOf (v, none)` against `S'`; the fix is an entailment by
`.rfl`: `ihave #HlawS := (show rnLeadLaw γ (durOf (⟨S', …⟩, none)) ⊢ rnLeadLaw γ S' from .rfl) $$ Hlaw`. The two other
errors of the first build (`:1747`, `:1791`, the confChange scan) were error-recovery fallout of that one.

**Step 2 (the unfolding check): partial.** The 54 modules' build was mis-invoked (target `Proof.`; the list is now
`/shared/tmp/t10s3b-chk/mods.txt`), so `AxCheck6` ran on the oleans as they were (server green at `156b46619f`; the dist
modules possibly older): `/shared/tmp/t10s3b-chk/out6b.txt` = `out6.txt` plus `NewServer_dist → rnReplayHist`
(through `rnWorkerStartTok`'s seed, session 6's change: the table's closing sentence wrongly excluded it; row added).
Rerun it properly after B5 step 1 builds.

**B5 step 1 (the snapshot payload's replay job), written, not green.** Ledger entry 2026-11-27 "`applyAll.specSnapM`:
`notifyc`'s second deposit generalized".
* `rnApSnap` (`InvRaftNode.lean`): the second deposit `True` → `rnReplayJob γ ap.replayTerms' ap.raftTerm' (rnLogOf γ
  A').length` (table row above).
* `raftNode__start.lean`, snapshot arm: `start_notify2` moved after `%next` (the view `nil.appendEntries(rd.Entries)`),
  `S2 := rnReplayJob γ next rt' (rnLogOf γ A').length`; at the *enter* `rnDurK_leadLaw`'s law kept (`#Hlaw`), then
  `hb0` (`S'.base = Sb.base`, the snapshot index `= (rnLogOf γ A').length`), `hrtE`, `HlawS` (the `.rfl` entailment),
  `#Hjob := rnReplayJob_of_lead …`; both `wp_notify2_send2` take `$Hjob`.
* `Spec/…/EtcdServer__applyAll.lean`, `specSnapM`: a new last quantifier `(S2 : IProp GF)`, the notify `isNotify2 … S2`
  (was `True`); `ApplyAllSnap.lean`'s `intro` takes `S2`; `EtcdServer__run.lean`'s `run_job_snapC` an implicit
  `{S2}` passed to `hAA`.
* Build (`/shared/tmp/t10s3b-s8-b6.log`): first error `InvRaftLoop.lean:143` (`rnApplyTok_recv`'s snapshot case: its
  statement spelled the old `True`). **Fixed after the build, not rebuilt**: `:122` now states the job. Nothing after
  `InvRaftLoop` in that cone was compiled.

**B5 step 2 (next after step 1 is green): `applyAll.specKeep`.** The keep case `ai < k ≤ ciEff γ st.k ≤ g` (Go's
`applySnapshot` guard keeps the backend: `applySnapshot.specKeep`, proved); the tail is the batch's at `ms = []`
(`Trigger(k)`, `<-notifyc` twice, `raftAdvancedC`, `snapshotIfNeeded…` `specNoop`, the `msgSnapC` merge through
`mergedCreate_window_replay` with the job from the second receive: `wp_notify2_receive2`'s deposit, now the job). Then
the run's keep arm (`EtcdServer__run.lean` ~`:1327`, `hwin`'s other case: inside the window the ghost log stays `A₀`,
`ghostOf_in`) over it; then B6 (note: the snapshot arm's `rnReplayHist.empty` takes `ha : |a0| ≤ (rnLogOf γ A').length`
from A8's bound `Hbwa`, which B6 drops: `.empty` needs another premise or the history a form without it), B7, B8.

**Handoff T10s3b-8.** Branch `etcd-safe-t10s3b-a/2026-11-27` (pushed), tree `/shared/etcd-grove-t10s3b`, manifest and
Perennial as Handoff T10s3b-1. Next, in order: (1) rebuild `Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerCrash`
and `…Link` (B5 step 1; first expected trouble after `InvRaftLoop`: the run's snapshot arm and `raftNode__start`'s
snapshot arm, new code untested: `hb0`'s `simp only [rnLogOf, List.length_map, hlenA]; word`, `HlawS`'s `durOf (_,
none)`); (2) build the 54 modules (`lake build --packages=… $(cat /shared/tmp/t10s3b-chk/mods.txt)`) and rerun
`AxCheck6.lean` (expect `out6b.txt`'s hits); (3) B5 step 2 as above (a `Spec/` change: ledger first), then B6, B7, B8
as in Handoff T10s3b-5. No axiom statement, `sorry`, premise or trusted text changed; `Spec/` changed: `specSnapM` (B5,
ledger first).

### T10 status and handoff, session 10 (2026-11-26, branch `etcd-safe-t10`)

**The ledger entry "the skip paths' model fact" is decided** (coordinator: take the proposed change; recorded under its
"Decision", with an "Applied" line).

**Step 1 (row-agnostic users generic over the row): build 3 green** (exit 0, 11040 jobs, `/shared/tmp/t10-s10-build3.log`; `etc/tier-check.py --check` ok; targets
`/shared/tmp/t10s10-targets2.txt`: the 100 modules naming a changed name, `etc/importers.py --uses`). `isServerCI s γ ci
(IR := trivial)`; section `variable {IR} [hIR : ∀ a b, Timeless (IR a b)]` in `InvServer` (`ci_get_au`, `wp_ci_*`),
`CindexBackend` (hook section), `BuildLemmas`, `SnapSendBranch` (`commitReq_freeze`), `SnapApplyOpen` (`snap_create`;
new `wp_ci_swapR` taking `□ IR s'.eff s'.p`, `wp_ci_swap` its trivial-row corollary), `Results` (backend section);
`InvApply.commit_save_au` generic (it only forgets the row); the boot packets `bootBackendRows`, `bootOk`, `bootOkR`
take `(IR := trivial)` last. **Caveat found**: the instance argument `hIR` cannot be synthesized while `IR` is an
unassigned metavariable, and `iapply`/`wp_apply(_core)` with goal specs (`$$ [..] [..]`) turn it into a first goal
(`istart: ∀ a b, Timeless (?m a b) is not an emp valid`). So the call sites name the row: `(IR := IR)` in the generic
sections, `(IR := fun _ _ => iprop(True))` at the 22 trivial callers (`wp_ci_get`, `wp_ci_advance`, `wp_ci_unsafeGet`,
`wp_ci_hookSet`, `snap_create`, `hooksOk_server_fut`, `commitReq_freeze`). Step 3 changes those to the server's row.
*Alternative to weigh before step 3* (avoids naming the row at every call): bundle the row with its timelessness,
`structure TRow GF where IR : w64 → w64 → IProp GF; tl : ∀ a b, Timeless (IR a b)`, `consInv γ (R : TRow GF :=
TRow.triv)`, lemmas over `{R}`: then `R` unifies from `inv applyN (consInv γ R)` and no instance goal is left (a
mechanical change of `InvApply`, `IR` to `R.IR`).

**Step 2 (the no-lock outcomes' model fact): started.**
- `applyConfChange` (done, build 3 green): its no-lock path is the failed validation, and the skip happens inside the
  caller's wand `Pre -∗ WP SetConsistentIndex {Adv}` (where `EtcdServer.apply` runs `skip_done`, before `Adv`
  exists), so the wand takes `⌜membership.ccValidOn rs.bk m = false⌝` (spec and proof; the caller's two wands
  `iintro … %_Hcv`). From it `ccRest true m rs = rs` (as `fail_tail`'s `hcr`), so the entry's `restModel` step is
  the identity; the conf-change entry has no KV effect (`EtcdServer__apply.lean` line 76).
- The applier (`apply.Apply.specRec`, ~40 files): its no-lock outcome is `cPost`'s `Pre` disjunct
  (`apply/Contracts.lean:102`, `if v3 then Post ∨ Pre else Pre`), produced in `uberApplier__Apply` (`.rejected`,
  `.skipped`), `uberApplier__dispatch`, `Dispatch{KVL,Admin}`, `ApplyFn*`, `Apply{KVL,Admin,AdminL}`, the lease
  methods (`LeaseGrant`/`Revoke`/`Checkpoint`, `Compaction`) and the auth store's (`authReqContract`, `Post ∨ Pre`),
  and below them in lease/mvcc (`csContractA`, `lease/MvccShapes.lean:89`). Design: the `Pre` disjunct gains a pure
  "no effect" fact on the step, `o.logAfter log = log` and `dispatchCrev … = crev` (KV, `applyStep`'s
  `.dispatched` case; `.skipped`/`.rejected` already have `x' = x`), the lease table and rest state unchanged
  (`revokeIds…/grantIds…`, `revokeRest/grantRest/restAfter`); the server then gets `srvImgModel (A ++ [m]) =
  srvImgModel A` from its existing ties (`kvModel_snoc_*`, `hmod`, `restModel_append`). Note `restAfter` does not
  depend on the outcome (`ClusterVersionSet`/`MemberAttrSet` change `RestM` whenever dispatched): those paths must
  take the lock, or they are a finding. **Audit of every `Pre` path** (a read-only subagent, 2026-11-26): **no finding**, no v3 path
  returns `Pre` with a model changed. The paths: `.skipped` (no waiter, `noSideEffect`) and `.rejected` (admin check;
  auth/corrupt/no-space) have `x' = x` and the `*A` functions the identity; `DowngradeVersionTest` (pre-v3 kind,
  `restAfter_other`); Range and read-only txn (`commitLog log [] = log` by `backendStep`'s `txnReadonly` conjunct,
  `applierV3backend__Txn.lean:234`); put with its lease missing and `checkTxn` errors (`.rejected .backend`,
  `applierV3backend__Put.lean:186`, `Txn.lean:179`); `LeaseGrant` errors (`.rejected`, `LeaseGrant.lean:70`);
  `LeaseRevoke` of a lease not live (`LeaseRevoke.lean:219`: `revokeLog` the identity by the lessor contract's `Hnd`,
  the table filter by `Hnf`); `Compaction`'s `ErrCompacted` (`Compaction.lean:207`: `cmpRevAfter crev rev = crev`
  from `rev ≤ crev` in `cmpAnswerIs`); the auth store's early returns and checkpoint/alarm paths are not admitted by
  `rqOk`. Where the fact lives: only the read-only-txn one is inside `applyStep`; `Hnd`, `Hnf` and `rev ≤ crev` stay in
  component posts or are consumed inside the proofs, so step 2 exports them up to `cPost`'s `Pre`. **Spec looseness
  (not a Go bug, to tighten with it)**: the cluster contract `isCluster`/`isClusterRest` (`apply/Contracts.lean:593-614`,
  `clusterApplyRest`, unproved rows of `bootClusterRows.spec`) gives `cPost b Pre Post ∗ RO (restSetVersion b s r)`,
  allowing `Pre` with `RO` changed at `b = true`; Go always writes under the lock there (`cluster.go:473,613`), so the
  rows should tie `Pre` to `b = false`. Also: `lessor.Revoke` with `le.rd == nil` returns without the lock and the
  lease live (`lessor.go:339`); the contract's `rdHeld` premise excludes it and the server sets `rd`.
- Mode `on`: not started (the row's `M` at `kvModelOn`, passed where the mode is known: `isServerM`).

**Step 3**: not started.

No axiom, `sorry`, trusted text, top-level premise or top-level statement changed.

### T10 status and handoff, session 9 (2026-11-26, branch `etcd-safe-t10`)

**Build 4 (session 8's)**: green, exit 0 (`/shared/tmp/t10-s8-build4.log`: the 23 users of the protocol and
`etcdserver.Results`, 9976 jobs).

**Item 1 (a), the server's row: defined, not instantiated.** `etcdserver/ImgRow.lean` (defs tier, imports `InvRest`):
`srvImgModel γr A` (the mode-off image's models: `kvModel`, `crevOf`, `kvLeases (pre ++ A)`, `restModel c0 boot (pre ++
A)`, what `bkImg`/`imageRestAt` are of), `srvImgRow γ M e p := ∃ A, srvRLogLb γ A ∗ ⌜p = ai0 + |A| ∧ ∀ m ∈ [e, p],
M (A.take (m - ai0)) = M A⌝` (timeless, persistent), and the step lemmas: `srvImgRow_at` (from `srvRLogLb A` with
`k = ai0 + |A|`, the row at `(k, k)`: `writes_doneR` and `ci_swap_auR` need nothing else, the row at one index has no
model clause to prove), `srvImgRow_nil` (`p = ai0`, from `srvRLogLb []`: `consInv_allocR` at the boot, where
`m0.1 = ai0`), `srvImgRow_skip` (from `srvRLogLb (A ++ [x])`, `i = p + 1 = ai0 + |A| + 1` and `M (A ++ [x]) = M A`;
the row's prefix is `A` by `srvRLogLb_prefix` and the length). Built green on fk-lean1 (`/shared/tmp/t10-s9-build1.log`).
Checked with `/shared/tmp/t10s9-chk.sh FILE…` (copies the files to fk-lean1's worktree and runs `etc/lean-check.py`
there; the remote worktree then differs from the branch until the next `fklean1-check.sh` resets it).

**What blocks the switch (ledger 2026-11-26, "the skip paths' model fact"; decide first).** `skip_doneR` at the
server's row needs `M (A ++ [m]) = M A`. The no-data entry has it; the applier's and `applyConfChange`'s outcomes
without the batch lock (`applyEntryNormal` ~1002, ~1277; `EtcdServer.apply` ~788, ~1874) do not carry it. And the
mode `on` (`wp_proofOn`) needs the row over the mode's model (`kvModelOn`), so `M` is mode-dependent: pass the row
where the mode is known (`isServerM on`/`srvFieldsAtM on`, `AppliedOn.lean`, `AuthCompRows.lean`), not in
`isServerCI` alone.

**Plan for the instantiation (next session)**, so that each step builds green:
1. Generalize the row-agnostic users over `IR` (section `variable {IR} [∀ a b, Timeless (IR a b)]`, as `InvApply`):
   `isServerCI s γ ci` gains `(IR := fun _ _ => True)` (`InvServer`; `ci_get_au`, `wp_ci_*` take `consInv γ IR`),
   `CindexBackend` (566-843), `BuildLemmas` (103, 140), `SnapSendBranch` 121, `SnapApplyOpen` 70/183, `Results`
   1102-1156, the boot packets' `"#Hcons"` (`BootParts` 433, `InvBoot` 416, `InvRestart` 595). No caller changes.
2. Settle the ledger entry (the no-lock outcomes' model fact; `srvImgModelOn` for the mode `on`).
3. `isServer`/`isServerM` (`InvApplier` 749, `AppliedOn` 265, `AuthCompRows` 110) pass `srvImgRow γr.raft (M on γr)`;
   the 12 call sites switch: `writes_done` → `writes_doneR` with `srvImgRow_at` (the entry's committed prefix:
   `A ++ ms.take (j+1)` in `apply`, `A ++ [m]` in `applyEntryNormal`), `skip_done` → `skip_doneR` with
   `srvImgRow_skip`, `ci_swap_au` → `ci_swap_auR` (`SnapApplyOpen` 193) with `srvImgRow_at` at the snapshot's prefix,
   `consInv_alloc` → `consInv_allocR` (`bootstrapBackend` 214) with `srvImgRow_nil`; the boot packets carry the row.
4. Item 1 (c), the retired case of `commit_save_auR`, and (d) as in session 8's list.

Item 2 (P5's certificate route): not started, as session 8 says.

No axiom, `sorry`, trusted text, top-level premise or top-level statement changed.

### T10 status and handoff, session 8 (2026-11-26, branch `etcd-safe-t10`)

**Item 1, the `consInv` image row: first step done** (`InvApply.lean` only; ledger 2026-11-25 "the backend's image row
lives in the apply protocol's `consInv`", now partly applied). The protocol is generic over the row:
`consInv γ (IR : w64 → w64 → IProp GF := fun _ _ => True)` holds `□ IR s.eff s.p` beside `consRest` (timeless rows:
`consInv_timeless` takes `∀ a b, Timeless (IR a b)`). `consInv_open` returns the row, `consInv_close` takes it at `s'`'s
`(eff, p)` (explicit `e p` and `s'.eff = e ∧ s'.p = p`). New: `writes_doneR` (takes `□ IR k k`), `skip_doneR` (takes
`□ IR eff p -∗ □ IR eff i`), `ci_swap_auR` (takes `□ IR s'.eff s'.p`), `consInv_allocR` (takes `□ IR 0 m0.1`),
**`commit_save_auR`**: the commit's `Ψ` gets `□ IR s.eff s.p ∨ ⌜s.k = 0 ∧ s.eff = s.p⌝` with `commitOk s m` (the
right disjunct is the retired-backend case, where `s` is made of the stored index). This is what `kbStep.law`'s
commit point consumes: inside `Tx.Commit`'s update the backend's `UnsafeSave` runs `commit_save_auR`, so the row at
the stored index `m ∈ [eff, p]` is in hand at `_take`/`_putStep`. The old names (`writes_done`, `skip_done`,
`ci_swap_au`, `consInv_alloc`, `commit_save_au`) are corollaries at the trivial row, so no caller changed. `InvApply`
built green on fk-lean1 (build 3, `/shared/tmp/t10-s8-build3.log`). **Build 4 green** (the 23 modules naming the protocol plus `etcdserver.Results`, exit 0, log `/shared/tmp/t10-s8-build4.log`, list `/shared/tmp/t10s8/b1.txt`). `etc/tier-check.py --check` ok.

**Item 1, left** (in order): (a) the server's row `srvImgRow ρ γ e p := ∃ A, srvRLogLb A ∗ ⌜uint.Z p = ai0 + |A| ∧ ∀ m,
e ≤ m ≤ p → the KV model and restModel of A's prefix at m are A's⌝` (a defs module beside `InvServer`, timeless),
and `inv applyN (consInv γ.ap)` → `consInv γ.ap (srvImgRow …)` in the server (`InvServer`, `CindexBackend`,
`SnapApplyOpen`, `bootstrapBackend`, `EtcdServer__apply`, `applyEntryNormal`: the 23 modules of the list); (b) their
callers switch to the `R` lemmas: `writes_doneR` from the apply thread's `kvApplied` (the new prefix), `skip_doneR`
from the no-write paths (an entry that writes nothing keeps the models), `ci_swap_auR` from the snapshot's image,
`consInv_allocR` at the boot; (c) the retired case of `commit_save_auR`: the retired backend's KB must not need an
image (its file lost the name `db` at the install), or a persistent retired fact replaces the pure disjunct; (d) the
backend's crash-aware `cmtInv` with `KB` and `kbStep.law`'s proof at the commit point from (a)'s row plus mvcc's
`mvccImage_commit.law` (proposed; design §1).

**Item 2, P5's certificate route: not started** (budget). Lead's conditions (#50 2026-11-25T16:06:56Z): `walFilesC`
(`storage/WalRecsCrash.lean:67`, `@[no_expose]`, 7 users) names `Hs = walSrvHist d.H` in place; the crash image's
`srvFilesC` row (`InvRestart.lean:128`, `InvCrashImage.lean`) holds `walHistCerts γ.cl sd Hs` (`InvWalCrash.lean:178`);
`bootstrapCrashContract.law` (`etcdserver/CrashInterim.lean:137`) returns exactly the pre's certificates as a visible
frame (no fresh claim); `bootstrapRestartContract` and the graceful slot stay certificate-free. **What P5 must
provide:** `rnDurK_crash.law` (`InvWalCrash.lean`, P5's) extended to return `walHistCerts γ.cl sd Hs` for the
crashed WAL's history `Hs` (with `sd` the snapshot directory's durable indices, as `WalNamesK.sd`); until then T7's
`memberGen_crash_law_holds` takes it as a hypothesis.

No axiom, `sorry`, trusted text, top-level premise or top-level statement changed.

### T10 step 3 (B), session 9 (2026-11-27, branch `etcd-safe-t10s3b-a/2026-11-27`; draft under option (a))

**B5 step 1 green: `NewServerCrash` and the server's `Link`** (10085 jobs, log `/shared/tmp/t10s3b-s9-b2.log`). The
first build (`/shared/tmp/t10s3b-s9-b1.log`) passed `InvRaftLoop`, `raftNode__start` and `run` (session 8's untested
code all held) and failed only in `ApplyAllSnap.lean`: `applySnapshot.specSnapM` fixed the payload's notify at
`isNotify2 … (walSnapRec …) True`, so `applyAll.specSnapM`'s generalized `S2` could not reach it. Fix (ledger 2026-11-27,
"`EtcdServer.applySnapshot.specSnapM`: `notifyc`'s second deposit generalized"): `Spec/…/EtcdServer__applySnapshot.lean`
`specSnapM` takes `(S2 : IProp GF)` after `γnc`, its notify `isNotify2 γnc nc (…) S2` (as `specKeep` already had);
`SnapApplyWalk.lean`'s `applySnapshot_walk` the same (`S2` after `γnc`, its `wp_notify2_receive1` at `S2`); callers
`EtcdServer__applySnapshot.lean` (intro and both walk calls) and `ApplyAllSnap.lean` (both `hASnap` calls). Also
`ApplyAllSnap.lean`'s two `Hidx $$ %True.intro` became `%(by first | trivial | rfl)` (their error was likely fallout;
harmless either way). No axiom states `applySnapshot.specSnapM`: to confirm in the AxCheck rerun (its three
`applySnapshot` specs are now in `AxCheck6.lean`'s targets).

**Not done this session**: step 2 (the 54 modules' build and the `AxCheck6` rerun) and B5 step 2 onward.

**B5 step 2, design notes (not written)**:
* `applyAll.specKeep` best in `specBatch`'s restart vocabulary (`rp`, rows at `ghostOf rp A`), Go's log `A` to `A'`
  (`A <+: A'`, `|A'| = k ≤ |rp.A₀|`, so `ghostOf rp A' = ghostOf rp A = A₀`): payload `es ↦*□ []`, `ownSnapM sn … sv`,
  `taReplayTermsAddr ap ↦□ terms`, `isNotify2 γnc nc S1 (rnReplayJob γn terms rt n)` (after the second receive,
  `taReplayBatch` from the two); post `specBatch`'s with `A ++ unapplied ai ms` → `A'`, `x' = x`, `ai' = k`, `at'` the
  snapshot's term, the ghost `g` unchanged. `k ≤ ciEff` in the run: `applyResR`'s `ai₀ + |A₀| ≤ ciEff`.
* `epCsAt`/`epReplayCfg` are voter facts (`epCsVoters`), so the snapshot's conf state (certified, the voters') fits.
* The tail is `ApplyAllSnap`'s shape (`snapshotIfNeeded… specNoop`: `specKeep` sets both snapshot indexes to `k`) with
  the batch's window merge (`mergedCreate_window_replay`, `EtcdServer__applyAll.lean:~610-690`); `raftAdvancedC`'s
  payload is `rnApSnap`'s (`srvFrozenAt/Below`), not the batch's ranges.
* The run's keep arm: a `run_job_keepC` beside `run_job_snapC` (`EtcdServer__run.lean:527`), case
  `A'.length ≤ (ghostOf rp A).length` of `hwin` (`:1327`); reachable only after B6 drops `rnApSnap`'s A8 bound.

**B6's known issue, a design that avoids a new premise**: `rnReplayHist` (`InvRaftNode.lean:2196`) carries
`replayPending runs γ.a0 n` beside `replayHistoryMatches`; `.empty`'s `|a0| ≤ n` exists only for that conjunct. Its
only consumer is `rnReplayHist.state`/`rnReplayHistP.state` → `rnReplayState` (used nowhere else since session 7: the
job is `rnReplayJob_of_lead`, over `.describe`, i.e. `replayHistoryMatches` alone). So drop `replayPending` from
`rnReplayHist`/`rnReplayHistP` (delete `.state`, the seeds' `replayPending` proofs, possibly `rnReplayState`); then
`.empty` needs no bound. `rnReplayHist` is reached by `NewServer_dist` (through `rnWorkerStartTok`'s seed): a table
row, its direction (pre or post of the axiom) to check.

**Handoff T10s3b-9.** Branch `etcd-safe-t10s3b-a/2026-11-27` (pushed), tree `/shared/etcd-grove-t10s3b`, manifest and
Perennial as Handoff T10s3b-1. Head built green (`NewServerCrash`, `Link`). Next, in order: (1) build the 54 modules
(`lake build --packages=/shared/tmp/t10s3b-manifest.json $(cat /shared/tmp/t10s3b-chk/mods.txt)` under flock +
systemd-run) and rerun `lake env --packages=/shared/tmp/t10s3b-manifest.json lean --run
/shared/tmp/t10s3b-chk/AxCheck6.lean > /shared/tmp/t10s3b-chk/out6c.txt`; expect `out6b.txt`'s hits and none for the
`applySnapshot` specs; fix the table; (2) B5 step 2 as designed above (ledger entry first for `applyAll.specKeep`),
then B6 (the `replayPending` drop above, plus `rnRestartOk`/`rnApSnap`'s A8 bound), B7, B8's parts not needing the
lead's bootLen decision. No axiom statement, `sorry`, premise or trusted text changed; `Spec/` changed this session:
`applySnapshot.specSnapM` (ledger first).

### T10 step 3 (B), session 10 (2026-11-27, branch `etcd-safe-t10s3b-a/2026-11-27`; draft under option (a))

**Step 1 done.** The 54 axiom-declaring modules built green at session 9's head (5318 jobs,
`/shared/tmp/t10s3b-s10-b1.log`); `AxCheck6` rerun, `/shared/tmp/t10s3b-chk/out6c.txt`, identical to `out6b.txt`
(149 axioms; no hit for `applySnapshot.specSnapM`/`specKeep`/`spec`). Table rows updated.

**B5 step 2: STOPPED at the design (no Lean written).** Writing `applyAll.specKeep`'s post as designed
(`specBatch`'s post with Go's log `A'`) needs the rest buckets `srvRestRM on E' γr rp A'` (`ApplyRDefs.lean:90`:
inside the window `srvRestRpM … rp.A₀ (restReplay γr rp A')`, an exact image, `E.RO r`). That is false of the Go:
the fork's keep guard (`8aa40fd5c`, `applySnapshot`) leaves the stores as they are, so Go's in-memory rest state stays
`restReplay γr rp A` (the replay of `A.drop rp.b` only), and the entries `A'.drop |A|` are never replayed v2-only.
`restEntryV2` is not a no-op: `restUpdateAttrs false` sets a member's `name`/`clientURLs` in memory
(`UpdateAttributes(…, false)`, `membership/cluster.go:467-496` at the pin; `ccRest false` and `restSetVersion false`
are no-ops). **Consequence for the Go (a finding about our fork's guard, not upstream):** after a crash with the
backend ahead of the WAL, the replay of an in-window `ClusterMemberAttrSet` entry regresses that member's attributes in
memory to the entry's (the backend, recovered at `A₀`, has the final ones); if a leader snapshot at `k ≤ ci` then
takes the keep path past a later attribute update of the same member (`|A| < j ≤ k`), that update is never replayed and
the member's in-memory attributes stay stale past the window: `restReplay_close`'s identity (replaying a *suffix* of the
log gives the model back) does not hold for the gapped replay `A.drop b ++ A₀.drop k`. So past the window `srvRestM`
(memory = the model of Go's log) would be false, and `MemberList` could report the stale name/URLs.

*Proposed fix (fork, for the lead/Upamanyu; needs a fork commit, re-translation and `applySnapshot.wp_proofKeep`'s
update):* in the keep branch, also reset the in-memory members from the backend (`s.cluster.Recover(...)` or the
narrower member-attribute reload), so Go's rest state is the backend model at `A₀` again. Then the keep's post is the
run's invariant at the **restart point `rp' = ⟨|A'|, rp.A₀⟩`** (`restReplay γr rp' G` replays only `G.drop |A'|` over the
same base), which `restReplay_close` closes at the window's end unchanged; `applyResR`'s other rows depend on `rp.A₀`
alone. `run`'s keep arm would then move the loop's `rp` (it is fixed today: `run`'s loop invariant needs `rp` an
existential or a ghost of the loop). Alternative without a fork change: generalize `applyResR`'s rest image to the
replay of an arbitrary sub-list of the window (and accept a stale-attribute model past it): it weakens what the server
promises (`MemberList`), so not recommended.

**B6 part 1 done, built green** (`NewServerCrash`, the server's `Link` and the 54 axiom modules, 10367 jobs, `/shared/tmp/t10s3b-s10-b3.log`; the `.empty` call needed its `n` explicit).** `rnReplayHist`/`rnReplayHistP` (`InvRaftNode.lean`) drop `replayPending`
(table row above: weakens `NewServer_dist`'s post); deleted `rnReplayHist.state`/`rnReplayHistP.state` (no users);
`.intro` loses `hp`, `.empty` loses `|a0| ≤ n`; `appendEntries(P)`'s nonempty case no longer needs the retain/fold
coverage (its `above` premise is now unused, kept: B6 part 2 can drop it with the A8 bound); seeds in
`NodeStartLinked.lean` (both boots) and the `.empty` call in `raftNode__start.lean`. `rnReplayState`,
`replayPending*`, `replaySeed_pending` and `ReplayWorkerTerms.lean`'s lemmas are now unused (left for cleanup).

**Handoff T10s3b-10** (stopped at the coordinator's context rule). Branch `etcd-safe-t10s3b-a/2026-11-27` (pushed),
tree `/shared/etcd-grove-t10s3b`, manifest and Perennial as Handoff T10s3b-1. Head built green (`NewServerCrash`,
`Link`, the 54 axiom modules: `/shared/tmp/t10s3b-s10-b3.log`). `AxCheck6` NOT rerun after B6 part 1 (the definition
dropped a conjunct; the reachability of names is unchanged, but rerun it to confirm: `lake env
--packages=/shared/tmp/t10s3b-manifest.json lean --run /shared/tmp/t10s3b-chk/AxCheck6.lean > …/out6d.txt`, expect
`out6c.txt`). Next, in order: (1) **B5 step 2 waits on a decision** (lead/Upamanyu): the keep guard's stale in-memory
member attributes (above; proposed fork fix: reset the members from the backend in the keep branch, then the post at
restart point `⟨|A'|, rp.A₀⟩`, and `run`'s loop over a moving `rp`); if the finding is confirmed, also record it per
CLAUDE.md "Issues" (it is in our fork, so `notes/`, done here) and add a Go test to the fork. (2) B6 part 2 (drop
`rnRestartOk`'s `|a0| ≤ commit0` and `rnApSnap`'s A8 bound, plus `appendEntries(P)`'s now-unused `above`) needs B5's
keep arm in `run` first (`hwin`'s other case). (3) B7, B8 as in Handoff T10s3b-5. No axiom statement, `sorry`, premise,
trusted text or `Spec/` changed this session.

### T10 step 3 (B), session 11 (2026-11-27, branch `etcd-safe-t10s3b-a/2026-11-27`; draft under option (a))

**B8, `confRowW`'s second case: done (built green, `/shared/tmp/t10s3b-s11-b1.log`, 10573 jobs: `NewServerCrash`,
the server's `Link`, the three copies of `InvNodeRule`).** Raft API law `confAt_committed` (proved:
`InvApiDec.confAt_committed_impl`; `InvNodeRule.confAt_committed`; patch `/shared/tmp/t10s3b-confAt-committed.patch`),
copies regenerated (`etc/gen-raft-tla.py`, `etc/copy-part.py`: `RaftTla`, `RaftNoAx`, `KvRaft`; both `--check` clean;
there is no `KvNet` part in this tree). `srvCrashImageAt_disk` (`NewServerRAt.lean`) now takes
`srvRaftLogInv ⟨γ, [], W64 0⟩` (and `srvConfN`, `srvLogN ⊆ E`) and its failure case is
`¬ (i ≤ σ.commit ∧ σ.b ≤ i ∧ bootLen ≤ i)`: the conf row's second case gives `confAt (i+1) m'`; both `confAt i m`
and `confAt (i+1) m'` lie over committed logs (`confAt_committed`), so both are `simple cfg`
(`srv_confAt_eq_simple`) and `m = m'`. `NewServerCrash` passes `#Hsrl` (at `HρRaft`). No definition an axiom reaches
changed (two theorems), so no packet row; no axiom, `sorry`, premise, `Spec/` or trusted text changed.

**B7: STOPPED (blocked on B6 part 2, hence on B5's keep arm).** Dropping the commit bound from the stop images breaks
the graceful restart, which consumes it:
* `rnStopImage`'s `γ.a0.length ≤ σ.commit` flows through `rn_esc_take` and `raftNode.stop`'s spec
  (`Spec/…/raftNode__stop.lean:58`) into `StopShutdown`, which needs it for `wal.stopImage`'s `i ≤ σ.commit` at
  `ai = |pre ++ ghostOf rp A| = max(|A|, |a0|)` (`StopShutdown.lean:363`, `:713`). So B7's two halves go together.
* `wal.stopImage`'s `i ≤ σ.commit` is consumed by `NewServer.wp_proofRG` (`NewServerR.lean:281`, `restart_idx` at
  `:341`): `|A| ≤ σ.commit` and `bootLen ≤ σ.commit` feed `bootstrappedRaft.newRaftNode.spec`'s `.restart` premises
  (`:454`: `rnBootPre`, `NodeStartSpecR`, `replaySeed_facts`) and `rnRestartOk`'s `|a0| ≤ commit0`, and the restart
  contract's `i ≤ σ.commit` (`bootstrapRestartContract`, `InvRestart.lean:742`). Without the bound the graceful restart
  *is* B8's case (i) (`σ.commit < i`), which needs B6 part 2 (`rnRestartOk` without `|a0| ≤ commit0`) and B5's keep
  arm: both on hold by the lead's rule. No partial B7 keeps the graceful restart green (dropping `rnStopImage`'s half
  alone forces `StopShutdown` to drop `wal.stopImage`'s). Nothing written; packet rows 7, 8 stay "not yet changed".

**B8, `i < bootLen`: STOPPED (the ruled premise does not suffice).** Two things are missing in that case, and
`γ.cl.bootLen = γ.boot.length` (already derivable from `#Hsrl`'s `srvClusterOk`, so not even a new premise for
`specC`) gives neither: (1) the crash contract's antecedent `γ.cl.bootLen ≤ σ.commit` (the crash image does not carry
it; an unsaved WAL, `σ.commit < bootLen`, is Go's `Discard`/first-start branch, which B4 handles by F-B1's premise
`γ.cl.bootLen ≤ σ.commit →` on `specC_dist`/`specCK`, not by K-4's equation); (2) the restart proof at `i < bootLen`:
`srvDiskImageAt` (inside `Serve_dist`'s `srvDoneInv`) and `bootstrapAtR` require `bootLen ≤ i`, so the case is not an
instance of `specRAt`. In `NewServerR` `bootLen ≤ i` is used only through `restart_idx` for `bootLen ≤ σ.commit`, so
with (1) in hand the fix would be `srvDiskImageAt`'s `⌜bootLen ≤ i⌝` → `⌜bootLen ≤ σ.commit⌝` (an incomparable change
of a definition `Serve_dist` reaches: review + Upamanyu) or a second hinge. For the lead: where (1) comes from (F-B1's
premise on `specC`, a crash-image row, or a raft law), and whether to change `srvDiskImageAt`.

**What remains of B8** (`NewServerCrash.lean`'s `sorry`, now under `¬ (i ≤ σ.commit ∧ σ.b ≤ i ∧ bootLen ≤ i)`):
(i) `σ.commit < i`: B5's keep arm, B6 part 2, B7, `restart_idx`'s `|A| ≤ σ.commit` dropped in `NewServerR` (held);
(iii) `i < bootLen`: the lead's decision above; (iv) `i < σ.b` (`.snap.db`): second hinge, not started (left as told).

**Handoff T10s3b-11** (stopped at the coordinator's context rule). Branch `etcd-safe-t10s3b-a/2026-11-27` (pushed),
tree `/shared/etcd-grove-t10s3b`, manifest `/shared/tmp/t10s3b-manifest.json` (Perennial `/shared/perennial-a706aeb9a`).
Head built green for `NewServerCrash`, `Link` and the copies' `InvNodeRule` (log above). The 54 axiom modules of
`notes/t10s3b-chk/mods.txt` NOT rebuilt since (raft's `InvNodeRule` changed, so they are stale): build them, then rerun
`AxCheck6` (`lake env --packages=/shared/tmp/t10s3b-manifest.json lean --run notes/t10s3b-chk/AxCheck6.lean`); expect
`out6c.txt` (no definition changed this session). Next: nothing startable without decisions — B7 and B8 (i) wait on the
keep-guard fork decision (B5 keep arm, B6 part 2); B8 (iii) waits on the lead (above); B8 (iv) is the large
`.snap.db` hinge, not asked for. No axiom statement, `sorry`, premise, `Spec/` or trusted text changed this session.

### T10 step 3 (B), session 12 (T10s3b-12, 2026-11-27): the reverts to (A) under the boot fix (D); T10's term row

The fork's keep guard is replaced by the boot fix (D) (#50; `notes/keepguard-optD/t10-t4-impact.md`). The split agreed
with the etcd_safe lead: this branch does the §2 reverts and T10's image row (§3 item 6); the lead's helper does the
boot contracts, the crash image's guarded term row (§3 item 3) and cindex's pair (§3 item 5), rebasing onto this.

* **Reverts** (commit `6a99a0bafa`): every `Proof/`/`Spec/` file B1, B2, B3 (both parts), B5 step 1, B6 part 1 and
  `RNNames.s0` touched restored from the (A) base `0fd28cd373` (`NotifyCD.lean` deleted): `ApplyAllSnap`,
  `EtcdServer__applyAll`, `EtcdServer__applySnapshot`, `EtcdServer__run`, `InvRaftLoop`, `InvRaftNode`, `NodeStart`,
  `NodeStartLinked`, `ReplayHistory`, `ReplayJob`, `ReplaySeed`, `ReplayWorkerTerms`, `SnapApplyWalk`,
  `bootstrappedRaft__newRaftNode`, `newRaftNode`, `raftNode__start` (and the four `Spec/` files; ledger entries
  "… reverted (T10s3b-12)", 2026-11-27, before the revert). Kept: session 11's `confAt_committed` (the four trees'
  `InvApiDec`/`InvNodeRule`) and `srvCrashImageAt_disk` (`NewServerRAt`, `NewServerCrash`): no other commit since
  `0fd28cd373` touched those files. `git diff 0fd28cd373` on Lean files is now session 11's alone (theorems only, no
  definition). The packet `notes/t10s3b-axiom-packet.md` is marked withdrawn (rows 1-8). Sessions 1-11's notes above
  stay as the record; B5 step 2, B6 part 2, B7 are never done (impact note §1).
* **T10's term row** (§3 item 6): `bkTermRow A D` (`dist/crash/BackendImage.lean`): the stored term key is `encMeta`
  of the term of `A`'s last entry (the committed entry at `i`; vacuous at `A = []`, the boot data, whose row is the
  crash image's, item 3), a conjunct of `bkImg`'s pure part. `bkImg` has no consumer yet (statements only), so
  nothing else moves. **`batchLockInv`'s row is not added**: its supply needs cindex's pair, the helper's item 5.
  The interface T10 needs from it:
  - `UnsafeSave` (the hook's save of `(k, t)`, read once from the pair) returns, persistently, the pair predicate
    at what it stored: `k ≠ 0 → P k t`, with the server's `P k t := ∃ L, srvRLogLb ρ L ∗ ⌜ai0 + |L| = k ∧
    (pre ++ L).getLast?.map (·.term) = some t⌝` (or raft's `isCommittedLogLb` of a log of length `k` with last term
    `t`), and `P k t → t ≠ 0` (entry terms are at least 1; raft fact), so `metaAfterSave mm k t = (k, t)`;
  - then the server's batch-lock instance keeps `uint.Z ai0 < uint.Z mm.1 → P mm.1 mm.2` beside `ghostVar γ.mt mm`
    (true at the boot, `mm = m0` with `mm.1 = ai0`; kept by `metaAfterSave`), and `kbStep.law`'s image of `S` gets
    `bkTermRow (A.take (m - ai0)) S` from it and `srvRLogLb_prefix` (two committed prefixes, same length → same last
    entry).
* **Builds and AxCheck** (manifest `/shared/tmp/t10s3b-manifest.json`): the 54 modules of `notes/t10s3b-chk/mods.txt`,
  `NewServerCrash`, the server's `Link` and `InvNodeRule` in the main tree, `RaftTla`, `RaftNoAx`, `KvRaft`: green
  (10854 jobs, `/shared/tmp/t10s3b12-b1.log`); `BackendImage` green. `AxCheck6` rerun: `notes/t10s3b-chk/out6d.txt`,
  149 repo axioms; the hits are the names of its target list that exist at the base (`RNNames`, `rnLoopTok(P)`,
  `rnWorkerStartTok`, `rnRestartOk`, `isNotify`, `isNotify2`, `rnApN`, `rnApSnap`, `rnApR`, `rnApP`, `rnReplayJob`,
  `rnStopImage`, `wal.stopImage`), all now at their `0fd28cd373` text; `isNotifyD`, `notifyDInv`, `notifyDMatch` and
  `rnReplayHist` no longer reached. `0fd28cd373..7ff538e61d` added only definitions no axiom reaches (B1/B2's
  `rnReplayHist` layer, now gone too), so `NewServer_dist`, `Serve_dist`, `NewPeerHandler_dist` and `PeerServe_dist`
  mean what they meant at `7ff538e61d`. No residual.
* **Left** (the helper's, impact note §3-4): the boot contracts, the crash image's guarded term row, cindex's pair,
  `batchLockInv`'s term conjunct over it (interface above), B8 (iii)/(iv). No axiom, `sorry`, premise or trusted
  text changed this session.

### T10 step 3 (B), session 13 (T10s3b-13, 2026-11-27): the keep guard's reverts in applySnapshot; blocked on cindex's callers

* **Merge**: `etcd-safe-keepfix/2026-11-27` at `784f52f273` (Go at fork `01b0497d0`, the keep guard gone; cindex's
  pair `b92ab3201b`) fast-forwarded into this branch (it had already merged ours).
* **§2 reverts done** (commit after `784f52f273`; ledger entry "`EtcdServer.applySnapshot.specKeep` removed; …
  (T10s3b-13)" first): `applySnapshot.specKeep` and `wp_proofKeep` removed, `applySnapshot.spec := specEmpty ∧
  specSnapM`; `specSnapM`'s `hle` back to `≤`, no `hpd`; `applyAll.specSnapM` without `st.pending = false`;
  `applySnapshot_walk` without the guard's `ConsistentIndex` read (and `wp_ci_swap` at `st`, not `stLoaded γ st`);
  callers (`ApplyAllSnap`, `applyAll`'s `hASnap.2`, `run_job_snapC`) adjusted. The Link's callee list is
  unchanged (`hCIg` is still used by the walk's post-`SetBackend` read). B7 was never done; nothing left of it.
* **Build**: `InvServer` does not build at `b92ab3201b` (its `wp_ci_unsafeGet`/`wp_ci_get`/`wp_ci_hookSet`/
  `wp_ci_advance` against the new cindex specs: the lead's list, "not yet updated"). With those four proofs stubbed
  locally (never committed: `/shared/tmp/t10s3b13-InvServer-stub.lean`), `EtcdServer__applySnapshot`,
  `ApplyAllSnap`, `EtcdServer__applyAll`, `EtcdServer__run` build green (4565 jobs, `/shared/tmp/t10s3b13-b2.log`).
  `NewServerCrash`/`Link` then stop at `bootstrapBackend.lean:214` (`NewConsistentIndex`'s `P`, also the lead's
  list; `/shared/tmp/t10s3b13-b3.log`). The 54 axiom modules and `AxCheck6` not rerun: the cone does not build.
* **Task 2 (`bkTermRow` ← `srvCIPair`) not started**: `srvCIPair` and `metaTermOf` are defined nowhere (the lead's
  pushed branches `etcd-safe-keepfix/2026-11-27` @ `784f52f273` and `-wip` @ `b74162026e`; the wip names
  `srvCIPair` only in a comment, `CINames.P`/`isCI ci γ P` its option A), and no restart contract has the premise
  `⌜i = 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)`. Per the brief: stopped, reported.

**Handoff T10s3b-13.** Branch `etcd-safe-t10s3b-a/2026-11-27` (pushed), tree `/shared/etcd-grove-t10s3b`, manifest and
Perennial as Handoff T10s3b-1. Next, once the lead lands `srvCIPair` and the cindex callers (`InvServer`'s four
lemmas, `bootstrapBackend`'s `NewConsistentIndex`): merge it, build `NewServerCrash`, the `Link`, the 54 modules of
`notes/t10s3b-chk/mods.txt`, rerun `AxCheck6`; then task 2 (`batchLockInv`'s term conjunct from `UnsafeSave`'s pair
predicate, session 12's interface note). No axiom statement, `sorry`, premise or trusted text changed.

### Handoff SYNC-1 (2026-11-28; the crash line and the keep-guard work on lean `3da78a5581` with one etcd pin; STOPPED before the build)

**Fork** (local only, the user pushes it): `upamanyus/etcd` branch `goose-lean-crashsync/2026-11-27` = `780d689f6`
(worktree `/shared/etcd-fork-crashsync`): `d26dd5da6` (lean's pin) + the crash line's 7 commits (`df6af0c36..251a430ce`,
cherry-picked: `47d6cdeeb`..`251a430ce`) + keepfix's 5 (`251a430ce..b1512efdd`, branch `keepfix-d-term/2026-11-27`: the keep
guard reverted, cindex's own term, the WAL brought up to the backend's consistent index, fix (c) the member's raft term saved
with the consistent index). No conflicts; the tree is `b1512efdd`'s plus exactly `d26dd5da6`'s LeaseTimeToLive commit.
`go test` (etcdserver, cindex, backend, wal, schema) passes; `TestWALByteMix` (pre-existing, exhaustive) skipped: it alone
exceeds the 10-minute default timeout.

**This branch** (`etcd-safe-crashsync/2026-11-27`, worktree `/shared/etcd-grove-crashsync`): off the crash line's pushed head
`027bafc765` (DELTA-6; DELTA-7's local lean merge `ceab063d9b` was not pushed), merged `etcd-safe-t10s3b-a` `1bf4211471`
(conflicts: the etcd pin in `etc/goose.py` and the examples' go.mod/go.sum, resolved to `780d689f6`) and lean `3da78a5581`
(conflict: `examples/k8s/dist/go.sum`, lean's with the etcd lines at `780d689f6`, `go mod tidy`); status-history rebuilt as
lean's lines in lean's order (+47/−0). The go.sum hashes were computed from the local clone (`GIT_CONFIG_GLOBAL` with
`url./shared/etcd.insteadOf`, `GOPRIVATE`): they are content hashes, valid once the user pushes `780d689f6`. Retranslated
(`etc/goose.py --src etcd=/shared/etcd-fork-crashsync`): 4 files change, all from `b1512efdd` (fix (c)): `Code/.../etcdserver`,
`cindex`, `storage/schema`, `GeneratedProof/.../cindex`. copy-part, gen-raft-tla, gen-specs-pkginit, gen-k8s-deep,
gen-pbschema, gen-driver-boottable `--check` green.

**Why it stopped (rule #8):** `etc/gen-init.py` then regenerates `storage/schema/Init.lean` with a NEW trust-boundary axiom
`schema.opaqueInitsOk` (fix (c)'s `MetaConsistentIndexRaftTermName`, names-only), and cindex's `UnsafeSave` now calls the
names-only `UnsafeUpdateConsistentIndexRaftTerm`: its proof needs a new callee spec. Both are the lead's keepfix (c) step 1
(`etcd-safe-keepfix` `7cf348d97c`: schema.toml's four names, gen-init's `raftTermKeyBytes` fact, the cindex triple), not
mechanical fallout. Not committed: gen-init's output (so `gen-init --check` fails on this branch until (c)'s Lean lands).
Not done: build, gates, tcb, vocabulary diff. Options: (1) the lead merges this branch into `etcd-safe-keepfix` (whose (c)
step 1 fixes both) and builds there; (2) a fork commit without fix (c) (`d26dd5da6` + crash line + `251a430ce..01b0497d0`,
t10s3b-a's level), whose retranslation should leave `Code/` unchanged, built here as the mechanical sync.

## G1: the crash-mode backend (2026-11-28, branch `etcd-safe-g1/2026-11-28`; the etcd_safe owner)

**Decision 4a (i)** (coordinator-E, #50 2026-11-28 18:01Z, on 7243464126): bbolt's crash record `dbCrashKeep γ.db i0 Dl Dc`
(C-I1) lives **inside the backend's own commit invariant**, in place of `dbHalf`, with the client payload `KB Dl Dc`
beside it; not in the slot's `Kb` (P5s §2.4 / B4 §9's text, superseded). Why: commits stay backend-internal, so the
apply path's specs are instances; under (ii) every commit spec would thread an atomic update to an outside invariant.
Consequences for P5s: `Close` (W5's `DB.Close.specC`) reaches the record in the invariant (a stopping commit keeps it
there beside `bStopped`); `kbClose.law` moves the slot's phase from `Close`'s post.

**The shape** (`storage/backend/InvBackend.lean`, "The crash mode"):
- `BMode hlc GF`: `plain` or `crash i0 KB hlc_eq hKBt hKB` (the crash laws' `hlc = hasLC`, the payload timeless,
  its step law `kbStepK`: T10's `kbStep.law` without the batch lock's view; a payload reading the committed data
  will add it).
- `cmtBodyK`/`cmtInvK`: the record at the committed data with the payload, the readers' bound and the
  registrations, or `bStopped` with the record kept. `cmtInvM md` dispatches.
- **One body**: `isBackendX γ P W Pk b C` (the old text, the commit invariant `C` its last conjunct);
  `isBackend γ P W Pk b (md := .plain) := isBackendX … (cmtInvM … md)`. Every spec stating `isBackend γ P W Pk b`
  is the plain one; the projection lemmas take any mode.
- Stop: `stopOutM md S` (plain `dbHalf`, crash nothing), `bDBOutGM`/`bDBOutM` (`bDBOutG`/`bDBOut` at `plain`).

**The pattern for specs**: `X.specM (md)` is `X.spec`'s text at `isBackend … md` (and `bDBOutGM`/`stopOutM`
where the stop hands the half out); `X.wp_proofM md` the one proof, over its callees' `specM md`; `X.spec` keeps
its text and `X.wp_proof` is derived at `.plain` (`simpa` over the unfolded abbrevs), so `Link.lean` is unchanged.
The edit is mechanical (one per spec: copy the abbrev and the theorem, add `md`, convert the callee hypotheses).

**Done (VM builds, through the backend's and the server's Links)**:
- `CommitK.lean`: `cmtK_commitAU` (bbolt's versioned commit update through the record: `_take`, `Tx.Commit` at
  ν+1, `_putStep`, `_putSame` on abort, the payload stepped), `cmtK_stopAU`, `cmtK_arm_noop`.
- In either mode: `batchTx.commit` (its glue by cases on the mode), `batchTxBuffered.unsafeCommit`, `.commit`,
  `.Unlock` (`unlock_coreC`), `.Commit` (+`specCnt`), `.CommitAndStop`, `backend.ForceCommit`, the lock and
  unsafe-operation specs and wrappers (35 specs in all).

**Left** (in order): `backend.Snapshot` and `RegSnap` (they read or register in the invariant: a crash branch
like the commit's); the stop path (`bDoneEsc`/`isStopChans` over `bDBOutM`, `backend.run`, `backend.Close` over W5,
whose branch is not on this line yet); the crash-mode open (`dbCrashKeep_new`; D-B4-5 (b) first: derive the write
transaction and inode without changing `OpenBackend`'s axiom post); the specs above the backend that name
`isBackend` (schema, lease, etcdserver). **Retire the default** once every user is in crash mode (coordinator-E):
the opens then choose the mode.

**G1 state at 2026-11-28 ~19:35Z** (`etcd-safe-g1/2026-11-28` @ `74be5093f9`; full build 31211 jobs, `tcb-report
--check` 364/0/90 unchanged). Generic in the mode, with crash-mode proofs: the commit chain (`batchTx.commit`,
`batchTxBuffered.unsafeCommit`/`commit`/`Unlock`/`Commit`(+`specCnt`)/`CommitAndStop`, `backend.ForceCommit`),
the lock and unsafe-operation specs and wrappers, the readers, `backend.Snapshot` (crash read through a quarter of
the record's half: `snapGlue_DBBeginK`; `reg_registerK`), the stop escrow (`bDoneEscX`/`M`, `isStopChansAtM`/`M`)
and `backend.run`. 50 backend specs carry a `specM`.

**Blocked:**
- `backend.Close`'s crash case: bbolt's W5 (`DB.Close.specC`, `bbolt-crash-w5/2026-11-26` @ `192e4d1b1c`) moves the
  bbolt fork pin; not on this line (asked kaashoek, #50 7244325543).
- The crash-mode open: `dbCrashKeep_new` needs `dbOpts γ` = `boltSyncs γ`, which no proved spec gives (bbolt's
  `Open.spec` post lacks it; `dbFixed` keeps `∃ x, db.NoSync ↦□ x`). Proposal (#50 7244576244): bbolt's `Open` post
  gains `⌜o.NoSync' = false ∧ o.NoGrowSync' = false⌝ -∗ boltSyncs γ`; then a crash-mode `New` allocates `cmtInvK`;
  then `OpenBackend`'s axiom post gets its crash variant (packet + review), its `dbOpts` conjunct becoming `New`'s.

**Open design question, above the backend.** `mvcc.mvccBackend` embeds `backend.isBackend d.γB d.P (lateW d.gx) Pk
d.be` (plain), and the mvcc and apply layers state `mvccBackend`. The binder pattern (`specM md`) would reach
hundreds of specs there. Two cheaper routes, to decide before going up:
- (α) the mode as a field of mvcc's storage record `KBReal` (`d.md`), `mvccBackend`'s `isBackend … d.be d.md`: no
  mvcc spec changes; `KBReal`'s uses that compare records need checking (an `IProp`-valued field).
- (β) `isBackend` holds `∃ md, cmtInvM md` plus a persistent ghost tag of the mode (`Option Ino`, data), so no spec
  anywhere names the mode; only the proofs that open the commit invariant case on it (done above), and the stop's
  posts become `bDBOutGM` under the tag. The backend layer's `specM` would then collapse back to one spec each.
(β) is the smaller end state (no second view at all, the clean-end-state rule); (α) keeps today's work as is.

**Decided (β)** (kaashoek, #50 2026-11-28 19:32Z, on 7244589632; T7's `memberBackend.law` takes the payload from the
run's keep `KeepB`, i.e. the opener's `cmtInvK`, never from `isBackend`). **Plan for the rework** (next session):
1. **The tag:** a persistent ghost `bModeTag γ (t : Option Fs.Ino)` (`none` plain, `some i0` crash). Candidate name: extend the
   registry's discarded `cmtNames γ gm gc` (`γ.txb`) to a triple with the tag's name, so `BNames` is unchanged.
2. **`isBackend γ P W Pk b := isBackendX … (∃ md, cmtInvM md ∗ bModeTag γ (tagOf md))`**: no mode argument; drop
   every `specM`/`wp_proofM` (each spec back to one text, its proof the generic one, which already cases on the
   mode inside the glue lemmas: `kvGlue_Tx__Commit_kvM`, `cmt_arm_noopM`, `snapGlue_DBBeginM`, `reg_registerM`).
3. **The stop's posts:** `stopOut γ S := ∃ t, bModeTag γ t ∗ (if t = none then dbHalf γ.db S else True)` in place of
   `dbHalf`/`stopOutM` (`batchTx.commit`'s stop arm, `bDBOutG`, `bDoneEsc`, `CommitAndStop`, `run`).
4. **Checks before the rework (kaashoek's conditions):** every graceful opener (the no-crash server, mvccfull,
   tests) keeps its `bModeTag γ none` from the open, so that a graceful `Close` takes `dbHalf` back; `HardStop.specG`'s
   escrow; `Close` cases on the tag (plain: today's proof; crash: W5).
5. **Trust listing at landing:** the axioms whose posts state `isBackend` (`storage.OpenBackend`, `newPostK`'s users,
   `NewServer_dist`, ...) keep their text but its definition changes (an existential inside): list them for coordinator-E
   as changed vocabulary.

**G1 (β) state at 2026-11-29 ~00:30Z** (`etcd-safe-g1/2026-11-28`):
- **Step 1** (`e523ed81c3`): the tag's name in the registry (`cmtNames`: `(gm, gc, gt)`), `bModeTag`, `bModeTag_agree`.
- **Step 2** (`a64e1d7169`; full build green, tcb 364/0/90):
  - `isBackend := isBackendX … (∃ md, cmtInvM md ∗ bModeTag γ md.tagOf)`;
  - every `specM`/`wp_proofM` collapsed: one spec and one proof each;
  - the stop's posts are by the tag (`∃ t, bModeTag γ t ∗ stopOutM γ t S`), with `bDBOutGM`/`bDBOutM`/`bDoneEscM`/`isStopChansAtM` at `t`;
  - `run` takes the tag, and `New` allocates `none`.
- **Step 3** (the next commit): the crash-mode `Close` over W5.
  - **`recTok γ`.** It is exclusive, and its name `gk` is in the tag's value `(t, gk)`.
    - `cmtBodyK`'s running branch holds it.
    - The stopping commit hands it out through the escrow (`stopOutM γ (some _) := recTok γ`).
    - The stopped branch is `bStopped ∗ ((record ∗ KB) ∨ (recTok ∗ ∃ Dl Dn, KB Dl Dn))`. `Close`, holding the token, finds the record there. It leaves the token, and the payload for the opener's keep, in its place.
  - **`tagIno γ t`.** In crash mode the tag carries `onFs (boltIno γ.db i0)`, so the record's file is the database's inode.
  - **`isStopChans := isStopChansM … none`** (an abbrev). The plain tag is inside it, which meets kaashoek's condition 4: a graceful opener holds `bModeTag γ none` through it.
  - **`backend.Close.spec`** binds the tag `t` (`isStopChansM … t`) and gives `bClosedM γ.db t D`: at `none` that is `bClosed`; at `some i0` it is the durable file, `fileHoldsMDurC`. There is one proof, which cases on the tag.
  - **W5 changed** (bbolt's `DB.Close.specC`). Its update takes `▷ boltCrashRec`. The record holds an `inv`, so it is not timeless, and a caller keeping it in its own invariant could not hand it over un-latered on every opening. The proof needs only the record's half and its registration at the commit point, both timeless, so it spends no credit (bbolt is generic in `hlc`).
- **Vocabulary whose meaning changed** (for the trust listing):
  - `isBackend`: an existential mode and its tag inside;
  - `isStopChans`: the plain tag inside;
  - `bDoneEsc`/`bDBOut`: unchanged text, now `…M none` by `rfl`;
  - `backend.Close.spec`: the tag binder, and `bClosedM`;
  - `DB.Close.specC`: the `▷`.
- **Left:**
  1. The crash-mode `New`, over W6's `Open.specC`: the record from the AU's `COMM`, `cmtInvK` allocated, the tag `some i0` with `tagIno`, and `recTok` put into the invariant.
  2. Then, if T7 needs it, the opener-side law that takes the payload `KB` back after `Close`.

**The crash-mode `New` (2026-11-29, kaashoek's approval #50 00:35Z):** `backend.New.specK` /
`newBackend.specK` are proved (`wp_NewK`, `wp_newBackendK`).
- **One proof with the plain constructor.** `newBackend.wp_core` is generic in the mode `md`, in bbolt's `Open` in backend vocabulary (`hOpen`), and in how the commit invariant is made (`hmk` over `cmtFresh`). `backend_initG` is generic the same way: `stop_init` at the tag, and `newPostKM`.
- **The record's handoff.** At bbolt's `Open.specC` commit point (`kvGlue_OpenC`), the record and the payload go into `recInv` (allocated inside the `COMM`). `New` later moves them into `cmtInvK` in one ghost step (`cmt_alloc_crash`), so the record is never in a local frame.
- **`optsAtS`.** The options with `NoSync`/`NoGrowSync` known, for `Open.specC`'s `optsAtSyncs`.
- **The axiom packet** for `OpenBackend`'s crash variant: `notes/axiom-review/openbackend-crash.md` (not in the code).

## The batch lock's image row and the floor (stage (2)+(3), 2026-12-05)

Branch `imgrow/2026-12-05` off `lean` `9a0bef5920`. Owner: upamanyus worker, session 94365971 (#50 7438313714,
7438333340; assignment 7436522641). It serves theorem A's `hR` (the crash instance of `kbIcLaw`, which B4-R takes as
an explicit hypothesis) and the backend part of `hF0e`. **Status (2026-12-05): §13 is the START HERE.** (2a) part 1
is built (the variant `mvccImage_commitE.law`, §10). §13 is (2a) part 2, the steady-state row, under #50's decisions
((O5), (W-real), (T) withdrawn): its exact texts, the two (W-real) checks (the second finds the write-back placement
unsound when a delete is pending; §13.3) and B1's per-axiom polarity. §§11-12 (the open-write ticket (T), applied on
`mvccopen/2026-12-05`) are not on this line: (T) is withdrawn. §§1-9 are the plan and design, written before any Lean.

### 0. What landed since the T10 design (reconciliation)

- **The commit step.** T10's `kbAnnounce`/`kbLand`/`kbStep.law` (`dist/crash/BackendImage.lean`) are superseded by
  G1 and K-15..K-18 (`storage/backend/InvBackend.lean`):
  - the payload `KB` and the certificate `IC` are fields of `BMode.crash`;
  - the step is `kbStepI KB IC` (`KB Dl Dn -∗ □ IC S ==∗ KB (if S = Dn then Dl else Dn) S`);
  - the certificate comes from the client law `kbIcLaw γ P W Pk IC := □ ∀ S, (obsIn … S ∨ obsInW … S) -∗ □ IC S`.
    It has no update (K-17), so `certK_get` keeps the frame by `persistent_entails_left`.
  - `kbSync.law` (the resync after a returned commit) is still only a draft. No backend spec has it.
- **The payload.** T10's `KB = bkPayload ∗ ciFloorAuth γc (ciOf Dl)` is now K-4's `srvKB` (`dist/crash/BackendKeep.lean`):
  - T10's `ciFloorAuth` is the floor `∃ γf f, ⌜k.νk.sd = srvSnapSd k.γd γf⌝ ∗ monoNatAuthOwn γf 1 f ∗ ⌜f ≤ idx Dl ∧ f ≤ idx Dn⌝`;
  - T10's `ciFloorLb γc j` is `srvSnapSd γd γf j := snapSaved γd j ∨ monoNatLbOwn γf j`.
  - B4-R point 4 (`origin/b4r-r4/2026-12-05`, `CrashImageK.lean`, `KBStep.lean`) pins the payload at the opening data
    `D0`: in `srvKBWF … D0 Dl Dn` both counters are bounded by `idx D0`, and every data it names has index at least
    `idx D0`. The certificate is `srvICF γ ρo D0 S := □ bkImgAny γ ρo S ∗ ⌜idx D0 ≤ idx S⌝`, and
    `srvKBWF_step : ⊢ kbStepI (srvKBWF … D0) (srvICF … D0)` is proved.
  - What is left for `hR` is exactly `kbIcLaw γ P W Pk (srvICF … D0)` at the bootstrap backend's
    `W = mvccW gx`, `Pk = batchLockInv γA (metaTMR …)`.
- **The apply protocol's image row exists but is off.** `consInv γ Rw` (`InvApply.lean:452`) keeps `□ Rw.IR s.eff s.p`.
  The server's row `srvImgRowT`/`srvImgRowM on` (`ImgRow.lean:121`, `KVModelM.lean:239`) has no user, and the server
  runs at `Rw := TRow.triv`: `isServerCI` defaults to it, and `getTxPostLockInsideApplyHook` and `EtcdServer.apply`
  pass it explicitly. Turning the row on is T10 step 3 (A), which stopped on a `Spec/` change: the boot specs must
  carry the row (session 1 of step 3, above).
- **mvcc's laws.** fd2397cc's laws are on `lean` (`Spec/…/storage/mvcc/EtcdBackend.lean:366-405`, proved in
  `Api/SnapLaws.lean`): `mvccRegd`, `mvccStLb`, `mvccRegd_open.law` (with an update, takes `isMvcc`),
  `mvccImage_commit.law` (no update, gives `∃ L c u, □ mvccImage S L c u ∗ mvccStLb bk L c`, where `mvccStLb` is a
  *lower bound*), `mvccStLb_prefix.law`, and `mvccImage_commitSt.law` (with an update, at the client's
  `mvccState γ σ`, `σ.pending = none`, gives `□ mvccImage S σ.log σ.crev u`). Nothing outside mvcc uses them yet.

### 1. Survey: where `batchLockInv` is closed, and every unlock

`batchLockInv γ TM := ∃ mm, ghostVar γ.mt ½ mm.1 ∗ TM mm ∗ token γ.pend ∗ applyRegdF γ ∗ (⌜mm.2 = γ.m0.2⌝ ∨ wrDone γ)`
(`InvApply.lean:586`). The server's `TM` is `metaTMR cl π γB P` (`CindexBackend.lean:343`): the hook keys of some `S`,
`metaIs S mm`, the committed pair, and the raft-term rows.

**Who closes it.** Only the server's own proofs:
- the backend's creation: `boot_create` (`SnapApplyOpen.lean:109`) and `ci_announce` (`InvApply.lean:1611`);
- the commit hook at **every** commit: `ci_hook_backend_run` (`CindexBackend.lean:878`, closes it at
  `metaAfterSave mm k`) and, in the snapshot window, `ci_hook_freeze_run` (`:1099`);
- the end of an entry's writes, inside the client's wand `(Q ={⊤}=∗ Pk ∗ Post)`:
  - `applyEntryNormal` closes it after `writes_done`, `EtcdServer__applyEntryNormal.lean:337`, `:1263`;
  - `EtcdServer.apply` closes it in `applyConfChange`'s wand, `EtcdServer__apply.lean:863`, `:1901`;
  - the skip branches use `skip_done` + `wp_ci_advance`, `:883`, `:1921`.

**Who unlocks.** Every `Unlock` takes `W ∗ Pk` as values (`batchTxBuffered.Unlock.spec`: `… ∗ W ∗ Pk ∗ Q` or the
window's `Pk ∗ (bView … -∗ W ∗ Q)`), and `Pk` is generic in every unlocker:

| unlock site | unlocker | `Pk` at the unlock | data changed since `Pk` was closed? |
|---|---|---|---|
| a KV write of an entry (`storeTxnWrite.End`, `watchableStoreTxnWrite.End`) | mvcc | the server's wand closed it **before** `End` (`End`'s pre takes `hookP γ P ∗ P`; the history bump `currentRev++` comes after) | **yes**: `End`'s bump and puts |
| lease `Grant`/`Revoke`/`Renew` inside apply (`csContractA`) | lease | the server's wand (`writes_done`) | yes: the lease bucket (and `Revoke`'s KV deletes through `End`) |
| auth writes (`commitRevision`, `authBatchTx.Unlock`) | auth | the server's wand | yes: the auth bucket |
| `applyConfChange`'s `AddMember`/`RemoveMember` | membership | the server's wand (`EtcdServer__apply.lean:863`) | yes: the members bucket |
| the compactor (`scheduleCompaction`, `LockOutsideApply`, `store__scheduleCompaction.lean:730`, `:833`) | mvcc | **passed through unchanged** | **yes**: Key-bucket deletions, `finishedCompactRev` |
| `NewStore`/`Restore` (`restore`'s writes) | mvcc | passed through | yes (a new backend: a fresh row at `ci_announce`/`boot_create`) |
| `backend.ForceCommit`/`Commit`, the timer commit | backend | taken by `Lock`, returned unchanged | no (the commit's own hook writes the meta keys, and the hook closes `Pk`) |
| the deferred `SetConsistentIndex` (`ci_advance_au`) | none (no lock) | none | none (the stored index moves only at a commit's hook) |

### 2. Finding: route (A) as decided cannot be carried out

Route (A) (#50 7436498119, 7436706156): "the law runs at each `Unlock`, by the unlocker, who holds `mvccW` and the
new data's observation; the row records `□ mvccImage S L c u` with `A`; at the free point `kbIcLaw` only reads the
row." This fails in three ways:

1. **The server is never the unlocker.** The unlockers are generic in `Pk`: mvcc, lease, auth, membership, the
   backend. The server re-establishes `batchLockInv` only in its own wand (§1). There it holds `hookDone`,
   `applyThread`, `ciApplying` and the like (`EtcdServer__applyEntryNormal.lean:318-343`), but neither `mvccW` (the
   unlocker has it) nor `mvccState` (it sits in `kvStoreInv`, `KVStoreApi.lean:125`). So neither mvcc law can run
   where the row is written.
2. **The data moves after the row is written.**
   - `End`'s history bump comes after the server's wand closed `Pk`. A row written there would describe the history
     before the bump, while `End`'s `Unlock` window commit (`obsInW`) is at the bumped data.
   - The compactor's unlocks change the Key bucket and `finishedCompactRev` while `Pk` passes through untouched.
   - So "the data does not move while the lock is free" (7436706156 point 2) holds, but the data does move between
     the last write of the row and the next free point.
3. **No update-free law gives the exact history at a free point.** At a commit point, `obsIn`/`obsInW` gives
   `kbIcLaw` exactly `W`, `Pk`, the readers' quarter and the halves. `mvccImage_commit.law` turns these into an image
   of the writer's history `L` with `mvccStLb bk L c`, but `mvccStLb` is only a lower bound and
   `mvccStLb_prefix.law` gives only `L <+: L' ∨ L' <+: L`.
   - `bkImg` needs `L = kvModel A` and `c = crevOf A` for the committed prefix `A` that reaches the stored index.
   - The facts that make this exact are all inside invariants or the apply thread's own resources: the client's
     `mvccState` in `kvStoreInv`, the protocol's `(eff, p)` in `consInv`, and the apply thread's `wSt` half.
   - A law without an update (K-17) cannot open invariants. And nothing exact can live in `Pk`, because during a
     write `Pk` travels inside mvcc's opaque hook resource `Q`, which mvcc's `End` cannot read.

(The parts of the image on the raft side (`srvRLogLb A`, `i = ai0 + |A|`, `imageRestAt`, `bkTermRow`, `confAt`,
`confRowW`) have the same problem in a milder form. They are the server's own facts, kept in `consInv`'s row at
`(eff, p)`, and the stored index `m ∈ [eff, p]` comes from `Pk`'s mirror `γ.mt`. A law without an update still cannot
read `consInv`, unless every commit hook copies the row into `Pk`, which the hook can do, since it opens `consInv`
(`commit_save_au`).)

### 3. The route proposed instead: (B′), a certificate law with a witness-preserving update

Now that (1) has landed, (B) (rejected in 7436483333 because it "still needs (1)") is the smaller change. It needs
**K-16's option B**: a client law with an update, whose inputs come back with the *same* witnesses. K-16 rejected the
naive `obsIn S ==∗ obsIn S ∗ □ IC S` only because the existential `X` (and `L`) could come back changed.

**B1. The backend's certificate law, restated** (`InvBackend.lean`; shared: backend API; K-17's decider etcd-grove-03).
`obsIn`/`obsInW` take their witnesses as parameters, and the law may open invariants:
```lean
def obsInX (γ : BNames) (P : BParams) (W Pk : IProp GF) (S : Data) (X : VData) : IProp GF :=
  iprop(W ∗ Pk ∗ viewAtD γ P (sData P S) X ∗ dlsOwn γ X ∗
    hkOwn γ (hkData P S) ∗ rbOwn γ (rbData P S) ∗ fkdOwn γ (fkVals S))
-- obsInWX likewise, with (st, Qw, k, La, Lb, L') as parameters
def kbIcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (IC : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ S X, obsInX γ P W Pk S X -∗ |={⊤ ∖ ↑cmtN ∖ ↑(bbolt.crashN γ.db.ns)}=> obsInX γ P W Pk S X ∗ □ IC S) ∗
  iprop(□ ∀ S w, obsInWX γ P W Pk S w -∗ |={…}=> obsInWX γ P W Pk S w ∗ □ IC S)
```
- `certK`'s left disjunct becomes `⌜F ⊣⊢ obsInX … S X ∗ R⌝ ∨ …` (the frame splits at its own witnesses).
- `certK_get` becomes an update with the same mask.
- The producers are `batchTxBuffered.unsafeCommit`'s `hFo` (`obsIn_of_lock`, the window's `obsIn_win`) and
  `CommitK.cmtK_commitAU`, which applies the update inside bbolt's commit accessor. That is the mask above; K-6's
  survey has the openers' masks.
- No mvcc or server statement changes in B1.

**B2. The server's exact link** (server internal, plus one law text). `kvStoreInv` (`KVStoreApi.lean:125`) already
holds `kvNx γr on σ.log`: the log is the KV model of *some* committed raft prefix. It becomes exact against the
protocol's index:
- `kvStoreInv`'s witness is named, `∃ A, srvRLogLb A ∗ ⌜σ.log = kvModel A⌝ ∗ ghostVar γs.ix ½ (ai0 + |A|)`, and
  `consInv`'s row holds the other half with `⌜eff ≤ ix ≤ p⌝`. Since `srvImgRowM` is constant on `[eff, p]`, the
  stored `m`'s prefix has `A`'s KV model.
- The half moves at the history bump: `kvAus.law`'s `auEnd` builder (`KVStoreApi.lean:164`; centralized, the
  applier reaches it through `apply.envAus E`) takes the index of the entry being applied. Its witness becomes
  `kvNxAt γr on i log`, so the bump sets `ix := i`.
- `writes_done`/`skip_done`/`ci_advance` keep `ix ∈ [eff, p]`; `ci_swap_auR` (the snapshot's install) resets it with
  `auRestore`.
- At a commit point there is no transaction open, so the client's `σ.pending = none`: `obsIn`'s `W` is free mvcc's
  writer, and `mvccImage_commitSt.law`'s premise holds.

**B3. The batch lock's image row** (`InvApply.lean`, internal; ledger entry, no OK needed). It is only
*registration and the floor*, all persistent and independent of the data, so the unlockers that pass `Pk` through
keep it unchanged. **The row's text:**
```lean
def batchLockInv (γ : ApplyNames) (TM : MetaCI → IProp GF) (Ir : MetaCI → IProp GF) : IProp GF :=
  iprop(∃ mm : MetaCI, ghostVar γ.mt ½ mm.1 ∗ TM mm ∗ token γ.pend ∗ applyRegdF γ ∗
    (⌜mm.2 = γ.m0.2⌝ ∨ wrDone γ) ∗ □ Ir mm)
-- the server's row (crash instance; `Ir := fun _ => True` elsewhere, as TRow.triv):
def srvImgIr (γA : ApplyNames) (Rw : TRow GF) (bk : KBReal) (kvs : SrvKVS) (D0 : Data) (mm : MetaCI) : IProp GF :=
  iprop(inv applyN (consInv γA Rw) ∗
    (srvBootWin γA mm ∨                                        -- before NewStore: R1-c1's boot window
      (mvcc.api.mvccRegd bk ∗ kvStoreInv kvs.kv kvs.γ kvs.γr kvs.on kvs.γs ∗ mvccBackendShareInv kvs bk)) ∗
    ⌜uint.nat (metaIdxOf D0) ≤ uint.nat mm.1⌝)              -- the floor (3a)
```
(`mvccBackendShareInv` stands for wherever the share `mvccBackend γ q (etcdStorage bk) Pk` that
`mvccImage_commitSt.law` needs is kept. To find in step 0. If the server owns it only in the apply thread, an
invariant must lend a fraction.)

**Each unlock site under (B′).** Nothing is re-established at an `Unlock`; the certificate law reads the invariants
at the commit point:

| site | what keeps the row |
|---|---|
| `boot_create`, `ci_announce` (creation) | the row allocated: `srvBootWin` (boot) or the restore's registration; the floor at `D0` (`mm = m0`, `metaIdxOf D0 = m0.1` by `metaIs`) |
| the first holder after `NewStore`/`Restore` | `mvccRegd_open.law` (with `isMvcc`, the share, `W`): `srvBootWin` replaced by the registration, at the server's first commit hook after `NewStore` (`ci_hook_backend_run`, which already has `Pk`) |
| every commit hook (`ci_hook_backend_run`, `ci_hook_freeze_run`) | the floor: `metaAfterSave mm k` with `k ≥ mm.1` (the stored index never decreases; `consInv`'s `k` monotone: to check, step 0) |
| `writes_done` (`applyEntryNormal` ×2, `apply`'s conf change ×2) | `consInv`'s row `srvImgRowM` at `(k, k)` (`srvImgRow_at`) and `ix ≤ p` |
| `skip_done` (`applyEntryNormal` ×4, `apply` ×2) | `srvImgRow_skip`, from the skip paths' model fact (ledger 2026-11-26, decided) |
| `ci_advance_au` (deferred `SetConsistentIndex`) | `eff` unchanged, `p` moves only with a skip fact |
| `ci_swap_auR` (`applySnapshot`) | the row at the snapshot's index (`SnapApplyOpen.lean:206`, already generic in `Rw`), `ix` by `auRestore` |
| mvcc `End`, lease, auth, membership, the compactor, `ForceCommit`/`Commit`/timer | nothing: `Pk` is passed through, and the row is persistent and independent of the data |
| mvcc's history bump in `End` | `kvAus.law`'s `auEnd` moves `γs.ix` (B2) |

**The law, `kbIcLaw_srvICF`** (new file beside `KBStep.lean`):
- open `consInv` and `kvStoreInv`;
- the stored `m` from `Pk`'s mirror (`ghostVar γ.mt` agreement), with `m ∈ [eff, p]` from `commitOk`;
- `consInv`'s row gives `A_p` (`srvRLogLb`, models constant on `[eff, p]`), and `kvStoreInv` gives `σ.log = kvModel A_ix`;
- `mvccImage_commitSt.law` gives `□ mvccImage S σ.log σ.crev u`;
- `imageRestAt` from `rbOwn`/`hkOwn` at `S` against `restModel` (the tracked buckets);
- `bkTermRow` from `metaTMR`'s term rows, and `confRowW` (T10's weakened row);
- the floor from `Ir`.

The boot window: R1-c1's `imageRestAt_putRT` facts give the image while `srvBootWin` holds (before `NewStore`, the
KV is empty and `kvModel [] = [[],[]]`).

### 4. The floor (3)

- **(3a) the fixed floor**, which `hR` needs: `⌜idx D0 ≤ mm.1⌝` in the row (B3). It is kept by the hook's
  `metaAfterSave`, because the stored index never decreases. The source is cindex: the hook stores `ciEff k`, and
  `k` moves only forward (`hook_set_au` `k := m.index`, `ci_advance`, the swap at a larger snapshot index). To
  confirm on `consInv`'s steps in step 0. The certificate law then gives `srvICF`'s `⌜idx D0 ≤ idx S⌝` from
  `metaIs S mm`.
- **(3b) the moving floor and `SaveSnap`'s deposit** (K-4's producer obligation (3): the own snapshot `SaveSnap(j)`
  deposits `monoNatLbOwn γf j` into the WAL hook `srvSnapSd`). This is **not** provable over B4-R's `srvKBWF`: there
  the floor is bounded by `idx D0` for the backend's whole life, so after the first own snapshot above the opening
  index nothing can raise it. Raising the floor needs three things:
  - **(i) the resync.** After a commit returns, the record falls back to the previous data (`dbCrashKeep_putStep`), so
    after `ForceCommit` at `j` the fallback `Dl` may still be below `j`. The resync `kbSync` (`dbCrashKeep_dbHalf` +
    `dbCrashKeep_new` at the commit's fresh `begin`; derived, no axiom) needs a mode law
    `kbSyncI KB Out := □ ∀ Dl Dn, KB Dl Dn ==∗ KB Dn Dn ∗ □ Out Dn` and a `ForceCommit` post carrying `□ Out D`.
  - **(ii) a monotone step.** The step must keep `f ≤ idx S` for a floor that has moved, which a fixed `IC` cannot
    say. Either `IC` becomes relational (`IC Dn S` with `⌜idx Dn ≤ idx S⌝`, derived in the law from a stored-index
    `monoNat` authority in `Pk` and its lower bound in `KB`), or, under (B′), from `consInv`'s monotone `k` read at
    the commit point.
  - **(iii) the deposit at the own snapshot.** `EtcdServer__snapshot.lean:437-440` discharges `γn.walK.sd` today by
    its trivial value (`InvRaftNode.lean:2523`, "trivial until T6").

  (3b) is not needed for `hR` or `hF0e`, which use `srvKBWF`/`srvICF` at a fixed `D0`. It is needed when `νk.sd`
  becomes `srvSnapSd` (K-4 item 1). **Proposed: a stage of its own**, after (2)+(3a). Under (B′), (ii) costs little,
  because the law can open the stored index's authority.

### 5. How `hR` and `hF0e` get discharged

- **`hR`.** B4-R's wiring takes `kbIcLaw γ P (W γ) (Pk γ) (srvICF … D0)` at the bootstrap backend's names (`kbIcM`,
  supplied by the opener's fresh-names update, `NewAlloc.lean:559`). `kbIcLaw_srvICF` proves it there, over the row
  allocated at `boot_create`/`ci_announce`. The hypothesis then leaves B4-R's wiring, and theorem A's signature
  loses nothing (`hR` stays B4-R's law, now with one fewer open premise).
- **`hF0e`.** `memberFirstCrashF0e.law` is blocked first on the crash-aware first `NewServer` (S25; its docstring:
  `bkImgAny_not_fresh`, since a first start's data is not an image until the constructors commit). This stage gives
  its backend half: the same `kbIcLaw_srvICF` at the first start's backend, with the boot-window disjunct
  `srvBootWin` covering the commits before `NewStore`. That disjunct is where `bkImgAny_not_fresh` bites, so the
  first start's payload needs a boot-window case, which is S25's design. `hF0e` is discharged when S25 lands on top.

### 6. Statements that change

| statement | where | kind | OK needed | axioms reach it? |
|---|---|---|---|---|
| `kbIcLaw`, `certK`, `certK_get`, `obsIn`/`obsInW` → `obsInX`/`obsInWX` (B1; reverses K-17 to K-16's option B) | `storage/backend/InvBackend.lean` | backend API, decided by etcd-grove-03 | **yes** (ledger + etcd-grove-03) | **yes, possibly**: `isBackend` unfolds to `cmtInvM` → `cmtInvKc` → `kbIcLaw`, and axioms state `isBackend` (`storage.OpenBackend`'s crash variant packet, `NewServer_dist`; G1's trust listing) |
| `kvAus.law`'s `auEnd` builder takes the entry index; `kvNx` → `kvNxAt` in it | `etcdserver/KVStoreApi.lean` (an API module) | law text | **yes** (ledger) | to scan (`kvStoreInv` in `NewServer`'s dist axioms?) |
| `kvStoreInv` gains the named witness and `γs.ix` | `etcdserver/KVStoreApi.lean` | definition | yes (with the above) | to scan |
| `consInv` row on: `isServerCI`/`isServerM` at `srvImgRowM on`; the boot specs carry `consInv γA (srvImgRowM …)` (T10 step 3 (A)'s stop) | `Spec/…/etcdserver/bootstrapBackend*.lean`, `InvServer.lean`, `AppliedOn.lean` | spec | **yes** (ledger; T10 step 3 (A) was approved internally, the `Spec/` part is new) | to scan (`isServerM` in the dist axioms) |
| `batchLockInv` gains `□ Ir mm` | `etcdserver/InvApply.lean` | internal definition | ledger only | to scan (`batchLockInv` appears in `Spec/…/applyAll`, `applySnapshot`, `recoverSnapshot`, `backend__Snapshot`) |
| (3b) only: `BMode.crash` gains `Out`/`kbSyncI`; `ForceCommit.spec` post; relational `IC` | backend | backend API | yes, at (3b)'s stage | yes (as B1) |
| theorem A / `memberFirstCrashR.law` / `memberFirstCrashF0e.law` | `dist/crash/` | unchanged text | none | none |

**Reach rule.** A fresh `etc/tcb-report.py` scan is needed, so a **VM full build** is needed before landing (and
before the ledger OK, if etcd-grove-03 wants the answer first). The collection has `roots .`, `axioms ^$`, and
`nomention kbIcLaw certK obsInX obsInWX kvStoreInv kvAus batchLockInv consInv srvImgRowM isServerM`. If an axiom
mentions `isBackend` (expected), B1 changes that axiom's meaning: an `axiom`-skill re-review of the crash
`OpenBackend` packet, listed for coordinator-E as G1's (β) listing was.

### 7. The riskiest step, and the size estimate per step

**Riskiest: B2, the exact link**, `kvStoreInv`'s witness at `consInv`'s index, moved by the history bump through
`kvAus.law`'s `auEnd`. It is the only place where the applier's knowledge of the entry's model step (today
`kvNx (commitLog log pend)`, an anonymous committed prefix) must name the entry's index. If `apply.envAus E` is
built per server rather than per entry, every applier proof that calls `auEnd` (Put, DeleteRange, Txn, LeaseRevoke's
deletes, Compact) passes the index. Step 0 sizes that first.

Second risk: B1's mask. The certificate's update runs inside bbolt's commit accessor (K-6), so it must open
`applyN`, `kvsN` and `mvccN` there.

| step | what | lines |
|---|---|---|
| 0 | read-only checks: `apply.envAus E` per entry or per server; where the `mvccBackend` share lives; `consInv`'s `k` monotone; B1's masks at `cmtK_commitAU`; the reach scan's baseline from the last full build | 0 |
| 1 | B1, the backend: `obsInX`/`obsInWX`, `kbIcLaw`/`certK`/`certK_get` with an update, the producers (`unsafeCommit`, `CommitK`, `NewAlloc`'s `kbIcM`), `bootstrapBackend`/`newBackend` | 250-450 |
| 2 | `consInv`'s row on at the server (`srvImgRowM`), the boot specs' `Spec/` change, `writes_done`/`skip_done`/`advance`/`swap`/`alloc` at the row, the skip paths' facts | 350-600 |
| 3 | B2, the exact link: `kvStoreInv`'s witness and `γs.ix`, `kvAus.law` restated and re-proved, its callers | 300-700 |
| 4 | B3, the row: `batchLockInv`'s `Ir`, creation, `mvccRegd_open` at the first hook after `NewStore`/`Restore`, the floor at the hooks | 150-300 |
| 5 | `kbIcLaw_srvICF` (the law at the crash instance, with R1-c1's boot window) | 200-400 |
| 6 | B4-R's wiring of `hR`; `hF0e`'s backend half handed to S25 | 50-150 |
| 7 | the VM full build, `tcb-report --check`, the reach scan, `tier-check` | 0 |
| | **total (2)+(3a)** | **1300-2600** |
| (3b) | its own stage: resync, `ForceCommit`'s post, the monotone step, the own snapshot's deposit, `νk.sd := srvSnapSd` (K-4 items 1-3) | 500-900 |

The total is above coordinator-E's 1000-1600 because of B2 and the `consInv` row's `Spec/` change, both of which
route (A) had assumed away.

**Asked of the coordinator / etcd-grove-03 before any Lean:**
1. Route (B′) in place of (A): K-17 relaxed to K-16's option B. Or another way to identify the writer's history at
   a commit point with no update.
2. The (3a)/(3b) split, with (3b) as its own stage.

### 8. Step 0 results (2026-12-05, read-only; same session)

Asked by coordinator-E (#50 7438715715) before any Lean. Paths below are under
`Proof/go_etcd_io/etcd/server/v3/` unless they start with `Spec/` or `Code/`.

**Check 1: `apply.envAus E` is built per server; B2 can bypass the applier proofs.**
- The environment `E` is built once, in the server's construction (`etcdserver/NewServerR.lean:1821`, `Nx := srvApi.kvNx ρ.rd false`,
  `Wt := srvApi.winTok γwt`, `stq := ¼`). The server derives `envAus E` from the store invariant and the window tie
  (`etcdserver/WinTieApply.lean:57`, `envAus_tie : kvStoreInvG E.kv E.γ E.Nx E.Cp E.γs ∗ winTieRes E Fr ⊢ apply.envAus E`).
- Per entry, the server already re-instantiates `E` as `{ E with win := wn }`
  (`etcdserver/EtcdServer__applyEntryNormal.lean:638`, `:654`, `:724-784`, `:1451-1499`). The appliers are generic in
  `E`, including `E.Wt` and `E.win`.
- `kvAus.law` (`etcdserver/KVStoreApi.lean:164`) quantifies `log c pend` inside the builder. So the history-bump
  builder is per call, and only its witness `kvNx` is anonymous.
- The witness the appliers pass to `auEnd` is `E.Nx (commitLog log pend)`. It comes from the per-request certificate
  `certPreT` (`apply/Chain.lean:1715`; for example `apply/applierV3backend__Put.lean:80-96`), or, for an empty
  commit, from the writer's facts `□ E.Nx log`.
- **Callers of the end builder.** The applier proofs that call it are `applierV3backend__Put.lean` (275 lines),
  `__DeleteRange.lean` (171), `__Txn.lean` (243), `__LeaseRevoke.lean` (350) and `apply/KVBuild.lean` (151): 1190
  lines in all. `__Compaction.lean`/`CompactArm.lean` use `auCompact`, not `auEnd`.
- **On the server side:** the definition `apply/Chain.lean:957` (`envAus`), the server's end builder
  `etcdserver/WinTie.lean:489-513` (`au_end_tie`, 1004 lines in the file), `etcdserver/KVStoreCore.lean` (925) and
  `KVStoreApi.lean`/`KVStoreLaws.lean`.
- **Do not make `E.Nx` index-specific.** `E.Nx` is also the store invariant's witness (`kvStoreInvG … E.Nx …`) and the
  writer's facts' `□ E.Nx log` at the current log, so a per-entry `Nx := kvNxAt i` breaks both.
- **The cheap route: the window tie.** The server's end builder `au_end_tie` already opens a second invariant beside
  the store's (`winTieInv`) and consumes and returns the per-entry window token `winTok γt w`. B2's `γs.ix` half and
  the entry's index can be carried by that tie and token. The index is server-internal, set per entry like `win`.
- **Count under that route:** the five applier proofs change by 0 lines (they are generic in `E.Wt`/`E.win`). The
  change is in `WinTie.lean`/`WinTieApply.lean`, `KVStoreCore.lean` and the per-entry instantiation in
  `applyEntryNormal`.
- **Under a new builder parameter instead**, all five applier files (1190 lines) change, each lightly (one more
  argument at the `HauE` call).

**Check 2: the `mvccBackend` share. Blocker: `mvccImage_commitSt.law` cannot run at the commit point.**
- **Where the share lives.** Only the apply thread holds it, always whole (`q = 1`), in `kvBk`
  (`apply/Chain.lean:980`: `∃ B, mvccBackend E.γ 1 B (E.Pk B) ∗ …`), part of `kvOwn` (`:1005`).
  - It is produced by `NewStore`'s post (`etcdserver/Results.lean:982`), packed at `NewServerR.lean:2812`, and moved to
    the new backend at a restore (`SnapApplyDefs.lean:294`).
  - It is lent whole to mvcc for every write (`apply/WriteLemmas.lean:37`, `:208`, …), including the write transaction
    whose `End` → `Unlock` may commit.
- **No invariant holds a fraction.** `kvStoreInv`/`kvStoreInvG` (`KVStoreApi.lean:125`, `KVStoreCore.lean:103`),
  `srvKVInvs` (`InvApplier.lean:448`), `bemuP` (`InvApplyAll.lean:93`) and `applyThread` (`InvApply.lean:485`) have none.
- **None can be moved into one.** `mvccBackend`'s docstring (`Spec/…/storage/mvcc/Api.lean:370-380`) says "the whole
  share excludes every step that changes the history", and the writes take it whole.
- **The law's mask is ⊤.** `mvccImage_commitSt.law` (`Spec/…/storage/mvcc/EtcdBackend.lean:395-405`) is
  `={⊤}=∗`, and its proof opens `writerN` at `E := ⊤` (`storage/mvcc/Api/SnapLaws.lean`, `mvccImage_commitSt.law_holds`).
  It uses the share to pin the store's current names and to exclude the frozen and restoring writer (`shareTok_excl`).
- **So `kbIcLaw_srvICF` cannot apply it inside the commit accessor**, for two reasons:
  - the mask there is `⊤ ∖ ↑γ.db.ns ∖ ↑cmtN` (check 4);
  - at an `End`'s `Unlock` commit, the share is inside mvcc's `End`.
- `mvccRegd` is not obtained anywhere in `etcdserver/` today. `mvccImage_commit.law` needs no share and no update,
  but it gives only the lower bound `mvccStLb`, which is §2's finding 3.
- **What it takes: an mvcc law change** (fd2397cc's laws; ledger first). A variant `mvccImage_commitW.law`:
  - at any mask `E ⊇ ↑mvccN`;
  - with the share replaced by a persistent registration that names the store (`□ mvccRegdAt γ bk`, minted by
    `mvccRegd_open`);
  - giving `⌜σ.pending = none⌝` itself, from the lock's resource `mvccW`. The proof of `_commitSt` already excludes
    the open writer "by the writer's key, the lock's resource's".
- **Open question for fd2397cc: can `mvccW` exclude the frozen and restoring writer, as the share does?** If `Restore`'s
  own commits run with the writer frozen, the variant is false there. The server's row then needs a restore-window arm
  (like `srvBootWin`), at `ci_swap_auR`'s backend.

**Check 3: `consInv`'s `k` is monotone in effect, with no fragment. The floor (3a) does not need one.**
- **No lower-bound fragment exists.** `ciIdx γ k := ghostVar γ.idx ½ k` (`etcdserver/InvCindex.lean:136`) and `γ.st`
  is a `ghostVar` (`InvApply.lean:276`).
- **Every step keeps `ciEff k` non-decreasing.** Every close goes through `consInv_close` (`InvApply.lean:549`), whose
  premise is `hle : ciEff γ s.k ≤ ciEff γ s'.k` (its 12 uses, `:688-1484`). The swap `ci_swap_auG` (`:1712`) takes
  `hle : ciEff γ s.k ≤ π'.m0.1`, and `ci_reset_au` (`:922`, boot window only) keeps `ciEff = m0.1`. So a
  `monoNatAuthOwn` of `ciEff k` in `consInv` is derivable: about 40-80 lines, updated at each close from the `hle`
  already there.
- **(3a) needs none of it.**
  - `consInvAt` holds `⌜uint.Z γ.m0.1 ≤ uint.Z mi⌝` and the invariant's half `ghostVar γ.mt ½ mi` (`InvApply.lean:276-280`).
  - `retiredInv` holds `⌜π.m0.1 ≤ mr⌝` for a retired backend (`:309-311`).
  - `batchLockInv` holds the other half `ghostVar γ.mt ½ mm.1` (`:586`).
  - So a law that opens `consInv` (B′ does) gets `γ.m0.1 ≤ mm.1` by agreement, for the current or a retired backend.
    With `metaIdxOf D0 = γ.m0.1` at the opening (`metaIs`), that is `srvICF`'s floor.
- **B3's row loses its floor conjunct.** It becomes `□ Ir mm := inv applyN (consInv γA Rw) ∗ (srvBootWin γA mm ∨
  (□ mvccRegdAt … ∗ kvStoreInv …))`, without the share (check 2).
- The monotone fragment is needed only for (3b)'s relational step.

**Check 4: B1's masks allow opening `consInv` and `kvStoreInv`. mvcc's law is the obstacle.**
- **The commit accessor's mask.** `cmtK_commitAU` (`storage/backend/CommitK.lean:40`) is an AU
  `@ ⊤ ∖ ↑γ.db.ns, ∅`. It opens the commit invariant at `cmtN` (`:57`) and applies `certK_get` at `:114`, after closing
  the `∅` mask (`imod Hcl`). So the update runs at `⊤ ∖ ↑γ.db.ns ∖ ↑cmtN`. The same holds at the stopping commit
  `cmtK_stopAU` (`:198`, `certK_get` at `:269`).
- **bbolt's crash namespace is inside `db.ns`.** `bbolt.crashN N = N .@ "crash"` (`Spec/go_etcd_io/bbolt/Api.lean:127`),
  so the note's `⊤ ∖ ↑cmtN ∖ ↑(crashN γ.db.ns)` is contained in that mask.
- **Disjoint namespaces.** The rest are:
  - `cmtN = nroot.@"backend".@"cmt"` (`storage/backend/InvBackend.lean:195`, `:1686`);
  - `dbNs p = nroot.@"etcdBackendDb".@p` (`storage/backend/InvBbolt.lean:224`);
  - `applyN = nroot.@"apply"` (`InvApply.lean:82`);
  - `kvsN = nroot.@"server_kv_store"` (`KVStoreCore.lean:52`);
  - `mvccN = nroot.@"mvcc"` (`Spec/…/storage/mvcc/ApiState.lean:227`);
  - `ciN = nroot.@"cindex"` (`InvCindex.lean:118`).

  So `applyN`, `kvsN`, `ciN` and `mvccN` are all available there.
- **No server invariant is open across the commit.** The commit hook, which opens `applyN`/`ciN` through
  `commit_save_au`, runs before bbolt's commit and has closed them by then: `unsafeCommit` calls `OnPreCommitUnsafe`,
  then `batchTx.commit` (`Code/…/storage/backend.lean:2052-2112`).
- **What does not fit is mvcc's `={⊤}=∗`** (check 2), not the server's invariants.

**A second finding: B2's "`ix ∈ [eff, p]`" does not hold between `writes_done` and the history bump.**
- **The order.** `writes_done` runs in the server's wand, which closes `Pk` before `End` is called (`End`'s pre
  `txnEndPreH` takes `hookP`: `Spec/…/storage/mvcc/metricsTxnWrite__End.lean:37-45`; the wand at
  `EtcdServer__applyEntryNormal.lean:330-343`). It sets `eff = p = k = i` (`InvApply.lean:986-988`). The bump
  `currentRev++` comes later, inside `End`.
- **The gap.** In between, `σ.log` is still the model at `i - 1`, so `ix = i - 1 < eff`.
- **The fix.** Give the link a gap state, `ix ∈ [eff, p] ∨ (ix + 1 = p ∧ σ.pending ≠ none)`: in the gap the transaction
  `auBegin` opened is still pending. The certificate law excludes the gap with `σ.pending = none`, which the law
  variant of check 2 provides.
- **Cost:** about 100-200 more lines in B2. Nothing new is needed beyond that variant.

**Re-estimate.**

| step | before | after step 0 | why |
|---|---|---|---|
| 1 (B1) | 250-450 | 250-450 | masks fit (check 4) |
| 1′ (new) mvcc's `mvccImage_commitW.law` and `mvccRegdAt` | (none) | 150-350 | check 2; fd2397cc's, ledger first; risk: `Restore`'s frozen writer |
| 2 (`consInv` row on, `Spec/` boot specs) | 350-600 | 350-600 | unchanged |
| 3 (B2) | 300-700 | 300-650 | appliers untouched through the window tie (check 1), minus about 100-200; gap state, plus about 100-200 |
| 4 (B3) | 150-300 | 100-250 | floor from `consInv` (check 3); no share in the row |
| 5 (`kbIcLaw_srvICF`) | 200-400 | 200-450 | plus a restore-window arm if 1′ cannot exclude the frozen writer |
| 6 | 50-150 | 50-150 | |
| **total (2)+(3a)** | **1300-2600** | **1400-2900** | |

**The size does not change materially** (about +100 to +300 lines). **The dependency does.** (B′) as written cannot
be built: `mvccImage_commitSt.law` runs at `⊤` and takes a share that only the apply thread holds, so the step
order is now:
1. the mvcc law variant (1′), decided with fd2397cc and ledgered, first;
2. then B1;
3. then the rest.

**An alternative step 0 suggests (not simpler, recorded for the decision).** Keep the certificate law update-free
(K-17 stands) and instead make `mvccImage_commit.law`'s output exact, with a new mvcc law
`mvccStLb bk L c ∗ mvccW bk.gx ∗ … ⊢ ⌜L = the writer's committed history⌝`, tied to `kvStoreInv`'s `σ.log` by an
agreement fragment that mvcc would export (`mvccStLb` against `mvccState`). It still needs `kvStoreInv` and `consInv`
read at the commit point, so it still needs an update, and it saves nothing over 1′. (B′) with 1′ remains the
proposal.

### 9. The mvcc law variant (design; 2026-12-05, read-only, same session)

Asked in #50 7438858101 item 2 (fd2397cc handed it over, 7438873884). Paths under
`Proof/go_etcd_io/etcd/server/v3/storage/mvcc/` unless they start with `Spec/`. **Design only: no Lean changed.**

**Summary.** The variant itself is small, but it does not replace the share. Four findings move the cost to the windows
around it:
- (a) mvcc's writes take any fraction of the share, so step 0's blocker goes;
- (b) the batch-lock witness fails, because the frozen writer really commits;
- (c) the restoring writer really commits too;
- (d) the gap's marker `σ.pending ≠ none` misses half the gap.

A fifth finding is outside mvcc: (e) a retired backend's last commit is not an image.

**(a) A fraction of the share can sit in an invariant.** Step 0 (check 2) said no invariant can hold a fraction. That
was wrong:
- Only `Restore` (`KV.Restore.contract`, `Spec/…/mvcc/Api.lean:651`), `mvccImage_snapshot.law` and `mvccImage_stop.law`
  take `mvccBackend γ 1`.
- `Write`, `End`, `Compact`, `Commit` and the store's own writes take `mvccBackend γ q` at any `q` (`Api.lean:77-80`;
  `Txn.End.contract`, `Api.lean:783-796`).

So the server can keep half the share in `kvStoreInv` and lend the apply thread's half to each write
(`apply/Chain.lean:980`'s `kvBk` moves from `1` to `½`). The share then keeps doing what it does in
`mvccImage_commitSt.law_holds`:
- it pins the backend to the current one (`curAt_pin`);
- it excludes the frozen and restoring writer (`shareTok_excl` against `slotF`/`slotFr`).

The apply thread needs the whole share back in three windows: the merged snapshot's freeze
(`SnapSendBranch.lean`), `applySnapshot`'s `Restore`, and `Cleanup`'s stop. `kvStoreInv`'s half is lent out in those
windows, and only there.

**The variant.** It is `mvccImage_commitSt.law` restated in place: the law has no client yet (B3 is not built), and
`ApiResults` only re-exports it. Three changes:
- it runs at any mask `E ⊇ ↑mvccN`;
- `⌜σ.pending = none⌝` moves from premise to conclusion;
- it also gives the registration `□ mvccRegd bk`.
```lean
abbrev mvccImage_commitE.law : Prop :=
  ∀ (E : CoPset) (kv : GoInterface) (γ : MvccName) (σ : MvccState) (q : Qp) (bk : KBReal)
    (Pk : IProp GF) (S : backend.Data) (X : backend.VData),
  ↑mvccN ⊆ E →
  isMvcc kv γ ∗ mvccState γ σ ∗ mvccBackend γ q (etcdStorage bk) Pk ∗ mvccW bk.gx ∗
    backend.viewAtD bk.γB bk.P (backend.sData bk.P S) X ∗ backend.dlsOwn bk.γB X ∗
    backend.fkdOwn bk.γB (backend.fkVals S) ={E}=∗
  mvccState γ σ ∗ mvccBackend γ q (etcdStorage bk) Pk ∗ mvccW bk.gx ∗
    backend.viewAtD bk.γB bk.P (backend.sData bk.P S) X ∗ backend.dlsOwn bk.γB X ∗
    backend.fkdOwn bk.γB (backend.fkVals S) ∗
    ⌜σ.pending = none⌝ ∗ □ mvccRegd bk ∗ ∃ u : Bool, □ mvccImage S σ.log σ.crev u
```
- **Witness for the exclusions:** the share fraction `q`, as today. No `mvccRegdAt` is needed, and nothing is minted:
  - `□ mvccRegd bk` comes out of the law, as `lateW_regd` already gives it;
  - `mvccRegd_open.law` stays, with no user.
- **The proof** is `mvccImage_commitSt.law_holds` (`Api/SnapLaws.lean:700`) with three changes:
  - `inv_acc (E := E) (N := writerN)` in place of `⊤`;
  - `lateW_regd` at `={E}=∗`, its `storeW_open` at `E ∖ ↑writerN`. `regN` and `writerN` are disjoint children of
    `mvccN`, and no other invariant is opened;
  - the pending fact: the checked-in slot `slotY`'s `pndPart (pndW γ) none` combined with `mvccStateI`'s
    `pndPart ½ σ.pending`.
- **What it excludes:**
  - the frozen and restoring states, by `shareTok_excl`, as today;
  - another backend, by `curAt_pin`;
  - an open writer (the checked-out arm), by the writer's key in `mvccW`'s `writerRes`.
- **Size:** about 40-80 lines (statement, proof, `ApiResults`, `#print axioms`).
- **Masks:**
  - at `cmtK_commitAU`'s `certK_get` the mask is `⊤ ∖ ↑γ.db.ns ∖ ↑cmtN` (§8 check 4);
  - the server's law opens `kvStoreInv` (`kvsN`) and `consInv` (`applyN`), then applies the variant at
    `⊤ ∖ ↑γ.db.ns ∖ ↑cmtN ∖ ↑kvsN ∖ ↑applyN`, which still contains `mvccN`.

**(b) The batch-lock candidate fails: the frozen writer commits, so frozen must be handled, not excluded.**
- `mvccImage_snapshot.law` freezes with the share alone (`writerInv_freezeR`, `Api/SnapFreeze.lean:308`). It does not
  take the batch lock.
- It then calls `backend.Snapshot`, whose first act is `b.batchTx.Commit()`
  (`Spec/…/backend/backend__Snapshot.lean`). That commit's holder is the backend, with `W = mvccW bk.gx`, and the
  writer is frozen throughout.
- `snapObs` (`SnapFreeze.lean:509`) is exactly the freezer's observation of that commit, through the snapshot spec's
  `R`.
- In crash mode the same commit runs `certK_get`, so the server's certificate law must give `IC S` there, while
  `kvStoreInv`'s half of the share is lent to the freezer. No witness held at the commit excludes the frozen state.
- Also, a freeze with a pending registration lends the batch lock's writer's resource to the freezer (`regLent`,
  `regTaken ∗ writerRes`). At that commit `W` is unregistered, and the writer's resource sits in the freezer's `R`
  (`snapObs` is pure, so it cannot be anywhere else).
- **Proposed (F):** the freeze hands the caller a frozen ticket.
  - `mvccImage_snapshot.law`'s update gives the client `mvccFrz γ bk σ` at its commit. The ticket holds:
    - slivers of the frozen writer's pins (`γ.wv`, `absPart`, `rcvW`);
    - its registration `storeRegd`;
    - `⌜p.kb = some bk⌝`.
  - A second update at the thaw takes the ticket back.
  - A companion law `mvccImage_commitF.law : mvccFrz γ bk σ ∗ mvccState γ σ ∗ mvccW bk.gx ∗ obs S X ={E}=∗ … ∗
    ⌜σ.pending = none⌝ ∗ ∃ u, □ mvccImage S σ.log σ.crev u` holds the pins against `writerRes`'s, as in
    `snapObs_writerRes`.
  - The server's update keeps the ticket in `kvStoreInv`'s freeze arm.
  - The lent case is excluded by a new premise `□ mvccRegd bk` of `mvccImage_snapshot.law`. The server gets it from
    `commitE`'s output at any earlier commit (`createMergedSnapshotMessage` calls `s.KV().Commit()` →
    `ForceCommit` before `be.Snapshot()`; still to check: that `ForceCommit`'s crash-mode spec guarantees a commit,
    and hence a run of the law).
- (F) needs no change to the writer invariant's arms (`snapFrozen` gives the slivers). The alternative is to put the
  pins in the frozen arm (F′), which touches every `writerInvBody` opener (28 sites in 6 files).
- **Size of (F):** mvcc 150-300 lines; server 50-120 lines.

**(c) The restoring writer commits too: a restore-window arm is needed, and the new backend's window needs mvcc.**
- In `applySnapshot` (`server.go`), `consistIndex.SetBackend(newbe)` and `lessor.Recover(newbe, …)` come before
  `kv.Restore(newbe)`, and the `oldbe.Close()` goroutine comes after. While `Restore` runs (the restoring arm,
  `slotFr`):
  - the old backend's timer commits go on;
  - the new backend has timer commits, and, if its image records an unfinished compaction (`u`), the resumed
    compaction's own commit (`KV.Restore.contract`'s `storageReq B' Pk' X Y`), which deletes `Key` entries.
- The restorer holds neither batch lock. So no witness at a commit excludes the restoring writer, and `kvStoreInv`'s
  half of the share is lent to `Restore`.
- **The arm** (in `kvStoreInv`, beside the home arm):
  ```lean
  -- home: mvccBackend γ ½ (etcdStorage bk) (Pk bk) ∗ (the B2 link)
  -- restore window (between `Restore`'s call and its return; `bk'` the new backend, `σ'` its restored state):
  restoreWin γ bk bk' σ' :=
    ⌜the old backend `bk` is retired for IC⌝ ∗          -- (e): its commits take IC's retired disjunct
    (□ mvccRestoreImg γ bk' σ')                         -- the new backend's commits: from mvcc (below)
  ```
- **The old backend:** its file has already been renamed over (`RecoverSnapshotBackend` runs before `Restore`), so
  its commits need only (e)'s retired disjunct.
- **The new backend:** its data in the window is the restored image with partial compaction progress. Only mvcc knows
  that, from the restoring state, and there is no law today for a commit in that state.
- **Proposed (R),** the restore counterpart of (F):
  - `KV.Restore.contract`'s update, at its commit, gives the client a restoring ticket for `bk'` at `σ'`;
  - a companion law gives the image of `(σ'.log, σ'.crev)` at a commit on `bk'` while the writer is restoring;
  - this needs the restoring arm, or the restorer, to keep slivers of the new names' `γ.wv`/`rcvW` from the takeover
    on (`RestoreMoves.lean`'s `restore_takeover`).
  - **The catch:** the timer commits on `bk'` before `Restore`'s update fires. Their `Key` bucket is untouched but
    still unknown to the server, whose storage token `mvccStorageFor` is with `Restore`. So the update must fire
    before any change to `bk'`'s `Key` bucket, or `mvccStorageFor` must keep its `Key` view in an invariant from the
    storage's open.
- **Size of (R):** 300-600 lines in mvcc (`RestoreMoves`, `KV.Restore.contract`, one law), plus 80-150 lines in the
  server. **This is the blocker.**
- **The smallest alternative** I see: split on the image's compaction flag `u`.
  - For `u = false`, nothing changes `bk'`'s `Key` bucket during `Restore`. It would suffice for mvcc to export a
    persistent pin of the storage's `Key` view at `(σ'.log, σ'.crev)` that holds until the first write, about
    100-200 lines.
  - For `u = true`, (R) is still needed.

**(d) B2's gap marker is wrong for half the gap.**
- `writes_done` runs in the server's wand, before `End` is called, and sets `eff = p = k = i`.
- `watchableStoreTxnWrite.End` computes the changes, then `notify`s (the contract's first update, `σ.notify pend`:
  pending becomes `some`), then the inner `End` bumps (`currentRev++`, the second update, `commitPending`: pending
  becomes `none`), then `Unlock` commits.
- So from `writes_done` to `notify`, `σ.pending = none` and `ix + 1 = p`. That state is in neither disjunct of §8's
  `ix ∈ [eff, p] ∨ (ix + 1 = p ∧ σ.pending ≠ none)`, so the invariant itself is false there.
- No commit happens in the gap (the writer holds the batch lock). The variant shows this internally: `mvccW`'s writer
  key excludes the checked-out arm. But nothing the server holds says it.
- **Proposed (T), an open-write ticket** `mvccWOpen γ`:
  - a half of a new ghost variable `γ.wo` (checked-in arm `½ false`, checked-out arm `½ true`);
  - `Write`'s post gives the client `½ true`;
  - `End`'s second update (the bump, whose builder `au_end_tie` already opens `kvStoreInv`) takes it back, and
    `End`'s check-in flips it back;
  - the gap disjunct becomes `ix + 1 = p ∗ mvccWOpen γ`, deposited at `writes_done`;
  - a law `mvccWOpen_excl.law : isMvcc kv γ ∗ mvccBackend γ q … ∗ mvccW bk.gx ∗ mvccWOpen γ ={E}=∗ False` (the writer
    key, as in the variant) refutes it at a commit.
- (T) changes `KV.Write`/`Txn.End.contract` (mvcc API; ledger, etcd-grove-03).
- **Size of (T):** mvcc 150-300 lines; server 80-200 lines (`apply/WriteLemmas.lean`, `writes_done`, `au_end_tie`).
- `commitE`'s `σ.pending = none` is still true and still given, but it is not what excludes the gap.

**(e) A retired backend's last commit is not an image (outside mvcc).**
- `retiredInv`'s docstring (`etcdserver/InvApply.lean:295`): "an old backend's batch lock … stores whatever `ci`
  holds". `oldbe.Close()` runs after `Restore`, and its stopping commit stores the current consistent index, at or
  above the snapshot's.
- The old backend's `Key` bucket is the old history's image, at an index below the snapshot's. So `bkImg`'s
  `i = ai0 + |A|` against the stored index fails, and `srvICF … S` is false for that commit.
- The share-based plan (§3) had the same hole, because the share moves to the new backend at the restore.
- **Proposed:** IC gets a retired disjunct, `srvICF γ ρo D0 S ∨ □ bkRetired γb`, for a backend whose file was renamed
  over (`RecoverSnapshotBackend`). Its crash payload must then be dead: `KB` is not read at recovery once the file is
  replaced.
- This is B4-R's and B1's to decide (etcd-grove-03): it changes what theorem A's `hR` asks of a retired bootstrap
  backend.

**Re-estimate of step 1′** (§8: 150-350):

| part | lines | needs |
|---|---|---|
| (V) `mvccImage_commitE.law` in place of `_commitSt` | 40-80 | ledger (mvcc API) |
| server: half the share in `kvStoreInv`, its three windows | 100-200 | internal |
| (F) the freeze ticket and `mvccImage_commitF.law` | 200-420 | ledger (`mvccImage_snapshot.law`) |
| (T) the open-write ticket | 230-500 | ledger (`KV.Write`, `Txn.End.contract`) |
| (R) the restore window | 380-750 (or 100-200 for `u = false` only) | ledger (`KV.Restore.contract`); **blocker** |
| (e) IC's retired disjunct | (B1/B4-R) | decision, etcd-grove-03 |
| **total** | **950-1950** | |

So (B′)'s total grows from 1400-2900 to about 2200-4500.

**Decisions asked (etcd-grove-03, coordinator-E; fd2397cc to review the mvcc texts):**
1. (V) with half the share in `kvStoreInv` in place of a registration witness.
2. (F), (T) and (R) as the windows' mechanism, or another way to give the certificate in the freeze and restore
   windows.
3. (e): IC's retired disjunct, and whether a renamed-over backend's crash payload may be dropped.
4. Whether the size now argues for revisiting (A) with an exact `Pk` mirror written by every unlocker. §2's finding 1
   still rules that out, because the unlockers are generic in `Pk`.

### 10. (2a) part 1: the variant built; (T)'s texts ledgered, stopped on the fallout (2026-12-05, same branch)

(Superseded as START HERE by §13.) Assignment: (2a) part 1, mvcc only (#50 7439256040, coordinator-E's OK of 7439235468).
- **Superseded (later the same day):** the (T) placement below (begin and bump updates) was not adopted.
  coordinator-E (#50 7439694983) ruled the §9 (d) placement: the ticket in mvcc's `Write` triple's post and `End`'s
  pre. The ledger entry is marked "proposed, superseded; not applied"; the restructured texts are on branch
  `mvccopen/2026-12-05`.
- **Done: the variant (V).** `mvccImage_commitE.law` replaces `mvccImage_commitSt.law` in place
  (`Spec/…/mvcc/EtcdBackend.lean`, section `commit`). It is proved by `mvccImage_commitE.law_holds`
  (`storage/mvcc/Api/SnapLaws.lean`) and exported as `mvccApi_mvccImage_commitE_law_holds` (`ApiResults`). Its axioms
  are Lean's three.
  - `lateW_regd` now takes `E` with `↑mvccN ⊆ E`, by `mvccN_writer_reg` (`writerN ⊆ E`, `regN ⊆ E ∖ writerN`).
  - `σ.pending = none` comes from the checked-in slot's `pndPart (pndW γ) none` against `mvccStateI`'s half.
  - The ledger entry is applied.
- **(T) is not implemented; its texts are ledgered as proposed** (the ledger's 2026-12-05 entry "the open-write ticket
  `mvccWOpen`", with exact before and after texts, for fd2397cc's review). The design is refined from §9 (d): the
  ticket comes in `Write`'s begin update (`β`) and goes back in `End`'s bump update (`α`), so txn's specs pass it
  through untouched. The server's begin builder deposits it in `kvStoreInv`, and its end builder takes it back.
- **Why it stopped.** Re-proving the clients needs the ticket stored between two separate builders:
  - the server's `auBegin`/`auEnd` builders (`KVStoreCore.lean`), so `kvStoreInv` needs a new row;
  - mvccfull's builders, so mvccfull's invariant needs one too.

  That is server and example design beyond "mvcc only", and the fallout, counted in the ledger entry, is about 12-15
  client files plus about 18 mvcc files.
- **Next:**
  1. fd2397cc reviews (T)'s texts; coordinator-E decides whether (T)'s client side lands with the (2a) row.
  2. Then implement mvcc's side: `AbsNames.wo`, the token in `writerL`, `writeCb` and the bump callback, and
     `mvccWOpen_excl.law`.
  3. Then the clients, in the order of the ledger's list.
- **Gates at `728145b60d`** (VM): the full build passed (73915 jobs, exit 0); `tier-check`, `bounds-check` and
  `tcb-report --check` passed (309 axioms, 0 sorries, 62 opaques: unchanged).
- **Reach scan** (fresh, all 10196 roots; scratch collection `roots .`, `axioms ^$`, `nomention` of the changed and the
  proposed names):
  - no axiom mentions `mvccImage_commitE.law` or `lateW_regd`, the names that changed;
  - `mvccW` (unchanged) is mentioned by `monitorStorageVersion`, the four `bootstrap.wp_proof*` and
    `NewPeerHandler_dist`/`Serve_dist`;
  - (T)'s targets: `mvccDeleter`, `auBegin` and `auEnd` are mentioned by `EtcdServer.leaseTimeToLive.wp_proof`,
    `EtcdServer.rangeStream.wp_proof`, `etcd_dist.NewPeerHandler_dist.wp_proof` and `etcd_dist.Serve_dist.wp_proof`.
    They come in through the server's invariants in those axioms' preconditions (`InvApplier.lean:970`,
    `InvStart.lean:242`, `InvBuild.lean:327` hold `mvccDeleter rd γ`; `apply/Contracts.lean:380` the lease revoke's
    `auBegin … (auEnd …)`).
  - Polarity of (T) there: pre, inside invariants. The deleter's triple only gets stronger (a ticket more in `β`), and
    `auEnd` asks for more (the ticket in `α`). Under `inv` neither direction is monotone, so (T) needs coordinator-E's
    sign-off for these four axioms;
  - no axiom mentions `KV.Write.contract`, `Txn.End.contract`, `isKV`, `isTxn`, `mvccTxn_leaseDelete.law` or txn's
    vocabulary.

### 13. (2a) part 2, the steady-state row: the texts under #50's decisions (2026-12-05, branch `imgrow3/2026-12-05`; notes only)

**START HERE.** Branch `imgrow3/2026-12-05` off `imgrow/2026-12-05` (`907a40825d`), not off `mvccopen/2026-12-05`:
the open-write ticket (T) is withdrawn. The design is `origin/imgrow2/2026-12-05` @ `52cec4e736` (its §13, written on
top of (T)), ported here without (T). Ledger: "the batch lock's steady-state image row (2a part 2)" (proposed). Paths
under `Proof/go_etcd_io/etcd/server/v3/` unless they start with `Spec/`. No Lean changed.

**The decisions** (#50):
- **Q1 → (O5)** (coordinator-E 7442466358): `Txn.End.contract`'s write arm takes `(|={⊤}=> P ∗ Z)` in place of `P`
  and returns `Z`; mvcc's `End` runs the update after the bump and before `tx.Unlock()`. fd2397cc reviews the text.
- **Q2 → (W-real)** (etcd-grove-03 7442452873): `Unlock` applies the caller's wand `bView γ 1 L' -∗ W ∗ Qw` for real,
  so the commit that follows is a plain `obsIn` commit with `W` in hand. Two checks asked (13.3).
- **D-T:** (T) withdrawn, superseded by (O5), unused by the steady-state row; `mvccopen/2026-12-05` kept as a record.
- **Q3:** internal, ledgered (13.5).
- **Placements approved:** B2's link in `consInv` (an eighth of `γs.st`), B3's row in `metaTMR`, the half share in a
  new invariant.

**Summary of what this section finds.**
- (O5)'s update runs in Go's real order (13.2): after `currentRev++` (`kvstore_txn.go:214`), before `tw.tx.Unlock()`
  (`:216`), so before `batchTxBuffered.Unlock`'s commit (`batch_tx.go:356`).
- (W-real), check 1 holds: no other committer runs while the unlocking writer holds the batch lock (13.3). Check 2
  holds: the `pending = 0` path has no commit and already applies the wand directly.
- **(W-real) at the write-back is unsound when the session has a pending delete** (13.3, new): between
  `readTx.Unlock()` (`batch_tx.go:334`) and the commit's `readTx.Lock()` (`:376`) a new reader sees the deleted
  entry through the old bbolt transaction, so the readers' quarter of the view cannot stand at `relog`. The sound
  placement is one step later, **at the commit point** (`batch_tx.go:291`, under `readTx.Lock()` from `:376`, with the
  readers drained by `readTx.reset()` at `:397`). The texts below are for that placement; it needs etcd-grove-03's
  confirmation. Neither (W1′) nor (W-mvcc) is needed.
- B1's polarity per axiom: 13.7.
- **No placement of B1 keeps `isBackend`'s text** (13.8, coordinator-E's timeboxed try): `cmtInvKc`'s pure `kbIcLaw`
  and mask-free `kbStepI` are in `isBackend`'s mode, and the server's certificate needs invariants. (W-real) at the
  commit point is decided (etcd-grove-03, 7443017096); (O5)'s text is OK (fd2397cc, 7443003056).

**13.1 Why (O5) refutes the gap, without (T).**
- **The gap.** `writes_done` (the server's wand, `EtcdServer__applyEntryNormal.lean:330-343`, `InvApply.lean:986`) sets
  `eff = p = i` while `σ.log` is still at `i - 1`; the bump (`End`'s second update, built by `au_end_tie`,
  `WinTie.lean:497`) extends `σ.log` to `i` later. In Go no commit runs there (the writer holds `batchTx.Mutex` from
  `Write` to `End`'s `Unlock`), but nothing a committer holds says so, and today `writes_done` closes `Pk` at the gap's
  start.
- **(O5).** The server's wand (`writes_done`, the close of `batchLockInv`) is the update `End` runs after the bump.
  Then from the bump to the close, `consInv` is at `pending = true`, `k = i = p + 1` (`flightInv`, `InvApply.lean:196`),
  holding `token γ.pend`. Every committer holds `Pk = batchLockInv`, which holds `token γ.pend` too (`batchLockInv`,
  `InvApply.lean:586`), so the certificate law refutes that state by the token's exclusivity. It works at every commit
  kind, `Pk` being in `obsIn` itself.

**13.2 (O5): the texts and the Go order.**

*`Txn.End.contract`* (`Spec/go_etcd_io/etcd/server/v3/storage/mvcc/Api.lean:782-796`). Only the write arm changes;
`Z` is a new binder.
```lean
-- before
abbrev Txn.End.contract (ty : go.GoType) (v : val) : Prop :=
  ∀ (γ : MvccName) (trace : Loc) (k : MTxn) (q : Qp) (B : MvccStorage) (P Q : IProp GF),
  {{ pkgInit ∗ mvccTxn (interface.mkOk ty v) γ trace k ∗
      match k with
      | .read _ => iprop(True)
      | .write σ₀ pend => iprop(mvccBackend γ q B P ∗ P ∗
          AU <{ ∃∃ (σ : MvccState), mvccState γ σ }> @ ⊤ \ ↑mvccN, ∅
            <{ ⌜σ = σ₀⌝ ∗ mvccState γ (σ.notify pend) ∗ ⧖ (logCh (σ.log ++ [pend])), COMM
                AU <{ ∃∃ (σ' : MvccState), mvccState γ σ' }> @ ⊤ \ ↑mvccN, ∅
                  <{ ⌜σ' = σ₀.notify pend⌝ ∗ mvccState γ σ'.commitPending, COMM Q }> }>) }}
    (App (Val #(methods ty go!"End" v)) (Val #()))
  {{ RET #(); mvccReaders γ 1 ∗
      match k with
      | .read _ => iprop(True)
      | .write _ _ => iprop(mvccBackend γ q B P ∗ Q) }}
-- after
abbrev Txn.End.contract (ty : go.GoType) (v : val) : Prop :=
  ∀ (γ : MvccName) (trace : Loc) (k : MTxn) (q : Qp) (B : MvccStorage) (P Q Z : IProp GF),
  {{ pkgInit ∗ mvccTxn (interface.mkOk ty v) γ trace k ∗
      match k with
      | .read _ => iprop(True)
      | .write σ₀ pend => iprop(mvccBackend γ q B P ∗ (|={⊤}=> P ∗ Z) ∗
          AU <{ ∃∃ (σ : MvccState), mvccState γ σ }> @ ⊤ \ ↑mvccN, ∅
            <{ ⌜σ = σ₀⌝ ∗ mvccState γ (σ.notify pend) ∗ ⧖ (logCh (σ.log ++ [pend])), COMM
                AU <{ ∃∃ (σ' : MvccState), mvccState γ σ' }> @ ⊤ \ ↑mvccN, ∅
                  <{ ⌜σ' = σ₀.notify pend⌝ ∗ mvccState γ σ'.commitPending, COMM Q }> }>) }}
    (App (Val #(methods ty go!"End" v)) (Val #()))
  {{ RET #(); mvccReaders γ 1 ∗
      match k with
      | .read _ => iprop(True)
      | .write _ _ => iprop(mvccBackend γ q B P ∗ Q ∗ Z) }}
```
The docstring gains: "the batch lock's invariant `P` comes from the caller's update `|={⊤}=> P ∗ Z`, which `End` runs
after the caller's step(s) (in the change case, after the bump) and before the batch transaction's `Unlock`; its `Z` is
the caller's again." (Wording corrected per fd2397cc's review, 7443003056: the no-change path has no bump.)

*`mvccTxn_leaseDelete.law`* (`Spec/go_etcd_io/etcd/server/v3/storage/mvcc/EtcdBackend.lean:253-274`): the same change
to the `End` it restates. Only the inner `∀` and two lines change:
```lean
-- before
        (∀ (Q : IProp GF) (Ψ : val → IProp GF),
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
              mvccBackend γ q (etcdStorage bk) Pk ∗ Pk ∗
              AU <{ … unchanged … }> -∗
            ▷ (mvccReaders γ 1 ∗ mvccBackend γ q (etcdStorage bk) Pk ∗ Q -∗ Ψ #()) -∗
            WP (App (Val #(methods tw.ty go!"End" tw.v)) (Val #())) {{ Ψ }}) -∗ Φ #()) ⊢
-- after
        (∀ (Q Z : IProp GF) (Ψ : val → IProp GF),
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
              mvccBackend γ q (etcdStorage bk) Pk ∗ (|={⊤}=> Pk ∗ Z) ∗
              AU <{ … unchanged … }> -∗
            ▷ (mvccReaders γ 1 ∗ mvccBackend γ q (etcdStorage bk) Pk ∗ Q ∗ Z -∗ Ψ #()) -∗
            WP (App (Val #(methods tw.ty go!"End" tw.v)) (Val #())) {{ Ψ }}) -∗ Φ #()) ⊢
```
- **Monotone.** The new contract implies the old one: at `Z := True`, `P ⊢ |={⊤}=> P ∗ True`, and `Q ∗ True ⊢ Q`. In
  the lease-delete law the inner `∀` is what mvcc gives the lessor, so the law gets stronger (a client gets more). No
  axiom mentions either (§13.6 of `52cec4e736`, and the fresh scan, 13.7).
- **Go order, for fd2397cc's review** (etcd `server/storage/mvcc`, at the etcd pin):
  - `watchable_store_txn.go:43-46`: `tw.s.mu.Lock()`, `tw.s.notify(rev, evs)` (the first step), `tw.TxnWrite.End()`,
    `tw.s.mu.Unlock()`; with no change, `:24-26` calls `tw.TxnWrite.End()` directly. `metrics_txn.go:57` defers
    `tw.TxnWrite.End()`. So the update passes down to `storeTxnWrite.End`.
  - `kvstore_txn.go:209-221` (`storeTxnWrite.End`): `tw.s.revMu.Lock()` (`:213`), `tw.s.currentRev++` (`:214`, the
    bump), **the update here**, `tw.tx.Unlock()` (`:216`, `batchTxBuffered.Unlock`), `tw.s.revMu.Unlock()` (`:218`),
    `tw.s.mu.RUnlock()` (`:220`). (`52cec4e736`'s "after the `revMu` unlock" was wrong: `revMu` is unlocked after
    `tx.Unlock()`. Nothing depends on it: the update needs only `⊤`, and `revMu` is a lock held, not an invariant open.)
  - `backend/batch_tx.go:328-359` (`batchTxBuffered.Unlock`): the write-back (`:330-334`), then the commit if
    `pending >= batchLimit || pendingDeleteOperations > 0` (`:355-357`), then `t.batchTx.Unlock()` (`:359`). So the
    update runs before `Unlock`'s commit, as (O5) needs: `Unlock` takes `P` (`Pk`) and its commit's pre-commit hook
    uses it.
  - In the proof (`storage/mvcc/storeTxnWrite__End.lean`): the caller's step runs at `:202-206` (with a change; `:75-76`
    without), the batch transaction's `Unlock` at `:230` (`:102`). The update goes between them, at `⊤` (nothing is
    open there), after `currentRev++` (`:149-156`).
- **Who changes** (not done here): mvcc's `storeTxnWrite.End.spec` (its `P` becomes the update; the internal binder
  name `Z` is taken there, call it `Zu`), `watchableStoreTxnWrite.End`, `metricsTxnWrite.End`, `Api/EndApi`,
  `Api/WsEndSteps`, `Api/LeaseDelApi`; txn's three proofs (they pass `csA`'s wand, applied to the hook's `Q`, as the
  update), `lessor__Revoke`, mvccfull's `end_au`/`revoke_au`; the server's `applyEntryNormal`/`apply` wands keep their
  texts and fire later.

- **fd2397cc's review (7443003056): the text is OK; two notes for the port.**
  - **The no-change path needs the update too.** With `len(changes) == 0` (`storeTxnWrite__End.lean:63-132`) there is
    no bump, but `Unlock` (`:102`, `wp_apply HUnlock0 $$ [$Hlocked $HW $HP]`) still takes `P`. The update runs there
    after the caller's step (`:76-77`, `endCb_nil_iff`) and before `:102`.
  - **`P` is read at `End`'s entry** (`:60-61`: `hookP_agree_lc2` with `Hlc1`, then `HPPw $$ HP`). Keep
    `hookP_agree_lc2` at the entry (it needs only the hooks and the credit) and keep `HPPw` (persistent). Apply `HPPw`
    to the `P` each update yields, at the two update points (before `:102`, and between `:206` and `:230`). Nothing
    else in the proof reads `HP`, so `Zu`'s port touches those three places only.
  - **The server can reach the write arm with `pend = []`.** `txn.Txn` opens a write transaction whenever the request
    is not read-only (`server/etcdserver/txn/txn.go:65-72`), and so does `txn.DeleteRange` (`delete.go:33-35`).
    `storeTxnWrite.DeleteRange` over a range with no live key records no change (`mvcc/kvstore_txn.go:197-201`,
    `deleteRange` `:293-301`). So a `DeleteRange` of an absent range, or a write `Txn` whose branch changes nothing,
    ends with `len(changes) == 0` (no bump). The AU's steps are then identities on the history:
    `MvccState.notify σ [] = {σ with pending := none}` (`Spec/…/mvcc/ApiState.lean:46`), `commitLog` with no
    change. The server's wand (`writes_done`, `eff = p = i`) fires with `σ.log` unextended.
  - **`consInv` covers that state.** The apply protocol's `pending = true` comes from the post-lock hook
    (`EtcdServer__getTxPostLockInsideApplyHook.lean:81`, `k := i, pending := true`), whatever the entry writes. Today
    `writes_done` reads no history. Under B2 the link's first disjunct needs `ai0 + |A| ≥ eff = i` at the close, with
    `A` still at `i - 1`. That is Q3's case, a write that touched no KV (13.5 lists "a failed or empty write"): the
    entry's identity fact `kvModel γr.kv (A ++ [m]) = kvModel γr.kv A` extends `A` to `i`. 13.1's refutation is not
    used on this path: `Unlock` with nothing pending has no commit (13.3, check 2).

**13.3 (W-real): the two checks, and where the wand can be applied.**

*Check 1: no other committer runs inside the window.* Holds.
- **Go.** Every commit of the backend's batch transaction takes the batch lock first: `batchTx.Commit` and
  `CommitAndStop` (`batch_tx.go:262-273`), `batchTxBuffered.Commit`/`CommitAndStop` (`:362-372`), hence `ForceCommit`
  (`backend.go:380-382`), `Snapshot` (`:384`) and the timer `run` (`:474`, `:478`); `Defrag`'s
  `unsafeCommit(true)` runs under `LockOutsideApply` (`:635`/`:673`, `:747`/`:765`). The other `Commit` calls in
  `backend.go` (`:836`-`:1032`) are of the defragmentation's temporary database. The unlocking writer holds
  `batchTx.Mutex` from `Lock` to `t.batchTx.Unlock()` (`batch_tx.go:359` → `:129-134`, `t.Mutex.Unlock()` at `:133`),
  after its own commit (`:356`).
- **Specs.** A commit is only `batchTxBuffered.commit.spec`/`unsafeCommit.spec`, whose pre takes `batchLockedW γ P b st
  win c` (`Spec/…/backend/batchTxBuffered__commit.lean:35`, `…__unsafeCommit.lean:36`), and `batchLockedW` holds
  `sync.ownMutex (muOf t)` and `batchPhys` (`storage/backend/InvBatch.lean:801-804`; `batchLockedAt`,
  `InvBackend.lean:1445-1447`, likewise). Its callers are `Commit`, `CommitAndStop`, `run` (each takes it from
  `batchTx.lock.spec`) and `Unlock` (`batchTxBuffered__Unlock.lean:125`, the `bu_commit` macro). `Unlock.spec` takes
  `batchLocked γ P b st true` (`Spec/…/batchTxBuffered__Unlock.lean:82`) and gives the mutex up only to
  `batchTx.Unlock.spec` (`bu_release`, `batchTxBuffered__Unlock.lean:179`), after the commit. `ownMutex` is exclusive,
  so no second commit can hold its pre in between.
- The pre-commit hook (`OnPreCommitUnsafe`, `batch_tx.go:384`, the server's `ci_hook_backend_run`) runs inside the
  window, but it is not a committer: it runs inside this commit, with this commit's `Pk`.

*Check 2: the `pending = 0` path is unchanged.* Holds.
- Go: `if t.pending != 0` (`batch_tx.go:329`) is false, so no write-back and no commit there; `t.batchTx.Unlock()`
  (`:129-134`) commits only if `pending >= batchLimit`, and `commit(false)` returns at once on `pending == 0 && !stop`
  (`:284-286`).
- Proof: `batchTxBuffered__Unlock.lean:252-266`: the put session's wand is applied directly (`:265`, `relog_same`), then
  `bu_free0` (`batchTx.Unlock.spec`, "nothing to commit": `Spec/…/batchTx__Unlock.lean`). No commit point, no window,
  no `obsInW`. (W-real) does not touch it. Likewise the uncommitted put path (`pending > 0`, no commit:
  `batchTxBuffered__Unlock.lean:422-448`) already applies the wand at the write-back's close (`:448`).

*Check 3 (new): the write-back placement fails when a delete is pending.* The decision places the real wand
application at the write-back (`batch_tx.go:330-334`). That needs the clients' `bView γ 1 L'` at `L' = relog P vd st`
there, and `bView`, the batch lock's quarter and the readers' quarter are fractions of one view (`view_upd3` moves the
three together, `RegWindow.lean:57`). So the readers' quarter would stand at `relog` from `:334` on. It cannot when
the session deleted an entry readers see:
- Go: `pendingDeleteOperations > 0` forces the commit (`:355`) because the deletes are not in the read buffer
  (`:339-351`, etcd-io/etcd#17119). Between `t.backend.readTx.Unlock()` (`:334`) and the commit's
  `t.backend.readTx.Lock()` (`:376`), a reader can begin (`ConcurrentReadTx`/`ReadTx` take `readTx`'s read lock) on
  the old bbolt transaction `readTx.tx` with the new read buffer, and sees the deleted entry.
- Specs: that reader's view is the physical view `vData P (st.C, writebackR st.W st.R)` (the window opens there:
  `rtRes_wb_close … true`, `ReadSide.lean:347-357`, review round 11's R11-2). It holds the deleted entry, which
  `relog` (`InvBackend.lean:241`) lacks: `relog = sData P st.S ∪` (entries of `L` the readers already lacked). So
  `thinV γ (physical) (relog)` (`InvBackend.lean:1157`) is false, and the readers' quarter cannot be at `relog`.
- `sbKept` (`InvBackend.lean:274`) rules this out only in safe-range buckets. A put session may delete a visible entry
  elsewhere: the lessor's revoke deletes the lease's key from `Lease` inside a write transaction
  (`mvccTxn_leaseDelete.law`), auth deletes users and roles. Those are exactly the sessions that commit at `Unlock`.
- With no pending delete (`ndel = 0`, the commit forced by the batch limit), the physical view after the write-back is
  `sData P st.S ⊆ relog`, and the write-back placement would be sound; it is the delete case that fails.

*The placement that works: the commit point.* At bbolt's commit (`batch_tx.go:291`, inside `t.batchTx.commit`, `:400`),
the committer holds `readTx.Lock()` (`:376`, until `:378`) and has reset the shared read transaction (`:397`); new
readers wait, and the next one begins on the new bbolt transaction (`:404`), whose data `st.S` is thin of `relog`
(`thinV γ (sData P st.S) L'`, the window's premise). The commit's frame `F` (`batchTxBuffered__unsafeCommit.lean`, the
`F` defined before `hFo`) already holds every fraction the move needs: the caller's wand, the readers' quarter in
`rtCm`, the batch lock's quarter at `Lb`, and `cacheInv` (the clients' half, deposited at the window's key; `cacheInv`'s
namespace is in the commit point's mask, `RegWindow.lean`'s `cached_cmtMask`). `obsIn_win` (`RegWindow.lean:40`) is that
move done hypothetically; (W-real) does it for real, before `certK_get` (`CommitK.lean:114`), so the certificate law sees
`obsIn` with `W` direct. Today the move happens after the commit, at `rtRes_cm_close`, still under `readTx.Lock()`; it
moves earlier within the same locked interval, so no reader sees a difference. The readers that began before the
commit on the old transaction read the old version's history, not the current view, as today.

*The texts (commit-point placement).* `Unlock.spec`'s text does not change (the caller still gives
`bView γ 1 vd ∗ Pk ∗ (bView γ 1 (relog P vd st) -∗ W ∗ Q)`, `Spec/…/batchTxBuffered__Unlock.lean:87`, and gets `Q`
back). The window's internal specs change: the wand lent to the commit comes back applied.
```lean
-- batchTxBuffered.commit.spec (Spec/…/backend/batchTxBuffered__commit.lean:31-56) and
-- batchTxBuffered.unsafeCommit.spec (…__unsafeCommit.lean:32-61), the post; the pre is unchanged
-- before
       else iprop(∃ (st' : BSess) (db : Loc), sync.ownMutex (muOf t) ∗ batchPhys γ b t db st' ∗
         batchGhostAt γ P st' true ∗
         ⌜freeOk P st' ∧ vData P (st'.C, st'.R) = sData P st.S ∧ st'.pend = W64 0 ∧
           rbData P st'.S = rbData P st.S⌝ ∗
         (if win then bView γ 1 L' else iprop(True)))) ∗
      (if stop then (if win then iprop(bView γ 1 L' -∗ W ∗ Qw) else W) else iprop(cntLb γ (n + 1) ∗
        (if win then iprop(bView γ 1 L' -∗ W ∗ Qw) else W))) }}
-- after (the wand applied at the commit point; `bView γ 1 L'` consumed by it)
       else iprop(∃ (st' : BSess) (db : Loc), sync.ownMutex (muOf t) ∗ batchPhys γ b t db st' ∗
         batchGhostAt γ P st' true ∗
         ⌜freeOk P st' ∧ vData P (st'.C, st'.R) = sData P st.S ∧ st'.pend = W64 0 ∧
           rbData P st'.S = rbData P st.S⌝))) ∗
      (if stop then (if win then iprop(W ∗ Qw) else W) else iprop(cntLb γ (n + 1) ∗
        (if win then iprop(W ∗ Qw) else W))) }}
```
```lean
-- InvBackend.lean:1971-1975: obsInW is deleted (and its docstring), and with it the window disjunct of
-- kbIcLaw and certK (13.4)
def obsInW (γ : BNames) (P : BParams) (W Pk : IProp GF) (S : Data) : IProp GF :=
  iprop(∃ (st : BSess) (Qw : IProp GF) (k : w64 × Nat) (La Lb L' : VData), ⌜st.S = S ∧ dlsOk P st L'⌝ ∗
    (bView γ 1 L' -∗ W ∗ Qw) ∗ ghostVar γ.cur (1 : Qp).half (k, true) ∗ cacheInv γ ∗ Pk ∗
    viewQ γ (1 : Qp).half.half (vData P (st.C, st.R)) La ∗ viewQ γ (1 : Qp).half.half (vData P (st.C, st.R)) Lb ∗
    thinV γ (sData P st.S) L' ∗ trkSide γ P st ∗ fkHalf γ P st)
```
- The commit accessor (`cmtK_commitAU`, `CommitK.lean:40`; the plain `kvGlue` commit likewise) takes the frame `F` and
  gives back `F'`, a step `F ={⊤ ∖ ↑γ.db.ns ∖ ↑cmtN}=∗ F'` run at the commit point before `certK_get`, and `certK`
  over `F'`: in a window `F'` is `F` with the wand applied and the three fractions at `L'` (`armStep_win` becomes that
  real step); out of one, `F' = F`.
- `Unlock`'s proof (`batchTxBuffered__Unlock.lean:404-418`): `bu_commit` gets `W ∗ Q` from the commit, and the
  `icases HWc $$ Hbv2` after it goes.
- `rtRes_cm_close` (`ReadSide.lean`) no longer moves the view in a window (it is already at `L'`).
- About 150-400 lines, backend only (etcd-grove-03's estimate for (W-real) stands).
- **To confirm (etcd-grove-03):** the commit point instead of the write-back. If the write-back placement is meant
  literally, it is unsound for a session with a pending visible delete, and (W1′) would be the fallback.

**13.4 B1: the certificate law with a witness-preserving update** (`storage/backend/InvBackend.lean`; replaces
K-17's `kbIcLaw` `:1982`, `certK` `:2049`, `certK_get` `:2054`). Under (W-real) `obsInW` leaves both. The mask is
the commit accessors' at `certK_get`, `⊤ ∖ ↑γ.db.ns ∖ ↑cmtN` (`CommitK.lean:57`, `:112-114`, `:269`: inside
`iinv cmtN` within `⊤ ∖ ↑γ.db.ns`, after the `∅` mask is closed).
```lean
-- before
def kbIcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (IC : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ S : Data, (obsIn γ P W Pk S ∨ obsInW γ P W Pk S) -∗ □ IC S)
def certK (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (S : Data) (IC : Data → IProp GF) :
    IProp GF :=
  iprop(⌜F ⊢ obsIn γ P W Pk S ∨ obsInW γ P W Pk S⌝ ∨ □ IC S)
theorem certK_get (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (S : Data)
    (IC : Data → IProp GF) :
    kbIcLaw (GF := GF) γ P W Pk IC ∗ certK γ P W Pk F S IC ∗ F ==∗ F ∗ □ IC S
-- after
/-- The batch lock's inputs at `S` with the deleted entries' view `X` named (`obsIn`'s existential opened). -/
def obsInX (γ : BNames) (P : BParams) (W Pk : IProp GF) (S : Data) (X : VData) : IProp GF :=
  iprop(W ∗ Pk ∗ viewAtD γ P (sData P S) X ∗ dlsOwn γ X ∗
    hkOwn γ (hkData P S) ∗ rbOwn γ (rbData P S) ∗ fkdOwn γ (fkVals S))
theorem obsIn_eq (γ : BNames) (P : BParams) (W Pk : IProp GF) (S : Data) :
    obsIn (GF := GF) γ P W Pk S ⊣⊢ ∃ X : VData, obsInX γ P W Pk S X
def kbIcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (IC : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (S : Data) (X : VData), obsInX γ P W Pk S X -∗
    |={⊤ \ ↑γ.db.ns \ ↑cmtN}=> obsInX γ P W Pk S X ∗ □ IC S)
def certK (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (S : Data) (IC : Data → IProp GF) :
    IProp GF :=
  iprop((∃ (X : VData) (R : IProp GF),
      ⌜(F ⊢ obsInX γ P W Pk S X ∗ R) ∧ (obsInX γ P W Pk S X ∗ R ⊢ F)⌝) ∨ □ IC S)
theorem certK_get (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (S : Data)
    (IC : Data → IProp GF) :
    kbIcLaw (GF := GF) γ P W Pk IC ∗ certK γ P W Pk F S IC ∗ F ={⊤ \ ↑γ.db.ns \ ↑cmtN}=∗ F ∗ □ IC S
```
- **Monotone.** The old law implies the new (from `obsInX`, `obsIn` by `obsIn_eq`, `□ IC S` by the old law, the
  frame kept by `persistent_entails_left`). So `kbIcLaw` is weaker, hence `cmtInvKc`, `cmtInvM`, `isBackend` in crash
  mode: an axiom with `isBackend` (or these) in a post claims less; in a pre it asks less of its caller only if the
  pre is used positively, and under `inv`/`□` or a wand's left side the change is not monotone. Per axiom: 13.7.
- **Producers.** `unsafeCommit`'s `hFo` (the frame splits at its own `X`), `cmtK_commitAU`/`cmtK_stopAU` (`certK_get`
  an update at the accessor's mask), `NewAlloc`'s `kbIcM` (`NewAlloc.lean:566`). Plain mode stays trivial
  (`IC := fun _ => True`).
- **Under (W1′) instead** `obsInW` would stay a disjunct of `certK` with no `kbIcLaw` conjunct, its certificate from
  `winCert`.

**13.5 B2: the link** (`etcdserver/InvApply.lean`; approved placement: `consInv`, an eighth of `γs.st`).
`ApplyNames` names no KV, so the link is a parameter of `consInv`, beside the persistent row `Rw`, as a timeless
state predicate.
```lean
-- new (InvApply.lean, beside TRow)
/-- (2a) **A link of the protocol's state** (timeless, not persistent; `consInv`'s): the server's
`ixLink`, `TLink.triv` elsewhere. -/
structure TLink (GF : BundledGFunctors) where
  IL : ApplyState → IProp GF
  tl : ∀ s, Timeless (IL s)
abbrev TLink.triv : TLink GF := ⟨fun _ => iprop(True), fun _ => inferInstance⟩

-- consInv, before (InvApply.lean:455-459)
def consInv (γ : ApplyNames) (Rw : TRow GF := TRow.triv) : IProp GF :=
  iprop(∃ (π : ApplyPhys) (l : List ApplyPhys) (s : ApplyState) (mi : w64) (w : Bool),
    ghostVar γ.cur (1 : Qp).half π ∗
    (consInvAt (γ.withPh π) s mi w ∨ consFrozen (γ.withPh π) s mi w) ∗
    consRest (γ.withPh π) l (ciEff (γ.withPh π) s.k) ∗ □ Rw.IR s.eff s.p)
-- after
def consInv (γ : ApplyNames) (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv) : IProp GF :=
  iprop(∃ (π : ApplyPhys) (l : List ApplyPhys) (s : ApplyState) (mi : w64) (w : Bool),
    ghostVar γ.cur (1 : Qp).half π ∗
    (consInvAt (γ.withPh π) s mi w ∨ consFrozen (γ.withPh π) s mi w) ∗
    consRest (γ.withPh π) l (ciEff (γ.withPh π) s.k) ∗ □ Rw.IR s.eff s.p ∗ Lk.IL s)

-- new (etcdserver, beside KVStoreApi's kvNx): the server's link
/-- (2a, B2) **The store's mirror linked to the protocol's state**: an eighth of the mirror `γs.st` at the KV
model of a committed prefix `A`, which reaches into `[eff, p]`, or, between the bump and the entry's close
(`pending`), one past `p`. -/
def ixLink (γr : ReadNames) (γs : KVSNames) : TLink GF :=
  ⟨fun s => iprop(∃ (pd : Option (List mvcc.Change)) (A : List EntryModel),
      ghostVar γs.st (1 : Qp).half.half.half (kvModel γr.kv A, pd) ∗ srvRLogLb γr.raft A ∗
      ⌜(uint.Z s.eff ≤ uint.Z γr.raft.ai0 + A.length ∧ uint.Z γr.raft.ai0 + A.length ≤ uint.Z s.p) ∨
       (s.pending = true ∧ uint.Z γr.raft.ai0 + A.length = uint.Z s.p + 1)⌝),
   fun _ => inferInstance⟩
```
- **Its eighth** comes from the apply thread's quarter: the server's `AEnv` field `stq` goes from `(1 : Qp).half.half`
  to `(1 : Qp).half.half.half` (`NewServerR.lean:1821`, `:1827`, `:1841`, `:2081`, and the restart's builders); the
  appliers are generic in `stq`. `kvStoreInvG`'s text does not change (its half), nor the tie's quarter.
- **Who keeps it.** Every update of `γs.st` opens `consInv` too (`applyN`, disjoint from `mvccN`, `kvsN`, `winTieN`):
  `au_end_tie`'s notify and bump steps (`WinTie.lean`), the lessor tie's end, the restore (`ci_swap_auR`'s
  `auRestore`). The bump moves `A` to entry `i` (`kvNx` at the entry, carried by the per-entry window token, §8
  check 1) in the second disjunct (`pending = true`, `p + 1 = i`). `writes_done`, now after the bump ((O5)), closes at
  `eff = p = i` with `ai0 + |A| = i` (first disjunct). `skip_done`/`ci_advance` keep the disjunct as `p` grows.
  `ci_swap_auR` takes the snapshot's `A`.
- **Q3 (internal, ledgered).** An entry whose locked writes touch no KV (lease, auth, membership, a failed or empty
  write) has no bump, so at `writes_done` (`eff = p = i`) the link still has `ai0 + |A| = i - 1 < eff`. The close
  needs the entry's "KV step is the identity" fact, `kvModel γr.kv (A ++ [m]) = kvModel γr.kv A`, to extend `A` to the
  committed prefix at `i` with the mirror unchanged. Its source: the applier's per-entry KV contract (the entry made no
  `End` with changes); 50-150 lines.
- **Q3 at skipped entries: option (a), approved (coordinator-E, 2026-12-06; built on `imgrow7/2026-12-06`).**
  `skip_done` moves `p` and not `eff`, so a skip that kept the link as it was would leave the prefix's end behind `p`,
  and a later non-bumped close would need every entry in between to be a KV identity (13.12, item 2). Instead
  `skip_doneR` re-links too: it takes a caller resource `R` (default `True`, as `writes_doneR`'s) with its link step
  `lkStep γ Lk R s {s with p := i}`, and the server passes `lkStep_srvLink_skipId` (`SrvLink.lean`, over
  `lkStep_srvLink_relink`), whose `R` is the skipped entry's identity fact: every committed prefix `A` linked at `s`
  gives one `A'` of the same KV model ending at `i`. So the server keeps the prefix's end at `p` whenever nothing is in flight (the
  hook keeps it, the bump moves it to `p + 1`, a close or a skip ends it at the new `p`), and the close above needs
  entry `i`'s identity alone, as written. The skip's `R` comes from the same source as the close's (the applier's
  per-entry contract: the entry was applied with no writes, `skip_doneR`'s "sound only where no write has happened").

**13.6 B3: the row in `metaTMR`, and the share's new invariant** (approved placements).
```lean
-- metaTMR, before (CindexBackend.lean:343-348)
def metaTMR (cl : Cluster) (π : ApplyPhys) (γ : BNames) (P : BParams) (m : MetaCI) : IProp GF :=
  iprop(∃ S : Data, hkOwn γ (hkData P S) ∗ ⌜metaIs S m⌝ ∗
    (⌜m.1 = W64 0⌝ ∨ □ srvCIPair cl m.1 m.2) ∗
    (⌜m.1 = π.m0.1 ∧ metaRaftTermOf S = π.rk0⌝ ∨
     ∃ rt : w64, ⌜metaRaftTermOf S = some (m.1, rt) ∧ rt ≠ W64 0⌝))
-- after: a row `Ir` (persistent by use), explicit, before `m` so that `batchLockInv γA (metaTMR cl π γ P Ir)`
-- still takes `m`
def metaTMR (cl : Cluster) (π : ApplyPhys) (γ : BNames) (P : BParams) (Ir : MetaCI → IProp GF) (m : MetaCI) :
    IProp GF :=
  iprop((∃ S : Data, hkOwn γ (hkData P S) ∗ ⌜metaIs S m⌝ ∗
    (⌜m.1 = W64 0⌝ ∨ □ srvCIPair cl m.1 m.2) ∗
    (⌜m.1 = π.m0.1 ∧ metaRaftTermOf S = π.rk0⌝ ∨
     ∃ rt : w64, ⌜metaRaftTermOf S = some (m.1, rt) ∧ rt ≠ W64 0⌝)) ∗ □ Ir m)

-- new (etcdserver): the server's row, per backend `bk` (its `metaTMR`'s), at the server's names
/-- (2a, B3) **The share's half, kept for the commits** (approved: a new invariant, not `kvStoreInvG`):
`mvccBackend`'s half at the backend `bk`, or the apply thread's lend token `γl` in its place while the apply thread
holds the share whole (the merged snapshot's freeze, `applySnapshot`'s `Restore`, `Cleanup`'s stop: (2b)). Out of
those windows the apply thread holds `token γl` and the other half (`kvBk`). -/
def srvShare (γm : MvccName) (bk : mvcc.KBReal) (Pk : IProp GF) (γl : GName) : IProp GF :=
  iprop(mvccBackend γm (1 : Qp).half (etcdStorage bk) Pk ∨ token γl)

/-- (2a, B3) **The published store** (in an invariant; the boot window its left arm): before `NewStore`
(R1-c1's boot window) the boot path's half of the flag `γw` at `false`; after, the flag discarded at `true`
with the store's invariant and the share's. -/
def srvRowBody (γw : GName) (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (γs : KVSNames)
    (bk : mvcc.KBReal) (Pk : IProp GF) (γl : GName) : IProp GF :=
  iprop(dghostVar γw (DFrac.own (1 : Qp).half) false ∨
    (dghostVar γw DFrac.discard true ∗ kvStoreInv kv γm γr on γs ∗ inv shareN (srvShare γm bk Pk γl)))

/-- (2a, B3) **The server's row**: the apply protocol's invariant (with the link) and the published store. -/
def srvImgIr (γA : ApplyNames) (Rw : TRow GF) (γr : ReadNames) (γs : KVSNames) (γw : GName) (kv : GoInterface)
    (γm : MvccName) (on : Bool) (bk : mvcc.KBReal) (Pk : IProp GF) (γl : GName) : MetaCI → IProp GF :=
  fun _ => iprop(inv applyN (consInv γA Rw (ixLink γr γs)) ∗
    inv srvRowN (srvRowBody γw kv γm γr on γs bk Pk γl))
```
- **`batchLockInv`'s text does not change**; its `TM` argument does: the server's `Pk` becomes
  `fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (srvImgIr …))` (`NewServerR.lean:1821` and the other `Pk`s),
  `metaTMR … (fun _ => iprop(True))` where no row is kept.
- `metaTMR`'s callers change by one argument: the `Spec/` files `bootstrap*.lean`, `EtcdServer__applyAll.lean`,
  `EtcdServer__applySnapshot.lean`, `recoverSnapshot.lean` (through `bootOk*` and the hooks' `TM`), and the proofs
  that name it (about 30 files under `etcdserver/`).
- `kvBk` (`apply/Chain.lean:980`): `mvccBackend E.γ 1 B (E.Pk B)` becomes `mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗
  token E.γl` with a new `AEnv` field `γl` (the lend token). Its reach: 13.7.
- `srvRowN`, `shareN`: new namespaces under the server's, disjoint from `mvccN`, `kvsN`, `applyN`, `winTieN`, `γ.db.ns`
  and `cmtN`.
- The boot window's arm is where R1-c1's boot facts give the image (§3); proving the law there is (2b)'s with the
  restore and stop windows (the lent arm of `srvShare`).

*The law* `kbIcLaw_srvICF` (new, beside `dist/crash/KBStep.lean`), at `⊤ ∖ ↑γ.db.ns ∖ ↑cmtN`, given `obsInX S X`:
- from `Pk`'s `metaTMR`: the row and `metaIs S mm`;
- open `consInv` (`applyN`): refute `pending = true` by `token γ.pend` (13.1), so the link's first disjunct holds;
  `mm.1 ∈ [eff, p]` from `commitOk`; the floor from `consInvAt`'s `γ.m0.1 ≤ mi` (§8 check 3);
- open `srvRowN`: the boot arm is (2b)'s; the published arm gives `kvStoreInv` and the share's invariant;
- open `kvsN` (for `mvccState γ σ`) and `shareN` (the lent arm is (2b)'s), and apply `mvccImage_commitE.law` at
  `⊤ ∖ ↑γ.db.ns ∖ ↑cmtN ∖ ↑applyN ∖ ↑srvRowN ∖ ↑kvsN ∖ ↑shareN ⊇ ↑mvccN`, with `W = mvccW bk.gx` from `obsInX`:
  `□ mvccImage S σ.log σ.crev u`;
- `σ.log = kvModel A` by the mirror's agreement (kvStoreInv's half, the link's eighth), and `srvImgRowM` is constant on
  `[eff, p]`;
- `imageRestAt` from `rbOwn`/`hkOwn`, `bkTermRow` from `metaTMR`;
- close every invariant unchanged, so `obsInX S X` comes back as it was.

**13.7 B1's per-axiom polarity, and `kvBk`'s reach.** (filled from the VM scan below)

**13.7 B1's per-axiom polarity, and the reach of `kvBk`, `consInv`, `metaTMR`.** Fresh scan on the VM: a full build
of this branch at `907a40825d` (73917 jobs, exit 0), then `etc/tcb-report.py` with a scratch collection (`roots .`,
`axioms ^$`, `nomention` of every name below; not committed). The polarity is from a scratch Lean script run on the VM
over the same build (not committed): it walks each axiom's statement, unfolds definitions compositionally, and
classifies each occurrence: `pos` (monotone), `neg` (antitone: a wand's or an implication's left side), `mix` (both,
or under something that is neither: `inv`, a lock's invariant, an atomic update, a constructor's argument). It
reports one chain of definitions per mode; the chains below are its output, shortened.

*Mentioned by no axiom:* `certK`, `Txn.End.contract`, `mvccTxn_leaseDelete.law`, `batchTxBuffered.Unlock.spec`,
`batchTxBuffered.commit.spec`, `batchTxBuffered.unsafeCommit.spec`. So (O5) and (W-real) reach no axiom. (Corrected in 13.8:
(W-real)'s deletion of `obsInW` does reach the 27 axioms, since `obsInW` is a disjunct of `kbIcLaw`; its spec
changes reach none.)

*`kbIcLaw` (and with it `obsIn`, `obsInW`, `cmtInvKc`, `cmtInvM`, `kbStepI`, `isBackend`, `isBackendX`):* 27 axioms,
the same set for each name. In every one, `kbIcLaw` is reached only through `isBackend`, which is
`isBackendX … (∃ md, cmtInvM γ P W Pk md ∗ …)` (`InvBackend.lean:2138`): the mode is existential, so `kbIcLaw` is
reached semantically, not only by name, and `isBackend` is monotone in it. B1 makes `kbIcLaw` weaker (old ⊢ new), so
`isBackend` weaker, and each axiom's change follows `isBackend`'s position:
- in a post, monotone: the axiom gets **weaker**;
- in a pre, antitone: the axiom asks less, so it gets **stronger** (more trust: an `axiom` review);
- under `inv` or a lock's invariant, or on both sides: **non-monotone** (a review and coordinator-E's sign-off).

| axiom | where `isBackend` sits (the chain) | B1's change |
|---|---|---|
| `auth.NewAuthStore.wp_proof` | pre, directly (`auth.NewAuthStore.spec`, `Spec/…/auth/NewAuthStore.lean:157`): `neg` only | **stronger** |
| `EtcdServer.monitorStorageVersion.wp_proof` | pre, in `s.bemu`'s lock invariant: `srvSVRes > srvBemuReaderAt > bemuP > srvBeRO > isBackend`: `mix` | non-monotone |
| `EtcdServer.leaseTimeToLive.wp_proof`, `EtcdServer.rangeStream.wp_proof` | pre, `isServerReadM > srvReadFieldsAtM >` (1) `isMvcc > isStore > muInv > … > bkReq > isBackend`, inside mvcc's lock invariant: `mix`; (2) `isApplyLessor > revokeClause > mvccDeleter > mvccBackend > isBackend`, in the deleter's triple, which the pre holds: its pre (`pos`) and post (`neg`) | non-monotone |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | pre, `srvPeerServeOk >` the two chains above, and `srvRunPool > srvBemuReader > … > bemuP > srvBeRO > isBackend` (`mix`) | non-monotone |
| `etcd_dist.Serve_dist.wp_proof` | pre, `etcdstart.memberUpOnL >` the same three chains | non-monotone |
| `bootstrap.wp_proofOne`, `wp_proofUnserved`, `wp_proof_dist` | post, `bootOk > clusterApplyRest > isBackend`: `clusterApplyRest` (`SnapRO.lean:287`) is a persistent wand whose left side takes `isBackend` (`neg` inside the post), and `isClusterRest`'s contracts after it: `mix` | non-monotone |
| `bootstrap.wp_proofRestart` | post, `bootstrapRestartContract > bootOkR > clusterApplyRest > isBackend`: as above | non-monotone |
| `etcd_dist.Watch_dist.wp_proof`, `etcd_dist.RequestProgress_dist.wp_proof`, and the 15 `etcd_dist.authd.*_dist.wp_proof` (`Auth_AuthEnable`, `Auth_RoleAdd`, `Auth_RoleGrantPermission`, `Auth_UserAdd`, `Auth_UserGrantRole`, `KV_DeleteOn`, `KV_GetOn`, `KV_PutOn`, `Lease_GrantOn`, `Lease_LeasesOn`, `Lease_RevokeOn`, `Lease_TimeToLiveOn`, `New_user`, `Txn_CommitOn`, `WatchOn`) | pre, the client's view of the members: `(watchClientAt \| authClientAt \| userClientAt > kvClientAt \| leaseUserAt > view.leaseClientAt) > isNewClient > client.isClientWatcherCore > … > client.srvKVFacts > srvKVCoreM > srvKVInvs > kvStoreInvG > isMvcc > isStore > muInv > … > isBackend`, inside mvcc's lock invariant: `mix` | non-monotone |

So no axiom gets weaker; one gets stronger (`NewAuthStore`); 26 are non-monotone. Every non-monotone occurrence is in
an invariant (mvcc's `muInv`, `bemuP`) or a persistent contract (`mvccDeleter`, `clusterApplyRest`), where the axiom
both assumes and provides `isBackend`. What these axioms need of `kbIcLaw` is unchanged: none of them builds or opens a
backend in crash mode itself, and the law is only applied inside the backend's commit accessor. That is the argument
for the reviews, not a proof.

*`kvBk`* (for the half share, B3): 4 axioms, `EtcdServer.leaseTimeToLive.wp_proof`, `EtcdServer.rangeStream.wp_proof`,
`etcd_dist.NewPeerHandler_dist.wp_proof`, `etcd_dist.Serve_dist.wp_proof`, all through `isServerReadM >
srvReadFieldsAtM > srvKVInvsM > srvUberOn > srvUberBase > apply.uberBaseAuth > apply.uberIs > apply.applierSpecW >
apply.applierSpec > apply.applierTriples`, both in the appliers' pres (`apply.rangePre > apply.kvOwn > kvBk`: `neg`)
and posts (`apply.kvPostF > apply.kvOwnAt > kvBk`: `pos`). `kvOwn` likewise (the same four). `kvBk`'s change (`1` to
`½` with the lend token) is not monotone there: coordinator-E's sign-off and an `axiom` review of the four.

*`consInv`, `metaTMR`, `batchLockInv`* (B2, B3): the four `bootstrap.wp_proof*` only, in their posts (`bootOk`,
`bootOkR`), `mix` (inside `inv applyN` and the backend's `Pk`). B2's link and B3's row add conjuncts there: the posts
claim more (a link and a row the boot must establish: the boot window's arm of `srvRowBody`, and the link at the
boot's `A = []`), so these four need the same review. (`52cec4e736`'s §13.6 counted the same four.)

**13.8 A placement for B1 that keeps `isBackend`'s text: neither works (2026-12-05, timeboxed session, same
branch; coordinator-E's rule 7442987630).** Notes only, no Lean. (W-real) at bbolt's commit point is decided
(etcd-grove-03, 7443017096).

**Result.** Neither placement keeps `isBackend`'s text.
- Both can move the *use* of the certificate out of `kbIcLaw`, to a certificate the committer's side supplies.
- Neither removes what `isBackend` requires of a crash-mode backend when it is opened: `cmtInvKc`'s conjuncts
  `kbStepI KB IC ∗ kbIcLaw γ P W Pk IC`, at the mode's own `IC`.
- In those texts the certificate is derived with no update (`kbIcLaw`: `obsIn ∨ obsInW -∗ □ IC S`) and consumed by a
  basic update (`kbStepI`: `KB Dl Dn -∗ □ IC S ==∗ …`, which opens no invariant). The server's certificate needs the
  current apply and mvcc state, which live in invariants. So no `IC` the server could use is provable under the old
  law.
- Every route changes `kbIcLaw`'s text (or `kbStepI`'s, or `cmtInvKc`'s), hence `isBackend`'s meaning. So the 27
  reviews come back, grouped as coordinator-E's (a)-(d). The argument follows.

*Where a commit gets the certificate today.*
- `cmtK_commitAU` (`CommitK.lean:57`, `iinv` of `cmtN` within `⊤ ∖ ↑γ.db.ns`) runs `certK_get` (`:114`): `kbIcLaw`
  from `cmtInvKc` and `certK` from the commit's pre `cmtCert γ P W Pk F S md`
  (`Spec/…/backend/batchTx__commit.lean:41`).
- It then steps the payload with `kbStepI` (`:118`); `cmtK_stopAU` does the same at `:269`/`:273`.
- `certK`'s right disjunct `□ IC S` is already a certificate supplied from outside. `unsafeCommit` builds the left
  disjunct (the frame's entailment) at `batchTxBuffered__unsafeCommit.lean:282-287`.
- No axiom mentions `certK`, `cmtCert` or the commit specs (13.7, and the scan below).

*(1) The caller-supplied update ((O5)'s pattern).* Feasible for the use, not for the creation.
- **Where it would run.** In `unsafeCommit`'s proof, after `readTx.reset()` (proof `:223`, Go `batch_tx.go:397`) and
  before `batchTx.commit` (proof `:300`/`:414`). Under (W-real) the view's move is done for real at this point, so `W`
  is direct.
- **Why that is sound.** The update runs at `⊤`, nothing open, on the frame's `obsInX st'.S X`, and gives `□ IC st'.S`
  for `certK`'s right disjunct. The certificate is persistent, and `st'.S` is fixed there (after the hook's step and
  the write-back), so deriving it before the commit point is sound.
- **The committers, and where each would get the update:**
  - `run`, the timer goroutine (`backend.go:474`, `:478`). It is forked by `newBackend` (`newBackend.lean:350`) with
    `isBackend`, its channels and tokens (`backend__run.lean`'s pre), and commits with `commitReq_true`
    (`backend__run.lean:116`). Its caller is `newBackend`, so a persistent update must be held from creation.
  - **The crux, answered.** "From creation" need not mean `isBackend`. The update can come in `newBackend.spec`'s
    pre, beside `kbIcM` in the opener's fresh-names update (`Spec/…/backend/newBackend.lean:65`). From there it goes
    into `run`'s own frame (`run.spec` gains it), private to `newBackend`'s proof.
  - The writer's `Unlock` (`batchTxBuffered__Unlock.lean:125`, `bu_commit`): from its caller, as (O5)'s `Z`. For
    mvcc's `End` it comes in through the server's update. The lessor, auth and cindex writers are server code too.
  - `Commit`/`ForceCommit`/`Snapshot`/`CommitAndStop` (`backend.go:377-382`, `batch_tx.go:362-372`) and
    defragmentation's `unsafeCommit(true)` (`:747`/`:765`): their callers are the server's. They would hold a
    persistent copy, and each spec gains the input.
- **What blocks it.**
  - `isBackend` is `isBackendX … (∃ md, cmtInvM γ P W Pk md ∗ …)` (`InvBackend.lean:2138`). A crash-mode backend
    exists only once its opener proves `kbIcLaw γ P W Pk IC` and `kbStepI KB IC` at the mode's `IC` (`cmt_alloc_crash`,
    `NewAlloc.lean:562-567`, from `kbIcM`).
  - The server's payload is `srvKB` (`dist/crash/BackendKeep.lean:84`), whose `bkPayload` is `□ bkImgAny` of each data
    (`BackendImage.lean:74-89`): a committed prefix `A` (`srvRLogLb`) with `i = ai0 + |A|` the stored index, and
    `mvccImage D (kvModel A) (crevOf A) u` exactly.
  - `kbStepI` is a basic update, so `□ IC S` must already carry that.
  - The old law must produce `□ IC S` from `obsIn S` with no update. What `obsIn` gives without one is mvcc's
    `mvccImage_commit.law` (`Spec/…/mvcc/EtcdBackend.lean:386`): `S` is the image of some committed history `L`, with
    the lower bound `mvccStLb bk L c`.
  - Pinning `L` to the current history and to a committed prefix ending at the stored index needs
    `mvccImage_commitE.law` with `mvccState γ σ` (in `kvStoreInv`, `kvsN`) and `consInv`'s state (`applyN`): both in
    invariants.
  - `IC := fun _ => True` satisfies the old law but leaves `kbStepI` nothing to build `srvKB`'s images from.
  - So (1) still needs `kbIcLaw` changed (or removed from `cmtInvKc`, also a text change of `isBackend`, in the same
    direction as B1).

*(2) A server-owned second law in the server's own invariant.* Infeasible for the same reason.
- **`isBackend`'s mode is parametric.** It is `∃ md` with `md = crash i0 KB IC gic γt`; `W` and `Pk` are parameters;
  the hooks' contract `hooksSpec γ P Pk b t h` is generic in `Pk`.
- So instantiating them differently changes no axiom's text. But the law's shape (no update) and `kbStepI`'s (a
  basic update) are text. The parameters only decide what `obsIn` holds (`W`, `Pk`) and what `IC` and `KB` are.
- **A law in `consInv` or in `metaTMR`'s row `□ Ir m`** (B3) is reachable only through `inv applyN`, which is an
  update.
- **A certificate stashed in `Pk` by an update**, keyed by the data as a Lean value. Two places could write it:
  - (O5)'s update, which builds `Pk` after the bump;
  - the server's pre-commit hook, which runs at `⊤` with `Pk` on every commit, the timer's included
    (`batchTxBuffered__unsafeCommit.lean:138`/`:155`).

  The old law would then need `obsIn S` to pin the stash's data to `S`. `Pk` ties to `S` only on the hooks' buckets
  (`metaTMR`'s `hkOwn γ (hkData P S)`, `metaIs`), not on the `Key` bucket. A tie on the whole data needs either a
  fraction of the backend's view (the fractions are fixed in `batchFree`/`batchGhostAt`, inside `isBackend`) or mvcc's
  authority over its current history.
- **Purely from lower bounds:** a stashed `mvccStLb bk L₀ c₀` and `mvccStLb_prefix.law` give only `L ≤ L₀ ∨ L₀ ≤ L`.
  An injectivity lemma (`mvccImage S L` and `mvccImage S L'` with `L <+: L'` give `L = L'`) would need `S` certified
  against `L₀` too. The hook cannot do that: it has no `W` (`hooksSpec`), so it cannot apply `mvccImage_commitE.law`.
- **A third route considered: mvcc-relative `IC`/`KB`.** The payload records `mvccImage D L c u ∗ mvccStLb bk L c`
  (derivable with no update) and is translated to `bkImgAny` at the crash law. `memberBackend_law_KeepB`
  (`BackendKeep.lean:290-330`) opens invariants at `⊤` in the old generation, so the translation could run there.
  It fails on the same exactness: the stored index `m` must end a prefix whose model is the `L` the law gives, and that
  `L` is only some committed history, not the one current when the hook wrote `m`. It would also restate `srvKB`,
  `KeepB` and `bkPayload`.

*What carries over.*
- **B1 stays as written in 13.4.** Option (1)'s supplied certificate does not shrink it: deleting `kbIcLaw` from
  `cmtInvKc` weakens `isBackend` the same way, with the same 27 axioms.
- **(W-real) composes with B1 unchanged.** The commit point's real move (13.3) happens before `certK_get`, so the
  frame `F'` that `certK`'s new left disjunct splits holds `W` directly.
- **A correction to 13.7.** (W-real) as decided deletes `obsInW`, a disjunct of the old `kbIcLaw`'s left side. On its
  own that makes `kbIcLaw` weaker, so it reaches the same 27 axioms as B1, in the same direction. 13.7's "(O5) and
  (W-real) reach no axiom" holds for their spec changes only.
  - Under B1 the deletion is absorbed: B1 rewrites `kbIcLaw` anyway.
  - If (W-real) ever lands without B1, keep `obsInW`'s definition and `kbIcLaw`'s disjunct, unused, and drop the
    disjunct from `certK` alone (no axiom mentions `certK`).

*Fresh reach scan.*
- **How it was run.** A full VM build of this branch after the merge of `origin/lean` (`b09dae550e`, notes only on top
  of it): 73919 jobs, exit 0. Then `etc/tcb-report.py` with a scratch collection (`roots .`, `axioms ^$`, one
  `nomention` per name; not committed). The result is 224 (axiom, name) pairs.
- **Each name the two placements would touch, or that this section names:**

| name | axioms mentioning it |
|---|---|
| `kbIcLaw`, `obsInW`, `kbStepI`, `cmtInvKc`, `batchFree`, `hooksSpec` | the 27 of 13.7 (`isBackend`'s text holds each) |
| `hooksReq`, `commitReq` | 25: the 27 less `auth.NewAuthStore` and `monitorStorageVersion` (not through `isBackend`, whose text names neither) |
| `certK`, `cmtCert`, `kbIcM` | none |
| `backend.run.spec`, `newBackend.spec`, `batchTx.commit.spec`, `batchTxBuffered.{commit,unsafeCommit,Unlock,Commit,CommitAndStop}.spec`, `backend.ForceCommit.spec` | none |
| `bkPayload`, `bkImgAny`, `srvKB`, `KeepB` | none |
| `mvccImage_commit.law`, `mvccStLb`, `mvccRegd`, `Txn.End.contract` | none |
| `metaTMR`, `batchLockInv` | the four `bootstrap.wp_proof*` |
| `kvBk` | `leaseTimeToLive`, `rangeStream`, `NewPeerHandler_dist`, `Serve_dist` |

  (`consInv` was entered under a wrong namespace and matched nothing. Its reach is 13.7's, the four `bootstrap` posts.)
- **What the scan settles:**
  - Option (1)'s new inputs (`certK`'s right disjunct, `cmtCert`, `kbIcM`, `run.spec`, `newBackend.spec`, the commit
    specs) reach no axiom. So its use side would be free.
  - Every text it cannot avoid touching (`kbIcLaw`, `kbStepI` or `cmtInvKc`) reaches the 27 axioms.
  - A route through the hooks' contracts would not help either: `hooksSpec` is in `isBackend` (the 27), and
    `hooksReq`/`commitReq` reach 25 axioms.
  - Since no placement keeps `isBackend`'s text, the reach does not fall to the bootstrap four plus `kvBk`'s four, so
    there is no before/after of those eight to send. They stay as 13.5-13.7 give them: `metaTMR`/`batchLockInv`/
    `consInv` in the four `bootstrap` posts, `kvBk` in the four server axioms.

**13.9 Next.**
1. Done: etcd-grove-03 decided (W-real) at the commit point (7443017096). fd2397cc found (O5)'s text OK (7443003056),
   with its notes in 13.2.
2. coordinator-E: no placement keeps `isBackend`'s text (13.8). B1's 27 axioms go to the grouped reviews of 7442987630.
   `kvBk`'s four and the four `bootstrap` posts (B2/B3) are reviewed with them.
3. Then build, in order: (O5) (mvcc, txn, lessor, mvccfull), (W-real) (backend), B1, B2 with Q3, B3, `kbIcLaw_srvICF`.
   Sizes as `52cec4e736`'s §13.7 (1230-2750 lines).
4. (2026-12-05, after reviews (a)-(c)) B1 and the `obsInW` deletion wait for 13.10, the boot posts' restatement
   (coordinator-E 7443786745). 13.10 is the START HERE for B2/B3.

**13.10 The boot posts restated so that the server can use B2's link and B3's row** (2026-12-05, branch
`imgrow4/2026-12-05` off `imgrow3/2026-12-05` @ `6df362412f`, `origin/lean` merged; notes only, no Lean, no axiom
changed). **START HERE for B2/B3.** Review (c) (`notes/axiom-review/b1-c-bootstrap.md`) found that 13.5-13.6 give
the four `bootstrap.wp_proof*` posts no text the server could use. `consInv` (`#Hcons`) and the boot backend's `Pk`
(`Hnew`) are allocated inside the axioms at `TLink.triv`/`fun _ => True`. Plan: #50 7443778844, OK'd by
coordinator-E 7443786745 ("prefer the form that changes the four bootstrap axioms least"). Ledger: "the boot posts
take the server's link and row as parameters" (proposed).

**Summary.**
- **Chosen: (P), caller parameters.** The four axioms take the link `Lk : TLink GF` and the row
  `Ir : mvcc.KBReal → IProp GF` as Lean `∀` binders. The precondition gets two resources, `∀ s, Lk.IL s` and
  `∀ d, Ir d`, which the posts place into `consInv` and into the boot backend's `metaTMR`. `HmetaSnap` becomes
  `∀ Ir'`.
  - **No row or link content is in the axioms:** they name only the parameters.
  - At `Lk := TLink.triv`, `Ir := fun _ => True` each axiom is today's: the premises are `True`, and the posts
    gain `∗ True`. So the new axioms imply the old ones.
- **The server's content is late-bound in its own definitions, not in any axiom.** The server allocates a one-shot
  slot `γw` before `bootstrap`: a `dghostVar` of first-order names, so timeless. It publishes the slot once
  `mvcc.New` and the raft names exist. The link's and the row's published arms pin their names by agreement on
  `γw`, without a later.
- **Two more defects of 13.6, found while designing and fixed here:**
  - **The nested invariants cannot be used in the law.** 13.6's `srvRowBody` keeps `kvStoreInv` and `inv shareN …`
    inside `inv srvRowN`.
    - `kbIcLaw_srvICF` is an update with no program step. Opening `srvRowN` gives both only under `▷`, and neither
      is timeless (`isMvcc`, `inv`).
    - Fix: the row holds them directly, as a persistent part of `Pk`'s row. The law receives `Pk` as a resource
      (`obsInX`'s `Pk`). `srvRowN` and `srvRowBody` are dropped.
  - **`srvShare`'s self-reference** (review (c)) is broken by an existential `Pk'`. `mvccImage_commitE.law` is
    generic in the share's `Pk` (`Spec/…/mvcc/EtcdBackend.lean:402-412`), so the law loses nothing.
- **F1** (review (b)) is fixed by a per-backend retire token held in that backend's `Pk` row. `srvShare` gets a
  third arm, the retired one, and the lend token `E.γl` stays one name.

*Candidates evaluated.*

| candidate | what fails, or what it costs |
|---|---|
| (1) pre-allocate the late names and pass them to `bootstrap` | `kv` (a Go interface value), `γm` (`mvcc.New`'s post `∃ γ`, `Spec/…/mvcc/New.lean:95-97`) and the backend `d` exist only at run time, after `bootstrap` (`server.go:367`). `mvcc.New.spec` takes no names. Only the raft and KV-mirror names could be pre-allocated. |
| (2) `savedProp`/`savedPred` names in `consInv`/`Pk`, set later | Agreement of saved propositions holds only under `▷`. `consInv`'s link must be timeless (`TLink.tl`, as `TRow.tl`), because step-free updates open `consInv` (the hooks, the law). The law has no step and no credit to strip the later. |
| (3) the row in a separate invariant the server allocates after `mvcc.New`, with only a handle in the boot post | The row's content (`isMvcc`, `inv kvsN …`, `inv shareN …`) is not timeless. Read through a handle into another invariant, it is under `▷`, which the law cannot use (the defect above). The link cannot live outside `consInv` either. It relates to `consInv`'s state `s`, and the halves of `s`'s ghost variable `γ.st` belong to the invariant and the apply thread (`consInvAt`, `applyThread`, `InvApply.lean:276`, `:485`). |
| (N) the axiom allocates and exposes a fresh name, with fixed late-binding content (`lateLink γw`, `lateRow γw`) in `consInv`/`Pk` | Works, but the published arm's content (`ixLink`, `srvImgIr`: the mirror, `kvStoreInv`, the share) would be in the axioms' text, which coordinator-E asked to avoid. Every later change to the server's row would then reopen the four reviews. |
| **(P) caller parameters + the server's late slot** | **Chosen.** The axioms name only `Lk`/`Ir`, and the late binding is the server's untrusted design. This is T10 step 3's option (i) (the specs take a row, with a premise at the boot state). Option (ii)'s late binding moves into the caller's instance, so no raft name is needed before `bootstrap`. |

*(P)'s premises ask more than they need, which is the safe direction.* (P) asks the caller for `∀ s, Lk.IL s` and
`∀ d, Ir d`, at every state and backend rather than only the boot ones. Asking more of the caller makes the axiom
claim less. The server's instance meets it, because its boot arm does not depend on the state.

**13.10.1 The definitions (before → after).** Paths under `Proof/go_etcd_io/etcd/server/v3/etcdserver/`.

*`TLink`, `consInv`*: as 13.5 (`InvApply.lean:441-459`), unchanged by this section:
`consInv (γ : ApplyNames) (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv)`, with `∗ Lk.IL s` after
`□ Rw.IR s.eff s.p`.

*`metaTMR`* (`CindexBackend.lean:343-348`). 13.6 had `(Ir : MetaCI → IProp GF)` under `□`. Here it is a plain
`IProp`, not under `□`, because the server's row carries an exclusive retire token (F1 below). The hooks only frame
it.
```lean
-- before
def metaTMR (cl : Cluster) (π : ApplyPhys) (γ : BNames) (P : BParams) (m : MetaCI) : IProp GF :=
  iprop(∃ S : Data, hkOwn γ (hkData P S) ∗ ⌜metaIs S m⌝ ∗
    (⌜m.1 = W64 0⌝ ∨ □ srvCIPair cl m.1 m.2) ∗
    (⌜m.1 = π.m0.1 ∧ metaRaftTermOf S = π.rk0⌝ ∨
     ∃ rt : w64, ⌜metaRaftTermOf S = some (m.1, rt) ∧ rt ≠ W64 0⌝))
-- after: the batch lock's row `Ir` (the caller's), carried through every save
def metaTMR (cl : Cluster) (π : ApplyPhys) (γ : BNames) (P : BParams) (Ir : IProp GF) (m : MetaCI) :
    IProp GF :=
  iprop((∃ S : Data, hkOwn γ (hkData P S) ∗ ⌜metaIs S m⌝ ∗
    (⌜m.1 = W64 0⌝ ∨ □ srvCIPair cl m.1 m.2) ∗
    (⌜m.1 = π.m0.1 ∧ metaRaftTermOf S = π.rk0⌝ ∨
     ∃ rt : w64, ⌜metaRaftTermOf S = some (m.1, rt) ∧ rt ≠ W64 0⌝)) ∗ Ir)
```
The hooks (`ci_hook_backend_run`, `ci_hook_freeze_run`) open `metaTMR … Ir mm` and close `metaTMR … Ir
(metaAfterSave mm k)`, framing `Ir`. `batchLockInv`'s text does not change.

*`bootOk`* (`InvBoot.lean:307-309`, `:443`, `:519-520`) and *`bootOkR`* (`InvRestart.lean:708-711`, `:837`,
`:929-930`): two parameters and three lines change.
```lean
-- before (bootOk; bootOkR the same at its own binders)
def bootOk (cfg …) (γ : SrvRaft) (id : w64) (ctxs …) (N : Nat) (dir …) (b : Loc)
    (Rw : TRow GF := TRow.triv) : IProp GF :=
  …
    "#Hcons" ∷ inv applyN (consInv γA Rw) ∗
  …
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜…⌝ -∗ backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR γ.cl π γB P)) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (…)) ∗
  …
    "Hnew" ∷ backend.newPostK d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P)) (bootLeft N) d.be D ∗
-- after
def bootOk (cfg …) (γ : SrvRaft) (id : w64) (ctxs …) (N : Nat) (dir …) (b : Loc)
    (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv)
    (Ir : mvcc.KBReal → IProp GF := fun _ => iprop(True)) : IProp GF :=
  …
    "#Hcons" ∷ inv applyN (consInv γA Rw Lk) ∗
  …
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜…⌝ -∗ backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR γ.cl π γB P Ir')) b -∗
          metaSlot γB P b -∗ applyMetaAt (γA.withPh π) γB P b (…)) ∗
  …
    "Hnew" ∷ backend.newPostK d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir d))) (bootLeft N) d.be D ∗
```
- `bootOkR`'s `Hnew` becomes `bootNewPool d.γB d.P (fun _ => mvcc.api.mvccW d.gx) (fun γB => batchLockInv γA
  (metaTMR γ.cl γA.ph γB d.P (Ir d))) (bootLeft N) d.be D`.
- `Ir d` is taken at the post's own backend `d` (bound by the post's `∃`), so the server's row can name the
  backend's `KBReal`: its `gx` for `mvccW`, its `be`.
- `applyMetaAt` and `metaSlot` do not mention `Pk`, and `HmetaB`'s `applyMeta γA bk.be'` is unchanged.

*`srvMetaSnap`* (`InvRunRes.lean:409-416`): the same `∀ Ir'` before `W`.
- It is `HmetaSnap`'s text by name. `NewServer` passes it to `run` (`srvBuilt`, `isServerRunC`) for the premise of
  the same text in `applyAll.specSnapM`/`applySnapshot.specSnapM` (`Spec/…/EtcdServer__applyAll.lean:276-282`,
  `Spec/…/EtcdServer__applySnapshot.lean:276-282`).
- Both premises become `∀ Ir'`, so the snapshot path may open a backend with the server's row. Reach: 13.10.3.

**13.10.2 The four axioms' affected text (before → after).** Under `Spec/go_etcd_io/etcd/server/v3/etcdserver/`.

*`bootstrap.specOne`* (`bootstrapOne.lean`), and identically `bootstrap.specUnserved` (`bootstrapUnserved.lean:50-79`)
and `bootstrap.specDist` (`bootstrapDist.lean:57-85`):
```lean
-- before
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : …) (U : BootURLs) (γ : SrvRaft) (N : Nat),
  …
  {{ isPkgInit … ∗ … ∗ srvTermPos γ.cl }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        bootOk cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
          (bootGo.dir U cfg.InitialClusterToken') b }}
-- after
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : …) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (Ir : mvcc.KBReal → IProp GF),
  …
  {{ isPkgInit … ∗ … ∗ srvTermPos γ.cl ∗
      -- (d6 §13.10) the caller's link and row, at every state and backend: `bootstrap` puts the link into
      -- the apply protocol's invariant and the row into the boot backend's batch-lock resource
      (∀ s : ApplyState, Lk.IL s) ∗ (∀ d : mvcc.KBReal, Ir d) }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        bootOk cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
          (bootGo.dir U cfg.InitialClusterToken') b (Lk := Lk) (Ir := Ir) }}
```
On the error arm the premises are lost. They are ghost resources, and the caller (`NewServer`) stops on an error.

*`bootstrapRestartContract`* (`InvRestart.lean:1041-1110`; `bootstrap.specRestart` is `isPkgInit ⊢` it,
`Spec/…/bootstrapRestart.lean:51-64`). Both conjuncts (the graceful restart and the `.snap.db` recovery) get the same
change: two binders, two premises in the precondition, and the parameters in the post.
```lean
-- before
  iprop((□ ∀ (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data)
      (M : GMap Loc MemStorNamesRec) (a : WalA GF) (γd γm : GName) (c : Nat),
    ⌜…⌝ -∗ (∃ γk A u, …) -∗ (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ … ∗ threadTok }} (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootOkR cfg γ id N dir σ Hs i L D M b ∗ …) }}) ∗
   (□ ∀ … , … bootOkR … (recovery) …))
-- after
  iprop((□ ∀ (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data)
      (M : GMap Loc MemStorNamesRec) (a : WalA GF) (γd γm : GName) (c : Nat)
      (Lk : TLink GF) (Ir : mvcc.KBReal → IProp GF),
    ⌜…⌝ -∗ (∃ γk A u, …) -∗ (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ … ∗ threadTok ∗ (∀ s : ApplyState, Lk.IL s) ∗ (∀ d : mvcc.KBReal, Ir d) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          bootOkR cfg γ id N dir σ Hs i L D M b (Lk := Lk) (Ir := Ir) ∗ …) }}) ∗
   (□ ∀ … (Lk : TLink GF) (Ir : mvcc.KBReal → IProp GF), … {{ … ∗ (∀ s, Lk.IL s) ∗ (∀ d, Ir d) }} …
      bootOkR … (Lk := Lk) (Ir := Ir) … ))
```
`Rw` stays at `TRow.triv` in all four: the server's link can carry what T10's row would (13.10.4).

*Monotone, axiom by axiom.* For each of the four, the new statement at `Lk := TLink.triv`,
`Ir := fun _ => True` gives the old one:
- the premises `∀ s, True` and `∀ d, True` are free;
- `consInv γA Rw TLink.triv ⊣⊢ consInv γA Rw` (the extra `∗ True`);
- `metaTMR … True m ⊣⊢` today's `metaTMR … m`;
- `HmetaSnap` at `Ir' := True` is today's.

So new ⊢ old. The axioms claim more, and each needs review (c), the fresh in-depth review, again. The only extra
claim is generality: in `Lk`/`Ir`, and in `HmetaSnap`'s `Ir'`.

**13.10.3 What each new claim says of Go** (against review (c)'s §4 crash-point analysis, at the pin `d60ae0595`).
- **`#Hcons` at `Lk`, from `∀ s, Lk.IL s`: nothing of Go.**
  - `bootstrap` allocates the apply protocol's invariant (`consInv_alloc`/`consInv_allocR` under `bootstrapBackend`)
    at `⟨0, m0.1, 0, false⟩`, then reaches `Hthr`'s `⟨m0.1, m0.1, 0, false⟩` (the consistent index loaded,
    `bootstrap.go:316/324`). It puts the caller's resource there at that state.
  - None of `bootstrap`'s steps moves the state except the protocol's own steps. Those only frame `Lk.IL`, and only
    at states the caller has covered (`∀ s`).
  - The allocation lemmas are already generic in `Rw`. Framing makes them generic in `Lk`.
- **`Hnew`'s `Pk` at `Ir d`, from `∀ d, Ir d`: nothing of Go.**
  - The boot backend's batch-lock resource is made at `boot_create`, from the open's fresh-names update.
  - The hooks of `bootstrap`'s own commits (its two write-backs, `bootWB`) close it. Each hook only frames `Ir`
    (`metaTMR`'s new conjunct), and none of them reads it.
  - The restart's first conjunct opens one backend (`σ.b ≤ i`: no `.snap.db`).
  - The recovery conjunct knows from its premise `i < σ.b` that the `.snap.db` backend is the final one, so the
    proof gives `Ir d` to that open alone. A backend `bootstrap` closes (the old one in the recovery) gets
    `fun _ => True`, and a closed backend's `Pk` comes back anyway (`backend.Close.spec`'s `bStopView`).
- **`HmetaSnap`'s `∀ Ir'`: nothing of Go.** The meta reads (`applyMetaAt`) read the hook keys under the batch lock's
  token. They open `Pk` and frame its row, so they hold at every row.
- **Where Go is checked: the server's instance.** The instance (13.10.4) is the server's untrusted proof, and it is
  in no axiom. It must prove what (c)'s §4 checks:
  - the KV at the stored index is the image of the committed prefix through it (crash points 1-4);
  - an entry with no KV write is the identity (Q3);
  - the boot window's commits re-store `m0.1` (the post-lock hook is installed at `server.go:410`, after `mvcc.New`
    at `:367`).

  If the instance were wrong, `kbIcLaw_srvICF` would be unprovable, not the axioms false.

*The fresh reach scan.* A VM full build of this branch, then `etc/tcb-report.py` with a scratch collection
(`roots .`, `axioms ^$`, one `nomention` per name; not committed). Results: 13.10.6.

**13.10.4 The server's instance** (untrusted, server-internal: new definitions beside `KVStoreApi`'s, none of them in
an axiom's text).
```lean
/-- (d6 §13.10) The names the server's link and row need that do not exist at `bootstrap`: the KV mirror's
names, the KV model's names and the raft log's start (`ReadNames`' `kv` and `raft.pre`/`raft.ai0`; `raft.raft`
is `bootstrap`'s own `γ`). First-order, so a `dghostVar` agrees on them without a later. -/
structure SrvLate where
  γs : KVSNames
  γk : KVNames
  pre : List EntryModel
  ai0 : w64
-- (obligation) `Pos.Countable SrvLate` (KVNames holds `apply.Chain`, `mvcc.Log`, `IdNames`; if one has no
-- instance, pin their `GName`s here and the data by a second `dghostVar`)

/-- The late slot: unpublished (`none`, its halves in `consInv`'s link and with the server, until `NewServer`
publishes), or published for good. -/
def latePub (γw : GName) (nm : SrvLate) : IProp GF := dghostVar γw DFrac.discard (some nm)

/-- B2's link (13.5's `ixLink`) at the published names. -/
def ixLinkAt (γ : SrvRaft) (nm : SrvLate) (s : ApplyState) : IProp GF :=
  iprop(∃ (pd : Option (List mvcc.Change)) (A : List EntryModel),
    ghostVar nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk A, pd) ∗ srvRLogLb ⟨γ, nm.pre, nm.ai0⟩ A ∗
    ⌜(uint.Z s.eff ≤ uint.Z nm.ai0 + A.length ∧ uint.Z nm.ai0 + A.length ≤ uint.Z s.p) ∨
     (s.pending = true ∧ uint.Z nm.ai0 + A.length = uint.Z s.p + 1)⌝)

/-- The server's `Lk`: the boot arm (half the slot at `none`) until `NewServer` publishes, then the link. -/
def srvLink (γ : SrvRaft) (γw : GName) : TLink GF :=
  ⟨fun s => iprop(dghostVar γw (DFrac.own (1 : Qp).half) none ∨ ∃ nm, latePub γw nm ∗ ixLinkAt γ nm s),
   fun _ => inferInstance⟩

/-- B3's share (13.6's `srvShare`), with the self-reference broken (`∃ Pk'`): the share's half, or the apply
thread's lend token. (As built, 13.12.1 G2: one lend token per backend, no retired arm, no `γx`; built in
`InvApplier.lean` with `shareN := nroot .@ "srvShare"`.) -/
def srvShare (γm : MvccName) (bk : mvcc.KBReal) (γl : GName) : IProp GF :=
  iprop((∃ Pk' : IProp GF, mvccBackend γm (1 : Qp).half (etcdStorage bk) Pk') ∨ token γl)

/-- B3's persistent row of a published backend `bk` (13.6's `srvImgIr`, without `consInv` and `srvRowN`):
the store and the share's invariant, held directly, with no invariant around them, so that the law reads them
with no step. -/
def srvImgIr (nm : SrvLate) (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool)
    (bk : mvcc.KBReal) (γl γx : GName) : IProp GF :=
  iprop(⌜γr.kv = nm.γk ∧ γr.raft.pre = nm.pre ∧ γr.raft.ai0 = nm.ai0⌝ ∗
    kvStoreInv kv γm γr on nm.γs ∗ inv shareN (srvShare γm bk γl γx))

/-- The server's `Ir` for the backend `bk`: pending (half of the backend's flag `γp bk`), or published: the slot,
the retire token, the persistent row. -/
def srvRow (γ : SrvRaft) (γw γl : GName) (γp : mvcc.KBReal → GName) (bk : mvcc.KBReal) : IProp GF :=
  iprop(dghostVar (γp bk) (DFrac.own (1 : Qp).half) false ∨
    ∃ (nm : SrvLate) (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (γx : GName),
      ⌜γr.raft.raft = γ⌝ ∗ latePub γw nm ∗ token γx ∗ □ srvImgIr nm kv γm γr on bk γl γx)
```
A Lean function from fresh names (`γp : KBReal → GName`) cannot be chosen in advance. So the boot backend takes one
name `γp0`, allocated before `bootstrap` (`fun _ => γp0`). A snapshot backend is opened through `HmetaSnap`'s
`∀ Ir'`, either at a fresh `γp'` of its own or directly in the published arm.

- **Before `bootstrap`** (in `NewServer`'s proof):
  - allocate `γw` at `none`, whole: one half gives `∀ s, (srvLink γ γw).IL s`, the server keeps the other;
  - allocate `γp0` at `false`, whole: one half gives `∀ d, srvRow … d`, the server keeps the other;
  - pass `Lk := srvLink γ γw` and `Ir := srvRow γ γw γl (fun _ => γp0)`.
- **Publication** (in `NewServer`, once `mvcc.New` (`:367`), the KV mirror and the raft names exist; before
  `start`). No `Pk` is needed.
  - Open `consInv` (`applyN`). Its link is in the boot arm, and the server holds the slot's other half, so it
    updates the slot to `some nm` and discards it.
  - Close `consInv` with `ixLinkAt γ nm s0`:
    - `s0 = ⟨m0.1, m0.1, 0, false⟩`, by agreement with `Hthr`'s half, since no apply has run;
    - the mirror's eighth at `kvModel nm.γk A`, from the apply side's quarter (13.5);
    - at a first start, `A = []` and `0 ≤ ai0 ≤ m0.1 = 0`;
    - at a restart, `A` is the prefix of the image premise (`bootstrapRestartContract`'s `∃ γk A u`, which the
      server supplied), with `ai0 + |A| = i = m0.1`.
- **The boot backend's row is published at its first `writes_done`**, the server's wand that re-closes `Pk`.
  - The wand holds the old `metaTMR … (Ir d)`, with the pending half, from the post-lock hook's open.
  - It flips `γp0` with the server's kept half (to `true`, discarded).
  - It closes `Pk` with the published arm, which it can build now: `latePub`, a fresh `token γx`, and
    `□ srvImgIr …`, with the share's invariant allocated at this point.
  - Before this first `writes_done`, no apply write has reached the backend. Under (O5) the close runs before
    `End`'s `Unlock`, so no commit sees an apply write while the row is pending.
- **F1, as built (13.12.1 G2: superseded the retire token).** One lend token per backend: `AEnv.onBe` (and
  `snapE`) take the new backend's `γl`, allocated fresh (`token_alloc`) right after `Restore`. The old backend's share
  invariant stays in its lent arm for good (`Restore` lends it; its law there is (2b)'s retired case). `kvBk` keeps
  13.6's form (`mvccBackend E.γ ½ B (E.Pk B) ∗ token E.γl`). Where the invariant lives (G1): allocated where `kvBk` is
  built (`srvShare_alloc`: `NewServer`/`NewServerR` after `mvcc.New`; `srvSnapApplied_of_walk` after `Restore`), kept
  in `srvBeOwn` beside the current backend until the row is published (then into `srvRow`, not built yet).
- **Joining the halves, as built** (the apply thread's whole-share windows: `Restore` at `server.go:1106`, the
  merged snapshot's freeze, which `mvccImage_snapshot.law` takes at the whole share, and the stop's `Cleanup`).
  - The apply thread's half is at `E.Pk B`, and the invariant's at some `Pk'`.
  - A proved mvcc law joins them, `mvccBackend_join.law : mvccBackend γ q1 B P1 ∗ ▷ mvccBackend γ q2 B P2 ⊢
    ◇ mvccBackend γ (q1+q2) B P1`: the second share's `Pk`-dependent parts are persistent facts the first carries, and
    its token and fragment are timeless, so no `hookP` agreement and no credit are needed (`srvShare_lend`).
  - The freeze gives the half back (`srvShare_return`), finding the invariant lent by `mvccBackend_excl.law :
    mvccBackend γ 1 B P ∗ ▷ mvccBackend γ q B' P' ⊢ ◇ False`.
  - Both are new (untrusted, proved) mvcc API laws (`SnapLaws.lean`, `ApiResults.lean`), ledgered with B3.
- **T10's row.** `Rw` can stay at `TRow.triv` for good. `ixLinkAt`'s published arm may also carry `srvImgRowM on
  γr` at `(eff, p)` (timeless), the row T10 step 3 (A) stopped on.

*`kbIcLaw_srvICF`, sketched.* At `⊤ ∖ ↑γ.db.ns ∖ ↑cmtN`, given `obsInX S X` with `W = mvccW d.gx`,
`Pk = batchLockInv γA' (metaTMR cl π γB P (srvRow … d))`:
1. Split `Pk`: `metaIs S mm`, the term rows, `token γA'.pend` and the row.
2. **If the row is pending** (`γp0`'s half at `false`), no apply write has reached the backend since its open. That
   is (2b)'s boot window and restore window, with R1-c1's boot facts; F2 applies there.
3. **If the row is published:** `latePub γw nm`, `token γx` and `□ srvImgIr nm kv γm γr on d γl γx`.
4. Open `consInv` (`applyN`). The law's proof captures `inv applyN (consInv γA Rw (srvLink γ γw))`:
   - for a snapshot backend, from `isServer` in `applySnapshot`'s open, where the server supplies `kbIcM`;
   - for the boot backend, as the wand premise of the future crash-mode `bootstrap` (13.10.5).

   Then:
   - refute `pending = true` by `token γA'.pend` (13.1), so `stOk` holds;
   - the link is in its published arm, because `latePub γw nm` refutes its boot arm's `dghostVar γw ½ none`. It is
     at the same `nm` (`dghostVar` agreement), with its first disjunct `eff ≤ ai0 + |A| ≤ p`;
   - `mm.1 ∈ [eff, p]` by `commitOk`, and the floor by `consInvAt`;
   - for a retired backend (`γA'.ph` not the current one), use `retiredInv`'s mirror instead (F2's case, (2b)).
5. Open `kvsN` (from `kvStoreInv kv γm γr on nm.γs`): `mvccState γm σ`, and the mirror's half at `(σ.log, σ.pending)`.
   With the link's eighth, `σ.log = kvModel nm.γk A`.
6. Open `shareN`:
   - the share arm gives `mvccBackend γm ½ (etcdStorage d) Pk'`;
   - the lent arm is (2b)'s;
   - the row's `token γx` refutes the retired arm (`token γx`).
7. Apply `mvccImage_commitE.law` at `kv`, `γm`, `σ` and `Pk'`, with `mvccW d.gx` from `obsInX`. It gives
   `σ.pending = none` and `□ mvccImage S σ.log σ.crev u`.
8. `imageRestAt` from `rbOwn`/`hkOwn`, `bkTermRow` from `metaTMR`, and `confRowW`, as 13.6.
9. **The close:** put back `mvccState`, the mirror's half and the share, each invariant unchanged, and the link's
   state untouched. `obsInX S X` comes back as it was: the row's `token γx` and its persistent part are framed.

**13.10.5 Open questions.**
1. **The boot backend's law needs a crash-mode `bootstrap`.**
   - All four axioms open the boot backend in plain mode (tag `none`), so they ask no law of it.
   - A crash-mode restatement (`openbackend-crash.md`'s crash instance, reached through `bootstrap`) must take the
     server's law as a premise from the caller. Shape: `□ ∀ γA γB, inv applyN (consInv γA Rw Lk) -∗ kbIcLaw γB P
     (W γB) (Pk γB) IC`, which `bootstrap` applies after it allocates `consInv`.
   - That is the next restatement, written over this section's parameters.
2. **Which `ρo`/`SrvRaft` the certificate names.**
   - B4-R's `srvICF γ ρo D0` names the request names `ρo`, which the server makes after `bootstrap`.
   - The published `nm` must agree with `ρo.kv`/`ρo.raft`. Either `srvICF` takes its names from the slot
     (`∃ nm, latePub γw nm ∗ …`), or B4-R fixes `ρo` before the member's `bootstrap`.
   - This is for B4-R's owner.
3. **`Pos.Countable SrvLate`** (13.10.4's obligation), or the split pin.
4. **The pending arm's content** is (2b)'s: the boot window's and the restore window's certificate, with F2's
   concurrent commits (below).
5. **`mvccBackend_join.law`**, a new mvcc API law, proved through `hookP`'s agreement; ledgered with (2b).

**(2b)'s notes: F2 folded in** (review (b), `b1-b-server.md`, F2).
- **The lent windows overlap real concurrent commits.** In those windows the apply thread holds the share whole and
  `srvShare` is in its lent arm. So (2b)'s law needs a route that does not use the half share.
- **The concurrent commits during `applySnapshot`:**
  - between `s.bemu.Lock()` (`server.go:1072`) and the old backend's `Close` (`:1151-1159`), the old backend's timer
    still commits (`backend.go:477-478`);
  - `lessor.Recover` commits on the new backend before `Restore` (`server.go:1096-1099`, the comment at
    `:1087-1091`).
- **The concurrent commits during the merged-snapshot freeze:** the timer, the compaction goroutine
  (`kvstore_compaction.go:56-90`) and the storage-version monitor (`adapters.go:78-84`; `bemu` is not write-locked
  there).
- **What the law can use there:**
  - After the swap the old backend is retired (`retiredInv`), and once the new file is renamed into place a restart
    no longer reads its data.
  - Before `Restore` the new backend holds the snapshot's image (the restore window's pending row).
  - Under 13.10's row both are pending-arm or retired-backend cases, which (2b) states. Neither needs the share.
- **A risk to building (2b), not to soundness:** the axioms are generic in the mode and in `Pk`.

**Line numbers corrected per reviews (b) F3 and (c) §5** (etcd at the pin `d60ae0595`, checked):
- `readTx.reset()` is `batch_tx.go:397`; `:391` is the deferred rollback goroutine;
- the next read transaction begins at `:404`;
- the timer's commits are `backend.go:474` (`CommitAndStop`) and `:478` (`Commit`);
- `ForceCommit` is `:380-382`, and `Snapshot` starts at `:384`.

13.3 and 13.8 are corrected in place.

**13.10.6 The reach scan.**
- **How it was run.** A VM full build of this branch at `ee2fe96a21` (`origin/lean` merged; this section's edits are
  notes only): 73919 jobs, exit 0, 1337 s. Then `etc/tcb-report.py` on the VM with a scratch collection: `roots .`,
  `axioms ^$`, one `nomention` per name, bare names. A first run under `etcdserver.`-prefixed names matched nothing,
  because these names are in `Perennial.EtcdGrove`, the slip 13.8 also made. The collection was not committed.
- **The result: 79 (axiom, name) pairs.**

| name | axioms mentioning it |
|---|---|
| `bootOk` | `bootstrap.wp_proofOne`, `wp_proofUnserved`, `wp_proof_dist` |
| `bootOkR`, `bootstrapRestartContract` | `bootstrap.wp_proofRestart` |
| `consInv`, `consInvAt`, `TRow`, `applyThread`, `metaTMR`, `batchLockInv`, `applyMeta`, `applyMetaAt`, `clusterApplyRest` | the four `bootstrap.wp_proof*` |
| `backend.newPostK` | the three first-start ones (the restart's `Hnew` is `bootNewPool`) |
| `srvMetaSnap`, `kvStoreInv`, `bootBackendRows`, `bootBackendRowsR` | **none** |
| `apply.kvBk`, `api.mvccBackend` | `leaseTimeToLive`, `rangeStream`, `NewPeerHandler_dist`, `Serve_dist` (as 13.7) |
| `backend.isBackend` | the 27 of 13.7 |

- **What it settles:**
  - **The restatement reaches exactly the four `bootstrap.wp_proof*`.** Every name 13.10.1-2 changes (`consInv`,
    `metaTMR`, `bootOk`, `bootOkR`, `bootstrapRestartContract`) is mentioned by these four and by no other axiom.
  - `srvMetaSnap`'s `∀ Ir'` and the two `specSnapM` premises reach no axiom, so the snapshot path's change is
    axiom-free.
  - `TLink` is new and reaches only through `consInv`.
  - The server's instance (13.10.4: `SrvLate`, `latePub`, `ixLinkAt`, `srvLink`, `srvShare`, `srvImgIr`, `srvRow`)
    is in no axiom's text, by construction.
  - `kvBk`'s four are unchanged from 13.7. With F1 fixed by the retire token, `kvBk` keeps 13.6's form, so its
    review is 13.7's.
  - `kvStoreInv` is reached by no axiom under that name. The client axioms reach `kvStoreInvG` (13.7).

**13.10.7 As built** (2026-12-05, branch `bootlk/2026-12-05`; review (c2)'s D1/D2 fixes and coordinator-E's `bootEnded`
guard; ledger "the boot posts take the server's link and row, as built", proposed). 13.10.1-2's texts with three
changes; the rest (the `∀ Ir'` of `HmetaSnap`/`srvMetaSnap`/`specSnapM`, `metaTMR`'s plain `∗ Ir`) is as 13.10.1.

- **D1, the link's boot part and the `bootEnded` guard** (`InvApply.lean`). 13.10's premise `∀ s, Lk.IL s` is one
  resource, while the boot moves `consInv`'s state after allocating it (`ci_reset_au`, the loads, the boot swaps), so
  `consInv ∋ Lk.IL s` was unprovable at the boot's later states. As built:
  ```lean
  structure TLink (GF : BundledGFunctors) where
    B : IProp GF                      -- the boot part: state-free, what the axioms' premise gives
    IL : ApplyState → IProp GF        -- the steady part, from the boot's end on
    tlB : Timeless B
    tl : ∀ s, Timeless (IL s)
  abbrev TLink.triv : TLink GF := ⟨iprop(True), fun _ => iprop(True), inferInstance, fun _ => inferInstance⟩
  def consLk (γ : ApplyNames) (Lk : TLink GF) (s : ApplyState) : IProp GF :=
    iprop(Lk.B ∨ (bootEnded γ ∗ Lk.IL s))
  def consInv (γ : ApplyNames) (Rw : TRow GF := TRow.triv) (Lk : TLink GF := TLink.triv) : IProp GF :=
    iprop(∃ π l s mi w, ghostVar γ.cur ½ π ∗ (consInvAt (γ.withPh π) s mi w ∨ consFrozen (γ.withPh π) s mi w) ∗
      consRest (γ.withPh π) l (ciEff (γ.withPh π) s.k) ∗ □ Rw.IR s.eff s.p ∗ consLk γ Lk s)
  ```
  The boot thread's `bootTok γ` refutes `bootEnded γ`, so while it is held the right arm is impossible and any move
  keeps `consLk` (`consLk_move`). The boot-only movers take the token and give it back (`ci_reset_au`,
  `rs_wp_ci_reset`; `ci_swap_bootR` passes its own); `ci_load_store_au`/`ci_get_au`/`wp_ci_getAt`, shared with the
  runtime's `wp_ci_get`, take a frame `M` with `lkMove γ Lk M` (default `M := True` at `TLink.triv`,
  `lkMove_triv`; the boot passes `M := bootTok γ`, `lkMove_boot`). `consInv_alloc` takes `Lk.B`.
- **D2, the row at the open's names.** `Ir : backend.BNames → IProp GF`, premise `∀ γB, Ir γB`, held as
  `metaTMR … γB d.P (Ir γB)` inside `Hnew`'s `fun γB` (13.10.1 had `Ir d`, naming `d.be` before the open returns it).
  `snap_create`, `hooksOk_server_fut`, the hooks and `snapOpenK` take `Ir`. `bootstrapBackend`'s restart arm splits on
  the opened index against the snapshot's before the first open (`Ir0`/`IrN`): the row goes to the first open when
  it is kept, to the recovery's otherwise; `recoverSnapshot.specAt`'s torn revival opens at `fun _ => True` (its
  outcome returns no backend, and the revival's wand is separate from the main recovery's, so both could not take
  the one premise).
- **The four statements, as built** (premise `Lk.B`, not `∀ s, Lk.IL s`):
  ```lean
  -- bootstrap.specOne, specDist (specUnserved: the binders before `(addrs)`, the premises after `wal.bootRes cfg`)
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
  …
  {{ isPkgInit … ∗ … ∗ srvTermPos γ.cl ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        bootOk cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
          (bootGo.dir U cfg.InitialClusterToken') b (Lk := Lk) (Ir := Ir) }}
  -- bootstrapRestartContract, each conjunct
  □ ∀ … (γd γm : GName) (c : Nat) (Lk : TLink GF) (Ir : backend.BNames → IProp GF), …
    {{ … ∗ threadTok ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }} (App (Val (@! bootstrap)) (Val #cfg))
    {{ …; threadTok ∗ (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          bootOkR cfg γ id N dir σ Hs i L D M b (Lk := Lk) (Ir := Ir) ∗ …) }}
  ```
  `bootOk`/`bootOkR`: `(Rw := TRow.triv) (Lk := TLink.triv) (Ir := fun _ => iprop(True))`, `#Hcons` at
  `consInv γA Rw Lk`, `Hnew` at `metaTMR γ.cl γA.ph γB d.P (Ir γB)`, `HmetaSnap` `∀ Ir'`.
- **Proved in place, at the parameters**: `bootstrap.spec` (`bootstrap.wp_proof`), `bootstrapBackend.spec`/`specRestartAt`,
  `recoverSnapshot.specAt`, `bootstrap.specRestartBranchAt`/`specRestartRecoverAt`, `bootOk_of_parts`,
  `bootOkR_of_parts`, `bootRestart.okR`, `walFromSnap_wp`, `bootMetaAt_gate`. `bootstrap.specOne_of_spec` and
  `bootstrapRestartContract_of_core` (with `kept_of_core`/`recover_of_core`) derive the new texts; the crash
  contract's `bootstrapCrashContract.*_of_core` use the cores at the defaults. Every user of an axiom is at
  `TLink.triv`, `fun _ => iprop(True)` (`etcdstart.BootOne`/`BootBridge`/`BootUnserved`, `dist.BootDist`,
  `NewServerRAt.bootstrapAtR_of_restart`).
- **Checks** (VM, at this commit's parent): full build exit 0 (73949 jobs); `etc/tcb-report.py --check` exit 0 (309
  axioms, 0 `sorry`s, 61 opaques, as the baseline); `etc/tier-check.py --check` and `etc/bounds-check.py --check` ok.
- **Reach** (`etc/tcb-report.py` with a scratch collection, `roots .`, `axioms ^$`, one `nomention` per changed name:
  `consInv`, `consLk`, `TLink`, `metaTMR`, `bootOk`, `bootOkR`, `bootstrapRestartContract`, `srvMetaSnap`,
  `bootBackendRows`/`R`/`RAt`, `bootBackendNew`, `snapOpenK`, `recSnapPre`, `lkMove`; not committed): 21 pairs, all
  four `bootstrap.wp_proof*` and no other axiom. `wp_proofOne`, `wp_proofUnserved`, `wp_proof_dist`: `consInv`,
  `consLk`, `TLink`, `metaTMR`, `bootOk`; `wp_proofRestart`: those with `bootOkR` and `bootstrapRestartContract` in
  place of `bootOk`. `srvMetaSnap`, `lkMove`, `snapOpenK`, `recSnapPre` and the `bootBackend*` rows reach none.
- **Reviews:** (c2b) re-check of D1/D2 as built (`notes/axiom-review/b1-c2b-recheck.md`) and (g) the `bootEnded` guard
  and every other deviation (`b1-g-guard-deviations.md`): the four axioms survive. Signed off to land alone, ahead of
  B1 (coordinator-E, #50 7445634145).
- **Open item for B2's proof (not trust; review (g)):** `lkMove γ srvLink True` is false as stated (`∀ s s'`), since
  `ixLinkAt` depends on `eff`, `p` and `pending`. `ci_load_store_au` changes only `k`, and the runtime reaches it after
  a snapshot swap's `SetBackend`. So once the server's link is in place, `wp_ci_get` needs a narrower mover that only
  changes `k` (e.g. `lkMoveK γ Lk M := □ ∀ s k, M -∗ consLk γ Lk s -∗ M ∗ consLk γ Lk {s with k}`).

**13.11 As built: (O5), (W-real) and B1** (2026-12-05, branch `imgrow5/2026-12-05` off `bootlk/2026-12-05`; ledger
"(O5), (W-real) and B1 as built"). The texts are 13.2-13.4's verbatim, but `kbIcLaw`'s and `certK_get`'s mask written
`(⊤ \ ↑γ.db.ns) \ ↑cmtN` (the mask notation does not parse a second `\`; the same set). Not in this stage: B2/B3, the
server's late slot, the half share `kvBk`, the server's law (`kbIcLaw_srvICF`).

- **(O5).** `Txn.End.contract`'s write arm takes `(|={⊤}=> P ∗ Z)` and returns `Z`; `mvccTxn_leaseDelete.law`'s
  restated `End` the same. Inside mvcc the update flows through `watchableStoreTxnWrite.End` and
  `metricsTxnWrite.End` (`txnEndPreH γ kind Zu`, `txnEndXPost kind G R Zu`, default `True`) to `storeTxnWrite.End`,
  which runs it after the caller's step(s): with a change after the bump (`currentRev++`), on the no-change path before
  `Unlock`; `hookP_agree_lc2` stays at entry and `HPPw` is applied to the `P` the update gives. Callers at `Z := True`:
  txn's `end_write`, `lessor.Revoke`, the API wrappers (`EndApi`, `LeaseDelApi`, `RoTxnApi`, `WatchTxnApi`,
  `WriteViewApi`), mvccfull's `endCb_txnEnd` and its read `End`s, `ReaderSpecs`' readers' statements.
- **(W-real).** The commit specs' posts return `(if win then W ∗ Qw else W)` and no `bView`. The move happens in
  `unsafeCommit`'s proof after `readTx.reset()` and before `batchTx.commit` (Go: under `readTx.Lock()`,
  `batch_tx.go:376`, after the reset `:397`, before the commit `:400`, so before `certK_get` too):
  - `rtCm_win_move` (`ReadSide.lean`): `cacheInv` opened (the window open, by `rtCm`'s half of `γ.cur`), the clients'
    half taken, `view_upd3` to `L'`, the caller's wand applied (`W ∗ Qw`); `γ.cur` advanced to `((ver, idx + 1),
    false)`, fresh in the marks (`fresh_next_idx`), and `cacheInv` closed on its no-window side. What is left of
    `readTx.mu`'s ghost state is `rtCmV` (`rtCm` without the readers' quarter, `γ.cur` already advanced).
  - Out of a window, `rtCm_viewOut` takes the readers' quarter out (pinned to the batch lock's `Lb`). Both cases:
    `rtCm_prep`, `rtCmX`.
  - After the commit, `rtRes_cm_closeX` (`rtRes_cm_closeV` in a window: no `cacheInv` open, the new interval and the
    history as in `rtRes_cm_close`'s window case, `cacheValid` at `idx + 1` by the poison mark at `idx = 0`).
  - `obsIn_win`, `armStep_win` and `cached_cmtMask` deleted (`RegWindow.lean` now holds the frame's lemmas).
  - `Unlock`'s `bu_commit` gets `W ∗ Q` from the commit (`icases HWc $$ Hbv2` gone); `Commit` and `run` drop the post's
    `True`.
- **B1.** `obsInX`, `obsIn_eq`, `kbIcLaw` (an update at the commit point's mask, the inputs given back), `certK`'s
  frame-split left disjunct, `certK_get` an update at that mask, `kbIcLawOld` and `kbIcLaw_old_new` (old ⊢ new).
  - The frame (`unsafeCommit`): `obsInX γ P W Pk st'.S (dlR P st'.dl) ∗ obsRest γ P st'` (`RegWindow.lean`), so the
    certificate input is `certK`'s left with `⟨.rfl, .rfl⟩` and the arming step is `armStep_of_obsIn` through `obsIn_eq`.
    `obsInX_of_lock` builds it from `W`, `Pk`, the batch lock's quarter at the logical view the commit leaves, the
    thinness, `trkSide` and `fkHalf`.
  - **The surprise: the way back pins two witnesses.** `obsInX` hides two existentials, `viewAtD`'s logical view and
    `rbOwn`'s pending flags, and the law's update may hand back other witnesses. `lock_of_obsInX` pins the first by
    the readers' quarter (kept outside the frame), and `obsRest` keeps `rbSide`'s way back as a wand
    (`rbSide_own_split`, `TrackedLemmas.lean`): `rbSide`'s authority `γ.rbk`, kept in the wand, agrees with both the
    lent and the returned part (`rbEls_auth`), so the returned flags are the lent ones and `rbSide`'s fact on idle
    buckets holds again.
  - The backend's users of the law, `CommitK.lean:114`/`:269` (`imod certK_get`), build unchanged; `NewAlloc.lean:559`
    passes it opaquely.
- **Not enforced by the spec text (as reviewed):** `End`'s spec does not say *when* it runs the caller's update; the
  proof runs it after the bump, which the server's row needs, but a caller cannot rely on the timing from the text.
- **Checks.** VM full build of `ba4300bb10` exit 0 (73997 jobs); `etc/tcb-report.py --check` exit 0 (309 axioms, 0 `sorry`s, 61 opaques: the baseline, unchanged); `etc/tier-check.py --check` ok (202 known), `etc/bounds-check.py --check` ok (379). Reach (`etc/tcb-report.py` on the VM, a scratch collection `roots .`, `axioms ^$`, one `nomention` per name; not committed): 81 pairs, exactly the 27 axioms of §13.7 (`EtcdServer.{leaseTimeToLive,monitorStorageVersion,rangeStream}`, `auth.NewAuthStore`, the four `bootstrap.wp_proof*`, `etcd_dist.{NewPeerHandler,RequestProgress,Serve,Watch}_dist`, the 15 `etcd_dist.authd.*_dist`), each mentioning `kbIcLaw`, `obsInX` and `isBackend`; `obsIn` (no longer in `kbIcLaw`'s text), `kbIcLawOld`, `obsRest`, `certK`, `cmtCert`, `Txn.End.contract`, `mvccTxn_leaseDelete.law`, `batchTxBuffered.{commit,unsafeCommit}.spec`, the three internal `End` specs, `txnEndPreH` and `txnEndXPost` reach none. As expected (§13.7-13.8): `obsInW`'s place in the 27 is taken by `obsInX`.

**13.12 As built: B2's link and its moves at the protocol's level (first part of B2), and where B2/B3 stop**
(2026-12-06, branch `imgrow6/2026-12-06` off `origin/lean` `4771c84175`; ledger "B2's link and the narrower mover, as
built"). **START HERE for the rest of B2/B3**, after the update below. Lean-first, untrusted: no axiom's text, statement, `sorry`, opaque or
premise changes; every caller is still at `TLink.triv`.

- **The narrower mover** (13.10.7's open item; `InvApply.lean`). `lkMoveK γ Lk M := ∀ s k, M ∗ consLk γ Lk s ⊢ M ∗
  consLk γ Lk {s with k}` (a `Prop`, like `lkMove`), with `lkMoveK_of_lkMove`, `lkMoveK_triv`, `lkMoveK_boot` and
  `lkMoveK_of_IL` (a link whose live part does not read `k` moves with `M := True`). `ci_load_store_au`, `ci_get_au`
  and `wp_ci_getAt` take `hM : lkMoveK γ Lk M` (was `lkMove`); the boot callers pass `lkMoveK_boot`
  (`bootstrapBackend`, `recoverSnapshot`). The runtime `wp_ci_get` takes `(Lk) (hM : lkMoveK γ Lk True)`, default the
  trivial link, so its callers are unchanged and the server passes `lkMoveK_srvLink`.
- **The link's steps** (`InvApply.lean`). `lkStep γ Lk R s s' := R ∗ consLk γ Lk s ⊢ consLk γ Lk s'` (an `abbrev`),
  `lkStep_triv`, `lkStep_of_IL`. The apply thread's state movers take one, default the trivial link: `hook_set_au`,
  `skip_doneR`, `ci_advance_au` at `R := True`; `writes_doneR` at a caller's resource `R`, a new premise (`writes_done`
  passes `True`); `wp_ci_hookSet`/`wp_ci_advance` pass `(Lk, hL)` through. Before this, they closed `consInv` at
  `consLk_triv`, so only at the trivial link.
- **The server's link** (new defs module `etcdserver/SrvLink.lean`), 13.10.4's with the boot part of 13.10.7:
  - `SrvLate` (`γs`, `γk`, `pre`, `ai0`) with `Pos.Countable` (13.10.5's obligation 3, closed: instances for
    `lease.Mode`, `apply.Chain`, `IdNames`, `KVNames`, `KVSNames`, by left inverses); `latePub γw nm`;
  - `ixLinkOk s e := (eff ≤ e ≤ p) ∨ (pending ∧ e = p + 1)`, `ixLinkAt γ nm s` (13.5's `ixLink` at the published
    names);
  - `srvLink γ γw := ⟨dghostVar γw ½ none, fun s => ∃ nm, latePub γw nm ∗ ixLinkAt γ nm s, …⟩`. **Deviation from
    13.10.4:** its live part has no `½ none` arm; as built (13.10.7) the boot part `B` is that arm, and `consLk`'s
    left disjunct keeps it until publication.
  - Moves: `lkMoveK_srvLink` (any `k`); `lkStep_srvLink_hook`, `_skip`, `_advance`; `_doneBumped` (the close after a
    bump: the link in its pending disjunct, `k = p + 1`); `_relink` (re-link to another committed prefix of the same
    KV model, the shape of Q3's close).
  - `srvLink_publish` (the server's `½ none` + `consLk` + `bootEnded` + `ixLinkAt` at the state `|==>` the link live
    at `nm` + `latePub`), `srvLink_B_pub`, `srvLink_open` (with `latePub γw nm`, the link at `s` is `ixLinkAt γ nm s`,
    with a way back at any state: the law's step 4).
- **Not built, and why.**
  1. **The server's instance** (13.10.4's "before `bootstrap`" and publication, the server's `consInv` at `srvLink`
     in `isServerCI` and the ~70 `consInv γ` mentions of the server's proofs, the apply loop passing the steps, `stq`
     from a quarter to an eighth, the bump in `au_end_tie` opening `consInv`, `ci_swap_auR` at the snapshot's prefix,
     the restart's publication from `bootstrapRestartContract`'s `∃ γk A u`). Mechanical once the questions below are
     settled, but large (every runtime mover's caller).
  2. **A design question in Q3 (13.5): skipped entries leave the prefix behind `p`.** `skip_doneR` moves `p` and not
     `eff`, and `ixLinkOk`'s first disjunct lets the prefix's end `e` stay anywhere in `[eff, p]`. So at a later
     non-bumped close (`writes_doneR` at `i = p + 1`, an entry whose KV step is the identity), the new prefix must reach
     `i` from `e`, which may be below `p`: every entry in `(e, i]` must be a KV identity, not only entry `i` as 13.5's
     Q3 says. Options: (a) `skip_doneR` re-links too (`lkStep_srvLink_relink` at `R :=` the skipped entry's identity
     fact, which its "sound only where no write has happened" premise should give), keeping `e = p` whenever nothing is
     in flight; (b) a link that carries `srvImgRowM` (13.10.4's T10 remark), constant on `[eff, p]`, so the close can
     take any prefix in the range. (a) is the smaller change; it needs the apply loop's skip callers to supply the
     identity fact. Not decided here.
  3. **B3 changes definitions reached by four axioms.** The half share (13.6, 13.10.4: `kvBk` from `mvccBackend E.γ 1 B
     (E.Pk B)` to `mvccBackend E.γ ½ B (E.Pk B) ∗ token E.γl`, a new `AEnv` field `γl`) is reached by
     `EtcdServer.leaseTimeToLive.wp_proof`, `EtcdServer.rangeStream.wp_proof`, `etcd_dist.NewPeerHandler_dist.wp_proof`,
     `etcd_dist.Serve_dist.wp_proof` (13.7, non-monotone; review (b) found them sound, `b1-b-server.md` §3.2). B3's row
     (`srvShare`'s half arm) needs that half, so B3 cannot be built without it. By this stage's rule it needs
     coordinator-E's sign-off on the before/after first. Without B3 the server's `Ir` stays `fun _ => True`.
  4. **`kbIcLaw_srvICF`** needs B3's row (the share) and, for the pending row, (2b)'s windows; and its boot-backend user
     needs the crash-mode `bootstrap` (13.10.5.1). Not started.
- **Checks** (VM, this commit's tree): full build exit 0 (74033 jobs); `etc/tcb-report.py --check` exit 0 (313 axioms,
  0 `sorry`s, 63 opaques: `lean`'s baseline, unchanged); `etc/axiom-tok-check.py --check` exit 0; `etc/tier-check.py
  --check` ok (202 known), `etc/bounds-check.py --check` ok (379). Reach (`etc/tcb-report.py`, scratch collection `roots .`,
  `axioms ^$`, `nomention` of `lkMoveK`, `lkStep`, `lkMove`, `srvLink`, `SrvLate`, `ixLinkAt`, `ixLinkOk`, `latePub`,
  `leaseModeEnc`, `chainEnc`, with `consLk`, `consInv`, `TLink` as controls; not committed): 12 pairs, the controls in
  the four `bootstrap.wp_proof*` (as 13.10.7, texts unchanged); every new or changed name reaches no axiom.
- **A Lean pitfall met:** an auto-param default `by exact lkMoveK_triv γ` resolves `γ` in the caller's context (in
  `NewServer` a `SrvRaft`), so the defaults are written `lkMoveK_triv _`, `lkStep_triv _ _ _ _`.

**13.14 Round (B), step B1 (P1 + (b) + (α) at `KChan.triv`): STOPPED before Lean on two design gaps (2026-12-08, branch
`d6-r2/2026-12-08` @ `42d68bfb08`, (S) + (C) + round 2; coordinator-E's rulings: P1 a `KChan` argument of `envAus`, the KV close
`csContractK`/`cPreK`, Finding 5 (α); ledger 2026-12-08 "d6 Finding 4 closure", Findings 6 and 7). (superseded as START HERE by
13.14.1.)** No Lean changed.
The merged head builds (full build green, 75003 jobs) and `--check` passes (311/0/63, no fingerprint moved:
`/shared/tmp/coord-03/fp-B1-before.txt`). Reading the four KV appliers against the ruled text found two places where it cannot
be proved as the plan assumed, for a reason other than volume, so (per the brief) no threading was started:
- **Finding 6: `LeaseRevoke` builds its end update before the hook.** The plan has every KV applier take `Ch.I x` from the
  hook's output `Q` (through `csContractK`) and feed it to `envAus`'s end builder. `Put`, `DeleteRange` and `Txn` can: since (S)
  they call the builder inside txn's `Q -∗ commitAU …` (`iintro … HQ`, then `HauE`). `applierV3backend.LeaseRevoke` cannot: the
  apply side's lessor contract `revokeClause` (`apply/Contracts.lean`, inside `isApplyLessor`, so inside `backendOptsOk`) still
  has the pre-(S) shape, `csContractA (Pk B) f Pre Q Post` and the live-lease update `auBegin γ σ₀ (winWit … -∗ auEnd γ σ₀ dels
  Y)`, so the applier builds the end (and calls `HauE`) before the call, with no `Q` in hand, and a general `Ch` gives it no
  `Ch.I x` there. (S) reordered `lease.lessor.Revoke.spec` (`Pre ∗ hookRun …`, payload `winWit … -∗ Q -∗ auEnd … (|={⊤}=> P ∗
  Y)`), and `revokeClause_of_lessorInv` weakens that back to the old shape. Options: **(R-a)** `revokeClause` in (S)'s shape,
  the lessor spec's own (text in the ledger, Finding 6): the derivation becomes a pass-through, the applier gets `Q` inside the
  payload, as `Put`. `revokeClause`/`isApplyLessor` are reached by the four §13.7 axioms only (scan below), so no further
  fingerprint moves; but it is axiom-reached text outside the ruled change. **(R-b)** keep `revokeClause`, revoke without the
  channel: then `revokePre` must carry an end builder that needs no `Ch.I`, which the server cannot give at `stq` ⅛
  (`au_end_tie_link` needs the apply thread's half at `pending = true`, only in `Q`): not viable past `KChan.triv`.
  Recommended: (R-a).
- **Finding 7: (α) is false at `DeleteRange`'s context-error commit.** `txn.delAUW` quantifies the commit over `ok : Bool`;
  `ok = false` (the `PrevKv` range read's context error) commits nothing. At that commit `applierV3backend.DeleteRange` must give
  `∃ oc, chainStep backendStep .backend rq log oc ∧ oc.logAfter log = log`, but `backendStep`'s delete case is exactly
  `.applied (commitLog log (delChanges …))` (the apply thread's context is never done), which differs where the range has keys.
  The context error is refuted only by txn's post (`nd = false` in its error arm), after the commit, where the close has already
  run. Options: **(D1)** `delAUW` takes the never-done flag `nd` and the commit argument `⌜ok = false → nd = false⌝` (txn's
  `DeleteRange` proof has it there: its error arm's `nd = false`; text in the ledger, Finding 7). `txn.delAUW` and
  `txn.DeleteRange.spec` are reached by no axiom (scan below): no fingerprint moves, but it is a Spec file outside the binders
  and the KV close. **(D2)** weaken (α) to `⌜pend ≠ [] ∨ ∃ oc, …⌝`-style facts: the server then cannot close an empty
  context-error commit (Finding 5's problem again). Recommended: (D1).
- **Reach scans** (scratch collections, uncommitted; after the full build): `apply.revokeClause`, `apply.isApplyLessor`,
  `apply.mPre`, `apply.revokePre`, `apply.cmpTriple`: the four §13.7 axioms only; `txn.delAUW`, `txn.DeleteRange.spec`: none.
- **Also found (for the implementation, not gaps).** `mPre` is also `cmpTriple`'s (Compaction, a Spec file) and `AuthSteps`'
  precondition: changing it to `csContractK` changes Compaction's Spec text. The ledger text below keeps `mPre` and gives the
  two KV users of it (`deletePre`, `revokePre`) a new `mPreK` (`mPre` with `csContractK`); `mPreAt` (only `putPre`/`txnPre`)
  changes in place. (α) needs `c rq log` in the close, so `csContractK`/`cPreK`/`mPreAt`/`mPreK`/`kvOwnPre` take `rq` (and
  `kvOwnPre` `c`), and each wrapper layer converts the close (`chainStep B c ⊆ chainStep B (.auth on c)`, `.quota c` equal,
  `.capped`/`.corrupt` where they pass to the inner applier). `Ch` explicit after `E` everywhere (no default: a positional
  argument after an `optParam` would land in it).
- **Next.** E's ruling on Findings 6 and 7; then B1 as ruled (with `revokeClause` and `delAUW` per the ruling), the green full
  build and the fingerprint table.

**13.14.1 Round (B), step B1 built: (D1), (R-a), P1 and the KV close with (α), every instance at `KChan.triv` (2026-12-08,
branch `d6-r2/2026-12-08` @ `393f59e9be`; coordinator-E #84 7521333242; ledger 2026-12-08 "d6 round (B) B1 built").
(superseded as START HERE by 13.14.2.)** Full build green (75003 jobs); `--check` (no `--update`) moves exactly the four §13.7 axioms, no axiom, `sorry` or opaque
added (`/shared/tmp/coord-03/fp-B1-after.txt`; table in the ledger entry).
- **Commits.** `63f803fe5b` (ledger, before the edit), `054a276879` (D1: `txn.delAUW … nd …`, `⌜ok = false → nd = false⌝`),
  `fc2a8effb5` (R-a: `revokeClause` in `Revoke.spec`'s (S) shape; `revokeClause_of_lessorInv` a pass-through; `LeaseRevoke`
  closes inside the end update), `393f59e9be` (P1 + (b) + (α)).
- **What is built.** `KChan`, `KChan.triv`, `csContractK`, `cPreK`, `mPreK` (`apply/Chain.lean`); `envAus E Ch`; `kvOwnPre v3 E Ch c
  rq log`, `mPreAt E Ch c a info rq log T` (in place); `deletePre`/`revokePre` over `mPreK`; `Ch` explicit after `E` through
  `applierTriples`, `applierSpec`, `backendOptsOk`, `backendIs`, `applierSpecW`, `baseAuth`, `uberIs`, `uberOwn`, `applierFor`,
  `applyKV` and the apply-internal wrappers; 62 Spec files take the binder (plus `txn.DeleteRange`'s `nd`). The four KV appliers
  take `Ch.I x` from the close inside the commit's payload, feed it to the end builder, and give the close `Ch.O pend x` with
  (α); the wrappers convert the close with `chainStep c ⊆ chainStep (.auth on c)` (and `.quota`, `.capped`; a rejection drops
  it, `csContractK_to_A`); the component writers get `csContractA` back. Server: `apply.KChan.triv` everywhere (`envAus_tie`,
  `bkToks_srv`).
- **Adjustment beyond the ruled list (no ruled text changed).** `bkToks` (`Apply.specRec`'s premise, Proof dir) carries the same KV
  close (`bkToks v3 E Ch c rq log …`), since `kvOwnPre_of_toks` must produce `kvOwnPre`'s `cPreK`. No sixth ordering gap.
- **Checks.** Collections `d6-a5-link`, `d6-4a-metaTMR`, `d6-a2-srvShare`, `d6-C-pf` match; tier ok (191), gen-init ok (333),
  bounds ok (379).
- **Left.** E's review of the four moves (with (R-a)) and `--check --update` on approval; then (B)'s next steps: the server's
  channel `srvChan` in place of `KChan.triv` (`au_end_tie_link` through `envAus_tie`), `stq` ⅛, part 1 and gap (ii).

**13.14.6 Round (B), step B2, layer C: green (2026-12-09, branch `d6-r2-wip/2026-12-08` @ `cfc1b9471c`; ledger 2026-12-08
"d6 round (B) B2", Findings 12 and 13, "threading correction", "part 1 threading", "part 1 at a restart"). START HERE.** Green: full build, checks run; the fingerprint moves wait for E.
- **Finding 12 (decided, E #84 7533705744).** The restore's relink moves the link's counter from the old `st.p` to the
  snapshot's index, which `applySnapshot.specSnapM` did not bound; premise `hp : uint.Z st.p ≤ uint.Z idx`. Its claimed
  discharge in `ApplyAllSnap` was wrong (`loopOk` is in the batch spec only): the correction adds `uint.Z st.p ≤ uint.Z g` to
  `applyAll.specSnapM` (discharged in `run_job_snapC` from `loopOk`). **Decided (E, #84 7534656296).**
- **Finding 13 (decided, E #84 7534656296).** The relink at `eff = p = idx` needs the image's log to end at `idx`:
  `hiA : uint.Z idx = uint.Z γr.raft.ai0 + |A'|` on `applySnapshot.specSnapM` (`ApplyAllSnap` has it as `Hif.len`). Without it
  the premises admit `A' = A` with `ai < idx`, where no committed prefix ending at `idx` has the mirror's model.
- **The γ vs γ′ risk, settled.** `srvChan γA lw` holds `applyThread γA`, whose `curOwn` is at `γA.ph`; after the swap the
  protocol is at `γ'.ph`, so a channel at the old `γ` can never close again. The posts of `applyAll.spec`/`specSnapM` and
  `srvSnapAppliedG` take the applier at `γ'`; `run`'s `applyResR`/`applyResStopR`/`RunOn`/`InvRunRes` at `B.γ`. The snapshot
  walk builds the new applier at `srvChan γ'`; its builders `envAus` at `γ'` come from `envAus_tie_link` (`applySnapshot` takes
  the reachable law; `etc/link-lean-first-server.txt` updated).
  **`envAus_tie_link` is no open hypothesis** (for the packet): it is a theorem proved in the defs module
  `WinTieChan.lean:54` (no `.law`, no `_law_holds`: its only premises are mvcc's API laws `Hp : persistent.law` and
  `Hr : mvccState_reachable.law`), applied directly in `SnapApplyPost.lean:217`. What a callee passes is `Hr`:
  `applySnapshot`'s proof takes it (`EtcdServer__applySnapshot.lean:117`), the list names it
  (`etc/link-lean-first-server.txt:620`, `=mvcc.api.mvccApi_mvccState_reachable_law_holds`), and the server `Link` passes
  `mvcc.api.mvccApi_mvccState_reachable_law_holds` (`Link.lean:3524`), proved in mvcc's `ApiResults.lean:66`
  (`persistent`'s at `:63`).
- **Gap (ii) as built.** `SnapApplyWalk`: the swap at the link (`wp_ci_swapRL`, lending with `srvLink_lendU` and the thread's
  lend halves out of `srvBeOwnLent`), the restore at the apply thread's eighth plus the lent one (`au_restore_tie_link`), the
  relink inside the invariant at the swap's state (`snap_relink` over `srvLink_relink_restore`), the lend halves back into
  `srvBeOwnLent` before `srv_be_swap`; `snapWalkPost` carries `lendHalf`/`unbumpWit`; `snap_applyKV` takes them, at `stq = ⅛`,
  the old applier's auth row at any channel.
- **Part 1 threading begun.** The construction premises (`isServerBuilt`, `isServerBuiltOn`, `srvBuiltRC`, `srvBuilt`,
  `srvBuiltG`) carry `srvLatePub ρ.lw γr E`; `start` builds `isServerC` with it.
- **Checked** (`lean-check --fast -a`, no errors): everything up to and including `SnapApplyWalk`, `SnapApplyKV`,
  `SnapApplyPost`, `applySnapshot`, `ApplyAllSnap`, `applyAll`, `run`, `start`, the five construction modules, `BuildGap`,
  `AppliedOn`, `ServerOnK`, `DataDir`, `NewServerOneProof`.
- **Part 1 as built.** `NewServer`: `bootstrap`'s contract at `srvLink γ ρ.lw`, its boot part half the fresh slot `ρ.lw`;
  `isServerCI`/`getTxPostLockInsideApplyHook` at the link; after the lessor tie's split the apply thread's quarter splits again
  (⅛ to its `kvOwn`, ⅛ to the link) and `srvLink_publish_at` (`SrvLinkClose`: allocates the counter, bump, unbumped and lend
  names, opens `consInv` at the thread's state, `srvLink_publish`) publishes at `A = []`; the `AEnv` literals at `stq` ⅛ and
  `NxT := srvNxT γ ρ.lw`; `envAus_tie_link` at `srvChan γA ρ.lw`; `srvBeOwn` gets `lendHalf`/`unbumpWit`; `#Hlp` from the
  publication. `NewServerR`: the same; `bootstrapAtR` (the restart contract at the image) quantified over the link (ledger "part
  1 at a restart", threading: `bootstrapRestartContract` already was). **The `eff < p` risk, settled without a premise**: the
  restart's state is `⟨k, m0.1, 0, false⟩` (`bootOkR`'s `Hthr`), so `eff = 0 < p = i`; identity rows of `(0, i]` would be false
  in general, but `stOk` allows any `eff ≤ ciEff k`, and before the publication the link is in its boot part (no state named), so
  `srvLink_effRaise` lifts `eff` to `p = i = ciEff k` inside `consInv`; the publication is then at the image's log `A`
  (`ai0 + |A| = i`, `bootOkR`'s `uint.nat i = |A|`), with no identity row. `applyBuiltR`'s `loopOk` does not read `eff`.
  `Results`: `server_uber_kvl(_on)` at any channel (as `srv_uberKVL`).
- **Checks** (full build green, 75007 jobs). `etc/tcb-report.py --check` (no `--update`): exit 1, seven `CHANGED meaning of axiom`
  lines, no axiom, `sorry` or opaque added or removed (`/shared/tmp/ba0-tcb-check.log`). The fingerprints, baseline (= d6-r2's green
  head `bc533c5237`, whose check moved nothing; `etc/tcb-baseline.txt` unchanged since) -> `fp-B2-after.txt` (layers A+B, step 1)
  -> now:

  | axiom | baseline (`bc533c5237`) | `fp-B2-after` | now |
  |---|---|---|---|
  | `EtcdServer.leaseTimeToLive.wp_proof` | 8860908498766295094 | 5766220732503065549 | 527747571128842903 |
  | `EtcdServer.monitorClusterVersions.wp_proof` | 11443285007314039034 | 10922965737875285996 | 10922965737875285996 |
  | `EtcdServer.monitorStorageVersion.wp_proof` | 4954455174459022860 | 7467526385430893410 | 7467526385430893410 |
  | `EtcdServer.rangeStream.wp_proof` | 11562843668026771205 | 18023049094146094706 | 17307358948223794664 |
  | `etcd_dist.NewPeerHandler_dist.wp_proof` | 3599459752192904282 | 11333882640916080157 | 10649171901080652287 |
  | `etcd_dist.Serve_dist.wp_proof` | 18092375743758645478 | 14665591855472967190 | 14631654398765221412 |
  | `etcd_noRefusal` | 9404851360956935927 | 8953635054015527465 | 8953635054015527465 |

  The three moved by the `ReqNames` field only stay as after layer B; the four §13.7 axioms move again (they reach the server's
  construction and apply predicates layer C changed: `srvLatePub` in the built parts, the applier at `srvChan`, `stq` ⅛).
  ("now" is at `2d0462ba36`, after the `srvUberOn` narrowing below; at `cfc1b9471c` the four read 8094055216750589403,
  10002853792318468372, 13974674913188101827, 9574694071119945868.)
  Collections (`/shared/tmp/ba0-gates-2.log`): 75 of 84 ok; 8 fail only on those moves, and `d6-a5-link` on four new
  `mention … latePub` lines (below): `etcd-all-single-process`, `k8s-all-single-process`, `putget-dist` (monitor pair; `putget-dist` also `Serve_dist`),
  `etcd-dist`, `k8s-dist` (monitor pair, `NewPeerHandler_dist`, `Serve_dist`; `k8s-all-single-process` also `etcd_noRefusal`),
  `grpc` (`etcd_noRefusal`), `server` (monitor pair, `leaseTimeToLive`, `rangeStream`), `v3rpc` (`leaseTimeToLive`,
  `rangeStream`). tier ok (191), bounds ok (379).
- **`etc/gates.sh`** (`/shared/tmp/ba0-gates.log` at `3a5ac7d7aa`, `/shared/tmp/ba0-gates-2.log` at `2d0462ba36`). First run:
  build ok, tcb and 8 collections failed on the moves, and **model-param failed (4)**: layer C's `srvUberOn` quantified
  `(Ch : apply.KChan GF)`, and `KChan`'s `Type` field `X` makes `Ch` a model binder with no registry premise in the four §13.7
  axioms' statements (rule 1, `srvUberOn/Ch.X`). Fixed (ledger 2026-12-09 "`srvUberOn` at the server's channel"): `srvUberOn`
  quantifies `γA lw` and states its contracts at `srvApi.srvChan γA lw`, the only channel its users take. Second run: build ok
  (75007 jobs), model-param ok, every other gate ok but tcb (the seven moves) and nine collections: the eight above, and
  **`d6-a5-link`**: with `srvChan` in `srvUberOn` the four §13.7 axioms now mention `latePub` (through `srvChan`'s
  `unbumpWit`/`bumpWit`), which that collection's criterion (no axiom mentions the link's names, recorded at a5) refuses. The
  two gates cannot both pass without a decision: (A, as committed) `srvUberOn` at `srvChan`, `d6-a5-link`'s criterion gains
  `mention <axiom> latePub` for the four; (B) `∀ Ch` back, the model-param gate given a way to accept a non-message carrier.
- **Left.** E's decision on (A)/(B) and review of the fingerprint moves (then `--check --update` and the collections' updates,
  not done here).

**13.14.5 Round (B), step B2, layer C steps 2-7: STOPPED on Finding 9 before any Lean edit (2026-12-08, branch
`d6-r2-wip/2026-12-08` off `d6-r2/2026-12-08` @ `bc533c5237`; ledger "d6 round (B) B2", "Finding 9"). (superseded as START HERE by 13.14.6.)**
- **Finding 9: the close of an empty commit, or of an entry with no commit, cannot be proved with `srvChan` as ruled.**
  `lkStep_srvLink_closeId`'s pure `hnb` (the link not in its pending disjunct) is false at every close (`writes_doneR`
  runs at `pending = true`, where `ixLinkOk` admits `e = p + 1`). No resource can stand in for it: the bump
  (`ixLinkAt_bump` in `au_end_tie_link`) takes only the link and persistent facts, and `srvChan`'s input and its `pend = []`
  output carry nothing exclusive, so whatever the thread keeps from the hook to the close is a frame the bump preserves.
  Proposed: two tokens that swap at the bump (`γu` from the thread into the link, `γb` out), `srvChan`'s input and
  `pend = []` output carrying `unbumpWit γw`, `closeId` taking it in place of `hnb`; text in the ledger. It changes
  `srvChan` (ruled) and `srvBeOwn`'s added conjunct: waits on coordinator-E.
- **Built:** nothing (`d6-r2/2026-12-08` unchanged at `bc533c5237`). Read for steps 1-6: the hook's contract `hookSpec` (in
  `InvServer`, no link today) must take the thread's `lendHalf γw false` (pre and post) for `lkStepR_srvLink_hook`, so it
  gains `γw` and `InvServer` imports `SrvLink` (no cycle: `SrvLink`'s cone does not reach `InvServer`), and
  `getTxPostLockInsideApplyHook.spec` takes `isServerCI … TRow.triv (srvLink γr γw)` (a Spec text, not in the ledger's final
  texts yet); `srvLatePub` is not defined yet.
- **Next:** E's ruling on Finding 9; then the unit as listed in 13.14.4, with the ruled fix in step 5.
- **WIP after E's ruling (#84 7525801468; branch `d6-r2-wip/2026-12-08`, not green).** Built and checked file by file
  (`lean-check`): Finding 9's fix in the link (`SrvLink`, `WinTieLink`, `WinTieChan`), the hook's contract and proof at the link,
  `isServer`/`isServerM`/`isServerC` with `srvLink` and `srvLatePub`, `srvEnvOk … γr γw` (⅛, `srvNxT`), `srvBeOwn(Lent) … γw`,
  the channel threaded through the applier rows (ledger "Layer C threading texts"), the freeze path over the link; about 40
  of the 61 affected modules check. Not done: `EtcdServer__applyEntryNormal` (`bkToks_srv` and `hook_pre`: the server's close,
  step 5, at `srvChan`; it needs the hook's `Pre`/`Q` to carry `unbumpWit`/`lendHalf`, and the `pend = []` / no-commit closes need
  the identity row from (α)'s outcome or from `hook_pre`), the rest of the apply path, gap (ii) in `SnapApplyWalk`, part 1 in
  `NewServer`/`NewServerR` (publication; `envAus_tie` → `envAus_tie_link`), `Results`, `EtcdServer__applyConfChange`'s Spec text.
  Progress file: `/shared/tmp/coord-03/b2c-progress.md`.
- **STOPPED again on Finding 10 (2026-12-08; ledger "d6 round (B) B2", "Finding 10"; no Lean changed since `dd4fc5113f`).** The
  close at `srvChan` that gets `Ch.I x` back (no commit) must be `closeId`, which needs the entry's identity row. A rejected KV
  write closes that way (`apply/WriteLemmas.lean`'s `mPreRest_of_at`, through `csContractK_to_A`), and the left disjunct carries
  no outcome, so the server cannot prove that row. Proposed (F10-b): the left disjunct carries (α)'s outcome fact at the log
  kept, and `csContractK_to_A` takes it as a premise. That changes `csContractK`, the ruled (α) text, so this waits on
  coordinator-E.
- **Finding 10 settled, read-only (2026-12-08; ledger "Finding 10", "Settled").** The lease risk is real. `backendStep` allows
  `.rejected .backend` for every leased put and txn, so (α)'s fact holds vacuously for them, and the only bridge to the model
  (`backendLog_of_step`) needs `leaseExactL`. So the `pend = []` close of (α) as ruled is not provable either, for leased
  puts and txns in a lease-granting cluster. The appliers already prove `leaseExactL T` at their commit and reject points
  (Put's and Txn's `certPreT`), and the dispatch maps it to the caller's `T` under `E.lg`. The fix proposed to E is F10-b with
  lease-exactness: new `closeOk c rq log lg T l`; `csContractK`/`cPreK` gain `lg T`; `mPreAt` passes `true T`, `mPreK` `false []`,
  `kvOwnPre` gains `T` and passes `E.lg T`. Reach: the four §13.7 axioms (deep fingerprints).
- **Next:** E's ruling on Finding 10; then `bkToks_srv` (generalize its `v3` input to `bkToks`' close at any `Ch`) and
  `hook_pre`: `Pre`/`Q`/`Post` carry `lendHalf lw false ∗ unbumpWit lw` (from `srvBeOwn`); `x := {st with k := m.index,
  pending := true}`; the close is `writes_doneR` with `doneBumped` (`pend ≠ []`: `bumpWit`) or `closeId` (the identity row
  from the outcome fact). Then `skipId` in `tail_on`, and the rest as listed in the progress file.

- **Finding 10 decided (E #84 7530884605) and built through the apply package (2026-12-08, WIP commits `9609899dec`,
  `bf5c52e9dc` and the next; not green).** The apply package and `AdminEntryOn` check with `lean-check --fast -a`; the texts
  beyond the decided ones are in the ledger ("Finding 10 implementation texts"). `EtcdServer__applyEntryNormal`: `bkToks_srv`
  now takes `bkToks`' close at any channel and the wrappers carry `T`/`TL`; `hook_pre` and the closes are not done. The plan
  for them, the ~10 hook literal sites and the bridge lemma still needed, are in the progress file.
- **STOPPED on Finding 11 (2026-12-08; ledger "d6 round (B) B2", "Finding 11"; no Lean changed since `d9a3b68223`).** The
  bridge lemma (`closeOk` at the log kept gives the identity row) is false with auth on: `chainStep`'s auth layer admits
  `.rejected .auth` for every checked request (`authMayReject true rq`), so `closeOk x.chain rq log lg T log` holds for a granted
  plain put that the model applies, and `hook_pre`'s close (`writes_doneR` + `closeId`, forced by `Ch.I x` and the pend token)
  cannot be proved. Proposed (F11-a): `closeOk` carries the caller's verdict `X` (at the server `kvOutLT …`, which `kvSpecL`
  already passes), threaded through `csContractK`/`cPreK`/`kvOwnPre`/`bkToks`. Waits on coordinator-E.

- **F11-a through the server (2026-12-08 night, WIP `6791d131d9`, not green).** `EtcdServer__applyEntryNormal` checks
  (`lean-check --fast -a`): `hook_pre X hid` per arm (the KV and revoke arms at `kvOutLT …`, the others at `fun _ => True`),
  the close at `srvChan` (`hookClose_srv`: `closeId_srv` for no commit or `pend = []`, the identity from the outcome fact at the
  log kept and the model's step, `lkStep_srvLink_doneBumped` with the bump witness), `skipId` in `tail_on`, and the KV
  certificates' `E.NxT` witness (`srvNxT_entry`: the counter's lower bound read off the link in `consInv`, with the lend
  flag's half). These lemmas are in a new defs module `SrvLinkClose.lean`, shared with `EtcdServer.apply` (the conf change:
  a KV identity, `closeId_srv`/`skip_done_srv`). Also checked: `ApplyAllSnap`, `applyAll`, `SnapApplyIsServer`,
  `SnapApplyOpts(Lemmas)`, `SnapApplyKV`, `snapshot`, `StopShutdown`, `revokeExpiredLeases`, `StopImage`, `ClusterVerApp`.
  One text change, ledgered: `applyConfChange.spec`'s applier at any channel. Left: gap (ii) proper in `SnapApplyWalk` (the
  swap with `srvLink_lendU`, the restore at the lent eighth, the relink; open risk: the relink's `old p ≤ idx`, which the walk
  does not know), then `SnapApplyPost`, `applySnapshot`, `run`, `start`, part 1, `Results`, the build and the checks
  (progress file).

**13.14.4 Round (B), step B2, layer C: step 1 (`srvLateFresh`) built; steps 2-7 not started (2026-12-08, branch
`d6-r2/2026-12-08` @ `fab906436d`; ledger 2026-12-08 "d6 round (B) B2", "Layer C step 1 texts"). (superseded as START HERE by 13.14.5.)**
- **Built** (`fab906436d`, full build green, 75005 jobs). `srvLateFresh ρ := dghostVar ρ.lw (DFrac.own 1) none` (`SrvLink.lean`,
  now imported by `InvApplier`); allocated in `srvMemberBoot_allocK` and `srvMemberBootOn_alloc` (layer B's placeholder `0`
  gone) and at a restart (`restartReqNames ρ lw …` takes a fresh slot, `memberRestartFacts_alloc` allocates it); `"Hlw" ∷
  srvLateFresh ρ` after `"Hrd"` in every `NewServer` triple (`specG`, `specGAt`, `specGAtA`, `specR`, `specC`, `specG_dist`, the
  Proof-dir `specRAt` and `wp_proofGAtA_keeps`); the bundles `MemberDir.kvMember`, `memberBoot`, `memberBootOn`,
  `memberRestartBoot` carry it; the callers frame it. `NewServer`'s proofs do not use it yet (part 1 will split it).
- **Fingerprints**: unchanged from layers A+B (the same seven moves, all from B1 and the `ReqNames` field): no axiom reaches the
  step-1 texts. Collections `d6-*` match; tier ok (191), gen-init ok (333), bounds ok (379), `gen-link --server` no difference.
- **Why only step 1**: steps 2-7 are one green unit. Once `isServerCI` carries `srvLink γr.raft.raft ρ.lw` (part 1), every
  protocol step of the apply thread needs the link's real step (the hook through `hook_set_auR` with `lendHalf`, step 4; the
  closes, step 6; the swap's lend, step 7), and `envAus_tie_link` (steps 3 and 5) needs that invariant; none is green alone.
- **For part 1 (read, not built).** Fresh start (`NewServer.lean`): the apply thread is at `⟨0, 0, 0, false⟩` (`thr_fresh`,
  line ~551) and the store's state is split at the boot log `[[], []]` (line ~1708, `ghostVar E₀.γs.st ¼`), so the publication
  is at `A = []` (`kvModel γk [] = log0`), `γp` allocated at `0`, `γb`'s token and `γlend` fresh, the eighth taken from the
  apply side's quarter; `isServerCI` is built at line ~1285 (before `getTxPostLockInsideApplyHook`) and again at ~2416.
  Restart (`NewServerR.lean`): the store at `kvModel ρ.rd.kv A` (line ~1822) at `ai₀ = 0`. The server's `AEnv` literal
  (`stq := (1 : Qp).half.half`) is written out about thirty times in `NewServer.lean` alone: step 3's `stq`/`NxT` edit there is
  textual.
- **Left (in order, one unit):** part 1 (`srvLink γ ρ.lw` to `bootstrap`, the publication, `isServerCI … (srvLink …)` and
  `srvLatePub` at the 25 constructions), `srvEnvOk … γr γw` with `stq` ⅛ and `srvNxT`, `srvBeOwn … γw` with `lendHalf`,
  `srvChan` at the server, the closes (`doneBumped`/`closeId` in `hook_pre`, `skipId` in `tail_on`), gap (ii) in `SnapApplyWalk`;
  then the full build, `--check` and the table.

**13.14.3 Round (B), step B2 after E's ruling (#84 7523789479): layers A and B built; the server's wiring (layer C) not
started (2026-12-08, branch `d6-r2/2026-12-08` @ `daeb60486f`; ledger 2026-12-08 "d6 round (B) B2", its "Decision" and "Final
texts"). (superseded as START HERE by 13.14.4.)** E ruled Finding 8 (gap (ii) in Go's order), 8b (the lend flag, named `γlend`) and `γw`'s home ((F), a
`ReqNames` field). The unit was split by what is green alone; A and B are, C is the rest of the unit.
- **Layer A** (`31fb224887`; internal, reached by no axiom). `SrvLate.γlend`; `lentAt nm s := ⌜s.pending = false⌝ ∗
  ghostVar nm.γlend ½ true`; `lendHalf γw b`; `srvLink`'s live part `∃ nm, latePub γw nm ∗ ((ixLinkAt γ nm s ∗ ghostVar
  nm.γlend ½ false) ∨ lentAt nm s)`. The link's steps keep the lent arm where `pending` stays `false` (`srvLink_IL_mono`/
  `_step`, `lkStep_srvLink` take `hpd`; `skipId`, `advance`, `lkMoveK`, and `doneBumped`/`relink`/`closeId`, whose targets have
  `pending = false`); `consInv_srvLink_at` refutes it by `pending = true` (so `au_end_tie_link` and the ruled `srvChan` are
  unchanged); the hook's step is `lkStepR_srvLink_hook` (takes and returns `lendHalf γw false`). New: `ixLinkAt_step`,
  `srvLink_B`, `lentOut`, `srvLink_lend` (the swap's wand: the old `ixLinkAt` out with the eighth, the lent arm at `s'`),
  `srvLink_relink_restore` (after `KV.Restore`: the lent eighth at `kvModel A'`, `A'` ending at `s1.p = s1.eff`, the counter
  from the old `p ≤ s1.p`; back to `ixLinkAt`, `lendHalf … false` returned); `InvApply`: `hook_set_auR` (`hook_set_au` its
  instance), `ci_swap_auG`'s argument `consLk γ Lk s ==∗ consLk γ Lk s' ∗ X` with `X` to `Φ` (the old consLk is the state the
  invariant agrees on, so the wand takes it at `s`, not `∀ s0` as the ledger's text said), `ci_swap_auRL`; `WinTieLink`:
  `auRestore_wand`, `au_restore_tie_link` (`au_restore_tie` at the apply thread's eighth and the lent one, joined).
  The re-form runs right after `KV.Restore` returns (the link stays lent through the call), not inside the restore's update.
- **Layer B** (`daeb60486f`). `ReqNames.lw : GName`; its three constructions (`srvMemberBoot_allocK`,
  `srvMemberBoot_allocOn`'s, `restartReqNames`) pass a placeholder (`0`, `ρ.lw`) until part 1 allocates it.
- **Layer C, not started (the rest of the unit).** In order: (1) `srvLateFresh ρ := dghostVar ρ.lw 1 none`, allocated with the
  member's names and at a restart (`restartReqNames` must take a fresh `lw`: the old slot is published), in `NewServer`'s and
  `NewServerR`'s preconditions, and through the callers' bundles (about fifteen places beside `srvReadNamesFreshNK`); (2) part 1:
  split the slot, `srvLink γ ρ.lw` to `bootstrap` (`bootOk`/`bootOkR` take `Lk`), publication before `start` (allocate `γp` at
  `s.p`, `γb`, `γlend`, the eighth from the apply side's quarter), `isServerCI … (srvLink γr.raft.raft ρ.lw)` and `srvLatePub` at
  the 25 constructions; (3) `srvEnvOk … γr γw` (`stq` ⅛, `NxT = srvNxT`; 14 files) and the `AEnv` literals; `envAus_tie_link`;
  (4) `srvBeOwn s E γw` with `lendHalf γw false` (22 files); `hookSpec` and the hook's proof with `hook_set_auR`;
  (5) `KChan.triv` → `srvChan γ ρ.lw` (about 90 places, one Spec file); (6) the closes in `hook_pre` (`doneBumped` with the witness,
  `closeId` with the outcome's identity or, for non-KV writers, the identity at `hook_pre`) and `skipId` in `tail_on`; (7) gap
  (ii) in `SnapApplyWalk` (`wp_ci_swap` through `ci_swap_auRL` with `srvLink_lend`, `X` carried to `KV.Restore`,
  `au_restore_tie_link`, then `srvLink_relink_restore` with `old p ≤ idx`).
- **Checks** (full build at `daeb60486f`): see the STATUS entry of 2026-12-08 "d6 round (B) B2, layers A and B".

**13.14.2 Round (B), step B2: the server's channel built; STOPPED on Finding 8, gap (ii)'s ruled order is backward
(2026-12-08, branch `d6-r2/2026-12-08` @ `4843bf83f4`; coordinator-E #84 round (B); ledger 2026-12-08 "d6 round (B) B2").
(superseded as START HERE by 13.14.3.)** Built: item 1's channel, internal. Not built: `stq` ⅛, part 1, the closes, gap (ii) (one green unit, which
needs E's ruling below). No fingerprint moved (311/0/63, as after B1).
- **Built** (`4843bf83f4`, new `WinTieChan.lean`, reached by no axiom, imported by nothing yet): `srvChan γA γw` (the ruled
  text), `envAus_tie_link` (`envAus_tie` at `stq` ⅛ and `srvChan`, end builder `au_end_tie_link`; takes `inv applyN (consInv
  γA Rw (srvLink γr γw))`, `latePub γw nm` with `nm.γs = E.γs`, `E.NxT = srvNxT γr γw`).
- **Finding 8: `ci.SetBackend` precedes `kv.Restore`.** Go's `applySnapshot` (and the proof, `SnapApplyWalk.lean`) runs
  `SetBackend(newbe)` (the swap, `ci_swap_auG`), then `lessor.Recover`, then `kv.Restore` (`au_restore_tie`). The ruled gap (ii)
  assumed the reverse (§13.12.13's "Gap (ii)" said so). In the window the protocol is at `s' = ⟨0, idx, idx, false⟩` and the
  mirror at the old model, so the swap must lend (take `ixLinkAt γ nm s` out, leave the lent arm at `s'`) and the restore must
  re-form the `ixLinkAt` arm at `s'` from the carried eighth and the snapshot's prefix: `ci_swap_auG` takes a wand
  `consLk s ==∗ consLk s' ∗ X` in place of `consLk s'`. Text in the ledger.
- **Finding 8b: the lent arm needs a carried exclusion.** A `⌜pending = false⌝` guard in `lent` lets `au_end_tie_link` and the
  closes refute it (the ruled channel input carries `pending = true`); the post-lock hook's step cannot, and no pure guard
  works. Proposed: a lend flag `γl` in `SrvLate`, half in the live part beside `ixLinkAt`, half with the apply thread
  (`lendHalf γw false`, kept in `srvBeOwn` between entries), `hook_set_au`'s link step taking and returning it.
- **Open for part 1: where `γw` lives** (`isServerCI … (srvLink γ γw)` at 25 constructions and `srvEnvOk`'s
  `E.NxT = srvNxT γr γw` at the same `γw`): a `ReqNames` field or a `γw` parameter; both move axioms beyond the four.
- **Checks** (at `4843bf83f4`, B1's full build plus the module build of `WinTieChan`): see the STATUS entry of 2026-12-08
  "d6 round (B) B2".
- **Next.** E's ruling on Finding 8, 8b and `γw`'s home; then B2 as one unit: `envAus_tie` → `envAus_tie_link` at the server
  (`stq` ⅛), part 1, the closes (`doneBumped`/`closeId` in `hook_pre`'s close, `skipId` in `tail_on`), gap (ii) in Go's order;
  one full build, `--check`, the table.

**13.12.13 Round 2: the bump witness and the link's end step built; the rest is one green step, which waits on
Finding 5 (2026-12-08, branch `d6-r2/2026-12-08`: (S) `9ad93f682a` with the notes `d6eea6f2e0`; coordinator-E #84
round 2; ledger 2026-12-08 "d6 a5 P1 (envAus argument)" and "d6 Finding 4 closure"). (superseded as START HERE by 13.14.)** Built: the
Finding 4 closure's (a) and a5 part 2's end step, both internal. Not built: P1's threading, the KV close (b), `stq` ⅛,
gap (ii) and part 1, for the reasons below. No axiom's fingerprint moved (311/0/63).
- **Built** (commits `8adfcea2c0`, `7a6378068b`; `SrvLink.lean`, new `WinTieLink.lean`; reached by no axiom):
  - **The bump witness** (Finding 4 closure (a)). `SrvLate.γb`; `ixLinkAt` holds `token nm.γb` while its prefix ends at
    most at `p`; `ixLinkAt_bump` hands it out; `bumpWit γw := ∃ nm, latePub γw nm ∗ token nm.γb`;
    `lkStep_srvLink_doneBumped` takes `bumpWit γw` as its `R` in place of the pure premise "the link is in its pending
    disjunct" (Finding 4: nothing could give it). `skipId`, `closeId`/`relink` keep the token; `srvLink_IL_step` and
    `lkStep_srvLink` take `hb` (a prefix past `p` stays past it).
  - **The end step with the link** (a5 part 2). `au_end_tie_link`: `au_end_tie` at the apply thread's `wStQ γs ⅛`,
    taking `inv applyN (consInv γA Rw (srvLink γr γw))`, `latePub γw nm` (`nm.γs = γs`), `□ (⌜pend ≠ []⌝ -∗ srvNxT …)` and
    `applyThread γA sA` at `sA.pending = true` (P1's channel input); both steps open the protocol invariant
    (`consInv_srvLink_at`, mask `applyN_tieMask`) and move the link's eighth with the store's ½, the tie's ¼ and the
    thread's ⅛ (the notify step with `ixLinkAt_pend`, the commit step with `ixLinkAt_commit`, a bump for a non-empty
    commit); the post gives `applyThread γA sA ∗ (⌜pend = []⌝ ∨ bumpWit γw)` (P1's channel output). Used by nothing
    yet. So what E ruled for the channel carries enough: the bump goes through at `stq` ⅛.
- **Why the rest is one step.** `stq` ⅛ at the server makes `envAus_tie`'s end builder `au_end_tie_link`, which needs
  the server's link in `consInv` (part 1). With the link in `consInv`, every step of the apply loop must move it:
  `hook_set_au` (`lkStep_srvLink_hook`, done), `skip_doneR` (`skipId`, its identity row from the applier's outcome,
  which the server has after the call: `kvPost`'s `⌜oc.logAfter log = log⌝`), `ci_advance_au` (`advance`, done), and
  `writes_doneR` at every entry that took the batch lock: the KV writes' closes (`doneBumped` with the witness, which
  needs P1's threading and the KV close (b)), the empty writes' and non-KV writers' closes (`closeId`), and the
  snapshot path (gap (ii)). Nothing of this is green alone; P1's threading and (b) could be built first at
  `KChan.triv` (the server's appliers at the trivial channel), but (b)'s text depends on Finding 5.
- **Finding 5: the close of a write with no changes.** Such a write (a Put of a missing key with `IgnoreValue`, a
  DeleteRange that deletes nothing, a Txn whose branch changes nothing, a revocation of a lease with no keys) takes the
  batch lock, so the hook runs and the close runs (`applierV3backend__Put.lean`, "the key missing: nothing written",
  returns `Post`). Its close must be `closeId`, whose `R` is the entry's identity row. The server can compute
  `kvModel (A ++ [m])` at `hook_pre`; where it equals `kvModel A` it has the row, but where it differs it must refute
  the empty commit, and only the commit's outcome does that, which the applier knows (`chainStep backendStep c rq log oc`
  with `oc.logAfter log = commitLog log pend`) and nothing on the commit path carries: the channel's output says only
  `pend = []`; for an empty commit `srvNxT`'s certificate is met by the applied prefix itself (its end is bounded only
  above, by `p + 1`); the close runs inside the commit, before the applier returns. Options (ledger "d6 Finding 4
  closure"): **(α)** the KV close also takes the applier's outcome fact (text in the KV close only; each KV applier
  proves it at its commit, where it already cases on the outcome: `putPend_cases`), or **(α')** the end builder takes it
  through the channel and an empty commit relinks the link and mints the witness too, so every KV close is
  `doneBumped` (more text in `envAus`). Recommended: (α). The non-KV writers' closes (auth, lease grant and checkpoint,
  alarm, membership, compaction) need `closeId` too, with an identity the server proves purely at `hook_pre` (their
  requests leave `kvModel`'s log), in either option.
- **Gap (ii) has no design yet.** `applySnapshot` restores the store (`au_restore_tie`, which updates all of `γs.st`, so
  at `stq` ⅛ it needs the link's eighth) before `ci.SetBackend` (`ci_swap_auG`, which moves the protocol to the
  snapshot's state `s'`). In between the mirror is at the snapshot's model while the protocol's state is the old `s`,
  so the link's eighth cannot stay in `ixLinkAt γ nm s` (its prefix would end past `p + 1`). A design: a lent arm in the
  server link's live part (internal: `IL s := ∃ nm, latePub γw nm ∗ (ixLinkAt γ nm s ∨ lent)`), the restore taking the
  eighth out (`au_restore_tie_link`), the apply thread carrying it with the snapshot's committed prefix to
  `ci_swap_auG`, whose `consLk γ Lk s'` it re-forms at `s'`; the old backend's commits in the window (its `Close`, a
  timer commit) and the image law at `certK_get` must then exclude the lent arm (the apply thread's window over
  `applySnapshot`). For E with Finding 5.
- **P1's threading, sized.** `envAus E Ch` reaches the appliers only through `backendOptsOk`/`backendIs`/
  `applierTriples`/`applierSpec`/`applierFor`/`uberOwn`/`applyKV`/`kvOwnPre`, which all take `Ch`: 67 files mention
  `backendIs`, 57 `applierSpec`; 30 apply Spec files name `apply.backendIs E p` and gain a binder `Ch` (no other text).
- **Reach** (fresh scan, `/shared/tmp/coord-03/r2-reach-chain.txt`): `apply.envAus`, `backendOptsOk`, `applierTriples`,
  `putPre`, `mPreAt`, `kvOwnPre`, `kvPostF` are reached by the four §13.7 axioms only; `apply.cPre` also by the four
  `bootstrap.wp_proof*`, `srvApi.csContractA` also by those and `auth.NewAuthStore.wp_proof`. So the KV close goes in
  `kvOwnPre`/`mPre`/`mPreAt` (`cPreK`, `csContractK`), not in `cPre`, and P1 with (b) moves the four §13.7 axioms only;
  `consInv`/`TLink` stay as they are unless gap (ii)'s design changes `ci_swap_auG`'s link argument.
- **Checks** (at the head, after the full build): see the STATUS entry of 2026-12-08 "d6 round 2".
- **Next.** E's ruling on Finding 5 ((α) or (α')) and on gap (ii)'s design. Then, in order: P1's threading and (b) at
  `KChan.triv` (green, the four §13.7 fingerprints move); the server's channel `srvChan`, `stq` ⅛ (`envAus_tie` from
  `au_end_tie_link`), part 1 (`NewServer`/`NewServerRAt` allocate `γw` and `γb`, pass `srvLink γ γw` to `bootstrap`,
  publish before `start`, `isServerCI … (Lk := srvLink γ γw)` at its 25 constructions), the apply loop's link steps
  (`doneBumped`/`closeId` in `hook_pre`'s close, `skipId` in `tail_on`'s skip), gap (ii); one full build, then
  `--check` and the table of moved fingerprints.

**13.12.12 The `srvLink` claim extension (task A), the `pf` floor's monotone fact (task B), `gen-link --server` (task C)
(2026-12-08, branch `d6-a5b/2026-12-08`; coordinator-E's ruling, `/shared/tmp/coord-03/post-leaseans.md` "the claim row
in `bkImg`"). (superseded as START HERE by 13.12.13.)** No Lean changed: a draft and a trace.

- **C. No difference.** `etc/gen-link.py --server` reproduces the server's `Link.lean` exactly when `PERENNIAL_DIR` names
  the pinned Perennial (`/shared/perennial-8386854bd`). This worktree's `.lake/packages` has no `perennial`, so without
  `PERENNIAL_DIR` the script cannot see that `time.wp_After` takes the clock binders, and it drops them from
  `clockwork.realClock.wp_After` (line 4002). `lean` at `aef24f7ff9` behaves the same way. Nothing to commit.
- **A. The claim ghost is not on `lean`.** None of `kvClaim`, `claimNum`, `claimKey`, `metaCk`, `claimOfP`,
  `LeasePrimary` occurs on `lean` (`aef24f7ff9`) or on this branch. They come with `lease-s5b/2026-12-06` (`fd0f4c0c8f`,
  174 commits beyond `lean`), where:
  - `kvClaim γk L := claimAfter γk.c0 (W64 0) L` (`InvRequest.lean:401`) and `claimStep`/`claimAfter`
    (`KVAuthModelDefs.lean:520`, `:559`);
  - `claimNum` (`CindexBackend.lean:85`), `claimOfP P S` (`:209`), `metaCk π P S := dghostVar π.ck (½) (claimOfP P S)`
    (`:400`), `metaTMR`'s row `dghostVar π.ck (½) (claimOfP P S)` (`:422`);
  - the claim ghost `ApplyPhys.ck` (`InvApply.lean:122`): half the batch lock's (`metaTMR`), half the apply thread's
    (`apply.claimHalf E c`, `apply/InvUber.lean:456`, through `E.γck = γ.ph.ck`), `ck_halves` at its allocation
    (`BootParts.lean:469`, `BootRestartCore.lean:189`, `BootRestartR.lean:330`, `InvBoot.lean:590`,
    `InvRestart.lean:974`);
  - the rows `claimNum (dget D Meta claimKey) = kvClaim γk (γ.pre ++ A)` in `dbImage` (`InvImage.lean:296`), the crash
    image (`InvCrashImage.lean:188`, `:463`), `ImageOn.lean:66`, `BackendImage.lean:74`.
  So the extension is drafted below, against lease-s5b's definitions, to land after lease-s5b. It is **not** internal as
  ruled (finding A1).
- **Finding A1: `srvLink` cannot name the claim ghost.** The ghost `π.ck` belongs to one backend: `π` is the protocol's
  current physical names, an existential of `consInv`, which the swap replaces. The link's live part is
  `Lk.IL : ApplyState → IProp` (`InvApply.lean:455`), kept as `consLk γ Lk s` with the *logical* `γ` (`consInv`, `:585`).
  So `srvLink γ γw` sees `s`, not `π`. The certificate at a commit (`certK_get`) holds `Pk`'s `metaCk` half at
  `π_d.ck`, where `π_d` is the committing backend's names. To agree with it, the link's eighth must be of the *current*
  `π.ck`, and the link has no way to say "current".
  - A link-local pointer (`∃ π_l, … dghostVar π_l.ck ⅛ …`) does not help. The invariant has no conjunct with
    `π_l = π`, because the other half of `γ.cur` is the apply thread's (`curOwn`), so there is no fraction of it to
    give the link.
  - Two ways out:
    - **(a)** The link's live part takes the physical names: `IL : ApplyPhys → ApplyState → IProp`,
      `consLk γ Lk s := Lk.B ∨ (bootEnded γ ∗ Lk.IL γ.ph s)`, and `consInv`'s conjunct becomes
      `consLk (γ.withPh π) Lk s`. Every `lkStep`/`lkMoveK` keeps its text: the apply thread's `γ` has `γ.ph = π` by
      `curOwn`. But `consInv`/`TLink` are in the meaning of the four `bootstrap.wp_proof*` (header of
      `etc/tcb-collections/d6-a5-link.txt`), so their deep fingerprints move. That needs a ledger entry and the
      axioms' review (c), as in 13.10.
    - **(b)** A per-backend claim row outside `consInv`, in the certificate's per-backend state (`KB`/`Ir`), with
      three arms: future (from the image's claim conjunct), current (handed over from the link at the swap), retired
      (frozen). No axiom moves, but it costs more, and it is a new design.
  - E's sketch ("about 100–200 lines, inside the KV-first scope") assumed neither. Decision for E: (a) with an axiom
    review, or (b).
- **The draft (option (a)), as a ledger entry to apply after lease-s5b lands:** "d6 (S) addendum: `srvLink` carries
  the lease claim".
  - *Before* (this branch, `SrvLink.lean`): `idRow γ nm j := □ ∀ A, srvRLogLb (lateRN γ nm) A -∗ ⌜ai0 + |A| = j⌝ -∗
    ⌜kvModel nm.γk A = kvModel nm.γk A.dropLast⌝`; `ixLinkAt γ nm s := ∃ pd A, ghostVar nm.γs.st ⅛ (kvModel nm.γk A,
    pd) ∗ srvRLogLb ⟨γ, nm.pre, nm.ai0⟩ A ∗ monoNatAuthOwn nm.γp 1 (uint.nat s.p) ∗ ⌜ixLinkOk s (ai0 + |A|)⌝ ∗ idRows γ
    nm s.eff s.p`; `srvLink γ γw := ⟨dghostVar γw ½ none, fun s => ∃ nm, latePub γw nm ∗ ixLinkAt γ nm s, …⟩`;
    `TLink.IL : ApplyState → IProp`; `consLk γ Lk s := Lk.B ∨ (bootEnded γ ∗ Lk.IL s)`; `consInv`'s
    `consLk γ Lk s`.
  - *After:*
    ```
    -- InvApply.lean
    structure TLink (GF : BundledGFunctors) where
      B : IProp GF
      IL : ApplyPhys → ApplyState → IProp GF
      tlB : Timeless B
      tl : ∀ π s, Timeless (IL π s)
    abbrev TLink.triv : TLink GF := ⟨iprop(True), fun _ _ => iprop(True), inferInstance, fun _ _ => inferInstance⟩
    def consLk (γ : ApplyNames) (Lk : TLink GF) (s : ApplyState) : IProp GF :=
      iprop(Lk.B ∨ (bootEnded γ ∗ Lk.IL γ.ph s))
    def consInv … := iprop(∃ π l s mi w, ghostVar γ.cur ½ π ∗ (consInvAt (γ.withPh π) s mi w ∨ consFrozen …) ∗
      consRest (γ.withPh π) l (ciEff (γ.withPh π) s.k) ∗ □ Rw.IR s.eff s.p ∗ consLk (γ.withPh π) Lk s)
    -- ci_swap_auG: the caller's `consLk (γ.withPh π') Lk s'` (for bt = false), and the old `consLk γ Lk s`
    -- handed to the continuation (the old link's mirror eighth and its claim eighth go back to the caller)

    -- SrvLink.lean
    /-- the KV model and the lease claim of a committed prefix -/
    def kvMC (nm : SrvLate) (A : List EntryModel) : mvcc.Log × w64 :=
      (kvModel nm.γk A, kvClaim nm.γk (nm.pre ++ A))
    def idRow (γ : SrvRaft) (nm : SrvLate) (j : Int) : IProp GF :=
      iprop(□ ∀ A : List EntryModel, srvRLogLb (lateRN γ nm) A -∗ ⌜uint.Z nm.ai0 + A.length = j⌝ -∗
        ⌜kvMC nm A = kvMC nm A.dropLast⌝)
    def ixLinkAt (γ : SrvRaft) (nm : SrvLate) (π : ApplyPhys) (s : ApplyState) : IProp GF :=
      iprop(∃ (pd : Option (List mvcc.Change)) (A : List EntryModel),
        ghostVar nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk A, pd) ∗
        dghostVar π.ck (DFrac.own (1 : Qp).half.half.half) (kvClaim nm.γk (nm.pre ++ A)) ∗
        srvRLogLb (lateRN γ nm) A ∗ monoNatAuthOwn nm.γp 1 (uint.nat s.p) ∗
        ⌜ixLinkOk s (uint.Z nm.ai0 + A.length)⌝ ∗ idRows γ nm (uint.Z s.eff) (uint.Z s.p))
    def srvLink (γ : SrvRaft) (γw : GName) : TLink GF :=
      ⟨dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate),
       fun π s => iprop(∃ nm : SrvLate, latePub γw nm ∗ ixLinkAt γ nm π s), by infer_instance, fun _ _ => by infer_instance⟩
    ```
    `ixLinkOk` is unchanged: the claim follows the linked prefix `A`.
  - *Laws:*
    - `idRows_take`/`idRows_agree` are restated over `kvMC`, with the same proofs: every committed prefix ending in
      `[eff, p]` has one model and one claim.
    - `ixLinkAt_model` also reads the claim eighth at `kvClaim (pre ++ B)`. This is the certificate's step: with
      `metaCk`'s half at `claimOfP P S`, `dghostVar` agreement gives `claimOfP P S = kvClaim (pre ++ B_mi)`.
    - `ixLinkAt_bump` (the KV bump) takes `hcl : kvClaim nm.γk (nm.pre ++ At) = kvClaim nm.γk (nm.pre ++ At.dropLast)`.
      Its caller knows the entry is a KV write, not a `LeasePrimary` entry.
    - **New `ixLinkAt_claimBump`** (`ApplyLeasePrimary`'s put).
      - Takes: `s.pending = true`; the link not in its pending disjunct; `At` with `srvRLogLb At`,
        `ai0 + |At| = p + 1`; `kvModel nm.γk At = kvModel nm.γk At.dropLast`.
      - Gives: the claim eighth at `kvClaim (pre ++ At.dropLast)`, and a wand taking it at
        `kvClaim (pre ++ At)` back to `ixLinkAt` with the prefix `At`, in the pending disjunct (the mirror's eighth
        unchanged: `kvModel At = kvModel A` by `idRows_agree`).
      - The entry's close is then `lkStep_srvLink_doneBumped`, not `closeId`.
    - `lkStep_srvLink_skipId`'s `R` gives the pair row. A skipped entry is never a `LeasePrimary` entry counted by
      `claimStep`: the same tie that matches lease-s5b's `claimNext` (dispatch at `v3`) to `claimStep` (index above
      `c0`).
  - *lease-s5b's side (not this branch's text):*
    - `apply.claimHalf`'s `E.γck` share drops from ½ to ⅜.
    - Each allocation of a `ck` splits ½ + ⅜ + ⅛ (the five places above, and the snapshot backend's). The server keeps
      the eighth until `srvLink_publish` (now taking `ixLinkAt γ nm γA.ph s`).
    - `ApplyLeasePrimary`'s claim update opens `applyN` to combine the three shares, and needs the entry's prefix `At`.
  - *Open:* the swap. The old backend's eighth leaves the link at `ci_swap_auG`, and a retired backend's commits (its
    `Close`) need their claim row from elsewhere: the frozen row of (b), or the "file no longer `db`" arm, after the
    snapshot's rename (13's C-I1).
  - *Size:* `SrvLink` about 150 lines, `InvApply` about 60 (the `TLink` field and `consInv_open`'s callers), lease-s5b's
    side 150–300. Not 100–200.
- **B. `IC Dn S ⊢ metaIdxOf Dn ≤ metaIdxOf S`: holds, given 4b's instantiation.** The pieces:
  - The stored index never decreases at a save. `commit_save_auR`'s contract gives `k ≠ 0 → mm.1 ≤ k`
    (`InvApply.lean:1336`), from `consInvAt`'s `s.k ≠ 0 → mi ≤ s.k` (`:279`) and the `γ.mt` mirror's agreement, in each
    of its cases (current `:1510`, frozen `:1452`, retired `:1396`). A save at `k = 0` stores nothing (`metaAfterSave`).
  - The hook passes it as `metaTMR_after_save`'s `hk` (`CindexBackend.lean:398`, used at `:955` and `:1186`), which
    moves `Q mm.1` to `Q k` by `hQ`. With `Q := monoNatAuthOwn γq 1 ∘ uint.nat`, `hQ` is `mono_nat_own_update`
    (`uint.Z a ≤ uint.Z b → uint.nat a ≤ uint.nat b`).
  - `kbIcLaw_floor` (`dist/crash/KBStep.lean:106`) then gives `⌜idx Dn ≤ idx S⌝ ∗ monoNatLbOwn γq (idx S)` for any
    `KB Dl Dn` that keeps `monoNatLbOwn γq (idx Dn)` (`hKB`), the bound read through `obsInX`'s `Pk` and
    `hkOwn` agreement (`:124-138`). The new lower bound is what the next `KB` keeps.
  - No other writer of the meta index: the hook keys' other half is `metaTMR`'s alone (`hkOwn`). `ci_reset`/loads move
    `k` only under `consInvAt`'s `mi ≤ k`.
  - **Gaps (4b's design):**
    - **(i)** The server's `Pk` is `batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))`, at the default `Q`, inside
      `bootOkK`/`bootOkRK` (`InvBoot.lean:580-582`, `InvRestart.lean:969`). Those are in the four `bootstrap.wp_proof*`
      axioms (the 4a scan's 8 `mention` lines), so `Q` must be added there as a generic parameter (default `True`), as
      `Ir` was in 13.10: an axiom-text change with review (c). Or 4b must carry `Q` some other way.
    - **(ii)** `γq` is per backend: its authority is allocated when the backend is opened, at the opened stored index
      (`π.m0.1`, which is `idx` of the opened data), with `KB`'s first lower bound. That covers the bootstrap backend
      (`NewAlloc`'s `kbIcM`), the restart and the snapshot backend.
    - **(iii)** Across the swap the floor is a different backend's. `pf`'s carry through `applySnapshot` (post-leaseans
      N1) is not this fact.

**13.12.11 Step (S): txn's and mvcc's write specs ordered: hook, commit, `End` (2026-12-08, branch `d6-a5b/2026-12-08`;
coordinator-E #84, sizing `/shared/tmp/coord-03/d6-S-sizing.md` §1; ledger 2026-12-08 "d6 (S)"). (superseded as START HERE by 13.12.12.)** Built,
**13.13 Cut (C): the lease's `pf` floor interface (step 4b) (2026-12-08, branch `d6-C/2026-12-08` on (S) `9ad93f682a`;
coordinator-E #84 7518699000; comparison `/shared/tmp/coord-03/d6-r2-cuts.md` §3, plan `d6-2b-3b4-plan.md` §3 step 4b;
ledger 2026-12-08 "d6 (C)"). (superseded as START HERE by 13.14.)** Built (full build green), 0 fingerprints moved, no `sorry`, no new open law;
no Spec file changed. What landed:
- **Names.** `SrvKN.γq` (the stored index's floor; authority = 4a′'s `metaTMR` `Q`, not done) and `SrvKN.γpf` (the
  persisted-index floor, the lease's `pf_m`); `srvKPayEq` fixes both; `SrvRowsB.γq`/`γpf` (the restart rows allocate
  them fresh in `srvRowsInit_ofImage`: `γq` at the image's index, its lower bound kept; `γpf` at 0).
- **`srvKB`** gains `γq`'s lower bounds at both data and `γpf`'s authority `pf ≤ idx Dl ∧ pf ≤ idx Dn` (γf's pattern).
  New `srvOutK k D := monoNatLbOwn k.γpf (idx D)`, `srvICK k Dn S` (image, `idx Dn ≤ idx S`, `γq` lower bound at `S`),
  proved `srvKB_step : kbStepI (srvKB k) (srvICK k)`, `srvKB_sync : kbSyncI (srvKB k) (srvOutK k)`,
  `srvKBF_sync` (the boot window at index 0). `KeepB` fixes its mode's output to `srvOutK k` (was existential).
- **Restart's `pf ≤ idx D`:** `memberImageRowsR` (T10's output, `memberBackend_phase2` from `srvKB` at `(D, D)`) carries
  `∃ pf, monoNatAuthOwn k.γpf 1 pf ∗ ⌜pf ≤ i⌝`. `crashImage_ofR` drops it: `srvCrashImageAt(K)` (reached by no axiom,
  but `srvMemberDir`'s crashed case, so `NewServer.arm.law`'s text) does not carry it yet.
- **`srvKBWF`** (restart rows) gains `γq`'s lower bounds (both data in the live arm, and `D0`) and `γpf`'s authority
  with **no bound**: the `.recover` rename (`srvBkRow_renameStep`, not a commit) moves the payload to the snapshot's
  `Ds`, and nothing relates the old committed index to `Ds`'s; `srvKBWF_top`'s abort wand likewise cannot re-bound it.
  So the rows' backends give `bSynced → pf` (sync output) but not the restart bound; a crash in the restart window
  reads `srvKBW` (no `pf`). The rename now takes `monoNatLbOwn B.γq (idx Ds)` from code (`srvRenStepLent`,
  `srvRecLent`, `srvRsbRecPreK`, `srvRecBundleK`, `srvRecLawK`: used by no proof yet), and moves by the new
  `srvKBWF_move`, not the step law. `srvKBC` carries the floors; `srvKBWF_open` takes `bkPayload ∗ srvKBC`;
  `srvKBW_split` one direction; `srvKB_of_W` deleted (unused).
- **`srvICF γ ρo γr γq D0 Dn S`** relational (`idx Dn ≤ idx S`, `γq` lower bound at `S`); `srvKBWF_step` at it,
  `srvKBWF_sync` at `Out D := monoNatLbOwn γpf (idx D)`; `srvRecMode` at both.
- **`isServer` conjunct:** `srvBeHooked … (Pf := fun _ => True)` gains `□ ∀ D, bSynced B.γB D -∗ ▷ Pf D`; `srvFieldsAt`,
  `srvFieldsAtM`, `isServer`, `isServerM` take the same defaulted `Pf`. Every construction (`NewServer`, `NewServerR`,
  `SnapApplyIsServer`) is at the default. A non-default instance needs the NewServer and applySnapshot specs (Spec files)
  to state `isServer(M)` at `Pf := srvOutK k`: not done (no Spec change); the lease's step 4 owns that.
- **Not done:** 4a′ (no `γq` authority anywhere: the floor half of `kbIcLaw` stays unproved; not needed for green);
  `srvKBF`'s step law (the boot window's certificate); carrying `pf` through the crash image.
- **Open laws whose text grew:** `hBK` (via `srvKPayEq`), `hNSF`, `hNSC`, `hR`, `hF0e` (via `KeepB`/`KeepBc`'s `srvKB`
  and `KeepB`'s fixed output); before/after in the ledger entry.
- **Checks:** see the STATUS entry of 2026-12-08 "d6 (C)".

**13.12.11 Step (S): txn's and mvcc's write specs ordered: hook, commit, `End` (2026-12-08, branch `d6-a5b/2026-12-08`;
coordinator-E #84, sizing `/shared/tmp/coord-03/d6-S-sizing.md` §1; ledger 2026-12-08 "d6 (S)"). (superseded as START
HERE by 13.13.)** Built,
as §1 states it, no deviation in the specs' text:
- **mvcc.** `Txn.End.contract`'s write arm takes `(Q -∗ |={⊤}=> P ∗ Z)`, its post drops `Q`; `mvccTxn_leaseDelete.law`
  the same; internally `txnEndPreH γ kind R Zu` (write arm `R -∗ |={⊤}=> P ∗ Zu`), `txnEndXPost kind G Zu` (its `R`
  parameter dropped: the step's result is the update's), `metricsTxnWrite.End.spec`, `storeTxnWrite.End.spec`,
  `watchableStoreTxnWrite.End.spec` (the update applied to the step's `R`; at the watchable store the inner update
  carries the lock's slot `wsSlot` through: `R' := wsSlot ∗ R`, `Zu' := wsSlot ∗ Zu`). The readers' corollaries
  (`spec_R`) instantiate `Zu := R` with the update `fun R => P ∗ R`, so `End.specR`'s text is unchanged.
- **txn.** `csA P f Pre Q := Pre ∗ hookRun P f Pre Q`; `putAUW`/`delAUW`/`txnBeginAUW … P Q …` with the commit a wand
  from `Q` ending in `|={⊤}=> P ∗ R`; `Put`/`Txn.specSole`/`DeleteRange` lose `Post`; `txn.end_write` takes
  `commitAU … (|={⊤}=> P ∗ R)` (no `P`), the update the identity; the exported `txn_runTxn` restated.
- **lease.** `lessor.Revoke.spec`: `Pre ∗ hookRun P f Pre Q` for `csContractA`, payload
  `winWit … -∗ Q -∗ auEnd … (|={⊤}=> P ∗ Y)`, no `Post`.
- **Unchanged:** `mvccDeleter`, `srvApi.csContractA`, the apply package's contracts (`revokeClause` included) and
  appliers' specs. The appliers (`applierV3backend__{Put,Txn,DeleteRange}`) split `csContractA` into txn's `csA` and its
  closing wand, which they run inside the commit's payload, `Post` folded into txn's `R` as `(…) ∗ Post`;
  `revokeClause_of_lessorInv` (`LessorDerive.lean`) does the same with `Y ∗ Post` through `srvApi.auBegin_wand`.
  `auEnd_wand` moved from `apply/KVBuild.lean` to `lease/MvccShapes.lean` as `srvApi.auEnd_wand` (beside
  `auBegin_wand`), for `LessorDerive`, which cannot import `KVBuild`. mvccfull's `endCb_txnEnd` keeps the commit's
  result as `Z`; `runner.apply`'s `Revoke` call carries `hookPost` in `Y`.
- **Checks:** see the STATUS entry of 2026-12-08 "d6 step (S)" (full build, `tcb-report.py --check`, the three d6
  collections, tier, gen-init, bounds).
- **What (S) does not do** (sizing §3): the server's close still cannot know the bump happened. Next: P1 (the half at
  `pending = true` now reaches the commit's payload through `Q`), and a bump witness in the commit's post with a KV
  close that takes it (sizing §3 (a), (b)).

**13.12.10 Step a5, P1: the channel cannot carry `pending = true` (2026-12-08, branch `d6-a5b/2026-12-08`, `lean`
merged at `d5ae352473`; coordinator-E #84, P1). (superseded as START HERE by 13.12.11.)** Not built, and no ledger before/after of definitions:
the channel E ruled (an `AEnv` field the end builder of `envAus` takes and gives back, carrying the apply thread's
`applyThread` half at `pending = true`) cannot be fed, for two reasons that are both about *when* resources reach the
commit's atomic update, not about which carrier holds them. No Lean changed; the main baseline is untouched.
- **Finding 3: everything the end builder gets is captured before the hook.** The end builder is applied inside
  the commit update the applier hands to txn, and txn's specs take that update as a *precondition of the call*,
  beside the critical-section contract: `txn.Put.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/Put.lean`:
  `txn.csA P f Pre Q Post ∗ txn.putAUW γ w o L I R`), `Txn` (`txnBeginAUW`), `DeleteRange` (`delAUW`), the lessor's
  deleter (`mvccDeleter`: `hookRun … ∗ AU …`). In the appliers the end builder (`HauE`) runs in the begin update's
  continuation, over resources the applier holds at the call (`applierV3backend__Put.lean:126-130`,
  `applierV3backend__Txn.lean:105-118`: `Hw`, `HWt`, `Hnx`, `HnxT`); the only thing the continuation receives later is
  the lessor's `winWit`. The hook's output `Q` (where the apply thread's half at `pending = true` is, after
  `hook_set_au`) goes to txn's `csA` wand, never to the commit update. So at the server a channel field can hold only
  what the apply thread has *before* the hook: its half at `pending = false`, which the hook itself needs
  (`hookSpec`'s pre, `ghostVar_update_halves` in `hook_set_au`), or a token. And no resource captured before the hook
  can refute the pre-hook state at the bump: that state really exists while the commit update exists, so it is
  consistent with everything owned then. The bump must therefore *accept* the pre-hook state (`pending = false`,
  `p = i - 1`, link moved to `i = p + 1`), which `ixLinkOk` forbids. This holds for every carrier (P1's field,
  `E.Wt`, `winTieBody`), so P1 does not help over P2 here.
- **Finding 4: the close is not ordered after the bump either.** `Txn.End.contract`'s write arm (`Spec/.../mvcc/Api.lean`,
  (O5)) takes the caller's update `|={⊤}=> P ∗ Z` as a resource of its own, independent of the commit update's
  `Q`; "after the bump" is the docstring's, not the triple's. The server's close (`writes_done`, in
  `EtcdServer__applyEntryNormal.lean`'s `hook_pre`, txn's `csA` wand) must then be valid at a state where the bump
  has not happened, and for a KV write it is not (`lkStep_srvLink_doneBumped` needs the link in its pending
  disjunct; at `eff = p = i` the unbumped link ends at `i - 1 < eff`). 13.1's use of (O5) (refuting the gap at
  *other* committers by `token γ.pend`) is unaffected; a5's close relies on the order and cannot.
- **What would work (for E).** (S) Order the three steps in the specs: the commit update built from the hook's
  output (txn's write specs: the commit part of `putAUW`/`txnBeginAUW`/`delAUW` a wand from `Q`, or `csA`'s `Q`
  passed to it), and `End`'s update taking the commit's post (`Q -∗ |={⊤}=> P ∗ Z`); Spec changes in txn and mvcc
  (proved functions, but in the meaning of the axioms that reach `Txn.End.contract`/txn's specs: a review like (O5)'s).
  Then P1's field carries the half at `pending = true` as ruled. (W) Keep the specs and widen the link: `ixLinkOk`
  admits the two unordered states (bumped before the hook: `¬pending ∧ e = p + 1`; closed before the bump:
  `e = p - 1` with a debt), and `kbIcLaw` at `certK_get` excludes them at quiescence by tokens the apply thread holds
  there (e.g. P1's field as a token the commit update takes and returns: once the applier has it back, no commit is
  in flight). (W) is P2 plus a debt state; its exclusion argument is not worked out.
- **Checks** (at `d5ae352473`, `lean` merged, no Lean edit): full build exit 0 (74971 jobs); `etc/tcb-report.py --check` exit 0,
  `trust base matches etc/tcb-baseline.txt (311 axioms, 0 sorries, 63 opaques)` (output and the 311 `axiom NAME FP` lines:
  `/shared/tmp/coord-03/fp-a5-before.txt`; no after: nothing built); collections `d6-a5-link`, `d6-4a-metaTMR` (8 mentions),
  `d6-a2-srvShare` exit 0; tier ok (191), gen-init ok (333), bounds ok (379).
- **Next.** E's ruling between (S) and (W) (or another order mechanism); `stq` ⅛, part 2 with gap (ii) and part 1 wait on it.

**13.12.9 Step a5 after E's (a): `stq` ⅛ is not green alone, and the bump cannot see `pending` (2026-12-08, branch
`d6-a5b/2026-12-08` on `d6-a5/2026-12-08` `36ce9c5572`; coordinator-E #84 (a); ledger 2026-12-08 "d6 a5: `stq` ¼ → ⅛").
(superseded as START HERE by 13.12.10.)** Built: the ledger entry (step 0), the collection `etc/tcb-collections/d6-a5-link.txt`, and the link's
two moves at a KV write (`SrvLink.lean`: `ixLinkAt_pend`, `ixLinkAt_bump`), used by nothing yet. Not built: steps 1-3,
for the two findings below.
- **Finding 1: step 1 cannot be green alone.** `envAus_tie` (`WinTieApply.lean`) builds `envAus`' end builder from
  `au_end_tie`, which updates `γs.st` (notify: its pending component; commit: its log) and so must hold all of it: the
  store invariant's ½ (`kvStoreInvG`), the tie's ¼ (`winTieBody`) and the end builder's `wStQ E.γs E.stq`. At `stq = ⅛`
  that is ⅞; the missing eighth is the link's, in `consInv … (srvLink γ γw)`, so step 1 is step 2. The same for
  `au_restore_tie` (`SnapApplyWalk.lean:730`). A throwaway home for the eighth (an invariant `∃ x, ghostVar γs.st ⅛ x`
  passed to both builders) would need threading to `SnapApplyWalk` through `isServerCI`'s 25 construction sites:
  step 3's plumbing, done twice; not done.
- **Finding 2: the bump cannot show `pending = true`.** The commit step of a non-empty write must move the link's
  prefix to the entry's target `At` (`srvNxT`), ending at `p + 1`, the pending disjunct of `ixLinkOk`, which needs
  `s.pending = true`. `ixLinkAt_bump` proves the move given `pending = true` (the target ends past the linked prefix
  because its model is longer; past `p` by `idRows_agree`; at most at `p + 1` by `srvNxT`'s counter bound; and the
  link cannot already be in its pending disjunct). But `envAus`' end builder (`apply/Chain.lean:1036`) receives only
  `wStQ E.γs E.stq log c`, `E.Wt w`, `E.Nx …`, `E.NxT …` (persistent: from the certificate, made before the applier,
  so before the hook that sets `pending`), the items premise and `winWit`; the apply thread's `applyThread` half is in
  none of them, and the bump owns nothing exclusive to "after the hook" from which `pending = false` could be refuted
  (the flag's token `token γ.pend` sits in `batchLockInv`, held by mvcc's write transaction, which `auEnd` does not
  pass on). Every carrier is axiom-reached: `envAus`/`AEnv` (a new argument or field), `E.Wt`'s pin to `winTok γt`
  (`winTieRes`), `winTieBody`. (A write with no changes, `pend = []`, leaves the log: `ixLinkAt_pend` moves the
  eighth with no `pending` needed.)
- **Options for E.** (P1) A channel in reached text: `envAus`' end builder takes a server-chosen resource the applier
  passes through and gets back (e.g. a new `AEnv` field `Fl : IProp GF := True`, at the server the apply thread's
  `applyThread γA s` with `s.pending = true`, or a "hooked" token the hook hands out), the appliers' specs carrying it
  as they carry `E.Wt`; this moves the deep fingerprints of the four §13.7 axioms (`apply.AEnv`, `apply.envAus` in
  their meaning) and needs a review like B3's. (P2) Drop `pending = true` from `ixLinkOk`'s second disjunct (internal,
  steps 1-3 then go through); the owned-`Hk` route loses its exclusion ("the committer's `token γ.pend` rules out a
  bump"): a stale bumped link with nothing in flight is no longer excluded, so `kbIcLaw` at `certK_get` would need
  another argument. (P3) Have the hook record the entry's target in the link and the certificate read it: not
  possible, the certificate is made before the hook.
- **Checks** (at `36ce9c5572` and after the new lemmas): full build exit 0 (74969 jobs); `etc/tcb-report.py --check`
  (deep fingerprints) exit 0, `trust base matches etc/tcb-baseline.txt (311 axioms, 0 sorries, 63 opaques)`;
  collections `d6-4a-metaTMR`, `d6-a2-srvShare`, `d6-a5-link` exit 0 (the last: no `mention` line, no axiom reaches
  `srvLink`, `ixLinkAt`, `ixLinkOk`, `idRow`, `idRows`, `latePub`, `lkStep`, `au_end_tie`, `au_restore_tie`,
  `envAus_tie`, `isServerCI`); tier ok (191), gen-init ok (333), bounds ok (379).
- **Next.** E's ruling between P1 and P2; then steps 1-2 together (`stq` ⅛ at the eight places of the ledger entry;
  `au_end_tie`/`au_restore_tie` open `consInv` and use `ixLinkAt_pend`/`ixLinkAt_bump`; `ci_swap`, `Close`), then
  step 3.

**13.12.8 Step a5, part 3: the link's identity rows (gap (i)); parts 1-2 stop at axiom-reached text (2026-12-08,
branch `d6-a5/2026-12-08` off `lean` `d584b606e2`; route `/shared/tmp/coord-03/d6-owned-hk.md`, ledger 2026-12-08 "d6 a5").
(superseded as START HERE by 13.12.9.)** Coordinator-E (#84, 2026-12-08) approved a5's proof-only parts: (1) the server allocates `srvLink` and
`isServerCI` holds `consInv … srvLink`; (2) `au_end_tie` moves the link's eighth, so a KV bump needs `pending = true`;
(3) gap (i)'s identity rows. Built: (3). Not built: (1), (2), for the reason below.
- **Part 3, built** (`SrvLink.lean` only; no user yet, every caller at `TLink.triv`). `idRow γ nm j` (persistent,
  timeless): every committed prefix ending at `j` has the KV model of the one shorter; `idRows γ nm eff p` the rows of
  `(eff, p]`, a new conjunct of `ixLinkAt γ nm s` at `(s.eff, s.p]`. Lemmas: `idRows_sub`, `idRows_snoc`,
  `idRows_take`, **`idRows_agree`** (two committed prefixes ending in `[eff, p]` have one KV model: the law's "from
  the link's end to `mi`"), **`ixLinkAt_model`** (not in the pending disjunct, the link's eighth is at the KV model of
  any committed prefix ending in `[eff, p]`, with a way back). Movers: `hr` (range inclusion) on `srvLink_IL_mono`/
  `_step`/`lkStep_srvLink`; `lkStep_srvLink_skip` removed (a skip without an identity fact cannot keep the rows);
  `lkStep_srvLink_skipId` takes `hi : i = p + 1` and `R ⊢ idRow γ nm i` at the published names (the applier's per-entry
  fact, the natural shape) and keeps the prefix, so `ixLinkOk`'s first disjunct need not be tightened to `e = p`
  (13.12.7's last item is moot); `_relink` threads the rows; new `lkStep_srvLink_closeId`, the non-bumped close
  (`hnb`: not in the pending disjunct; `R` gives a committed prefix ending at `k = p + 1` and the row of `k`).
  `InvApply.lean`'s `skip_doneR` docstring still says the skip "re-links" (left, to spare its importers a rebuild).
- **Why parts 1-2 stop.** (1) cannot be green without (2): once `isServerCI` is at `srvLink` and the link is
  published, the close `writes_doneR` of a KV entry needs `lkStep_srvLink_doneBumped`, i.e. the link in its pending
  disjunct, which only the bump in `au_end_tie` can put it in (an unpublished link held forever would make (1)
  vacuous). (2) needs the link's eighth of `γs.st` (`ixLinkAt`'s `ghostVar nm.γs.st ⅛`), which the bump must update
  with all the others; today the fractions are the store invariant's ½, the tie's ¼ (`winTieBody`) and the apply
  thread's ¼ (`wStQ E.γs E.stq`, `E.stq = ¼`), so the eighth must come out of one of the last two, and both are
  axiom-reached:
  - **(a) `stq` ⅛** (the plan's route). Before/after: `InvApplier.lean:744` `srvEnvOk`'s `E.stq = (1 : Qp).half.half`
    → `(1 : Qp).half.half.half`; the server's `AEnv` literals `stq := (1 : Qp).half.half` → `.half.half.half`
    (`NewServerR.lean:1857`, `NewServer.lean:1737` and their restatements); the hypotheses `hq : E.stq = ¼` of
    `WinTieApply.lean:58/104/145`, `SnapApplyKV.lean:52`, `SnapApplyWalk.lean:710`, `EtcdServer__applyEntryNormal.lean:620`.
    Reach (scan below): `apply.AEnv.stq` and `wStQ` in `EtcdServer.leaseTimeToLive.wp_proof`, `EtcdServer.rangeStream.wp_proof`,
    `etcd_dist.NewPeerHandler_dist.wp_proof`, `etcd_dist.Serve_dist.wp_proof` (they quantify over `E`: the field's
    value, not their text; `srvEnvOk` itself reached by none, 13.12.7). Out of this step's scope (E: the frontend half).
  - **(b) the tie's quarter split** (`WinTie.lean:399`, `winTieBody`'s `ghostVar γs.st (1 : Qp).half.half (log, p)` →
    `(1 : Qp).half.half.half`, the freed eighth to the link at publication). Reach: `winTieBody` and `winTieInv` are
    in the same four axioms' meaning, so this changes their deep fingerprints (`--check` would fail). Not an option
    without a ledger entry either.
  - Either way, `au_restore_tie` (`WinTie.lean:652`, the restore also moves `γs.st`) then needs the link's eighth too
    (gap (ii)), and `au_end_tie` must take `inv applyN (consInv γA Rw (srvLink γ γw))`, the apply thread's
    `applyThread` half at `pending = true` and the entry's target (`srvNxT`, option (A)) to move the link to its
    pending disjunct. `au_end_tie`, `envAus_tie` and `au_restore_tie` themselves are reached by no axiom.
- **Reach** (fresh, no `--reuse`, scratch collection `roots .`, `axioms ^$`, `nomention` of `srvLink`, `ixLinkAt`,
  `ixLinkOk`, `idRow`, `idRows`, `latePub`, `SrvLate`, `lkStep`, `lkStep_srvLink_skipId`, `lkStep_srvLink_closeId`,
  `ixLinkAt_model`, `consInv`, `TLink`, `isServerCI`, `winTieInv`, `winTieBody`, `au_end_tie`, `au_restore_tie`,
  `apply.AEnv.stq`, `wStQ`, `kvStoreInvG`, `envAus_tie`; not committed), the same 45 pairs before and after:
  `consInv`, `TLink` in the four `bootstrap.wp_proof*`; `winTieInv`, `winTieBody`, `apply.AEnv.stq`, `wStQ`,
  `kvStoreInvG` in the four of §13.7; `kvStoreInvG` also in `RequestProgress_dist`, `Watch_dist` and the 15
  `authd.*_dist`. **None** for every link name (old and new), `isServerCI`, `au_end_tie`, `au_restore_tie`, `envAus_tie`.
- **Next.** E's decision between (a) and (b) (a ledger entry naming the four axioms); then (2) with gap (ii), then (1)
  (`NewServer`/`NewServerRAt` allocate `γw`, pass `srvLink γ γw`, publish before `start`; `isServerCI … (Lk := srvLink
  γ γw)` at every construction; the apply loop's steps: hook, `skipId` with the applier's `idRow`, advance,
  `doneBumped`/`closeId` at `writes_done`).

**13.12.7 Option (A) green, and `lkStep` an update (2026-12-06, branch `imgrow12` off `imgrow11-wip/2026-12-06`
`0545fb8605` with `imgrow9/2026-12-06` `241c7ccbf5` merged). (superseded as START HERE by 13.12.8.)**
- **Option (A) green** (13.12.6's WIP, unchanged: its three projection fixes and `ApplyEntryOn.lean`'s `omit package_sem
  in` were all it needed): full VM build exit 0 (74285 jobs); `etc/tcb-report.py --check` exit 0 (312 axioms, 0
  `sorry`s, 63 opaques: the baseline); `etc/axiom-tok-check.py --check` exit 0 (303 Prop axioms: 255 pass, 48 by an
  entry or pair); `etc/mode-check.py --check` ok (480); tier ok (191); bounds ok (380). Pushed `imgrow11/2026-12-06`
  `cd05f5a4f3`.
- **Reach** (fresh, no `--reuse`; scratch collection `roots .`, `axioms ^$`, one `nomention` per name; not committed):
  44 pairs, exactly the ledger's prediction. `apply.AEnv.NxT`, `apply.envAus`, `apply.certPre`, `apply.certPreT`,
  `certPreW`: each in the four of §13.7 (`EtcdServer.leaseTimeToLive.wp_proof`, `EtcdServer.rangeStream.wp_proof`,
  `etcd_dist.NewPeerHandler_dist.wp_proof`, `etcd_dist.Serve_dist.wp_proof`): 20 pairs. `apply.AEnv`: 24 axioms (the
  four, `EtcdServer.monitorClusterVersions`/`monitorStorageVersion`, `etcd_dist.RequestProgress_dist`/`Watch_dist`, the
  15 `etcd_dist.authd.*_dist`, `etcd_noRefusal`). **None** for `srvEnvOk`, `srvEnvOk_nxT`, `kv_entry_pre_on`,
  `apply_kv_entry_pre_on`, `snapE_NxT`, `apply.nxPair_of` and the eight producers (`kv_certPre`, `kv_certPre_M`,
  `kv_certPre_G`, `kv_certPre_keep`, `kv_certPreW_on`, `kv_certPreVW_on`, `kv_certPre_grantOn`,
  `kv_certPreVW_revoke_on`). The changed linking restatement is `apply_kv_entry_pre_on` (server `Results.lean`, its
  new `hNxT : E.NxT = E.Nx`; used by no proof), as the ledger entry says.
- **`lkStep` an update** (13.12.6's draft patch, applied as written; it built on the first try): `lkStep γ Lk R s s' :=
  R ∗ consLk γ Lk s ⊢ |==> consLk γ Lk s'`, `lkStep_of_IL`'s premise with `|==>`, the four users in `InvApply.lean`
  `imod hL`; `SrvLink.lean`: `SrvLate.γp`, `ixLinkAt` holds `monoNatAuthOwn nm.γp 1 (uint.nat s.p)`,
  `srvLink_IL_mono` takes `s'.p = s.p`, the new `srvLink_IL_step` (`p` non-decreasing, `mono_nat_own_update`), the
  movers' `p`-monotonicity (`lkStep_srvLink` and `_relink` take `hp`), and `srvNxT` (persistent, timeless). All
  untrusted, server-internal. Full VM build exit 0 (74285 jobs); tcb `--check` exit 0 (312/0/63), axiom-tok exit 0, mode 480, tier 191, bounds 380; reach (fresh, the scan above plus `nomention` of `lkStep`, `lkStep_of_IL`, `SrvLate`, `SrvLate.γp`, `ixLinkAt`, `srvLink_IL_step`, `srvNxT`, `srvLink`): the same 44 pairs, none for the new names.
- **Steps left (13.12.6's list, all together, since passing `srvLink` to `bootstrap` moves `isServerCI` (45 mentions,
  25 files) and forces every mover's link step):** `NewServer`/`NewServerR` allocate `γw` (and `γp` at publication)
  and pass `srvLink γ γw` (`NewServer.lean:522` passes `TLink.triv` to `bootstrapContractF` today; `NewServerRAt.lean:192`,
  `:206` the same); `isServerCI`/`consInv` onto `srvLink`; the apply loop's link steps (`writes_done` included); `stq`
  ⅛ (ledgered, naming the four axioms); replace `srvEnvOk`'s `E.NxT = E.Nx` by `E.NxT = srvNxT γ.raft γw` and the
  literals' `NxT := srvNxT …`; the producers' callers build `srvNxT`; `au_end_tie_srv` in `envAus_tie`; `ci_swap_auR`
  at the snapshot's prefix; tighten `ixLinkOk`'s first disjunct to `e = p` (this retires `lkStep_srvLink_skip`, which
  then holds only for KV-identity skips: `_skipId`'s); check `KVStoreCore.lean:656`/`:815`. Then `srvRow`.

**13.12.6 Option (A)'s text and the apply package, built (2026-12-06, branch `imgrow11/2026-12-06` off
`imgrow10/2026-12-06` `58cef0855f`; ledger "d6 §13.12.5 option (A)"). (superseded as START HERE by 13.12.7.)** Approved by coordinator-E (#50
7455811135). Steps 1-6 under (A) are **not** started in this commit.
- **Built.** `AEnv.NxT : mvcc.Log → IProp GF := Nx` (`apply/Chain.lean`, after `stq`); `envAus`'s end builder takes
  `(⌜pend ≠ []⌝ -∗ E.NxT (commitLog log pend))` after `E.Nx …`; `certPre`, `certPreT` (`apply/Chain.lean`) and
  `certPreW` (`apply/AuthApplyLatest.lean`) give `E.Nx (oc.logAfter log) ∗ E.NxT (oc.logAfter log)`; the appliers
  (Put, Txn, DeleteRange, LeaseRevoke) pass the target to the end builder; `certPre_backend_applied` returns the pair;
  `envAus_tie` drops the new premise (the bump is step 5); `snapE_NxT`. Server, interim: `srvEnvOk`'s window clause
  pins `E.NxT = E.Nx` (`srvEnvOk_nxT`; the literals keep the default), the eight certificate producers take `□ E.NxT X`
  beside their witness (from `apply.nxPair_of`), `kv_entry_pre_on`/`apply_kv_entry_pre_on` take `hNxT : E.NxT = E.Nx`.
- **State: WIP, not green** (pushed to `imgrow11-wip/2026-12-06`). The apply package built green on the VM (Put, Txn,
  DeleteRange, LeaseRevoke, AuthApplyLatest: exit 0). The second full build stopped on three errors, fixed but not
  rebuilt (the session stopped at its budget): `srvEnvOk`'s window clause is now a triple, so
  `EtcdServer__applyEntryNormal.lean:1280`/`:1957` pass `HEo.2.2.1.2.1` (was `.2.2.1.2`) and `SnapApplyPost.lean:221`
  passes `⟨HenvW.2.2.1.1, HenvW.2.2.1.2.1⟩` (was `HenvW.2.2.1`). **First step:** a full VM build; then the gates (tcb,
  axiom-tok, mode, tier, bounds) and a fresh `nomention` scan (the scratch collection `scan-imgrow11.txt`, not
  committed: the changed names above plus `apply.AEnv` and `isServer` as controls), then push `imgrow11/2026-12-06`.
- **A gap in option A's §1d, found while starting step 3 (not built here):** the link's movers are `lkStep` (`R ∗
  consLk s ⊢ consLk s'`, no update), but moving `ixLinkAt`'s counter authority (`monoNatAuthOwn nm.γp 1 (uint.nat
  s.p)`) needs `mono_nat_own_update`, a `|==>`. So `lkStep` must become `R ∗ consLk s ⊢ |==> consLk s'` (its four
  users in `InvApply.lean`, `hook_set_au`, `writes_doneR`, `skip_doneR`, `ci_advance_au`, are in update contexts:
  `icases hL …` becomes `imod hL …`; `lkStep_of_IL`'s premise gains the `|==>`). `lkMoveK` needs none (`k` only).
  A draft of this, with `SrvLate.γp`, the counter in `ixLinkAt`, `srvLink_IL_step`, the movers' `p`-monotonicity
  (hook/advance `le_refl`, skip/skipId/doneBumped by `word`, `relink` a new `hp` premise) and `srvNxT` (persistent,
  timeless), not built, is the patch `/home/ubuntu/.claude-E/jobs/94365971/tmp/imgrow11/step3-lkstep-srvnxt.patch`.
- **Steps left (all of §13.12.5's steps 1-6, together):** apply the patch and build `SrvLink`/`InvApply`; then
  `NewServer`/`NewServerR` allocate `γw` (and `γp` at publication) and pass `srvLink γ γw`; `isServerCI`/`consInv`
  onto `srvLink`; the apply loop's link steps (`writes_done` included); `stq` ⅛ (srvEnvOk, the literals, ledger);
  replace `srvEnvOk`'s `E.NxT = E.Nx` by `E.NxT = srvNxT γ.raft γw` and the literals' `NxT := srvNxT …`; the callers of
  the producers build `srvNxT` for entry `i` (the prefix through `i` from `kvAppliedL`, the counter's lower bound
  `monoNatLbOwn_get` from the link in `consInv`); `au_end_tie_srv` (the bump) in `envAus_tie`; `ci_swap_auR` at the
  snapshot's prefix; tighten `ixLinkOk`; check `KVStoreCore.lean:656`/`:815`. Then `srvRow`.

**13.12.5 Step 5, the bump in `au_end_tie`: designed, STOPPED before Lean (2026-12-06, branch `imgrow10/2026-12-06`
off `imgrow9/2026-12-06` `0feb3058a6`). (superseded as START HERE by 13.12.6.)** No Lean change. Steps 1-4 and 6 cannot land without step 5
(13.12.3), so none was built. Step 5 as specified needs a channel from the applier to the server's end builder, and
every existing channel is in text an axiom reaches. That hits the stop rule, so this section asks for a ruling.

- **What the bump must do.** The server's end builder at `stq = ⅛` holds four parts of `γs.st`: the store
  invariant's ½, the tie's ¼, the apply thread's ⅛ and the link's ⅛. Both of its steps update `γs.st`: notify
  writes the `pending` component, commit writes the log. So both steps open `consInv` (`applyN`, outside `mvccN`,
  `kvsN` and `winTieN`; the AU's outer mask is `⊤ ∖ mvccN`), and both move the link. `au_end_tie_srv` would capture
  `inv applyN (consInv γA Rw (srvLink γ γw))` and `latePub γw nm` (with `nm.γs = E.γs`) in the persistent closure
  that `envAus_tie` builds at boot. The notify step is easy: the link's eighth is at `(kvModel A₀, pd)` for any
  `pd`, and it moves with the others, keeping `A₀`. The commit step must move `A₀`, which ends at `p`, to the
  committed prefix `At = A₀ ++ [m]`, which ends at `p + 1 = i`. That puts the link in its pending disjunct, and it
  needs `kvModel At = commitLog log pend`.
- **Why the bump cannot know that from what it receives.** `envAus`'s end builder (`apply/Chain.lean:1024`) gets
  `log c pend w`, `wStQ E.γs E.stq log c`, `E.Wt w`, `E.Nx (commitLog log pend)`, the items premise `HT` and
  `winWit`. At the server:
  - `E.Nx` is `kvNxOff` (`∃ A, srvRLogLb A ∗ kvModel A = l`): some committed prefix with that model, of unknown
    length.
  - The window says only `T = itemsOfLog (commitLog log pend)` and `T = itemsOfLog Lt`, with `Lt = kvModel At`
    recorded by `tie_push`. These are lease items, not logs.
  - Comparing prefixes gives `|A'| > |A₀|`. But `A'` can be longer than `At` when the entries after `m` are KV
    identities.
  - With a "one revision per `End`" lemma, `kvModel At ∈ {log, commitLog log pend}`. The case `kvModel At = log`
    (the model says `m` is the identity, but the store committed a revision) is excluded only by the applier's
    post-state, which the apply thread sees at the close, not at the bump.
  - A backend commit can run between `End` and `writes_done`, and it persists `k = p + 1`. So that interval is
    exactly where the readers (`kbIcLaw_srvICF`, step (iv)) need the link exact. A link that is exact only from the
    close on does not serve them.
- **Every carrier is axiom-reached.** By 13.7/B3's paths, the four axioms reach `srvReadFieldsAtM → srvKVInvsM →
  srvKVInvs`.
  - `srvKVInvs` (`InvApplier.lean:448`) pins `⌜E.Nx = kvNxOff …⌝` and holds `srvApi.winTieRes E …`. `winTieRes`
    pins `E.Wt = winTok γt`, and inside it are `winTieInv`, `winTieBody` and `winTok`. So the server can choose
    neither `E.Nx` nor `E.Wt` differently, and the tie's text cannot change.
  - `envAus` sits in `backendOptsOk` (`Chain.lean:2535`), inside `uberIs` (`InvUber.lean:270`), on the
    `srvUberOn` side. It is probably reached the same way (to confirm with a fresh `nomention` scan of `apply.envAus`,
    `srvApi.winTieRes`, `srvApi.winTieBody`, `srvApi.winTok`, `kvNxOff`; not run: the scan needs a full VM build,
    and no Lean changed).
  - `srvLink`, `ixLinkAt`, `SrvLate` and `lkStep` are not reached (13.12's scan). But they only exist on the
    protocol side, and they cannot see the store's outcome.
- **The options, each needing a ruling:**
  - **(A) The end builder takes the entry's target** (13.12's check 1, "under a new builder parameter"). `envAus`'s
    end builder gets one more premise from the caller: the entry's committed target prefix and its length (a
    witness `E.NxAt i (commitLog log pend)`, `NxAt : Nat → mvcc.Log → IProp GF` a new `AEnv` field, default
    `fun _ => E.Nx`; the server's `∃ At, srvRLogLb At ∗ ⌜kvModel At = l ∧ ai0 + |At| = i⌝`). The five applier
    proofs change (1190 lines, lightly), and so does the per-request certificate (`certPreT`) the witness comes
    from. Reached text that changes: `envAus`, and `AEnv` (a new field, as B3's `γl`). It needs a non-author review
    like B3's.
  - **(B) The tie carries the target** (13.12's check 1, "the cheap route"). `tie_push` records the entry's
    index and target prefix beside `Lt`, and `winTieBody` and `tieOk` give `commitLog log pend = Lt` at a non-empty
    commit (a log premise beside `HT`). Reached text that changes: `winTieBody`/`winTieRes`, and `envAus`'s `HT`.
    This needs `HT` strengthened from items to logs, which the five appliers then prove, so it is no cheaper than (A).
  - **(C) Internal only: an inexact pending link, excluded at the close.** Add a third disjunct of `ixLinkOk`
    (`pending`, `kvModel At = kvModel A₀`, the prefix past `p + 1`), plus lemmas: committed prefixes are
    comparable, `kvModel` is monotone, one revision per commit. `writes_doneR`'s step then reads the link's eighth
    against the apply thread's eighth (`lkStep` changed to return `R`). No reached text changes, but the readers in
    `(End, writes_done]` get nothing from the third disjunct, so `kbIcLaw_srvICF` (step iv) cannot be proved over
    it. That defers B2's point instead of meeting it. Not recommended.
  - **Recommended: (A).** It is the only option where the information flows where etcd's code has it: the applier
    knows `rq`, so it knows the outcome.
- **Steps 1-4 and 6 under (A)** (unchanged from 13.12.3):
  1. `NewServer`/`NewServerR` allocate `γw` before `bootstrap` and pass `srvLink γ γw`.
  2. `isServerCI` and the ~46 `consInv γ` mentions move onto `srvLink`.
  3. The movers take their steps: `lkStep_srvLink_hook`, `_skipId`, `_advance`, `lkMoveK_srvLink`;
     `writes_done` passes `_doneBumped` after a bump, or `_relink` with Q3's identity fact. Strengthen `ixLinkOk`'s
     first disjunct to `e = p`, since `skipId` and the close keep the end there (the bump then gets `A₀ = take` of
     `At`).
  4. `stq := ⅛` at the five hypotheses. Ledger it, naming the four §13.7 axioms (`leaseTimeToLive`,
     `rangeStream`, `NewPeerHandler_dist`, `Serve_dist`); no axiom text changes (coordinator-E).
  5. As above, under (A).
  6. `au_restore_tie` (`WinTie.lean:654`) opens `consInv` too and links the snapshot's prefix (`ci_swap_auR`).
- **The other `γs.st` updates** that must also open `consInv` once the link holds an eighth:
  `KVStoreCore.lean:656`, `:815` (the tie-less builders, at the apply thread's ½: check which runs on the server).
  `NewServerRFacts.lean:119` is at the boot, before publication, so the link is in its boot part there.

**13.12.4 Step (i), the contract generalization: accepted as a top-level change, for landing (2026-12-06, branch
`imgrow9/2026-12-06`, off `imgrow8-wip/2026-12-06` merged with `lean`). (superseded as START HERE by 13.12.5.)** `bootstrapContract`/`bootstrapContractF` quantify `∀ Lk Ir` (pre
`Lk.B ∗ ∀ γB, Ir γB`, post `bootOk … (Lk := Lk) (Ir := Ir)`); the producers (`BootBridge`, `BootOne`, `BootUnserved`,
`BootDist`) pass the caller's `Lk Ir` to the axioms; `bootstrapContractF_of` passes them through; `NewServer` specializes at
`TLink.triv`/`fun _ => True`. Those modules build on the VM (exit 0); no full build. Ledger 2026-12-06 "`bootstrapContract`/
`bootstrapContractF` fixed at the trivial link". **Stopped by coordinator-E's condition (#50 7453905614):**
`k8s_robust_single_process.spec`'s hypotheses `Hprem₁`/`Hprem₂` are `⊢ k8s_etcd3N.premises …`/`k8s_compactorN.premises …`,
which unfold to `etcdstart.bootPremise`, so the change strengthens a top-level hypothesis (weakens that theorem, though the
axioms still discharge it). No other top-level statement reaches the contracts (`etc/theorem-loc.py --list-tcb`).
**Decision (Upamanyu, #50 7454979599, relayed by coordinator-E): accepted**, ledgered as a top-level change to
`k8s_robust_single_process` (through `k8s_etcd3N.premises`/`k8s_compactorN.premises` → `etcdstart.bootPremise` →
`bootstrapContract`); the stronger premise is discharged from the same four `bootstrap.wp_proof*` axioms; restating that
example's premises onto the axioms is deferred to #76's conversion of the example. The statement diff (the contracts' before/
after text and the chain, file:line) went with the land request. imgrow9's checks (VM; no Go change, so no Go test step): full build
exit 0 (74293 jobs); every other check of `etc/gates.sh` run alone, exit 0 (tcb `--check` 312 axioms, 0 `sorry`s, 63
opaques; 78 collections; axiom-tok 303 (255 pass, 48 by an entry or pair); mode 485; bounds 380; tier 191 known; api,
links, gen-*, copy-part, goose; locally merge-status selftest, log-new, cachedsize, iris-premise). The sha256 of all 137
`TopLevelRobustness`/`TopLevelDefs` files equals `lean`'s. Reach (fresh, scratch collection `roots .`, `axioms ^$`,
`nomention` of the two contracts, `etcdstart.bootPremise`/`bootPremiseF`, `etcd_dist.bootPremiseDist`,
`MemberDir.bootContract`, `NewServer.specG`/`specCanon`, controls `consInv`, `TLink`; not committed): 8 pairs, only the
controls, in `bootstrap.wp_proofOne`/`wp_proofRestart`/`wp_proofUnserved`/`wp_proof_dist`; none of the changed names. **Next:** step (ii)
of §13.12.3 (`NewServer` passes `srvLink γ γw`), i.e. steps 1-6 of 13.12's item 1, one change.

**13.12.3 The server's instance: a survey, no Lean change (2026-12-06, branch `imgrow8/2026-12-06` off `lean`
`539aa9d7ae`). (superseded as START HERE by 13.12.4.)** The session stopped at its context budget after the survey below; the tree is `lean`'s.
- **Steps 1-6 of 13.12's item 1 are one change, not six.** Once `NewServer` passes `Lk := srvLink γ γw` to
  `bootstrap`, `bootOk`'s `#Hcons` is `inv applyN (consInv γA Rw (srvLink γ γw))`, so `isServerCI` (and the ~46
  `consInv γ` mentions in the server's proofs, 25 files naming `isServerCI`, one of them a spec:
  `Spec/.../EtcdServer__getTxPostLockInsideApplyHook.lean`) must move at the same time, and then every runtime
  mover needs its `lkStep` at `srvLink`. Hook, skip, advance and `wp_ci_get` have theirs (`lkStep_srvLink_hook`,
  `_skip`/`_skipId`, `_advance`, `lkMoveK_srvLink`; the skip's needs `pending = false`, `p < i`, which `skip_done`'s
  callers have). **`writes_done` does not**: at the close the link is either in its pending disjunct (needs the bump
  to have opened `consInv` and moved `A`: step 5, `au_end_tie`) or needs the entry's KV-identity fact (Q3, the
  applier's per-entry contract); and `ci_swap_auR` needs the snapshot's prefix (step 6). The eighth for the link
  (step 4, `stq`) is only usable once `au_end_tie` opens `consInv` (the store's update needs every fraction of
  `γs.st`), and `stq = ¼` is a hypothesis of three lemmas of `WinTieApply.lean` (`envAus_tie` and two more), of `SnapApplyKV.lean:52`,
  `SnapApplyWalk.lean:709`, `EtcdServer__applyEntryNormal.lean:649`. So an unpublished link cannot stand in either:
  `lkStep` consumes its resource `R`, so the server's `½ none` cannot be used to refute the live arm at every step.
- **Step 1 needs a spec change (first start only).** `bootstrapContract`/`bootstrapContractF` (`InvBoot.lean:654`,
  `:685`) are at `bootOk`'s defaults (`TLink.triv`, `fun _ => True`), and `NewServer.specG`'s `#Hboot` takes
  `bootstrapContract`, so `NewServer` cannot choose `srvLink γ γw` after allocating `γw`. Proposed text: `□ ∀ (Lk :
  TLink GF) (Ir : backend.BNames → IProp GF), {{ …as now… ∗ Lk.B ∗ (∀ γB, Ir γB) }} bootstrap cfg {{ … bootOk cfg γ
  id ctxs N dir b (Lk := Lk) (Ir := Ir) }}` (the four axioms are already stated so). Producers to generalize (each
  instantiates the axiom at `TLink.triv` today, a one-line change plus the frame): `etcdstart.BootBridge:202`,
  `BootOne:169`, `BootUnserved:96`, `dist.BootDist:103`; `bootstrapContractF_of`; the consumer `NewServer.lean:519-531`
  passes its link. The texts reached: `NewServer.specG` and every example's `Main.spec` premises through
  `etcdstart.bootPremise`/`bootPremiseF` (stronger premise, supplied from the axioms in their linking modules). Not
  ledgered: no Lean change was made; ledger it before editing. **The restart side needs no spec change:**
  `NewServer.specR` takes `bootstrapRestartContract` (already `∀ Lk Ir`); only the proof-internal `bootstrapAtR`
  (`NewServerRAt.lean:48`, instantiated at `TLink.triv` at `:192`, `:206`) must quantify them too.
- **Suggested order for the next session:** (i) the contract generalization above, `NewServer` still at
  `TLink.triv` (small, green on its own; scan first); (ii) then steps 1-6 as one branch: `γw` before `bootstrap`,
  `isServerCI` with `γw` (its invariant at `srvLink`), the movers' steps, `stq` ⅛ with the freed eighth into the
  publication, `au_end_tie` opening `consInv` at the bump (the step that needs design: it must know the entry
  index and the prefix `A ++ [m]`'s `srvRLogLb`, carried by the per-entry window token, §8 check 1), Q3's identity
  fact at the non-bumped closes, `ci_swap_auR` at the snapshot's prefix; (iii) `srvRow`; (iv) `kbIcLaw_srvICF` (its
  boot arm waits on 13.10.5.1).
- **Checks** (VM, this branch = `lean` + notes): full build exit 0 (74289 jobs); `etc/tcb-report.py --check` exit 0 (312 axioms, 0 `sorry`s, 63 opaques: the baseline); `etc/axiom-tok-check.py --check` exit 0 (303 Prop axioms: 255 pass, 48 by an entry or pair). Reach (fresh, no `--reuse`; scratch collection `roots .`, `axioms ^$`, `nomention` of `consInv`, `TLink`, `bootstrapContract`, `bootstrapContractF`, `bootstrapAtR`, `bootstrapRestartContract`, `etcdstart.bootPremise`, `etcdstart.bootPremiseF`, `NewServer.specG`, `NewServer.spec`, `NewServer.specR`, `NewServer.specRAt`, `NewServer.specOff`, `isServerCI`, `isServer`, `srvLink`, `apply.AEnv.stq`, `srvBeOwn`; not committed): 13 pairs. `consInv`, `TLink`: the four `bootstrap.wp_proof*` (as 13.12); `bootstrapRestartContract`: `bootstrap.wp_proofRestart`; **`apply.AEnv.stq`: the four of 13.7** (`leaseTimeToLive`, `rangeStream`, `NewPeerHandler_dist`, `Serve_dist`, through `kvBk`/`kvOwn`): they quantify over `E`, so step 4 (the server's literal `stq := ⅛`) changes no axiom text, but it is a value those four are used at, to name in the step's ledger entry. **None** for `bootstrapContract`, `bootstrapContractF`, `bootstrapAtR`, `bootPremise`, `bootPremiseF`, `NewServer.spec*`, `isServerCI`, `isServer`, `srvLink`, `srvBeOwn`: the contract generalization (i) and the `isServerCI` move reach no axiom.

**13.12.2 B3 built, green (2026-12-06, branch `imgrow7/2026-12-06`, on `4304ddaf7e`; WIP commit `83afd4d208`).
(superseded as START HERE by 13.12.3.)** Coordinator-E approved B3 with G1/G2 (conditional on a later fresh review, not yet run).
- **Built (texts):** `kvBk E := ∃ B, mvccBackend E.γ ½ B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B`, new field
  `AEnv.γl : GName := 0` (`apply/Chain.lean`; ledger 2026-12-06 "B3"). The apply package's internal defs (`mPre`,
  `mPreAt`, `mPreW`, `mPreV`, `kvOwnPre`, `kvRest`) carry the same `½ ∗ token E.γl`; their proofs pass `(1 : Qp).half`
  to mvcc (any share).
- **G1:** `shareN`, `srvShare γm bk γl := (∃ Pk', mvccBackend γm ½ (etcdStorage bk) Pk') ∨ token γl` and `srvBeOwn` gains
  `inv shareN (srvShare E.γ d E.γl)` (`InvApplier.lean`); `srvShare_alloc` (whole share → half + invariant),
  `srvShare_lend` (half + token + invariant → whole), `srvShare_return` (whole → half + token), `srvBeOwn_share`.
  Allocated in `NewServer.lean` and `NewServerR.lean` right after `mvcc.New` (proof bodies only: the
  `clear hNew hsv` line, `γlk` from `token_alloc`; `γl := γlk` in the literal environments; the `kvBk`/`srvBeOwn`
  builds; the error path's `stop_census_open` at `½`). No spec statement there changed, and `env₀` is unchanged (merge
  points with A2 and `one-spec-m0`: only these proof-body lines).
- **G2:** `AEnv.onBe … (γl)` and `snapE … (γL)` take the new backend's lend token; `beSucc` quantifies it.
  `srvSnapApplied_of_walk` (`SnapApplyPost.lean`) allocates `γL` and the new invariant after `Restore`; the snap lemmas
  take `{γL}`. The retired arm and `γx` are gone.
- **The windows:** `Restore` (`SnapApplyWalk.lean`, lend for good), the merged-snapshot freeze (`SnapSendBranch.lean`,
  lend then return: `mvccImage_snapshot.law` takes the whole share, so the freeze is a window too, which 13.12.1 had
  missed) and the stop (`StopShutdown.lean`, lend for good). New proved mvcc laws `mvccBackend_join.law` (with `▷` on the
  second share, `◇` result: no credits) and `mvccBackend_excl.law`, passed to `applySnapshot`, `applyAll`, `run`
  (`etc/link-lean-first-server.txt`, `Link.lean` regenerated).
- **Where the other ½ is:** boot: `inv shareN` beside the backend in `srvBeOwn` (allocated after `mvcc.New`); before
  publication: same; after publication: not built (the row `Ir` is still `fun _ => True`; `srvRow` not built);
  across `applySnapshot`: the old backend's invariant is lent (holds `token E.γl`) for good at `Restore`, the new
  backend's is allocated after `Restore` at a fresh `γL`, half in it, and goes into the new `srvBeOwn`.
- **Green (re-proving only):** the server's `Link`, then the full VM build, exit 0 (74071 jobs). The fallout fixed
  after the WIP commit: `SnapApplyPost.lean:224`, `NewServer.lean`, `NewServerR.lean` (the persistent share invariant is
  already framed by `iframe #` / `iframe … HshS`, so its separate conjunct went); `StopShutdown.lean:430`,
  `ApplyAllSnap.lean` (four `obtain`s of `beSucc` take its new `γl`; `%trivial` → `%(by trivial)` at Hidx, twice).
  No statement, axiom or `kvBk` text changed.
- **Checks:** `etc/tcb-report.py --check` exit 0 (313 axioms, 0 `sorry`s, 63 opaques, the baseline unchanged);
  `etc/axiom-tok-check.py --check` exit 0 (304 Prop axioms: 256 pass, 48 by an entry or pair); `etc/tier-check.py
  --check` ok (202 known); `etc/bounds-check.py --check` ok (379). Reach (scratch collection, not committed: `roots .`,
  `axioms ^$`, `nomention` of `apply.kvBk`, `apply.AEnv`, `apply.AEnv.γl`, `apply.AEnv.onBe`, `srvShare`, `shareN`,
  `srvBeOwn`, `snapE`, `mvcc.api.mvccBackend_join.law`, `mvcc.api.mvccBackend_excl.law`, `apply.mPre`, `apply.mPreW`,
  `apply.mPreV`, `apply.mPreAt`, `apply.kvOwnPre`, `apply.kvRest`): 52 pairs. `apply.AEnv`: the same 24 axioms as
  13.12.1's scan. `apply.kvBk`, `apply.AEnv.γl`, `apply.mPre`, `mPreW`, `mPreV`, `mPreAt`, `kvOwnPre`: exactly the four
  of 13.7 (`EtcdServer.leaseTimeToLive.wp_proof`, `EtcdServer.rangeStream.wp_proof`,
  `etcd_dist.NewPeerHandler_dist.wp_proof`, `etcd_dist.Serve_dist.wp_proof`), 8 names each. None: `onBe`,
  `srvShare`, `shareN`, `srvBeOwn`, `snapE`, the two new mvcc laws, `kvRest`.
- **Merge points with `one-spec-m0` (03) in `NewServer.lean`/`NewServerR.lean`:** the B3 lines against
  `4304ddaf7e` (old → new numbering). `NewServer.lean`: 4 lines inserted after 1058, `clear hNew hsv` (new 1059-1062: a comment,
  `token_alloc`, `srvShare_alloc`), then one-line edits at old 1518, 1764, 1769, 1784, 2022, 2094, 2119, 2162, 2168,
  2217, 2266, 2352, 2359, 2370, 2385, 2406, 2447, 2499, 2502, 2685, 2865, 2880, 2962, 3023, 3026 (new = old + 4).
  `NewServerR.lean`: 4 lines inserted after 1169 (new 1170-1173), then one-line edits at old 1578, 1832, 1838, 1852,
  2092, 2166, 2191, 2234, 2240, 2290, 2316, 2402, 2409, 2420, 2435, 2454, 2508, 2665, 2685, 2687, 2702, 2785, 2821,
  2824 (new = old + 4). All in proof bodies (`γl := γlk` in the literal environments, the `kvBk`/`srvBeOwn` builds,
  the error path's `stop_census_open` at `½`); no statement line.
- **Next:** the row's other ½ (`srvRow`; the row `Ir` is still `fun _ => True`), after the fresh review of B3.
- **TopLevel grep:** no `Spec/**/TopLevelRobustness.lean` or `TopLevelDefs.lean` mentions `AEnv`.

**13.12.1 Update (2026-12-06, branch `imgrow7/2026-12-06` off `206f35de04`, imgrow6 with `lean` `deab4ab773`).
(superseded as START HERE by 13.12.2.)**
- **Q3, option (a), built** (coordinator-E's approval; 13.5's text updated). `skip_doneR` takes a caller resource
  `(R := True)` with `hL : lkStep γ Lk R s {s with p := i}` and the premise `R -∗` (as `writes_doneR`; its one caller
  `skip_done` passes `True`). New `lkStep_srvLink_skipId` (`SrvLink.lean`, over `lkStep_srvLink_relink`): with `R`
  turning every committed prefix linked at `s` into one of the same KV model ending at `i`, the skip re-links. Item 2
  above is settled. (Also: `SrvLink.lean`'s header named a `lkStep_srvLink_doneId` that does not exist; it now names
  `_relink`, the close's shape.) Proof-internal; no axiom's text, statement, `sorry` or opaque changed.
- **B3 stopped before any Lean change: the design does not say where the other half lives at two points**, and the
  brief's rule is to stop there. `kvBk`'s approved after-text (`∃ B, mvccBackend E.γ ½ B (E.Pk B) ∗ token E.γl ∗
  hookIs B E.f ∗ E.BkTie B`) is not in question; where the other half and the lend token live is.
  - **G1, before the boot backend's row is published.** `kvBk` is first built in `NewServer` (`NewServer.lean:~3024`,
    first start; `NewServerR.lean:~2822`, restart) from `mvcc.New`'s whole share. 13.10.4 allocates the share's
    invariant `inv shareN (srvShare γm d γl γx)` only at the boot backend's first `writes_done`, when the row is
    published. Allocating it needs one of its arms: the half (the apply thread's other half is `kvBk`'s), `token γl`
    (`kvBk`'s) or `token γx` (the published row's). So from `NewServer` to the first `writes_done` the apply thread
    would hold the whole share outside `kvBk`'s form, which 13.10.4 does not say. **Proposed:** allocate the share's
    invariant where `kvBk` is built (and right after `Restore` for a snapshot backend, below), the half in its share
    arm; the server keeps `□ inv shareN (srvShare …)` and (if the retired arm stays) `token γx` beside its current
    backend (`srvBeOwn` or `E.BkTie`: server-internal; a scan must show which axioms, if any, reach the chosen place)
    until the row is published, when they move into `srvRow`'s published arm as 13.10.4 says.
  - **G2, F1's fix fails at `applySnapshot`.** 13.10.4 returns `token E.γl` at the old backend's `Close`. But that
    `Close` runs in a goroutine (`server.go`: `go func() { … oldbe.Close() … }()`, after `s.kv.Restore(newbe)`,
    `s.be = newbe` and the alarm and auth stores' `Recover`), and the new backend's `kvBk` (`snap_applyKV`,
    `SnapApplyKV.lean:59-106`) needs `token γl` on the apply thread before it: the token would be in the goroutine,
    too late. The retire token `γx` is also out of the apply thread's reach at `Restore` (it is in the old row, inside
    the old `Pk`, under the batch lock). **Proposed:** review (b)'s first fix: the lend token per backend. The
    snapshot's environment is already a new `AEnv` (`snapE E … = E.onBe …`, `SnapApplyNames.lean:70`), so
    `AEnv.onBe` takes a fresh `γl'`; the old backend's share stays in its lent arm for good (its law there is (2b)'s
    retired case anyway), and the retired arm and `γx` are not needed (`srvShare γm bk γl := (∃ Pk', mvccBackend γm
    ½ (etcdStorage bk) Pk') ∨ token γl`). `kvBk`'s text is unchanged by this (it names `E.γl`); `AEnv`'s new field is
    `γl` as approved.
  - **Not in question:** no `bootstrap.wp_proof*` text changes (none of `Spec/…/etcdserver/bootstrap*.lean` names
    `kvBk` or `AEnv`); the four reaching axioms are 13.7's (`leaseTimeToLive`, `rangeStream`, `NewPeerHandler_dist`,
    `Serve_dist`), reviewed in `b1-b-server.md` §3.2.
  - **What B3 then costs** (for the next session): `kvBk` and `AEnv.γl` (`apply/Chain.lean`); the apply package's
    re-packing of `kvBk` (`WriteLemmas`, `AuthSteps`, `ApplyRec`, `Chain.lean`'s `mvccBackend E.γ 1` in its internal
    definitions at `:1857-1936`, which take any share); the server's three whole-share windows, each joining the halves
    by a new mvcc API law `mvccBackend_join.law` (13.10.4, proved in `mvcc/Api/SnapLaws.lean` by `hookP`'s agreement,
    linked through `ApiResults.lean` and passed as a `.law` hypothesis to `applySnapshot`, `applyAll`'s merged
    snapshot and `Cleanup`/`run`): the merged-snapshot freeze (`SnapSendBranch.lean:659-731`, lent and given back),
    `Restore` (`SnapApplyWalk.lean:513`, `SnapApplyKV.lean:106`: new share invariant, fresh `γl'`) and the stop
    (`StopShutdown.lean:515-632`); the allocations in `NewServer`/`NewServerR`.
- **Reach** (VM, this commit; scratch collection `roots .`, `axioms ^$`, `nomention` of `apply.kvBk`, `apply.AEnv`,
  `skip_doneR`, `lkStep_srvLink_skipId`, `lkStep_srvLink_relink`, `lkStep`, `srvLink`, `consInv`; not committed): 32
  pairs. `apply.kvBk`: 13.7's four. `consInv`: the four `bootstrap.wp_proof*` (as 13.12). The new and changed names
  reach none. **`apply.AEnv` itself is mentioned by 24 axioms** (the four of `kvBk`, `monitorClusterVersions`,
  `monitorStorageVersion`, `RequestProgress_dist`, `Watch_dist`, the 15 `etcd_dist.authd.*_dist`, and
  `etcd_noRefusal`): B3's new field `γl` changes the structure all of them quantify over or name, so its review
  covers 24 axioms, not only `kvBk`'s four (the field is unconstrained outside `kvBk`, so likely harmless, but it is
  their text's type).
- **Item 1 (the server's instance) not started**: it is independent of B3 except the row, but the first step (the
  boot link `srvLink γ γw` passed to `bootstrap`) moves every `consInv γ` of the server's proofs at once (13.12 item 1),
  more than this session's budget.


/-
**The interim restart axiom** (2026-11-27; premises to axioms: until then the Iris premise
`etcdstart.bootPremiseR` of the closed single-process theorem): `bootstrap(cfg)` on a stopped member's
data directory (`Spec/.../etcdserver/bootstrapRestart.lean`). **Interim: retired when #34's stage 5
proves `bootstrap`'s restart branch** over its callees (`bootstrapWALFromSnapshot`, `bootstrapClusterWithWAL`,
`bootstrapRaftFromWAL`, `Finalize`'s `cl.Recover`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRestart

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **Interim trust boundary: `bootstrap(cfg)` on a stopped member's data directory**
(`bootstrap.specRestart`; interim, retired when #34 proves the restart branch). Its content is the restart
contract `bootstrapRestartContract` (`InvRestart.lean`: its docstring says what each premise, precondition
and post row is and why), which the closed theorems took as an Iris premise at the stopped member's id and
directory; here at Go's values (`bootGo.id`, `bootGo.dir`) under `bootstrap.spec`'s premises.

Why it is true of Go (`server/etcdserver/bootstrap.go` at the etcd pin): with a WAL in the dedicated WAL
directory (`srvFiles`: the files of an earlier incarnation of member `id`, `wal.Exist` true) `bootstrap` takes
the `haveWAL` branch: it opens the snapshot directory and the backend (the image `D`), recovers the WAL's
snapshot and records (`bootstrapWALFromSnapshot`, not forcing a new cluster: `ForceNewCluster` false), builds
the cluster from the WAL's metadata (`bootstrapClusterWithWAL`: the member id and cluster id the WAL's, no
remote, no request sent), finalizes it (`cl.Recover` from the backend's buckets: the image's members at its
committed log, whose peer URLs are the boot log's, so `Members()` answers the directory's `bootGo.dir`; the
cluster version the image's, `clusterVerLogOk`) and builds raft's restart (`bootstrapRaftFromWAL`: no peers,
`RestartNode`, the storage rebuilt from the records). Each step either returns an error (`bootstrap` closing
what it opened) or leaves what `bootOkR` names. The id the WAL records is `id`, Go's for this member, one of
the peers (the premise `bootGo.id cfg U ∈ bootGo.ps U token`), so raft's configuration names a voter of the
boot log. Go evidence: `examples/etcd/restart1` and `examples/etcd/restartN` (`TestRun`) stop a member and
build it again on its data directory through this branch.

**Commit within the last index** (C1 of the review of 2026-11-28, after walfiles-fold): Go's restart read and
`σ` agree only for WALs whose reader's fold (the records `ReadAll` keeps, from the start) has its commit ≤ its
last index at every prefix (otherwise `Save(hs{T1,C1}, ents 1..6)`, `SaveSnapshot(3)`, `Save(hs{T1,C4}, [])`,
`SaveSnapshot(4)` gives `σ` no entries, Go `[5 6]`). The precondition carries it: `walFilesC`'s `walCommitLe Hs`
(R3-31, 2026-11-29, approved by coordinator-E on #50), which excludes that history, and with it the reviewer's
variant with a dangling `SaveSnapshot(20@2)` inserted before `Save(C4)` (`/shared/tmp/r3-review/review.md` F1, Go
test `TestR3EagerCommitLe`), which the eager fold's `walCommitLeFrom walFresh Hs`, the condition until then,
admitted. The callers prove it from the durability invariant's `HistReadOk` (the stop at the whole history, a
crash at its prefix), so it is a condition of this axiom that every caller discharges.

**The consistent index's rows** (bootstrap restart S4-A, 2026-12-02; reviewed by etcd-grove-03, #50
7360750935). The post's index is at the pair predicate `srvCIP cl γA.reg γA.dn` (until then `srvCITriple0 cl`),
which admits a pair at raft term `0` only when the index is a boot index, with the boot ended (`bootEnded γA`)
and the protocol's names carrying the boot flag and dead count (`ApplyNames.bt`, `.dn`). Why it holds of Go:
- every load of the index in `bootstrap` runs before `SetRaftTerm` (`bootstrap.go:273`, `:491`, `:629`), at
  raft term `0`. Each reads the stored index of the backend `ci` names at the time, which is that backend's
  opened index: the boot index.
- a retired backend is closed before the swap that retires it (`recoverSnapshot`, `bootstrap.go:490`), and
  `Close` waits for the backend's run loop (`backend.go:483-488`). No commit hook of a retired backend runs
  after the swap, so the dead backends' mirrors are fixed.
- after `bootstrap` returns, the only `SetBackend` is `applySnapshot`'s (`server.go:1083-1091`), which runs
  after the boot has ended, and it is not a boot swap. The boot's end is the post's `bootEnded`.
(keepfix (c) step 2, 2026-12-10, T1′/T3; coordinator-E #84 7582099257, 7582484398) `srvCIP`'s case at a non-zero
raft term `rt` carries the term's certificate `srvRtCert cl k rt` (raft committed the log through some `c ≥ k` at a term
at most `rt`), and its boot case is at raft term `0` only; the post's lock row `metaTMR` tags the raft-term key with the
same certificate. Why it holds of Go (fork `94728676f`): the raft-term key's only writer skips raft term `0`
(`schema/cindex.go:83-86`, called from `cindex.go:149`), the saved term is the Ready's hard-state term set before the
save (`raft.go:226`), raft raises its commit only at its current term, and the boot's loads run at raft term `0`
(above). At a first start the stored index is `0` (`HmEmpty`), so nothing needs a certificate.
(Amendment 3, E #84 7586153844) The snapshot directory's images (`srvImageM`, in the pre's `snapDirPre`/`snapDirInvH`
and the post's `snapDirInvH`) certify a `.snap.db`'s raft-term key (`rkCert`), and the recover case takes it of the
recovered `.snap.db` `Ds`: premises the statement reads; the post's directory invariant is the pre's, and `bootstrap`
writes no `.snap.db` (it renames the one there to the backend, `storage/backend.go:66-124`, `OpenSnapshotBackend`).
At a restart the seed `SetRaftTerm(st.Term)` (`bootstrap.go:724`) raises the term to the WAL's hard state's, which
certifies its commit (T4, `bootOkRK`'s `HrtC`, framed from the contract's T5 premise, as is the raft-term key's
certificate `rkCert`): the boot index is at most that commit after the catch-up.
**The apply thread's state in a restart** (AR-9, 2026-12-02, the coordinator's decision, #50 7360985100;
a weakening of the post). `bootOkR`'s `Hthr` is `∃ k, applyThread γA ⟨k, γA.m0.1, 0, false⟩` with
`k = γA.m0.1 ∨ k = 0` and the load's supply `ciLoadSup` (until then `k = γA.m0.1` only). Why it holds of
Go: a restart with a backend file reloads the index from it (`recoverSnapshot`: `ci.ConsistentIndex()` after the
swap only `if beExist`), the loaded state `k = γA.m0.1`; one without swaps in the snapshot's backend and
loads nothing, and nothing loads it before the apply loop, so `k = 0`, with the stored pair (`srvCIPair`)
and the boot index (`bootIdx`) that the boot minted for its load. A fresh start's `bootOk` is unchanged.
No statement changes beyond what `bootOk` and `bootOkR` carry. **The restart directories' row and the WAL area's
share** (AR-10 graceful rows, 2026-12-03; coordinator-E's OKs #50 7391515618, 7394149881; reviews
`notes/axiom-review/walarea-share-laws.md`, `restartdirs-bootstrap-posts.md`): the contract's pre lends the files at a
named area with its share (`walAreaHeld`) and the two directories' claims (`srvRestartDirs`), and its post (`bootOkR`,
whose WAL slot carries the share) gives them back: `bootstrap` only probes the directories (`TouchDirAll`,
`IsDirWriteable`, which removes its `.touch`) and lends the area to `Reopen`. A stronger pre, so the axiom claims less. (F1, 2026-12-04) The body's steps on the snapshot directory's claim (`snap.snapDirOwn`, inside the invariant `snapDirInvH` the contract lends) are `bootstrapSnapshot`'s (`bootstrap.go:242-285`): `TouchDirAll`'s probe, a regular file's create and remove at `.touch` (`fileutil.go:41,44`, the one name the fact leaves out), and three `RemoveMatchFile`s (`bootstrap.go:251,261,272`; `fileutil.go:178-200`), which only remove. None makes a directory, so the claim's no-directory fact holds after the call as before (`notes/axiom-review/snapdirown-nodir.md`). (F1 option 2, 2026-12-04, coordinator-E #50 7420468359, 7427334283) The contract's handle is `snapDirPre ∨ snapDirInvH` (a crash image's pinned handle, or a graceful stop's open one) and its post gives back `snapDirInvH`: the pinned case claims no more than the open one, since the proved `snapDirPre_open` turns `snapDirPre` into `snapDirInvH` by a ghost update, and in the open case the persistent handle comes back unchanged. The body's steps above keep the invariant's stronger form: `.touch` (6 bytes) is the one name they create, so the claim's name-length fact (every name of it holding something, in any crash keeping its committed entries, is at most 255 bytes) holds after the call as before, and during the prefix nothing else in Go touches `member/snap` (rafthttp and the apply loop, the snapshot directory's other users, start after `bootstrap`; `notes/axiom-review/snapdir-pin.md`). -/
-- (AR-10 graceful rows, step 3, 2026-12-03: `walHistH` says nothing is purged, `d.cut = 0`; step 4, the same day) The
-- contract's pre takes the files nothing purged, maybe torn (`srvFilesRTA`, `walFilesRT`'s `d.cut = 0`; until then
-- `srvFilesCHA`, no cut), so `bootOkR`'s `wal.restartOk` (the reopened WAL's history purge-free, `walReopened`'s
-- `d.cut = 0`) is justified by its pre: Go's `bootstrap` neither purges nor creates WAL files on this path. A stop's
-- files are so (`walFilesAt_walFilesRT`, `StopShutdown.lean`). (AR-10 graceful, 2026-12-04) **Implied by a linked
-- theorem, kept until (B1)**: the contract is now in the cores' form (`bootstrapRestartContract`'s docstring, "In the
-- cores' form"), and the server `Link`'s `wp_bootstrapRestartContract : bootstrap.specRestartContract` (this axiom's
-- statement, `bootstrapRestartContract_of_core` over `wp_bootstrapRestartBranchT`/`RecoverT`) proves it over the
-- `links_pending` entries (`notes/bootstrap-restart-s5.md`, "Remaining: B1"): once they are proved, the axiom goes and
-- `etcd_restart_safe_single_process` takes the linked theorem.
-- (#88 B9, 2026-12-05, coordinator-E's OK #88 7437441933) The backend's `isBolt` in the post now holds, under
-- `metalock`, the committed version's synced mark (`metaR`'s `syncedB B C.txid`): exactly what the proved `bolt.Open`
-- mints, and true of the translated bbolt fork only by its F1 fix (`upamanyus/bbolt@9084601`: `writeMeta` holds
-- `metalock` across the meta's `fdatasync`) and `Open`'s sync of the whole file before mapping it (c5a6065/2f6fcff:
-- a restart after a kill between a meta write and its sync). A pin bump that drops either breaks a bbolt proof, not
-- this axiom silently. Review: `notes/axiom-review/bootstrap-synced.md` (survives) **Nothing purged** (B4-R gap 3(a), 2026-12-05;
-- coordinator-E #50 7437778064): the pre's files and the post's reopened WAL (`walReopened`, `walHistH`) also say
-- `d.pur = 0`, the post's from the pre's. This is true with `MaxWALFiles = 0`, which every covered deployment sets
-- (`srvMonitorsOff`: `MaxWALFiles ↦□ 0` on every start path), so the server never purges: only a purge raises `pur`
-- (`PurgeDefs.lean`), and a crash keeps it at `0`. If a deployment enables purging, these rows must be revisited.
-- (4(b), coordinator-E #84 7594968835, 7595595651) **Ahead images: robust core only.** This contract's pre is a graceful
-- stop's image (`srvDiskImageAt`'s `wal.stopImage`: the backend's index `i` at or below the WAL's commit), so `bootstrap`'s
-- `catchUpWithBackend` (bootstrap.go:759-819) takes its first branch here and writes nothing. A crash image whose
-- backend is ahead of the WAL is covered by the proved robust contract `bootRestartS.kept`
-- (`examples/etcd/dist/crash/robust/BootRestartComp.lean`), not by this axiom; theorem A does not reach it.
axiom bootstrap.wp_proofRestart : bootstrap.specRestart (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

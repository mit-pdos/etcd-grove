/-
(F12 (D1) t0, 2026-12-10, coordinator-E #84 7594618493; ledger "F12 (D1) t0") **What a first start's torn route at
(D) needs from `wal.ValidSnapshotEntries`**: a `?` law, an explicit hypothesis of the linked first-start torn result
(`bootFirstG.haveWAL_tornA0_linked`, `robust/BootFirstHardPathLinked.lean`), as `wal.ValidSnapshotEntries.tornLaw`
(`ValidSnapshotEntriesTorn.lean`) is of the restart's.

**The case.** `memberAreasLeft`'s case (D) (`BootLeft.lean`): a first start's WAL, `Create`'s (`walFresh`, durable
history `[]`), whose raft loop's first `Save` was torn by a crash, its reader meeting a `Type`-0 record (`walFilesTorn`,
the witness `walTornI`). Go (fork `94728676f`) keeps the WAL (`Unsaved` does not answer `true`) and runs
`bootstrapBackend(cfg, true)`: its `recoverSnapshot` takes `ValidSnapshotEntries`' newest pair. At `Create`'s `(0, 0)`
`RecoverSnapshotBackend` skips (`0 ≤ ci`), no `.snap.db` is opened, and `openWALFromSnapshot` fails on the torn files
(`Fatal`). `bootstrapBackend.specRestartAt true` (the proved spec, no snapshot directory, `D = ∅` and an absent `db`
allowed) needs exactly this law of its `ValidSnapshotEntries` (`recoverSnapshot.specAt`'s `hVSE` at `nt = true`): on the
torn files, the base pair or an error. `wal.ValidSnapshotEntries.spec`'s torn disjunct does not give it: it admits any
whole snapshot record of the pre-crash history `H0` past the torn `Save`'s start.

**Why it is satisfiable: the premise `snapNoDbs`.** With `snapNoDbs` (the member's snapshot directory holds no `.snap.db`),
the torn `Save` holds no snapshot record: a snapshot record in a first start's first `Save` is a snapshot the member
received, and rafthttp saves its `.snap.db` (`snapshotter.SaveDBFrom`, synced) before the raft loop sees the message
(`rafthttp`'s snapshot handler, then `Process`); the apply thread's own snapshots come after the first `Save`. So only
`Create`'s `(0, 0)` is valid, and the newest pair is the files' base pair (`basePair walFresh`).

**Why the premise is needed (the counterexample without it).** The law is over files, and without `snapNoDbs` the
files admit a state it would be false at: a torn first `Save` whose frames hold a whole, CRC-valid snapshot record at an
index above `(0, 0)` (a `SaveSnap` of a received snapshot) followed by a frame whose type byte a crash tore to `0`.
`ValidSnapshotEntries` (no `default` arm) reads past the `Type`-0 record and returns that pair, above the base. Nothing in
`walFilesTorn` rules it out (the spec's torn disjunct admits any whole snapshot record of the pre-crash history);
`snapNoDbs` does, since such a record's `.snap.db` would be in the directory.

**The premise holds at every reachable first-start crash**: no member, boot or joining, receives a snapshot before its
first durable `Save` (raft's `RecentActive` gate, `raft.go:667`, and a follower sends only after its `Save`; two Go tests,
`/shared/tmp/ps2/f12/reach/`, #84), so a first start's crash leaves no `.snap.db` in `member/snap` (`snapLeft`'s
`namesIn hs [.touch, db]`).

`snapNoDbs` is a borrowed resource, given back with the files: the claims on every index's `.snap.db` name, free in every
crash (`snapFreeAllQ` at some fraction, `bootstrapSnapshot`'s post `snapFreeAll` at the member's data directory). The file
extension has no persistent fact of a name's absence. Lean-first; not proved (`?`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The member's snapshot directory holds no `.snap.db`** (see the file header): for the data directory `dd` whose WAL
directory is the area's, the claims (at some fraction `q`) on every index's `.snap.db` name of `dd`'s snapshot directory,
each free in every crash (`snapFreeAllQ`). -/
def snapNoDbs (a : WalA GF) : IProp GF :=
  iprop(∃ (dd : GoString) (q : Qp), ⌜a.dir = srvWalDirOf dd⌝ ∗
    snapFreeAllQ (snap.snapDBPath (config.snapDirOf dd)) q)

/-- **(D)'s torn first-start files** (the law's form): `walFilesTorn` at `Create`'s contents and the empty history, with
`snapNoDbs`. -/
def walFilesTornF (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  iprop(walFilesTorn a id cid σ Hs ∗ ⌜σ = walFresh ∧ Hs = []⌝ ∗ snapNoDbs a)

end defs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The first-start torn law** (see the file header): `ValidSnapshotEntries` on (D)'s torn first-start files
(`walFilesTornF`), not torn-outcome (`nt = true`): an error with the files back, or pairs whose newest is the files' base
pair, `Create`'s `(0, 0)`, with the files back. -/
abbrev wal.ValidSnapshotEntries.tornFreshLaw : Prop :=
  wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) true (fun _ => walFilesTornF) walFilesTorn
    (fun _ => iprop(True)) (fun _ => iprop(False))

end spec

end EtcdGrove
end Perennial

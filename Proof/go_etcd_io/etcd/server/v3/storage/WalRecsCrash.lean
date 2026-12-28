/- Lean-first (no Rocq counterpart).

# The WAL's files after a crash (etcd-dist D6, task T5)

`notes/etcd-dist-d6.md` §2 (the row "`srvFiles` from the crash frame") and §6 (T5);
`notes/wal-p8-handoff.md`. A member machine that crashes restarts `NewServer` on its data directory,
whose WAL `bootstrap` opens and reads. The graceful restart takes the closed WAL's files
`walFiles a id cid σ true` (`WalRecs.lean`, what `WAL.Close` leaves); after a crash this module makes
the same files from the WAL's crash (`walCrashWal` over `walStCrashS`, `wal/CrashS.lean`), with one difference:

**`walFilesC`, the files a crash left** (`walFiles` without its synced mark `walSyncedLb a.dir |H|`).
A crash keeps the abstract state's synced mark (`walCrash`: `m` unchanged, `{d with H := I, ..}`), so
the new generation's state is synced up to the old mark only, although every byte on disk is durable
(the crash's `fileStart`). Raising the mark at boot is a ghost step of the WAL's invariant that no
lemma provides yet (`notes/wal-p8-handoff.md`, "The synced mark after a crash"); nothing on the
restart path needs it: `ReadAll` in write mode syncs and returns the mark (`WAL__ReadAll`'s post), and
`Open`/`ReadAll` take no mark. The graceful files give the crash ones (`walFiles_walFilesC`), so a
contract stated over `walFilesC` covers both.

**`walFilesC_crash`**: from the crash view, the old generation's `walDiskAt` at the WAL's directory
(given back), its synced mark `n` and name, and the new generation's lock token and the directory's
call permission's half (what the program's boot holds): a position `j` with `n ≤ j ≤ |H|` such that
the files hold whatever the prefix `H.take j` reads as (`walRead`), as `walFilesC` of the same area at
the new generation's WAL names. Whether the read succeeds is the caller's (the server's durability
invariant says what every prefix from the synced mark reads as: T2's `CrashReadsHold`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CrashS
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section pure
variable [GooseExts]

theorem walSrvHist_take_eq (H : List (WalOpG WalEnt)) (j : Nat) :
    walSrvHist (H.take j) = (walSrvHist H).take j := by
  unfold walSrvHist; rw [List.map_take, List.map_take]

theorem walEntsSized_take {H : List (WalOpG WalEnt)} (h : walEntsSized H) (j : Nat) :
    walEntsSized (H.take j) := by
  intro hs es ho
  rw [List.map_take] at ho
  exact h hs es (List.mem_of_mem_take ho)

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The files of the WAL in the area and directory `a`, as a crash left them, hold the records `σ`,
its metadata the member `id` of the cluster `cid`** (exclusive, timeless): `walFiles` without the
synced mark (see the file header): the durable state `d`, its name durable, the generation's lock
free, the call permission's half of the directory, what a restart reads from it `σ` (`walRead`), its
metadata, `sized` as `walFiles`'.

(Row 3, 2026-11-28, approved by coordinator-E on #50 with F1, `notes/axiom-review/row3-reader-packet.md`)
The files' history is named, `Hs` (`walSrvHist d.H = Hs`), so that `bootstrap`'s restart contract passes it
through to its post (`wal.restartOk`); and (F1) every prefix of the reader's fold (the kept records, folded
from the start) has its commit at or below its last index (`walCommitLe Hs`, raft's `committed ≤ lastIndex`):
without it the reader and Go's `ReadAll` part ways (the review's history `Save(hs{T1,C1}, 1..6);
SaveSnapshot(3); Save(hs{T1,C4}, []); SaveSnapshot(4)`, `examples/axiomcx/row3reader/`: `walRead` gives no
entries, `bootstrap` entries `[5 6]`, where `walCommitLe` fails after `Save(C4)`: commit 4, last index 3).
(R3-31, 2026-11-29, approved by coordinator-E on #50) Until then the eager fold's `walCommitLeFrom walFresh Hs`,
which a dangling snapshot record above the final commit satisfies on that history (`SaveSnapshot(20@2)` inserted
before `Save(C4)` lifts the eager fold's last index to 20) while the reader and `ReadAll` still part ways:
`/shared/tmp/r3-review/review.md` F1, Go test `TestR3EagerCommitLe`. (Lean's `walFiles` asks the eager fold and
the reader to give the same `σ`, which makes the two conditions coincide; this text dropped that and kept the
eager condition.) The invariant proves the reader's form of every crash prefix (`HistReadOk`).
(Item 2, coordinator 2026-11-28) Every index of the history within raft's room (`walIdxLe (2 ^ 61 - 1) Hs`):
a restart hands the history to the durability invariant, which keeps it (`HistReadOk`); the stop gets it
from the invariant at `Close` (`walFilesAt`, `rnWalClosedW`), a crash from the invariant's prefix.

The files do not constrain the purge position (`d.pur`, which `walFilesC_crash` takes from the old state):
`bootstrap` reads the files from the start snapshot's record on, and nothing purges a WAL file etcd still
needs only while `MaxWALFiles = 0` (the deployment's configuration, `srvMonitorsOff`, `InvMonitors.lean`: no
`purgeFile` of the WAL directory runs). A purge would drop files whose records `walRead Hs` still folds. -/
@[no_expose] def walFilesC (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (sized : Bool := false) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walSrvHist d.H = Hs ∧ walRead Hs = some σ ∧ walCommitLe Hs ∧ walCommitMono Hs ∧
      walIdxLe (2 ^ 61 - 1) Hs ∧ d.metadata = walMetaEnc id cid ∧ d.sized = true ∧
      (sized = true → walEntsSized d.H)⌝)

instance walFilesC_timeless (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (sized : Bool) : Timeless (walFilesC (GF := GF) a id cid σ Hs sized) := by
  unfold walFilesC; infer_instance

/-- **A closed WAL's files at the history `Hs`** (internal): `walFiles` with its history named, what
`Close` leaves from the history it closed at (`walHistH_closeAU`). (AR-10 graceful rows, 2026-12-03) Nothing
purged (`d.cut = 0`, `walHistH`'s), so that the graceful image's files are `walFilesRT` (`walFilesAt_walFilesRT`). (2026-12-28)
Its incarnation recorded clean (`walCleanI`, `WAL.Close.specClean`), so that they are `walFilesR` (`walFilesAt_walFilesR`). -/
@[no_expose] def walFilesAt (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (sized : Bool := false) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walSyncedLb a.dir i d.H.length ∗
    WalFs.walNamed a.dir i ∗ WalFs.walCleanI a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walSrvHist d.H = Hs ∧ walRead Hs = some σ ∧ d.metadata = walMetaEnc id cid ∧ d.sized = true ∧
      (sized = true → walEntsSized d.H) ∧ walCommitLeFrom walFresh (walLive Hs) ∧ d.cut = 0 ∧ d.pur = 0⌝)

/-- **What a restart reads from closed files** (`walRead_readShape`). -/
theorem walFilesAt_readShape (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (sized : Bool) :
    walFilesAt (GF := GF) a id cid σ Hs sized ⊢ walFilesAt a id cid σ Hs sized ∗
      ⌜walEntsWf σ ∧ ((σ.snap = none ∧ σ.base = entryID.mk (W64 0) (W64 0)) ∨
        ∃ m, σ.snap = some (SnapshotM.mk [] m) ∧ σ.base = entryID.mk m.Term' m.Index')⌝ := by
  unfold walFilesAt
  iintro ⟨%inc, %d, H1, H2, H3, H6, H4, H5, %hp⟩
  isplitl [H1 H2 H3 H4 H5 H6]
  · iexists inc, d
    iframe H1 H2 H3 H4 H5 H6
    ipureintro; exact hp
  · ipureintro; exact walRead_readShape hp.2.1

/-- **A closed WAL's files are files a crash may leave** (the synced mark forgotten), given the history's
indices within raft's room (item 2) and its reader's fold's commit-le (R3-31, `walCommitLe`). -/
theorem walFilesAt_walFilesC (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (sized : Bool)
    (hidx : walIdxLe (2 ^ 61 - 1) Hs) (hcl : walCommitLe Hs) (hmono : walCommitMono Hs) :
    walFilesAt (GF := GF) a id cid σ Hs sized ⊢ walFilesC a id cid σ Hs sized := by
  unfold walFilesAt walFilesC
  iintro ⟨%i, %d, Hd, -, Hn, -, Hu, Hc, %hf⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  ipureintro
  exact ⟨hf.1, hf.2.1, hcl, hmono, hidx, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1⟩

/-- **The files' history's indices are within raft's room** (item 2). -/
theorem walFilesC_idxLe (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (sized : Bool) :
    walFilesC (GF := GF) a id cid σ Hs sized ⊢ walFilesC a id cid σ Hs sized ∗ ⌜walIdxLe (2 ^ 61 - 1) Hs⌝ := by
  unfold walFilesC
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf⟩
  isplitl [Hd Hn Hu Hc]
  · iexists i, d
    iframe Hd Hn Hu Hc
    ipureintro; exact hf
  · ipureintro; exact hf.2.2.2.2.1

/-- **The files' history's read has its commit within its last index** (`walCommitLe`, R3-31; for the
restart's handover, `wal.restartOk_startRK`). -/
theorem walFilesC_commitLe (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (sized : Bool) :
    walFilesC (GF := GF) a id cid σ Hs sized ⊢ walFilesC a id cid σ Hs sized ∗ ⌜walCommitLe Hs⌝ := by
  unfold walFilesC
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf⟩
  isplitl [Hd Hn Hu Hc]
  · iexists i, d
    iframe Hd Hn Hu Hc
    ipureintro; exact hf
  · ipureintro; exact hf.2.2.1

/-- (R3-38, review F1) **The files' history's saved commits are monotone** (`walCommitMono`; for the
restart's handover, `wal.restartOk_startRK`). -/
theorem walFilesC_commitMono (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (sized : Bool) :
    walFilesC (GF := GF) a id cid σ Hs sized ⊢ walFilesC a id cid σ Hs sized ∗ ⌜walCommitMono Hs⌝ := by
  unfold walFilesC
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf⟩
  isplitl [Hd Hn Hu Hc]
  · iexists i, d
    iframe Hd Hn Hu Hc
    ipureintro; exact hf
  · ipureintro; exact hf.2.2.2.1

/-- **The WAL's files after a crash** (see the file header): the area `a` of the old generation's WAL
names `a.W`, the new generation's `W'`; the old state `d` given back. -/
theorem walFilesC_crash (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (d : WalDur) (n : Nat) (id cid : w64)
    (hmd : d.metadata = walMetaEnc id cid) (hsz : d.sized = true) (hes : walEntsSized d.H) :
    letI := a.ext; letI := a.semOk; letI := a.has
    WalFs.walCrashWal a.W W' ∗ WalFs.walDiskAtI (W := a.W) a.dir i d ∗
      WalFs.walSyncedLb (W := a.W) a.dir i n ∗ WalFs.walNamed (W := a.W) a.dir i ∗
      WalFs.walUnlockedTok (W := W') ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ⊢
      WalFs.walDiskAtI (W := a.W) a.dir i d ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ d.H.length⌝ ∗
        ∀ σ : StorContents, ⌜walRead ((walSrvHist d.H).take j) = some σ ∧
            walCommitLe ((walSrvHist d.H).take j) ∧ walCommitMono ((walSrvHist d.H).take j) ∧
            walIdxLe (2 ^ 61 - 1) ((walSrvHist d.H).take j)⌝ -∗
          walFilesC { a with W := W' } id cid σ ((walSrvHist d.H).take j) true := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hd, #Hs, #Hn, Hu, Hc⟩
  icases WalFs.walDiskAt_crash_keepS a.W W' a.dir i d n $$ Hcs Hd Hs Hn with
    ⟨Hd, %I, %k, ⟨%hI, -⟩, Hd', -, #Hn'⟩
  obtain ⟨j, hj1, hj2, rfl⟩ := hI
  iframe Hd
  iexists j
  isplitr
  · ipureintro; exact ⟨hj1, hj2⟩
  iintro %σ ⟨%hr, %hcl, %hmono, %hidx⟩
  unfold walFilesC
  iexists 0, { d with H := d.H.take j, cut := k, unl := min d.unl (d.H.take j).length, pur := min d.pur (d.H.take j).length }
  iframe Hd' Hn' Hu Hc
  ipureintro
  refine ⟨walSrvHist_take_eq d.H j, hr, hcl, hmono, hidx, hmd, hsz, fun _ => walEntsSized_take hes j⟩

end defs

end EtcdGrove
end Perennial

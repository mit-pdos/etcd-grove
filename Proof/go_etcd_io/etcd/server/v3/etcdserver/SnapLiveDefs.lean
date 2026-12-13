/- Lean-first (no Rocq counterpart).

**The live install's vocabulary at a crash-mode member** (M6b-6, d4-hsc, 2026-12-11; DRAFT for coordinator-E and
proving-2, #92): what the apply thread holds of the data store (`robust/DataRep.lean`) at a lent (crash-mode) member, and
what `applySnapshot.specSnapM (some L)` (`Spec/.../EtcdServer__applySnapshot.lean`, its crash arm) takes and gives back. The install
itself is the data store's three updates of liveinst T1 (`robust/DataLive.lean`, landed): `dataLiveTake` (in `applyAll`,
as the plain path's `snapDir_take`), `dataLive_ren` (`OpenSnapshotBackend`'s `renStep`), `dataLive_dur` (on
`renamedDur`: the old open retires) and `dataLive_open` (the new open's mode). No custody law of our own: the rename
does not touch the old open, which keeps committing until `go oldbe.Close()` (server.go:1151-1158 at the fork
94728676f) and retires at the rename's `syncDir` (finding-10 design, E #92 7589517631).

* `srvLiveTk`: piece 1's ticket row `L.Tk` at the current backend's inode `i0`, its directory `J` and the applied index
  `ai`: the store and the client's halves at `run true` (`(J, i0)`), the take ticket `dataTakeFree g x0` with the bound
  `x0 ≤ max c0 ai` (M6b-6's carry: `c0` raft's restart commit `commit0`), the store's snapshot directory, the client's
  step and sync laws (`dataLive_open`'s);
* `srvLiveTaken`: the same after `dataLiveTake` at the image `j` (the ticket in flight, the source's half claim, the
  image's certificate; D26: the ticket at the image's data), what `applySnapshot.specSnapM`'s crash arm takes;
* `srvSnapAppliedCrash` (since data-r5 lead 13 in `SrvStore.lean`, over `SrvStore`): `srvSnapAppliedG` at the crash mode: the new backend's stop channels at its inode `is`
  (`srvStopChansM (some is)`), code's share of the path at `srvRowShare`, the ticket back at `j` (`srvLiveTk … is J j`),
  no server removal counter (the data store's `γrm`).

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentMode
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataLive

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust
open mvcc.api (mvccLeases)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The data store's names the server is tied to**: the store at the configuration's data directory, its roots well
formed. -/
structure SrvData (GF : BundledGFunctors) where
  c : DataN
  cl : DataCl GF
  g : DataG
  γt : GName

/-- **The live install's ticket at a crash-mode member** (piece 1's `L.Tk`; see the file header) at the current
backend's inode `i0` in the directory `J` and the applied index `ai`, `c0` raft's restart commit (`RNNames.commit0`):
the store (`isDataStore`, born, the WAL store born), its roots; the client's halves of the abstract state and the view
at `run true` at `(J, i0)` (what `dataLive_ren` opens); the take's ticket `dataTakeFree g x0` at a ceiling `x0` at most
`max c0 ai` (proving-2 #92 7608450761: at an install `x0 < j`, from `ai < j`, server.go:1057, and `c0 < j`,
`rnRestartOk_winAbove`); the store's snapshot directory, its images at the client's certificate `cl.imgC` (the
transport's `srvImageM`, P21, E #92 7608881033) and its removal facts the store's (`dataRmG`: what `dataLiveTake` takes
and `storage.Release` removes under); the client's step and sync laws (what
`dataLive_open` takes for the new open). -/
def srvLiveTk (dd : GoString) (S : SrvData GF) (c0 : Nat) (i0 J : Fs.Ino) (ai : w64) : IProp GF :=
  iprop(⌜S.c.dd = dd ∧ Fs.RootsOk S.c.R⌝ ∗ isDataStore S.c S.cl S.g S.γt ∗ dataBorn S.c.γf ∗ walBornG S.g.γbn ∗
    Fs.osRoots (L := hG.goose_localGS) S.c.R ∗
    (∃ d : DataAbs, ghostVar S.g.γa (1 : Qp).half d) ∗ dataView S.g (.run true, J, i0) ∗
    (∃ x0 : Nat, dataTakeFree S.g x0 ∗ ⌜x0 ≤ max c0 (uint.nat ai)⌝) ∗
    snapDirInvH (config.snapDirOf dd) S.c.γd S.cl.imgC (dataRmG S.c S.g) ∗
    backend.kbStepI S.cl.KBc S.cl.IC ∗ backend.kbSyncI S.cl.KBc S.cl.Out)

/-- **The ticket after the live take of the image `j`** (`dataLiveTake`'s output, `srvLiveTk`'s rows but the free
ticket): the ticket in flight at the ceiling `x0` below `j` at the image's data `D` (D26), the live mark, code's half of the claim on the source
`<j>.snap.db` in the directory `js` naming the inode `isrc` (the file lent to the store), the image's certificate
at its data `D` (`dataImgG`: the WAL born and the client's image certificate). -/
def srvLiveTaken (dd : GoString) (S : SrvData GF) (i0 J : Fs.Ino) (j : w64) (D : backend.Data) : IProp GF :=
  iprop(⌜S.c.dd = dd ∧ Fs.RootsOk S.c.R⌝ ∗ isDataStore S.c S.cl S.g S.γt ∗ dataBorn S.c.γf ∗ walBornG S.g.γbn ∗
    Fs.osRoots (L := hG.goose_localGS) S.c.R ∗
    (∃ d : DataAbs, ghostVar S.g.γa (1 : Qp).half d) ∗ dataView S.g (.run true, J, i0) ∗
    (∃ x0 : Nat, dataTakeLive S.g x0 j D ∗ ⌜x0 < uint.nat j⌝) ∗ dataLMark S.g j ∗
    (∃ (js isrc : Fs.Ino), storage.snapHeldQ (snap.snapDBPath (config.snapDirOf dd) j) (1 : Qp).half js
      (fun i' => iprop(⌜i' = isrc⌝)) iprop(True)) ∗
    □ dataImgG S.c S.cl S.g j D ∗
    snapDirInvH (config.snapDirOf dd) S.c.γd S.cl.imgC (dataRmG S.c S.g) ∗
    backend.kbStepI S.cl.KBc S.cl.IC ∗ backend.kbSyncI S.cl.KBc S.cl.Out)

/-- **The member's ticket, as piece 1's `L.Tk`** (#92, the `hL` tie approved by the d4-hSC lead): the server's data
directory field at the store's (`L.Tk` names no directory: this row ties `srvSnapResL`'s `DataDir` row to `S.c.dd`),
`srvLiveTk` at it, and the client's payload at every registered image (`S.cl.imgC j Dj ==∗ S.cl.KBc Dj Dj`, what
`applySnapshot`'s crash arm takes at the image: OPEN, item 1 of the M6b-6 draft, waiting on proving-2). -/
def srvLiveTkS (s : Loc) (S : SrvData GF) (c0 : Nat) (i J : Fs.Ino) (ai : w64) : IProp GF :=
  iprop(srvCfgFieldAddr s go!"DataDir" ↦□ S.c.dd ∗ srvLiveTk S.c.dd S c0 i J ai ∗
    □ (∀ (j : w64) (Dj : backend.Data), S.cl.imgC j Dj ==∗ S.cl.KBc Dj Dj))

/-- **A lent start's ticket is the member's data store `S`'s** (what the member's mode guarantees, `L.Mem s γr nid c0`
implies it for some `S`, at `L.Tk` and `L.Rm`; the proof of `applyAll.specSnapM (some L)` takes that implication): the ticket is
`srvLiveTkS s S c0` at every backend's names (the overlay's ticket does not read them), the removal facts the store's (`dataRmG`, P17's `srvSnapROL`), the raft node's snapshot location for the member `nid` is the store's snapshot directory, the
store's image certificate is the server's (`srvImageM`), and the client's index reader is the meta index. -/
def SrvLentAt (Tk : backend.BNames → Fs.Ino → Fs.Ino → w64 → IProp GF) (Rm : w64 → IProp GF) (s : Loc) (γr : ReadNames) (nid : w64)
    (c0 : Nat) (S : SrvData GF) : Prop :=
  (∀ (γB : backend.BNames) (i J : Fs.Ino) (a : w64), Tk γB i J a = srvLiveTkS s S c0 i J a) ∧ Rm = dataRmG S.c S.g ∧
  γr.raft.raft.snapLoc nid = some S.c.γd ∧
  (∀ (j : w64) (Dj : backend.Data), S.cl.imgC j Dj = srvImageM γr.raft.raft j Dj) ∧
  (∀ (D' : backend.Data) (m : MetaCI), metaIs D' m → S.cl.idx D' = uint.nat m.1)

end defs

end EtcdGrove
end Perennial

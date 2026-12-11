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
  image's registry entry), what `applySnapshot.specSnapM`'s crash arm takes;
* `srvSnapAppliedCrash`: `srvSnapAppliedG` at the crash mode: the new backend's stop channels at its inode `is`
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
ticket): the ticket in flight at the ceiling `x0` below `j`, the live mark, code's half of the claim on the source
`<j>.snap.db` in the directory `js` naming the inode `isrc` (the file lent to the store), the image's entry in the
store's registry at its data `D` (`dataImgG`: `γs`'s fragment and the client's image certificate). -/
def srvLiveTaken (dd : GoString) (S : SrvData GF) (i0 J : Fs.Ino) (j : w64) (D : backend.Data) : IProp GF :=
  iprop(⌜S.c.dd = dd ∧ Fs.RootsOk S.c.R⌝ ∗ isDataStore S.c S.cl S.g S.γt ∗ dataBorn S.c.γf ∗ walBornG S.g.γbn ∗
    Fs.osRoots (L := hG.goose_localGS) S.c.R ∗
    (∃ d : DataAbs, ghostVar S.g.γa (1 : Qp).half d) ∗ dataView S.g (.run true, J, i0) ∗
    (∃ x0 : Nat, dataTakeLive S.g x0 j ∗ ⌜x0 < uint.nat j⌝) ∗ dataLMark S.g j ∗
    (∃ (js isrc : Fs.Ino), storage.snapHeldQ (snap.snapDBPath (config.snapDirOf dd) j) (1 : Qp).half js
      (fun i' => iprop(⌜i' = isrc⌝)) iprop(True)) ∗
    □ dataImgG S.c S.cl S.g j D ∗
    snapDirInvH (config.snapDirOf dd) S.c.γd S.cl.imgC (dataRmG S.c S.g) ∗
    backend.kbStepI S.cl.KBc S.cl.IC ∗ backend.kbSyncI S.cl.KBc S.cl.Out)

/-- **`applySnapshot.specSnapM`'s crash post** (`srvSnapAppliedG` at the crash mode; see the file header): the swapped
server's rows as `srvSnapAppliedG`'s, the new backend's at its inode `is` (`srvStopChansM (some is)`, the apply
thread's share of its open token), code's share of the backend path's claim at `srvRowShare` in the directory `J'`
naming it, the backend's file there, the ticket back free at the ceiling `j` at `(J', is)` (`dataLive_dur`'s
`dataTakeFree g j`, the store's view at `run true` after the new open's commit invariant, `dataOpenDone_step`). In
place of the plain post's server removal counter `monoNatAuthOwn γt 1 (j + 1)`: the store's (`γrm` at `j + 1`, raised
by `dataLive_dur`). -/
def srvSnapAppliedCrash (s ep : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (d : mvcc.KBReal) (A' : List EntryModel) (dd : GoString)
    (S : SrvData GF) (c0 : Nat) (γn : NetNames GF) (t : Loc) (c : TrN GF) (idm : w64) (lp al ast cl : Loc) :
    IProp GF :=
  iprop(∃ (γ' : ApplyNames) (TM' : MetaCI → IProp GF) (E' : apply.AEnv GF) (b' : GoInterface)
      (st' : ApplyState) (d' : mvcc.KBReal) (x' : apply.ApplyKV) (cs' : Loc) (L : List w64) (is J' : Fs.Ino),
    ⌜beSucc γ E γ' E' ∧ E'.BkTie = srvBkTie d' ∧ d'.P = d.P ∧
      E'.RO = srvRestOwnH E'.authMode d'.γB cl (srvObjsOn al ast lp cl d'.be) ∧
      loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' ∧
      x'.log = kvModel γr.kv A' ∧ x'.crev = crevOf γr.kv A' ∧
      x'.chain = apply.alarmChain E.authOn false false ∧
      (∀ f, (netRh γn).member f → f ≠ idm → f ∈ L)⌝ ∗
    isServerM s γ' ci TM' E' ρ γr ∗
    epAppliedIAddr ep ↦ sv.Metadata'.Index' ∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' ∗
    epDiskSnapAddr ep ↦ sv.Metadata'.Index' ∗ epMemSnapAddr ep ↦ sv.Metadata'.Index' ∗
    epConfState ep cs' ∗ csOptA cs' DFrac.discard sv.Metadata'.ConfState' ∗
    applyThread γ' st' ∗ applyBackend γ' ci b' ∗ srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
    srvApplyKVM s E' ρ.wait γ' ρ.lw x' (kvAuth γr.kv A') ∗ srvRestM E' γr A' ∗
    -- the new backend at the crash mode, at its inode `is`
    srvStopChansM (some is) γr.raft.raft.cl γ' d' ∗ backend.bOpen d'.γB (srvOpenQ E'.authMode) ∗
    backend.bPathQ d'.γB.db (config.backendPathOf dd) srvRowShare J' ∗ backend.bFile d'.γB (config.backendPathOf dd) ∗
    -- the ticket back, at the image's index
    srvLiveTk dd S c0 is J' sv.Metadata'.Index' ∗
    trLive γn t c L ∗
    (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E'.γ ∗ ⌜kv = E'.kv⌝))

/-- **The member's ticket, as piece 1's `L.Tk`** (#92, the `hL` tie approved by the d4-hSC lead): the server's data
directory field at the store's (`L.Tk` names no directory: this row ties `srvSnapResL`'s `DataDir` row to `S.c.dd`),
`srvLiveTk` at it, and the client's payload at every registered image (`S.cl.imgC j Dj ==∗ S.cl.KBc Dj Dj`, what
`applySnapshot`'s crash arm takes at the image: OPEN, item 1 of the M6b-6 draft, waiting on proving-2). -/
def srvLiveTkS (s : Loc) (S : SrvData GF) (c0 : Nat) (i J : Fs.Ino) (ai : w64) : IProp GF :=
  iprop(srvCfgFieldAddr s go!"DataDir" ↦□ S.c.dd ∗ srvLiveTk S.c.dd S c0 i J ai ∗
    □ (∀ (j : w64) (Dj : backend.Data), S.cl.imgC j Dj ==∗ S.cl.KBc Dj Dj))

/-- **A lent start's ticket is the member's data store `S`'s** (what the member's mode guarantees, `L.Mem s γr nid c0`
implies it for some `S`, at `L.Tk` and `L.Rm`; the proof of `applyAll.specSnapM (some L)` takes that implication): the ticket is
`srvLiveTkS s S c0`, the removal facts the store's (`dataRmG`, P17's `srvSnapROL`), the raft node's snapshot location for the member `nid` is the store's snapshot directory, the
store's image certificate is the server's (`srvImageM`), and the client's index reader is the meta index. -/
def SrvLentAt (Tk : Fs.Ino → Fs.Ino → w64 → IProp GF) (Rm : w64 → IProp GF) (s : Loc) (γr : ReadNames) (nid : w64)
    (c0 : Nat) (S : SrvData GF) : Prop :=
  (∀ (i J : Fs.Ino) (a : w64), Tk i J a = srvLiveTkS s S c0 i J a) ∧ Rm = dataRmG S.c S.g ∧
  γr.raft.raft.snapLoc nid = some S.c.γd ∧
  (∀ (j : w64) (Dj : backend.Data), S.cl.imgC j Dj = srvImageM γr.raft.raft j Dj) ∧
  (∀ (D' : backend.Data) (m : MetaCI), metaIs D' m → S.cl.idx D' = uint.nat m.1)

end defs

end EtcdGrove
end Perennial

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

/-- (P15 (b) (C), E #92 7617223469; γco 7617365909/7617378841) **The backend `γB` is the store's current open**, the
member's `L.Bk` (`SrvLent.Bk`, `srvSnapResL`'s row): the open `o` with the backend mode's saved sync output `dataOutw o
S.cl.Out` at `γB`'s `gout`, and code's half of the generation's current open `γco` at `o` (`dataCurOwn`). What the
store's floor raise at the snapshot's durable commit takes with `bSynced` (`dataFloorDur.law`, `rmOpt_of_floor`); the
live install takes code's half for the durable rename (`dataLive_dur`) and gives it back at the new open. -/
def srvLentBk (S : SrvData GF) (γB : backend.BNames) (_i : Fs.Ino) : IProp GF :=
  iprop(∃ (o : DataO) (gout : GName), backend.bModeGout γB gout ∗
    savedPredOwn gout DFrac.discard (dataOutw o S.cl.Out) ∗ dataCurOwn S.g o)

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
at its data `D` (`dataImgG`: the WAL born and the client's image certificate); (P15 (b) (C)) code's half of the
current open `γco` (`srvLentBk`'s, for `dataLive_dur`). -/
def srvLiveTaken (dd : GoString) (S : SrvData GF) (i0 J : Fs.Ino) (j : w64) (D : backend.Data) : IProp GF :=
  iprop(⌜S.c.dd = dd ∧ Fs.RootsOk S.c.R⌝ ∗ isDataStore S.c S.cl S.g S.γt ∗ dataBorn S.c.γf ∗ walBornG S.g.γbn ∗
    Fs.osRoots (L := hG.goose_localGS) S.c.R ∗
    (∃ d : DataAbs, ghostVar S.g.γa (1 : Qp).half d) ∗ dataView S.g (.run true, J, i0) ∗
    (∃ x0 : Nat, dataTakeLive S.g x0 j D ∗ ⌜x0 < uint.nat j⌝) ∗ dataLMark S.g j ∗
    (∃ (js isrc : Fs.Ino), storage.snapHeldQ (snap.snapDBPath (config.snapDirOf dd) j) (1 : Qp).half js
      (fun i' => iprop(⌜i' = isrc⌝)) iprop(True)) ∗
    □ dataImgG S.c S.cl S.g j D ∗
    snapDirInvH (config.snapDirOf dd) S.c.γd S.cl.imgC (dataRmG S.c S.g) ∗
    backend.kbStepI S.cl.KBc S.cl.IC ∗ backend.kbSyncI S.cl.KBc S.cl.Out ∗
    (∃ o : DataO, dataCurOwn S.g o))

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
    -- (P15 (b) (C)) the new backend is the store's current open
    srvLentBk S d'.γB is ∗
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
store's image certificate is the server's (`srvImageM`), the client's index reader is the meta index, and (P15 (b) (C)) the
mode's current-open row `Bk` is the store's (`srvLentBk`). -/
def SrvLentAt (Tk : Fs.Ino → Fs.Ino → w64 → IProp GF) (Rm : w64 → IProp GF)
    (Bk : backend.BNames → Fs.Ino → IProp GF) (s : Loc) (γr : ReadNames) (nid : w64)
    (c0 : Nat) (S : SrvData GF) : Prop :=
  (∀ (i J : Fs.Ino) (a : w64), Tk i J a = srvLiveTkS s S c0 i J a) ∧ Rm = dataRmG S.c S.g ∧
  γr.raft.raft.snapLoc nid = some S.c.γd ∧
  (∀ (j : w64) (Dj : backend.Data), S.cl.imgC j Dj = srvImageM γr.raft.raft j Dj) ∧
  (∀ (D' : backend.Data) (m : MetaCI), metaIs D' m → S.cl.idx D' = uint.nat m.1) ∧
  (∀ (γB : backend.BNames) (i : Fs.Ino), Bk γB i = srvLentBk S γB i)

/-- **What `applySnapshot`'s code leaves at a crash-mode member** (M6b-6; `snapWalkPost` at the crash mode,
`applySnapshot_walkCrash`): the new backend's stop channels at its inode `isN` (`isStopChansM … (some isN)`, the live
open's), the live install's ticket back at `(J', isN)` (`srvLiveTk`) in place of the server's removal counter, code's
share of the backend path's claim at `J'` (`bPathQ … srvRowShare J'`) in place of the whole claim. -/
def snapWalkPostCrash (s ep : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (d : mvcc.KBReal) (D : backend.Data) (A A' : List EntryModel)
    (x : apply.ApplyKV) (ss : Loc) (dd : GoString) (hk : Loc) (S : SrvData GF) (c0 : Nat) (γn : NetNames GF)
    (t : Loc) (c : TrN GF) (rs : trIds) (idm : w64) (lp al ast cl : Loc)
    (memI : GMap w64 apply.MemberM) (quota : w64) (wad : time.Duration) (Lr : List w64)
    (recs : List (w64 × w64 × w64)) (U : List w64) (reqOf : w64 → w64) : IProp GF :=
  iprop(∃ (d' : mvcc.KBReal) (π0 : ApplyPhys) (g : GoFunc) (up' : Loc)
      (opts' : apply.ApplierOptions) (L : List w64) (spc : Loc) (jf : Nat)
      (γcf : GName) (w0 : GoInterface) (RD0 : IProp GF) (up : Loc) (lg : Loc) (ua : GoInterface)
      (isN J' : Fs.Ino),
    ⌜d'.P = d.P ∧ d'.cm = true ∧ π0.m0 = (sv.Metadata'.Index', π0.m0.2) ∧ mvcc.bridgeParams d'.P ∧
      (∀ f, (netRh γn).member f → f ≠ idm → f ∈ L) ∧ g ≠ func.nil ∧
      opts'.Logger' = lg ∧ opts'.KV' = E.kv ∧
      opts'.AlarmStore' = al ∧ opts'.AuthStore' = auth.authIface ast ∧
      opts'.Lessor' = lease.lessorIface lp ∧ opts'.Cluster' = cl ∧
      opts'.ConsistentIndex' = ciIface ci ∧ opts'.Backend' = srvBeIface d'.be ∧
      opts'.QuotaBackendBytesCfg' = quota ∧ opts'.WarningApplyDuration' = wad ∧
      opts'.RaftStatus' = interface.mkOk EtcdServer.ty.PointerType #s ∧
      opts'.SnapshotServer' = interface.mkOk EtcdServer.ty.PointerType #s⌝ ∗
    -- the snapshot's backend and what reads and writes it (persistent)
    backend.isBackend d'.γB d'.P (mvcc.api.mvccW d'.gx)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (metaTMR γr.raft.raft.cl (futPhys π0 d'.γB) d'.γB d.P)) d'.be ∗
    -- (2026-11-02, branch `snap-window`) its hooks the server's `s.beHooks` (`OpenSnapshotBackend`'s)
    backend.hooksAt d'.be (storage.hooksIface hk) ∗ structFieldRef EtcdServer go!"beHooks" s ↦□ hk ∗
    backend.isStopChansM d'.γB d'.P (mvcc.api.mvccW d'.gx)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (metaTMR γr.raft.raft.cl (futPhys π0 d'.γB) d'.γB d.P)) d'.be (some isN) ∗
    mvcc.keySized d'.γB d'.P d'.be ∗
    backend.hooksOk d.P (fun _ => mvcc.api.mvccW d'.gx)
      (fun γB => batchLockInv (γ.withPh (futPhys π0 γB)) (metaTMR γr.raft.raft.cl (futPhys π0 γB) γB d.P)) (storage.hooksIface hk) ∗
    isServerCI s (γ.withPh (futPhys π0 d'.γB)) ci γr.raft.raft.cl TRow.triv (srvLink γr.raft.raft ρ.lw) ∗
    hookSpec (γ.withPh (futPhys π0 d'.γB)) ci γr.raft.raft.cl (metaTMR γr.raft.raft.cl (futPhys π0 d'.γB) d'.γB d.P) ρ.lw #g ∗
    monoListIdxOwn γ.fut jf (futPhys π0 d'.γB, γcf) ∗ applyRegd (γ.withPh (futPhys π0 d'.γB)) ∗
    srvBeRO d' ∗
    srvWAddr s ↦□ w0 ∗ srvLgAddr s ↦□ lg ∗
    waitOk w0 RD0 (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ∗
    -- the apply thread's own (spatial); (P6.2) the hook frozen at `g` (strict M1 had the exclusive
    -- half `plHook d'.γB g`; the mvcc merge, 2026-11-06, takes `lean`'s frozen hook)
    backend.plHookRO d'.γB g ∗
    applyThread (γ.withPh (futPhys π0 d'.γB)) (stLoaded (γ.withPh (futPhys π0 d'.γB))
      { k := W64 0, p := sv.Metadata'.Index', eff := sv.Metadata'.Index', pending := false }) ∗
    applyBackend (γ.withPh (futPhys π0 d'.γB)) ci
      (interface.mkOk go_etcd_io.etcd.server.v3.storage.backend.backend.ty.PointerType #d'.be) ∗
    dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d') ∗ srvBemuReaderAt s E.γbe E.γlv ∗
    -- (2026-12-05, `/version`'s item 1) the live flag, for the new `srvBeOwn`
    dghostVar E.γlv (DFrac.own 1) false ∗
    srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d'.be ∗
    -- (d6 round (B) B2, gap (ii)) the apply thread's lend halves, back from the relink and `srv_be_swap`, for the new `srvBeOwn`
    lendHalf ρ.lw false ∗ unbumpWit ρ.lw ∗
    srvLiveTk dd S c0 isN J' sv.Metadata'.Index' ∗ srvLentBk S d'.γB isN ∗
    authBeOn ast d'.be ∗ clusterBeOn cl d'.be ∗ lease.lessorBeOn lp d'.be ∗
    lease.leaseOwn (mvccLeases E.γ) Lr (mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A'))) ∗
      lease.lessorRdOf (mvccLeases E.γ) ∗
    lease.leaseRevokers (mvccLeases E.γ) Lr ∗
    apply.ltHalf E Lr ∗ apply.ltHalf E Lr ∗ apply.everOwn E (U ++ recs.map (·.1)) ∗
    □ ([∗list] x ∈ recs, lease.leaseReqIs (mvccLeases E.γ) x.1 (reqOf x.1)) ∗
    -- (2026-11-04, the lease-expiry plan's step 2) the lessor's range deleter (`srvApplyKV`'s): its
    -- owner's half at the store's `Write` (the mvcc merge, 2026-11-06: `lean`'s `lease.rdAt
    -- (mvcc.api.mvccLeases E.γ) E.s`, the deleter at every watchable store over the inner store, restated at the
    -- API's `mvccDeleter`)
    -- (R4, 2026-11-07) the walk rebuilds it for the new closure after `lessor.Recover`, from
    -- `KV.Write.contract` at the store handle's type (`applySnapshot_walk`)
    (∃ rd : GoFunc, lease.rdOwn (mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ) ∗
    -- (R4, 2026-11-07) the store's builders, the old applier's (`applierFor_envAus`), for the new
    -- applier's options
    apply.envAus E (srvApi.srvChan γ ρ.lw) ∗
    apply.bkRT d' ∗
    -- (2026-11-02, the backend-auth-split stage) the cluster's buckets idle, the others a part (the
    -- lease-expiry plan's S2–S4: the image's lease bucket kept; P6.2: the part by the auth mode)
    backend.rbOwnIn d'.γB membership.clusterBkts
      (<[go!"alarm" := ∅]> (<[go!"lease" := ((backend.rbData d.P D).lookup go!"lease").getD ∅]> (backend.rbData d.P D))) ∗
    backend.rbPart d'.γB (restSet E.authMode)
      (<[go!"alarm" := ∅]> (<[go!"lease" := ((backend.rbData d.P D).lookup go!"lease").getD ∅]> (backend.rbData d.P D))) ∗
    -- (P6.2, 2026-11-03) the apply thread's share of the new backend's open token by the mode
    membership.clusterMem cl memI ∗ backend.bOpen d'.γB (srvOpenQ E.authMode) ∗
    -- (2026-11-02, the backend-auth-split stage) the new backend's pool of readers
    backend.bkRPool d'.γB d'.P d'.be ∗
    -- (strict M1) the store, restored: its open token, its backend's whole share, the apply thread's
    -- halves at the image's committed log (the mvcc merge: its model, `kvModel`)
    mvcc.api.mvccOpen E.γ ∗
    mvcc.api.mvccBackend E.γ 1 d' (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (metaTMR γr.raft.raft.cl (futPhys π0 d'.γB) d'.γB d.P)) ∗
    srvApi.wStQ E.γs E.stq (kvModel γr.kv A') (crevOf γr.kv A') ∗ srvApi.crOwn E.γs (crevOf γr.kv A') ∗
    -- (item 7b F4) the apply thread's window token at no window (the walk freed it)
    E.Wt none ∗
    trLive γn t c L ∗ srvLgReader s ∗
    epAppliedIAddr ep ↦ sv.Metadata'.Index' ∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' ∗
    epDiskSnapAddr ep ↦ sv.Metadata'.Index' ∗ epMemSnapAddr ep ↦ sv.Metadata'.Index' ∗
    epConfStateAddr ep ↦ spc ∗ csOptA spc DFrac.discard sv.Metadata'.ConfState' ∗
    backend.bPathQ d'.γB.db (config.backendPathOf dd) srvRowShare J' ∗ backend.bFile d'.γB (config.backendPathOf dd) ∗ alarmBeOn al d'.be ∗
    -- (2026-11-01, J8a) the old KV's reader resource of the auth store (`NewUberApplier` takes none)
    E.RD ∗
    -- (d6 round (B) B2) the new applier at the new names' channel (`srvChan` reads the current physical names)
    (∀ E1 : apply.AEnv GF, apply.backendOptsOk E1 (srvApi.srvChan (γ.withPh (futPhys π0 d'.γB)) ρ.lw) opts' -∗
      apply.uberIs E1 (srvApi.srvChan (γ.withPh (futPhys π0 d'.γB)) ρ.lw) up' opts' ∗
        apply.uberOwn E1 (srvApi.srvChan (γ.withPh (futPhys π0 d'.γB)) ρ.lw) up' (apply.alarmChain E1.authOn false false)) ∗
    srvUberApplyAddr s ↦ (interface.mkOk apply.uberApplier.ty.PointerType #up' : GoInterface) ∗
    -- what is left of the old applier's: (P6.2, 2026-11-03) the auth row by the mode
    -- (`snapAuthRowM`: on, the new backend's at the image's state; until then the old one's
    -- `srvAuthApplyRes`, and the old backend's buckets, which nothing used)
    revAuth E x.log ∗
    snapAuthRowM E.authMode s E (srvApi.srvChan γ ρ.lw) ua ast γr A' d'
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (metaTMR γr.raft.raft.cl (futPhys π0 d'.γB) d'.γB d.P)) g ∗
    RD0 ∗ apply.uberOwn E (srvApi.srvChan γ ρ.lw) up x.chain)
    -- (the mvcc merge) `lean`'s post also held the watchable store's own closer's parts (`wsk`'s
    -- `stopc`, `mvcc.stopCloser`, `mvcc.wsWaiter`, from `restorePre_of_apply`): over the API the
    -- store's close right is `mvccOpen E.γ` above.

end defs

end EtcdGrove
end Perennial

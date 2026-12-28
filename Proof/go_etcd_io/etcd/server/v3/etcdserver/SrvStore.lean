/- Lean-first (no Rocq counterpart).

**The member's data store as the live install sees it** (data-r5 lead 12, 2026-12-13; #92 7666225375 as refined here;
ledger "`SrvStore`: the live install over the store's interface"; I-S, I-B, I-L): `SrvLentAt` (`SnapLiveDefs.lean`) pins
the overlay store (`Tk = srvLiveTkS`, `Rm = dataRmG`, `SrvData`), so the born store's restart mode (`restartDMB`, whose
ticket is `bornRunCode ∗ DataDir ↦□`) cannot meet `SrvLent.memOk`. Here the statement is over one record, `SrvStore`, that
both stores instantiate; the live install's consumers (`ApplyAllSnapCrash`, `applySnapshot.specSnapM (some _)`'s
`srvLiveTaken`, `SnapApplyWalkCrash`) are to be ported onto its fields and its two laws:

* `take.law` (`applyAll`'s live take, `robust/DataLive.lean`'s `dataLiveTake`): the ticket and a saved image `j` above
  the applied index and raft's restart commit give the ticket in flight `Tkn i J j D`, the image's certificate, and
  code's half claim on `<j>.snap.db`;
* `install.law` (`applySnapshot`'s `OpenSnapshotBackend` and after: `dataLive_renM`, `dataLiveRecOpen`, `dataLive_dur`,
  `dataPostRunL` in one): from `Tkn`, the client's payload at the image and the commit obligation `icLaw`, the rename's
  update `Qr`, the new open's file input and mode `bm`, the mode's commit law at the apply protocol's lock, and, from the
  open's output, the ticket back at the new backend's names and inode (`Tk γB is J j`), code's name row for the backend
  path, and the removal facts up to `j` using the WAL receipt supplied before the rename.

`icLaw` is the **commit obligation** at a cluster (codex-1's T3-open alignment, #92 7666253833): the overlay's
`srvLentIC.law`. The born store's obligation, `srvLentICB.law` at its `(c, γf, γb, r)`, names the stage names only its
ticket knows, so its ticket in flight `Tkn` carries it and its `icLaw` is the cluster's equation `cl = c.cl` (data-r5
lead 13, ledger 2026-12-13, "the commit obligation in the ticket"). Defs tier: definitions only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapLiveDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentMode
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 backend

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- (I-S, I-B, I-L) **The member's data store as the live install sees it** (see the module docstring): its data and
snapshot directories, image certificates, index reader, removal facts, the install ticket at a running backend
(`Tk γB i J ai`), the ticket in flight after the live take of the image `j` at its data `D` (`Tkn i J j D`, with the
client's payload at the image), the WAL commit receipt its removal facts need (`Cb`), and the commit obligation `icLaw`. -/
structure SrvStore (GF : BundledGFunctors) where
  dd : GoString
  γsd : GName
  img : w64 → Data → IProp GF
  idx : Data → Nat
  Rm : w64 → IProp GF
  Tk : BNames → Fs.Ino → Fs.Ino → w64 → IProp GF
  Tkn : Fs.Ino → Fs.Ino → w64 → Data → IProp GF
  Cb : Nat → IProp GF
  icLaw : Cluster → Prop

/-- (I-S, I-L) **The live take** (`dataLiveTake`'s statement over the fields): the ticket at the running backend `(γB, i,
J)` and the image `j` saved in the store's snapshot directory, above the applied index `ai` and raft's restart commit
`c0`, give the ticket in flight at the image's data `Dj`, its certificate, and code's half claim on `<j>.snap.db` (in
the directory `js`, naming the inode `isrc`, the file lent to the store). Borrow the current path to pin
the directory `J` for the rename and return the path for OpenSnapshotBackend. -/
abbrev SrvStore.take.law (S : SrvStore GF) (c0 : Nat) : Prop :=
  ∀ (γB : BNames) (i J : Fs.Ino) (ai j : w64), uint.nat ai < uint.nat j → c0 < uint.nat j →
    ⊢ £ 1 -∗ £ 1 -∗ S.Tk γB i J ai -∗ snapSaved S.γsd j -∗
      bPathQ γB.db (config.backendPathOf S.dd) srvRowShare J -∗
      |NC={⊤}=> bPathQ γB.db (config.backendPathOf S.dd) srvRowShare J ∗ ∃ (Dj : Data) (js isrc : Fs.Ino), S.Tkn i J j Dj ∗ □ S.img j Dj ∗
        storage.snapHeldQ (snap.snapDBPath (config.snapDirOf S.dd) j) (1 : Qp).half js
          (fun i' => iprop(⌜i' = isrc⌝)) iprop(True)

/-- (I-S, I-B, I-L) **The live install** (`OpenSnapshotBackend` and after; see the module docstring), at the cluster `cl`,
the apply names `γ` and phys names `π0` of the walk, the image `j` at its data `D` (live, at the client's
index), the old backend's inode `i0` in the directory `J`, the rename's names `γo` and source family `F`: given the
commit obligation and the ticket in flight (with the client's payload at the image), an update to the rename's commit `Qr`,
the new open's mode `bm` (a crash mode: at an inode `i` it is tagged `i`), its file input from the durable rename (`newFileM`), the mode's
commit law at the apply protocol's lock (`kbIcM`, `OpenBackend`'s create), and, from the open's output at the new
backend's names `γB` and inode `is`, the ticket back at `(γB, is, J, j)`, code's name row for the backend path at `J`
and the path side's half of the new generation's inode (the open output's, landing 1, 2026-12-18) (`dataBPathQ`'s input) and the removal facts up to `j` using the WAL receipt supplied before the rename. -/
abbrev SrvStore.install.law (S : SrvStore GF) : Prop :=
  ∀ (cl : Cluster) (γ : ApplyNames) (π0 : ApplyPhys) (P : BParams) (gx : GName) (i0 J : Fs.Ino) (j : w64)
    (D : Data) (γo : VDB) (F : Fs.Ino → IProp GF) (dsn : GoString),
    S.icLaw cl → Robust.dbLive D → 0 < uint.nat j → uint.nat j = S.idx D → ciKeys P →
    config.backendPathOf S.dd = Fs.child dsn go!"db" →
    ⊢ □ S.Cb (uint.nat j) -∗
      (∃ m : Membership, confAt cl (uint.nat j) m ∗ confRowW cl j D m) -∗ S.Tkn i0 J j D -∗
      |==> ∃ (bm : BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
          (Qr : Fs.Ino → IProp GF),
        ⌜∀ i : Fs.Ino, (bm.at i).tagOf = some i⌝ ∗
        renStep (snap.snapDBPath (config.snapDirOf S.dd) j) (config.backendPathOf S.dd) γo
          (some (1 : Qp).half) (some srvRowShare) J F Qr ∗
        (∀ is : Fs.Ino, fileAtID (config.backendPathOf S.dd) srvRowShare is J Qr -∗ £ 3 -∗
          ∀ (P' : BParams) (W Pk : BNames → IProp GF),
            newFileM (config.backendPathOf S.dd) false D Qc Qo P' W Pk bm) ∗
        □ (∀ (i : Fs.Ino) (γB : BNames),
          kbIcM P (fun _ => mvcc.api.mvccW gx)
            (fun γB' => batchLockInv (γ.withPh (futPhys π0 γB')) (metaTMR cl (futPhys π0 γB') γB' P))
            (bm.at i) γB) ∗
        (∀ (i : Fs.Ino) (γB : BNames),
          storage.openOutM (config.backendPathOf S.dd) γB P (fun _ => mvcc.api.mvccW gx)
            (fun γB' => batchLockInv (γ.withPh (futPhys π0 γB')) (metaTMR cl (futPhys π0 γB') γB' P))
            false Qo i bm -∗
          £ 2 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
            notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ S.Tk γB i J j ∗
            onFs (nameAtFQJ (config.backendPathOf S.dd) srvRowShare i J) ∗ backend.inoCur γB.db (1 : Qp).half.half i ∗
            □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ S.Rm k))

/-- (D1, 2026-12-14; ledger "Amendment D1 specSnapM") **The live install at the new generation's batch-lock data family
`TMn`** (`SrvStore.install.law` at the cluster `cl`, its mode's commit law and the open's output at `TMn`'s lock in place
of `metaTMR cl`'s), from the store's install law. Default (`TMn = metaTMR cl`): the install law itself
(`SrvStore.installTM_default`). `applySnapshot_walkCrash` takes it as an autoParam. -/
def SrvStore.installTM.law (S : SrvStore GF) (cl : Cluster) (TMn : TMFam GF) : Prop :=
  SrvStore.install.law S →
  ∀ (γ : ApplyNames) (π0 : ApplyPhys) (P : BParams) (gx : GName) (i0 J : Fs.Ino) (j : w64)
    (D : Data) (γo : VDB) (F : Fs.Ino → IProp GF) (dsn : GoString),
    S.icLaw cl → Robust.dbLive D → 0 < uint.nat j → uint.nat j = S.idx D → ciKeys P →
    config.backendPathOf S.dd = Fs.child dsn go!"db" →
    ⊢ □ S.Cb (uint.nat j) -∗
      (∃ m : Membership, confAt cl (uint.nat j) m ∗ confRowW cl j D m) -∗ S.Tkn i0 J j D -∗
      |==> ∃ (bm : BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
          (Qr : Fs.Ino → IProp GF),
        ⌜∀ i : Fs.Ino, (bm.at i).tagOf = some i⌝ ∗
        renStep (snap.snapDBPath (config.snapDirOf S.dd) j) (config.backendPathOf S.dd) γo
          (some (1 : Qp).half) (some srvRowShare) J F Qr ∗
        (∀ is : Fs.Ino, fileAtID (config.backendPathOf S.dd) srvRowShare is J Qr -∗ £ 3 -∗
          ∀ (P' : BParams) (W Pk : BNames → IProp GF),
            newFileM (config.backendPathOf S.dd) false D Qc Qo P' W Pk bm) ∗
        □ (∀ (i : Fs.Ino) (γB : BNames),
          kbIcM P (fun _ => mvcc.api.mvccW gx)
            (fun γB' => batchLockInv (γ.withPh (futPhys π0 γB')) (TMn (futPhys π0 γB') γB' P iprop(True) (fun _ => iprop(True))))
            (bm.at i) γB) ∗
        (∀ (i : Fs.Ino) (γB : BNames),
          storage.openOutM (config.backendPathOf S.dd) γB P (fun _ => mvcc.api.mvccW gx)
            (fun γB' => batchLockInv (γ.withPh (futPhys π0 γB')) (TMn (futPhys π0 γB') γB' P iprop(True) (fun _ => iprop(True))))
            false Qo i bm -∗
          £ 2 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
            notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ S.Tk γB i J j ∗
            onFs (nameAtFQJ (config.backendPathOf S.dd) srvRowShare i J) ∗ backend.inoCur γB.db (1 : Qp).half.half i ∗
            □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ S.Rm k))

theorem SrvStore.installTM_default (S : SrvStore GF) (cl : Cluster) :
    SrvStore.installTM.law S cl (@metaTMR _ _ _ _ _ cl) :=
  fun h => h cl

/-- (I-S, I-B) **The mode is the member's data store `S`'s** (the equations of `SrvLentAt` over the store's interface):
the mode's ticket is the store's beside the server's DataDir field (at every backend's names; the field second, as
`restartDMB.TkS` holds it), its removal facts and commit receipt the store's, the raft node's snapshot location for
`nid` the store's snapshot directory, the store's image certificate the server's (`srvImageM`), and its index reader the
meta index. -/
def SrvLentAtEq (Tk : BNames → Fs.Ino → Fs.Ino → w64 → IProp GF) (Rm : w64 → IProp GF) (Cb : Nat → IProp GF)
    (s : Loc) (γr : ReadNames) (nid : w64) (S : SrvStore GF) : Prop :=
  (∀ (γB : BNames) (i J : Fs.Ino) (a : w64),
    Tk γB i J a = iprop(S.Tk γB i J a ∗ srvCfgFieldAddr s go!"DataDir" ↦□ S.dd)) ∧
  Rm = S.Rm ∧ Cb = S.Cb ∧
  γr.raft.raft.snapLoc nid = some S.γsd ∧
  (∀ (j : w64) (Dj : Data), S.img j Dj = srvImageM γr.raft.raft j Dj) ∧
  (∀ (D' : Data) (m : MetaCI), metaIs D' m → S.idx D' = uint.nat m.1)

/-- (I-S, I-B, I-L) **A lent start's ticket is the member's data store `S`'s** (`SrvLentAt` over the store's interface):
the equations (`SrvLentAtEq`) and the store's two laws at raft's restart commit `c0`. -/
def SrvLentAtSI (Inst : SrvStore GF → Prop) (Tk : BNames → Fs.Ino → Fs.Ino → w64 → IProp GF) (Rm : w64 → IProp GF)
    (Cb : Nat → IProp GF) (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat) (S : SrvStore GF) : Prop :=
  SrvLentAtEq Tk Rm Cb s γr nid S ∧ SrvStore.take.law S c0 ∧ Inst S

/-- (I-S, I-B, I-L; ledger "W02 selected member guarantee: the install obligation as a parameter") `SrvLentAtSI` at the
store's static install law, the ordinary instance. A selected owner whose install changes the ticket passes its own
obligation (`Inst`, e.g. the store's identity), and its snapshot arm pays the install. -/
abbrev SrvLentAtS (Tk : BNames → Fs.Ino → Fs.Ino → w64 → IProp GF) (Rm : w64 → IProp GF) (Cb : Nat → IProp GF)
    (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat) (S : SrvStore GF) : Prop :=
  SrvLentAtSI SrvStore.install.law Tk Rm Cb s γr nid c0 S

/-- (I-B, I-S, I-L) **The member guarantee's content over the store's interface** (`SrvLent.memOk`'s replacement):
wherever the mode's `Mem` holds, a data store `S` with `SrvLentAtSI Inst` at the mode's ticket, removal facts and
receipt (the install obligation `Inst`: `SrvStore.install.law` for the ordinary member, `memOkS`), and its commit
obligation at the cluster. -/
def SrvLent.memOkSI (Inst : SrvStore GF → Prop) (L : SrvLent GF) : Prop :=
  ∀ (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat), L.Mem s γr nid c0 →
    ∃ S : SrvStore GF, SrvLentAtSI Inst L.Tk L.Rm L.Cb s γr nid c0 S ∧ S.icLaw γr.raft.raft.cl ∧ L.dfSlot = none

/-- `memOkSI` at the static install law (the ordinary member guarantee). -/
abbrev SrvLent.memOkS (L : SrvLent GF) : Prop := L.memOkSI SrvStore.install.law

/-! The walk's and `applySnapshot.specSnapM (some _)`'s crash posts, over the store's interface (until data-r5 lead 13
in `SnapLiveDefs.lean`, over `SrvData`). -/

open Perennial.EtcdGrove.Robust
open mvcc.api (mvccLeases)

/-- **`applySnapshot.specSnapM`'s crash post** (`srvSnapAppliedG` at the crash mode; see the file header): the swapped
server's rows as `srvSnapAppliedG`'s, the new backend's at its inode `is` (`srvStopChansM (some is)`, the apply
thread's share of its open token), code's share of the backend path's claim at `srvRowShare` in the directory `J'`
naming it, the backend's file there, the store's ticket back at the image's index `j` at the new backend's names and `(J', is)` (`S.Tk`, data-r5 lead 13:
`SrvStore.install.law`'s output; no server removal counter). -/
def srvSnapAppliedCrash (s ep : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (d : mvcc.KBReal) (A' : List EntryModel) (dd : GoString)
    (S : SrvStore GF) (γn : NetNames GF) (t : Loc) (c : TrN GF) (idm : w64) (lp al ast cl : Loc)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw) (qo : Option Qp := none)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    -- (D1, 2026-12-14; ledger "Amendment D1 specSnapM") the new generation's CI pair predicate, hook predicate and
    -- batch-lock data family (`isServerM`'s, `srvStopChansM`'s; defaults `srvCIP`, `hookSpec`, `metaTMR`)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    -- (ledger "Amendment D1 held family") the new backend's held-lock family (`srvStopChansM`'s)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    (pathAt : backend.BNames → Fs.Ino → IProp GF := fun B J =>
      backend.bPathQ B.db (config.backendPathOf dd) srvRowShare J) :
    IProp GF :=
  iprop(∃ (γ' : ApplyNames) (TM' : MetaCI → IProp GF) (E' : apply.AEnv GF) (b' : GoInterface)
      (st' : ApplyState) (d' : mvcc.KBReal) (x' : apply.ApplyKV) (cs' : Loc) (L : List w64) (is J' : Fs.Ino),
    ⌜beSucc γ E γ' E' ∧ E'.BkTie = srvBkTie d' ∧ d'.P = d.P ∧
      srvRestShape E' d'.γB cl (srvObjsOn al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot))) ∧
      loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' ∧
      x'.log = kvModel γr.kv A' ∧ x'.crev = crevOf γr.kv A' ∧
      x'.chain = apply.alarmChain E.authOn (alarmHas (kvAlarms γr.kv.c0 A') alarmTyNoSpace) false ∧
      (∀ f, (netRh γn).member f → f ≠ idm → f ∈ L) ∧
      -- (I-L; D67 lead 10) `ci.be = s.be` at the new backend (`ci.SetBackend(newbe)`, `s.be = newbe`)
      b' = srvBeIface d'.be⌝ ∗
    isServerM s γ' ci TM' E' ρ γr (Lk := Lk) (PrW := prs γr k0 γ'.ph.ls) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ∗
    epAppliedIAddr ep ↦ sv.Metadata'.Index' ∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' ∗
    epDiskSnapAddr ep ↦ sv.Metadata'.Index' ∗ epMemSnapAddr ep ↦ sv.Metadata'.Index' ∗
    epConfState ep cs' ∗ csOptA cs' DFrac.discard sv.Metadata'.ConfState' ∗
    applyThreadOpt γ' qo st' ∗ applyBackend γ' ci b' ∗ srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
    srvApplyKVM s E' ρ.wait γ' ρ.lw x' (kvAuth γr.kv A') (be s E' ρ.lw) (Chan γ' ρ.lw) ∗ srvRestM E' γr k0 A' ∗
    -- the new backend at the crash mode, at its inode `is`
    srvStopChansM (some is) γr.raft.raft.cl γ' d' TMs TMh ∗ backend.bOpen d'.γB (srvOpenQ E'.authMode) ∗
    pathAt d'.γB J' ∗ backend.bFile d'.γB (config.backendPathOf dd) ∗
    -- the ticket back, at the image's index
    S.Tk d'.γB is J' sv.Metadata'.Index' ∗
    trLive γn t c L ∗
    (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E'.γ ∗ ⌜kv = E'.kv⌝))

/-- **What `applySnapshot`'s code leaves at a crash-mode member** (M6b-6; `snapWalkPost` at the crash mode,
`applySnapshot_walkCrash`): the new backend's stop channels at its inode `isN` (`isStopChansM … (some isN)`, the live
open's), the store's ticket back at `(J', isN)` (`S.Tk`, data-r5 lead 13) in place of the server's removal counter, code's
share of the backend path's claim at `J'` (`bPathQ … srvRowShare J'`) in place of the whole claim. -/
def snapWalkPostCrash (s ep : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (d : mvcc.KBReal) (D : backend.Data) (A A' : List EntryModel)
    (x : apply.ApplyKV) (ss : Loc) (dd : GoString) (hk : Loc) (S : SrvStore GF) (γn : NetNames GF)
    (t : Loc) (c : TrN GF) (rs : trIds) (idm : w64) (lp al ast cl : Loc)
    (memI : GMap w64 apply.MemberM) (quota : w64) (wad : time.Duration) (Lr : List w64)
    (recs : List (w64 × w64 × w64)) (U : List w64) (reqOf : w64 → w64)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw) (qo : Option Qp := none)
    (PrNew : GName → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    -- (D1, 2026-12-14; ledger "Amendment D1 specSnapM") the server's CI pair predicate, hook predicate and the new
    -- generation's batch-lock data family (defaults: `srvCIP`, `hookSpec`, `metaTMR`; `applySnapshot_walkCrash`'s)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMn : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    -- (ledger "Amendment D1 held family") the new backend's held-lock family (`srvHookLock`'s `Pkh`)
    (TMnh : ApplyNames → TMFam GF := fun _ => TMn) : IProp GF :=
  iprop(∃ (d' : mvcc.KBReal) (π0 : ApplyPhys) (g : GoFunc) (up' : Loc)
      (opts' : apply.ApplierOptions) (L : List w64) (spc : Loc) (jf : Nat)
      (γcf : GName) (w0 : GoInterface) (RD0 : IProp GF) (up : Loc) (lg : Loc) (ua : GoInterface)
      (isN J' : Fs.Ino),
    ⌜d'.P = d.P ∧ π0.bP = d.P ∧ d'.cm = true ∧ π0.m0 = (sv.Metadata'.Index', π0.m0.2) ∧ mvcc.bridgeParams d'.P ∧
      (∀ f, (netRh γn).member f → f ≠ idm → f ∈ L) ∧ g ≠ func.nil ∧
      opts'.Logger' = lg ∧ opts'.KV' = E.kv ∧
      opts'.AlarmStore' = al ∧ opts'.AuthStore' = auth.authIface ast ∧
      opts'.Lessor' = lease.lessorIface lp ∧ opts'.Cluster' = cl ∧
      opts'.ConsistentIndex' = ciIface ci ∧ opts'.Backend' = srvBeIface d'.be ∧
      opts'.QuotaBackendBytesCfg' = quota ∧ opts'.WarningApplyDuration' = wad ∧
      opts'.RaftStatus' = interface.mkOk EtcdServer.ty.PointerType #s ∧
      opts'.SnapshotServer' = interface.mkOk EtcdServer.ty.PointerType #s⌝ ∗
    -- the snapshot's backend and what reads and writes it (persistent)
    -- The hook lock and stop channels use the same installed writer at the replacement's names.
    srvHookLock (γ.withPh (futPhys π0 d'.γB)) d'.γB d'.P (mvcc.api.mvccW d'.gx)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))))
      d'.be (PrNew (futPhys π0 d'.γB).ls)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMnh (γ.withPh (futPhys π0 d'.γB)) (futPhys π0 d'.γB) d'.γB d.P
        iprop(True) (fun _ => iprop(True)))) ∗
    -- (2026-11-02, branch `snap-window`) its hooks the server's `s.beHooks` (`OpenSnapshotBackend`'s)
    backend.hooksAt d'.be (storage.hooksIface hk) ∗ structFieldRef EtcdServer go!"beHooks" s ↦□ hk ∗
    backend.isStopChansM d'.γB d'.P (mvcc.api.mvccW d'.gx)
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) d'.be (some isN)
      (PrNew (futPhys π0 d'.γB).ls) ∗
    mvcc.keySized d'.γB d'.P d'.be ∗
    isServerCI s (γ.withPh (futPhys π0 d'.γB)) ci γr.raft.raft.cl TRow.triv Lk CIP ∗
    HkS (γ.withPh (futPhys π0 d'.γB)) ci γr.raft.raft.cl (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True))) ρ.lw #g ∗
    monoListIdxOwn γ.fut jf (futPhys π0 d'.γB, γcf) ∗ applyRegd (γ.withPh (futPhys π0 d'.γB)) ∗
    srvBeRO d' ∗
    srvWAddr s ↦□ w0 ∗ srvLgAddr s ↦□ lg ∗
    waitOk w0 RD0 (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ∗
    -- the apply thread's own (spatial); (P6.2) the hook frozen at `g` (strict M1 had the exclusive
    -- half `plHook d'.γB g`; the mvcc merge, 2026-11-06, takes `lean`'s frozen hook)
    backend.plHookRO d'.γB g ∗
    applyThreadOpt (γ.withPh (futPhys π0 d'.γB)) qo (stLoaded (γ.withPh (futPhys π0 d'.γB))
      { k := W64 0, p := sv.Metadata'.Index', eff := sv.Metadata'.Index', pending := false }) ∗
    applyBackend (γ.withPh (futPhys π0 d'.γB)) ci
      (interface.mkOk go_etcd_io.etcd.server.v3.storage.backend.backend.ty.PointerType #d'.be) ∗
    dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d') ∗ srvBemuReaderAt s E.γbe E.γlv ∗
    -- (2026-12-05, `/version`'s item 1) the live flag, for the new `srvBeOwn`
    dghostVar E.γlv (DFrac.own (1 : Qp).half) false ∗
    srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d'.be ∗
    -- (d6 round (B) B2, gap (ii)) the apply thread's lend halves, back from the relink and `srv_be_swap`, for the new `srvBeOwn`
    lendHalf ρ.lw false ∗ unbumpWit ρ.lw ∗
    S.Tk d'.γB isN J' sv.Metadata'.Index' ∗
    authBeOn ast d'.be ∗ clusterBeOnU cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) ∗ lease.lessorBeOn lp d'.be ∗
    lease.leaseOwn (mvccLeases E.γ) Lr (mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A'))) ∗
      lease.lessorRdOf (mvccLeases E.γ) ∗
    (lease.leaseHandles (mvccLeases E.γ) Lr ∗ apply.domainGateAt E Lr ∗ ⌜apply.rawDomain E⌝) ∗
    srvTag E γr A' ∗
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
      (<[go!"lease" := ((backend.rbData d.P D).lookup go!"lease").getD ∅]> (backend.rbData d.P D)) ∗
    backend.rbPart d'.γB (restSet E.authMode)
      (<[go!"lease" := ((backend.rbData d.P D).lookup go!"lease").getD ∅]> (backend.rbData d.P D)) ∗
    -- (P6.2, 2026-11-03) the apply thread's share of the new backend's open token by the mode
    (membership.clusterMem cl memI ∗ membership.clusterVerTie cl
      (<[go!"lease" := ((backend.rbData d.P D).lookup go!"lease").getD ∅]> (backend.rbData d.P D))) ∗ backend.bOpen d'.γB (srvOpenQ E.authMode) ∗
    -- (2026-11-02, the backend-auth-split stage) the new backend's pool of readers
    backend.bkRPool d'.γB d'.P d'.be ∗
    -- (strict M1) the store, restored: its open token, its backend's whole share, the apply thread's
    -- halves at the image's committed log (the mvcc merge: its model, `kvModel`)
    mvcc.api.mvccOpen E.γ ∗
    mvcc.api.mvccBackend E.γ 1 d' (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) ∗
    srvApi.wStQ E.γs E.stq (kvModel γr.kv A') (crevOf γr.kv A') ∗ srvApi.crOwn E.γs (crevOf γr.kv A') ∗
    -- (item 7b F4) the apply thread's window token at no window (the walk freed it)
    E.Wt none ∗
    trLive γn t c L ∗ srvLgReader s ∗
    epAppliedIAddr ep ↦ sv.Metadata'.Index' ∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' ∗
    epDiskSnapAddr ep ↦ sv.Metadata'.Index' ∗ epMemSnapAddr ep ↦ sv.Metadata'.Index' ∗
    epConfStateAddr ep ↦ spc ∗ csOptA spc DFrac.discard sv.Metadata'.ConfState' ∗
    backend.bPathQ d'.γB.db (config.backendPathOf dd) srvRowShare J' ∗ backend.bFile d'.γB (config.backendPathOf dd) ∗ 
    -- (#89 piece E) the alarm store at the image's alarm bucket
    srvAlarmAt al d'.be ((<[go!"lease" := ((backend.rbData d.P D).lookup go!"lease").getD ∅]> (backend.rbData d.P D)).lookup go!"alarm") ∗
    -- (2026-11-01, J8a) the old KV's reader resource of the auth store (`NewUberApplier` takes none)
    E.RD ∗
    -- (d6 round (B) B2) the new applier at the new names' channel (`srvChan` reads the current physical names)
    (∀ (E1 : apply.AEnv GF) (γk1 : KVNames) (γ1 : ApplyNames) (ci1 : Loc) (cl1 : Cluster), apply.backendOptsOk E1 (srvApi.srvChan (γ.withPh (futPhys π0 d'.γB)) ρ.lw) opts' -∗
      srvLpCtx s γk1 γ1 ci1 cl1 E1 -∗
      apply.uberIs E1 (srvApi.srvChan (γ.withPh (futPhys π0 d'.γB)) ρ.lw) up' opts' ∗
        apply.uberOwn E1 (srvApi.srvChan (γ.withPh (futPhys π0 d'.γB)) ρ.lw) up' (apply.alarmChain E1.authOn (alarmHas (kvAlarms γr.kv.c0 A') alarmTyNoSpace) false)) ∗
    srvUberApplyAddr s ↦ (interface.mkOk apply.uberApplier.ty.PointerType #up' : GoInterface) ∗
    -- what is left of the old applier's: (P6.2, 2026-11-03) the auth row by the mode
    -- (`snapAuthRowM`: on, the new backend's at the image's state; until then the old one's
    -- `srvAuthApplyRes`, and the old backend's buckets, which nothing used)
    revAuth E x.log ∗
    snapAuthRowM E.authMode s E (srvApi.srvChan γ ρ.lw) ua ast γr A' d'
      (batchLockInv (γ.withPh (futPhys π0 d'.γB)) (TMn (futPhys π0 d'.γB) d'.γB d.P iprop(True) (fun _ => iprop(True)))) g ∗
    -- (claim tie step 4, ledger 2026-12-08) the apply thread's half of the new backend's claim ghost, at the image's
    -- claim
    -- (2026-12-14, #92 7705547907) its `⅜`: the `⅛` is the writer link's claim slot's, taken at the relink
    dghostVar π0.ck (DFrac.own apply.claimFrac38) (claimOfP d.P D) ∗
    -- (G1(a) part 2, ledger 2026-12-08) the client's half of the new backend's open-value keys' flag, at `0` (back
    -- from the loader's reader)
    backend.okOwn d'.γB 0 ∗
    RD0 ∗ apply.uberOwn E (srvApi.srvChan γ ρ.lw) up x.chain)
    -- (the mvcc merge) `lean`'s post also held the watchable store's own closer's parts (`wsk`'s
    -- `stopc`, `mvcc.stopCloser`, `mvcc.wsWaiter`, from `restorePre_of_apply`): over the API the
    -- store's close right is `mvccOpen E.γ` above.

end defs

end EtcdGrove
end Perennial

/-
(bootstrap restart S5, 2026-12-03, seventh session; `notes/bootstrap-restart-s5.md`, "The torn arm") **`bootstrapBackend`'s
restart arm at a form `Fw` of the WAL's files**: `bootstrapBackend.spec`'s `haveWAL = true` case with `Fw a id cid σ
Hs` in place of `walFilesR a id cid σ Hs` (pre and post), everything else as there; (bootstrap restart S6, 2026-12-03,
the fold of P1: `notes/bootstrap-restart-s6.md`) parametrized as `recoverSnapshot.specAt` is, by `nt` (the files not
torn), the torn law's persistent input `Ph` and the revival's token `Tk`, with the revival's take and the torn
outcome. One proof for every form: `bootstrapBackend.wp_proofRestartAt` (`Proof/.../bootstrapBackend.lean`).

At `nt`, `Fw := walFilesR` (nothing purged, not torn), `Ph`, `Tk` trivial it is `bootstrapBackend.spec`'s restart arm
(`bootstrapBackend.specRestartAt_R`). At `nt`, `Fw := walFilesRT` (maybe torn: what the crash contract's files are) it is
what was the torn arm's obligation `bootstrapBackend.tornObl` (false of Go; deleted by S6, 2026-12-03, once nothing
used it); at `nt` false, `walFilesRT`, the member's snapshot directory's handle and `snapSaved` it is its replacement,
`bootstrapBackend.specRestartT` (proved), which both cases of the crash contract's core take. The one step of the restart that
needs the files not torn is `bootstrapBackend`'s `recoverSnapshot` (on a torn incarnation
`ValidSnapshotEntries`' list is any list, so the recovery branch may be taken at a pair above the backend's index
with no `.snap.db` held; `RestartSnaps.lean`'s header). Not a hypothesis of any linked result: the restart's core
(`bootstrap.specRestartBranch`) is stated for every `Fw` below `walFilesRT` with this spec. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootKB
-- (W68 lead 3) `bootMetaAtRT0`, the rows' `#HbootRT0`
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaRT0

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- See the file header. (S6, the fold of P1) What the form adds, as `recoverSnapshot.specAt`:
* premises, when the files may be torn (`nt` false): a backend file (`D ≠ ∅`: the torn law reads the opened backend's
  meta keys), the member's WAL directory (`srvWalDirOf`), `storage.snapOpensOk` (a revival's recovery opens a
  `.snap.db`);
* pre: the torn law's persistent input `Ph` at the data directory, and the revival's **take**: given the token `Tk j`
  of a pair index `j` above the backend's and the files' base index, and a later credit, an update (that may use the
  crash token) that takes the `.snap.db` of index `j` (held, `snapHeld`, at some data `Dj` and taker's resource), with
  its meta keys at `j` and its stored pair committed (or `j = 0`): what a revival needs to make its backend's names.
  At the crash contract's files the caller makes it from the directory's handle, its removal counter and its images
  (`snapDir_take`, `snapRmM_take`);
* post: (`nt` false) the files torn, and a backend whose snapshot is at a pair `s` above the files' base index:
  everything after `bootstrapBackend` in the restart refutes it (it reaches `openWALFromSnapshot`, which `Fatal`s on the
  torn incarnation), so the new backend's resources are dropped. -/
abbrev bootstrapBackend.specRestartAt (nt : Bool)
    (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF)
    -- (I-R; D67 lead 12) the boot's meta-read mode, a parameter (as `specFirstExist rd`): a proof at `rd` takes
    -- `metaSnap.lawAt rd`, proved at `rd = true` (`metaSnap_rdTrue`); the robust walks' instances at `false`
    (rd : Bool := false) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI)
    (Ds : backend.Data) (ms : MetaCI) (R' : IProp GF) (Rk : IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  -- (S6) the files maybe torn: a backend file, the member's WAL directory, the revival's open
  (nt = false → D ≠ ∅ ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧ storage.snapOpensOk) →
  -- (d6 4a′) the caller's index-indexed row moves up along the stored index
  bootQMono Q →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
      ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
        Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ (metaIs D m0 ∧ mvcc.svKeyOk D) ∧
        ms.1 = σ.base.index' ∧ (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms ∧ mvcc.svKeyOk Ds)⌝ ∗
      backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗
      (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
      Fw a id cid σ Hs ∗ walAreaHeld a qp ∗
      (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
        snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R') ∗
      □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜ms.1 = W64 0⌝ ∨ □ srvCIPair cl ms.1 ms.2) ∗
      -- (S6) the torn law's input, and the revival's take
      □ Ph cfg.DataDir' ∗ Rk ∗
      (∀ j : w64, ⌜uint.Z m0.1 < uint.Z j ∧ uint.Z σ.base.index' < uint.Z j⌝ -∗ Tk j -∗ Rk -∗ £ 1 -∗
        |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF),
          snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Dj Rj ∗
          ⌜metaIs Dj (j, metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair cl j (metaTermOf Dj))) ∗
      -- (d6 §13.10) the caller's link and row; (d6 4a′) its index-indexed row at the kept backend's stored index
      -- (`m0.1`), or the recovered one's (`ms.1`) when the backend is behind the snapshot
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        (∀ γB : backend.BNames, Q γB (if uint.Z m0.1 < uint.Z σ.base.index' then ms.1 else m0.1)) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ walAreaHeld a qp ∗ Fw a id cid σ Hs ∗ Rk ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data),
          bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ bootBackendDataR γA Dn⌝ ∗
          (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
            ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
          bootBackendRowsR cfg bk γA cil d cl (Lk := Lk) (rd := rd) ∗ bootBackendNew cl N γA d Dn (Ir := Ir) (Q := Q) ∗
          backend.wbTok d.γB ∗
          ((⌜uint.Z σ.base.index' ≤ uint.Z m0.1 ∧ Dn = D ∧ γA.m0 = m0⌝ ∗
              (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
                snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R')) ∨
           (⌜uint.Z m0.1 < uint.Z σ.base.index' ∧ Dn = Ds ∧ γA.m0 = ms⌝ ∗ R' ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                (config.backendPathOf cfg.DataDir')))) ∨
      -- (S6) the files torn: a snapshot at a pair above the files' base index
      (⌜err = GoInterface.nil ∧ nt = false⌝ ∗ walAreaHeld a qp ∗ walFilesTorn a id cid σ Hs ∗
        ∃ (bk : bootstrappedBackend) (s : w64 × w64), bkl ↦ bk ∗ ⌜uint.Z σ.base.index' < uint.Z s.1⌝ ∗
          ∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩) }}

/-- **The non-torn restart arm is `bootstrapBackend.spec`'s** (its instance at `nt`, `walFilesR`, the torn input and
token trivial: the revival's take given for free, the torn outcome refuted by `nt`). -/
theorem bootstrapBackend.specRestartAt_R (h : bootstrapBackend.spec (GF := GF) (hG := hG)) (rd : Bool) :
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) true walFilesR (fun _ => iprop(True))
      (fun _ => iprop(False)) rd := by
  intro _ _ cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir Q h1 h2 h3 h4 _ hQ
  iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, %hprem, Hfile, #Hpr0, Hfiles, Harea, HRS, #HRSp, -, HRk, -, HLB, HIr,
    HQ⟩ HΦ
  wp_apply (bootstrapBackend.spec_T h cfg true (some ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩) N cl Lk Ir rd Q iprop(True) .plain ∅
      (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True)) False h1 h2 h3 h4 hQ (fun h => nomatch h))
    $$ [Hfg Hfile Hfiles Harea HRS HLB HIr HQ] as %bkl %err Hr
  · try dsimp only
    iframe Hfg Hfile Hfiles Harea HRS HLB HIr HQ; try iframe #
    ipureintro; exact hprem
  try dsimp only
  iapply HΦ
  icases Hr with (Hr | ⟨%Herr, Harea, Hfiles, Hr⟩)
  · ileft; iexact Hr
  · iright; ileft; iframe Harea Hfiles HRk Hr; ipureintro; exact Herr

/-- (2026-12-28) **`bootstrapBackend`'s restart arm at the files not torn and the read mode `true`**: a graceful
restart's. Proved over `metaSnap_rdTrue`'s law alone (`bootstrapBackend.wp_proofRestartR`), where `bootstrapBackend.spec`
needs the law at every mode (`bootstrapBackendMetaSnap.spec`, unproved). -/
abbrev bootstrapBackend.specRestartR : Prop :=
  bootstrapBackend.specRestartAt (GF := GF) (hG := hG) true walFilesR (fun _ => iprop(True)) (fun _ => iprop(False)) true

/-- (bootstrap restart S6, 2026-12-03, P1: `notes/bootstrap-restart-s6.md`) **`bootstrapBackend`'s restart arm on the
crash contract's files, maybe torn** (`walFilesRT`), for the member's snapshot directory of names `γd`: the torn input
the directory's handle (at the data directory), the revival's token `snapSaved γd` (`specRestartAt`'s instance, as
`recoverSnapshot.specT` is `recoverSnapshot.specAt`'s). It replaced `bootstrapBackend.tornObl` (false of Go as stated,
deleted) in both cases of the crash contract's core. Proved: `bootstrapBackend.wp_proofRestartT`. -/
abbrev bootstrapBackend.specRestartT : Prop :=
  ∀ (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (rd : Bool),
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) false walFilesRT
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd) rd

/-! ### The restart arm in any open mode (B4-R R4, 2026-12-06, ledger "`bootstrapBackend.specRestartAtM`") -/

/-- **`bootBackendRowsR` with the backend path's row `Hp`** (`bootBackendRowsR` is `Hp := bPath d.γB.db path`,
`bootBackendRowsR_X`): the crash-mode arm leaves the open's output (`openOutM … md`) there instead. -/
def bootBackendRowsRX (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Hp : IProp GF) (Lk : TLink GF := TLink.triv) (rd : Bool := false) :
    IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (srvCIP cl γA.reg γA.dn) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hcons" ∷ inv applyN (consInv γA TRow.triv Lk) ∗
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooks bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    "Hthr" ∷ (∃ k : w64, applyThread γA ⟨k, γA.m0.1, W64 0, false⟩ ∗ ⌜k = γA.m0.1 ∨ k = W64 0⌝ ∗
      ciLoadSup cl γA ⟨k, γA.m0.1, W64 0, false⟩) ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    "Hrt" ∷ ciRaftTerm γA.ci (W64 0) ∗
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    "#HbootM" ∷ bootMetaAt γA d.γB d.P d.be bk.be' ∗
    -- (I-CU; W68 lead 3, ledger 2026-12-13) the RT0 observation of the opened backend (`bootstrapBackend.metaRT0.law`)
    "#HbootRT0" ∷ bootMetaAtRT0 γA d.γB d.P d.be bk.be' ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      -- (I-R; D67 lead 10) the names' meta-read mode, `consInv_alloc`'s
      γA.rd = rd⌝ ∗
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    "%Hbe" ∷ ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      mvcc.bridgeParams d.P ∧ ciKeys d.P ∧ storage.hooksParams d.P ∧
      d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧
      mvcc.leaseParams d.P ∧
      d.P.has mvcc.alarmBI ∧ d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧
      d.P.has mvcc.authRolesBI ∧
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
    "#HhkAt" ∷ backend.hooksAt d.be (storage.hooksIface bk.beHooks') ∗
    "Hlate" ∷ mvcc.api.mvccWReg d.gx ∗
    "Hpath" ∷ Hp ∗
    "#Hbfile" ∷ backend.bFile d.γB (config.backendPathOf cfg.DataDir'))

theorem bootBackendRowsR_X (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Lk : TLink GF := TLink.triv) (rd : Bool := false) :
    bootBackendRowsR (GF := GF) cfg bk γA cil d cl Lk rd =
      bootBackendRowsRX cfg bk γA cil d cl (backend.bPath d.γB.db (config.backendPathOf cfg.DataDir')) Lk rd := rfl

-- `bootBackendNewM`, `bootBackendNew_M` and `bootIcLaw` moved to `bootstrapBackend.lean` (hNS H7, N4: the first-start
-- arm states them), unchanged.

/-- (B4-R R14, 2026-12-06, ledger "`specRestartAtM`, `recoverSnapshot.specAtM`, `specFilesAt`: the files form at the
open's frame") **The frame an open's output holds in the mode `md`** (`storage.openOutM`'s `Qc`): `True` in plain mode
(its output holds none), `Qc` in crash mode. The index of `specRestartAtM`'s files form: what
`ValidSnapshotEntries` may read the WAL's rows through while the open's output holds code's witness. -/
def openFrameM (md : BModeF HasLC.hasLC GF) (Qc : IProp GF) : IProp GF :=
  match md with
  | .plain => iprop(True)
  | .crash _ _ _ _ _ _ _ _ _ => Qc

/-- **The mode-specific part of `RecoverSnapshotBackend`'s bundle** (`rsbRecPreM`'s last row), for the snapshot of
index `j` over the data `Dj`, the old backend `γo` opened at the tag `t`: the backend path's claim at code's
fraction `c2` in a directory `J`, the update at the rename's commit (after `Close`'s witness), and the continuation
giving the new open's file input in the mode `bm is` of the renamed inode, for the new backend's `P W Pk`. (M′, #92
H7-restcrash 2026-12-09, ledger "M′") `bkRecPartsQ`: the update adds the caller's share `s1` of the snapshot file's
name claim and receives what the caller lent of the file, `F` (`OpenSnapshotBackend.spec`'s); `bkRecParts` (its text
unchanged) is it at `none` and the settled durable file. ((a‴), #92 H7-lend 2026-12-09) The snapshot file's
directory `js` (its token's, `snapHeldQ … js`): the update is given `js = J` (`OpenSnapshotBackend.spec`'s).
(T+B1, #92 H7-D10e 2026-12-09, ledger "T") The update receives the data `D0` the old backend closed with (`Close`'s witness at it, `recClosedAtM γo t D0`) and that its
stored consistent index is below the snapshot's `j` (`metaIs D0 m`, `m.1 < j`): `RecoverSnapshotBackend` recovers
only when the snapshot index is above the index it read (`backend.go:109-111`), and nothing writes the index between
the read and `Close` (`:116`). -/
def bkRecPartsQ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (j : w64) (Dj : Data) (γo : BNames)
    (t : Option Fs.Ino) (s1 : Option Qp) (js : Fs.Ino) (F : Fs.Ino → IProp GF) (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr : Fs.Ino → IProp GF) (P : BParams) (W Pk : BNames → IProp GF) : IProp GF :=
  iprop(∃ J : Fs.Ino, bPathQ γo.db (config.backendPathOf cfg.DataDir') c2 J ∗
    (∀ D0 : Data, recClosedAtM γo t D0 -∗ ⌜∃ m : MetaCI, metaIs D0 m ∧ uint.Z m.1 < uint.Z j⌝ -∗ ⌜js = J⌝ -∗
      renStep (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) (config.backendPathOf cfg.DataDir') γo.db s1 s2 J
        F Qr) ∗
    (∀ is : Fs.Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
      renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) (config.backendPathOf cfg.DataDir') -∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' Dj Qc Qo P W Pk (bm is)))

/-- **The mode-specific part of `RecoverSnapshotBackend`'s bundle, the snapshot file taken whole** (M′: `bkRecPartsQ`
at no caller share and the settled durable file, the take's; (a‴) at every directory of the file). -/
abbrev bkRecParts (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (j : w64) (Dj : Data) (γo : BNames)
    (t : Option Fs.Ino) (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr : Fs.Ino → IProp GF) (P : BParams) (W Pk : BNames → IProp GF) : IProp GF :=
  iprop(∀ js : Fs.Ino, bkRecPartsQ cfg j Dj γo t none js (fun i => onFs (bbolt.fileHoldsMDurS i Dj)) c2 s2 bm Qc Qo Qr P W Pk)

/-- (B4-R R4, 2026-12-06, ledger "`bootstrapBackend.specRestartAtM`") **`bootstrapBackend`'s restart arm with the
backend's opens in any mode**: `specRestartAt`'s with
* in place of `backend.fileHolds (backendPathOf dd) D`, a file input `Fx`: its `Exist` (the premise `hEx`, plain
  `existHolds`, crash `existNamed` framed), and the first open's file input from it in the mode `md0` with the frame
  `Qc0` (`Fx -∗ newFileM … md0`, at every `P W Pk`; crash: `srvOpen0Lent`);
* the certificate laws of the opens (`bootIcLaw` at `md0` and at every mode `bmJ j Dj is` of a snapshot open);
* the backend's stop on the recovery branch: `□ (Qc0 -∗ |NC={⊤}=> Qs)` (crash: `srvStopLent`), run before
  `recoverSnapshot` (`srvRecLent` needs the stopped witness when the recovery wand is applied, which is not an update);
* the recovery's mode-specific bundle from the stopped open's output and a caller's resource `Kp` (#92 landing 2b-2
  stage 1: until then also the old backend's inode tag; in crash mode `Kp` carries the opener's token `gq` and
  `openOutM` the parked quarter, `inoPark`, from which the law forms the opener's share, `inoHold`) (`□` law, at the
  base pair `(σ.base.index', Ds)` and its mode `bmJ … Ds`, `QcJ`, `QrJ`; crash: `srvRecLent` with `srvBPathQ_of_open0`),
  and the revival's from the take (the take's update also returns it, for its pair's index `j` and data `Dj`);
* `fracRest c2 s2` (`RecoverSnapshotBackend.spec`'s);
* posts: the kept backend at the tag `md0.tagOf` with `openOutM … Qc0 md0` as its path row (`bootBackendRowsRX`) and
  `Kp` back; the recovered one at `∃ is`, the tag `(bmJ … is).tagOf` and `openOutM … (QcJ σ.base.index') (bmJ … is)`.
* (R14, 2026-12-06, ledger "`specRestartAtM`, `recoverSnapshot.specAtM`, `specFilesAt`: the files form at the open's
  frame"; G-R13a) the WAL's files at a form `Fw Q` indexed by the frame `Q` that `recoverSnapshot`'s
  `ValidSnapshotEntries` may read them through: the first open's (`openFrameM md0 Qc0`) in the pre and the success
  post, the stopped one's (`openFrameM md0 Qs`, the recovery branch) by the `□` law between the two; the torn outcome
  at a form `FwT`. In crash mode code's witness is in the open's frame by then, so the lent rows are read through it;
  the plain form ignores the frame.
`specRestartAt` is its plain instance (`Fx := fileHolds`, `md0`, `bmJ` plain, `Qc0 = Qs = Kp = True`, `c2 = 1`,
`s2 = none`, `Fw := fun _ => Fw`, `FwT := walFilesTorn`). Proved: `bootstrapBackend.wp_proofRestartAtM`, linked
through `wp_proofRestartAt` (R6). (M′, #92 H7-restcrash 2026-12-09, ledger "M′") The snapshot file's tokens at code's
fraction (`OpenSnapshotBackend.spec`'s `snapHeldQ … c1 F`): the recovery's at the binders `c1 s1 F` (`fracRest c1
s1`; its law's `bkRecPartsQ … s1 F …`, the error post's token), the revival's chosen by its take (`∃ c1R s1R FR`, with
its bundle); the plain instance at `1 none` and the settled durable file (`snapHeldQ_one`). ((a‴), #92 H7-lend
2026-12-09) Each token's directory `js` named: the recovery's `∃ js` in its wand (the pre's, the error post's), its
law at every `js`; the revival's `∃ js` with its bundle. -/
abbrev bootstrapBackend.specRestartAtM (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) (rd : Bool := false) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI)
    (Ds : backend.Data) (ms : MetaCI) (R' : IProp GF) (Rk : IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    -- the open modes: the first open's file input, mode, frame and stopped frame; the caller's recovery resource;
    -- the snapshot opens' path fractions and mode families over their pair index and data
    -- (hNS H7, N4) the first open's mode without the inode, at the kept file's inode `i0` (the open's output pinned
    -- to it), its update's input `Qu0`; the snapshot opens' update input and output `QuJ`, `QcJ`
    (Fx : IProp GF) (md0 : BModeF HasLC.hasLC GF) (i0 : Fs.Ino) (Qu0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qc0 Qs Kp : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp)
    (bmJ : w64 → Data → Fs.Ino → BModeF HasLC.hasLC GF) (QuJ QcJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (QrJ : w64 → Data → Fs.Ino → IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  (nt = false → D ≠ ∅ ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧ storage.snapOpensOk) →
  -- (M′) code's fraction `c1` of the recovery's snapshot file claim, the caller's share `s1`
  fracRest c1 s1 →
  fracRest c2 s2 →
  -- (d6 4a′) the caller's index-indexed row moves up along the stored index
  bootQMono Q →
  -- `fileutil.Exist(cfg.BackendPath())` on the file input
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
  {{ (b : Bool), RET #b; Fx ∗ ⌜b = false → D = ∅⌝ }} →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
      ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
        Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ (metaIs D m0 ∧ mvcc.svKeyOk D) ∧
        ms.1 = σ.base.index' ∧ (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms ∧ mvcc.svKeyOk Ds)⌝ ∗
      Fx ∗
      (Fx -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qu0 (fun x => iprop(⌜x.2 = i0⌝ ∗ Qc0))
          P W Pk md0) ∗
      -- (d6 4a′) each open's law at its own row: the first open's at `Q` when it is kept (else trivial), a snapshot
      -- open's at `Q` for the recovery's (the files' base index) and trivial for a revival's (above it)
      □ (∀ i : Fs.Ino, bootIcLaw cl (bootP (storage.openLimit cfg)) (md0.at i)
        (if uint.Z m0.1 < uint.Z σ.base.index' then fun _ _ => iprop(True) else Q)) ∗
      □ (∀ (j : w64) (Dj : Data) (is i : Fs.Ino), bootIcLaw cl (bootP (storage.openLimit cfg)) ((bmJ j Dj is).at i)
        (if j = σ.base.index' then Q else fun _ _ => iprop(True))) ∗
      □ (Qc0 -∗ |NC={⊤}=> Qs) ∗ Kp ∗
      □ (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF)
          (js : Fs.Ino),
          ⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ Kp -∗ openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0 -∗
          bkRecPartsQ cfg σ.base.index' Ds γo (md0.at i0).tagOf s1 js F c2 s2 (bmJ σ.base.index' Ds) (QuJ σ.base.index')
            (QcJ σ.base.index') (QrJ σ.base.index' Ds) P W Pk) ∗
      (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
      -- (R14, G-R13a) the files at the first open's frame, and at the stopped one
      Fw (openFrameM md0 Qc0) a id cid σ Hs ∗
      □ (Fw (openFrameM md0 Qc0) a id cid σ Hs -∗ Fw (openFrameM md0 Qs) a id cid σ Hs) ∗
      □ (Fw (openFrameM md0 Qs) a id cid σ Hs -∗ Fw (openFrameM md0 Qc0) a id cid σ Hs) ∗ walAreaHeld a qp ∗
      (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
        ∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') c1 js F R') ∗
      □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜ms.1 = W64 0⌝ ∨ □ srvCIPair cl ms.1 ms.2) ∗
      □ Ph cfg.DataDir' ∗ Rk ∗
      -- the revival's take, which also gives the revival's mode-specific bundle; (M′) its token at the take's fraction
      (∀ j : w64, ⌜uint.Z m0.1 < uint.Z j ∧ uint.Z σ.base.index' < uint.Z j⌝ -∗ Tk j -∗ Rk -∗ £ 1 -∗
        |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF) (c1R : Qp) (s1R : Option Qp) (js : Fs.Ino) (FR : Fs.Ino → IProp GF),
          ⌜fracRest c1R s1R⌝ ∗ snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) c1R js FR Rj ∗
          ⌜metaIs Dj (j, metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair cl j (metaTermOf Dj)) ∗
          (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
            Kp -∗ openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0 -∗
            bkRecPartsQ cfg j Dj γo (md0.at i0).tagOf s1R js FR c2 s2 (bmJ j Dj) (QuJ j) (QcJ j) (QrJ j Dj) P W Pk)) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        (∀ γB : backend.BNames, Q γB (if uint.Z m0.1 < uint.Z σ.base.index' then ms.1 else m0.1)) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ walAreaHeld a qp ∗ Fw (openFrameM md0 Qc0) a id cid σ Hs ∗ Rk ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data),
          bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ bootBackendDataR γA Dn⌝ ∗
          (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
            ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
          backend.wbTok d.γB ∗
          ((⌜uint.Z σ.base.index' ≤ uint.Z m0.1 ∧ Dn = D ∧ γA.m0 = m0⌝ ∗ Kp ∗
              bootBackendRowsRX cfg bk γA cil d cl
                (openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                  (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync' (fun _ => Qc0) i0
                  md0)
                (Lk := Lk) (rd := rd) ∗
              bootBackendNewM cl N γA d Dn (md0.at i0).tagOf (Ir := Ir) (Q := Q) ∗
              (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
                ∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') c1 js F R')) ∨
           (⌜uint.Z m0.1 < uint.Z σ.base.index' ∧ Dn = Ds ∧ γA.m0 = ms⌝ ∗ R' ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                (config.backendPathOf cfg.DataDir') ∗
              ∃ is i1 : Fs.Ino,
                bootBackendRowsRX cfg bk γA cil d cl
                  (openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
                    (QcJ σ.base.index') i1 (bmJ σ.base.index' Ds is))
                  (Lk := Lk) (rd := rd) ∗
                bootBackendNewM cl N γA d Dn ((bmJ σ.base.index' Ds is).at i1).tagOf (Ir := Ir) (Q := Q)))) ∨
      (⌜err = GoInterface.nil ∧ nt = false⌝ ∗ walAreaHeld a qp ∗ FwT a id cid σ Hs ∗
        ∃ (bk : bootstrappedBackend) (s : w64 × w64), bkl ↦ bk ∗ ⌜uint.Z σ.base.index' < uint.Z s.1⌝ ∗
          ∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩) }}


/-- **The plain instance's recovery bundle**: the whole claim on the backend path gives `bkRecParts` at code's whole
fraction, no rows' share, the plain mode, update and continuation (`rsbRecPre_M`'s steps). -/
theorem bkRecParts_plain (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (j : w64) (Dj : Data)
    (γo : BNames) (P : BParams) (W Pk : BNames → IProp GF) :
    bPath (GF := GF) γo.db (config.backendPathOf cfg.DataDir') ⊢
      bkRecParts cfg j Dj γo none 1 none (fun _ => .plain) (fun _ => iprop(True)) (fun _ => iprop(True))
        (fun i => onFs (bbolt.fileHoldsMDurS i Dj)) P W Pk := by
  iintro Hpath
  unfold bkRecParts bkRecPartsQ
  iintro %_
  icases (bPath_bPathQ _ _).1 $$ Hpath with ⟨%J, Hpath⟩
  iexists J
  iframe Hpath
  isplitr
  · iintro %_ - - %_
    iapply renStep_plain
  · iintro %is Hf -
    simp only [newFileM]
    iapply fileAt_fileHolds
    iapply fileAtI_durS_fileAt
    iapply fileAtID_fileAtI $$ Hf


/-- (M′) **A take that gives the snapshot file whole is `specRestartAtM`'s**, at the whole token (`snapHeldQ_one`),
no caller share and the settled durable file (`bkRecParts`). -/
theorem bkTakeQ_of_whole (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (lo b : w64)
    (Tk : w64 → IProp GF) (Rk Kp Qs : IProp GF) (md0 : BModeF HasLC.hasLC GF) (i0 : Fs.Ino) (c2 : Qp) (s2 : Option Qp)
    (bmJ : w64 → Data → Fs.Ino → BModeF HasLC.hasLC GF) (QuJ QcJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (QrJ : w64 → Data → Fs.Ino → IProp GF) :
    (∀ j : w64, ⌜uint.Z lo < uint.Z j ∧ uint.Z b < uint.Z j⌝ -∗ Tk j -∗ Rk -∗ £ 1 -∗
        |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF),
          storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Dj Rj ∗
          ⌜metaIs Dj (j, metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair cl j (metaTermOf Dj)) ∗
          (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
            Kp -∗ openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0 -∗
            bkRecParts cfg j Dj γo (md0.at i0).tagOf c2 s2 (bmJ j Dj) (QuJ j) (QcJ j) (QrJ j Dj) P W Pk)) ⊢
    (∀ j : w64, ⌜uint.Z lo < uint.Z j ∧ uint.Z b < uint.Z j⌝ -∗ Tk j -∗ Rk -∗ £ 1 -∗
        |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF) (c1R : Qp) (s1R : Option Qp) (js : Fs.Ino) (FR : Fs.Ino → IProp GF),
          ⌜fracRest c1R s1R⌝ ∗ snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) c1R js FR Rj ∗
          ⌜metaIs Dj (j, metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair cl j (metaTermOf Dj)) ∗
          (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
            Kp -∗ openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0 -∗
            bkRecPartsQ cfg j Dj γo (md0.at i0).tagOf s1R js FR c2 s2 (bmJ j Dj) (QuJ j) (QcJ j) (QrJ j Dj) P W Pk)) := by
  iintro Htw %j %hj Htk HRk Hlc Hnc
  ihave Htk := Htw $$ %j %hj Htk HRk Hlc Hnc
  imod Htk with ⟨Hnc, %Dj, %Rj, Hheld, %hm, #Hpr, Hrest⟩
  icases (snapHeldQ_one _ _ _).2 $$ Hheld with ⟨%js, Hheld⟩
  imodintro
  iframe Hnc
  iexists Dj, Rj, 1, none, js, (fun i => onFs (bbolt.fileHoldsMDurS i Dj))
  isplitr
  · ipureintro; rfl
  iframe Hheld Hpr
  isplitr
  · ipureintro; exact hm
  iintro %γo %P0 %W0 %Pk0 %P %W %Pk HKp Ho
  iapply Hrest $$ HKp Ho

/-- `bootBackendRowsRX` is monotone in its path row. -/
theorem bootBackendRowsRX_mono (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Hp Hp' : IProp GF) (Lk : TLink GF) (rd : Bool := false) :
    (Hp -∗ Hp') ∗ bootBackendRowsRX cfg bk γA cil d cl Hp Lk rd ⊢ bootBackendRowsRX cfg bk γA cil d cl Hp' Lk rd := by
  unfold bootBackendRowsRX
  iintro ⟨Hw, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, H19⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H19
  iapply Hw
  iexact H18


/-- **`specRestartAt` is `specRestartAtM`'s plain instance** (`Fx := fileHolds`, every mode `.plain`, `Qc0 = Qs = Kp =
True`, `c2 = 1`, `s2 = none`, the rename's output the snapshot file): `Exist` by `existHolds`, the laws trivial or by
`bkRecParts_plain`, the posts by `bootBackendRowsR_X`, `bootBackendNew_M`, dropping `dbOpts`. -/
theorem bootstrapBackend.specRestartAt_of_M (nt : Bool)
    (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) (rd : Bool)
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (h : bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) nt (fun _ => Fw) walFilesTorn Ph Tk rd) :
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) nt Fw Ph Tk rd := by
  intro _ _ cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir Q h1 h2 h3 h4 h5 hQ
  iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, %hprem, Hfile, #Hpr0, Hfiles, Harea, HRS, #HRSp, #Hph, HRk, Htw, HLB,
    HIr, HQ⟩ HΦ
  have hprem2 := hprem
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩ := hprem2
  -- (M′) the recovery's token at the plain point
  ihave HRS : iprop(⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
      ∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') 1 js
        (fun i => onFs (bbolt.fileHoldsMDurS i Ds)) R') $$ [HRS]
  · iintro %hlt
    iapply (snapHeldQ_one _ _ _).2
    iapply HRS $$ %hlt
  wp_apply (h cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir Q
      (backend.fileHolds (config.backendPathOf cfg.DataDir') D) .plain 0 (fun _ => iprop(True)) iprop(True) iprop(True)
      iprop(True) 1 none (fun i => onFs (bbolt.fileHoldsMDurS i Ds)) 1 none
      (fun _ _ _ => .plain) (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ Dj i => onFs (bbolt.fileHoldsMDurS i Dj))
      h1 h2 h3 h4 h5 rfl rfl hQ (hExH (config.backendPathOf cfg.DataDir') D))
    $$ [Hfg Hfile Hfiles Harea HRS HRk Htw HLB HIr HQ] as %bkl %err Hr
  · iframe Hfile Hfiles Harea HRS HRk HLB HIr HQ Hfg
    try iframe #
    repeat' isplitr
    all_goals try (ipureintro; exact hprem)
    all_goals try (ipureintro; assumption)
    all_goals try (iintro !> Hf; iexact Hf; done)
    all_goals try (iintro Hf %P %W %Pk; simp only [newFileM]; iexact Hf)
    all_goals try (iintro !> %_; iunfold bootIcLaw; iintro !> %_ %_ %_ %_ %_; simp only [BModeF.at, kbIcM]; itrivial)
    all_goals try (iintro !> %_ %_ %_ %_; iunfold bootIcLaw; iintro !> %_ %_ %_ %_ %_; simp only [BModeF.at, kbIcM]; itrivial)
    all_goals try (iintro !> - Hnc; imodintro; iframe Hnc; try itrivial; done)
    all_goals try (iintro !> %γo %P0 %W0 %Pk0 %P %W %Pk %js %_ - Ho; simp only [openOutM, BModeF.at, BMode.tagOf]; icases Ho with ⟨Hp, -⟩; ihave Hb := bkRecParts_plain $$ Hp; ispecialize Hb $$ %js; iexact Hb; done)
    all_goals try itrivial
    iintro %j %hj Htk HRk Hlc Hnc
    ihave Htk := Htw $$ %j %hj Htk HRk Hlc Hnc
    imod Htk with ⟨Hnc, %Dj, %Rj, Hheld, %hm, #Hpr⟩
    icases (snapHeldQ_one _ _ _).2 $$ Hheld with ⟨%js, Hheld⟩
    imodintro
    iframe Hnc
    iexists Dj, Rj, 1, none, js, (fun i => onFs (bbolt.fileHoldsMDurS i Dj))
    iframe Hheld Hpr
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; exact hm
    iintro %γo %P0 %W0 %Pk0 %P %W %Pk - Ho
    simp only [openOutM, BModeF.at, BMode.tagOf]
    icases Ho with ⟨Hp, -⟩
    ihave Hb := bkRecParts_plain $$ Hp
    ispecialize Hb $$ %js
    iexact Hb
  iapply HΦ
  icases Hr with (Hr | ⟨%Herr, Harea, Hfiles, HRk, %bk, %γA, %cil, %d, %Dn, Hbk, %hpure, Hsn, Hwb, Hc⟩ | Hto)
  · ileft; iexact Hr
  · iright; ileft
    iframe Harea Hfiles HRk
    isplitr
    · ipureintro; exact Herr
    iexists bk, γA, cil, d, Dn
    iframe Hbk Hsn Hwb
    isplitr
    · ipureintro; exact hpure
    icases Hc with (⟨%hk, -, Hrows, Hnew, Hs⟩ | ⟨%hr, HR', Hren, %is, %i1, Hrows, Hnew⟩)
    · try simp only [BModeF.at, BMode.tagOf]
      rw [bootBackendRowsR_X cfg bk γA cil d cl Lk rd, bootBackendNew_M]
      iframe Hnew
      isplitl [Hrows]
      · iapply (bootBackendRowsRX_mono _ _ _ _ _ _ _ _ _ rd)
        iframe Hrows
        simp only [openOutM]
        iintro ⟨Hp, -⟩
        iexact Hp
      ileft
      isplitr
      · ipureintro; exact hk
      iintro %hlt
      iapply (snapHeldQ_one _ _ _).1
      iapply Hs $$ %hlt
    · try simp only [BModeF.at, BMode.tagOf]
      rw [bootBackendRowsR_X cfg bk γA cil d cl Lk rd, bootBackendNew_M]
      iframe Hnew
      isplitl [Hrows]
      · iapply (bootBackendRowsRX_mono _ _ _ _ _ _ _ _ _ rd)
        iframe Hrows
        simp only [openOutM]
        iintro ⟨Hp, -⟩
        iexact Hp
      iright
      iframe HR' Hren
      ipureintro; exact hr
  · iright; iright; iexact Hto

/-! ### The restart arm at caller's `(Pr, Hk)` and without `nt = false → D ≠ ∅` (Track (ii), 2026-12-13) -/

/-- (I-B, I-L, Track (ii), 2026-12-13) **`bootstrapBackend`'s restart arm at caller's `(Pr, Hk)` (`bootOpenLawR` /
`bootOpenLawRF`) and without `nt = false → D ≠ ∅`**: generalizes `bootstrapBackend.specRestartAtM` with:
* `Pr : ApplyNames → GMap GoString backend.BktData → IProp GF` and `HkOk : (BNames → Data → IProp GF) → Prop`;
* `bootOpenLawR` for the first open (at `D`, `md0`), `bootOpenLawRF` for the base recovery open (guarded by
  `uint.Z m0.1 < uint.Z σ.base.index'`, at `Ds`, `bmJ σ.base.index' Ds`), and `bootOpenLawRF` (at existential `PrRev`)
  returned inside the revival take for its actual taken `Dj`;
* `HrecL` and the revival take's bundle wand accepting `⌜HkOk Hk0⌝` and `openOutM … (fun γB => Pr (γA0.withPh (futPhys
  π0 γB))) Hk0`;
* the success post returning `∃ Hk, ⌜HkOk Hk⌝` with `openOutM` and `bootBackendNewM` at `Pr γA` and `Hk d.γB`;
* `nt = false` requiring only `cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧ storage.snapOpensOk` (no `D ≠ ∅`).
`bootstrapBackend.specRestartAtM` is its corollary (`specRestartAtM_of_Pr`). -/
abbrev bootstrapBackend.specRestartAtMPr (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF)
    -- (I-R; D67 lead 13) the boot's meta-read mode, as `specRestartAtM`'s
    (rd : Bool := false) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI)
    (Ds : backend.Data) (ms : MetaCI) (R' : IProp GF) (Rk : IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk : (backend.BNames → backend.Data → IProp GF) → Prop)
    (Fx : IProp GF) (md0 : BModeF HasLC.hasLC GF) (i0 : Fs.Ino) (Qu0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qc0 Qs Kp : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp)
    (bmJ : w64 → Data → Fs.Ino → BModeF HasLC.hasLC GF) (QuJ QcJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (QrJ : w64 → Data → Fs.Ino → IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  (nt = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧ storage.snapOpensOk) →
  fracRest c1 s1 →
  fracRest c2 s2 →
  bootQMono Q →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
  {{ (b : Bool), RET #b; Fx ∗ ⌜b = false → D = ∅⌝ }} →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
      ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
        Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ (metaIs D m0 ∧ mvcc.svKeyOk D) ∧
        ms.1 = σ.base.index' ∧ (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms ∧ mvcc.svKeyOk Ds)⌝ ∗
      Fx ∗
      (Fx -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qu0 (fun x => iprop(⌜x.2 = i0⌝ ∗ Qc0))
          P W Pk md0) ∗
      bootOpenLawR cl (bootP (storage.openLimit cfg)) md0 D Lk
        (if uint.Z m0.1 < uint.Z σ.base.index' then fun _ => iprop(True) else Ir)
        (if uint.Z m0.1 < uint.Z σ.base.index' then fun _ _ => iprop(True) else Q)
        Pr HkOk ∗
      □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
        bootOpenLawRF cl (bootP (storage.openLimit cfg)) (bmJ σ.base.index' Ds) Ds Lk Ir Q Pr HkOk) ∗
      □ (Qc0 -∗ |NC={⊤}=> Qs) ∗ Kp ∗
      □ (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF)
          (γA0 : ApplyNames) (π0 : ApplyPhys) (Hk0 : BNames → Data → IProp GF) (js : Fs.Ino),
          ⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜HkOk Hk0⌝ -∗ Kp -∗ openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0
            (fun γB => Pr (γA0.withPh (futPhys π0 γB))) Hk0 -∗
          bkRecPartsQ cfg σ.base.index' Ds γo (md0.at i0).tagOf s1 js F c2 s2 (bmJ σ.base.index' Ds) (QuJ σ.base.index')
            (QcJ σ.base.index') (QrJ σ.base.index' Ds) P W Pk) ∗
      (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
      Fw (openFrameM md0 Qc0) a id cid σ Hs ∗
      □ (Fw (openFrameM md0 Qc0) a id cid σ Hs -∗ Fw (openFrameM md0 Qs) a id cid σ Hs) ∗
      □ (Fw (openFrameM md0 Qs) a id cid σ Hs -∗ Fw (openFrameM md0 Qc0) a id cid σ Hs) ∗ walAreaHeld a qp ∗
      (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
        ∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') c1 js F R') ∗
      □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜ms.1 = W64 0⌝ ∨ □ srvCIPair cl ms.1 ms.2) ∗
      □ Ph cfg.DataDir' ∗ Rk ∗
      (∀ j : w64, ⌜uint.Z m0.1 < uint.Z j ∧ uint.Z σ.base.index' < uint.Z j⌝ -∗ Tk j -∗ Rk -∗ £ 1 -∗
        |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF) (c1R : Qp) (s1R : Option Qp) (js : Fs.Ino) (FR : Fs.Ino → IProp GF)
          (PrRev : ApplyNames → GMap GoString backend.BktData → IProp GF),
          ⌜fracRest c1R s1R⌝ ∗ snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) c1R js FR Rj ∗
          ⌜metaIs Dj (j, metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair cl j (metaTermOf Dj)) ∗
          bootOpenLawRF cl (bootP (storage.openLimit cfg)) (bmJ j Dj) Dj Lk (fun _ => iprop(True))
            (fun _ _ => iprop(True)) PrRev (fun _ => True) ∗
          (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF)
            (γA0 : ApplyNames) (π0 : ApplyPhys) (Hk0 : BNames → Data → IProp GF),
            ⌜HkOk Hk0⌝ -∗ Kp -∗ openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0
                (fun γB => Pr (γA0.withPh (futPhys π0 γB))) Hk0 -∗
            bkRecPartsQ cfg j Dj γo (md0.at i0).tagOf s1R js FR c2 s2 (bmJ j Dj) (QuJ j) (QcJ j) (QrJ j Dj) P W Pk)) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        (∀ γB : backend.BNames, Q γB (if uint.Z m0.1 < uint.Z σ.base.index' then ms.1 else m0.1)) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ walAreaHeld a qp ∗ Fw (openFrameM md0 Qc0) a id cid σ Hs ∗ Rk ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data)
          (Hk : backend.BNames → backend.Data → IProp GF),
          bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ bootBackendDataR γA Dn⌝ ∗ ⌜HkOk Hk⌝ ∗
          (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
            ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
          backend.wbTok d.γB ∗
          ((⌜uint.Z σ.base.index' ≤ uint.Z m0.1 ∧ Dn = D ∧ γA.m0 = m0⌝ ∗ Kp ∗
              bootBackendRowsRX cfg bk γA cil d cl
                (openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                  (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync' (fun _ => Qc0) i0
                  md0 (fun _ => Pr γA) (fun _ => Hk d.γB))
                (Lk := Lk) (rd := rd) ∗
              bootBackendNewM cl N γA d Dn (md0.at i0).tagOf (Ir := Ir) (Q := Q) (Pr := Pr γA) (Hk := Hk d.γB) ∗
              (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
                ∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') c1 js F R')) ∨
           (⌜uint.Z m0.1 < uint.Z σ.base.index' ∧ Dn = Ds ∧ γA.m0 = ms⌝ ∗ R' ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                (config.backendPathOf cfg.DataDir') ∗
              ∃ is i1 : Fs.Ino,
                bootBackendRowsRX cfg bk γA cil d cl
                  (openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
                    (QcJ σ.base.index') i1 (bmJ σ.base.index' Ds is) (fun _ => Pr γA) (fun _ => Hk d.γB))
                  (Lk := Lk) (rd := rd) ∗
                bootBackendNewM cl N γA d Dn ((bmJ σ.base.index' Ds is).at i1).tagOf (Ir := Ir) (Q := Q)
                  (Pr := Pr γA) (Hk := Hk d.γB)))) ∨
      (⌜err = GoInterface.nil ∧ nt = false⌝ ∗ walAreaHeld a qp ∗ FwT a id cid σ Hs ∗
        ∃ (bk : bootstrappedBackend) (s : w64 × w64), bkl ↦ bk ∗ ⌜uint.Z σ.base.index' < uint.Z s.1⌝ ∗
          ∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩) }}

/-- (I-B, I-L, Track (ii)) **`bootstrapBackend.specRestartAtM` is `specRestartAtMPr`'s corollary** at `Pr := True`,
`HkOk := (· = True)`, converting `bootIcLaw` via `bootOpenLawR_of_bootIcLaw` and `bootOpenLawRF_of_bootIcLaw`. -/
theorem bootstrapBackend.specRestartAtM_of_Pr (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) (rd : Bool)
    (h : bootstrapBackend.specRestartAtMPr (GF := GF) (hG := hG) nt Fw FwT Ph Tk rd) :
    bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) nt Fw FwT Ph Tk rd := by
  intro _ _ cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir Q Fx md0 i0 Qu0 Qc0 Qs Kp c1 s1 F c2 s2 bmJ QuJ QcJ QrJ
    hdd hcfg hN hdbo hnt hc1 hc2 hQ hEx
  iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, %hprem, Hfx, HnewF, #Hic0, #HicJ, #Hstop, HKp, #HrecL, #Hpr0, Hfiles,
    #HFws, #HFwc, Harea, HRS, #HRSp, #Hph, HRk, Htw, HLB, HIr, HQ⟩ HΦ
  wp_apply (h cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir Q
      (fun _ _ => iprop(True)) (fun Hk => Hk = fun _ _ => iprop(True))
      Fx md0 i0 Qu0 Qc0 Qs Kp c1 s1 F c2 s2 bmJ QuJ QcJ QrJ
      hdd hcfg hN hdbo (fun h' => ⟨(hnt h').2.1, (hnt h').2.2⟩) hc1 hc2 hQ hEx)
    $$ [Hfg Hfx HnewF HKp Hfiles Harea HRS HRk Htw HLB HIr HQ] as %bkl %err Hr
  · iframe Hfg Hfx HnewF HKp Hfiles Harea HRS HRk HLB HIr HQ
    try iframe #
    isplitr
    · ipureintro; exact hprem
    isplitr
    · iapply bootOpenLawR_of_bootIcLaw $$ Hic0
    isplitr
    · iintro !> %_
      iapply bootOpenLawRF_of_bootIcLaw
      iintro !> %is %i
      ihave #Hl := HicJ $$ %σ.base.index' %Ds %is %i
      isimp only [↓reduceIte] at Hl
      iexact Hl
    isplitr
    · iintro !> %γo %P0 %W0 %Pk0 %P %W %Pk %γA0 %π0 %Hk0 %js %hlt %hHk0 HKp Ho
      subst hHk0
      iapply HrecL $$ %γo %P0 %W0 %Pk0 %P %W %Pk %js %hlt HKp Ho
    · iintro %j %hj Htk HRk Hlc Hnc
      imod Htw $$ %j %hj Htk HRk Hlc Hnc with ⟨Hnc, %Dj, %Rj, %c1R, %s1R, %js, %FR, %hfr, Hheld, %hm, #Hpr, Hbw⟩
      imodintro
      iframe Hnc
      iexists Dj, Rj, c1R, s1R, js, FR, (fun _ _ => iprop(True))
      iframe Hheld Hpr
      isplitr
      · ipureintro; exact hfr
      isplitr
      · ipureintro; exact hm
      isplitr
      · iapply bootOpenLawRF_weaken_HkOk (h := fun _ _ => trivial)
        iapply bootOpenLawRF_of_bootIcLaw
        iintro !> %is %i
        have hne : j ≠ σ.base.index' := fun e => by rw [e] at hj; exact Int.lt_irrefl _ hj.2
        ihave #Hl := HicJ $$ %j %Dj %is %i
        isimp only [hne, ↓reduceIte] at Hl
        iexact Hl
      · iintro %γo %P0 %W0 %Pk0 %P %W %Pk %γA0 %π0 %Hk0 %hHk0 HKp Ho
        subst hHk0
        iapply Hbw $$ %γo %P0 %W0 %Pk0 %P %W %Pk HKp Ho
  iapply HΦ
  icases Hr with (Hr | ⟨%Herr, Harea, Hfiles, HRk, %bk, %γA, %cil, %d, %Dn, %Hk, Hbk, %hpure, %hHk, Hsn, Hwb, Hc⟩ | Hto)
  · ileft; iexact Hr
  · subst hHk
    iright; ileft
    iframe Harea Hfiles HRk
    isplitr
    · ipureintro; exact Herr
    iexists bk, γA, cil, d, Dn
    iframe Hbk Hsn Hwb Hc
    ipureintro; exact hpure
  · iright; iright; iexact Hto

end spec

end EtcdGrove
end Perennial

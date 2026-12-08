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
    (Tk : w64 → IProp GF) : Prop :=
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
        Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ metaIs D m0 ∧
        ms.1 = σ.base.index' ∧ (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms)⌝ ∗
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
          ⌜metaIs Dj (j, metaTermOf Dj)⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair cl j (metaTermOf Dj))) ∗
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
          bootBackendRowsR cfg bk γA cil d cl (Lk := Lk) ∗ bootBackendNew cl N γA d Dn (Ir := Ir) (Q := Q) ∗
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
theorem bootstrapBackend.specRestartAt_R (h : bootstrapBackend.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) true walFilesR (fun _ => iprop(True))
      (fun _ => iprop(False)) := by
  intro _ _ cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir Q h1 h2 h3 h4 _ hQ
  iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, %hprem, Hfile, #Hpr0, Hfiles, Harea, HRS, #HRSp, -, HRk, -, HLB, HIr,
    HQ⟩ HΦ
  wp_apply (h cfg true (some ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩) N cl Lk Ir Q h1 h2 h3 h4 hQ)
    $$ [Hfg Hfile Hfiles Harea HRS HLB HIr HQ] as %bkl %err Hr
  · try dsimp only
    iframe Hfg Hfile Hfiles Harea HRS HLB HIr HQ; try iframe #
    ipureintro; exact hprem
  try dsimp only
  iapply HΦ
  icases Hr with (Hr | ⟨%Herr, Harea, Hfiles, Hr⟩)
  · ileft; iexact Hr
  · iright; ileft; iframe Harea Hfiles HRk Hr; ipureintro; exact Herr

/-- (bootstrap restart S6, 2026-12-03, P1: `notes/bootstrap-restart-s6.md`) **`bootstrapBackend`'s restart arm on the
crash contract's files, maybe torn** (`walFilesRT`), for the member's snapshot directory of names `γd`: the torn input
the directory's handle (at the data directory), the revival's token `snapSaved γd` (`specRestartAt`'s instance, as
`recoverSnapshot.specT` is `recoverSnapshot.specAt`'s). It replaced `bootstrapBackend.tornObl` (false of Go as stated,
deleted) in both cases of the crash contract's core. Proved: `bootstrapBackend.wp_proofRestartT`. -/
abbrev bootstrapBackend.specRestartT : Prop :=
  ∀ (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) false walFilesRT
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd)

/-! ### The restart arm in any open mode (B4-R R4, 2026-12-06, ledger "`bootstrapBackend.specRestartAtM`") -/

/-- **`bootBackendRowsR` with the backend path's row `Hp`** (`bootBackendRowsR` is `Hp := bPath d.γB.db path`,
`bootBackendRowsR_X`): the crash-mode arm leaves the open's output (`openOutM … md`) there instead. -/
def bootBackendRowsRX (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Hp : IProp GF) (Lk : TLink GF := TLink.triv) :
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
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls⌝ ∗
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn⌝ -∗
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
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Lk : TLink GF := TLink.triv) :
    bootBackendRowsR (GF := GF) cfg bk γA cil d cl Lk =
      bootBackendRowsRX cfg bk γA cil d cl (backend.bPath d.γB.db (config.backendPathOf cfg.DataDir')) Lk := rfl

/-- **`bootBackendNew` at the open's mode tag `tg`** (`bootBackendNew` is `tg := none`, `bootBackendNew_M`). -/
def bootBackendNewM (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D tg ∗
    -- (claim tie step 4, ledger 2026-12-08) the apply thread's half of the backend's claim ghost, at `D`'s claim (the
    -- batch lock's half is `metaTMR`'s row)
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half)
      (claimOfP d.P D))

theorem bootBackendNew_M (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF) :
    bootBackendNew (GF := GF) cl N γA d D Ir Q = bootBackendNewM cl N γA d D none Ir Q := rfl

/-- **The certificate law a backend open in the mode `md` needs, at the server's resources** (`openPre`'s
fresh-names update gives `kbIcM … md`): at every apply protocol `γA`, future physical names `π`, backend names `γB`,
store registration `gx` and caller's row `Ir'` (the names the arm allocates), the client law at the server's batch
lock (#50 7436498119, option (A): an explicit hypothesis of the crash-mode arm). `emp` in plain mode. (d6 4a′) At the
caller's index-indexed row `Q` (default `True`), a parameter, not a `∀`: a law that reads the row's authority holds
only at its own `Q`. -/
def bootIcLaw (cl : Cluster) (P : BParams) (md : BMode HasLC.hasLC GF)
    (Q : BNames → w64 → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(□ ∀ (γA : ApplyNames) (π : ApplyPhys) (γB : BNames) (gx : GName) (Ir' : BNames → IProp GF),
    kbIcM P (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γA.withPh (futPhys π γB)) (metaTMR cl (futPhys π γB) γB P (Ir' γB) (Q γB))) md γB)

/-- (B4-R R14, 2026-12-06, ledger "`specRestartAtM`, `recoverSnapshot.specAtM`, `specFilesAt`: the files form at the
open's frame") **The frame an open's output holds in the mode `md`** (`storage.openOutM`'s `Qc`): `True` in plain mode
(its output holds none), `Qc` in crash mode. The index of `specRestartAtM`'s files form: what
`ValidSnapshotEntries` may read the WAL's rows through while the open's output holds code's witness. -/
def openFrameM (md : BMode HasLC.hasLC GF) (Qc : IProp GF) : IProp GF :=
  match md with
  | .plain => iprop(True)
  | .crash _ _ _ _ _ _ _ _ _ => Qc

/-- **The mode-specific part of `RecoverSnapshotBackend`'s bundle** (`rsbRecPreM`'s last row), for the snapshot of
index `j` over the data `Dj`, the old backend `γo` opened at the tag `t`: the backend path's claim at code's
fraction `c2` in a directory `J`, the update at the rename's commit (after `Close`'s witness), and the continuation
giving the new open's file input in the mode `bm is` of the renamed inode, for the new backend's `P W Pk`. -/
def bkRecParts (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (j : w64) (Dj : Data) (γo : BNames)
    (t : Option Fs.Ino) (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BMode HasLC.hasLC GF) (Qc : IProp GF)
    (Qr : Fs.Ino → IProp GF) (P : BParams) (W Pk : BNames → IProp GF) : IProp GF :=
  iprop(∃ J : Fs.Ino, bPathQ γo.db (config.backendPathOf cfg.DataDir') c2 J ∗
    (recClosedM γo t -∗
      renStep (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) (config.backendPathOf cfg.DataDir') γo.db none s2 J
        (fun i => onFs (bbolt.fileHoldsMDurS i Dj)) Qr) ∗
    (∀ is : Fs.Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
      renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) (config.backendPathOf cfg.DataDir') -∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' Dj Qc P W Pk (bm is)))

/-- (B4-R R4, 2026-12-06, ledger "`bootstrapBackend.specRestartAtM`") **`bootstrapBackend`'s restart arm with the
backend's opens in any mode**: `specRestartAt`'s with
* in place of `backend.fileHolds (backendPathOf dd) D`, a file input `Fx`: its `Exist` (the premise `hEx`, plain
  `existHolds`, crash `existNamed` framed), and the first open's file input from it in the mode `md0` with the frame
  `Qc0` (`Fx -∗ newFileM … md0`, at every `P W Pk`; crash: `srvOpen0Lent`);
* the certificate laws of the opens (`bootIcLaw` at `md0` and at every mode `bmJ j Dj is` of a snapshot open);
* the backend's stop on the recovery branch: `□ (Qc0 -∗ |NC={⊤}=> Qs)` (crash: `srvStopLent`), run before
  `recoverSnapshot` (`srvRecLent` needs the stopped witness when the recovery wand is applied, which is not an update);
* the recovery's mode-specific bundle from the stopped open's output, a caller's resource `Kp` and (R7, ledger
  "`specRestartAtM`'s recovery laws take the old backend's inode tag") the old backend's inode tag `tagIno γo.db
  md0.tagOf` (`True` at `.plain`; crash mode's `bPathQ γo.db …` needs it) (`□` law, at the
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
through `wp_proofRestartAt` (R6). -/
abbrev bootstrapBackend.specRestartAtM (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI)
    (Ds : backend.Data) (ms : MetaCI) (R' : IProp GF) (Rk : IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    -- the open modes: the first open's file input, mode, frame and stopped frame; the caller's recovery resource;
    -- the snapshot opens' path fractions and mode families over their pair index and data
    (Fx : IProp GF) (md0 : BMode HasLC.hasLC GF) (Qc0 Qs Kp : IProp GF) (c2 : Qp) (s2 : Option Qp)
    (bmJ : w64 → Data → Fs.Ino → BMode HasLC.hasLC GF) (QcJ : w64 → IProp GF) (QrJ : w64 → Data → Fs.Ino → IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  (nt = false → D ≠ ∅ ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧ storage.snapOpensOk) →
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
        Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ metaIs D m0 ∧
        ms.1 = σ.base.index' ∧ (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms)⌝ ∗
      Fx ∗
      (Fx -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc0 P W Pk md0) ∗
      -- (d6 4a′) each open's law at its own row: the first open's at `Q` when it is kept (else trivial), a snapshot
      -- open's at `Q` for the recovery's (the files' base index) and trivial for a revival's (above it)
      bootIcLaw cl (bootP (storage.openLimit cfg)) md0
        (if uint.Z m0.1 < uint.Z σ.base.index' then fun _ _ => iprop(True) else Q) ∗
      □ (∀ (j : w64) (Dj : Data) (is : Fs.Ino), bootIcLaw cl (bootP (storage.openLimit cfg)) (bmJ j Dj is)
        (if j = σ.base.index' then Q else fun _ _ => iprop(True))) ∗
      □ (Qc0 -∗ |NC={⊤}=> Qs) ∗ Kp ∗
      □ (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
          ⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ Kp -∗ tagIno γo.db md0.tagOf -∗
          openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' Qs md0 -∗
          bkRecParts cfg σ.base.index' Ds γo md0.tagOf c2 s2 (bmJ σ.base.index' Ds) (QcJ σ.base.index')
            (QrJ σ.base.index' Ds) P W Pk) ∗
      (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
      -- (R14, G-R13a) the files at the first open's frame, and at the stopped one
      Fw (openFrameM md0 Qc0) a id cid σ Hs ∗
      □ (Fw (openFrameM md0 Qc0) a id cid σ Hs -∗ Fw (openFrameM md0 Qs) a id cid σ Hs) ∗
      □ (Fw (openFrameM md0 Qs) a id cid σ Hs -∗ Fw (openFrameM md0 Qc0) a id cid σ Hs) ∗ walAreaHeld a qp ∗
      (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
        snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R') ∗
      □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜ms.1 = W64 0⌝ ∨ □ srvCIPair cl ms.1 ms.2) ∗
      □ Ph cfg.DataDir' ∗ Rk ∗
      -- the revival's take, which also gives the revival's mode-specific bundle
      (∀ j : w64, ⌜uint.Z m0.1 < uint.Z j ∧ uint.Z σ.base.index' < uint.Z j⌝ -∗ Tk j -∗ Rk -∗ £ 1 -∗
        |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF),
          snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Dj Rj ∗
          ⌜metaIs Dj (j, metaTermOf Dj)⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair cl j (metaTermOf Dj)) ∗
          (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
            Kp -∗ tagIno γo.db md0.tagOf -∗
              openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' Qs md0 -∗
            bkRecParts cfg j Dj γo md0.tagOf c2 s2 (bmJ j Dj) (QcJ j) (QrJ j Dj) P W Pk)) ∗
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
                  (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync' Qc0 md0)
                (Lk := Lk) ∗
              bootBackendNewM cl N γA d Dn md0.tagOf (Ir := Ir) (Q := Q) ∗
              (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
                snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R')) ∨
           (⌜uint.Z m0.1 < uint.Z σ.base.index' ∧ Dn = Ds ∧ γA.m0 = ms⌝ ∗ R' ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                (config.backendPathOf cfg.DataDir') ∗
              ∃ is : Fs.Ino,
                bootBackendRowsRX cfg bk γA cil d cl
                  (openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
                    (QcJ σ.base.index') (bmJ σ.base.index' Ds is))
                  (Lk := Lk) ∗
                bootBackendNewM cl N γA d Dn (bmJ σ.base.index' Ds is).tagOf (Ir := Ir) (Q := Q)))) ∨
      (⌜err = GoInterface.nil ∧ nt = false⌝ ∗ walAreaHeld a qp ∗ FwT a id cid σ Hs ∗
        ∃ (bk : bootstrappedBackend) (s : w64 × w64), bkl ↦ bk ∗ ⌜uint.Z σ.base.index' < uint.Z s.1⌝ ∗
          ∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩) }}


/-- **The plain instance's recovery bundle**: the whole claim on the backend path gives `bkRecParts` at code's whole
fraction, no rows' share, the plain mode, update and continuation (`rsbRecPre_M`'s steps). -/
theorem bkRecParts_plain (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (j : w64) (Dj : Data)
    (γo : BNames) (P : BParams) (W Pk : BNames → IProp GF) :
    bPath (GF := GF) γo.db (config.backendPathOf cfg.DataDir') ⊢
      bkRecParts cfg j Dj γo none 1 none (fun _ => .plain) iprop(True)
        (fun i => onFs (bbolt.fileHoldsMDurS i Dj)) P W Pk := by
  iintro Hpath
  unfold bkRecParts
  icases (bPath_bPathQ _ _).1 $$ Hpath with ⟨%J, Hpath⟩
  iexists J
  iframe Hpath
  isplitr
  · iintro -
    iapply renStep_plain
  · iintro %is Hf -
    simp only [newFileM]
    iapply fileAt_fileHolds
    iapply fileAtI_durS_fileAt
    iapply fileAtID_fileAtI $$ Hf


/-- `bootBackendRowsRX` is monotone in its path row. -/
theorem bootBackendRowsRX_mono (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Hp Hp' : IProp GF) (Lk : TLink GF) :
    (Hp -∗ Hp') ∗ bootBackendRowsRX cfg bk γA cil d cl Hp Lk ⊢ bootBackendRowsRX cfg bk γA cil d cl Hp' Lk := by
  unfold bootBackendRowsRX
  iintro ⟨Hw, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H18
  iapply Hw
  iexact H17


/-- **`specRestartAt` is `specRestartAtM`'s plain instance** (`Fx := fileHolds`, every mode `.plain`, `Qc0 = Qs = Kp =
True`, `c2 = 1`, `s2 = none`, the rename's output the snapshot file): `Exist` by `existHolds`, the laws trivial or by
`bkRecParts_plain`, the posts by `bootBackendRowsR_X`, `bootBackendNew_M`, dropping `dbOpts`. -/
theorem bootstrapBackend.specRestartAt_of_M (nt : Bool)
    (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF)
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (h : bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) nt (fun _ => Fw) walFilesTorn Ph Tk) :
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) nt Fw Ph Tk := by
  intro _ _ cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir Q h1 h2 h3 h4 h5 hQ
  iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, %hprem, Hfile, #Hpr0, Hfiles, Harea, HRS, #HRSp, #Hph, HRk, Htw, HLB,
    HIr, HQ⟩ HΦ
  have hprem2 := hprem
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩ := hprem2
  wp_apply (h cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir Q
      (backend.fileHolds (config.backendPathOf cfg.DataDir') D) .plain iprop(True) iprop(True) iprop(True) 1 none
      (fun _ _ _ => .plain) (fun _ => iprop(True)) (fun _ Dj i => onFs (bbolt.fileHoldsMDurS i Dj))
      h1 h2 h3 h4 h5 rfl hQ (hExH (config.backendPathOf cfg.DataDir') D))
    $$ [Hfg Hfile Hfiles Harea HRS HRk Htw HLB HIr HQ] as %bkl %err Hr
  · iframe Hfile Hfiles Harea HRS HRk HLB HIr HQ Hfg
    try iframe #
    repeat' isplitr
    all_goals try (ipureintro; exact hprem)
    all_goals try (ipureintro; assumption)
    all_goals try (iintro !> Hf; iexact Hf; done)
    all_goals try (iintro Hf %P %W %Pk; simp only [newFileM]; iexact Hf)
    all_goals try (iunfold bootIcLaw; iintro !> %_ %_ %_ %_ %_; simp only [kbIcM]; itrivial)
    all_goals try (iintro !> %_ %_ %_; iunfold bootIcLaw; iintro !> %_ %_ %_ %_ %_; simp only [kbIcM]; itrivial)
    all_goals try (iintro !> - Hnc; imodintro; iframe Hnc; try itrivial; done)
    all_goals try (iintro !> %γo %P0 %W0 %Pk0 %P %W %Pk %_ - - Ho; simp only [openOutM, BMode.tagOf]; icases Ho with ⟨Hp, -⟩; iapply bkRecParts_plain $$ Hp; done)
    all_goals try itrivial
    iintro %j %hj Htk HRk Hlc Hnc
    ihave Htk := Htw $$ %j %hj Htk HRk Hlc Hnc
    imod Htk with ⟨Hnc, %Dj, %Rj, Hheld, %hm, #Hpr⟩
    imodintro
    iframe Hnc
    iexists Dj, Rj
    iframe Hheld Hpr
    isplitr
    · ipureintro; exact hm
    iintro %γo %P0 %W0 %Pk0 %P %W %Pk - - Ho
    simp only [openOutM, BMode.tagOf]
    icases Ho with ⟨Hp, -⟩
    iapply bkRecParts_plain $$ Hp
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
    icases Hc with (⟨%hk, -, Hrows, Hnew, Hs⟩ | ⟨%hr, HR', Hren, %is, Hrows, Hnew⟩)
    · try simp only [BMode.tagOf]
      rw [bootBackendRowsR_X cfg bk γA cil d cl Lk, bootBackendNew_M]
      iframe Hnew
      isplitl [Hrows]
      · iapply bootBackendRowsRX_mono
        iframe Hrows
        simp only [openOutM]
        iintro ⟨Hp, -⟩
        iexact Hp
      ileft
      iframe Hs
      ipureintro; exact hk
    · try simp only [BMode.tagOf]
      rw [bootBackendRowsR_X cfg bk γA cil d cl Lk, bootBackendNew_M]
      iframe Hnew
      isplitl [Hrows]
      · iapply bootBackendRowsRX_mono
        iframe Hrows
        simp only [openOutM]
        iintro ⟨Hp, -⟩
        iexact Hp
      iright
      iframe HR' Hren
      ipureintro; exact hr
  · iright; iright; iexact Hto

end spec

end EtcdGrove
end Perennial

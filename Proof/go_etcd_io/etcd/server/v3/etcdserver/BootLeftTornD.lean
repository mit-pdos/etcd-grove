/- Lean-first (no Rocq counterpart).

**Case (D) of a first start's leftovers through `bootstrap`'s blank-WAL branch** (#85 route A, F12 (D1), 2026-12-10;
`memberAreasLeft`'s fourth case, `BootLeft.lean`: the named blank WAL whose files may hold a torn first `Save`,
`walAreaTornA`, beside any data leftovers). Go at the etcd fork pin `94728676f` (`server/etcdserver/bootstrap.go:76-100`,
`etc/goose.py`):

* `wal.Exist(cfg.WALDir())` (`:76`) answers `true`: the WAL's name is durable (`walNamed`), the view raised to named
  (`bootLeft.exist_tornA`);
* `wal.Unsaved` (`:89`): `(true, nil)` with the area back, or another answer with the area's share and the files
  carrying the pin's witness, a hard stop (`walFilesRH`) or a crash-recorded tear (`walFilesTorn`); the file-system
  error arm refuted by the area itself (`wal.Unsaved.wp_tornA2`, `robust/BootFirstHardPath.lean`);
* its `(true, nil)` arm: `removeBackendDurably` (`:93`, `bootLeft.rmBackend_gen`: the backend side only) and
  `wal.Discard` (`unsaved.go:103`, `bootLeft.discard_tornD`): `Discard` reads only the WAL directory's view, not the
  clean token, so the torn area is discarded as a blank one (the WAL renamed aside, its parent synced), giving the
  same state as `Exist`'s `false`;
* its other arms run the `haveWAL` path (`bootstrapBackend(cfg, true)`, `IsDirWriteable`, `bootstrapWALFromSnapshot`),
  over the draft data side (`BootLeftDWF.lean`) and `bootstrapBackend`'s caller resources (`bootLeft.haveRes`):
  `bootLeft.haveWALD_holds`, at a hard stop through `bootFirstG.haveWAL_hard_linked` and at torn files through
  `bootFirstG.haveWAL_tornA_linked` (as the laws `bootLeft.haveWALHard.law`, `haveWALTorn.law`: linking modules), the
  latter with the open `bootLeft.tornSnap.law` (what `tornFh` owes that a first start has not).

The states of all four cases together (`bootLeft.sFtL`, `sFvL`, `sFhL`, `bootLeft.FhL`) and each law at them
(`bootLeft.walExistL_holds`, `unsavedL_holds`, `haveL_holds`, `rmBackendL_holds`, `discardL_holds`), for
`bootLeft.fs_law_holds` (`BootLeftFsHolds.lean`). Defs tier: every callee spec is a hypothesis.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftLawsProof3
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftDWF
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootFirstHardPath

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section states
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (case (D)) **After `Unsaved`'s other arms** (`(false, nil)` or an error): the configuration's pure facts, the WAL
directory the member's (in its area), the area's whole share, the root's durability and the crash token, the files
with the pin's witness (`walFilesRH`, a hard stop; `walFilesTorn`, a crash-recorded tear), and the backend file's side
over the draft (`bootLeft.sFx0D`: a well-formed database or no file, `BootLeftDWF.lean`). -/
def bootLeft.sFhD (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ ⌜∃ jd, (cfg.DataDir', jd) ∈ a.R ∧ cfg.DataDir' ≠ a.r⌝ ∗
    ⌜a.dir = srvWalDirOf cfg.DataDir' ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r⌝ ∗ walAreaHeld a 1 ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.dirDurable a.r ∗ WalFs.walCrashTok)) ∗
    (∃ (id cid : w64), walFilesRH a id cid walFresh [] ∨ walFilesTorn a id cid walFresh []) ∗
    bootLeft.sFx0D cfg cl a)

/-- **After `Unsaved`'s other arms, in every case**: unreachable in (A), (B), (C) (`bootLeft.unsaved_holds`), `sFhD`
in (D). -/
def bootLeft.sFhL (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (p : bootLeft.Ix GF) :
    IProp GF :=
  match p.2 with
  | .fresh => iprop(False)
  | .blank => iprop(False)
  | .unnamed => iprop(False)
  | .tornD => bootLeft.sFhD cfg cl p.1

/-- **A `haveWAL` path state in every case**: unreachable in (A), (B), (C), `F a` in (D). -/
def bootLeft.FhL (F : WalA GF → Loc → IProp GF) (p : bootLeft.Ix GF) : Loc → IProp GF :=
  match p.2 with
  | .fresh => fun _ => iprop(False)
  | .blank => fun _ => iprop(False)
  | .unnamed => fun _ => iprop(False)
  | .tornD => F p.1

/-- **The hard path's linked laws** (the statement of `bootFirstG.haveWAL_hard_linked`,
`robust/BootFirstHardPathLinked.lean`, a linking module: passed by the Link as
`fun cfg N cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir h1 h2 h3 h4 hU hD hN hA hC hP =>
bootFirstG.haveWAL_hard_linked h_ConfState__String h_etcdserver_bootstrapBackendMetaSnap cfg N cl a id cid σ Hs qp D m0
Ds ms R' Lk Ir h1 h2 h3 h4 hU hD hN hA hC hP`). -/
abbrev bootLeft.haveWALHard.law : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI) (Ds : backend.Data) (ms : MetaCI)
    (R' : IProp GF) (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
    cfg.DataDir'.length < 2 ^ 60 → bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
    cfg.UnsafeNoFsync' = false → a.dir = cfg.DedicatedWALDir' → a.dir ≠ [] →
    WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
    bootFirstG.haveBackend.law (GF := GF) (hG := hG) cfg
        (bootFirstG.hardFh cfg cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir) (bootFirstG.hardFh1 a id cid σ Hs qp) ∧
      bootFirstG.haveDirW.law (GF := GF) (hG := hG) cfg (bootFirstG.hardFh1 a id cid σ Hs qp)
        (bootFirstG.hardFh1 a id cid σ Hs qp) ∧
      bootFirstG.haveTorn.law (GF := GF) (hG := hG) cfg (bootFirstG.hardFh1 a id cid σ Hs qp)

/-- **The torn path's linked laws** (the statement of proving-2's `bootFirstG.haveWAL_tornA_linked`,
`robust/BootFirstHardPathLinked.lean`, a linking module: passed by the Link as
`fun cfg N cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir γd img Rm Rk h1 h2 h3 h4 hDne hWd hso hU hD hN hA hC hP =>
bootFirstG.haveWAL_tornA_linked h_ConfState__String h_etcdserver_bootstrapBackendMetaSnap h_tornLaw cfg N cl a id cid
σ Hs qp D m0 Ds ms R' Lk Ir γd img Rm Rk h1 h2 h3 h4 hDne hWd hso hU hD hN hA hC hP`). -/
abbrev bootLeft.haveWALTorn.law : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI) (Ds : backend.Data) (ms : MetaCI)
    (R' : IProp GF) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (Rk : IProp GF),
    cfg.DataDir'.length < 2 ^ 60 → bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
    D ≠ ∅ → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → storage.snapOpensOk →
    cfg.UnsafeNoFsync' = false → a.dir = cfg.DedicatedWALDir' → a.dir ≠ [] →
    WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
    bootFirstG.haveBackend.law (GF := GF) (hG := hG) cfg
        (bootFirstG.tornFh cfg cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir γd img Rm Rk)
        (bootFirstG.tornFh1 a id cid σ Hs qp) ∧
      bootFirstG.haveDirW.law (GF := GF) (hG := hG) cfg (bootFirstG.tornFh1 a id cid σ Hs qp)
        (bootFirstG.tornFh1 a id cid σ Hs qp) ∧
      bootFirstG.haveTorn.law (GF := GF) (hG := hG) cfg (bootFirstG.tornFh1 a id cid σ Hs qp)

/-- **OPEN LAW (case (D)'s torn path: what `bootFirstG.tornFh` owes beyond the draft)**: at torn files, the backend's
name holding a well-formed database `D` (stored index `i`) gives `D ≠ ∅`, `storage.snapOpensOk` (the revival's open
of a `.snap.db`) and the snapshot directory's invariant `snapDirInvB` at some `γd` with the revival's take (for every
`j` above the backend's index and the files' base `0`, `snapSaved γd j` and `Rk` give `.snap.db` `j` held with its
meta keys and its pair committed). `bootstrap.specDist`'s pre gives none of them: a first start has no snapshot
directory invariant (a restart's, `srvCrashImageAt`'s `snapDirKeep`), and `dataAreaLeftA … true`'s `db` may be empty
(`D = ∅`). Go (fork `94728676f`) at a torn (D) with an empty or absent `db`: `bootstrapBackend(cfg, true)`
(`bootstrap.go:255`) opens it (`OpenBackend`, bbolt initializes an empty file), `CreateMetaBucket`, `ci = 0`;
`recoverSnapshot` (`:449`) takes `wal.ValidSnapshotEntries`'s newest record, `Create`'s `(0, 0)` (a torn tail adds no
CRC-valid record, W1), and `serverstorage.RecoverSnapshotBackend` (`storage/backend.go:106-114`) skips at
`0 ≤ consistentIndex = 0`: no `.snap.db` is opened, the old backend kept (`bootstrap.go:488-494`: `kvindex < 0` is
false). So Go needs neither `D ≠ ∅` nor a snapshot at (D); the premises are the restart spec's
(`bootstrapBackend.specRestartAt false`), made for a restart's crash image. -/
abbrev bootLeft.tornSnap.law : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (D : backend.Data) (i : w64),
    backend.fileHolds (GF := GF) (config.backendPathOf cfg.DataDir') D ⊢
      |={⊤}=> backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗ ⌜D ≠ ∅ ∧ storage.snapOpensOk⌝ ∗
        ∃ (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (Rk : IProp GF),
          □ snapDirInvB (config.snapDirOf cfg.DataDir') γd img Rm ∗ Rk ∗
          (∀ j : w64, ⌜uint.Z i < uint.Z j ∧ uint.Z walFresh.base.index' < uint.Z j⌝ -∗ snapSaved γd j -∗ Rk -∗
            £ 1 -∗ |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF),
              storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Dj Rj ∗
              ⌜metaIs Dj (j, metaTermOf Dj)⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair cl j (metaTermOf Dj)))

end states

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **Case (D)'s area as the fresh area's pieces, the crash token and the WAL directory's view** (as
`bootLeft.walSide_blank`, without the clean token). -/
theorem bootLeft.walSide_tornA (a : WalA GF) (dir : GoString) :
    walAreaTornA a dir ⊢ walAreaFreshAK a dir ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(WalFs.walCrashTok ∗ ∃ (i : Nat) (d : WalDur), WalFs.walDirIsI a.dir i (some d))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha
  iunfold walAreaTornA at Ha
  icases Ha with ⟨%hp, ⟨#Ho, #Hdd, Hp, Hr, Hc, Hct⟩, %id, %cid, Hf⟩
  iunfold walFilesRT at Hf
  icases Hf with ⟨%i, %d, Hdisk, -, Hu, Hc2, -⟩
  icases bootLeft.permJoin a hp.2.1 _ $$ [Hp Hc Hc2] with ⟨Hp, Hc⟩
  · iframe Hp Hc Hc2
  isplitl [Hp Hr Hc Hu]
  · iunfold walAreaFreshAK
    iframe Ho Hdd Hp Hr Hc Hu
    ipureintro; exact hp
  iframe Hct
  iexists i, d
  iunfold WalFs.walDiskAtI at Hdisk
  iexact Hdisk

/-- **`wal.Exist(dir)` on case (D)'s area**: `true`, the area back (its view raised to named by the name's durability,
`WalFs.walDirIsI_raiseNamed`, so `Exist` cannot answer `false`). -/
theorem bootLeft.exist_tornA
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (a : WalA GF) (dir : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ walAreaTornA a dir }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
    {{ (b : Bool), RET #b; ⌜b = true⌝ ∗ walAreaTornA a dir }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Ha⟩ HΦ
  iunfold walAreaTornA at Ha
  icases Ha with ⟨%hp, ⟨#Ho, #Hdd, Hp, Hr, Hc, Hct⟩, %id, %cid, Hf⟩
  iunfold walFilesRT at Hf
  icases Hf with ⟨%i, %d, Hdisk, #Hn, Hu, Hc2, %hf⟩
  obtain ⟨hdir, hin, hcl, hpath⟩ := hp
  icases Fs.osPathS_callKey (L := hG.goose_localGS) _ _ _ _ $$ Hp with ⟨Hp, %hkc⟩
  have hk : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
    obtain ⟨-, hd⟩ := hin
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  ihave Hc2 := Fs.osCallPerm_congr (L := hG.goose_localGS) _ hk $$ Hc2
  ihave Hcw := (Fs.osCallPerm_halves (L := hG.goose_localGS) _ 1).2 $$ [Hc Hc2]
  · iframe Hc Hc2
  ihave Hk : walAreaFreshAK a dir $$ [Hp Hr Hcw Hu]
  · iunfold walAreaFreshAK
    iframe Ho Hdd Hp Hr Hcw Hu
    ipureintro; exact ⟨hdir, hin, hcl, hpath⟩
  iunfold WalFs.walDiskAtI at Hdisk
  -- the view raised to named (the generation's token, the WAL invariant of the area)
  ihave #Hok : WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r $$ []
  · iexact Ho
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  iunfold WalFs.walAreaOk at Hok
  icases Hok with ⟨#Hinv, -⟩
  imod WalFs.walDirIsI_raiseNamed (L := hG.goose_localGS) walCodec walSrvMr a.R a.jr a.r ⊤
    (fun _ _ => CoPset.mem_full) a.dir i d $$ Hinv Hnc Hn Hdisk with ⟨Hnc, Hdi⟩
  imodintro
  iframe Hnc
  wp_apply (bootLeft.exist_view hE a dir i (some { d with named := true })) $$ [Hk Hdi] as %b ⟨Hk, Hdi, %hb⟩
  · iframe Hk Hdi; try iframe #
  have hbt : b = true := by
    cases b with
    | true => rfl
    | false => exact absurd (hb.1 rfl) (bootLeft.notEFO_named rfl)
  subst hbt
  iunfold walAreaFreshAK at Hk
  icases Hk with ⟨-, -, -, Hp, Hr, Hcw, Hu⟩
  ihave ⟨Hc, Hc2⟩ := (Fs.osCallPerm_halves (L := hG.goose_localGS) _ 1).1 $$ Hcw
  ihave Hc2 := Fs.osCallPerm_congr (L := hG.goose_localGS) _ hk.symm $$ Hc2
  iapply HΦ
  isplitr
  · ipureintro; rfl
  iunfold walAreaTornA
  isplitr
  · ipureintro; exact ⟨hdir, hin, hcl, hpath⟩
  iframe Ho Hdd Hp Hr Hc Hct
  iexists id, cid
  iunfold walFilesRT
  iexists i, { d with named := true }
  iunfold WalFs.walDiskAtI
  iframe Hdi Hn Hu Hc2
  ipureintro; exact hf

/-- **`bootLeft.walExist.law` in case (D)**: `true`, the torn area (`bootLeft.sFtD`). -/
theorem bootLeft.walExist_tornD
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) :
    bootLeft.walExist.law cfg (bootLeft.sFw cfg (a, .tornD)) (bootLeft.sFx0D cfg cl a) (bootLeft.sFx cfg)
      (bootLeft.sFtD cfg cl a) := by
  iintro %Φ ⟨#Hpkg, Hw, Hx⟩ HΦ
  iunfold bootLeft.sFw at Hw
  icases Hw with ⟨%hw, %hgeo, Hs⟩
  rw [hw]
  simp only [bootLeft.walSideC]
  wp_apply (bootLeft.exist_tornA hE a _) $$ [Hs] as %b ⟨%hb, Hs⟩
  · iframe Hs; try iframe #
  subst hb
  iapply HΦ
  iright
  isplitr
  · ipureintro; rfl
  iunfold bootLeft.sFtD
  iunfold bootLeft.walTornR
  iframe Hs Hx
  ipureintro; exact ⟨hw, hgeo⟩

/-- **`bootLeft.walExist.law` in every case**. -/
theorem bootLeft.walExistL_holds
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hC : bootFs.fsCtx.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (hd : Fs.DirFits cfg.DataDir')
    (p : bootLeft.Ix GF) :
    bootLeft.walExist.law cfg (bootLeft.sFw cfg p) (bootLeft.sFx0L cfg cl p) (bootLeft.sFx cfg)
      (bootLeft.sFtL cfg cl p) := by
  obtain ⟨a, c⟩ := p
  cases c with
  | fresh => exact bootLeft.walExist_holds hE hC cfg hd (a, .fresh) (fun h => nomatch h)
  | blank => exact bootLeft.walExist_holds hE hC cfg hd (a, .blank) (fun h => nomatch h)
  | unnamed => exact bootLeft.walExist_holds hE hC cfg hd (a, .unnamed) (fun h => nomatch h)
  | tornD => exact bootLeft.walExist_tornD hE cfg cl a

/-- **`bootLeft.unsaved.law` in case (D)** (`wal.Unsaved.wp_tornA2`): `(true, nil)` and the state unchanged, or
another answer and `bootLeft.sFhD`. -/
theorem bootLeft.unsaved_tornD
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) :
    bootLeft.unsaved.law cfg (bootLeft.sFtD cfg cl a) (bootLeft.sFtD cfg cl a) (bootLeft.sFhD cfg cl a)
      (bootLeft.sFhD cfg cl a) := by
  have hP : Fs.PathFits a.dir := ⟨by have := a.fits.1; omega, a.fits.2⟩
  iintro %Φ ⟨#Hpkg, #Hzap, Ht⟩ HΦ
  iunfold bootLeft.sFtD at Ht
  icases Ht with ⟨Hr, Hx⟩
  iunfold bootLeft.walTornR at Hr
  icases Hr with ⟨%hw, %hgeo, Ha⟩
  iunfold walAreaTornA at Ha
  icases Ha with ⟨%hp, Hr, Hf⟩
  have hdir : a.dir = srvWalDirOf cfg.DataDir' := hp.1
  ihave Ha : walAreaTornA a a.dir $$ [Hr Hf]
  · iunfold walAreaTornA
    iframe Hr Hf
    ipureintro; exact ⟨rfl, hp.2⟩
  have e : cfg.DedicatedWALDir' = a.dir := hw.trans hdir.symm
  rw [e]
  wp_apply (wal.Unsaved.wp_tornA2 (fun {_ _ _ _ _} => hUn) cfg.Logger' a hP) $$ [Ha] as %b %err Hres
  · iframe Ha; try iframe #
  iapply HΦ
  icases Hres with (⟨%hb, Ha⟩ | ⟨%hb, Hh, Hd, Hf⟩)
  · ileft
    isplitr
    · ipureintro; exact hb
    iunfold bootLeft.sFtD
    iunfold bootLeft.walTornR
    iframe Hx
    isplitr
    · ipureintro; exact hw
    isplitr
    · ipureintro; exact hgeo
    rw [← hdir]
    iexact Ha
  · iright
    ihave Hh : bootLeft.sFhD cfg cl a $$ [Hh Hd Hf Hx]
    · iunfold bootLeft.sFhD
      iframe Hh Hd Hf Hx
      ipureintro; exact ⟨hw, hgeo, hdir, hp.2.1, hp.2.2.1⟩
    cases err with
    | nil =>
      ileft
      isplitr
      · ipureintro
        exact ⟨hb.resolve_right (fun h => h rfl), rfl⟩
      iexact Hh
    | ok e =>
      iright
      isplitr
      · ipureintro; exact fun h => nomatch h
      iexact Hh

/-- **`bootLeft.unsaved.law` in every case**. -/
theorem bootLeft.unsavedL_holds
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hC : bootFs.fsCtx.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (p : bootLeft.Ix GF) :
    bootLeft.unsaved.law cfg (bootLeft.sFtL cfg cl p) (bootLeft.sFtL cfg cl p) (bootLeft.sFhL cfg cl p)
      (bootLeft.sFhL cfg cl p) := by
  obtain ⟨a, c⟩ := p
  cases c with
  | fresh => exact bootLeft.unsaved_holds hUn hC cfg (a, .fresh)
  | blank => exact bootLeft.unsaved_holds hUn hC cfg (a, .blank)
  | unnamed => exact bootLeft.unsaved_holds hUn hC cfg (a, .unnamed)
  | tornD => exact bootLeft.unsaved_tornD hUn cfg cl a

/-- A `haveBackend.law` on `F` holds on `F ∨ F` (`Unsaved`'s two other arms, one state). -/
theorem bootLeft.haveBackend_or (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F : IProp GF)
    (Fh1 : Loc → IProp GF) (h : bootLeft.haveBackend.law cfg F Fh1) :
    bootLeft.haveBackend.law cfg iprop(F ∨ F) Fh1 := by
  iintro %Φ ⟨#Hpkg, #Hzap, H⟩ HΦ
  ihave H : F $$ [H]
  · icases H with (H | H) <;> iexact H
  wp_apply h $$ [H] as %bkl %err Hr
  · iframe H; try iframe #
  iapply HΦ
  iexact Hr

/-- **The `haveWAL` path's laws in every case** (vacuous in (A), (B), (C); `hF`'s in (D)). -/
theorem bootLeft.haveL_holds (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (X : IProp GF)
    (Fh : WalA GF → IProp GF) (F1 F2 : WalA GF → Loc → IProp GF)
    (hF : ∀ a, bootLeft.haveBackend.law cfg iprop((Fh a ∨ Fh a) ∗ X) (F1 a) ∧
      bootLeft.haveDirW.law cfg (F1 a) (F2 a) ∧ bootLeft.haveTorn.law cfg (F2 a))
    (Fl : bootLeft.Ix GF → IProp GF)
    (hFl : ∀ p, Fl p = match p.2 with | .tornD => Fh p.1 | _ => iprop(False))
    (p : bootLeft.Ix GF) :
    bootLeft.haveBackend.law cfg iprop((Fl p ∨ Fl p) ∗ X) (bootLeft.FhL F1 p) ∧
      bootLeft.haveDirW.law cfg (bootLeft.FhL F1 p) (bootLeft.FhL F2 p) ∧
      bootLeft.haveTorn.law cfg (bootLeft.FhL F2 p) := by
  obtain ⟨a, c⟩ := p
  rw [hFl]
  have hFalse : bootLeft.haveBackend.law cfg iprop(((False : IProp GF) ∨ False) ∗ X) (fun _ => iprop(False)) := by
    iintro %Φ ⟨-, -, ⟨H, -⟩⟩ HΦ
    iexfalso
    icases H with (H | H) <;> iexact H
  cases c with
  | fresh => exact ⟨hFalse, bootLeft.haveDirW_false cfg, bootLeft.haveTorn_false cfg⟩
  | blank => exact ⟨hFalse, bootLeft.haveDirW_false cfg, bootLeft.haveTorn_false cfg⟩
  | unnamed => exact ⟨hFalse, bootLeft.haveDirW_false cfg, bootLeft.haveTorn_false cfg⟩
  | tornD => exact hF a

/-- **`removeBackendDurably` on the backend file's side beside any `W`** (`bootLeft.rmBackend_holds`'s proof, the WAL
side a frame): an error, or `W` and the backend's name free. -/
theorem bootLeft.rmBackend_gen (hRm : removeBackendDurably.spec (GF := GF) (hG := hG))
    (hC : bootFs.fsCtx.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hd : Fs.DirFits cfg.DataDir') (a : WalA GF)
    (blank : Bool) (W : IProp GF) :
    bootLeft.rmBackend.law cfg
      iprop(W ∗ (letI := a.ext; letI := a.semOk; letI := a.has;
        bootLeft.dbSideF (config.snapDirOf cfg.DataDir') blank))
      iprop(W ∗ (letI := a.ext; letI := a.semOk; letI := a.has;
        backend.fileFreeF (config.backendPathOf cfg.DataDir'))) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  have hok := bootSnap.snapNames_ok hd go!"db" (by simp [snap.snapDirNames])
  have hmem : (Fs.NameSet.only [go!"db"]).Mem go!"db" := by simp [Fs.NameSet.Mem]
  have hne := bootLeft.noErrOn hC a (backendPathsOf cfg.DataDir')
  iintro %Φ ⟨#Hpkg, #Hzap, Ht⟩ HΦ
  icases Ht with ⟨HW, Hx⟩
  unfold bootLeft.dbSideF
  icases Hx with ⟨%R, %dq, %j, %qc, %h, #Hinv, #Hsh, Hp, Hcp, Hn, Hdb⟩
  icases (Fs.osNames_join j (.only [go!"db"]) _ _ h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hq, Hr2⟩
  icases Hdb with (%hn | ⟨%i, %hi, -⟩)
  · wp_apply (hRm cfg R j (.only [go!"db"]) dq qc (1 : Qp).half (1 : Qp).half h (fun _ => iprop(True)) hmem
        (Qp.half_add_half 1) hd) $$ [Hp Hcp Hq] as %err ⟨-, Hp, Hcp, %herr, Hout⟩
    · iframe Hp Hcp Hq; iframe #
      ileft; ipureintro; exact hn
    have he : err = interface.nil := herr.resolve_right (fun h => h hne)
    subst he
    icases Hout with (⟨-, Hq⟩ | ⟨%i', %o, %hi', -⟩)
    · ihave Hn := (Fs.osNames_join j (.only [go!"db"]) _ _ h (Qp.half_add_half 1)).1 $$ [Hq Hr2]
      · iframe
      iapply HΦ
      iright
      isplitr
      · ipureintro; rfl
      iframe HW
      unfold backend.fileFreeF
      iexists R, config.snapDirOf cfg.DataDir', go!"db", dq, j, qc, h
      iframe Hinv Hsh Hp Hcp Hn
      ipureintro; exact ⟨bootSnap.backendPathOf_child _, hok.1, hn, hok.2⟩
    · rw [hn] at hi'; cases hi'
  · ihave Hau := bootLeft.osAUnc_own (Fs.osNames j (.only [go!"db"]) (DFrac.own (1 : Qp).half) h)
      (rmFileOutN j (.only [go!"db"]) go!"db" i h (DFrac.own (1 : Qp).half)) $$ Hr2
    wp_apply (hRm cfg R j (.only [go!"db"]) dq qc (1 : Qp).half (1 : Qp).half h
        (rmFileOutN j (.only [go!"db"]) go!"db" i h (DFrac.own (1 : Qp).half)) hmem
        (Qp.half_add_half 1) hd) $$ [Hp Hcp Hq Hau] as %err ⟨-, Hp, Hcp, %herr, Hout⟩
    · iframe Hp Hcp Hq; iframe #
      iright; iexists i; iframe Hau; ipureintro; exact hi
    have he : err = interface.nil := herr.resolve_right (fun h => h hne)
    subst he
    icases Hout with (⟨%hn, -⟩ | ⟨%i', %o, %hi', HQ, Hq, Hw⟩)
    · rw [hi] at hn; cases hn
    rw [hi] at hi'
    cases hi'
    ihave Hw := Hw $$ []
    · ipureintro; exact hne
    icases Hw with ⟨%n, -, %ho⟩
    obtain ⟨x, s, rfl, -⟩ := ho
    simp only [rmFileOutN, Fs.claimOut]
    icases HQ with ⟨-, HQ⟩
    icases Hq with ⟨-, Hq⟩
    ihave Hn := (Fs.osNames_join j (.only [go!"db"]) _ _ _ (Qp.half_add_half 1)).1 $$ [Hq HQ]
    · iframe
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iframe HW
    unfold backend.fileFreeF
    iexists R, config.snapDirOf cfg.DataDir', go!"db", dq, j, qc,
      (h.log x (rmFileEnt j go!"db" i s) (Fs.restrictN (.only [go!"db"]) (GMap.delete go!"db" h.cur)))
    iframe Hinv Hsh Hp Hcp Hn
    ipureintro
    refine ⟨bootSnap.backendPathOf_child _, hok.1, ?_, hok.2⟩
    simp only [Fs.NamesH.log]
    rw [Fs.restrictN_lookup _ _ _ hmem, GMap.lookup_delete_eq]

/-- **`bootLeft.rmBackend.law` in every case**. -/
theorem bootLeft.rmBackendL_holds (hRm : removeBackendDurably.spec (GF := GF) (hG := hG))
    (hC : bootFs.fsCtx.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (hd : Fs.DirFits cfg.DataDir')
    (p : bootLeft.Ix GF) :
    bootLeft.rmBackend.law cfg (bootLeft.sFtL cfg cl p) (bootLeft.sFvL cfg p) := by
  obtain ⟨a, c⟩ := p
  cases c with
  | fresh => exact bootLeft.rmBackend_holds hRm hC cfg hd (a, .fresh)
  | blank => exact bootLeft.rmBackend_holds hRm hC cfg hd (a, .blank)
  | unnamed => exact bootLeft.rmBackend_holds hRm hC cfg hd (a, .unnamed)
  | tornD =>
    have h := bootLeft.rmBackend_gen hRm hC cfg hd a true (bootLeft.walTornR cfg a)
    iintro %Φ ⟨#Hpkg, #Hzap, Ht⟩ HΦ
    simp only [bootLeft.sFtL]
    iunfold bootLeft.sFtD at Ht
    icases Ht with ⟨Hr, Hx⟩
    wp_apply h $$ [Hr Hx] as %err Hres
    · iframe Hr; iframe #
      iapply bootLeft.sFx0D_left' cfg cl a $$ Hx
    iapply HΦ
    simp only [bootLeft.sFvL, bootLeft.sFvD]
    iexact Hres

/-- **`bootLeft.discard.law` in case (D)** (`bootLeft.discard_holds`'s proof at the torn area's view: `Discard`
uses the view, not the clean token). -/
theorem bootLeft.discard_tornD
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Discard.spec (GF := GF) walSrvMr)
    (hC : bootFs.fsCtx.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) :
    bootLeft.discard.law cfg (bootLeft.sFvD cfg a) (bootLeft.sFx cfg) := by
  obtain ⟨ne, hfs⟩ := bootFs.theFs_area hC a.ext a.semOk a.has
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, Hv⟩ HΦ
  iunfold bootLeft.sFvD at Hv
  icases Hv with ⟨Hr, Hf⟩
  iunfold bootLeft.walTornR at Hr
  icases Hr with ⟨%hw, %hgeo, Ha⟩
  icases bootLeft.walSide_tornA a _ $$ Ha with ⟨Hk, Hct, %i, %d, Hdi⟩
  iunfold walAreaFreshAK at Hk
  icases Hk with ⟨%hp, #Hok, #Hdur, Hp, Hres, Hperm, Hu⟩
  obtain ⟨hdir, hin, hcl, hpath⟩ := hp
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  have hf := a.fits
  rw [hw, ← hdir]
  -- `AU₁`: the rename, from the owned view
  ihave Hau1 : Fs.osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI a.dir i d)
      (fun d (_ : Unit) => iprop(WalFs.walDiskAtI a.dir (i + 1) { d with named := false } ∗
        □ (WalFs.walCleanI a.dir i -∗ WalFs.walCleanI a.dir (i + 1))))
      (fun d _ => WalFs.walDiskAtI a.dir (i + 1) { d with named := false }) WalFs.walAuMask $$ [Hdi]
  · iapply Fs.au_osAUncX
    iauintro
    unfold atomic_acc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ WalFs.walAuMask from Std.LawfulSet.empty_subset)
    iintro Hclose
    iexists d
    iunfold WalFs.walDiskAtI
    iframe Hdi
    isplit
    · iintro Hd
      imod Hclose with -
      imodintro
      iexact Hd
    · iintro ⟨Hd, -⟩
      imod Hclose with -
      imodintro
      iexact Hd
  -- `AU₂`: the parent's fsync, no WAL at `i + 2`
  ihave Hau2 : iprop(∀ d : WalDur, WalFs.walDiskAtI a.dir (i + 1) { d with named := false } -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI a.dir (i + 1) d' }> @ WalFs.walAuMask, ∅
          <{ WalFs.walAbsentI a.dir (i + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
            WalFs.walAbsentI a.dir (i + 2) }>) $$ []
  · iintro %d' Hd Hnc
    iauintro
    unfold atomic_acc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ WalFs.walAuMask from Std.LawfulSet.empty_subset)
    iintro Hclose
    iexists { d' with named := false }
    iframe Hd
    isplit
    · iintro Hd
      imod Hclose with -
      imodintro
      iframe
    · iintro Hab
      imod Hclose with -
      imodintro
      iframe Hnc Hab
  wp_apply (hDis cfg.Logger' a.R a.jr a.r a.dir go!"wal" (1 : Qp) i
      (fun d => WalFs.walDiskAtI a.dir (i + 1) { d with named := false }) (WalFs.walAbsentI a.dir (i + 2))
      hin hnm (by have := hf.1; omega) hcl
      ⟨bootLeft.noErrOn hC a _, bootLeft.pathFits_walTmp hin hf, ⟨by have := hf.1; omega, hf.2⟩⟩)
    $$ [Hp Hres Hperm Hu Hau1 Hau2] as %err ⟨Hp, Hperm, Hq⟩
  · iframe Hp Hres Hperm Hu Hau1 Hau2
    iframe #
  iapply HΦ
  icases Hq with (⟨%he, #Hfe, -⟩ | ⟨%he, Hres, Hu, Hab⟩ | ⟨%he, #Hfe, -⟩)
  · ileft; iframe Hfe; ipureintro; exact he
  · iright
    isplitr
    · ipureintro; exact he
    isplitl [Hp Hres Hperm Hu Hct Hab]
    · iunfold bootLeft.walPartU
      isplitr
      · ipureintro; exact hw
      iexists a
      iframe Hct
      isplitl [Hp Hres Hperm Hu]
      · iunfold walAreaFreshAK
        iframe Hok Hdur Hp Hres Hperm Hu
        ipureintro; exact ⟨hdir, hin, hcl, hpath⟩
      isplitl
      · iexists i + 2, none
        iunfold WalFs.walAbsentI at Hab
        iframe Hab
        ipureintro; exact Or.inl rfl
      · ipureintro; exact hgeo
    iexists (some ∅)
    unfold bootLeft.sFx
    isplitl
    · simp only [backend.fileHolds, backend.onFs_some hfs]
      unfold backend.fileFreeF backend.fileHoldsF
      icases Hf with ⟨%R, %dd, %b, %dq, %j, %qc, %h, %hpf, #Hinv, #Hsh, Hp, Hcp, Hnm⟩
      obtain ⟨hp1, hb, hi, hfp⟩ := hpf
      iexists R, dd, b, dq, j, qc, h
      iframe Hinv Hsh Hp Hcp Hnm
      isplitr
      · ipureintro; exact ⟨hp1, hb, hfp⟩
      unfold bbolt.nameHolds
      iright; ipureintro; exact ⟨hi, rfl⟩
    · ipureintro; exact Or.inl rfl
  · ileft; iframe Hfe; ipureintro; exact he

/-- **`bootLeft.discard.law` in every case**. -/
theorem bootLeft.discardL_holds
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Discard.spec (GF := GF) walSrvMr)
    (hC : bootFs.fsCtx.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (p : bootLeft.Ix GF) :
    bootLeft.discard.law cfg (bootLeft.sFvL cfg p) (bootLeft.sFx cfg) := by
  obtain ⟨a, c⟩ := p
  cases c with
  | fresh => exact bootLeft.discard_holds hDis hC cfg (a, .fresh)
  | blank => exact bootLeft.discard_holds hDis hC cfg (a, .blank)
  | unnamed => exact bootLeft.discard_holds hDis hC cfg (a, .unnamed)
  | tornD => exact bootLeft.discard_tornD hDis hC cfg a

/-- **(D)'s backend file's side over the draft is a database name holding well-formed data** (`bootLeft.sFx_of_dbSide`'s
proof: no file is the empty database). -/
theorem bootLeft.sFx0D_holds (hC : bootFs.fsCtx.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF) (hd : Fs.DirFits cfg.DataDir') :
    bootLeft.sFx0D cfg cl a ⊢ ∃ D : backend.Data, backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗
      bootLeft.dbWF cl D := by
  obtain ⟨ne, hfs⟩ := bootFs.theFs_area hC a.ext a.semOk a.has
  unfold bootLeft.sFx0D
  letI := a.ext; letI := a.semOk; letI := a.has
  have hok := bootSnap.snapNames_ok hd go!"db" (by simp [snap.snapDirNames])
  unfold bootLeft.dbSideFP
  iintro ⟨%R, %dq, %j, %qc, %h, #Hinv, #Hsh, Hp, Hcp, Hn, Hdb⟩
  icases Hdb with (%hn | ⟨%i, %hi, Hl⟩)
  · iexists ∅
    isplitl [Hp Hcp Hn]
    · simp only [backend.fileHolds, backend.onFs_some hfs]
      unfold backend.fileHoldsF bbolt.nameHolds
      iexists R, config.snapDirOf cfg.DataDir', go!"db", dq, j, qc, h
      iframe Hinv Hsh Hp Hcp Hn
      isplitr
      · ipureintro; exact ⟨bootSnap.backendPathOf_child _, hok.1, hok.2⟩
      iright; ipureintro; exact ⟨hn, rfl⟩
    iapply bootLeft.dbWF_empty
  iunfold bootLeft.dbLeftD at Hl
  icases Hl with ⟨%D, Hf, Hw⟩
  iexists D
  iframe Hw
  simp only [backend.fileHolds, backend.onFs_some hfs]
  unfold backend.fileHoldsF bbolt.nameHolds
  iexists R, config.snapDirOf cfg.DataDir', go!"db", dq, j, qc, h
  iframe Hinv Hsh Hp Hcp Hn
  isplitr
  · ipureintro; exact ⟨bootSnap.backendPathOf_child _, hok.1, hok.2⟩
  ileft
  iexists i
  isplitr
  · ipureintro; exact hi
  iapply bbolt.fileHoldsMDur_holds $$ Hf

/-- (D) **The `haveWAL` path's states**: a hard stop's (`bootFirstG.hardFh1`) or a torn WAL's (`tornFh1`). -/
def bootLeft.hvD1 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (bkl : Loc) : IProp GF :=
  iprop(⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
      cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    ((∃ id cid : w64, bootFirstG.hardFh1 a id cid walFresh [] 1 bkl) ∨
     (⌜storage.snapOpensOk ∧ ∃ D : backend.Data, D ≠ ∅⌝ ∗ ∃ id cid : w64, bootFirstG.tornFh1 a id cid walFresh [] 1 bkl)))

/-- **Case (D)'s `haveWAL` path** (`bootstrapBackend(cfg, true)`, `IsDirWriteable`, `bootstrapWALFromSnapshot`):
at a hard stop through `bootFirstG.haveWAL_hard_linked` (`hH`), at torn files through proving-2's
`bootFirstG.haveWAL_tornA_linked` (`hT`) and the open `bootLeft.tornSnap.law` (`hS`), from the draft's data side. -/
theorem bootLeft.haveWALD_holds (hH : bootLeft.haveWALHard.law (GF := GF) (hG := hG))
    (hT : bootLeft.haveWALTorn.law (GF := GF) (hG := hG)) (hS : bootLeft.tornSnap.law (GF := GF))
    (hC : bootFs.fsCtx.law (GF := GF))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF)
    (hnf : cfg.UnsafeNoFsync' = false) (h1 : cfg.DataDir'.length < 2 ^ 60) (hd : Fs.DirFits cfg.DataDir')
    (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit) (h4 : storage.dbOpensOk) (a : WalA GF) :
    bootLeft.haveBackend.law cfg iprop((bootLeft.sFhD cfg cl a ∨ bootLeft.sFhD cfg cl a) ∗ bootLeft.haveRes cfg cl Lk Ir)
        (bootLeft.hvD1 cfg a) ∧
      bootLeft.haveDirW.law cfg (bootLeft.hvD1 cfg a) (bootLeft.hvD1 cfg a) ∧ bootLeft.haveTorn.law cfg (bootLeft.hvD1 cfg a) := by
  have hP : Fs.PathFits a.dir := ⟨by have := a.fits.1; omega, a.fits.2⟩
  have hb0 : ∀ x : w64, ¬ uint.Z x < uint.Z walFresh.base.index' := fun x h => by
    simp only [walFresh] at h; word
  refine ⟨?_, ?_, ?_⟩
  · iintro %Φ ⟨#Hpkg, #Hzap, ⟨Hh, Hr⟩⟩ HΦ
    ihave Hh : bootLeft.sFhD cfg cl a $$ [Hh]
    · icases Hh with (H | H) <;> iexact H
    iunfold bootLeft.sFhD at Hh
    icases Hh with ⟨%hw, %hgeo, %hf, Harea, -, ⟨%id, %cid, Hfiles⟩, Hx⟩
    obtain ⟨hdir, hA, hCl⟩ := hf
    have hD : a.dir = cfg.DedicatedWALDir' := hdir.trans hw.symm
    have hN : a.dir ≠ [] := by rw [hdir]; unfold srvWalDirOf; simp
    icases bootLeft.sFx0D_holds hC cfg cl a hd $$ Hx with ⟨%D, Hfile, Hwf⟩
    iunfold bootLeft.dbWF at Hwf
    icases Hwf with ⟨%i, %hmi, Hpr⟩
    iunfold bootLeft.haveRes at Hr
    icases Hr with ⟨Hfg, Hvoff, #Htp, HLB, HIr⟩
    icases Hfiles with (Hfiles | Hfiles)
    · -- a hard stop
      have hl := (hH cfg N cl a id cid walFresh [] 1 D (i, metaTermOf D) ∅ (W64 0, W64 0) iprop(True) Lk Ir
        h1 h2 h3 h4 hnf hD hN hA hCl hP).1
      wp_apply hl $$ [Hfg Hvoff Hfile Hpr Hfiles Harea HLB HIr] as %bkl %err Hres
      · iunfold bootFirstG.hardFh
        iframe Hfg Hvoff Hfile Hfiles Harea HLB HIr; iframe #
        isplitr
        · ipureintro
          exact ⟨hD, hN, hA, hCl, hP, fun h => (hb0 _ h).elim, hmi, rfl, fun h => (hb0 _ h).elim⟩
        isplitl [Hpr]
        · icases Hpr with (%h0 | #Hp)
          · ileft; ipureintro; exact h0
          · iright; imodintro; iexact Hp
        isplitr
        · iintro %h; exact (hb0 _ h).elim
        iintro !> %h; exact (hb0 _ h).elim
      iapply HΦ
      icases Hres with (%he | ⟨%he, H⟩)
      · ileft; ipureintro; exact he
      iright
      isplitr
      · ipureintro; exact he
      iunfold bootLeft.hvD1
      isplitr
      · ipureintro; exact ⟨hD, hN, hA, hCl, hw⟩
      ileft; iexists id, cid; iexact H
    · -- torn files
      imod hS cfg cl D i $$ Hfile with ⟨Hfile, %hsn, %γd, %img, %Rm, %Rk, #Hinv, HRk, Htake⟩
      obtain ⟨hDne, hso⟩ := hsn
      have hl := (hT cfg N cl a id cid walFresh [] 1 D (i, metaTermOf D) ∅ (W64 0, W64 0) iprop(True) Lk Ir
        γd img Rm Rk h1 h2 h3 h4 hDne hw hso hnf hD hN hA hCl hP).1
      wp_apply hl $$ [Hfg Hvoff Hfile Hpr Hfiles Harea HLB HIr HRk Htake] as %bkl %err Hres
      · iunfold bootFirstG.tornFh
        iframe Hfg Hvoff Hfile Hfiles Harea HLB HIr HRk Htake; iframe #
        isplitr
        · ipureintro
          exact ⟨hD, hN, hA, hCl, hP, fun h => (hb0 _ h).elim, hmi, rfl, fun h => (hb0 _ h).elim⟩
        isplitl [Hpr]
        · icases Hpr with (%h0 | #Hp)
          · ileft; ipureintro; exact h0
          · iright; imodintro; iexact Hp
        isplitr
        · iintro %h; exact (hb0 _ h).elim
        iintro !> %h; exact (hb0 _ h).elim
      iapply HΦ
      icases Hres with (%he | ⟨%he, H⟩)
      · ileft; ipureintro; exact he
      iright
      isplitr
      · ipureintro; exact he
      iunfold bootLeft.hvD1
      isplitr
      · ipureintro; exact ⟨hD, hN, hA, hCl, hw⟩
      iright
      isplitr
      · ipureintro; exact ⟨hso, D, hDne⟩
      iexists id, cid; iexact H
  · intro bkl
    iintro %Φ ⟨#Hpkg, H⟩ HΦ
    iunfold bootLeft.hvD1 at H
    icases H with ⟨%hf, H⟩
    obtain ⟨hD, hN, hA, hCl, hw⟩ := hf
    icases H with (⟨%id, %cid, H⟩ | ⟨%ht, %id, %cid, H⟩)
    · have hl := (hH cfg N cl a id cid walFresh [] 1 ∅ (W64 0, W64 0) ∅ (W64 0, W64 0) iprop(True) Lk Ir
        h1 h2 h3 h4 hnf hD hN hA hCl hP).2.1 bkl
      wp_apply hl $$ [H] as %err Hres
      · iframe H; try iframe #
      icases Hres with ⟨#He, H⟩
      iapply HΦ
      iframe He
      iunfold bootLeft.hvD1
      isplitr
      · ipureintro; exact ⟨hD, hN, hA, hCl, hw⟩
      ileft; iexists id, cid; iexact H
    · obtain ⟨hso, D, hDne⟩ := ht
      have hl := (hT cfg N cl a id cid walFresh [] 1 D (W64 0, W64 0) ∅ (W64 0, W64 0) iprop(True) Lk Ir
        0 (fun _ _ => iprop(True)) (fun _ => iprop(True)) iprop(True)
        h1 h2 h3 h4 hDne hw hso hnf hD hN hA hCl hP).2.1 bkl
      wp_apply hl $$ [H] as %err Hres
      · iframe H; try iframe #
      icases Hres with ⟨#He, H⟩
      iapply HΦ
      iframe He
      iunfold bootLeft.hvD1
      isplitr
      · ipureintro; exact ⟨hD, hN, hA, hCl, hw⟩
      iright
      isplitr
      · ipureintro; exact ⟨hso, D, hDne⟩
      iexists id, cid; iexact H
  · intro bkl
    iintro %Φ ⟨#Hpkg, #Hlg, H⟩ HΦ
    iunfold bootLeft.hvD1 at H
    icases H with ⟨%hf, H⟩
    obtain ⟨hD, hN, hA, hCl, hw⟩ := hf
    icases H with (⟨%id, %cid, H⟩ | ⟨%ht, %id, %cid, H⟩)
    · have hl := (hH cfg N cl a id cid walFresh [] 1 ∅ (W64 0, W64 0) ∅ (W64 0, W64 0) iprop(True) Lk Ir
        h1 h2 h3 h4 hnf hD hN hA hCl hP).2.2 bkl
      wp_apply hl $$ [H] as %bw %err Hf
      · iframe H; try iframe #
      iapply HΦ; iexact Hf
    · obtain ⟨hso, D, hDne⟩ := ht
      have hl := (hT cfg N cl a id cid walFresh [] 1 D (W64 0, W64 0) ∅ (W64 0, W64 0) iprop(True) Lk Ir
        0 (fun _ _ => iprop(True)) (fun _ => iprop(True)) iprop(True)
        h1 h2 h3 h4 hDne hw hso hnf hD hN hA hCl hP).2.2 bkl
      wp_apply hl $$ [H] as %bw %err Hf
      · iframe H; try iframe #
      iapply HΦ; iexact Hf

end laws

end EtcdGrove
end Perennial

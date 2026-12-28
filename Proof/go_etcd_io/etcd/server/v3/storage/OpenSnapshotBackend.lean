/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/OpenSnapshotBackend.lean` (D22 S-f, 2026-10-19).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.GuardedRecoverSpecs
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__DBFilePath
public import Spec.fmt.Errorf
public import Spec.os.Rename
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenBackendPlain
public import Spec.go_etcd_io.etcd.server.v3.storage.syncDir
public import Spec.path.filepath.Dir
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import GooseLang.Ext.Fs.TreeSharedRoots
public import GooseLang.Ext.Fs.PathAgree
-- (wal-link L2, T1) the only opener of the sealed take token
import all Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- `ServerConfig`'s `TypeRepr` from its `TypeAssumptions` (as `InvServer.lean`'s): the struct's
`IntoValTyped` is built from those of its fields, some of axiomatized types. -/
instance (priority := high) osb_serverConfig_typeRepr :
    TypeRepr go_etcd_io.etcd.server.v3.config.ServerConfig.ty
      go_etcd_io.etcd.server.v3.config.ServerConfig :=
  go.type_repr_underlying (u := go_etcd_io.etcd.server.v3.config.ServerConfig.underlying)
instance (priority := high) osb_serverConfig_typeRepr_u :
    TypeRepr go_etcd_io.etcd.server.v3.config.ServerConfig.underlying
      go_etcd_io.etcd.server.v3.config.ServerConfig :=
  go.type_repr_underlying (u := go_etcd_io.etcd.server.v3.config.ServerConfig.underlying)

/-- (M′) **The fractional token's name claim lent** (`DBFilePath`'s axiom takes and gives back `nameAtFQH` at any
fraction): with it back, the token again, or the file at code's fraction in the token's directory `js` (`nameAtFQJ`,
the name's crash promise dropped; (a‴): the directory named, for the call to show it the backend path's) with the
taker's `R'`. The token's opener, private to this proof. -/
private theorem snapHeldQ_name (p : GoString) (c1 : Qp) (js : Fs.Ino) (F : Fs.Ino → IProp GF) (R' : IProp GF) :
    snapHeldQ (GF := GF) p c1 js F R' ⊢ ∃ (b : GoString) (h : Fs.NamesH) (i : Fs.Ino),
      onFs (nameAtFQH p c1 js b h i) ∗
        (onFs (nameAtFQH p c1 js b h i) -∗
          (snapHeldQ p c1 js F R' ∧ (onFs iprop(∃ i : Fs.Ino, nameAtFQJ p c1 i js ∗ F i) ∗ R'))) := by
  unfold snapHeldQ
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro ⟨H, -⟩; iexfalso; iexact H
  · letI := S; letI := ok; letI := has
    simp only [onFs_some hfs]
    iintro ⟨⟨%b, %h, %i, Hn, #Hc, HF⟩, HR⟩
    iexists b, h, i
    iframe Hn
    iintro Hn
    isplit
    · iframe HR
      iexists b, h, i
      iframe Hn Hc HF
    · iframe HR
      iexists i
      iframe HF
      iunfold nameAtFQH at Hn
      icases Hn with ⟨%R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩
      iunfold nameAtFQJ
      iexists R, d, b, dq, qc, h
      iframe Hp Hcp Hn Hinv Hsh
      ipureintro; exact hp

/-- The rename identifies the inode used to open the backend. The opener's
precondition and both parts of its result pass through at that inode. -/
private theorem storage.OpenSnapshotBackend.wp_proofAt
    (wp_GetIndex : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (wp_DBFilePath : snap.Snapshotter.DBFilePath.spec (GF := GF) (hG := hG))
    (wp_Errorf : EtcdGrove.fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_Rename : os.Rename.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_syncDir : storage.syncDir.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (P : BParams) (D : Data) (W Pk : BNames → IProp GF) (γo : VDB)
    (R' : IProp GF) (c1 : Qp) (s1 : Option Qp) (js : Fs.Ino) (F : Fs.Ino → IProp GF) (c2 : Qp) (s2 : Option Qp) (J : Fs.Ino)
    (bm : Fs.Ino → BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Qr Rp : Fs.Ino → IProp GF)
    (Pre : GoInterface → Fs.Ino → IProp GF)
    (NP : BNames → Loc → Fs.Ino → Fs.Ino → IProp GF)
    (Out : BNames → Fs.Ino → Fs.Ino → IProp GF)
    (wp_OpenBackend : ∀ (h : GoInterface) (is : Fs.Ino),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
          newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk (bm is) ∗
          Pre h is }}
        (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenBackend)) (Val #cfg)) (Val #h))
      {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
          RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
          NP γ b is i0 ∗ hooksAt b h ∗ bFile γ (config.backendPathOf cfg.DataDir') ∗ Out γ is i0 }}) :
    cfg.DataDir'.length < 2 ^ 60 →
    (o.map SnapMetaC.model).getD metaZero = md →
    fracRest c1 s1 →
    fracRest c2 s2 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
        sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
        snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗ bPathQ γo (config.backendPathOf cfg.DataDir') c2 J ∗
        (∀ is : Fs.Ino, Pre (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) is) ∗
        (⌜js = J⌝ -∗ renStepG (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') γo
          c1 s1 s2 J F Qr) ∗
        (∀ is : Fs.Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
          renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') -∗
          |NC={⊤}=> (newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk (bm is) ∗ Rp is)) }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend)) (Val #cfg))
        (Val #ss)) (Val #sn)) (Val #hk))
    {{ (be err : GoInterface), RET (PairV #be #err);
        sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (is : Fs.Ino) (b : Loc) (γ : BNames) (i0 : Fs.Ino),
            ⌜be = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b⌝ ∗
            NP γ b is i0 ∗
            hooksAt b (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
            Out γ is i0 ∗ R' ∗ Rp is ∗
            bFile γ (config.backendPathOf cfg.DataDir') ∗
            renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
              (config.backendPathOf cfg.DataDir')) ∨
         (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧
            ¬ (snap.dirReadOk ss ∧
              renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir'))⌝ ∗
            snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗ bPathQ γo (config.backendPathOf cfg.DataDir') c2 J)) }} := by
  intro hdd hmo hc1 hc2
  wp_start as ⟨#Hss, Hmdp, Hsm, Hhd, Hpo, Hpre, Hst, Hkn⟩
  -- ((α), the durable take, 2026-12-05; M′) the snapshot file's name claim, at code's `c1`, lent to `DBFilePath`;
  -- its crash promise and what the caller lends of the file stay here
  icases snapHeldQ_name _ _ _ _ _ $$ Hhd with ⟨%bn, %hn, %iN, Hnm, Hback⟩
  ihave #Hraftpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_GetIndex $$ [$Hraftpb $Hsm] as Hsm
  rw [hmo]
  ihave #Hsnpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap $$ []
  · iPkgInit
  wp_apply (wp_DBFilePath _ _ _ c1 js bn hn iN) $$ [$Hsnpkg $Hss $Hnm] as %p %err ⟨Hnm, Hp⟩
  ihave Hf := Hback $$ Hnm
  icases Hp with (%Hp | ⟨%Herr, Hok⟩)
  · obtain ⟨rfl, rfl⟩ := Hp
    -- ((a); M′) the file at code's `c1` for the rename (`os.Rename.spec` takes `fileAtQ` over the file predicate
    -- `F`), passed to the caller's update at the commit
    icases Hf with ⟨-, ⟨Hf, HR'⟩⟩
    wp_auto
    ipersist cfg
    ihave #Hcf := cfg
    iStructNamed Hcf
    wp_apply (wp_BackendPath _ _ _ hdd) $$ [$DataDir] as -
    -- (S5) the rename, with no error: the file at the backend path, the snapshot's name free; (B4-R R4 point 3)
    -- the caller's update run at its commit
    have hpar := snap.snapDBPath_parent cfg.DataDir' md.Index'
    rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
    · isimp only [onFs_none hfs] at Hf
      iexfalso; iexact Hf
    -- ((a‴), #92 H7-lend 2026-12-09) the snapshot file's directory `js` is the backend path's `J`: the two paths'
    -- parent is one (`hpar`), the two claims' roots one (`wp_osSharedAgree`), so their spines agree (`osPathS_agree`);
    -- the caller's update is then given `js = J`
    isimp only [onFs_some hfs, backend.nameAtFQJ] at Hf
    isimp only [backend.bPathQ, onFs_some hfs, backend.nameAtFQJ] at Hpo
    icases Hf with ⟨%i1, ⟨%R1, %d1, %b1, %dq1, %qc1, %h1, %hp1, #Hinv1, #Hsh1, Hp1, Hcp1, Hn1⟩, HF1⟩
    icases Hpo with ⟨%i2, Hino2, ⟨%R2, %d2, %b2, %dq2, %qc2, %h2, %hp2, #Hinv2, #Hsh2, Hp2, Hcp2, Hn2⟩⟩
    iapply Fs.wp_osSharedAgree (L := hG.goose_localGS) R1 R2 _ rfl CoPset.subseteq_top _ $$ Hsh1 Hsh2
    iintro %hR
    subst hR
    have hd12 : d1 = d2 := by
      have hq := hpar
      rw [hp1.1, Fs.parentOf_child' _ _ hp1.2.1, hp2.1, Fs.parentOf_child' _ _ hp2.2.1] at hq
      exact Option.some.inj hq
    subst hd12
    imod (Fs.osPathS_persist R1 d1 dq1 js) $$ Hp1 with #Hpd1
    imod (Fs.osPathS_persist R1 d1 dq2 J) $$ Hp2 with #Hpd2
    ihave %hjs := Fs.osPathS_agree R1 d1 DFrac.discard DFrac.discard js J $$ Hpd1 Hpd2
    ihave Hst := Hst $$ %hjs
    ihave Hf : backend.fileAtQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 F $$ [Hcp1 Hn1 HF1]
    · simp only [backend.fileAtQ, onFs_some hfs]
      iexists i1
      iframe HF1
      iunfold backend.nameAtFQ
      iexists R1, d1, b1, DFrac.discard, js, qc1, h1
      iframe Hinv1 Hsh1 Hpd1 Hcp1 Hn1
      ipureintro; exact hp1
    ihave Hpo : backend.bPathQ γo (config.backendPathOf cfg.DataDir') c2 J $$ [Hino2 Hcp2 Hn2]
    · simp only [backend.bPathQ, onFs_some hfs]
      iexists i2
      iframe Hino2
      iunfold backend.nameAtFQJ
      iexists R1, d1, b2, DFrac.discard, qc2, h2
      iframe Hinv2 Hsh1 Hpd2 Hcp2 Hn2
      ipureintro; exact hp2
    -- ((F); M′) the snapshot file's claim at code's `c1` with the caller's share `s1`, the backend path's at code's
    -- `c2` with the caller's share `s2`
    have hRn := wp_Rename _ _ F γo c1 c2 s1 s2 J Qr hpar
      (snap.snapDBPath_ne_backendPath cfg.DataDir' md.Index') hc1 hc2
    wp_apply hRn $$ [$Hf $Hpo $Hst] as %err2 ⟨%Hr, %is, Hf, Hrn⟩
    subst Hr
    wp_auto
    -- (pin e94f33b50) the snapshot directory synced after the rename, with no error (`theFs`'s
    -- `FsNoErrAll`): the rename's entry committed
    wp_apply (wp_BackendPath _ _ _ hdd) $$ [$DataDir] as -
    wp_apply wp_Dir (config.backendPathOf cfg.DataDir')
    iintro %dr %hdr
    rw [config.dirModel_backendPathOf] at hdr
    subst hdr
    isimp only [backend.fileAtI, onFs_some hfs, backend.nameAtFQJ] at Hf
    isimp only [backend.renamed, onFs_some hfs] at Hrn
    icases Hf with ⟨⟨%R, %d, %b, %dq0, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩, Hfh⟩
    icases Hrn with ⟨%x, #Hent, #Hlb⟩
    obtain ⟨hpath, hb, hi, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath
    subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    obtain ⟨Sio, hino, hpS, h1, h2⟩ := nex.ok
    have hne : Fs.FsNoErrOn (· = config.snapDirOf cfg.DataDir') := ⟨Sio, hino, h1, h2, fun p _ => hpS p⟩
    -- ((O2′)) the log past every entry of code's claim on the backend path's name, so that the sync below commits
    -- them all (Go: `syncDir` after `os.Rename`, `server/storage/backend.go:75`)
    imod Fs.osNames_next R J _ _ h CoPset.subseteq_top $$ Hsh Hn with ⟨Hn, #Hlbh⟩
    ihave #Hlbm : Fs.osLogLb (max (x + 1) h.next) $$ [Hlb Hlbh]
    · rcases Nat.le_total (x + 1) h.next with hle | hle
      · rw [Nat.max_eq_right hle]; iexact Hlbh
      · rw [Nat.max_eq_left hle]; iexact Hlb
    wp_apply (wp_syncDir (config.snapDirOf cfg.DataDir') R J dq0 qc (max (x + 1) h.next) hne hfd)
      $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlbm] as ⟨Hp, Hcp, #Hcm⟩
    (try wp_auto)
    ihave #Hcm1 : Fs.osCommitLb (x + 1) $$ [Hcm]
    · iapply Fs.osCommitLb_le (x + 1) (Nat.le_max_left _ _) $$ Hcm
    -- ((O2′)) the renamed name durable at code's history: every entry of `h` committed
    imod Fs.osNames_histCoh R J (.only [b]) (DFrac.own c2) h CoPset.subseteq_top $$ Hsh Hn with ⟨Hn, %hcoh⟩
    ihave #Hnc : backend.nameCrash h J b (backend.durNamed is) $$ [Hcm]
    · unfold backend.nameCrash
      iexists max (x + 1) h.next
      iframe Hcm
      ipureintro
      exact backend.crashLeaves_mono (backend.crashLeaves_of_coh hcoh (by simp [Fs.NameSet.Mem])
        (fun xe hxe => Nat.lt_of_lt_of_le (hcoh.1 xe hxe) (Nat.le_max_right _ _)))
        (fun v hv => hv.trans hi)
    ihave Hdur : backend.renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
        (config.backendPathOf cfg.DataDir') $$ []
    · simp only [backend.renamedDur, onFs_some hfs]
      iexists x
      iframe Hent Hcm1
    ihave Hdur2 : backend.renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
        (config.backendPathOf cfg.DataDir') $$ []
    · simp only [backend.renamedDur, onFs_some hfs]
      iexists x
      iframe Hent Hcm1
    ihave Hf : backend.fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr $$ [Hp Hcp Hn Hfh]
    · simp only [backend.fileAtID, onFs_some hfs, backend.nameAtFQJD]
      iframe Hfh
      iexists R, config.snapDirOf cfg.DataDir', b, dq0, qc, h
      iframe Hinv Hsh Hp Hcp Hn Hnc
      ipureintro; exact ⟨hpath, hb, hi, hfit⟩
    -- (B4-R R4 point 3) the caller's continuation makes the open's file input
    ihave Hnf := Hkn $$ %is Hf Hdur2
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod Hnf $$ Hnc with ⟨Hnc, Hnf, HRp⟩
    imodintro
    iframe Hnc
    -- ((M1)) the open at the renamed inode's mode
    ihave Hpre := Hpre $$ %is
    wp_apply (wp_OpenBackend _ is)
      $$ [$Hpkg $Hnf $Hpre] as %b %γ %i0 ⟨Hnew, #Hhka, #Hbf, Hout⟩
    iapply HΦ
    iframe Hmdp Hsm
    ileft
    isplitr
    · ipureintro; rfl
    iexists is, b, γ, i0
    iframe Hnew Hhka Hout Hbf HR' HRp Hdur
    ipureintro; rfl
  · obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr.1
      | ok ei => exact ⟨ei, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_apply wp_Errorf $$ [$Hfmt $Hsl Hok] as %e -
    · fmt_args_intro
      isplitl [Hok]
      · iapply fmt.argOkAt_of_fmtErrorOkOrNil
        isplitr
        · ipureintro; decide
        · iapply fmtErrorOkOrNil_of $$ Hok
      · itrivial
    iapply HΦ
    iframe Hmdp Hsm
    iright
    iframe Hpo
    isplitr
    · ipureintro
      exact ⟨nofun, rfl, fun h => Herr.2 h.1⟩
    -- ((α); M′) the token back: `DBFilePath` gave the name's claim back
    icases Hf with ⟨Hf, -⟩
    iframe Hf

theorem storage.OpenSnapshotBackend.wp_proof
    (wp_GetIndex : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (wp_DBFilePath : snap.Snapshotter.DBFilePath.spec (GF := GF) (hG := hG))
    (wp_Errorf : EtcdGrove.fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_Rename : os.Rename.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_syncDir : storage.syncDir.spec (GF := GF) (hG := hG))
    (wp_OpenBackend : storage.OpenBackend.spec (GF := GF) (hG := hG)) :
    storage.OpenSnapshotBackend.spec (GF := GF) (hG := hG) := by
  intro _ _ cfg ss sn mp hk dq dq' md o P D W Pk K γo R' c1 s1 js F c2 s2 J bm Qc Qo Qr Rp Pr Hk
  exact storage.OpenSnapshotBackend.wp_proofAt
    wp_GetIndex wp_DBFilePath wp_Errorf wp_Rename wp_BackendPath wp_Dir wp_syncDir
    cfg ss sn mp hk dq dq' md o P D W Pk γo R' c1 s1 js F c2 s2 J bm Qc Qo Qr Rp
    (fun h is => openPreR cfg h P D W Pk K (bm is) Pr Hk)
    (fun γ b is i0 => newPostKM γ P W Pk K b D ((bm is).at i0).tagOf Pr Hk)
    (fun γ is i0 => openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk)
    (fun h is => wp_OpenBackend cfg h P D W Pk K (bm is) Qc Qo Pr Hk)

/-- (I-B, W06) Proof of `storage.OpenSnapshotBackend.specIn` preserving idle `rbOwnIn`. -/
theorem storage.OpenSnapshotBackend.wp_proofIn
    (wp_GetIndex : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (wp_DBFilePath : snap.Snapshotter.DBFilePath.spec (GF := GF) (hG := hG))
    (wp_Errorf : EtcdGrove.fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_Rename : os.Rename.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_syncDir : storage.syncDir.spec (GF := GF) (hG := hG))
    (wp_OpenBackend : storage.OpenBackend.specIn (GF := GF) (hG := hG)) :
    storage.OpenSnapshotBackend.specIn (GF := GF) (hG := hG) := by
  intro _ _ cfg ss sn mp hk dq dq' md o P D W Pk K γo R' c1 s1 js F c2 s2 J bm Qc Qo Qr Rp Pr Hk
  exact storage.OpenSnapshotBackend.wp_proofAt
    wp_GetIndex wp_DBFilePath wp_Errorf wp_Rename wp_BackendPath wp_Dir wp_syncDir
    cfg ss sn mp hk dq dq' md o P D W Pk γo R' c1 s1 js F c2 s2 J bm Qc Qo Qr Rp
    (fun h is => openPreR cfg h P D W Pk K (bm is) Pr Hk)
    (fun γ b is i0 => newPostKMIn γ P W Pk K b D ((bm is).at i0).tagOf Pr Hk)
    (fun γ is i0 => openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk)
    (fun h is => wp_OpenBackend cfg h P D W Pk K (bm is) Qc Qo Pr Hk)

/-- Keep the guarded backend handle and the held commit law at the renamed inode. -/
theorem storage.OpenSnapshotBackend.wp_proofInGH
    (wp_GetIndex : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (wp_DBFilePath : snap.Snapshotter.DBFilePath.spec (GF := GF) (hG := hG))
    (wp_Errorf : EtcdGrove.fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_Rename : os.Rename.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_syncDir : storage.syncDir.spec (GF := GF) (hG := hG))
    (wp_OpenBackend : storage.OpenBackend.specInGH (GF := GF) (hG := hG)) :
    storage.OpenSnapshotBackend.specInGH (GF := GF) (hG := hG) := by
  intro _ _ G cfg ss sn mp hk dq dq' md o P D W Pk Pkh K γo R' c1 s1 js F c2 s2 J bm Qc Qo Qr Rp Pr Hk hrel
  exact storage.OpenSnapshotBackend.wp_proofAt
    wp_GetIndex wp_DBFilePath wp_Errorf wp_Rename wp_BackendPath wp_Dir wp_syncDir
    cfg ss sn mp hk dq dq' md o P D W Pk γo R' c1 s1 js F c2 s2 J bm Qc Qo Qr Rp
    (fun h is => openPreRGH G cfg h P D W Pk Pkh K (bm is) Pr Hk)
    (fun γ b is i0 => newPostKMGInH G γ P W Pk Pkh K b D ((bm is).at i0).tagOf Pr Hk)
    (fun γ is i0 => openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk)
    (fun h is => wp_OpenBackend G cfg h P D W Pk Pkh K (bm is) Qc Qo Pr Hk hrel)

/-- Use the selected inode’s seed when opening the renamed snapshot. -/
theorem storage.OpenSnapshotBackend.wp_proofInGHWith
    (wp_GetIndex : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (wp_DBFilePath : snap.Snapshotter.DBFilePath.spec (GF := GF) (hG := hG))
    (wp_Errorf : EtcdGrove.fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_Rename : os.Rename.spec (GF := GF) (hG := hG))
    (wp_BackendPath : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_syncDir : storage.syncDir.spec (GF := GF) (hG := hG))
    (wp_OpenBackend : storage.OpenBackend.specInGHWith (GF := GF) (hG := hG)) :
    storage.OpenSnapshotBackend.specInGHWith (GF := GF) (hG := hG) := by
  intro _ _ G cfg ss sn mp hk dq dq' md o P D W Pk Pkh K γo R' c1 s1 js F c2 s2 J bm Qc Qo Qr Rp Pr Hk hrel
  refine storage.OpenSnapshotBackend.wp_proofAt
    wp_GetIndex wp_DBFilePath wp_Errorf wp_Rename wp_BackendPath wp_Dir wp_syncDir
    cfg ss sn mp hk dq dq' md o P D W Pk γo R' c1 s1 js F c2 s2 J bm Qc Qo Qr Rp
    (fun h is => iprop(∃ K0 : BNames → IProp GF,
      ⌜handsOffCommit P W Pk Pkh K0 K (bm is) D Pr Hk⌝ ∗
      openPreRGH G cfg h P D W Pk Pkh K0 (bm is) Pr Hk))
    (fun γ b is i0 => newPostKMGInH G γ P W Pk Pkh K b D ((bm is).at i0).tagOf Pr Hk)
    (fun γ is i0 => openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk)
    ?_
  intro h is
  iintro %Φ ⟨Hpkg, Hfile, %K0, %handoff, Hpre⟩ HΦ
  iapply (wp_OpenBackend G cfg h P D W Pk Pkh K (bm is) Qc Qo Pr Hk hrel K0 handoff)
    $$ [Hpkg Hfile Hpre] HΦ
  iframe Hpkg Hfile Hpre

end proof

end EtcdGrove
end Perennial

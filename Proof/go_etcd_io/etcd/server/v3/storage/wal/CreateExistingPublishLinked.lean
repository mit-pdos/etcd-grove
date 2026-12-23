/- Offline publication of one WAL segment during etcdutl restore.
The destination starts empty. The newly published directory has two
path users until Close, the pipeline worker and the directory handle. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateExistingLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateExistingRenameLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateExistingRunLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreatePure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreatePre

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs WalEnc

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- Separate the resources of publication from the encoder and locked
file. Both path fractions can be recovered once the worker has exited. -/
def WalFs.publishedOffline (w : Loc) (R : Roots) (jr J : Ino) (r nm : GoString)
    (qp a : Qp) (x : Nat) : IProp GF :=
  iprop(∃ (d b : Qp) (hB : NamesH) (fp : Loc) (γ : PipeNames) (df : Loc) (dfd : w64) (s : Nat),
    ⌜d + d + a = qp ∧ d + d + b = 1 ∧ hB.cur !! nm = some (.dir J) ∧ hB.next ≤ x + 1 ∧ fp ≠ null⌝ ∗
    osNames jr (.only [nm]) (DFrac.own b) hB ∗ osLogged x (renDirEnt jr (tmpName nm) nm J s) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"fp" w ↦ fp ∗
    isOfflinePipe fp γ R (child r nm) (.own d) J (1 : Qp).half.half ∗ pipeMain γ 0 ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"dirFile" w ↦ df ∗
    os.ownFile df dfd (child r nm) (DFrac.own 1) ∗ osDirFdS dfd J .idle ∗
    osPathS R (child r nm) (DFrac.own d) J ∗ osCallPerm (callKey R r) (1 : Qp).half.half)

theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.renameWAL.wp_proofOffline [HasExt reflectExt]
    (R : Roots) (jr J old : Ino) (r nm : GoString) (qp : Qp) (ht hb hold hzero : NamesH)
    (w lg : Loc) (mds : GoSlice) (md : List w8) (e lt f : Loc) (snapi enti : w64)
    (hnm : NameOk nm) (hlen : (child r nm).length < 2 ^ 60)
    (hsrc : ht.cur !! tmpName nm = some (.dir J)) (hdst : hb.cur !! nm = some (.dir old))
    (hem : hold.cur = ∅) (h0 : hzero.cur !! pipeTmp 0 = none) (hfs : FsNoErr)
    (hrfit : PathFits r) (htfit : PathFits (child r (tmpName nm))) (hnfit : PathFits (child r nm))
    (hpf : PathFits (child (child r nm) (pipeTmp 0))) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
       osInv ∗ osSharedInv R ∗ osPathS R r (DFrac.own qp) jr ∗ osCallPerm (callKey R r) 1 ∗
       osNames jr (.only [tmpName nm]) (DFrac.own 1) ht ∗ osNames jr (.only [nm]) (DFrac.own 1) hb ∗
       osNames old (.except []) (DFrac.own 1) hold ∗ osNames J (.only [pipeTmp 0]) (DFrac.own 1) hzero ∗
       walPreIn w lg (child r nm) mds md e lt f snapi enti ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"fp" w ↦ (null : Loc) ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"dirFile" w ↦ (null : Loc) }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"renameWAL")) (Val #(child r (tmpName nm))))
    {{ RET (PairV #w #interface.nil); ∃ (a : Qp) (hT : NamesH) (x : Nat),
       ⌜hT.cur !! tmpName nm = none⌝ ∗ osPathS R r (DFrac.own a) jr ∗
       osCallPerm (callKey R r) (1 : Qp).half ∗ osNames jr (.only [tmpName nm]) (DFrac.own 1) hT ∗
       osLogLb (x + 1) ∗ walPreIn w lg (child r nm) mds md e lt f snapi enti ∗
       publishedOffline w R jr J r nm qp a x }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Ht, Hb, Hold, Hz, Hpre, Hfp, Hdf⟩
  iunfold walPreIn at Hpre
  icases Hpre with ⟨%locks, Hlg, #Hzap, Hdir, Hpre⟩
  ihave #Hpko : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  try wp_auto
  wp_apply wal.wp_removeEmpty R r nm jr old qp hb hold hnm hdst hem hfs hrfit hnfit
    $$ [$Hpko $Hos $Hsi $Hp $Hperm $Hb $Hold] as ⟨Hp, Hperm, %hb', Hb, %hdst'⟩
  try wp_auto
  wp_apply wal.wp_publishDirectory R r (tmpName nm) nm jr J qp ht hb' (tmpName_nameOk hnm) hnm
    (tmpName_ne nm) hsrc hdst' hfs htfit hnfit $$ [$Hos $Hsi $Hp $Hperm $Ht $Hb]
    as ⟨Hp, Hperm, %h, %x, %s, Hn, Hlogged, %he⟩
  let N := NameSet.only [tmpName nm,nm]
  have hB : ∀ b, (N.inter [nm]).Mem b ↔ (NameSet.only [nm]).Mem b := by
    intro b
    rw [NameSet.mem_inter]
    exact ⟨And.right, fun h => ⟨by rw [List.mem_singleton.mp h]; simp [N, NameSet.Mem], h⟩⟩
  have hT : ∀ b, (N.diff [nm]).Mem b ↔ (NameSet.only [tmpName nm]).Mem b := by
    intro b
    rw [NameSet.mem_diff]
    simp [N, NameSet.Mem]
    exact ⟨fun ⟨h1,h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, h ▸ tmpName_ne nm⟩⟩
  imod osNames_next R jr N _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  imod osNames_restrict_next R jr N _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hnext⟩
  have hbound : (h.restrict jr (N.inter [nm])).next ≤ x + 1 :=
    Nat.le_trans (hnext _ (fun b hb => ((NameSet.mem_inter _ _ _).1 hb).1)) (Nat.le_of_eq he.2.2.1)
  imod osNames_split R jr N [nm] _ CoPset.subseteq_top $$ Hsi Hn with ⟨Hnm, Htmp⟩
  imod osNames_rekey R jr _ (.only [nm]) _ hB CoPset.subseteq_top $$ Hsi Hnm with Hnm
  imod osNames_rekey R jr _ (.only [tmpName nm]) _ hT CoPset.subseteq_top $$ Hsi Htmp with Htmp
  have hJ : (h.restrict jr (N.inter [nm])).cur !! nm = some (.dir J) := by
    change restrictN (N.inter [nm]) h.cur !! nm = _
    rw [restrictN_lookup _ _ _ ((hB _).2 (by simp [NameSet.Mem])), he.2.1]
  have ht' : (h.restrict jr (N.diff [nm])).cur !! tmpName nm = none := by
    change restrictN (N.diff [nm]) h.cur !! tmpName nm = none
    rw [restrictN_lookup _ _ _ ((hT _).2 (by simp [NameSet.Mem])), he.1]
  obtain ⟨q, a, b, hqd, hqq⟩ := os.qp_common qp 1
  subst hqd
  icases (osPathS_frac R r q a jr).1 $$ Hp with ⟨Hpe, Hp⟩
  icases (osNames_join jr (.only [nm]) q b _ hqq).2 $$ Hnm with ⟨Hne, Hnb⟩
  ihave Hpc := osPathS_child R r nm (DFrac.own q) jr J _ hnm hJ $$ Hpe Hne
  icases (osPathS_frac R (child r nm) q.half q.half J).1 $$ [Hpc] with ⟨Hs1,Hs2⟩
  · rw [Qp.half_add_half]; iexact Hpc
  icases osPathS_callKey R r _ jr $$ Hp with ⟨Hp, %hkc⟩
  icases (osCallPerm_split _ (1 : Qp).half (1 : Qp).half).1 $$ [Hperm] with ⟨Hperm1,Hperm⟩
  · rw [Qp.half_add_half]; iexact Hperm
  icases (osCallPerm_split _ (1 : Qp).half.half (1 : Qp).half.half).1 $$ [Hperm1] with ⟨Hperm1,Hperm2⟩
  · rw [Qp.half_add_half]; iexact Hperm1
  ihave #Hwi : (wal.walInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  ihave #Hseg := wal.walInit_segSize $$ Hwi
  try wp_auto
  wp_apply go_etcd_io.etcd.server.v3.storage.wal.newFilePipeline.wp_proofOffline
    lg (child r nm) R (DFrac.own q.half) J hzero (1 : Qp).half.half h0 hfs hpf hlen
    $$ [Hperm1 Hs1 Hz] as %fp ⟨%hfp, %γ, Hpipe, Hmain⟩
  · rw [hkc nm]; iframe; iframe #
  try wp_auto
  wp_apply walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_OpenDirNE (child r nm) R J
    (DFrac.own q.half) (1 : Qp).half.half (FsNoErr.on hfs) hnfit $$ [Hs2 Hperm2]
    as %df %err ⟨Hs2, Hperm2, %dfd, %herr, Hdf1, Hdfd⟩
  · rw [hkc nm]; iframe; iframe #
  rw [hkc nm]
  subst herr
  try wp_auto
  iapply HΦ
  iexists a, h.restrict jr (N.diff [nm]), x
  isplitr
  · ipureintro; exact ht'
  iframe Hp Hperm Htmp
  isplitr
  · rw [← he.2.2.1]; iexact Hlb
  isplitl [Hlg Hdir Hpre]
  · iunfold walPreIn
    iexists locks
    iframe; iframe #
  iunfold publishedOffline
  iexists q.half, b, h.restrict jr (N.inter [nm]), fp, γ, df, dfd, s
  isplitr
  · ipureintro
    rw [Qp.half_add_half]
    exact ⟨rfl, hqq, hJ, hbound, hfp⟩
  iframe

omit [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [ExtSemantics clockExt] [ClockSemOk]
     [HasExt clockExt] [go.BasicIntoValInj] [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] in
theorem walPreIn_offlineDir (w : Loc) (dir : GoString) (lg : Loc) (mds : GoSlice) (md : List w8)
    (e lt f : Loc) (snapi enti : w64) :
    ⊢ walPreIn (GF := GF) w lg dir mds md e lt f snapi enti -∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"dir" w ↦ dir ∗
      (structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"dir" w ↦ dir -∗
        walPreIn w lg dir mds md e lt f snapi enti) := by
  iintro H
  unfold walPreIn
  icases H with ⟨%locks, Hlg, Hzap, Hdir, Hr⟩
  iframe Hdir
  iintro Hdir
  iexists locks
  iframe

set_option hygiene false in
/-- The tail of Create after a successful offline rename. The caller
retains the parent and its empty temp name, the original walPreIn, and
a commit lower bound covering the rename. This tactic names the caller's
hypotheses, as does create_contNE for the live WAL. -/
macro "create_sync_offline" w:term:max : tactic => `(tactic| (
    try wp_auto
    icases walPreIn_offlineDir $w (child r nm) _ _ _ _ _ _ _ _ $$ Hpre with ⟨HdirOffline, Hpre⟩
    try wp_auto
    wp_apply walfs.filepath.wp_Dir (child r nm) as %pd %hpd
    rw [dir_child_model hrc hnm] at hpd
    subst pd
    ihave Hpre := Hpre $$ HdirOffline
    wp_apply walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_OpenDirNE r R jr (DFrac.own a)
      (1 : Qp).half (FsNoErr.on hfs) hrfit $$ [Hp Hperm]
      as %pf %perr ⟨Hp, Hperm, %pfd, %hperr, Hpf, Hpfd⟩
    · iframe; iframe #
    subst hperr
    try wp_auto
    wp_apply (_root_.Perennial.time.wp_Now _) $$ [Hmclk] as %t0 -
    all_goals try iexact Hmclk
    try wp_auto
    wp_apply walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_FsyncDirS pf pfd r (DFrac.own 1)
      R jr .idle (x + 1) $$ [Hpf Hpfd] as %ferr ⟨Hpf, Hpfd, Hfr⟩
    · iframe; iframe #
    icases Hfr with (⟨%hfe, -, -⟩ | ⟨%hfe, #Hcm⟩)
    · exact absurd (FsNoErr.on hfs) hfe.2
    subst hfe
    try wp_auto
    ihave #HenvOffline := Henv
    iunfold encEnv at HenvOffline
    icases HenvOffline with ⟨-, -, -, #Htm, #Hmet0⟩
    iunfold wal.metricsInit at Hmet0
    icases Hmet0 with ⟨⟨%hfs', #Hhs, #Hhspec⟩, -, -⟩
    iunfold wal.histSpec at Hhspec
    icases Hhspec with ⟨#Hhspec, -⟩
    wp_apply (_root_.Perennial.time.wp_Since _) $$ [Hmclk] as %dur -
    all_goals try iexact Hmclk
    try wp_auto
    haveI _hni : go.NotInterface go.int64 := ⟨by unfold go.int64; trivial⟩
    wp_pures
    wp_apply (_root_.Perennial.time.Duration.wp_Seconds dur) as %fl -
    try wp_auto
    wp_apply Hhspec
    iclear Hhspec Hhs
    try wp_auto
    obtain ⟨SioOffline, hSiOffline, hNOffline1, hNOffline2, -⟩ := id hfs
    haveI := hNOffline1
    haveI := hNOffline2
    wp_apply os.File.Close.wp_proofDirSNE hSiOffline pf pfd r jr .idle $$ [Hpf Hpfd] as -
    · iframe; iframe #
    try wp_auto
    wp_apply +noauto walfs.os.wp_RemoveAllAbsentS r (tmpName nm) jr R a (DFrac.own 1) hT (1 : Qp).half
      (tmpName_nameOk hnm) hht $$ [Hp Htmp Hperm] as %err' ⟨Hp, Htmp, Hperm, -⟩
    · iframe; iframe #
    try wp_auto))

end Perennial.EtcdGrove

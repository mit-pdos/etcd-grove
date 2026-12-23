/- Close the one-segment WAL used by etcdutl's restore. No cut or
reader competes for the file. The worker exits before the final sync. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateExistingPublishLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PreSync
public import Proof.os.CloseNE

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs WalEnc

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

def WalFs.closedOffline (R : Roots) (jr J : Ino) (r nm : GoString) (qp a : Qp) (x : Nat) : IProp GF :=
  iprop(∃ (d b : Qp) (hB : NamesH) (s : Nat),
    ⌜d + d + a = qp ∧ d + d + b = 1 ∧ hB.cur !! nm = some (.dir J) ∧ hB.next ≤ x + 1⌝ ∗
    osNames jr (.only [nm]) (DFrac.own b) hB ∗ osLogged x (renDirEnt jr (tmpName nm) nm J s) ∗
    osPathS R (child r nm) (DFrac.own d) J ∗ osCallPerm (callKey R r) (1 : Qp).half.half ∗
    offlineReturned R (child r nm) (DFrac.own d) J (1 : Qp).half.half)

set_option maxHeartbeats 600000 in
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.wp_proofOffline
    (R : Roots) (jr J : Ino) (r nm : GoString) (qp a : Qp) (x : Nat)
    (w lg : Loc) (mds : GoSlice) (md : List w8) (e lt f : Loc) (snapi enti : w64)
    (fd : w64) (name : GoString) (d : OsFd) (out : List w8) (c : w32)
    (W : List w8 → IProp GF) (S : List w8 → IProp GF)
    (Q : IProp GF) (lim : Nat) (hlen : out.length ≤ lim) (hfs : FsNoErr)
    (hsync : walPreSyncOk f W S)
    (hclose : S out ⊢ os.ownFile f fd name (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗ Q) :
    ⊢ io.writerStreamPNE (wal.fileWi f) (fun ys => ys.length ≤ lim) W
         (fun _ _ => iprop(⌜¬ FsNoErrIno⌝)) -∗
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
       publishedOffline w R jr J r nm qp a x ∗ walPreIn w lg (child r nm) mds md e lt f snapi enti ∗
       ownEncoder e (wal.fileWi f) c [] ∗ W out ∗ fdLocksW fd d ∗ osInv }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"Close")) (Val #()))
    {{ RET #interface.nil; closedOffline R jr J r nm qp a x ∗ Q }} := by
  iintro #Hw
  obtain ⟨Sio, hSi, hN1, hN2, -⟩ := id hfs
  haveI := hN1
  haveI := hN2
  wp_start as ⟨Hpub, Hpre, Henc, Hout, Hlks, #Hos⟩
  iunfold publishedOffline at Hpub
  icases Hpub with ⟨%q, %b, %hB, %fp, %γ, %df, %dfd, %s, %hpub, Hnm, Hlog, Hfp, #Hpipe, Hmain,
    HdirFile, Hdff, Hdfd, Hp, Hperm⟩
  obtain ⟨hqa, hqb, hJ, hbound, hfpn⟩ := hpub
  iunfold walPreIn at Hpre
  icases Hpre with ⟨%locks, Hlg, #Hlgok, Hdir, Hmd, #Hmds, Hns, #Hmu, Henti, Hsnapi, Hfe, %Hen,
    Hlocks, Hls, Hcap, #Hlt⟩
  icases Hmu with ⟨%γm, #Hmu⟩
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨#Hbin, -, -, -, -, #Hsync, #Hproto, -, -, -, -, -, -, #Htime, -, -, #Hzp, -, -, -, -, -, -, -⟩
  ihave #Hwi : (wal.walInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  ihave #Hmet := wal.walInit_metrics $$ Hwi
  ihave #Henv : (encEnv : IProp GF) $$ []
  · iunfold encEnv; iframe #
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply sync.Mutex.wp_Lock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hsync] as ⟨Hlocked, -⟩
  try wp_auto
  simp only [decide_eq_false hfpn]
  try wp_auto
  wp_apply go_etcd_io.etcd.server.v3.storage.wal.filePipeline.Close.wp_proofOffline
    fp γ R (child r nm) (DFrac.own q) J (1 : Qp).half.half $$ [$Hpipe $Hmain] as Hleft
  try wp_auto
  wp_apply walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_tail w locks [] lt (DFrac.own 1)
    (DFrac.own 1) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
  · iframe
  ihave #Hlt0 := Hlt
  iunfold fileutil.lockedFile at Hlt0
  ihave %hltn := typedPointsto_not_null lt _ _ $$ Hlt0
  simp only [decide_eq_false hltn]
  try wp_auto
  wp_apply (walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_syncPreL w lg (child r nm) mds md e []
    lt f snapi enti W (fun _ _ => iprop(⌜¬ FsNoErrIno⌝)) S lim out [] c hlen hsync) $$ [Hw]
    [Hlg Hdir Hmd Hns Henti Hsnapi Hfe Hlocks Hls Hcap Henc Hout] as %err ⟨Hpre, -, Hres⟩
  · iexact Hw
  · iframe Henv Hzp Henc
    iframe Hout
    iunfold walPreInL
    iexists locks
    iframe; iframe #
    ipureintro; exact Hen
  icases Hres with (⟨%herr, HS⟩ | ⟨-, (%hbad | ⟨%hbad, -⟩)⟩)
  all_goals try exact absurd (FsNoErr.on hfs) hbad
  subst err
  rw [List.append_nil]
  icases hclose $$ HS with ⟨Hf, Hfd, HQ⟩
  iunfold walPreInL at Hpre
  icases Hpre with ⟨%locks', -, -, -, -, -, -, -, -, -, -, -, Hlocks, Hls, -, -⟩
  ihave %hll := ownSlice_len _ _ _ $$ Hls
  have hl : sint.Z locks'.len = 1 := by simp at hll; word
  try wp_auto
  wp_for_bind
  wp_for_step
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z locks'.len := by word
  rw [decide_eq_true hb.2]
  simp only [↓reduceIte]
  try wp_auto
  try simp only [hb, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index locks' (sint.Z (W64 0)) [lt] (DFrac.own 1) lt hb.1 $$ [Hls] as -
  · iframe; ipureintro; rfl
  try wp_auto
  simp only [decide_eq_false hltn]
  try wp_auto
  iStructNamed Hlt0
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.fileutil.LockedFile.ty) (m := go!"Close")]
  wp_call
  try wp_auto
  ihave Hlks := fdLocksW_locks fd d $$ Hlks
  ihave Htok := fdLocks_toks fd d $$ Hlks
  wp_apply walfs.os.File.wp_Close f fd name d $$ [$Hos $Hf $Hfd $Htok] as %err ⟨-, %hokClose, -⟩
  have hn := hokClose.resolve_right (not_not_intro hfs)
  subst err
  try wp_auto
  wp_for_post
  inext
  wp_for_step
  rw [decide_eq_false (show ¬ sint.Z (W64 0 + W64 1) < sint.Z locks'.len by word)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  try wp_auto
  wp_apply os.File.Close.wp_proofDirSNE hSi df dfd (child r nm) J .idle $$ [$Hos $Hdff $Hdfd] as -
  try wp_auto
  wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hsync $Hlocked]
  try wp_auto
  iapply HΦ
  iframe HQ
  iunfold closedOffline
  iexists q, b, hB, s
  iframe
  ipureintro; exact ⟨hqa, hqb, hJ, hbound⟩

omit [go.Semantics] [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] in
/-- Recombine the caller's share with those used by the worker and
directory handle. The parent's commit bound covers the recovered name. -/
theorem WalFs.reclaimParent (R : Roots) (jr J : Ino) (r nm : GoString) (qp a : Qp) (x : Nat)
    (hnm : NameOk nm) :
    closedOffline (GF := GF) R jr J r nm qp a x ∗ osPathS R r (DFrac.own a) jr ∗
      osCallPerm (callKey R r) (1 : Qp).half ⊢
    osPathS R r (DFrac.own qp) jr ∗ osCallPerm (callKey R r) 1 ∗
      ∃ (hB h0 : NamesH) (s : Nat), osNames jr (.only [nm]) (DFrac.own 1) hB ∗
        osNames J (.only [pipeTmp 0]) (DFrac.own 1) h0 ∗ osLogged x (renDirEnt jr (tmpName nm) nm J s) ∗
        ⌜hB.cur !! nm = some (.dir J) ∧ hB.next ≤ x + 1 ∧ h0.cur !! pipeTmp 0 = none⌝ := by
  unfold closedOffline offlineReturned
  iintro ⟨⟨%q, %b, %hB, %s, %h, Hnm, Hlog, Hp1, Hc1, Hp2, Hc2, %h0, H0, %hzero⟩, Hp, Hc⟩
  obtain ⟨hqa, hqb, hJ, hbound⟩ := h
  icases osCallPerm_unchild R r nm _ jr (1 : Qp).half.half $$ Hp Hc2 with ⟨Hp, Hc2⟩
  ihave Hc1 := (osCallPerm_split _ (1 : Qp).half.half (1 : Qp).half.half).2 $$ [Hc1 Hc2]
  · iframe
  rw [Qp.half_add_half]
  ihave Hc := (osCallPerm_split _ (1 : Qp).half (1 : Qp).half).2 $$ [Hc Hc1]
  · iframe
  rw [Qp.half_add_half]
  ihave Hpc := (osPathS_frac R (child r nm) q q J).2 $$ [Hp1 Hp2]
  · iframe
  icases Fs.osPathS_unchild R r nm jr J (q + q) a hnm $$ [Hpc Hp] with ⟨%hn, Hp, Hn, %-⟩
  · iframe
  icases osNames_agree jr (.only [nm]) _ _ hn hB $$ Hn Hnm with %he
  subst he
  ihave Hnm := (osNames_join jr (.only [nm]) (q + q) b hn hqb).1 $$ [Hn Hnm]
  · iframe
  rw [hqa]
  iframe Hp Hc
  iexists hn, h0, s
  iframe
  ipureintro; exact ⟨hJ, hbound, hzero⟩

end Perennial.EtcdGrove

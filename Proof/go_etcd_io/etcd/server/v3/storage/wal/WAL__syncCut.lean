/-
`(*WAL).sync` after `cut`'s truncate (`WAL.sync.specCut`, `Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__cutTail.lean`;
W1-I): its own route, since the tail is in the truncate's window (`TailMetaT`: the truncate's zeros are a known
resize's, so `NoRzW` fails and the writer past the size, which keeps `TailMetaW`, does not apply). `cut` flushed
before it truncated, so nothing is pending (`h.pend = []`): the flush makes no `Write` (`encoder.flush.specPNE`
over a writer that refuses any byte, `walTailWT_writer`), then the window's fdatasync over `TailMetaT`
(`fileutil.Fdatasync.wp_proofTailW`/`wp_proofTailWNE`). `wp_proofCoreCut`/`wp_proofCoreCutNE` are `WAL__sync.lean`'s `wp_core` and
`WAL__syncNoErr.lean`'s `wp_proofCoreNE` with that flush. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__cutTail
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.WAL__syncLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.OpenWLocked
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.encoder__flush
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__tail
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailWriterW
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailFdatasync
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailFdatasyncNE
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Duration
public import Spec.time.Duration__Seconds_ptr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [syscall_sem : syscall.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable {Sio : IoSet} [FsStepSat (NoIoErr Sio)]

/-- **The tail in the truncate's window, its stream `out0`** (the writer's state for `wp_proofCoreCut`'s flush, nothing
pending): `walTailWS`'s shape over `TailMetaT`, the stream pinned to `out0`. -/
def walTailWT (f : Loc) (fd : w64) (name : GoString) (dir : GoString) (γ : GName) (i : Ino)
    (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) (o0 sz : Nat) (out0 out : List w8) :
    IProp GF :=
  iprop(walTailW (W := W) f fd name dir γ i H md cuts o0 (max sz (o0 + out.length)) out TailMetaT ∗
    ⌜out = out0⌝ ∗ ⌜o0 + out.length ≤ max sz maxBytes⌝)

/-- **A writer that takes no byte**: past `out0` the guard admits nothing, so no `Write` with bytes is
made (`io.writerStreamPNE`: vacuous). -/
theorem walTailWT_writer (f : Loc) (fd : w64) (name dir : GoString) (γ : GName) (i : Ino)
    (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) (o0 sz : Nat) (out0 : List w8) :
    ⊢ io.writerStreamPNE (wal.fileWi f) (fun ys => ys.length ≤ out0.length)
        (walTailWT (W := W) f fd name dir γ i H md cuts o0 sz out0) (fun _ _ => iprop(False)) := by
  unfold io.writerStreamPNE
  iintro !> %out %p %xs %dqp %hok %hx
  iintro !> %Φ ⟨HW, Hp⟩ HΦ
  iunfold walTailWT at HW
  icases HW with ⟨-, %hyo, -⟩
  subst hyo
  simp only [List.length_append] at hok
  exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hx

/-- **The core of `w.sync()`** (`sync.spec`, `specC`, `specCut`): what `sync` reads of the handle (the
logger, `unsafeNoSync`, the encoder, the tail's writer state, the locks, the ghost handle), the pending
bytes flushed past the size if need be (`wal.tailWriterW`) and the window's fdatasync
(`fileutil.Fdatasync.wp_proofTailW`): the tail synced and durable (`TailMetaS`), its size below ext4's
maximum offset. *Error*: everything lost. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.wp_proofCoreCut
    (Mr : WalMarshal)
    (wp_tail : go_etcd_io.etcd.server.v3.storage.wal.WAL.tail.spec (GF := GF) (hG := hG))
    (wp_flush : go_etcd_io.etcd.server.v3.storage.wal.encoder.flush.specPNE (GF := GF) (hG := hG))
    (wp_Fd : os.File.Fd.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : time.Since.spec (GF := GF) (hG := hG))
    (wp_Seconds_ptr : time.Duration.Seconds_ptr.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (R : Roots) (jr : Ino) (r : GoString) (w : Loc) (dir : GoString) (h : WalHS)
    (lg e lt f : Loc) (locks : GoSlice) (lfs : List Loc) (fd : w64) (name : GoString)
    (hrest : h.rest = 0) (hsplit : WalHS.Split Mr h) (hoff : h.o0 + h.out.length ≤ h.sz)
    (hsz : h.sz ≤ 0xffffffff000) (Hen : e ≠ null) (Hlt : lfs.getLast? = some lt)
    (hpend : h.pend = []) :
    {{ WalFs.walAreaOk walCodec Mr R jr r ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"lg" w ↦ lg ∗ zapLoggerOk lg ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"unsafeNoSync" w ↦ false ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"encoder" w ↦ e ∗
        ownEncoder e (wal.fileWi f) (h.crc Mr) h.pend ∗
        walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out TailMetaT ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"locks" w ↦ locks ∗
        locks ↦* lfs ∗ fileutil.lockedFile lt f ∗ encEnv ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        WalFs.walOpenWI (W := W) w dir h.inc }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"sync")) (Val #()))
    {{ (err : GoInterface), RET #err;
        (⌜err = GoInterface.nil⌝ ∗
          structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"lg" w ↦ lg ∗
          structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"unsafeNoSync" w ↦ false ∗
          structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"encoder" w ↦ e ∗
          ownEncoder e (wal.fileWi f) (h.crc Mr) [] ∗
          walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0
            (max h.sz (h.o0 + h.out.length + h.pend.length)) (h.out ++ h.pend) TailMetaS ∗
          structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"locks" w ↦ locks ∗
          locks ↦* lfs ∗ WalFs.walOpenWI (W := W) w dir h.inc ∗ WalFs.walSyncedLb dir h.inc h.H.length ∗
          ⌜max h.sz (h.o0 + h.out.length + h.pend.length) ≤ 0xffffffff000⌝) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err ∗ WalFs.walOpenWI (W := W) w dir h.inc ∗
          ∃ (rd : Bool) (lo lk : Option Bool), os.ownFile f fd name (DFrac.own 1) ∗
            osFd fd (DFrac.own 1) ⟨h.ino, rd, true, lo, lk⟩ ∗ fdLocks fd ⟨h.ino, rd, true, lo, lk⟩) }} := by
  wp_start as ⟨#Harea, Hlg, #Hzap, Hns, He, Henc, Htw, Hlocks, Hls, #Hltf, #Henv, #Hwpk, Hopen⟩
  imod machineClockLb_min with #Hmclk
  ihave #Hzpk : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  obtain ⟨ls, rfl⟩ := List.getLast?_eq_some_iff.1 Hlt
  wp_auto
  simp only [decide_eq_false Hen]
  wp_auto
  ihave Htw := (show walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out TailMetaT ⊢
      walTailWT (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out h.out by
    unfold walTailWT; rw [Nat.max_eq_left hoff]
    iintro H; iframe H; ipureintro
    exact ⟨rfl, Nat.le_trans hoff (Nat.le_max_left _ _)⟩) $$ Htw
  ihave #Hws := walTailWT_writer (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out
  wp_apply (wp_flush e (wal.fileWi f)
      (walTailWT (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out) (fun _ _ => iprop(False))
      (fun ys => ys.length ≤ h.out.length) h.out h.pend (h.crc Mr)
      (fun _ _ hp hy => Nat.le_trans hp.length_le hy) (by show (h.out ++ h.pend).length ≤ h.out.length; simp [hpend])) $$ [Hws]
      [Henc Htw] as %err ⟨Henc, Hres⟩
  · iexact Hws
  · iframe; iframe #
  icases Hres with (⟨%Herr, Htw⟩ | ⟨%Herr, -, HB⟩)
  rotate_left
  · iexfalso; iexact HB
  subst Herr
  iunfold walTailWT at Htw
  icases Htw with ⟨Htw, -, %hbx⟩
  wp_auto
  ihave #Henv0 := Henv
  iunfold encEnv at Henv0
  icases Henv0 with ⟨#Hproto, #Hbin, #Hsync, #Htime, #Hmet⟩
  iunfold wal.metricsInit at Hmet
  icases Hmet with ⟨⟨%hs, #Hhs, #Hhspec⟩, -, -⟩
  iunfold wal.histSpec at Hhspec
  icases Hhspec with ⟨#Hhspec, -⟩
  wp_apply (wp_Now _) $$ [$Hmclk] as %t -
  wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
  · iframe
  ihave #Hlt0 := Hltf
  iunfold fileutil.lockedFile at Hlt0
  iStructNamed Hlt0
  wp_auto
  ihave Hopen2 := (walOpenWI_cut (W := W) w dir h.inc).1 $$ Hopen
  icases Hopen2 with ⟨Hoc, Hpk, Hcf⟩
  icases walOpenWCI_incLb w dir h.inc $$ Hoc with ⟨Hoc, #Hil⟩
  have hwr := (WalHS.split_rest0 hsplit hrest).2
  ihave Htw := (show walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0
      (max h.sz (h.o0 + (h.out ++ h.pend).length)) (h.out ++ h.pend) TailMetaT ⊢
      walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0
      (max h.sz (h.o0 + h.out.length + h.pend.length)) (h.out ++ h.pend) TailMetaT by
    rw [List.length_append, Nat.add_assoc]) $$ Htw
  wp_apply (fileutil.Fdatasync.wp_proofTailW wp_Fd Mr R jr r f fd name dir h.γ h.ino h.H h.md h.cuts
      h.o0 (max h.sz (h.o0 + h.out.length + h.pend.length)) (h.out ++ h.pend) hwr h.inc) $$ [Htw Hcf]
      as %en ⟨Hcf, Hsy⟩
  · iframe Hil; iframe; iexact Harea
  have hmb : maxBytes = 0xffffffff000 := rfl
  simp only [List.length_append] at hbx
  have hbx' : max h.sz (h.o0 + h.out.length + h.pend.length) ≤ 0xffffffff000 := by omega
  wp_apply (wp_Since _) $$ [$Hmclk] as %dur -
  try wp_auto
  by_cases Hif : sint.Z (W64 1000000000) < sint.Z dur
  all_goals first | simp only [decide_eq_true Hif] | simp only [decide_eq_false Hif]
  all_goals (wp_pures; try wp_auto)
  · wp_apply wp_Duration as %f1 -
    wp_apply wp_Duration as %f2 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    try wp_auto
    wp_apply wp_Warn lg _ _ $$ []
    · iframe #
    try wp_auto
    wp_apply (wp_Seconds_ptr _ dur) $$ [took] as %fl took
    · iframe
    try wp_auto
    wp_apply Hhspec
    try wp_auto
    iapply HΦ
    icases Hsy with (⟨%H0, Htw, #HS⟩ | ⟨%H0, Htw⟩)
    · ileft
      isplitr
      · ipureintro; subst H0; rfl
      ihave Hopen : WalFs.walOpenWI (W := W) w dir h.inc $$ [Hoc Hpk Hcf]
      · iapply (walOpenWI_cut (W := W) w dir h.inc).2; iframe
      iframe Hlg Hns He Henc Htw Hlocks Hls Hopen HS
      ipureintro; exact hbx'
    · iright
      isplitr
      · ipureintro; unfold errnoErr; simp; exact H0
      isplitr
      · iapply (_root_.Perennial.errnoErr_fmtErrorOk en (by intro h; exact H0 h))
        iapply syscall.errnoOk_of_isPkgInit; iPkgInit
      unfold walTailW
      icases Htw with ⟨Hf, ⟨%rd, %lo, %lk, Hfd, Hlkt⟩, -⟩
      isplitl [Hoc Hpk Hcf]
      · iapply (walOpenWI_cut (W := W) w dir h.inc).2; iframe
      ihave Hlkt := fdLocksW_locks _ _ $$ Hlkt
      iexists rd, lo, lk; iframe Hf Hfd Hlkt
  · try wp_auto
    wp_apply (wp_Seconds_ptr _ dur) $$ [took] as %fl took
    · iframe
    try wp_auto
    wp_apply Hhspec
    try wp_auto
    iapply HΦ
    icases Hsy with (⟨%H0, Htw, #HS⟩ | ⟨%H0, Htw⟩)
    · ileft
      isplitr
      · ipureintro; subst H0; rfl
      ihave Hopen : WalFs.walOpenWI (W := W) w dir h.inc $$ [Hoc Hpk Hcf]
      · iapply (walOpenWI_cut (W := W) w dir h.inc).2; iframe
      iframe Hlg Hns He Henc Htw Hlocks Hls Hopen HS
      ipureintro; exact hbx'
    · iright
      isplitr
      · ipureintro; unfold errnoErr; simp; exact H0
      isplitr
      · iapply (_root_.Perennial.errnoErr_fmtErrorOk en (by intro h; exact H0 h))
        iapply syscall.errnoOk_of_isPkgInit; iPkgInit
      unfold walTailW
      icases Htw with ⟨Hf, ⟨%rd, %lo, %lk, Hfd, Hlkt⟩, -⟩
      isplitl [Hoc Hpk Hcf]
      · iapply (walOpenWI_cut (W := W) w dir h.inc).2; iframe
      ihave Hlkt := fdLocksW_locks _ _ $$ Hlkt
      iexists rd, lo, lk; iframe Hf Hfd Hlkt


/-- **The core of `w.sync()` with no I/O error** (`wp_core`'s success arm, always). -/
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.wp_proofCoreCutNE
    (hS0 : ∀ st i, Sio.ino st i) (Mr : WalMarshal)
    (wp_tail : go_etcd_io.etcd.server.v3.storage.wal.WAL.tail.spec (GF := GF) (hG := hG))
    (wp_flush : go_etcd_io.etcd.server.v3.storage.wal.encoder.flush.specPNE (GF := GF) (hG := hG))
    (wp_Fd : os.File.Fd.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : time.Since.spec (GF := GF) (hG := hG))
    (wp_Seconds_ptr : time.Duration.Seconds_ptr.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (R : Roots) (jr : Ino) (r : GoString) (w : Loc) (dir : GoString) (h : WalHS)
    (lg e lt f : Loc) (locks : GoSlice) (lfs : List Loc) (fd : w64) (name : GoString)
    (hrest : h.rest = 0) (hsplit : WalHS.Split Mr h) (hoff : h.o0 + h.out.length ≤ h.sz)
    (hsz : h.sz ≤ 0xffffffff000) (Hen : e ≠ null) (Hlt : lfs.getLast? = some lt)
    (hpend : h.pend = []) :
    {{ WalFs.walAreaOk walCodec Mr R jr r ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"lg" w ↦ lg ∗ zapLoggerOk lg ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"unsafeNoSync" w ↦ false ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"encoder" w ↦ e ∗
        ownEncoder e (wal.fileWi f) (h.crc Mr) h.pend ∗
        walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out TailMetaT ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"locks" w ↦ locks ∗
        locks ↦* lfs ∗ fileutil.lockedFile lt f ∗ encEnv ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        WalFs.walOpenWI (W := W) w dir h.inc }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"sync")) (Val #()))
    {{ (err : GoInterface), RET #err;
        ⌜err = GoInterface.nil⌝ ∗
          structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"lg" w ↦ lg ∗
          structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"unsafeNoSync" w ↦ false ∗
          structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"encoder" w ↦ e ∗
          ownEncoder e (wal.fileWi f) (h.crc Mr) [] ∗
          walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0
            (max h.sz (h.o0 + h.out.length + h.pend.length)) (h.out ++ h.pend) TailMetaS ∗
          structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"locks" w ↦ locks ∗
          locks ↦* lfs ∗ WalFs.walOpenWI (W := W) w dir h.inc ∗ WalFs.walSyncedLb dir h.inc h.H.length ∗
          ⌜max h.sz (h.o0 + h.out.length + h.pend.length) ≤ 0xffffffff000⌝ }} := by
  wp_start as ⟨#Harea, Hlg, #Hzap, Hns, He, Henc, Htw, Hlocks, Hls, #Hltf, #Henv, #Hwpk, Hopen⟩
  imod machineClockLb_min with #Hmclk
  ihave #Hzpk : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  obtain ⟨ls, rfl⟩ := List.getLast?_eq_some_iff.1 Hlt
  wp_auto
  simp only [decide_eq_false Hen]
  wp_auto
  ihave Htw := (show walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out TailMetaT ⊢
      walTailWT (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out h.out by
    unfold walTailWT; rw [Nat.max_eq_left hoff]
    iintro H; iframe H; ipureintro
    exact ⟨rfl, Nat.le_trans hoff (Nat.le_max_left _ _)⟩) $$ Htw
  ihave #Hws := walTailWT_writer (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out
  wp_apply (wp_flush e (wal.fileWi f)
      (walTailWT (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out) (fun _ _ => iprop(False))
      (fun ys => ys.length ≤ h.out.length) h.out h.pend (h.crc Mr)
      (fun _ _ hp hy => Nat.le_trans hp.length_le hy) (by show (h.out ++ h.pend).length ≤ h.out.length; simp [hpend])) $$ [Hws]
      [Henc Htw] as %err ⟨Henc, Hres⟩
  · iexact Hws
  · iframe; iframe #
  icases Hres with (⟨%Herr, Htw⟩ | ⟨%Herr, -, HB⟩)
  rotate_left
  · iexfalso; iexact HB
  subst Herr
  iunfold walTailWT at Htw
  icases Htw with ⟨Htw, -, %hbx⟩
  wp_auto
  ihave #Henv0 := Henv
  iunfold encEnv at Henv0
  icases Henv0 with ⟨#Hproto, #Hbin, #Hsync, #Htime, #Hmet⟩
  iunfold wal.metricsInit at Hmet
  icases Hmet with ⟨⟨%hs, #Hhs, #Hhspec⟩, -, -⟩
  iunfold wal.histSpec at Hhspec
  icases Hhspec with ⟨#Hhspec, -⟩
  wp_apply (wp_Now _) $$ [$Hmclk] as %t -
  wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
  · iframe
  ihave #Hlt0 := Hltf
  iunfold fileutil.lockedFile at Hlt0
  iStructNamed Hlt0
  wp_auto
  ihave Hopen2 := (walOpenWI_cut (W := W) w dir h.inc).1 $$ Hopen
  icases Hopen2 with ⟨Hoc, Hpk, Hcf⟩
  icases walOpenWCI_incLb w dir h.inc $$ Hoc with ⟨Hoc, #Hil⟩
  have hwr := (WalHS.split_rest0 hsplit hrest).2
  ihave Htw := (show walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0
      (max h.sz (h.o0 + (h.out ++ h.pend).length)) (h.out ++ h.pend) TailMetaT ⊢
      walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0
      (max h.sz (h.o0 + h.out.length + h.pend.length)) (h.out ++ h.pend) TailMetaT by
    rw [List.length_append, Nat.add_assoc]) $$ Htw
  wp_apply (fileutil.Fdatasync.wp_proofTailWNE hS0 wp_Fd Mr R jr r f fd name dir h.γ h.ino h.H h.md h.cuts
      h.o0 (max h.sz (h.o0 + h.out.length + h.pend.length)) (h.out ++ h.pend) hwr h.inc) $$ [Htw Hcf]
      as ⟨Hcf, Htw, #HS⟩
  · iframe Hil; iframe; iexact Harea
  have hmb : maxBytes = 0xffffffff000 := rfl
  simp only [List.length_append] at hbx
  have hbx' : max h.sz (h.o0 + h.out.length + h.pend.length) ≤ 0xffffffff000 := by omega
  wp_apply (wp_Since _) $$ [$Hmclk] as %dur -
  try wp_auto
  by_cases Hif : sint.Z (W64 1000000000) < sint.Z dur
  all_goals first | simp only [decide_eq_true Hif] | simp only [decide_eq_false Hif]
  all_goals (wp_pures; try wp_auto)
  · wp_apply wp_Duration as %f1 -
    wp_apply wp_Duration as %f2 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    try wp_auto
    wp_apply wp_Warn lg _ _ $$ []
    · iframe #
    try wp_auto
    wp_apply (wp_Seconds_ptr _ dur) $$ [took] as %fl took
    · iframe
    try wp_auto
    wp_apply Hhspec
    try wp_auto
    iapply HΦ
    isplitr
    · ipureintro; rfl
    ihave Hopen : WalFs.walOpenWI (W := W) w dir h.inc $$ [Hoc Hpk Hcf]
    · iapply (walOpenWI_cut (W := W) w dir h.inc).2; iframe
    iframe Hlg Hns He Henc Htw Hlocks Hls Hopen HS
    ipureintro; exact hbx'
  · try wp_auto
    wp_apply (wp_Seconds_ptr _ dur) $$ [took] as %fl took
    · iframe
    try wp_auto
    wp_apply Hhspec
    try wp_auto
    iapply HΦ
    isplitr
    · ipureintro; rfl
    ihave Hopen : WalFs.walOpenWI (W := W) w dir h.inc $$ [Hoc Hpk Hcf]
    · iapply (walOpenWI_cut (W := W) w dir h.inc).2; iframe
    iframe Hlg Hns He Henc Htw Hlocks Hls Hopen HS
    ipureintro; exact hbx'


/-- **`WAL.sync.specCut`**: `wp_proofCoreCut`/`wp_proofCoreCutNE` over the handle, its tail in the truncate's window
(`TailMetaT`); the size after the flush is the stream's end (`cutSynced`), the window closed (`TailMetaS`
weakened to `TailMeta`). -/
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.wp_proofCut
    (P : WalPbIn GF) (Mr : WalMarshal)
    (wp_tail : go_etcd_io.etcd.server.v3.storage.wal.WAL.tail.spec (GF := GF) (hG := hG))
    (wp_flush : go_etcd_io.etcd.server.v3.storage.wal.encoder.flush.specPNE (GF := GF) (hG := hG))
    (wp_Fd : os.File.Fd.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : time.Since.spec (GF := GF) (hG := hG))
    (wp_Seconds_ptr : time.Duration.Seconds_ptr.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.specCut (Sio := Sio) (W := W) P Mr := by
  intro R jr r w dir h hrest hszw hpend _hsatM
  have hc : cutSynced h =
      { h with out := h.out ++ h.pend, pend := [], sz := max h.sz (h.o0 + h.out.length + h.pend.length) } := by
    unfold cutSynced; rw [hszw, Nat.max_eq_right (by omega)]
  wp_start_folded as ⟨#Harea, Hh⟩
  iunfold walHandleIn at Hh
  icases Hh with ⟨%lg, %df, %sp, %e, %fp, %lt, %f, %mds, %locks, %lfs, %fd, %dfd, %name, %dnm, %j,
    %rc, Hlg, #Hzap, Hdir, Hdf, Hdff, Hmd, #Hmds, Hsp, #Hst, Hdec, Hrc, Hns, #Hmu, Henti, Hsnapi,
    He, %Hen, Henc, Htw, Hdh, Hlocks, Hls, Hcap, %Hlt, Hlks, #Hltf, Hfp, Hpipe, #Henv, #Hcrc, #Hwpk, Hopen, %Hpure⟩
  obtain ⟨hsplit, hfd, hoff, hsz, hidx, hidx1⟩ := Hpure
  by_cases hcov : walCov Sio
  · wp_apply (go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.wp_proofCoreCutNE hcov Mr wp_tail wp_flush wp_Fd
        wp_Now wp_Since wp_Seconds_ptr wp_Duration wp_Warn R jr r w dir h lg e lt f locks lfs fd name hrest
        hsplit hoff hsz Hen Hlt hpend) $$ [Hlg Hns He Henc Htw Hlocks Hls Hopen] as %err Hr
    · iframe; iframe #
    iapply HΦ
    icases Hr with ⟨%H0, Hlg, Hns, He, Henc, Htw, Hlocks, Hls, Hopen, #HS, %hbx⟩
    ileft
    rw [hc]
    iframe HS
    isplitr
    · ipureintro; exact H0
    iunfold walHandleIn
    iexists lg, df, sp, e, fp, lt, f, mds, locks, lfs, fd, dfd, name, dnm, j, rc
    rw [show WalHS.crc Mr { h with out := h.out ++ h.pend, pend := [], sz := max h.sz (h.o0 + h.out.length + h.pend.length) } = WalHS.crc Mr h from rfl]
    ihave Htw := walTailW_mono f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 _ _ TailMetaS TailMeta
      (fun _ _ hm => hm.meta) $$ Htw
    simp only
    iframe Hlg Hzap Hdir Hdf Hdff Hmd Hmds Hsp Hst Hdec Hrc Hns Hmu Henti Hsnapi He Henc Htw Hdh
      Hlocks Hls Hcap Hlks Hltf Hfp Hpipe Henv Hcrc Hwpk Hopen
    ipureintro
    refine ⟨Hen, Hlt, WalHS.split_flush hsplit, hfd, ?_, hbx, hidx, hidx1⟩
    simp only [List.length_append]; omega
  wp_apply (go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.wp_proofCoreCut Mr wp_tail wp_flush wp_Fd wp_Now
      wp_Since wp_Seconds_ptr wp_Duration wp_Warn R jr r w dir h lg e lt f locks lfs fd name hrest
      hsplit hoff hsz Hen Hlt hpend) $$ [Hlg Hns He Henc Htw Hlocks Hls Hopen] as %err Hr
  · iframe; iframe #
  iapply HΦ
  icases Hr with (⟨%H0, Hlg, Hns, He, Henc, Htw, Hlocks, Hls, Hopen, #HS, %hbx⟩ | ⟨%H0, #Hek, Hopen, Htf⟩)
  · ileft
    rw [hc]
    iframe HS
    isplitr
    · ipureintro; exact H0
    iunfold walHandleIn
    iexists lg, df, sp, e, fp, lt, f, mds, locks, lfs, fd, dfd, name, dnm, j, rc
    rw [show WalHS.crc Mr { h with out := h.out ++ h.pend, pend := [], sz := max h.sz (h.o0 + h.out.length + h.pend.length) } = WalHS.crc Mr h from rfl]
    ihave Htw := walTailW_mono f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 _ _ TailMetaS TailMeta
      (fun _ _ hm => hm.meta) $$ Htw
    simp only
    iframe Hlg Hzap Hdir Hdf Hdff Hmd Hmds Hsp Hst Hdec Hrc Hns Hmu Henti Hsnapi He Henc Htw Hdh
      Hlocks Hls Hcap Hlks Hltf Hfp Hpipe Henv Hcrc Hwpk Hopen
    ipureintro
    refine ⟨Hen, Hlt, WalHS.split_flush hsplit, hfd, ?_, hbx, hidx, hidx1⟩
    simp only [List.length_append]; omega
  · iright; ipureintro; exact ⟨H0, hcov⟩

end proof

end EtcdGrove
end Perennial

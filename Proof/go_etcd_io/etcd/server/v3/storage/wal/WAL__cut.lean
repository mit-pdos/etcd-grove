/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/WAL__cut.lean` (W2).
**Proved** (no `sorry`), over the hypothesis `WAL.sync.specCut` (step 2, with W6's `sync`) and the callees'
specs. Every callee's error comes with a witness that the file system can fail (wal-fsfix2: `¬ FsNoErrIno`,
`pipeErrW dir`, or a child path of `dir` not covered or too long), which `Sio`'s premises refute when it
covers every inode (`Fs.fsNoErrOn_of`, with the spec's `DirFits dir` and path coverage); step 1's truncate is `os.File.Truncate.wp_specWalTail` (`TruncWalTail.lean`, `wal-tc10`) over
`os.File.Truncate.specAu`. Steps 7-8: the directory fsync
(`fileutil.Fsync.specDirS`) and `CutFin.lean`'s `walInv_cutSynced` at the next step (`wp_notCrashed_acc`);
`Close`, `LockFile` over `openWALFiles.lean`'s `walOpen_triple` (`os.OpenFile.wp_fileS` of the renamed name),
`Seek`, `w.locks[last]`, `Sum32`, `newFileEncoder`, the log line; the new handle at the new segment
(`walPipeH_next`, `tailCrc_cut`, the out-record from `walCutQ`). The steps (S/wal.go:875-965)
and what each needs:
1. `w.tail().Seek(0, SeekCurrent)`, `Truncate(off)`: the tail's whole `OsMeta`, half of which is
   `walInv`'s (`segRes`): a crash-aware truncate opening `walInv` around the step (W6's tail
   write, `wal-save2`; the stream stops at its end with or without the zeros after it).
2. `w.sync()` (`WAL.sync.spec`): `walSyncedLb |H|`, the layout's synced offset raised.
3. the name: `w.seq()`, `max(w.enti, w.snapi) + 1`, `walName` (`fmt.SprintfWalName`), `filepath.Join`.
4. `w.fp.Open()` (`CutPipe.lean`'s `wp_walPipeH_open`, over `filePipeline.Open.spec`, proved): `pipeQ j n` from the handle's `walPipeH`
   (the claim on `pipeTmp (n + 1)`, `n + 1 < 2^63` from the spec's bound and `n ≤ cuts.length`),
   giving `pipeFile j dir n lf` (`N.tmp` whole, zeros, its claim) and `pipeMain γ (n + 1)`.
5. `w.locks = append(...)`, `newFileEncoder(N.tmp, prevCrc)`, `saveCrc`, `encode(Metadata)`,
   `saveState`, `w.sync()`: **over a tail that is the owned `N.tmp`**, not a crash-tracked segment:
   `walHandleIn`'s tail is the last segment, so `sync`/`saveState` need a second mode (the W2 log's
   "(b) the cut's `N.tmp`, owned wholly"), or the cut's proof inlines them over
   `encoder.encode.specG`/`saveCrc.spec` with the whole-resource bridge `os.File.writerStream`
   and `Fdatasync` (zeros `zrun_synced`).
6. `os.Rename(N.tmp, fpath)` (`os.Rename.specFileSnc` with `CutAu.lean`'s `walCut_osAUnc`, proved; two claims: `pipeTmp n`'s and the WAL
   directory's `WalDirClaim`): the client update opens `walInv` and takes the layout to `cutLay`
   with `alt = some lay` (`crashOkA_cut`, `cutLay_abs`); `N.tmp`'s halves deposited (`segRes`).
7. `fileutil.Fsync(w.dirFile)` (`os.File.Sync.specDirS`: `osCommitLb n`): `walInv` opened after
   the step (`wp_notCrashed_acc`) to drop `alt` and clear the pending-cut flag: `CutSync.lean`'s
   `walInvBody_cutSynced` (proved; takes the claim's ¼, the key, the tail record and `walCutFrag (some dir)`).
8. `newTail.Close()`, `fileutil.LockFile(fpath, O_WRONLY)` (an open of an existing `.wal` file in
   shared mode: `os.OpenFile.wp_fileS`), `Seek(off)`, `w.locks[last] = newTail`,
   `newFileEncoder`, the log line.
The handle after (`walPipeH_next`, `tmpClaim_absent`): `walPipeH fp dir (cuts.length + 1)` from
`pipeMain γ (n + 1)` and the claim the
next `Open` hands back, on `pipeTmp (n + 2) = pipeTmp n` (`pipeTmp_add_two`): the renamed name's,
now absent, which is what the rename leaves.
Also open: `walHandleIn`'s non-tail locks (`walLockH`: an exclusive `LockedFile.File` field) versus
`LockFile`'s persistent `fileutil.lockedFile`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__cut
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__sync
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__saveState
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.encoder__encodeG
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.filePipeline__Open
public import Spec.os.RenameS
public import Spec.os.File__SyncS
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__cutTail
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__tail
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutName
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.LockRange
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleRoom
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutPipe
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas
public import Spec.os.File__Name
public import Spec.path.filepath.Base
public import Spec.path.filepath.Join
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.parseWALName
public import Spec.fmt.SprintfWalName
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__cutPre
public import Spec.go_etcd_io.etcd.pkg.v3.crc.digest__Sum32
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PreSync
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutHdr
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutHdrStream
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutRen
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutAu
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutFin
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TruncWalTail
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.openWALFilesLemmas
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.FsyncS
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.LockFile
public import Spec.os.File__Close
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.String
public import Spec.time.Duration__Seconds
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Since
public import Perennial.GooseLang.NotCrashed
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.MetaZf
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.encoder__flush
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailWriterWNE
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.WAL__syncLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

/-- An offset below ext4's maximum, as a signed word. -/
theorem cut_off_toInt (a b : Nat) (h : a + b ≤ 0xffffffff000) :
    0 ≤ (W64 ((a : Int) + (b : Int))).toInt ∧ (W64 ((a : Int) + (b : Int))).toInt ≤ 0xffffffff000 ∧
      (W64 ((a : Int) + (b : Int))).toInt = a + b := by
  have : (W64 ((a : Int) + (b : Int))).toInt = a + b := by
    word
  omega

/-- **`cut`'s first step** (7de60dd: `w.encoder.flush()` before the tail's offset, so that the truncate
cuts at a frame's end): the pending bytes written, over the tail's writer past its size (`wal.tailWriterW`,
as `sync`'s `wp_core`), or under coverage (`wal.tailWriterWS`, `encoder.flush.specPNE`). *Success*: the
encoder empty, the tail's stream `out ++ pend`, its size raised to cover it, below ext4's maximum. *Error*:
when `Sio` misses an inode; or, when it covers every inode, `EFBIG` past `maxBytes`, the tail full at a
prefix of the pending bytes (unit `wal-stuck`). -/
theorem cut_flush {Sio : IoSet} [FsStepSat (NoIoErr Sio)] (Mr : WalMarshal)
    (wp_flush : go_etcd_io.etcd.server.v3.storage.wal.encoder.flush.specP (GF := GF) (hG := hG))
    (wp_flushNE : go_etcd_io.etcd.server.v3.storage.wal.encoder.flush.specPNE (GF := GF) (hG := hG))
    (R : Roots) (jr : Ino) (r : GoString) (e f : Loc) (fd : w64) (name dir : GoString) (h : WalHS)
    (hrest : h.rest = 0) (hsplit : WalHS.Split Mr h) (hoff : h.o0 + h.out.length ≤ h.sz)
    (hsz : h.sz ≤ 0xffffffff000) :
    {{ WalFs.walAreaOk walCodec Mr R jr r ∗ encEnv ∗ ownEncoder e (wal.fileWi f) (h.crc Mr) h.pend ∗
        walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out TailMetaW }}
      (App (Val (e @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.encoder.ty @!!
        go!"flush")) (Val #()))
    {{ (err : GoInterface), RET #err;
        (⌜err = GoInterface.nil⌝ ∗ ownEncoder e (wal.fileWi f) (h.crc Mr) [] ∗
          walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0
            (max h.sz (h.o0 + (h.out ++ h.pend).length)) (h.out ++ h.pend) TailMetaW ∗
          ⌜h.o0 + (h.out ++ h.pend).length ≤ 0xffffffff000⌝) ∨
        ⌜err ≠ GoInterface.nil ∧ ¬ walCov Sio⌝ ∨
        (⌜err ≠ GoInterface.nil ∧ walCov Sio ∧ maxBytes < h.o0 + h.out.length + h.pend.length⌝ ∗
          ownEncoder e (wal.fileWi f) (h.crc Mr) [] ∗ ∃ ys : List w8, ⌜ys <+: h.pend⌝ ∗
          walTailSk (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 (h.out ++ ys)) }} := by
  wp_start_folded as ⟨#Harea, #Henv, Henc, Htw⟩
  icases ownEncoder_pend_le e (wal.fileWi f) (h.crc Mr) h.pend $$ Henc with ⟨%hpl, Henc⟩
  ihave Htw := (show walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out TailMetaW ⊢
      walTailWS (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out by
    unfold walTailWS; rw [Nat.max_eq_left hoff]
    iintro H; iframe H; ipureintro; exact Nat.le_trans hoff (Nat.le_max_left _ _)) $$ Htw
  have hokW : tailOkW Mr h.H h.md h.cuts h.o0 (h.out ++ h.pend) :=
    ⟨by rw [(WalHS.split_rest0 hsplit hrest).1]; exact List.prefix_refl _,
      by simp only [List.length_append]; omega⟩
  have hmx : (maxBytes : Nat) = 0xffffffff000 := rfl
  by_cases hc : walCov Sio
  · ihave Hws := wal.tailWriterWS hc Mr R jr r f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz hsz $$ Harea
    wp_apply (wp_flushNE e (wal.fileWi f)
        (walTailWS (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz)
        (tailWBS (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0)
        (tailOkW Mr h.H h.md h.cuts h.o0) h.out h.pend (h.crc Mr)
        (fun _ _ hp hy => tailOkW_prefix hp hy) hokW) $$ [Hws]
        [Henc Htw] as %err ⟨Henc, Hres⟩
    · iexact Hws
    · iframe; iframe #
    icases Hres with (⟨%Herr, Htw⟩ | ⟨%Herr, -, HB⟩)
    rotate_left
    · -- `EFBIG`: the tail full
      iunfold tailWBS at HB
      icases HB with ⟨%ys, %hys, HB⟩
      iunfold walTailSk at HB
      icases HB with ⟨HB, %hfull⟩
      iapply HΦ
      iright; iright
      isplitr
      · ipureintro
        refine ⟨Herr, hc, ?_⟩
        have := hys.2
        simp only [List.length_append] at hfull
        omega
      iframe Henc
      iexists ys
      isplitr
      · ipureintro; exact hys.1
      iunfold walTailSk
      iframe HB
      ipureintro; exact hfull
    iunfold walTailWS at Htw
    icases Htw with ⟨Htw, %hbx⟩
    iapply HΦ
    ileft
    iframe Henc Htw
    isplitr
    · ipureintro; exact Herr
    ipureintro; omega
  · ihave Hws := wal.tailWriterW Mr R jr r f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz $$ Harea
    wp_apply (wp_flush e (wal.fileWi f)
        (walTailWS (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz) (tailWB f fd name h.ino)
        (tailOkW Mr h.H h.md h.cuts h.o0) h.out h.pend (h.crc Mr)
        (fun _ _ hp hy => tailOkW_prefix hp hy) hokW) $$ [Hws]
        [Henc Htw] as %err ⟨Henc, Hres⟩
    · iexact Hws
    · iframe; iframe #
    icases Hres with (⟨%Herr, Htw⟩ | ⟨%Herr, -, -⟩)
    · iunfold walTailWS at Htw
      icases Htw with ⟨Htw, %hbx⟩
      iapply HΦ
      ileft
      iframe Henc Htw
      isplitr
      · ipureintro; exact Herr
      ipureintro; omega
    · iapply HΦ
      iright; ileft
      ipureintro; exact ⟨Herr, hc⟩

-- (the proof term's instantiation at the end of the declaration exceeds the default budget)
set_option maxHeartbeats 1000000 in
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.cut.wp_proof
    [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] {Sio : IoSet} [FsStepSat (NoIoErr Sio)]
    [FsStepSat (NoMapLockErr Sio)] (P : WalPbIn GF) (Mr : WalMarshal)
    (wp_tail : go_etcd_io.etcd.server.v3.storage.wal.WAL.tail.spec (GF := GF) (hG := hG))
    (wp_Truncate : os.File.Truncate.specAu (GF := GF) (hG := hG))
    (wp_syncCut : go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.specCut (Sio := Sio) (W := W) P Mr)
    (wp_flush : go_etcd_io.etcd.server.v3.storage.wal.encoder.flush.specP (GF := GF) (hG := hG))
    (wp_flushNE : go_etcd_io.etcd.server.v3.storage.wal.encoder.flush.specPNE (GF := GF) (hG := hG))
    (_wp_saveCrc : go_etcd_io.etcd.server.v3.storage.wal.WAL.saveCrc.specNE (GF := GF) (hG := hG))
    (_wp_encode : go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.specGNE (GF := GF) (hG := hG))
    (_wp_Open : go_etcd_io.etcd.server.v3.storage.wal.filePipeline.Open.spec (GF := GF) (hG := hG))
    (_wp_Rename : os.Rename.specFileSnc (GF := GF) (hG := hG))
    (wp_FsyncDir : go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specDirS (GF := GF) (hG := hG))
    (wp_Close : os.File.Close.spec (GF := GF) (hG := hG))
    (wp_LockFile : go_etcd_io.etcd.client.pkg.v3.fileutil.LockFile.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : time.Since.spec (GF := GF) (hG := hG))
    (wp_Seconds : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Name : os.File.Name.spec (GF := GF) (hG := hG))
    (wp_Base : filepath.Base.spec (GF := GF) (hG := hG))
    (wp_parse : go_etcd_io.etcd.server.v3.storage.wal.parseWALName.spec (GF := GF) (hG := hG))
    (wp_SprintfWal : fmt.SprintfWalName.spec (GF := GF) (hG := hG))
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Sum32 : go_etcd_io.etcd.pkg.v3.crc.digest.Sum32.spec (GF := GF) (hG := hG))
    (wp_newFileEncoder : go_etcd_io.etcd.server.v3.storage.wal.newFileEncoder.spec (GF := GF)
      (hG := hG))
    (wp_WriteAt : os.File.WriteAt.specLong (GF := GF) (hG := hG))
    (wp_Fdatasync : go_etcd_io.etcd.client.pkg.v3.fileutil.Fdatasync.spec (GF := GF) (hG := hG))
    (wp_syncPreL : go_etcd_io.etcd.server.v3.storage.wal.WAL.sync.specPreL (GF := GF) (hG := hG))
    (wp_saveStatePre : go_etcd_io.etcd.server.v3.storage.wal.WAL.saveState.specPre P Mr) :
    go_etcd_io.etcd.server.v3.storage.wal.WAL.cut.spec (Sio := Sio) (W := W) P Mr := by
  intro R jr r w dir h0 hrest0 hst0 hcnt0 hcuts0 hsorted0 hcpos0 hpos0 hmdsz0 hcov
  -- the callees' error witnesses, refuted when `Sio` covers every inode
  have hrefIno : ¬ FsNoErrIno → ¬ walCov Sio := fun hn hc =>
    hn (Fs.fsNoErrOn_of Sio hc (fun _ h => h.elim))
  have hrefChild : ∀ b : GoString, b.length ≤ 255 →
      ¬ (FsNoErrOn (· = child dir b) ∧ PathFits (child dir b)) → ¬ walCov Sio := fun b hb hn hc =>
    hn ⟨Fs.fsNoErrOn_of Sio hc (fun p hp => hp ▸ (hcov hc).2 b), pathFits_of_dirFits (hcov hc).1 hb⟩
  have hrefPipe : pipeErrW dir → ¬ walCov Sio := fun hw hc =>
    hw ⟨(hcov hc).1, Fs.fsNoErrOn_of Sio hc (fun p ⟨b, hp⟩ => hp ▸ (hcov hc).2 b)⟩
  wp_start as ⟨#Harea, Hh, Hdrop⟩
  -- step 0 (7de60dd): `w.drop = nil`, then the encoder's flush (`cut_flush`): the handle at the flushed
  -- state `h`, which has every fact of the spec's `h0`
  iunfold walHandleIn at Hh
  icases Hh with ⟨%lg, %df, %sp, %e, %fp, %lt, %f, %mds, %locks, %lfs, %fd, %dfd, %name, %dnm, %j,
    %rc, Hlg, #Hzap, Hdir, Hdf, Hdff, Hmd, #Hmds, Hsp, #Hst, Hdec, Hrc, Hns, #Hmu, Henti, Hsnapi,
    He, %Hen, Henc, Htw, Hdh, Hlocks, Hls, Hcap, %Hlt, #Hlks, #Hltf, Hfp, Hpipe, #Henv, #Hcrc, #Hwpk, Hopen, %Hpure⟩
  obtain ⟨hsplit0, hfd0, hoff0, hsz0, hidx0, hidx10⟩ := Hpure
  wp_auto
  wp_apply (cut_flush (Sio := Sio) Mr wp_flush wp_flushNE R jr r e f fd name dir h0 hrest0 hsplit0 hoff0 hsz0)
      $$ [Henc Htw] as %ferr Hfr
  · iframe; iframe #
  icases Hfr with (⟨%hferr, Henc, Htw, %hbx⟩ | %hferr | ⟨%hferr, Henc, %ys, %hys, Htw⟩)
  rotate_right
  · -- the flush's `EFBIG` (unit `wal-stuck`): the handle stuck
    rcases ferr with ei | _
    rotate_left
    · exact absurd rfl hferr.1
    wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact hferr
    iframe Hdrop
    iexists (h0.out ++ ys)
    iunfold walHandleSk
    iexists lg, df, sp, e, fp, lt, f, mds, locks, lfs, fd, dfd, name, dnm, j, rc, (h0.crc Mr)
    simp only
    iframe Hlg Hzap Hdir Hdf Hdff Hmd Hmds Hsp Hst Hdec Hrc Hns Hmu Henti Hsnapi He Henc Htw Hdh
      Hlocks Hls Hcap Hlks Hltf Hfp Hpipe Henv Hcrc Hwpk Hopen
    ipureintro
    refine ⟨Hen, Hlt, ?_, hfd0⟩
    unfold WalHS.Stuck
    refine ⟨rfl, ?_⟩
    show h0.out ++ ys <+: (tailStream Mr h0.H h0.md h0.cuts).drop h0.o0
    rw [← (WalHS.split_rest0 hsplit0 hrest0).1]
    exact (List.prefix_append_right_inj h0.out).2 hys
  rotate_left
  · rcases ferr with ei | _
    rotate_left
    · exact absurd rfl hferr.1
    wp_auto
    iapply HΦ
    iright; ileft; ipureintro; exact hferr
  subst hferr
  generalize hh : ({ h0 with out := h0.out ++ h0.pend, pend := ([] : List w8), sz := max h0.sz (h0.o0 + (h0.out ++ h0.pend).length) } : WalHS) = h
  ihave Hh : walHandleIn P Mr w dir h TailMetaW $$ [Hlg Hdir Hdf Hdff Hmd Hsp Hdec Hrc Hns Henti Hsnapi He
      Henc Htw Hdh Hlocks Hls Hcap Hfp Hpipe Hopen]
  · subst hh
    iunfold walHandleIn
    iexists lg, df, sp, e, fp, lt, f, mds, locks, lfs, fd, dfd, name, dnm, j, rc
    rw [show WalHS.crc Mr ({ h0 with out := h0.out ++ h0.pend, pend := ([] : List w8), sz := max h0.sz (h0.o0 + (h0.out ++ h0.pend).length) } : WalHS) = WalHS.crc Mr h0 from rfl]
    simp only [List.append_nil]
    iframe Hlg Hzap Hdir Hdf Hdff Hmd Hmds Hsp Hst Hdec Hrc Hns Hmu Henti Hsnapi He Henc Htw Hdh
      Hlocks Hls Hcap Hlks Hltf Hfp Hpipe Henv Hcrc Hwpk Hopen
    ipureintro
    refine ⟨Hen, Hlt, WalHS.split_flush hsplit0, hfd0, ?_, ?_, hidx0, hidx10⟩
    · simp only [List.length_append] at hbx ⊢; omega
    · simp only [List.length_append] at hbx ⊢; omega
  have hrest : h.rest = 0 := by rw [← hh]; exact hrest0
  have hst : h.st = walLastHS (h.H.map WalOpG.toM) := by rw [← hh]; exact hst0
  have hcnt : h.pc + 2 < 2 ^ 63 := by rw [← hh]; exact hcnt0
  have hcuts : ∀ b ∈ h.cuts, b < h.H.length := by rw [← hh]; exact hcuts0
  have hsorted : h.cuts.Pairwise (· < ·) := by rw [← hh]; exact hsorted0
  have hcpos : walCutPos (h.H.map WalOpG.toM) h.H.length := by rw [← hh]; exact hcpos0
  have hpos : 0 < h.H.length := by rw [← hh]; exact hpos0
  have hmdsz : h.md.length + (Mr.encState h.st).length < 2 ^ 42 := by rw [← hh]; exact hmdsz0
  have hroom : walCov Sio → h.o0 + h.out.length + h.pend.length ≤ maxBytes := by
    rw [← hh]; intro _; have hmx : (maxBytes : Nat) = 0xffffffff000 := rfl
    simp only [List.length_append, List.length_nil] at hbx ⊢; omega
  -- (W1-I/W1-K, merged onto R3-38's flush reduction) nothing pending: `specCut`'s premise and the
  -- truncate's `o0 + |out| = |tailStream|`
  have hpend : h.pend = [] := by rw [← hh]
  have eH : h0.H = h.H := by rw [← hh]
  have emd : h0.md = h.md := by rw [← hh]
  have ecuts : h0.cuts = h.cuts := by rw [← hh]
  have est : h0.st = h.st := by rw [← hh]
  have eenti : h0.enti = h.enti := by rw [← hh]
  have esnapi : h0.snapi = h.snapi := by rw [← hh]
  have epc : h0.pc = h.pc := by rw [← hh]
  have einc : h0.inc = h.inc := by rw [← hh]
  rw [eH, emd, ecuts, est, eenti, esnapi, epc, einc]
  clear eH emd ecuts est eenti esnapi epc einc hrest0 hst0 hcnt0 hcuts0 hsorted0 hcpos0 hpos0 hmdsz0
    hsplit0 hoff0 hsz0 hidx0 hidx10 hbx
  iunfold walHandleIn at Hh
  icases Hh with ⟨%lg, %df, %sp, %e, %fp, %lt, %f, %mds, %locks, %lfs, %fd, %dfd, %name, %dnm, %j,
    %rc, Hlg, #Hzap, Hdir, Hdf, Hdff, Hmd, #Hmds, Hsp, #Hst, Hdec, Hrc, Hns, #Hmu, Henti, Hsnapi,
    He, %Hen, Henc, Htw, Hdh, Hlocks, Hls, Hcap, %Hlt, #Hlks, #Hltf, Hfp, Hpipe, #Henv, #Hcrc, #Hwpk, Hopen, %Hpure⟩
  obtain ⟨hsplit, hfd, hoff, hsz, hidx, hidx1⟩ := Hpure
  obtain ⟨ls, rfl⟩ := List.getLast?_eq_some_iff.1 Hlt
  rw [List.dropLast_concat]
  wp_auto
  -- step 1: the tail's offset, its truncate
  wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
  · iframe
  ihave #Hlt0 := Hltf
  iunfold fileutil.lockedFile at Hlt0
  iStructNamed Hlt0
  wp_method_call
  wp_call
  (try wp_auto)
  iunfold walTailW at Htw
  icases Htw with ⟨Hf, Hfdo, Hoff, Htk, %m, %bs, Hm, Hbs, %hmb, Hv⟩
  obtain ⟨ho1, ho2, ho3⟩ := cut_off_toInt h.o0 h.out.length (by omega)
  wp_apply (os.File.Seek.wp_cur f fd name (DFrac.own 1) _ hfd ho1 ho2) $$ [$Hf $Hoff] as ⟨Hf, Hoff⟩
  (try wp_auto)
  wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
  · iframe
  wp_method_call
  wp_call
  (try wp_auto)
  wp_apply (os.File.Truncate.wp_specWalTail (W := W) Mr wp_Truncate R jr r f fd name dir h.γ h.ino h.H h.md
    h.cuts h.o0 h.sz h.out hoff
    (by have := (WalHS.split_rest0 hsplit hrest).2; rw [hpend, List.append_nil] at this; exact this))
    $$ [Hf Hfdo Hoff Htk Hm Hbs Hv] as %terr Htr
  · iframe Harea
    iunfold walTailW
    iframe Hf Hfdo Hoff Htk
    iexists m, bs
    iframe Hm Hbs Hv
    ipureintro; exact hmb
  icases Htr with (⟨%he, Htw⟩ | ⟨%he, %hw⟩)
  rotate_left
  · rcases terr with ei | _
    rotate_left
    · exact absurd rfl he
    wp_auto
    iapply HΦ
    iright; ileft; ipureintro
    refine ⟨he, fun hc => ?_⟩
    rcases hw with hw | hw
    · exact hrefIno hw hc
    · have := hroom hc; omega
  subst he
  wp_auto
  -- step 2: sync
  wp_apply (wp_syncCut R jr r w dir { h with sz := h.o0 + h.out.length } hrest rfl hpend)
    $$ [Hlg Hdir Hdf Hdff Hmd Hsp Hdec Hrc Hns Henti Hsnapi He Henc Htw Hdh Hlocks Hls Hcap Hlks Hfp
      Hpipe Hopen] as %serr Hsy
  · iframe Harea
    iunfold walHandleIn
    iexists lg, df, sp, e, fp, lt, f, mds, locks, ls ++ [lt], fd, dfd, name, dnm, j, rc
    rw [show WalHS.crc Mr { h with sz := h.o0 + h.out.length } = WalHS.crc Mr h from rfl]
    simp only
    rw [List.dropLast_concat]
    iframe Hlg Hzap Hdir Hdf Hdff Hmd Hmds Hsp Hst Hdec Hrc Hns Hmu Henti Hsnapi He Henc Htw Hdh
      Hlocks Hls Hcap Hlks Hltf Hfp Hpipe Henv Hcrc Hwpk Hopen
    ipureintro
    exact ⟨Hen, by simp, hsplit, hfd, Nat.le_refl _, by omega, hidx, hidx1⟩
  icases Hsy with (⟨%he, Hh, #Hsyn⟩ | %he)
  rotate_left
  · rcases serr with ei | _
    rotate_left
    · exact absurd rfl he.1
    wp_auto
    iapply HΦ
    iright; ileft; ipureintro; exact he
  subst he
  wp_auto
  -- the synced handle, a variable
  have hh1e : (cutSynced { h with sz := h.o0 + h.out.length }).H = h.H ∧
      (cutSynced { h with sz := h.o0 + h.out.length }).md = h.md ∧
      (cutSynced { h with sz := h.o0 + h.out.length }).cuts = h.cuts ∧
      (cutSynced { h with sz := h.o0 + h.out.length }).rest = h.rest ∧
      (cutSynced { h with sz := h.o0 + h.out.length }).st = h.st ∧
      (cutSynced { h with sz := h.o0 + h.out.length }).enti = h.enti ∧
      (cutSynced { h with sz := h.o0 + h.out.length }).snapi = h.snapi ∧
      (cutSynced { h with sz := h.o0 + h.out.length }).pc = h.pc ∧
      (cutSynced { h with sz := h.o0 + h.out.length }).inc = h.inc ∧
      (cutSynced { h with sz := h.o0 + h.out.length }).pend = [] ∧
      (cutSynced { h with sz := h.o0 + h.out.length }).stNil = h.stNil ∧
      (cutSynced { h with sz := h.o0 + h.out.length }).qp = h.qp ∧
      (cutSynced { h with sz := h.o0 + h.out.length }).sz =
        (cutSynced { h with sz := h.o0 + h.out.length }).o0 +
          (cutSynced { h with sz := h.o0 + h.out.length }).out.length :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [cutSynced]; omega⟩
  generalize cutSynced { h with sz := h.o0 + h.out.length } = h1 at hh1e ⊢
  obtain ⟨h1H, h1md, h1cuts, h1rest, h1st, h1enti, h1snapi, h1pc, h1inc, h1pend, h1stNil, h1qp, h1sz⟩ := hh1e
  -- step 3: the name
  iunfold walHandleIn at Hh
  icases Hh with ⟨%lg, %df, %sp, %e, %fp, %lt, %f, %mds, %locks, %lfs, %fd, %dfd, %name, %dnm, %j,
    %rc, Hlg, #Hzap, Hdir, Hdf, Hdff, Hmd, #Hmds, Hsp, #Hst, Hdec, Hrc, Hns, #Hmu, Henti, Hsnapi,
    He, %Hen, Henc, Htw, Hdh, Hlocks, Hls, Hcap, %Hlt, #Hlks, #Hltf, Hfp, Hpipe, #Henv, #Hcrc, #Hwpk, Hopen, %Hpure⟩
  obtain ⟨hsplit, hfd, hoff, hsz, hidx, hidx1⟩ := Hpure
  obtain ⟨ls, rfl⟩ := List.getLast?_eq_some_iff.1 Hlt
  try rw [h1H]
  try rw [h1md]
  try rw [h1cuts]
  try rw [h1st]
  try rw [h1enti]
  try rw [h1snapi]
  try rw [h1pc]
  try rw [h1pend]
  try rw [h1stNil]
  try rw [h1qp]
  iunfold walDirH at Hdh
  icases Hdh with ⟨%Rd, %qd, %X, %hj, %nm0, %ph, #Hdk, Hcl, Hpd, #Hsid, #HRdW, Hperm, Hdfd, #Hnamed, Hout, Htf, Hnf, %hdh⟩
  obtain ⟨hnm0w, hnm0c, ⟨pd, hname⟩, htmps, hXw, ⟨sq, ix, hnm0, hsq0⟩, hlargest⟩ := hdh
  have hsq : sq + 1 < 2 ^ 64 := by omega
  iunfold walPipeH at Hpipe
  icases Hpipe with ⟨%γp, %Rp, %dqp, %szp, %np, #Hisfp, Hmain, Hpc, %hnp, %hfpn, %hRpW⟩
  ihave #Hisfp' := Hisfp
  iunfold isFilePipe at Hisfp'
  icases Hisfp' with ⟨%plg, -, -, -, -, -, -, -, -, -, -, #Hos, -, -, #Hpkg, %hszp⟩
  ihave %hclean := osPathS_cleanAbs Rd dir (DFrac.own qd) j $$ Hpd
  wp_auto
  wp_join iprop(∃ nx : w64, next_ptr ↦ nx ∗ w_ptr ↦ w ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"snapi" w ↦ h.snapi ∗
      ⌜uint.nat nx = max (uint.nat h.enti) (uint.nat h.snapi)⌝)
    with [next w Hsnapi] as ⟨%nx, next, w, Hsnapi, %hnx⟩
  · iexists _; iframe; ipureintro; word
  · iexists _; iframe; ipureintro; word
  -- `w.seq()`, inline
  wp_method_call
  wp_call
  (try wp_auto)
  wp_apply (wp_tail w locks ls lt (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
  · iframe
  iclear Hlt0 File
  ihave #Hlt1 := Hltf
  iunfold fileutil.lockedFile at Hlt1
  ihave %hltn := typedPointsto_not_null lt _ _ $$ Hlt1
  iStructNamed Hlt1
  simp only [decide_eq_false hltn]
  (try wp_auto)
  iunfold walTailW at Htw
  icases Htw with ⟨Hf, Hfdo, Hoff, Htk, %m, %bs, Hm, Hbs, %hmb, Hv⟩
  wp_method_call
  wp_call
  (try wp_auto)
  wp_apply wp_Name f fd _ _ $$ [$Hf] as Hf
  (try wp_auto)
  wp_apply wp_Base as %bn %hbn
  rw [hname, hnm0, baseModel_child_walFileName] at hbn
  subst hbn
  (try wp_auto)
  obtain ⟨hsuf, hscan⟩ := scanWalName_walFileName sq ix
  wp_apply wp_parse as %sq' %ix' %perr %hpe
  obtain ⟨rfl, rfl, rfl⟩ := hpe.1 _ _ hsuf hscan
  (try wp_auto)
  -- `walName(seq + 1, next + 1)`
  wp_func_call
  wp_call
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface)
    [interface.mkOk go.uint64 #(W64 sq + W64 1), interface.mkOk go.uint64 #(nx + W64 1)]
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  (try wp_auto)
  wp_apply wp_SprintfWal _ _ _ _ $$ [$Hasl] as %bt ⟨-, %hbt⟩
  have hmx : max (uint.nat h.enti) (uint.nat h.snapi) + 1 < 2 ^ 64 := by
    rw [← h1enti, ← h1snapi]; exact hidx1
  rw [cutName_str sq _ nx hsq hmx hnx] at hbt
  subst hbt
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoString)
    [dir, walFileName (sq + 1) (max (uint.nat h.enti) (uint.nat h.snapi) + 1)]
  isplitr
  · ipureintro; rfl
  iintro %jsl ⟨Hjsl, -⟩
  (try wp_auto)
  wp_apply wp_Join _ _ _ (by simp [walFileName_length, _root_.Perennial.strings.joinMax]; omega) $$ [$Hjsl] as %fpath ⟨%hfpath, -⟩
  rw [join_child hclean (walFileName_nameOk _ _)] at hfpath
  subst hfpath
  (try wp_auto)
  -- step 4: `w.fp.Open()`
  ihave Hpipe : walPipeH fp dir j h.pc (fun _ dq => True ∧ dq = DFrac.own h.qp) $$ [Hmain Hpc]
  · iunfold walPipeH
    iexists γp, Rp, dqp, szp, np
    iframe Hmain Hpc Hisfp
    isplitr
    · ipureintro; exact hnp
    · ipureintro; exact ⟨hfpn, hRpW⟩
  wp_apply (wp_walPipeH_open _wp_Open fp dir j h.pc hcnt) $$ [$Hpipe] as %ntl %oerr Hop
  icases Hop with (⟨%he, %γp, %Rp, %dqp, %szp, %np, #Hisfp, Hmain, Hpf, %hnp⟩ | ⟨%he, %hw⟩)
  rotate_left
  · rcases oerr with ei | _
    rotate_left
    · exact absurd rfl he
    (try wp_auto)
    iapply HΦ
    iright; ileft; ipureintro; exact ⟨he, hrefPipe hw⟩
  subst he
  (try wp_auto)
  -- step 5: the headers, on the owned `N.tmp`
  iunfold pipeFile at Hpf
  icases Hpf with ⟨%f2, %fd2, %i2, %m2, %ht, %lo2, %lk2, #Hlf2, Hf2, Hoff2, Hfd2, Hlks2, Hm2, Hz2, Hn2, %hpf⟩
  obtain ⟨hfd2, hmaps2, hcur2, hcut2, hlo2, hsz8, hszmax, hzp2⟩ := hpf
  wp_apply wp_slice_literal (V := Loc) [ntl]
  isplitr
  · ipureintro; rfl
  iintro %l1 ⟨Hl1, -⟩
  wp_apply wp_slice_append $$ [$Hls $Hcap $Hl1] as %locks' ⟨Hls, Hcap, -⟩
  (try wp_auto)
  -- `prevCrc`: the encoder's CRC
  iunfold ownEncoder at Henc
  icases Henc with ⟨%pw0, %hc0, %b0, %u0, %bs0, %us0, #Hmu0, Hbw0, Hpw0, Hcf0, Hdc0, Hb0, Hbs0, %hb0,
    Hu0, Hus0, %hus0⟩
  iunfold ownDecCrc at Hdc0
  icases Hdc0 with ⟨%l0, %tab0, %hl0, Hl0, #Htab0⟩
  subst hl0
  (try wp_auto)
  wp_apply (wp_Sum32 l0 _ tab0 (DFrac.own 1)) $$ [Hl0] as Hl0
  · iexact Hl0
  (try wp_auto)
  -- `w.tail().File`, `newFileEncoder`
  rw [show ls ++ [lt] ++ [ntl] = (ls ++ [lt]) ++ [ntl] by simp]
  wp_apply (wp_tail w locks' (ls ++ [lt]) ntl (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls]
    as ⟨Hlocks, Hls⟩
  · iframe
  ihave #Hlf2' := Hlf2
  iunfold fileutil.lockedFile at Hlf2'
  iStructNamed Hlf2'
  (try wp_auto)
  ihave #Hioi : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.ioutil $$ []
  · iPkgInit
  wp_apply (wp_newFileEncoder f2 fd2 _ _ (W64 0) _ hfd2 (by decide) (by decide))
    $$ [Hf2 Hoff2] as %e2 ⟨Henc2, Hf2, Hoff2, %he2⟩
  · iframe; iframe #
  (try wp_auto)
  -- the headers' stream over `N.tmp`, from offset 0 (its zeros), bounded by the headers' length
  have hcrc0 : WalHS.crc Mr h1 = tailCrc Mr h.H h.md h.cuts := by
    rw [WalHS.crc_done Mr h1 (by rw [h1rest, hrest]), h1H, h1md, h1cuts]
  have hsorted' : h.cuts.Pairwise (· ≤ ·) := hsorted.imp Nat.le_of_lt
  have hle' : ∀ b ∈ h.cuts, b ≤ h.H.length := fun b hb => Nat.le_of_lt (hcuts b hb)
  have hTS : tailStream Mr h.H h.md (h.cuts ++ [h.H.length]) =
      recFrames walCodec (chainRecs walCodec (tailCrc Mr h.H h.md h.cuts)
        (cutHdrDs Mr h.md (walLastHS (h.H.map WalOpG.toM)))) := by
    rw [tailStream_recs, tailRecs_cut Mr h.H h.md h.cuts hsorted' hle']
  have hL : (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length ≤ 0xffffffff000 := by
    rw [hTS]; exact cutHdrs_fit Mr h.md _ _ (by rw [← hst]; exact hmdsz)
  have hL43 : (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length ≤ 2 ^ 43 := by
    rw [hTS]; exact cutHdrs_room Mr h.md _ _ (by rw [← hst]; exact hmdsz)
  icases (osZerosA_unfold i2 0 m2.size (DFrac.own 1)).1 $$ Hz2 with ⟨%zs2, %hzs2, Hz2⟩
  ihave HW0 := os.fileW_start f2 fd2 (child dir (pipeTmp np)) (DFrac.own 1) (DFrac.own 1)
    (⟨i2, false, true, lo2, lk2⟩ : OsFd) m2 0 (zs2.map (fun c => ((0 : w8), c)))
    hlo2 (Nat.zero_le _) (by simp [hzs2]) $$ [Hf2 Hfd2 Hoff2 Hm2 Hz2]
  · iframe
  ihave #HwsP := os.File.writerStreamINE wp_WriteAt f2 fd2 (child dir (pipeTmp np)) (DFrac.own 1)
    (DFrac.own 1) (⟨i2, false, true, lo2, lk2⟩ : OsFd) m2
    (zs2.map (fun c => ((0 : w8), c))) (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length
    hfd2 rfl hmaps2 (by omega) (by unfold maxBytes; omega) $$ Hos
  ihave HW0' : os.fileWI f2 fd2 (child dir (pipeTmp np)) (DFrac.own 1) (DFrac.own 1)
    (⟨i2, false, true, lo2, lk2⟩ : OsFd) m2 (zs2.map (fun c => ((0 : w8), c))) []
    $$ [HW0]
  · iunfold os.fileWI; iframe; iframe #
  -- the headers' frames, record by record
  have hFr := cutHdrRecs_frames Mr h.md (walLastHS (h.H.map WalOpG.toM)) (WalHS.crc Mr h1)
  rw [← hcrc0] at hTS
  rw [← hTS] at hFr
  generalize hc0 : WalHS.crc Mr h1 = c0 at hFr hTS hL ⊢
  -- `saveCrc(prevCrc)`
  wp_apply (_wp_saveCrc w e2 (wal.fileWi f2) _ _ (fun ys => ys.length ≤
      (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length) [] [] c0 c0
      (fun xs ys hp hy => Nat.le_trans hp.length_le hy) (by rw [hFr]; simp))
    $$ [HwsP] [He Henc2 HW0'] as %serr1 ⟨%pend1, He, Henc2, Hr1⟩
  · iexact HwsP
  · iframe; iframe #
  icases Hr1 with (⟨%ys1, ⟨%he1, %hys1⟩, HW1⟩ | ⟨%a1, %b1, ⟨%he1, -, -⟩, -, %hw1⟩)
  rotate_left
  · rcases serr1 with ei | _
    rotate_left
    · exact absurd rfl he1
    (try wp_auto)
    iapply HΦ
    iright; ileft; ipureintro; exact ⟨he1, hrefIno hw1⟩
  subst he1
  (try wp_auto)
  -- `encode(&Record{Type: MetadataType, Data: w.metadata})`
  unfold go_etcd_io.etcd.server.v3.storage.wal.MetadataType
  (try wp_auto)
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ «$v0» with #Ht1
  have hmdr : recSize (recOf ⟨metadataType, hash.crc32.crc32c (hash.crc32.crc32c c0 []) h.md, h.md⟩)
      < 2 ^ 47 := recSize_hdr _ _ _ (by decide) (by omega)
  wp_apply (_wp_encode e2 (wal.fileWi f2) _ _ (fun ys => ys.length ≤
      (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length) ([] ++ ys1) pend1
      (hash.crc32.crc32c c0 []) «$a0_ptr» metadataType h.md hmdr
      (fun xs ys hp hy => Nat.le_trans hp.length_le hy) (by
        have h1 := congrArg List.length hys1
        rw [hFr]; simp only [List.length_append, List.length_nil] at h1 ⊢; split <;> omega))
    $$ [HwsP] [Henc2 HW1 «$a0»] as %serr2 ⟨%pend2, Henc2, -, Hr2⟩
  · iexact HwsP
  · iframe Henv Henc2 HW1
    iunfold encRecIn
    iexists _
    iframe «$a0»
    have hd : (recOf ⟨metadataType, 0#32, h.md⟩).data = some h.md := by
      simp [recOf, metadataType, crcType]
    rw [hd]
    have hmt : metadataType = W64 1 := rfl
    rw [hmt]
    isplitl
    · iexact Ht1
    isplitr
    · iexact Hmds
    · ipureintro; trivial
  icases Hr2 with (⟨%ys2, ⟨%he2', %hys2⟩, HW2⟩ | ⟨%a2, %b2, ⟨%he2', -, -⟩, -, %hw2⟩)
  rotate_left
  · rcases serr2 with ei | _
    rotate_left
    · exact absurd rfl he2'
    (try wp_auto)
    iapply HΦ
    iright; ileft; ipureintro; exact ⟨he2', hrefIno hw2⟩
  subst he2'
  (try wp_auto)
  -- `saveState(w.state)`
  rw [← hst] at hFr
  have hlen12 := congrArg List.length hys1
  have hlen2 := congrArg List.length hys2
  simp only [List.length_append, List.length_nil] at hlen12 hlen2
  wp_apply (wp_saveStatePre w e2 sp sp h.st (wal.fileWi f2) _ _ (fun ys => ys.length ≤
      (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length) ([] ++ ys1 ++ ys2) pend2
      (hash.crc32.crc32c (hash.crc32.crc32c c0 []) h.md)
      (fun xs ys hp hy => Nat.le_trans hp.length_le hy) (fun hne => by
        refine ⟨?_, recSize_hdr _ _ _ (by decide) (by omega)⟩
        rw [hFr, if_neg hne]; simp only [stateFrame, List.length_append, List.length_nil]; omega))
    $$ [HwsP] [Hsp He Henc2 HW2] as %serr3 ⟨He, Hr3⟩
  · iexact HwsP
  · ihave #HstIn : P.hsIn sp h.st $$ [Hst]
    · iunfold walStIn at Hst; icases Hst with ⟨#H, -, -⟩; iexact H
    iframe Henv Hsp He Henc2 HW2 HstIn
  ihave Hu : (⌜serr3 = GoInterface.nil⌝ ∗ ∃ (pend3 ys3 : List w8),
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"state" w ↦ sp ∗
      ownEncoder e2 (wal.fileWi f2) (crcAfter walCodec c0 (cutHdrDs Mr h.md h.st)) pend3 ∗
      os.fileWI f2 fd2 (child dir (pipeTmp np)) (DFrac.own 1) (DFrac.own 1)
        (⟨i2, false, true, lo2, lk2⟩ : OsFd) m2 (zs2.map (fun c => ((0 : w8), c)))
        ([] ++ ys1 ++ ys2 ++ ys3) ∗
      ⌜ys3 ++ pend3 = pend2 ++ (if hsEmptyP h.st then [] else stateFrame Mr
        (hash.crc32.crc32c (hash.crc32.crc32c c0 []) h.md) h.st)⌝) ∨
      ⌜serr3 ≠ GoInterface.nil ∧ ¬ FsNoErrIno⌝
    $$ [Hr3]
  · icases Hr3 with (⟨%hE, Hspf, Henc2, HW3⟩ | ⟨%hNE, Hspf, %pend3, Henc2,
      (⟨%ys3, ⟨%he3, %hys3⟩, HW3⟩ | ⟨%a3, %b3, ⟨%he3, -, -⟩, -, %hw3⟩)⟩)
    · ileft
      isplitr
      · ipureintro; exact hE.1
      iexists pend2, []
      rw [crcAfter_cutHdrs, if_pos hE.2, List.append_nil]
      iframe
      ipureintro; rw [if_pos hE.2]; simp
    · ileft
      isplitr
      · ipureintro; exact he3
      iexists pend3, ys3
      rw [crcAfter_cutHdrs, if_neg hNE]
      iframe
      ipureintro; rw [if_neg hNE]; exact hys3
    · iright; ipureintro; exact ⟨he3, hw3⟩
  icases Hu with (⟨%he3, %pend3, %ys3, Hspf, Henc2, HW3, %hys3⟩ | ⟨%he3, %hw3⟩)
  rotate_left
  · rcases serr3 with ei | _
    rotate_left
    · exact absurd rfl he3
    (try wp_auto)
    iapply HΦ
    iright; ileft; ipureintro; exact ⟨he3, hrefIno hw3⟩
  subst he3
  (try wp_auto)
  -- `w.sync()`: the headers flushed and `N.tmp` fdatasynced
  have hlen3 := congrArg List.length hys3
  simp only [List.length_append] at hlen3
  have hall : ([] ++ ys1 ++ ys2 ++ ys3 ++ pend3) = tailStream Mr h.H h.md (h.cuts ++ [h.H.length]) := by
    calc [] ++ ys1 ++ ys2 ++ ys3 ++ pend3 = ys1 ++ (ys2 ++ (ys3 ++ pend3)) := by simp
      _ = (ys1 ++ (ys2 ++ pend2)) ++ (if hsEmptyP h.st then [] else stateFrame Mr
          (hash.crc32.crc32c (hash.crc32.crc32c c0 []) h.md) h.st) := by rw [hys3]; simp
      _ = ((ys1 ++ pend1) ++ WalEnc.frame (walRecEnc ⟨metadataType,
            hash.crc32.crc32c (hash.crc32.crc32c c0 []) h.md, h.md⟩)) ++
          (if hsEmptyP h.st then [] else stateFrame Mr
            (hash.crc32.crc32c (hash.crc32.crc32c c0 []) h.md) h.st) := by rw [hys2]; simp
      _ = tailStream Mr h.H h.md (h.cuts ++ [h.H.length]) := by
          rw [hys1, hFr]; split <;> simp [stateFrame]
  ihave #Hmds2 := Hmds
  iunfold recBytes at Hmds2
  icases Hmds2 with ⟨%hmdsn, #Hmdsb⟩
  ihave #Hzpk : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  have hlenL : ([] ++ ys1 ++ ys2 ++ ys3).length + pend3.length ≤
      (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length := by
    have := congrArg List.length hall; simp only [List.length_append] at this ⊢; omega
  have hsyncOk := os.fileWI_preSyncOk wp_Fdatasync f2 fd2 (child dir (pipeTmp np)) (DFrac.own 1)
    (DFrac.own 1) (⟨i2, false, true, lo2, lk2⟩ : OsFd) m2
    (zs2.map (fun c => ((0 : w8), c)))
  wp_apply (wp_syncPreL w lg dir mds h.md e2 (ls ++ [lt]) ntl f2 h.snapi h.enti _ _ _
      (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length ([] ++ ys1 ++ ys2 ++ ys3) pend3 _
      hlenL hsyncOk)
    $$ [HwsP] [Hlg Hdir Hmd Hns Henti Hsnapi He Hlocks Hls Hcap Henc2 HW3] as %serr4 ⟨Hpre, Henc2, Hr4⟩
  · iexact HwsP
  · iframe Henv Hzpk Henc2 HW3
    iunfold walPreInL
    iexists locks'
    iframe
    iframe #
    ipureintro; exact he2
  icases Hr4 with (⟨%he4, HS⟩ | ⟨%he4, (⟨-, %hw4⟩ | ⟨%hw4, -⟩)⟩)
  rotate_left
  · rcases serr4 with ei | _
    rotate_left
    · exact absurd rfl he4
    (try wp_auto)
    iapply HΦ
    iright; ileft; ipureintro; exact ⟨he4, hrefIno hw4⟩
  · rcases serr4 with ei | _
    rotate_left
    · exact absurd rfl he4
    (try wp_auto)
    iapply HΦ
    iright; ileft; ipureintro; exact ⟨he4, hrefIno hw4⟩
  subst he4
  rw [hall]
  iunfold walPreInL at Hpre
  icases Hpre with ⟨%locks'', Hlg, -, Hdir, Hmd, -, Hns, -, Henti, Hsnapi, He, -, Hlocks, Hls,
    Hcap, -⟩
  iclear Hbw0 Hpw0 Hcf0 Hb0 Hbs0 Hu0 Hus0 Hl0 HwsP
  (try wp_auto)
  -- the new segment's offset: the headers' end
  wp_apply (wp_tail w locks'' (ls ++ [lt]) ntl (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls]
    as ⟨Hlocks, Hls⟩
  · iframe
  (try wp_auto)
  wp_method_call
  wp_call
  (try wp_auto)
  iunfold os.fileS at HS
  icases HS with ⟨%mS, %ysS, %hokS, Hf2, Hfd2, Hoff2, HmS, HbS, -⟩
  obtain ⟨hoS1, hoS2, hoS3⟩ := cut_off_toInt 0 (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length
    (by omega)
  rw [show (((0 + (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length : Nat) : Int)) =
    ((0 : Nat) : Int) + (((tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length : Nat) : Int)
    by omega]
  wp_apply (os.File.Seek.wp_cur f2 fd2 _ (DFrac.own 1) _ hfd2 hoS1 hoS2) $$ [$Hf2 $Hoff2]
    as ⟨Hf2, Hoff2⟩
  (try wp_auto)
  -- step 6: `os.Rename(newTail.Name(), fpath)`
  wp_method_call
  wp_call
  (try wp_auto)
  -- the old tail's zeros known from its size on (`MetaOk.zf`): it joins the segments before the last
  iapply Fs.wp_osMeta_zfGe _ _ rfl h1.ino _ m $$ Hm
  iintro %hm0z Hm
  wp_apply wp_Name f2 fd2 _ _ $$ [$Hf2] as Hf2
  (try wp_auto)
  -- the new segment
  have hz0 : ∀ x ∈ zs2.map (fun c => ((0 : w8), c)), x.1 = 0 := by
    intro x hx; obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; rfl
  obtain ⟨hbsS, hLle⟩ := streamOk_vals hokS hz0
  have hcutS : mS.cut = none := by rw [metaChain_cut hokS.2.1]; exact hcut2
  have hszS : mS.size = max m2.size (0 + (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length) :=
    metaChain_size hokS.2.1 (Nat.zero_le _)
  have hysS : ysS.length = mS.size := by have := hokS.2.2.2.2.2.2.1; omega
  generalize hg : (⟨walFileName (sq + 1) (max (uint.nat h.enti) (uint.nat h.snapi) + 1), i2, mS.synced,
    ysS.map (fun x => durB x.1)⟩ : SegG) = g
  have hgbsL : g.bs.length = ysS.length := by rw [← hg]; simp
  have hgbs : g.bs = (tailStream Mr h.H h.md (h.cuts ++ [h.H.length]) ++ List.replicate
      (g.bs.length - (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length) 0).map durB ∧
      (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length ≤ g.bs.length := by
    rw [hgbsL]; rw [← hg]; exact ⟨hbsS, hLle⟩
  have hgmeta : g.om.size = g.bs.length ∧ g.om.cut = none ∧ g.om.lo = g.bs.length ∧
      g.om.hi = g.bs.length := by
    rw [hgbsL, hysS, ← hg]; simp [OsMeta.synced, hcutS]
  have hL8 := recFrames_mod8 walCodec (tailRecs Mr h.H h.md (h.cuts ++ [h.H.length]))
  rw [← tailStream_recs] at hL8
  have hgz : g.bs.length - (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length = 0 ∨
      8 ≤ g.bs.length - (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length := by
    rw [hgbsL, hysS, hszS]; exact cutHdrZeros _ _ hsz8 hL8
  have hLpos : 8 ≤ (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length := by
    rw [hFr]; simp only [List.length_append, WalEnc.frame_length]; omega
  have hgne : g.bs ≠ [] := by
    intro h0; have h2 := hgbs.2; rw [h0, List.length_nil] at h2; omega
  have hfitH : RecsFit walCodec (chainRecs walCodec (tailCrc Mr h.H h.md h.cuts)
      (cutHdrDs Mr h.md (walLastHS (h.H.map WalOpG.toM)))) := by
    apply recsFit_of_frames
    rw [← tailRecs_cut Mr h.H h.md h.cuts hsorted' hle', ← tailStream_recs]; omega
  -- the old tail
  rw [h1H, h1enti, h1snapi] at hidx
  have hbs0 : bs.length = (tailStream Mr h.H h.md h.cuts).length ∧ bs.length = m.size := by
    have := tailStream_len_split Mr h1 hsplit (by rw [h1rest, hrest]) h1pend
    rw [h1H, h1md, h1cuts] at this
    refine ⟨?_, hmb.2.1.1⟩
    rw [this, hmb.2.1.1, hmb.1, h1sz]
  have hm0x : m.lo = m.size ∧ m.hi = m.size := ⟨hmb.2.1.2.2.2.1, hmb.2.1.2.2.2.2.1⟩
  -- the name
  have hlt : go.GoStringLt nm0 (walFileName (sq + 1) (max (uint.nat h.enti) (uint.nat h.snapi) + 1)) := by
    rw [hnm0]; exact walFileName_lt sq ix (sq + 1) _ (by omega) hsq
  have hbtw := walNameP_walFileName (sq + 1) (max (uint.nat h.enti) (uint.nat h.snapi) + 1)
  have hcurbt := cutName_free hlargest hlt hbtw
  -- the update's resources (`walCutP`): quarters of the WAL claim, the tmp claim's program
  -- half to the call, its last quarter to the update (the invariant has the other)
  have hq3 : qQuarter + ((1 : Qp).half + qQuarter) = 1 := by
    apply Subtype.ext
    show (1 : Rat) / 2 / 2 + ((1 : Rat) / 2 + (1 : Rat) / 2 / 2) = 1
    grind
  ihave Hcl' : osNames j (.except X) (DFrac.own (qQuarter + qQuarter)) hj $$ [Hcl]
  · rw [show qQuarter + qQuarter = (1 : Qp).half from Qp.half_add_half _]; iexact Hcl
  icases (osNames_frac j (.except X) qQuarter qQuarter hj).1 $$ Hcl' with ⟨Hcl1, Hcl2⟩
  icases (osNames_frac j (.only [pipeTmp np]) (1 : Qp).half qTmpI ht).1
    $$ Hn2 with ⟨Hn2b, Hn2a⟩
  rw [h1inc]
  icases (walOpenWI_cut w dir h.inc).1 $$ Hopen with ⟨Hopen, Hpk, Hcf⟩
  ihave #Hinv : walInv (W := W) walCodec Mr R jr r $$ [Harea]
  · iunfold WalFs.walAreaOk at Harea; icases Harea with ⟨#H, -, -⟩; iexact H
  ihave Hau := walCut_osAUnc Mr R jr r dir j X hj (pipeTmp np) ht h1.γ h.H h.md h.cuts
    (h1.o0 + h1.out.length) h1.ino m bs g ⟨[h1.ino], [(j, .except X)], [dir]⟩ w h.inc
    (walFileName (sq + 1) (max (uint.nat h.enti) (uint.nat h.snapi) + 1)) nm0
    (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length (sq + 1)
    (max (uint.nat h.enti) (uint.nat h.snapi) + 1) (by simp)
    (htmps _ (pipeTmp_mem np)) hcuts ⟨hcpos, hpos⟩ ⟨hnm0w, hnm0c⟩ ⟨rfl, by omega, hlt, hmx⟩ ⟨sq, ix, hnm0, rfl⟩ hbtw hcurbt hbs0 hm0x hm0z
    rfl hgbs hgmeta hfitH hgz (by rw [← hg]) hgne (pipeTmp_mem np) $$ Hinv [Hdk Htk Hv Hcl1 Hn2a Hpk Hcf Hout Hm Hbs HmS HbS Hopen]
  · iunfold walCutP
    iframe Hdk Htk Hcl1 Hn2a Hpk Hcf Hout Hm Hbs Hsyn Hnamed Hopen
    isplitl [Hv]
    · iunfold tailVar; iexact Hv
    rw [← hg]
    iframe
  -- the rename
  ihave Hpd' : osPathS Rd dir (DFrac.own (qd.half + qd.half)) j $$ [Hpd]
  · rw [Qp.half_add_half]; iexact Hpd
  icases (osPathS_frac Rd dir qd.half qd.half j).1 $$ Hpd' with ⟨Hpd1, Hpd2⟩
  have hgi : g.ino = i2 := by rw [← hg]
  have hbX : (NameSet.except X).Mem (walFileName (sq + 1) (max (uint.nat h.enti) (uint.nat h.snapi) + 1)) :=
    fun hb => by rw [hXw _ hb] at hbtw; cases hbtw
  icases osPathS_sameRoot Rd dir (pipeTmp np)
    (walFileName (sq + 1) (max (uint.nat h.enti) (uint.nat h.snapi) + 1)) _ j $$ Hpd1 with ⟨Hpd1, %hsr⟩
  wp_apply (_wp_Rename dir (pipeTmp np) dir
      (walFileName (sq + 1) (max (uint.nat h.enti) (uint.nat h.snapi) + 1)) j j g.ino
      (.only [pipeTmp np]) (.except X) Rd (DFrac.own qd.half) (DFrac.own qd.half) ht hj
      (1 : Qp).half (1 : Qp).half qQuarter ((1 : Qp).half + qQuarter) (1 : Qp).half.half _
      (pipeTmp_nameOk np) (walFileName_nameOk _ _) (by simp [NameSet.Mem]) hbX (by simp)
      (by rw [hgi]; exact hcur2) (fun J hJ => by rw [hcurbt] at hJ; cases hJ)
      (Qp.half_add_half 1) hq3 hsr)
    $$ [Hpd1 Hpd2 Hperm Hn2b Hcl2 Hau] as %rerr ⟨Hpd1, Hpd2, Hperm, %ro, %hro, HQ, Hro⟩
  · iframe; iframe #
  iclear Hlt1 Hmu0 Htab0 Ht1 Hmdsb «$res0»
  -- the rename's outcome: an error returns
  rcases rerr with ei | _
  · (try wp_auto)
    iapply HΦ
    iright; ileft; ipureintro
    refine ⟨nofun, fun hc => hro.2 nofun ⟨Fs.fsNoErrOn_of Sio hc (fun p hp => hp ▸ (hcov hc).2 _),
      pathFits_of_dirFits (hcov hc).1 (by
        have : (pipeTmp np).length = 5 := by unfold pipeTmp; split <;> rfl
        omega),
      pathFits_of_dirFits (hcov hc).1 (by rw [walFileName_length]; omega)⟩⟩
  obtain ⟨⟨x, s0⟩, rfl⟩ := Option.isSome_iff_exists.1 (hro.1 rfl)
  generalize hbt : walFileName (sq + 1) (max (uint.nat h.enti) (uint.nat h.snapi) + 1) = bt
    at hbtw hcurbt hbX hlt hg ⊢
  generalize hL : (tailStream Mr h.H h.md (h.cuts ++ [h.H.length])).length = L
    at hoS1 hoS2 hgbs hgz hLpos hgmeta hL8 hlenL hszS ⊢
  iunfold walCutQ at HQ
  icases HQ with ⟨Htm1, Hcw1, -, Htk, Hv, Hpk, Hout, Hcf, HmG, HbG, Hopen⟩
  iunfold renFileOut at Hro
  icases Hro with ⟨#Hlog, Htm2, Hcw2⟩
  iunfold logOut at Hlog
  icases Hlog with ⟨-, #Hlogd⟩
  iunfold osLogged at Hlogd
  icases Hlogd with ⟨-, -, #Hlb⟩
  iunfold claimOut at Htm2 Hcw2
  isimp only at Htm2 Hcw2
  isimp only [cutClaim] at Hcw1
  ihave Hcw : osNames j (.except X) (DFrac.own (qQuarter + qQuarter))
      (hj.log x (renFileEnt j (pipeTmp np) j bt g.ino hj s0) (<[bt := .file g.ino]> hj.cur)) $$ [Hcw1 Hcw2]
  · iapply (osNames_frac _ _ _ _ _).2; iframe
  rw [show qQuarter + qQuarter = (1 : Qp).half from Qp.half_add_half _] at *
  (try wp_auto)
  -- step 7: `fileutil.Fsync(w.dirFile)`
  wp_apply wp_Now as %t0 -
  (try wp_auto)
  wp_apply (wp_FsyncDir df dfd dnm (DFrac.own 1) Rd j ph (x + 1)) $$ [Hdff Hdfd] as %ferr ⟨Hdff, Hdfd, Hfr⟩
  · iframe; iframe #
  icases Hfr with (⟨%hfe, -⟩ | ⟨%hfe, #Hcm⟩)
  · rcases ferr with ei | _
    rotate_left
    · exact absurd rfl hfe.1
    (try wp_auto)
    iapply HΦ
    iright; ileft; ipureintro; exact ⟨nofun, hrefIno hfe.2⟩
  subst hfe
  (try wp_auto)
  iapply wp_notCrashed_acc
  · rfl
  iintro Hnc
  icases walOpenWCI_incQ (W := W) w dir h.inc $$ Hopen with ⟨%IQ, HIQ, %hIQ, Hopen⟩
  imod (walInv_cutSynced Mr R jr r dir h.inc IQ hIQ j X hj x (renFileEnt j (pipeTmp np) j bt g.ino hj s0)
      (<[bt := .file g.ino]> hj.cur) bt g.ino (DFrac.own (1 : Qp).half) h1.γ
      ((h.H, h.md, h.cuts ++ [h.H.length], L, g.ino, none) : TailG) (x + 1) (by omega)
      ((renFileEnt_writes _ _ _ _ _ _ _ _).2 ⟨rfl, Or.inr rfl⟩) hbtw (GMap.lookup_insert _ _ _) rfl)
    $$ Hinv Hnc Hdk HIQ Hcw Htk Hv Hcf Hcm with ⟨Hnc, HIQ, Hcw, Htk, Hv, Hcf⟩
  ihave Hopen := Hopen $$ HIQ
  imodintro
  iframe Hnc
  -- the fsync's duration
  ihave #Henv0 := Henv
  iunfold encEnv at Henv0
  icases Henv0 with ⟨-, -, -, #Htime, #Hmet⟩
  iunfold wal.metricsInit at Hmet
  icases Hmet with ⟨⟨%hs, #Hhs, #Hhspec⟩, -, -⟩
  iunfold wal.histSpec at Hhspec
  wp_apply wp_Since as %dur -
  (try wp_auto)
  -- (`MethodResolve` on a `Duration` needs `NotInterface go.int64`: `go.int64` is a plain `def`, which
  -- `notInterface_Named` does not unfold)
  haveI _hni : go.NotInterface go.int64 := ⟨by unfold go.int64; trivial⟩
  wp_pures
  wp_apply (wp_Seconds dur) as %fl -
  (try wp_auto)
  wp_apply Hhspec
  iclear Hhspec Hhs
  (try wp_auto)
  -- step 8: `newTail.Close()`
  wp_method_call
  wp_call
  (try wp_auto)
  ihave Hlt2 := fdLocks_toks fd2 _ $$ Hlks2
  wp_apply (wp_Close f2 fd2 _ _) $$ [Hf2 Hfd2 Hlt2] as %cerr -
  · iframe; iframe #
  (try wp_auto)
  -- `fileutil.LockFile(fpath, O_WRONLY, PrivateFileMode)`
  ihave Hpd : osPathS Rd dir (DFrac.own qd) j $$ [Hpd1 Hpd2]
  · iapply (show osPathS (GF := GF) Rd dir (DFrac.own (qd.half + qd.half)) j ⊢
      osPathS Rd dir (DFrac.own qd) j by rw [Qp.half_add_half])
    iapply (osPathS_frac Rd dir qd.half qd.half j).2; iframe
  ihave #Hfupk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hospkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  have hbn : NameOk bt := by rw [← hbt]; exact walFileName_nameOk _ _
  wp_apply (wp_LockFile (child dir bt) (W64 1) (W32 384) _ Unit _ _
      (walOpen_tripleW Rd dir bt (DFrac.own qd) j g.ino (.except X) (DFrac.own (1 : Qp).half)
        (hj.log x (renFileEnt j (pipeTmp np) j bt g.ino hj s0) (<[bt := .file g.ino]> hj.cur))
        (1 : Qp).half.half (W64 1) (by simp only [OpenFlagsOk, O_CREAT, O_TRUNC, O_CLOEXEC]; decide)
        (by decide) hbn hbX (GMap.lookup_insert _ _ _)) (by decide))
    $$ [Hpd Hcw Hperm] as %lf3 %lerr Hlp
  · iframe; iframe #
  iunfold fileutil.lockPostW at Hlp
  icases Hlp with ⟨%u, (⟨%hle, ⟨Hpd, Hcw, Hperm, -⟩, %f3, %fd3, %i3, %k3, ⟨%hfd3, %hi3⟩, #Hlf3, Hf3, Hoff3, Hfd3, Hlk3, #Hkind3⟩ |
    ⟨⟨%hle, -⟩, %lb, ⟨-, -, -, %hlo⟩, %hlk⟩)⟩
  rotate_left
  · rcases lerr with ei | _
    rotate_left
    · exact absurd rfl hle
    (try wp_auto)
    iapply HΦ
    iright; ileft; ipureintro
    refine ⟨nofun, fun hc => ?_⟩
    cases lb
    · exact hrefChild bt (by rw [← hbt, walFileName_length]; omega) (hlo rfl) hc
    · exact hrefIno (hlk rfl) hc
  subst hle hi3
  (try wp_auto)
  -- `newTail.Seek(off, io.SeekStart)`
  ihave #Hlf3' := Hlf3
  iunfold fileutil.lockedFile at Hlf3'
  iStructNamed Hlf3'
  (try wp_auto)
  wp_method_call
  wp_call
  (try wp_auto)
  wp_apply (os.File.Seek.wp_start f3 fd3 _ _ (W64 0) _ hfd3 hoS1 hoS2) $$ [$Hf3 $Hoff3] as ⟨Hf3, Hoff3⟩
  (try wp_auto)
  -- `w.locks[len(w.locks)-1] = newTail`
  ihave %hlen := ownSlice_len locks'' (DFrac.own 1) _ $$ Hls
  simp only [List.length_append, List.length_singleton] at hlen
  have hix : 0 ≤ sint.Z (locks''.len - W64 1) ∧ sint.Z (locks''.len - W64 1) < sint.Z locks''.len := by
    obtain ⟨hl1, hl2⟩ := hlen; constructor <;> word
  rw [if_pos hix]
  wp_apply (wp_store_slice_index locks'' (sint.Z (locks''.len - W64 1)) _ lf3) $$ [$Hls] as Hls
  · ipureintro
    obtain ⟨hl1, hl2⟩ := hlen
    simp only [List.length_append, List.length_singleton]
    constructor <;> word
  have hset : (ls ++ [lt] ++ [ntl]).set (sint.Z (locks''.len - W64 1)).toNat lf3 = (ls ++ [lt]) ++ [lf3] := by
    have : (sint.Z (locks''.len - W64 1)).toNat = (ls ++ [lt]).length := by
      obtain ⟨hl1, hl2⟩ := hlen; simp only [List.length_append, List.length_singleton]; word
    rw [this, List.set_append_right _ _ (Nat.le_refl _)]
    simp
  rw [hset]
  (try wp_auto)
  -- `prevCrc = w.encoder.crc.Sum32()`
  iunfold ownEncoder at Henc2
  icases Henc2 with ⟨%pw2, %hc2, %b2, %u2, %bs2, %us2, #Hmu2, Hbw2, Hpw2, Hcf2, Hdc2, Hb2, Hbs2, %hb2,
    Hu2, Hus2, %hus2⟩
  iunfold ownDecCrc at Hdc2
  icases Hdc2 with ⟨%l2, %tab2, %hl2, Hl2, #Htab2⟩
  subst hl2
  (try wp_auto)
  wp_apply (wp_Sum32 l2 _ tab2 (DFrac.own 1)) $$ [Hl2] as Hl2
  · iexact Hl2
  (try wp_auto)
  -- `w.encoder, err = newFileEncoder(w.tail().File, prevCrc)`
  wp_apply (wp_tail w locks'' (ls ++ [lt]) lf3 (DFrac.own 1) (DFrac.own 1)) $$ [Hlocks Hls]
    as ⟨Hlocks, Hls⟩
  · iframe
  (try wp_auto)
  wp_apply (wp_newFileEncoder f3 fd3 _ _ (W64 ((0 : Nat) + (L : Int))) _ hfd3 hoS1 hoS2)
    $$ [Hf3 Hoff3] as %e3 ⟨Henc3, Hf3, Hoff3, %he3⟩
  · iframe; iframe #
  (try wp_auto)
  -- the log line
  wp_apply wp_String as %fs -
  (try wp_auto)
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [fs]
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨-, -⟩
  (try wp_auto)
  wp_apply wp_Info lg _ _ $$ []
  · iframe #
  -- the new handle: its tail the new segment
  have hcrc' : WalHS.crc Mr ({ h with cuts := h.cuts ++ [h.H.length], ino := g.ino, o0 := L, out := [], pend := [], rest := 0, γ := h1.γ, sz := g.bs.length, pc := h.pc + 1 } : WalHS) =
      crcAfter walCodec c0 (cutHdrDs Mr h.md h.st) := by
    rw [WalHS.crc_done Mr _ rfl]
    simp only
    rw [tailCrc_cut Mr h.H h.md h.cuts hsorted' hle', ← hst, ← hcrc0, hc0]
  have htm : TailMeta g.om g.bs := by
    rw [← hg]
    exact tailMeta_synced _ _ (by simp [hysS]) (by rw [hokS.2.2.2.1]; exact hmaps2)
      (metaChain_zeroPg hokS.2.1 (Nat.zero_le _) hzp2).pageEnd_size
  have hgsz : g.bs.length ≤ 0xffffffff000 := by rw [hgbsL, hysS, hszS]; omega
  icases Hfdo with ⟨%rd, %lo, %lk, Hfdo, Hlkto⟩
  iapply HΦ
  ileft
  isplitr
  · ipureintro; rfl
  iexists ({ h with cuts := h.cuts ++ [h.H.length], ino := g.ino, o0 := L, out := [], pend := [], rest := 0, γ := h1.γ, sz := g.bs.length, pc := h.pc + 1 } : WalHS)
  iframe Hdrop
  isplitl
  rotate_left
  · isplitr
    · ipureintro
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      simp only [List.length_nil, Nat.add_zero]
      rw [← hL, hTS]
      exact cutHdrs_room Mr h.md _ _ (by rw [← hst]; exact hmdsz)
    · iexact Hsyn
  iunfold walHandleIn
  iexists lg, df, sp, e3, fp, lf3, f3, mds, locks'', ls ++ [lt] ++ [lf3], fd3, dfd, child dir bt, dnm, j, rc
  rw [hcrc']
  simp only
  iframe Hlg Hzap Hdir Hdf Hdff Hmd Hmds Hspf Hst Hdec Hrc Hns Hmu Henti Hsnapi He Hlocks Hls Hcap
    Hlks Hlf3 Hfp Henv Hcrc Hwpk Henc3
  isplitr
  · ipureintro; exact he3
  isplitl [Hf3 Hfd3 Hlk3 Hoff3 Htk HmG HbG Hv]
  · iunfold walTailW
    iframe Hf3 Htk
    isplitl [Hfd3 Hlk3]
    · iexists false
      iapply lkFd_openW k3 g.ino (W64 1) fd3 false true rfl rfl
      iframe Hfd3 Hlk3 Hkind3
    isplitl [Hoff3]
    · rw [show ((L : Nat) : Int) + ((([] : List w8).length : Nat) : Int) = ((0 : Nat) : Int) + ((L : Nat) : Int)
        by simp]
      iexact Hoff3
    iexists g.om, g.bs
    iframe HmG HbG
    isplitr
    · ipureintro; exact ⟨hgmeta.1, htm, by omega, hfd3, htm.loWr _⟩
    iunfold tailVar at Hv
    iexact Hv
  ihave Hlt0 := walLockHI_ofTail (W := W) lt f fd pd nm0 _ rd lo lk sq ix hnm0 $$ [Hltf Hf Hfdo Hlkto]
  · iframe Hltf Hfdo Hlkto; rw [← hname]; iexact Hf
  isplitl [Hdk Hcw Hpd Hsid Hperm Hdfd Hnamed Hout Htf Hnf Hlt0]
  · iunfold walDirH
    iexists Rd, qd, X, (hj.log x (renFileEnt j (pipeTmp np) j bt g.ino hj s0) (<[bt := .file g.ino]> hj.cur)),
      bt, ph
    iframe Hdk Hcw Hpd Hsid HRdW Hperm Hdfd Hnamed
    rw [walOut_cut]
    iframe Hout Hnf
    isplitl [Htf Hlt0]
    · simp only [List.dropLast_concat]
      iapply walDirLks_cut dir hj
        (hj.log x (renFileEnt j (pipeTmp np) j bt g.ino hj s0) (<[bt := .file g.ino]> hj.cur)) nm0 bt ls lt
        _ _ _ g.ino sq ix _ hnm0c hnm0 hsq hbt.symm rfl
      iframe Htf Hlt0
    ipureintro
    exact ⟨hbtw, GMap.lookup_insert _ _ _, ⟨_, rfl⟩, htmps, hXw, ⟨sq + 1, _, hbt.symm, by omega⟩,
      cutDir_largest g.ino hlargest hlt⟩
  isplitr
  · ipureintro; simp
  isplitl [Hmain Htm1 Htm2]
  · iapply walPipeH_next fp dir h.pc γp Rp dqp j szp np hnp.1 hfpn hnp.2.1 ⟨trivial, hnp.2.2⟩
    iframe Hisfp Hmain
    iapply tmpClaim_absent j (pipeTmp np)
      (ht.log x (renFileEnt j (pipeTmp np) j bt g.ino hj s0) (GMap.delete (pipeTmp np) ht.cur))
      (GMap.lookup_delete _ _)
    iapply (osNames_frac j (.only [pipeTmp np]) (1 : Qp).half qTmpI _).2
    iframe
  isplitl [Hopen Hpk Hcf]
  · iapply (walOpenWI_cut w dir h.inc).2
    iframe
  ipureintro
  refine ⟨WalHS.split_fresh Mr _ rfl hL.symm rfl rfl, hfd3, hgbs.2, hgsz,
    ⟨fun _ => hidx.1 (by rw [h1rest, hrest]), hidx.2⟩, hmx⟩

end proof

end EtcdGrove
end Perennial

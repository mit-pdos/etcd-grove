/- Offline restore starts with an empty destination and a fresh temporary
sibling. The header and sync follow CreateNE, but the caller keeps the
segment, so no live WAL invariant or handle needs to be allocated. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateExistingLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateExistingTmpLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateExistingPublishLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateNE

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalEnc WalFs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

def WalFs.offlineSegment (Mr : WalMarshal) (w lg : Loc) (r nm : GoString) (mp : GoSlice)
    (md : List w8) (i : Ino) : IProp GF :=
  iprop(∃ (e lt f : Loc) (fd : w64) (lo lk : Option Bool) (m : OsMeta) (zs : List Cands),
    walPreIn w lg (child r nm) mp md e lt f (W64 0) (W64 0) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"state" w ↦ (null : Loc) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
    ownEncoder e (wal.fileWi f)
      (hash.crc32.crc32c (hash.crc32.crc32c (hash.crc32.crc32c 0#32 []) md)
        (Mr.encSnap snapC0.model true)) [] ∗
    os.fileS f fd (child (child r (tmpName nm)) (walFileName 0 0)) (DFrac.own 1) (DFrac.own 1)
      (⟨i, false, true, lo, lk⟩ : OsFd) m (zs.map (fun c => ((0 : w8), c))) (createStream Mr md) ∗
    fdLocksW fd (⟨i, false, true, lo, lk⟩ : OsFd) ∗
    ⌜0 ≤ fd.toInt ∧ m.maps = ∅ ∧ m.size = 64000000 ∧ zs.length = 64000000 ∧ m.cut = none ∧ ZeroPg m⌝)

/-- The first segment remains bound to the inode returned by Create.
The directory sync also covers the other names, excluding the pipeline's
temporary file, which is owned separately. -/
def WalFs.offlineNames (J i : Ino) : IProp GF :=
  iprop(∃ hF hR : NamesH,
    osNames J (.only [walFileName 0 0]) (DFrac.own 1) hF ∗ osCommitLb hF.next ∗
    ⌜hF.cur !! walFileName 0 0 = some (.file i)⌝ ∗
    osNames J (((NameSet.except []).diff [walFileName 0 0]).diff [pipeTmp 0]) (DFrac.own 1) hR ∗
    osCommitLb hR.next ∗ ⌜hR.cur = ∅⌝)

set_option maxHeartbeats 1000000 in
theorem wal.Create.wp_proofOffline (Mr : WalMarshal) (lg : Loc) (R : Roots) (jr old : Ino)
    (r nm : GoString) (mp : GoSlice) (md : List w8) (qp : Qp) (hb hold hT1 : NamesH)
    (hnmO : NameOk nm) (hdl : (child r nm).length < 2 ^ 59) (hmp : mp ≠ slice.nil)
    (hmd : md.length < 2 ^ 41) (hMr : WalMarshalCreateOk Mr)
    (hdst : hb.cur !! nm = some (.dir old)) (hem : hold.cur = ∅)
    (hT1a : hT1.cur !! tmpName nm = none) (hfs : FsNoErr)
    (hPr : PathFits r) (hPd : PathFits (child r nm)) (hPt : PathFits (child r (tmpName nm)))
    (hPtt : PathFits (child (child r (tmpName nm)) go!".touch"))
    (hPts : PathFits (child (child r (tmpName nm)) (walFileName 0 0)))
    (hpf : PathFits (child (child r nm) (pipeTmp 0))) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        mp ↦*□ md ∗ osInv ∗ osAboveInv ∗ osSharedInv R ∗ osPathS R r (DFrac.own qp) jr ∗ osCallPerm (callKey R r) 1 ∗
        osNames jr (.only [nm]) (DFrac.own 1) hb ∗ osNames old (.except []) (DFrac.own 1) hold ∗
        osNames jr (.only [tmpName nm]) (DFrac.own 1) hT1 }}
      (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Create)) (Val #lg)) (Val #(child r nm)))
        (Val #mp))
    {{ (w : Loc), RET (PairV #w #interface.nil);
        ∃ i : Ino, offlineSegment Mr w lg r nm mp md i ∗
        ∃ (J : Ino) (a : Qp) (hT : NamesH) (x : Nat), publishedOffline w R jr J r nm qp a x ∗
          osPathS R r (DFrac.own a) jr ∗ osCallPerm (callKey R r) (1 : Qp).half ∗
          osNames jr (.only [tmpName nm]) (DFrac.own 1) hT ∗ ⌜hT.cur !! tmpName nm = none⌝ ∗
          osCommitLb (x + 1) ∗ offlineNames J i }} := by
  obtain ⟨Sio, hSi, hN1, hN2, -⟩ := id hfs
  haveI := hN1
  haveI := hN2
  have hNI : FsNoErrIno := hfs.on
  wp_start as ⟨#Hzap, #Hmd, #Hosi, #Hab, #Hsi, Hp, Hperm, Hb, Hold, Ht⟩
  imod machineClockLb_min with #Hmclk
  try wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  wp_apply wal.Exist.wp_proofEmpty R r nm jr old qp hb hold hnmO hdst hem hfs hPd
    $$ [Hp Hperm Hb Hold] as ⟨Hp, Hperm, Hb, Hold⟩
  · iframe; iframe #
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨#Hbin, #Herrs, #Hfmt, -, -, #Hsync, #Hproto, #Hfu, -, -, -, -,
    #Hos, #Htime, -, #Hfp, #Hzp, -, -, -, -, -, -, -⟩
  ihave %hlgn := zapLoggerOk_ne_null lg $$ Hzap
  ihave %hrc := osPathS_cleanAbs' R r _ jr $$ Hp
  try wp_auto
  rw [decide_eq_false hlgn]
  try wp_auto
  wp_apply walfs.filepath.wp_Clean (child r nm) as %cr %hcr
  rw [clean_child hrc hnmO] at hcr
  subst hcr
  try wp_auto
  rw [tmp_path]
  wp_apply walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_Exist (child r (tmpName nm)) _ _
    (os.Stat.wp_proofAbsentS r (tmpName nm) R jr (.only [tmpName nm]) (DFrac.own qp) (DFrac.own 1)
      hT1 1 (tmpName_nameOk hnmO) (by simp [NameSet.Mem]) hT1a) $$ [Hp Ht Hperm]
    as %bt ⟨%errt, %hbt, Hp, Ht, Hperm, %herrt⟩
  · iframe; isplitl [] <;> iassumption
  rw [hbt, decide_eq_false herrt]
  try wp_auto
  have htl : (child r (tmpName nm)).length < 2 ^ 60 := by
    simp [child, tmpName] at hdl ⊢; omega
  wp_apply walfs.fileutil.wp_CreateDirAllNE lg R jr (child r (tmpName nm)) r (tmpName nm) qp hT1 rfl
    (tmpName_nameOk hnmO) htl
    hT1a hfs hPr hPt hPtt $$ [Hp Hperm Ht] as ⟨Hp, Hperm, %hT2, %hJ, %J, %nC, %hJs0, HT, HJ, -⟩
  · iframe; iframe #
  have hJs : hT2.cur !! tmpName nm = some (.dir J) ∧ hJ.cur = ∅ := ⟨hJs0.1, hJs0.2.2⟩
  try wp_auto
  -- `p := filepath.Join(tmpdirpath, walName(0, 0))`
  wp_func_call
  wp_call
  try wp_auto
  wp_apply wp_slice_literal (V := GoInterface)
    [interface.mkOk go.uint64 #(W64 0), interface.mkOk go.uint64 #(W64 0)]
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  try wp_auto
  wp_apply walfs.fmt.wp_SprintfWalName _ _ _ _ $$ [$Hasl] as %bw ⟨-, %hbw⟩
  rw [show fmt.walNameStr (W64 0) (W64 0) = walFileName 0 0 from
    (walFileName_walNameStr 0 0).symm] at hbw
  subst hbw
  try wp_auto
  wp_apply wp_slice_literal (V := GoString) [child r (tmpName nm), walFileName 0 0]
  isplitr
  · ipureintro; rfl
  iintro %jsl ⟨Hjsl, -⟩
  try wp_auto
  have hjl : ([child r (tmpName nm), walFileName 0 0].map List.length).sum + 2 ≤ _root_.Perennial.strings.joinMax := by
    unfold _root_.Perennial.strings.joinMax
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, walFileName_length]
    omega
  have htc : filepath.CleanAbs (child r (tmpName nm)) := by
    have := filepath.cleanAbs_append r (tmpName nm) hrc (cleanSeg_of_nameOk (tmpName_nameOk hnmO))
    simpa [child, slashB] using this
  wp_apply walfs.filepath.wp_Join _ _ _ hjl $$ [$Hjsl] as %fpath ⟨%hfpath, -⟩
  rw [join_child htc (walFileName_nameOk 0 0)] at hfpath
  subst hfpath
  try wp_auto
  -- `createNewWALFile(p, false)`: the segment's name split off `J`'s claim, the spine to `nm.tmp`
  have hb0 := walFileName_nameOk 0 0
  have hSame : ((NameSet.except []).inter [walFileName 0 0]).Same (.only [walFileName 0 0]) :=
    fun b' => by
      rw [NameSet.mem_inter]
      simp only [NameSet.Mem, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        _root_.true_and]
  have hcur0 : (hJ.restrict J ((NameSet.except []).inter [walFileName 0 0])).cur !!
      walFileName 0 0 = none := by
    simp only [NamesH.restrict]
    rw [restrictN_lookup _ _ _ ((NameSet.mem_inter _ _ _).2 ⟨by simp [NameSet.Mem], by simp⟩),
      hJs.2]
    rfl
  imod osNames_split R J (.except []) [walFileName 0 0] hJ CoPset.subseteq_top $$ Hsi HJ
    with ⟨HJ0, HJr⟩
  imod osNames_rekey R J _ (.only [walFileName 0 0]) _ hSame CoPset.subseteq_top $$ Hsi HJ0
    with HJ0
  obtain ⟨e, a', b', hqd, hqq⟩ := os.qp_common qp 1
  subst hqd
  icases (osPathS_frac R r e a' jr).1 $$ Hp with ⟨Hpe, Hpa⟩
  icases (osNames_join jr (.only [tmpName nm]) e b' hT2 hqq).2 $$ HT with ⟨HTe, HTb⟩
  ihave Hpc := osPathS_child R r (tmpName nm) (DFrac.own e) jr J hT2 (tmpName_nameOk hnmO) hJs.1
    $$ Hpe HTe
  icases osCallPerm_child R r (tmpName nm) _ jr 1 $$ Hpa Hperm with ⟨Hpa, Hperm⟩
  wp_apply wp_createSegNE walfs.go_etcd_io.etcd.server.v3.storage.wal.wp_createNewWALFileLocked
    walfs.os.wp_OpenFileCreateSnc R (child r (tmpName nm)) (DFrac.own e) J (walFileName 0 0) _ 1
    hb0 hcur0 hfs hPts $$ [Hpc Hperm HJ0] as %lf %err ⟨Hpc, Hperm, %o, Ho, Hm, Hcs⟩
  · iframe; iframe #
  icases Fs.osPathS_unchild R r (tmpName nm) jr J e a' (tmpName_nameOk hnmO) $$ [Hpc Hpa]
    with ⟨%hT3, Hp, HTe, %-⟩
  · iframe
  icases osCallPerm_unchild R r (tmpName nm) _ jr 1 $$ Hp Hperm with ⟨Hp, Hperm⟩
  icases osNames_agree jr (.only [tmpName nm]) _ _ hT3 hT2 $$ HTe HTb with %he
  subst he
  ihave HT := (osNames_join jr (.only [tmpName nm]) e b' hT3 hqq).1 $$ [HTe HTb]
  · iframe
  icases Hcs with ⟨%herr, %f, %fd, %i, %lo, %lk, %hfi, #Hlf, Hf, Hoff, Hfd, Hlks⟩
  subst herr
  rcases o with _ | ⟨x0, s0, i0⟩
  · exact absurd (hfi.2.symm.trans hcur0) (by simp)
  obtain rfl : i = i0 := hfi.2
  isimp only [crMeta] at Hm
  try wp_auto
  -- `f.Seek(0, io.SeekEnd)`: the embedded `*os.File`'s (size 0 after the create)
  ihave #Hlt0 := Hlf
  iunfold fileutil.lockedFile at Hlt0
  iStructNamed Hlt0
  rw [MethodUnfold.method_unfold
    (t := go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.fileutil.LockedFile.ty) (m := go!"Seek")]
  wp_call
  try wp_auto
  have hnsz : Fs.newMeta.size ≤ 0xffffffff000 := by simp [Fs.newMeta, initMeta, newFile, OsFile.ofBytes, OsFile.ofDisk]
  have hino : (⟨i, false, true, lo, lk⟩ : OsFd).ino = i := rfl
  ihave Hm : osMeta (⟨i, false, true, lo, lk⟩ : OsFd).ino (DFrac.own 1) Fs.newMeta $$ [Hm]
  · rw [hino]; iexact Hm
  wp_apply (os.File.Seek.wp_proofEndNE hSi f fd _ (DFrac.own 1) (W64 0) (DFrac.own 1) (DFrac.own 1)
    (⟨i, false, true, lo, lk⟩ : OsFd) Fs.newMeta hfi.1 hnsz) $$ [$Hf $Hoff $Hfd $Hm] as %n %err
    ⟨Hf, Hfd, Hm, %hn, Hoff⟩
  · iframe #
  obtain ⟨rfl, rfl⟩ := hn
  try wp_auto
  -- `fileutil.Preallocate(f.File, SegmentSizeBytes, true)`: the segment grown to 64 MB of zeros
  ihave #Hwi : (wal.walInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  ihave #Hcrct := wal.walInit_crcTable $$ Hwi
  ihave #Hmet := wal.walInit_metrics $$ Hwi
  ihave #Hseg := wal.walInit_segSize $$ Hwi
  try wp_auto
  have hwr : (⟨i, false, true, lo, lk⟩ : OsFd).writable = true := by
    rfl
  ihave Hm : osMeta (⟨i, false, true, lo, lk⟩ : OsFd).ino (DFrac.own 1) Fs.newMeta $$ [Hm]
  · rw [hino]; iexact Hm
  wp_apply walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_Preallocate f fd _ (DFrac.own 1) (DFrac.own 1)
    (⟨i, false, true, lo, lk⟩ : OsFd)
    Fs.newMeta _ (W64 64000000) true hfi.1 hwr (by simp [Fs.newMeta, initMeta, newFile, OsFile.ofBytes,
      OsFile.ofDisk]) (by simp)
    (by simp) (by decide) (by decide)
    (fun _ => by simp [Fs.newMeta, initMeta, newFile, OsFile.ofBytes, OsFile.ofDisk])
    $$ [$Hf $Hoff $Hfd $Hm] as %perr ⟨Hf, Hoff, Hfd, Hpa⟩
  · iframe #
  simp only [preallocPost, ite_true]
  icases Hpa with ⟨%wsz, %hwsz, Hpa⟩
  cases perr
  case ok pe =>
    -- the preallocation failed: only when the file system can
    exact absurd hNI (hwsz.2.2.2 (fun hc => by cases hc))
  obtain rfl : wsz = 64000000 := hwsz.2.2.1 rfl
  try wp_auto
  -- `w := &WAL{lg, dir, metadata}` (allocated), `newFileEncoder(f.File, 0)`
  irename lg => Hlgp
  irename metadata => Hmdp
  irename «$r0» => Hwal
  generalize «$r0_ptr» = wl at *
  iStructNamed Hwal
  ipersist snapBefore
  imod sync.init_Mutex (BI.pure True : IProp GF) ⊤
    (structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"mu" wl) $$ mu [] with #Hmu
  · inext; ipureintro; trivial
  ihave #Henv : (encEnv : IProp GF) $$ []
  · iunfold encEnv; iframe #
  ihave #Hioi : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.ioutil $$ []
  · iPkgInit
  ihave Hoff : os.ownOff f (W64 0) $$ [Hoff]
  · iexact Hoff
  wp_apply (walfs.go_etcd_io.etcd.server.v3.storage.wal.wp_newFileEncoder f fd _ _ (W64 0) (W32 0)
    hfi.1 (by decide) (by decide))
    $$ [Hf Hoff] as %enc ⟨Henc, Hf, Hoff, %he⟩
  · iframe; iframe #
  try wp_auto
  -- `w.locks = append(w.locks, f)`
  wp_apply wp_slice_literal (V := Loc) [lf]
  isplitr
  · ipureintro; rfl
  iintro %l1 ⟨Hl1, -⟩
  ihave Hls0 := ownSlice_nil (GF := GF) (V := Loc) (DFrac.own 1)
  ihave Hcap0 := ownSliceCap_nil (GF := GF) (V := Loc)
  wp_apply (wp_slice_append (V := Loc) slice.nil [] _ [lf] (DFrac.own 1)) $$ [Hl1]
    as %locks' ⟨Hls, Hcap, -⟩
  · iframe; iframe #
  try wp_auto
  -- the headers' stream over the segment's zeros, from offset 0
  have hFr := createStream_frames Mr md hMr
  have hL := createStream_fit Mr md hMr hmd
  have hnm0 : Fs.newMeta.size = 0 := by
    simp [Fs.newMeta, initMeta, newFile, OsFile.ofBytes, OsFile.ofDisk]
  iunfold preGrown at Hpa
  icases Hpa with ⟨%m2, ⟨%hm2s, %hm2maps, -, %hgrow, %hzp2⟩, Hm2, Hz2⟩
  icases (osZerosA_unfold i _ _ (DFrac.own 1)).1 $$ Hz2 with ⟨%zs2, %hzs2, Hz2⟩
  have hlo2 : m2.lo ≤ m2.size :=
    hgrow.2.1 (by simp [Fs.newMeta, initMeta, newFile, OsFile.ofBytes, OsFile.ofDisk])
  have hmaps2 : m2.maps = ∅ := by
    rw [hm2maps]; simp [Fs.newMeta, initMeta, newFile, OsFile.ofBytes, OsFile.ofDisk]
  ihave Hm2 : osMeta (⟨i, false, true, lo, lk⟩ : OsFd).ino (DFrac.own 1) m2 $$ [Hm2]
  · rw [hino]; iexact Hm2
  ihave Hz2 : osBytes (⟨i, false, true, lo, lk⟩ : OsFd).ino 0 (DFrac.own 1)
      (zs2.map (fun c => ((0 : w8), c))) $$ [Hz2]
  · rw [hino, ← hnm0]; iexact Hz2
  ihave HW0 := os.fileW_start f fd (child (child r (tmpName nm)) (walFileName 0 0)) (DFrac.own 1) (DFrac.own 1)
    (⟨i, false, true, lo, lk⟩ : OsFd) m2 0 (zs2.map (fun c => ((0 : w8), c)))
    hlo2 (Nat.zero_le _) (by simp [hzs2, hm2s, hnm0]) $$ [Hf Hfd Hoff Hm2 Hz2]
  · iframe
  ihave #HwsP := os.File.writerStreamINE walfs.os.File.wp_WriteAtLong f fd
    (child (child r (tmpName nm)) (walFileName 0 0))
    (DFrac.own 1) (DFrac.own 1) (⟨i, false, true, lo, lk⟩ : OsFd) m2 (zs2.map (fun c => ((0 : w8), c)))
    (createStream Mr md).length hfi.1 hwr hmaps2 (by omega)
    (by have := createStream_room Mr md hMr hmd; unfold maxBytes; omega) $$ Hosi
  ihave HW0' : os.fileWI f fd (child (child r (tmpName nm)) (walFileName 0 0)) (DFrac.own 1) (DFrac.own 1)
    (⟨i, false, true, lo, lk⟩ : OsFd) m2 (zs2.map (fun c => ((0 : w8), c))) [] $$ [HW0]
  · iunfold os.fileWI; iframe; iframe #
  -- `saveCrc(0)`
  rw [show (W32 0) = 0#32 from rfl] at *
  wp_apply (walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_saveCrcNE wl enc (wal.fileWi f) _ _
    (fun ys => ys.length ≤ (createStream Mr md).length)
      [] [] 0#32 0#32 (fun xs ys hp hy => Nat.le_trans hp.length_le hy) (by rw [hFr]; simp))
    $$ [HwsP] [encoder Henc HW0'] as %serr1 ⟨%pend1, Hencf, Henc, Hr1⟩
  · iexact HwsP
  · iframe; iframe #
  icases Hr1 with (⟨%ys1, ⟨%he1, %hys1⟩, HW1⟩ | ⟨%a1, %b1, ⟨%he1, -, -⟩, -, %hw1⟩)
  rotate_left
  · exact absurd hNI hw1
  subst he1
  try wp_auto
  -- `encode(&Record{Type: MetadataType, Data: metadata})`
  unfold go_etcd_io.etcd.server.v3.storage.wal.MetadataType
  try wp_auto
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ «$v0» with #Ht1
  have hmdr : recSize (recOf ⟨metadataType, hash.crc32.crc32c (hash.crc32.crc32c 0#32 []) md, md⟩)
      < 2 ^ 47 := recSize_hdr _ _ _ (by decide) (by omega)
  wp_apply (walfs.go_etcd_io.etcd.server.v3.storage.wal.encoder.wp_encodeGNE enc (wal.fileWi f) _ _
    (fun ys => ys.length ≤ (createStream Mr md).length)
      ([] ++ ys1) pend1 (hash.crc32.crc32c 0#32 []) «$a0_ptr» metadataType md hmdr
      (fun xs ys hp hy => Nat.le_trans hp.length_le hy) (by
        have h1 := congrArg List.length hys1
        rw [hFr]; unfold snapFrame
        simp only [List.length_append, List.length_nil] at h1 ⊢; omega))
    $$ [HwsP] [Henc HW1 «$a0»] as %serr2 ⟨%pend2, Henc, -, Hr2⟩
  · iexact HwsP
  · iframe Henv Henc HW1
    iunfold encRecIn
    iexists _
    iframe «$a0»
    have hd : (recOf ⟨metadataType, 0#32, md⟩).data = some md := by
      simp [recOf, metadataType, crcType]
    rw [hd]
    have hmt : metadataType = W64 1 := rfl
    rw [hmt]
    isplitl
    · iexact Ht1
    isplitr
    · simp only [recBytes]
      isplitr
      · ipureintro; exact hmp
      iexact Hmd
    · ipureintro; trivial
  icases Hr2 with (⟨%ys2, ⟨%he2, %hys2⟩, HW2⟩ | ⟨%a2, %b2, ⟨%he2, -, -⟩, -, %hw2⟩)
  rotate_left
  · exact absurd hNI hw2
  subst he2
  try wp_auto
  -- `SaveSnapshot(&walpb.Snapshot{Index: new(0), Term: new(0)})`: its record, then `sync`
  imod walSnapAt_lit Mr hMr «$a0_ptr» «$v0_ptr» «$v1_ptr» _ _ $$ «$a0» «$v0» «$v1» with #Hsnap
  ihave Hpre : walPreIn wl lg (child r nm) mp md enc lf f (W64 0) (W64 0)
      $$ [lg dir metadata unsafeNoSync enti snapi Hencf locks Hls Hcap]
  · iunfold walPreIn
    iexists locks'
    iframe; iframe #
    ipureintro; exact he
  ihave #Hpbu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil $$ []
  · iPkgInit
  have hlen1 := congrArg List.length hys1
  have hlen2 := congrArg List.length hys2
  have hsyncOk := os.fileWI_preSyncOk (GF := GF) walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_Fdatasync
    f fd (child (child r (tmpName nm)) (walFileName 0 0)) (DFrac.own 1) (DFrac.own 1) (⟨i, false, true, lo, lk⟩ : OsFd) m2
    (zs2.map (fun c => ((0 : w8), c)))
  have hfit3 : ([] ++ ys1 ++ ys2 ++ pend2 ++
      snapFrame Mr (hash.crc32.crc32c (hash.crc32.crc32c 0#32 []) md) snapC0.model true).length ≤
      (createStream Mr md).length := by
    rw [hFr]
    simp only [List.length_append, List.length_nil] at hlen1 hlen2 ⊢; omega
  -- `SaveSnapshot.specPreNE` (the state `pre`, its errors witnessed)
  wp_apply ((walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_SaveSnapshotPreNE Mr)
    wl lg (child r nm) mp md enc lf f (W64 0) (W64 0) _ _
      (os.fileS f fd (child (child r (tmpName nm)) (walFileName 0 0)) (DFrac.own 1) (DFrac.own 1)
        (⟨i, false, true, lo, lk⟩ : OsFd) m2 (zs2.map (fun c => ((0 : w8), c))))
      (createStream Mr md).length ([] ++ ys1 ++ ys2) pend2
      (hash.crc32.crc32c (hash.crc32.crc32c 0#32 []) md) «$a0_ptr» snapC0.model true false
      (Or.inl (by simp [snapC0, WalSnapC.model])) hfit3 (by omega) hsyncOk
      (os.fileWI_preSeekOk f fd _ _ _ _ m2 _ _ (by have := createStream_room Mr md hMr hmd; omega)))
    $$ [HwsP] [Hpre Henc HW2 fp drop] as %serr3 ⟨%snapi', %enti', Hpre, fp, drop, %hse3, Hr3⟩
  · iexact HwsP
  · iframe; iframe #
  icases Hr3 with (⟨%he3, Henc, HS⟩ | ⟨%he3, %c3, %pend3, Henc, (⟨%a3, %b3, -, %hw3⟩ | ⟨%hw3, -⟩)⟩)
  rotate_left
  · exact absurd hNI hw3
  · exact absurd hNI hw3
  subst he3
  try wp_auto
  -- `syncDir(tmpdirpath)` (F-N1): `nm.tmp` fsynced, committing `J`'s entries (all below `mJ`)
  imod osNames_next R J _ _ _ CoPset.subseteq_top $$ Hsi HJr with ⟨HJr, #HlbJr⟩
  ihave ⟨Ho, #HlbO⟩ := crOut_logLb J (walFileName 0 0) _ _ x0 s0 i $$ Ho
  ihave #HlbJ0 := osLogLb_max (hJ.restrict J ((NameSet.except []).diff [walFileName 0 0])).next
    (x0 + 1) $$ [HlbJr HlbO]
  · iframe #
  icases (osPathS_frac R r e a' jr).1 $$ Hp with ⟨Hpe, Hpa⟩
  icases (osNames_join jr (.only [tmpName nm]) e b' hT3 hqq).2 $$ HT with ⟨HTe, HTb⟩
  ihave Hpc := osPathS_child R r (tmpName nm) (DFrac.own e) jr J hT3 (tmpName_nameOk hnmO) hJs.1
    $$ Hpe HTe
  icases osCallPerm_child R r (tmpName nm) _ jr 1 $$ Hpa Hperm with ⟨Hpa, Hperm⟩
  wp_apply walfs.go_etcd_io.etcd.server.v3.storage.wal.wp_syncDirNE (child r (tmpName nm)) R J (DFrac.own e) 1
    (max (hJ.restrict J ((NameSet.except []).diff [walFileName 0 0])).next (x0 + 1)) hfs hPt $$ [Hpc Hperm]
    as ⟨Hpc, Hperm, #Hcm1⟩
  · iframe; iframe #
  icases Fs.osPathS_unchild R r (tmpName nm) jr J e a' (tmpName_nameOk hnmO) $$ [Hpc Hpa]
    with ⟨%hT5, Hp, HTe, %-⟩
  · iframe
  icases osCallPerm_unchild R r (tmpName nm) _ jr 1 $$ Hp Hperm with ⟨Hp, Hperm⟩
  icases osNames_agree jr (.only [tmpName nm]) _ _ hT3 hT5 $$ HTb HTe with %he5
  subst he5
  ihave HT := (osNames_join jr (.only [tmpName nm]) e b' hT3 hqq).1 $$ [HTe HTb]
  · iframe
  try wp_auto
  have hm2c : m2.cut = none := by
    rw [hgrow.1]; simp [Fs.newMeta, initMeta, newFile, OsFile.ofBytes, OsFile.ofDisk]
  have hout : [] ++ ys1 ++ ys2 ++ pend2 ++
      snapFrame Mr (hash.crc32.crc32c (hash.crc32.crc32c 0#32 []) md) snapC0.model true = createStream Mr md := by
    rw [hFr]
    simp only [List.nil_append] at hys1 ⊢
    rw [show ys1 ++ ys2 ++ pend2 = ys1 ++ (ys2 ++ pend2) by simp, hys2, ← List.append_assoc, hys1]
  isimp only [hout] at HS
  obtain ⟨hs1, hs2⟩ := hse3
  obtain rfl : snapi' = W64 0 := by rcases hs1 with h | h <;> rw [h] <;> rfl
  obtain rfl : enti' = W64 0 := by rcases hs2 with h | h <;> rw [h] <;> rfl
  imod osNames_restrict_next R J _ _ _ CoPset.subseteq_top $$ Hsi HJr with ⟨HJr, %hnext⟩
  imod WalFs.splitTmpOffline R J (walFileName 0 0) hJ hJs.2 (walNameP_walFileName 0 0)
    $$ Hsi HJr with ⟨Hrest, %ht, Ht0, %htnone⟩

  ihave Hnames : offlineNames J i $$ [Ho Hrest]
  · let N := (NameSet.except []).diff [walFileName 0 0]
    let M := N.diff [pipeTmp 0]
    have hsub : ∀ b, M.Mem b → N.Mem b := fun b hb => ((NameSet.mem_diff _ _ _).1 hb).1
    have hle := hnext M hsub
    isimp only [crOut] at Ho
    icases Ho with ⟨-, -, Hf0⟩
    iunfold offlineNames
    iexists _, (hJ.restrict J N).restrict J M
    iframe Hf0 Hrest
    isplitr
    · simp [NamesH.next, NamesH.log]
      iapply osCommitLb_le (x0 + 1) (Nat.le_max_right _ _) $$ Hcm1
    isplitr
    · ipureintro; simp [NamesH.log]
    isplitr
    · iapply osCommitLb_le _ (Nat.le_trans hle (Nat.le_max_left _ _)) $$ Hcm1
    ipureintro
    apply GMap.ext
    intro b
    simp [NamesH.restrict, hJs.2, restrictN, GMap.lookup_filter]

  -- Only the first temporary file can be reached before the offline close.
  icases walPreIn_offlineDir wl (child r nm) _ _ _ _ _ _ _ _ $$ Hpre with ⟨HdirOffline, Hpre⟩
  try wp_auto
  ihave Hpre := Hpre $$ HdirOffline
  wp_apply go_etcd_io.etcd.server.v3.storage.wal.WAL.renameWAL.wp_proofOffline
    R jr J old r nm (e + a') hT3 hb hold ht wl lg mp md enc lf f (W64 0) (W64 0)
    hnmO (by omega) hJs.1 hdst hem htnone hfs hPr hPt hPd hpf
    $$ [Hp Hperm HT Hb Hold Ht0 Hpre fp dirFile]
    as ⟨%a, %hT, %x, %hht, Hp, Hperm, Htmp, #Hlb, Hpre, Hpub⟩
  · iframe; iframe #
  have hrfit := hPr
  have hnm := hnmO
  create_sync_offline wl
  iapply HΦ
  iexists i
  isplitl [Hpre state drop Henc HS Hlks]
  · iunfold offlineSegment
    iexists enc, lf, f, fd, lo, lk, m2, zs2
    iframe
    ipureintro
    have hpe0 : Fs.pageEnd 0 = 0 := by unfold Fs.pageEnd; rfl
    have hzp : ZeroPg m2 := hzp2 ⟨trivial, ⟨0, by simp [Fs.newMeta, initMeta, newFile, OsFile.ofBytes,
      OsFile.ofDisk, hpe0], by simp [Fs.newMeta, initMeta, newFile, OsFile.ofBytes, OsFile.ofDisk],
      by simp [Fs.newMeta, initMeta, newFile, OsFile.ofBytes, OsFile.ofDisk, hpe0]⟩⟩
    exact ⟨hfi.1, hmaps2, hm2s, by simp [hzs2, hnm0], hm2c, hzp⟩
  iexists J, a, hT, x
  iframe
  iframe #
  ipureintro; exact hht

end Perennial.EtcdGrove

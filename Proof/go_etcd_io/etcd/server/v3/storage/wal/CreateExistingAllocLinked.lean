/- In the single-segment restore path there is no cut. The pipeline
allocates only 0.tmp, under the full name claim of that file. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateExistingTmpLinked
public import Proof.fmt.SprintfTmp

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [go.Semantics] [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- The pipeline's locked, preallocated file, including its full name claim. -/
def WalFs.fileOffline (j : Ino) (dir : GoString) (lf : Loc) : IProp GF :=
  iprop(∃ (f : Loc) (fd : w64) (i : Ino) (m : OsMeta) (h : NamesH) (lo lk : Option Bool),
    fileutil.lockedFile lf f ∗ os.ownFile f fd (child dir (pipeTmp 0)) (DFrac.own 1) ∗
    os.ownOff f (W64 0) ∗ osFd fd (DFrac.own 1) ⟨i, false, true, lo, lk⟩ ∗
    fdLocks fd ⟨i, false, true, lo, lk⟩ ∗
    osMeta i (DFrac.own 1) m ∗ osZerosA i 0 m.size (DFrac.own 1) ∗
    osNames j (.only [pipeTmp 0]) (DFrac.own 1) h ∗
    ⌜0 ≤ fd.toInt ∧ m.maps = ∅ ∧ h.cur !! pipeTmp 0 = some (.file i) ∧
      m.cut = none ∧ m.lo ≤ m.size ∧ m.size % 8 = 0 ∧ m.size ≤ 0xffffffff000 ∧ ZeroPg m⌝)

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem go_etcd_io.etcd.server.v3.storage.wal.filePipeline.alloc.wp_proofOffline [HasExt reflectExt]
    (fp : Loc) (R : Roots) (dir : GoString) (dq : DFrac) (j : Ino) (h : NamesH) (qc : Qp)
    (hcur : h.cur !! pipeTmp 0 = none) (hfs : FsNoErr)
    (hpf : PathFits (child dir (pipeTmp 0))) (hlen : dir.length < 2 ^ 60) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
       osInv ∗ osSharedInv R ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.filePipeline go!"dir" fp ↦□ dir ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.filePipeline go!"size" fp ↦□ W64 64000000 ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.filePipeline go!"count" fp ↦ W64 0 ∗
       osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
       osNames j (.only [pipeTmp 0]) (DFrac.own 1) h }}
      (App (Val (fp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.filePipeline.ty
        @!! go!"alloc")) (Val #()))
    {{ (lf : Loc), RET (PairV #lf #interface.nil);
       osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗ fileOffline j dir lf }} := by
  wp_start as ⟨#Hos, #Hsi, #Hdir, #Hsz, Hcnt, Hp, Hperm, Hc⟩
  ihave %hclean := osPathS_cleanAbs R dir dq j $$ Hp
  try wp_auto
  wp_apply wp_slice_literal (V := GoInterface)
    [interface.mkOk go.int #(BitVec.srem (W64 0) (W64 2))]
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  try wp_auto
  wp_apply fmt.wp_SprintfTmp _ _ _ $$ [$Hasl] as %nm ⟨-, %hnm⟩
  have hnm' : nm = pipeTmp 0 := hnm.trans (pipeTmp_sprintf 0 (by decide))
  subst hnm'
  try wp_auto
  wp_apply wp_slice_literal (V := GoString) [dir, pipeTmp 0]
  isplitr
  · ipureintro; rfl
  iintro %jsl ⟨Hjsl, -⟩
  try wp_auto
  wp_apply walfs.filepath.wp_Join _ [dir, pipeTmp 0] _ (by
    have : (pipeTmp 0).length = 5 := rfl
    simp [this, _root_.Perennial.strings.joinMax]; omega) $$ [$Hjsl] as %pth ⟨%hpth, -⟩
  rw [join_child hclean (pipeTmp_nameOk 0)] at hpth
  subst hpth
  try wp_auto
  wp_apply wp_createTmpOffline R dir dq j (pipeTmp 0) h qc (pipeTmp_nameOk 0) hcur hfs hpf
    $$ [$Hos $Hpkg $Hsi $Hp $Hperm $Hc] as
      %lf ⟨Hp, Hperm, %f, %fd, %i, %h', %lo, %lk, #Hlf, Hf, Hoff, Hfd, Hlks, Htr, Hn, %hfi⟩
  try wp_auto
  iunfold fileutil.lockedFile at Hlf
  iStructNamed Hlf
  wp_auto
  iunfold trFile at Htr
  icases Htr with ⟨%m, %xs, Hm, -, -, %hm⟩
  obtain ⟨-, hm0, hmaps, hcut0, hlo0, hzf0, hzp0⟩ := hm
  have hm0 := hm0 trivial
  obtain ⟨hfd, hnow⟩ := hfi
  wp_apply walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_Preallocate f fd (child dir (pipeTmp 0))
    (DFrac.own 1) (DFrac.own 1) (⟨i, false, true, lo, lk⟩ : OsFd) m (W64 0) (W64 64000000) true
    hfd rfl hmaps (by decide) (by decide) (by decide) (by decide) (fun _ => by rw [hm0]; omega)
    $$ [$Hos $Hf $Hoff $Hfd Hm] as %e ⟨Hf, Hoff, Hfd, -, Hpost⟩
  · iapply (show osMeta (GF := GF) i (DFrac.own 1) m ⊢
      osMeta (⟨i, false, true, lo, lk⟩ : OsFd).ino (DFrac.own 1) m from .rfl) $$ Hm
  simp only [preallocPost, ite_true]
  icases Hpost with ⟨%w, %hw, Hg⟩
  have he : e = interface.nil := Classical.byContradiction fun hn => hw.2.2.2 hn hfs.on
  subst e
  iunfold preGrown at Hg
  icases Hg with ⟨%m', %hm', Hm', Hz⟩
  rw [hm0, Nat.sub_zero]
  try wp_auto
  iapply HΦ
  iframe Hp Hperm
  iunfold fileOffline
  iexists f, fd, i, m', h', lo, lk
  iunfold fileutil.lockedFile
  iframe
  isplitl []
  · iexact Hlf
  isplitl [Hz]
  · rw [hm'.1]; iexact Hz
  ipureintro
  refine ⟨hfd, hm'.2.1.trans hmaps, hnow, hm'.2.2.2.1.1.trans hcut0, hm'.2.2.2.1.2.1 (by omega), ?_, ?_,
    hm'.2.2.2.2 ⟨rfl, hzp0 trivial⟩⟩
  all_goals rw [hm'.1, hw.2.2.1 rfl] <;> decide

end Perennial.EtcdGrove

/- Restore checks the existing data directory before creating member.
A claim covering every name rules out any unobserved entry. -/
module

public import Perennial.Proof.sort.Link
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir
public import Proof.errors.IsPathErrnoTerm
public import Proof.internal.filepathlite.IsPathSeparator
public import Proof.internal.filepathlite.Ext
public import Proof.path.filepath.Ext

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs
open _root_.Perennial.go_etcd_io.etcd.client.pkg.v3

set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go.BasicIntoValInj] [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

theorem wp_DirEmpty (d : GoString) (R : Roots) (j : Ino) (qp : Qp) (h : NamesH)
    (hempty : h.cur = ∅) (hne : FsNoErr) (hfit : PathFits d) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
       osInv ∗ osSharedInv R ∗ osPathS R d (DFrac.own qp) j ∗ osCallPerm (callKey R d) 1 ∗
       osNames j (.except []) (DFrac.own 1) h }}
      (App (Val (@! fileutil.DirEmpty)) (Val #d))
    {{ RET #true; osPathS R d (DFrac.own qp) j ∗ osCallPerm (callKey R d) 1 ∗
       osNames j (.except []) (DFrac.own 1) h }} := by
  wp_start as ⟨#Hi, #Hsi, Hp, Hperm, Hn⟩
  wp_auto
  wp_apply go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.wp_proof
      _root_.Perennial.sort.wp_Strings
      (filepath.Ext.wp_proof (filepathlite.Ext.wp_proof filepathlite.IsPathSeparator.wp_proof))
      errors.IsPathErrnoTerm.wp_proof d slice.nil [] []
      (DFrac.own 1) R j (DFrac.own qp) 1 (.except []) (DFrac.own 1) h rfl
      $$ [Hp Hperm Hn] as %r %e ⟨Hp, Hperm, Hn, -, Hres⟩
  · iframe
    isplitl []; iassumption
    isplitl []; iassumption
    isplitl []; iassumption
    isplitl []
    · iapply ownSlice_nil
    iapply BigSepL.bigSepL_nil.2
    iempintro
  icases Hres with (⟨%names, %rs, %hrd, Hr⟩ | ⟨%he, -⟩)
  · obtain ⟨rfl, -, hnm, -, srt, hperm, -, hrs⟩ := hrd
    have hnames : names = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro b hb
      have := (hnm b (by simp [NameSet.Mem])).2 hb
      simp [hempty] at this
    subst names
    have hsrt : srt = [] := (List.Perm.nil_eq hperm).symm
    subst srt
    simp only [fileutil.optsExt, List.foldl_nil, ↓reduceIte] at hrs
    subst rs
    ihave %hl := ownSlice_len _ _ _ $$ Hr
    have hr0 : r.len = W64 0 := by simp at hl; word
    rw [hr0]
    wp_auto
    iapply HΦ
    iframe
  · exact absurd ⟨hne.on, hfit, hne.on⟩ he.2

end Perennial.EtcdGrove.restore

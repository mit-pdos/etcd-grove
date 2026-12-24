/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/preallocExtend.lean`.
-/
module

public import Proof.errors.ErrReadable
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtend
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtendTrunc
public import Spec.os.File__Fd
public import Proof.syscall.FileOps
public import Perennial.Proof.errors.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtend.wp_proof
    (wp_Fd : os.File.Fd.spec (GF := GF) (hG := hG))
    (wp_trunc : go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtendTrunc.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtend.spec (GF := GF) (hG := hG) := by
  intro f fd name dqf dq d m o sz hfd hwr hmaps ho0 ho1 hsz0 hsz1 hle
  wp_start as ⟨#Hinv, #Herrs, Hf, Ho, Hfd, Hm⟩
  wp_auto
  wp_apply wp_Fd f fd name dqf $$ Hf as Hf
  have htg : max m.size ((W64 0).toNat + sz.toNat) = sz.toNat := by
    rw [show (W64 0).toNat = 0 from rfl]; omega
  wp_apply syscall.Fallocate.wp_proofGrow fd (W64 0) sz dq d m hwr (by decide) hsz0
    $$ [Hfd Hm] as %e ⟨Hfd, %n, Hr, %hwit⟩
  · iframe; iframe Hinv; rw [htg]; iapply mcellsAny_empty (GF := GF) _ hmaps
  have htg' : max m.size (0 + sz.toNat) = sz.toNat := by omega
  have hwit' : e ≠ 0 → ¬ FsNoErrIno := fun he => by
    rcases hwit he with h | h
    · exact h
    · exfalso; rw [htg] at h; unfold maxBytes at h
      have := BitVec.toInt_eq_toNat_cond sz; split at this <;> omega
  by_cases he : e = 0
  · subst he
    icases Hr with (⟨-, Hd⟩ | ⟨%hne, -⟩)
    rotate_left
    · exact absurd rfl hne
    rw [show errnoErr (0 : w64) = interface.nil from ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    wp_auto
    iapply HΦ
    iframe
    isplitl []
    · iapply errReadableOrNil_nil
    iexists sz.toNat
    isplitr
    · ipureintro; exact ⟨hle, Nat.le_refl _, fun _ => rfl, fun h => absurd rfl h⟩
    have hp : rsDone (GF := GF) false d.ino (max m.size (0 + sz.toNat)) (max m.size (0 + sz.toNat)) m n ⊢
        preGrown (GF := GF) d.ino m sz.toNat (interface.nil = interface.nil ∧ m.ZeroPg) := by
      have := rsDone_preGrown (GF := GF) (tr := false) d.ino (max m.size (0 + sz.toNat))
        (max m.size (0 + sz.toNat)) m n (interface.nil = interface.nil ∧ m.ZeroPg) (Or.inr rfl)
        (Nat.le_max_right _ _) (fun h => OsMeta.zeroPg_rsPost_false h.2 _ _ (Nat.le_max_left _ _)
          (Nat.le_refl _))
      rw [htg'] at this ⊢; exact this
    iapply hp $$ Hd
  icases Hr with (⟨%h0, -⟩ | ⟨-, Hr⟩)
  · exact absurd h0 he
  have hne := hwit' he
  ihave Hg : ∃ w0, ⌜m.size ≤ w0 ∧ w0 ≤ sz.toNat⌝ ∗ preGrown (GF := GF) d.ino m w0 False $$ [Hr]
  · icases Hr with (Hu | ⟨%w, %hw, Hd⟩)
    · iexists m.size
      isplitr
      · ipureintro; exact ⟨Nat.le_refl _, hle⟩
      iapply rsUndone_preGrown $$ Hu
    · iexists w
      isplitr
      · ipureintro; omega
      iapply rsDone_preGrown (hsz := Or.inl hw.1) (hle := by omega) (hZ := False.elim) $$ Hd
  icases Hg with ⟨%w0, %hw0, Hg⟩
  have hneE : errnoErr e = interface.ok ⟨syscall.Errno.ty, #e⟩ := if_neg he
  icases os.ownFile_errnoOk f fd name _ $$ Hf with ⟨Hf, #Hsys⟩
  ihave #Hrd : errReadableOrNil (GF := GF) (interface.ok ⟨syscall.Errno.ty, #e⟩) $$ []
  · rw [← hneE]; iapply errReadableOrNil_of; iapply (errReadable_errnoErr e he); iexact Hsys
  rw [show errnoErr e = interface.ok ⟨syscall.Errno.ty, #e⟩ from if_neg he]
  wp_auto
  ihave #Htree := errno_errTree (GF := GF) e
  wp_apply errors.wp_AsType (· = interface.ok ⟨syscall.Errno.ty, #e⟩)
      (interface.ok ⟨syscall.Errno.ty, #e⟩) (T' := w64) (T := syscall.Errno.ty) as %v' %b -
  · iframe Htree; ipureintro; rfl
  cases b
  · wp_auto
    iapply HΦ
    iframe Hf Ho Hfd Hrd
    iexists w0
    isplitr
    · ipureintro; exact ⟨hw0.1, hw0.2, fun h => (by cases h), fun _ => hne⟩
    iapply preGrown_mono _ _ _ (fun h => by cases h.1) $$ Hg
  · wp_auto
    by_cases h95 : v' = W64 95
    · subst h95
      wp_auto
      icases (preGrown_unfold _ _ _ _).1 $$ Hg with ⟨%m1, %hm1, Hm1, Hz⟩
      obtain ⟨rfl, hmm, hcz1, hg1⟩ := hm1
      wp_apply wp_trunc f fd name dqf dq d m1 o sz hfd hwr (hmm.trans hmaps) ho0 ho1 (by omega)
          hsz1 hw0.2 $$ [Hf Ho Hfd Hm1] as %err ⟨Hf, Ho, Hfd, #Hrd2, %w, %hw, Hg'⟩
      · iframe; iexact Hinv
      iapply HΦ
      iframe Hf Ho Hfd Hrd2
      iexists w
      isplitr
      · ipureintro; exact ⟨by omega, hw.2.1, hw.2.2, fun _ => hne⟩
      iapply preGrown_mono _ _ _ (Z := err = interface.nil ∧ m1.ZfGe) (fun h => ⟨h.1, hg1.1.2.2 h.2.zfGe⟩)
      iapply preGrown_trans d.ino m m1 w _ hw0.1 hw.1 hmm hcz1 hg1.1 $$ [Hz Hg']
      iframe
    · try rw [decide_eq_false h95]
      try wp_auto
      by_cases h4 : v' = W64 4
      · subst h4
        wp_auto
        icases (preGrown_unfold _ _ _ _).1 $$ Hg with ⟨%m1, %hm1, Hm1, Hz⟩
        obtain ⟨rfl, hmm, hcz1, hg1⟩ := hm1
        wp_apply wp_trunc f fd name dqf dq d m1 o sz hfd hwr (hmm.trans hmaps) ho0 ho1 (by omega)
            hsz1 hw0.2 $$ [Hf Ho Hfd Hm1] as %err ⟨Hf, Ho, Hfd, #Hrd2, %w, %hw, Hg'⟩
        · iframe; iexact Hinv
        iapply HΦ
        iframe Hf Ho Hfd Hrd2
        iexists w
        isplitr
        · ipureintro; exact ⟨by omega, hw.2.1, hw.2.2, fun _ => hne⟩
        iapply preGrown_mono _ _ _ (Z := err = interface.nil ∧ m1.ZfGe) (fun h => ⟨h.1, hg1.1.2.2 h.2.zfGe⟩)
        iapply preGrown_trans d.ino m m1 w _ hw0.1 hw.1 hmm hcz1 hg1.1 $$ [Hz Hg']
        iframe
      · try rw [decide_eq_false h4]
        wp_auto
        iapply HΦ
        iframe Hf Ho Hfd Hrd
        iexists w0
        isplitr
        · ipureintro; exact ⟨hw0.1, hw0.2, fun h => (by cases h), fun _ => hne⟩
        iapply preGrown_mono _ _ _ (fun h => by cases h.1) $$ Hg

end proof

end EtcdGrove
end Perennial

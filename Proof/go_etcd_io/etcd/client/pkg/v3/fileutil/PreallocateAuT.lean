/-
The proof of `Preallocate.specAuT` (`PreallocateAuT.lean`): `PreallocateAu.lean`'s, extending, with the error's tree
(`preallocExtend.specAuT`).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.PreallocateAuT
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtendAuT

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.Preallocate.wp_proofAuT
    (wp_ext : go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtend.specAuT (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.Preallocate.specAuT (GF := GF) (hG := hG) := by
  intro f fd name dqf dq d m o sz K P hfd hwr hmaps ho0 ho1 hsz0 hsz1 hle hP
  wp_start as ⟨#Hinv, #Herrs, Hf, Ho, Hfd, Hm, HK, #Hfs, #Hts⟩
  wp_auto
  by_cases hz : sz = W64 0
  · subst hz
    wp_auto
    iapply HΦ
    iframe Hf Ho Hfd HK
    ihave #Hk := (osErrKnown_nil (GF := GF))
    iframe Hk
    have h0 : m.size = 0 := by have := hle; simp at this; omega
    simp only [preallocPostH, ↓reduceIte]
    iexists m.size
    isplitr
    · ipureintro; simp [h0]
    iapply preGrownH_same _ _ _ (fun h => h.2) $$ Hm
  have hpos : 0 < sz.toInt := by
    rcases Int.lt_or_eq_of_le hsz0 with h | h
    · exact h
    · exfalso; apply hz; apply BitVec.eq_of_toInt_eq; rw [← h]; rfl
  rw [decide_eq_false hz]
  wp_auto
  wp_apply wp_ext f fd name dqf dq d m o sz K P hfd hwr hmaps ho0 ho1 hpos hsz1 hle hP
    $$ [Hf Ho Hfd Hm HK] as %err ⟨Hf, Ho, Hfd, HK, %w, %hw, Hg, #Hk⟩
  · iframe
    isplitl []
    · iexact Hinv
    isplitl []
    · iexact Herrs
    isplitl []
    · iexact Hfs
    iexact Hts
  iapply HΦ
  iframe Hf Ho Hfd HK Hk
  simp only [preallocPostH, ↓reduceIte]
  iexists w
  iframe
  ipureintro; exact hw

end proof

end EtcdGrove
end Perennial

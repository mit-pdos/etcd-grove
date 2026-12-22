/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/RemoveMatchFile.lean`, over `Exist`,
`os.Stat.wp_proofDirS`, `ReadDir` and `fmt.ErrorfStrs.spec`. Lean-first (claim #34, stage 4).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir
public import Spec.fmt.ErrorfStrs
public import Proof.os.StatS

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
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os_sem : os.Assumptions]

/-- `os.Stat` of a directory, its result dropped (the form `fileutil.Exist.spec` takes). -/
theorem wp_statDir_errRM (p : GoString) (R : Roots) (J : Ino) (dq : DFrac) (qc : Qp) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.Stat)) (Val #p))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R p dq J ∗
        osCallPerm (callKey R p) qc }} := by
  iintro %Φ Hpre HΦ
  wp_apply os.Stat.wp_proofDirS p R J dq qc $$ Hpre as %fi %err ⟨Hp, Hperm, -⟩
  iapply HΦ
  iframe

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile.wp_proof
    (wp_Exist : go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_ReadDir : go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile.spec (GF := GF) (hG := hG) := by
  intro lg d mf R j dq qc dqn h
  wp_start as ⟨#Hlg, #Hinv, #Hsi, Hp, Hperm, Hn, #Hmf⟩
  wp_auto
  ihave %hlgnn := zapLoggerOk_ne_null lg $$ Hlg
  simp only [hlgnn, decide_false]
  wp_auto
  wp_apply wp_Exist d _ _ (wp_statDir_errRM d R j dq qc) $$ [Hp Hperm] as %b ⟨%err, %hb, Hp, Hperm⟩
  · iframe; isplitl [] <;> iassumption
  subst hb
  by_cases he : err = GoInterface.nil
  rotate_left
  · rw [decide_eq_false he]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_apply wp_Errorf _ _ [interface.ok (interface.mk go.string #d)] _ $$ [Hsl] as %e ⟨-, -, -⟩
    · iframe
      iapply (BigSepL.bigSepL_singleton (Φ := fun _ a => fmt.strArgOk (GF := GF) a)).2
      unfold fmt.strArgOk
      ileft; ipureintro; exact Or.inl (argWf_string _)
    try wp_auto
    iapply HΦ
    iframe
  rw [decide_eq_true he]
  wp_auto
  wp_apply wp_ReadDir d slice.nil [] [] (DFrac.own 1) R j dq qc (.except []) dqn h rfl
      $$ [Hp Hperm Hn]
  · iframe
    isplitl []; iassumption
    isplitl []; iassumption
    isplitl []; iassumption
    isplitl []
    · iapply ownSlice_nil
    iapply BigSepL.bigSepL_nil.2
    iempintro
  iintro %r %e ⟨Hp, Hperm, Hn, -, Hres⟩
  icases Hres with (⟨%names, %rs, %hrd, Hr⟩ | ⟨%he', -⟩)
  · obtain ⟨rfl, -, hnm, -, hout⟩ := hrd
    obtain ⟨srt, hperm, -, hrs⟩ := hout
    simp only [fileutil.optsExt, List.foldl_nil, ↓reduceIte] at hrs
    have hrs' : srt = rs := by first | exact hrs | exact hrs.symm
    subst hrs'
    -- (2026-12-09, G-S7c item 2) every listed name is present, so `matchFunc` rejects it
    have hsome : ∀ v ∈ srt, (h.cur !! v).isSome := fun v hv => by
      have hmem : v ∈ names := by
        first
          | exact (List.Perm.mem_iff hperm).2 hv
          | exact (List.Perm.mem_iff hperm).1 hv
      exact (hnm v (by simp [NameSet.Mem])).2 hmem
    ihave %Hrl := ownSlice_len _ _ _ $$ Hr
    wp_auto
    ihave IH : iprop(∃ (k : w64) (vv : GoString),
        "i" ∷ i_ptr ↦ k ∗ "fileName" ∷ fileName_ptr ↦ vv ∗ "Hr" ∷ r ↦* srt ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.nat k ≤ srt.length⌝) $$ [i fileName Hr]
    · iexists W64 0, _
      simp only [named]
      iframe
      ipureintro; simp
    wp_for IH
    obtain ⟨Hk0, Hkl⟩ := Hk
    wp_if_destruct
    · have hkl : sint.nat k < srt.length := by
        have : sint.Z k < sint.Z r.len := Hif
        word
      try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hk0, by word⟩)]
      obtain ⟨v, hv⟩ : ∃ v, srt[sint.nat k]? = some v := ⟨_, List.getElem?_eq_getElem hkl⟩
      wp_apply wp_load_slice_index r (sint.Z k) srt (DFrac.own 1) v Hk0 $$ [Hr] as Hr
      · iframe; ipureintro; exact hv
      try wp_auto
      have hvs : (h.cur !! v).isSome := hsome v (List.mem_of_getElem? hv)
      ihave Hm := Hmf $$ %v %hvs
      wp_apply Hm as %b %hb
      subst hb
      try wp_auto
      wp_for_post
      iframe
      iexists k + W64 1, v
      simp only [named]
      iframe
      ipureintro; constructor <;> word
    · try wp_auto
      iapply HΦ
      iframe
  · cases e with
    | nil => exact absurd rfl he'.1
    | ok e =>
      wp_auto
      iapply HΦ
      iframe

end proof

end EtcdGrove
end Perennial

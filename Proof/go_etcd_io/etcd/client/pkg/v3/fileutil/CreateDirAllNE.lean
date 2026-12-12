/- Lean-first (no Rocq counterpart).

The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/CreateDirAllNE.lean`: `TouchDirAll.lean`'s
`CreateDirAll.wp_proof` where the file system cannot fail: `TouchDirAll` of the absent name answers `nil`
(`TouchDirAll.specAbsentNE`, the caller lending itself the other halves, `osNamesLendMk_own`), and `ReadDir`
of the new directory answers `nil` (its error arm carries `¬ (FsNoErrOn (· = d) ∧ PathFits d ∧ FsNoErrIno)`)
with no name (the directory's whole claim is empty).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.CreateDirAllNE
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAllAbsentNE
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAllLemmas
public import GooseLang.Ext.Fs.TreeSharedCoh
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir
public import Proof.os.NamesLend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [bivi : go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os_sem : os.Assumptions]

theorem fileutil.CreateDirAll.wp_proofNE (hT : fileutil.TouchDirAll.specAbsentNE (GF := GF))
    (wp_ReadDir : go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.spec (GF := GF) (hG := hG)) :
    fileutil.CreateDirAll.specNE (GF := GF) := by
  intro lg R jp d parent name qp h hd hname hlen hnone hNE hfitP hfitD hfitT
  wp_start as ⟨#Hlg, #Hinv, #Hsi, #Hab, Hp, Hperm, Hn⟩
  wp_auto
  -- the caller lends itself the other halves (`osNamesLendMk_own`), and joins them back
  imod osNames_restrictCur R jp (.only [name]) _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hc⟩
  icases (osNames_join jp _ _ _ h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hq, Hr⟩
  ihave #HLm := osNamesLendMk_own (GF := GF) jp (.only [name]) (1 : Qp).half name (by simp [NameSet.Mem])
  wp_apply hT lg R jp d parent name qp (1 : Qp).half (1 : Qp).half h
      (fun h' => iprop(osNames jp (.only [name]) (DFrac.own (1 : Qp).half) h' ∗
        ⌜restrictN (.only [name]) h'.cur = h'.cur⌝))
      (fun J hJ => osNames J (.except []) (DFrac.own (1 : Qp).half) hJ) hd hname hlen hnone
      (Qp.half_add_half 1) hNE hfitT
    $$ [Hp Hperm Hq Hr] as ⟨Hp, Hperm, %h', %hJ, %J, %n, Hq, ⟨Hr, -⟩, %hf, HJq, HJr, #Hc⟩
  · iframe; iframe #; ipureintro; exact hc
  ihave Hn := (osNames_join jp _ _ _ h' (Qp.half_add_half 1)).1 $$ [Hq Hr]
  · iframe
  subst hd
  ihave HJ := (osNames_join J (.except []) _ _ hJ (Qp.half_add_half 1)).1 $$ [HJq HJr]
  · iframe
  (try wp_auto)
  obtain ⟨ε, a', b', hqd, hqq⟩ := os.qp_common qp 1
  subst hqd
  icases (osPathS_frac R parent ε a' jp).1 $$ Hp with ⟨Hpe, Hpa⟩
  icases (osNames_join jp (.only [name]) ε b' h' hqq).2 $$ Hn with ⟨Hne, Hnb⟩
  ihave Hpc := osPathS_child R _ name (DFrac.own ε) jp J h' hname hf.1 $$ Hpe Hne
  icases osCallPerm_child R parent name _ jp 1 $$ Hpa Hperm with ⟨Hpa, Hperm⟩
  wp_apply wp_ReadDir (child parent name) slice.nil [] [] (DFrac.own 1) R J (DFrac.own ε) 1 (.except [])
      (DFrac.own 1) hJ rfl $$ [Hpc Hperm HJ]
  · iframe
    isplitl []; iassumption
    isplitl []; iassumption
    isplitl []; iassumption
    isplitl []
    · iapply ownSlice_nil
    iapply BigSepL.bigSepL_nil.2
    iempintro
  iintro %r %e ⟨Hpc, Hperm, HJ, -, Hres⟩
  icases Fs.osPathS_unchild R _ name jp J ε a' hname $$ [Hpc Hpa] with ⟨%h'', Hp, Hne, %-⟩
  · iframe
  icases osCallPerm_unchild R parent name _ jp 1 $$ Hp Hperm with ⟨Hp, Hperm⟩
  icases osNames_agree jp (.only [name]) _ _ h'' h' $$ Hne Hnb with %he
  subst he
  ihave Hn := (osNames_join jp (.only [name]) ε b' h'' hqq).1 $$ [Hne Hnb]
  · iframe
  icases Hres with (⟨%names, %rs, %hrd, Hr⟩ | ⟨%he, -⟩)
  · obtain ⟨rfl, -, hnm, -, hout⟩ := hrd
    have hnames : names = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro b hb
      have := (hnm b (by simp [NameSet.Mem])).2 hb
      rw [hf.2.2.2.1] at this; simp at this
    subst hnames
    obtain ⟨srt, hperm, -, hrs⟩ := hout
    have hsrt : srt = [] := (List.Perm.nil_eq hperm).symm
    subst hsrt
    simp only [fileutil.optsExt, List.foldl_nil, ↓reduceIte] at hrs
    subst hrs
    ihave %hl := ownSlice_len _ _ _ $$ Hr
    have hr0 : r.len = W64 0 := by simp at hl; word
    wp_auto
    rw [hr0]
    wp_auto
    iapply HΦ
    iframe
    iexists n
    iframe
    isplitl []
    · ipureintro; exact ⟨hf.1, hf.2.2.1, hf.2.2.2.1⟩
    iexact Hc
  · exact absurd ⟨hNE.on, hfitD, hNE.on⟩ he.2

end proof

end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).

The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/TouchDirAllAbsentNE.lean`: `TouchDirAll.lean`'s
`touchAbsent` where the file system cannot fail. The first loop stops at `parent` (`Exist(parent)` answers
`true`: `os.Stat.wp_proofDirSW`'s witness), so the one directory collected is `d` and the second loop syncs
`parent` once (`syncDir.specNE`); `MkdirAll` (`os.MkdirAll.specSNE`) and the probe (`IsDirWriteable.specNE`)
answer `nil`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAllAbsentNE
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableNE
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.syncDirNE
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Spec.os.MkdirAllNE
public import Spec.path.filepath.Clean
public import Spec.path.filepath.Dir
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchLemmas
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableLemmas
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAllLemmas
public import GooseLang.Ext.Fs.TreeSharedCoh
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir
public import Proof.os.NamesLend
public import Proof.os.StatNE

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

theorem fileutil.TouchDirAll.wp_proofAbsentNE
    (wp_Exist : go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Clean : filepath.Clean.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_MkdirAll : os.MkdirAll.specSNE (GF := GF) (hG := hG))
    (wp_IsDirWriteable : go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specNE (GF := GF) (hG := hG))
    (hSync : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specNE (GF := GF) (hG := hG))
    (hStatAbove : os.Stat.specAboveRoot (GF := GF) (hG := hG)) :
    fileutil.TouchDirAll.specAbsentNE (GF := GF) := by
  intro lg R jp d parent name qp q r h Ld LdJ hd hname hlen hnone hqr hNE hfitT
  have hfitD : PathFits d := pathFits_of_child hfitT
  have hfitP : PathFits parent := by subst hd; exact pathFits_of_child hfitD
  wp_start as ⟨#Hlg, #Hinv, #Hsi, #Hab, Hp, Hperm, Hn, HLd, #HLm⟩
  wp_auto
  ihave %hlgnn := zapLoggerOk_ne_null lg $$ Hlg
  simp only [hlgnn, decide_false, Bool.not_false]
  wp_apply Assert.wp_proofTrue as -
  subst hd
  icases osPathS_cleanAbs_keep R parent _ jp $$ Hp with ⟨Hp, %hclean⟩
  wp_apply wp_Exist (child parent name) _ _
    (os.Stat.wp_proofAbsentS parent name R jp (.only [name]) (DFrac.own qp) (DFrac.own q) h 1 hname
      (by simp [NameSet.Mem]) hnone) $$ [Hp Hn Hperm] as %b ⟨%err, %hb, Hp, Hn, Hperm, %herr⟩
  · iframe; isplitl [] <;> iassumption
  simp only [herr, decide_false] at hb
  subst hb
  wp_auto
  wp_apply wp_Clean (child parent name)
  iintro %cl %hcl
  rw [abs_child hclean hname] at hcl
  subst hcl
  iunfold osPathS at Hp
  icases Hp with ⟨%rt, %j0, %cs, %hpp, Hs⟩
  obtain ⟨hR, hm, hcs, hpar⟩ := hpp
  obtain ⟨rcs, hrcs, hrcsok, hr⟩ := (hR.2.2 _ hm).1
  subst hr hpar
  have hkn : callKey R (child (joinPath (joinPath [] rcs) cs) name) = callKey R (joinPath [] rcs) := by
    rw [← joinPath_snoc]; exact callKey_joinPath hR hm _
  have hkey : callKey R (joinPath (joinPath [] rcs) cs) = callKey R (joinPath [] rcs) := callKey_joinPath hR hm cs
  rw [hkey]
  wp_auto
  obtain ⟨full, hfull⟩ : ∃ full, full = (rcs ++ cs) ++ [name] := ⟨_, rfl⟩
  have hfok : ∀ c ∈ full, NameOk c := by
    intro c hc
    subst hfull
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | rfl
    · exact hrcsok c hc
    · exact hcs c hc
    · exact hname
  have hflen : full.length = (rcs ++ cs).length + 1 := by subst hfull; simp; omega
  have hdir : os.ancPath (full.take full.length) = child (joinPath (joinPath [] rcs) cs) name := by
    rw [List.take_length, ancPath_ne (by subst hfull; simp), hfull, joinPath_snoc, joinPath_joinPath]
  ihave IH : iprop(∃ (k : Nat) (sl : GoSlice),
      "d" ∷ d_ptr ↦ os.ancPath (full.take k) ∗ "created" ∷ created_ptr ↦ sl ∗
      "Hsl" ∷ sl ↦* touchC full (k + 1) ∗ "Hs" ∷ osSpine j0 cs (DFrac.own qp) jp ∗
      "Hn" ∷ osNames jp (.only [name]) (DFrac.own q) h ∗ "Hperm" ∷ osCallPerm (callKey R (joinPath [] rcs)) 1 ∗
      "%hk" ∷ ⌜k ≤ full.length⌝ ∗ "%hk1" ∷ ⌜full.length ≤ k + 1⌝) $$ [d created Hs Hn Hperm]
  · iexists full.length, slice.nil
    rw [hdir, touchC_end]
    iframe
    isplitl []
    · iapply ownSlice_nil
    ipureintro; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  wp_join iprop(∃ (j : Nat) (sl : GoSlice), created_ptr ↦ sl ∗ sl ↦* touchC full j ∗
      osSpine j0 cs (DFrac.own qp) jp ∗ osNames jp (.only [name]) (DFrac.own q) h ∗ osCallPerm (callKey R (joinPath [] rcs)) 1 ∗
      ⌜j = full.length⌝)
    at (App (App (App (Val doFor) _) _) _) with [IH] as ⟨%j, %sl, created, Hsl, Hs, Hn, Hperm, %hj⟩
  · wp_for IH
    by_cases hkf : k = full.length
    · wp_apply wp_existAnc wp_Exist hStatAbove R rcs cs name full j0 jp qp (DFrac.own q) h k hfull hR hm hrcs hcs hname
        hnone hk $$ [Hs Hn Hperm] as %b ⟨Hs, Hn, Hperm, %hb⟩
      · iframe; isplitl [] <;> iassumption
      have hbF : b = false := hb hkf
      subst hbF
      simp only [Bool.not_false]
      rw [if_pos (by simp)]
      wp_auto
      wp_apply wp_slice_literal (V := GoString) [os.ancPath (full.take k)]
      isplitr
      · ipureintro; rfl
      iintro %jsl ⟨Hjsl, Hcap⟩
      wp_auto
      wp_apply wp_slice_append _ [os.ancPath (full.take k)] sl (touchC full (k + 1)) (DFrac.own 1)
        $$ [Hjsl Hcap Hsl] as %s' ⟨Hs', -, -⟩
      · iframe
      rw [List.singleton_append, ← touchC_cons full k hk]
      wp_apply wp_Dir (os.ancPath (full.take k))
      iintro %dr %hdr
      rw [dir_take full hfok k hk] at hdr
      subst hdr
      wp_auto
      rw [decide_eq_false (by rw [← dir_take full hfok k hk]; exact dir_take_ne full hfok k (by omega) hk)]
      wp_auto
      wp_for_post
      wp_apply wp_Dir (os.ancPath (full.take k))
      iintro %dr %hdr
      rw [dir_take full hfok k hk] at hdr
      subst hdr
      wp_auto
      iexists k - 1, s'
      rw [show k - 1 + 1 = k by omega]
      iframe
      ipureintro; omega
    · -- `Exist(parent)`: `true`, the file system not failing on `parent`
      have hkp : k = (rcs ++ cs).length := by omega
      have hpath : os.ancPath (full.take k) = joinPath (joinPath [] rcs) cs := by
        rw [hkp, hfull, List.take_left' rfl, ancPath_ne (by simp [hrcs]), joinPath_joinPath]
      rw [hpath]
      have hEx := wp_Exist (joinPath (joinPath [] rcs) cs)
        iprop(osInv ∗ osSharedInv R ∗ osPathS R (joinPath (joinPath [] rcs) cs) (DFrac.own qp) jp ∗
          osCallPerm (callKey R (joinPath (joinPath [] rcs) cs)) 1)
        (fun err => iprop(osPathS R (joinPath (joinPath [] rcs) cs) (DFrac.own qp) jp ∗
          osCallPerm (callKey R (joinPath (joinPath [] rcs) cs)) 1 ∗
          ⌜err ≠ interface.nil → ¬ FsNoErrAt (joinPath (joinPath [] rcs) cs)⌝))
        (by
          iintro %Φ' Hpre HΦ'
          wp_apply os.Stat.wp_proofDirSW _ R jp (DFrac.own qp) 1 $$ Hpre as %fi %err ⟨Hp, Hperm, Hor⟩
          iapply HΦ'
          iframe Hp Hperm
          icases Hor with (⟨%fs, %sz, %h1, -⟩ | %h2)
          · ipureintro; intro hne; exact absurd h1.1 hne
          · ipureintro; intro _; exact h2.2)
      ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs (DFrac.own qp) jp hR hm hcs).2 $$ Hs
      ihave Hperm := osCallPerm_congr _ hkey.symm $$ Hperm
      wp_apply hEx $$ [Hp Hperm] as %b ⟨%err0, %hb, Hp, Hperm, %hne0⟩
      · iframe; isplitl [] <;> iassumption
      have hbT : b = true := by
        by_cases he : err0 = interface.nil
        · simp [hb, he]
        · exact absurd ⟨hNE.on, hfitP⟩ (hne0 he)
      subst hbT
      ihave Hperm := osCallPerm_congr _ hkey $$ Hperm
      ihave Hs := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs (DFrac.own qp) jp hR hm hcs).1 $$ Hp
      have hkl : k < full.length := by omega
      simp only [Bool.not_true]
      rw [if_neg (by simp only [decide_eq_true_eq]; intro h; exact Bool.false_ne_true (go.intoVal_inj h)),
        if_pos (by simp)]
      isplitr
      · itrivial
      iexists k + 1, sl
      iframe
      ipureintro; omega
  ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs (DFrac.own qp) jp hR hm hcs).2 $$ Hs
  imod osNames_restrictCur R jp (.only [name]) _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hc⟩
  have hmk : ∀ dq o, mkOutN (GF := GF) jp (.only [name]) name h dq o = mkOut jp name h dq o := by
    intro dq o
    rcases o with _ | ⟨x, s, J⟩
    · rfl
    · simp only [mkOutN, mkOut,
        restrictN_insert_self _ hc (show (NameSet.only [name]).Mem name by simp [NameSet.Mem])]
  iunfold osNamesLendMk at HLm
  icases HLm with ⟨#HLm1, #HLm2⟩
  ihave Hau := HLm1 $$ %h %hnone HLd
  wp_apply wp_MkdirAll (joinPath (joinPath [] rcs) cs) name (W32 448) R jp qp h q r
      (fun o => iprop(Ld (mkNames jp name h o) ∗ mkHalf LdJ o)) hname hnone hqr (by decide) hNE hfitD
      $$ [Hp Hperm Hn Hau] as ⟨Hp, Hperm, %o, %hok, ⟨HLd, Hhalf⟩, Hout⟩
  · rw [← callKey_joinPath hR hm cs]; iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  rw [callKey_joinPath hR hm cs]
  ihave Hout : mkOut jp name h (DFrac.own q) o $$ [Hout]
  · rw [← hmk]; iexact Hout
  · obtain ⟨⟨x, s, J⟩, rfl⟩ := Option.isSome_iff_exists.1 hok
    dsimp only [mkOut, mkNames, mkHalf]
    icases Hout with ⟨-, Hn1⟩
    icases Hhalf with ⟨%hJ, HJ, HLJ, %hJc⟩
    generalize hh1 : h.log x (mkEnt jp name J s) (<[name := Node.dir J]> h.cur) = h1
    have hcur1 : h1.cur !! name = some (.dir J) := by subst hh1; simp [NamesH.log]
    have hcur1' : ∀ c, c ≠ name → h1.cur !! c = h.cur !! c := by
      intro c hcn; subst hh1; simp only [NamesH.log]; exact GMap.lookup_insert_ne _ _ (Ne.symm hcn)
    have hn1 : h1.next = x + 1 := by subst hh1; simp [NamesH.next, NamesH.log]
    imod osNames_next R jp _ _ h1 CoPset.subseteq_top $$ Hsi Hn1 with ⟨Hn1, #Hlb⟩
    ihave Hs := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs (DFrac.own qp) jp hR hm hcs).1 $$ Hp
    ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
    have hCl := touchC_length full j
    (try wp_auto)
    ihave IH : iprop(∃ (i : w64) (dv : GoString),
        "i" ∷ i_ptr ↦ i ∗ "d" ∷ d_ptr ↦ dv ∗ "err" ∷ err_ptr ↦ GoInterface.nil ∗
        "Hs" ∷ osSpine j0 cs (DFrac.own qp) jp ∗ "Hperm" ∷ osCallPerm (callKey R (joinPath [] rcs)) 1 ∗
        "Hc" ∷ (⌜sint.nat i < (touchC full j).length⌝ ∨ osCommitLb h1.next) ∗
        "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.nat i ≤ (touchC full j).length⌝) $$ [i d err Hs Hperm]
    · iexists W64 0, _
      iframe
      isplitl []
      · ileft; ipureintro; rw [show sint.nat (W64 0) = 0 from rfl]; omega
      ipureintro
      refine ⟨by decide, ?_⟩
      rw [show sint.nat (W64 0) = 0 from rfl]; omega
    wp_for IH
    obtain ⟨hi0, hil⟩ := Hi
    wp_if_destruct
    · have Hlt : sint.nat i < (touchC full j).length := by rw [Hlen.1]; word
      have Hbnd : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨hi0, Hif⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      have He : (touchC full j)[(sint.Z i).toNat]? = some (os.ancPath (full.take (j + sint.nat i))) := by
        rw [show (sint.Z i).toNat = sint.nat i by word, List.getElem?_eq_getElem Hlt, touchC_get]
      have hji : j + sint.nat i ≤ full.length := by omega
      wp_apply wp_load_slice_index sl (sint.Z i) _ (DFrac.own 1) _ hi0 $$ [Hsl] as Hsl
      · iframe; ipureintro; exact He
      wp_apply wp_Dir (os.ancPath (full.take (j + sint.nat i)))
      iintro %dr %hdr
      rw [dir_take full hfok _ hji] at hdr
      subst hdr
      have hCl1 : (touchC full j).length = 1 := by rw [hCl, hj]; omega
      have hi0 : sint.nat i = 0 := by omega
      have hpath : os.ancPath (full.take (j + sint.nat i - 1)) = joinPath (joinPath [] rcs) cs := by
        rw [hi0, hj, hflen, show (rcs ++ cs).length + 1 + 0 - 1 = (rcs ++ cs).length by omega, hfull,
          List.take_left' rfl, ancPath_ne (by simp [hrcs]), joinPath_joinPath]
      rw [hpath]
      ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs (DFrac.own qp) jp hR hm hcs).2 $$ Hs
      ihave Hperm := osCallPerm_congr _ hkey.symm $$ Hperm
      wp_apply hSync _ R jp (DFrac.own qp) 1 h1.next hNE hfitP $$ [Hp Hperm] as ⟨Hp, Hperm, #Hcm⟩
      · iframe; iframe #
      ihave Hperm := osCallPerm_congr _ hkey $$ Hperm
      ihave Hs := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs (DFrac.own qp) jp hR hm hcs).1 $$ Hp
      (try wp_auto)
      wp_for_post
      iframe
      iexists i + W64 1, _
      iframe
      have hi1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
      rw [hi1]
      isplitl [Hc]
      · iright; iexact Hcm
      ipureintro
      refine ⟨by word, by omega⟩
    · icases Hc with (%hc | #Hcm)
      · exfalso; rw [Hlen.1] at hc; word
      ihave Hp := (os.osPathS_joinPath R (joinPath [] rcs) j0 cs (DFrac.own qp) jp hR hm hcs).2 $$ Hs
      obtain ⟨ε, a', b', hqd, hqq⟩ := os.qp_common qp q
      subst hqd hqq
      icases (osPathS_frac R (joinPath (joinPath [] rcs) cs) ε a' jp).1 $$ Hp with ⟨Hpe, Hpa⟩
      icases (osNames_frac jp (.only [name]) ε b' h1).1 $$ Hn1 with ⟨Hne, Hnb⟩
      ihave Hpc := osPathS_child R _ name (DFrac.own ε) jp J h1 hname hcur1 $$ Hpe Hne
      imod osNames_histCoh R J (.except []) (DFrac.own (1 : Qp).half) hJ CoPset.subseteq_top $$ Hsi HJ
        with ⟨HJ, %hJcoh⟩
      -- (D6-T6) the new directory's entries on names other than `.touch` are below the parent's next index
      -- `x + 1`, which the parent's sync committed; the probe's entries write only `.touch` (`touchOk`)
      have hP0 : ∀ xe ∈ hJ.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < h1.next := by
        intro xe hxe _ _ _
        have hlt := hJcoh.1 xe hxe
        rw [hJc.2] at hlt; rw [hn1]; exact hlt
      ihave #HLJ' := touchLend_pin J (.except []) (1 : Qp).half (LdJ J) h1.next $$ [HLm2]
      · iapply HLm2
      wp_apply wp_IsDirWriteable (child (joinPath (joinPath [] rcs) cs) name) R J (DFrac.own ε)
          (.except []) (1 : Qp).half (1 : Qp).half 1 hJ
          (fun h' => iprop(LdJ J h' ∗ ⌜∀ xe ∈ h'.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b →
            xe.1 < h1.next⌝)) hlen (by simp [NameSet.Mem]) (Qp.half_add_half 1)
          (by rw [hJc.1]; simp) hNE hfitT
        $$ [Hpc Hperm HJ HLJ]
      · rw [hkn]; iframe; iframe #; ipureintro; exact hP0
      rw [hkn]
      iintro ⟨Hpc, Hperm, %hT, HJ, ⟨HLJ, %hPT⟩, %hpost⟩
      icases Fs.osPathS_unchild R _ name jp J ε a' hname $$ [Hpc Hpa] with ⟨%h'', Hp, Hne, %-⟩
      · iframe
      icases osNames_agree jp (.only [name]) _ _ h'' h1 $$ Hne Hnb with %he
      subst he
      ihave Hn1 := (osNames_frac jp (.only [name]) ε b' h'').2 $$ [Hne Hnb]
      · iframe
      wp_auto
      iapply HΦ
      iframe Hp Hperm
      iexists h'', hT, J, h''.next
      iframe Hn1 HLd HJ HLJ Hcm
      ipureintro
      refine ⟨hcur1, hcur1', Nat.le_refl _, ?_, hPT⟩
      apply GMap.ext; intro c
      by_cases hc : c = go!".touch"
      · subst hc; rw [hpost.1]; simp
      · rw [hpost.2 c hc, hJc.1]

end proof

end EtcdGrove
end Perennial

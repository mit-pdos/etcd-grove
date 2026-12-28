/-
The proof of `os.RemoveAll.specSubS` (`Spec/os/RemoveAll.lean`): `RemoveAll(d/b)` of an entry holding
anything, with the whole claims of every directory under it: the parent opened, then
`model.removeAllFrom` through its fd (`RemoveAllRec.lean`'s `wp_removeAllFrom_sub`, by induction on the
number of claims). Lean-first; untrusted.
-/
module

public import Proof.errors.OsErr
public import Perennial.Proof.internal.gomodel.Link
public import Proof.os.RemoveAllRec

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
variable [os.Assumptions]

/-- `EntsSub` keeps an absent name absent. -/
theorem os.entsSub_none {a b : Ents} {x : GoString} (h : EntsSub a b) (hb : b !! x = none) :
    a !! x = none := by
  rcases ha : a !! x with _ | n
  · rfl
  · rw [h x n ha] at hb; cases hb

set_option hygiene false in
/-- The end of `RemoveAll` (`RemoveAll.lean`'s `rm_fin`, the whole call permission, the claims' state
`Hout`, a `rmSubOut … G`, built; `w` turns its `G → b gone` into the post's witness). -/
local macro "rm_finS" w:term:max fin:tacticSeq : tactic => `(tactic| (
  try wp_auto
  -- PORT: which stub? (LstatDirGuardS)
  wp_apply wp_osLstatDirGuardS R (child d b) t sg (1 : Qp).half hp CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hg as %isDir %e5 %- Hg
  icases osCallPerm_unchild R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
  iunfold os.rmSubOut at Hout
  icases Hout with ⟨%hh', %cl'', Hn', Hcl', %hpo⟩
  iapply HΦ
  iframe Hp
  isplitl [Hperm Hg]
  · iapply (os.osCallPerm_halves _ (1 : Qp)).1; iframe
  isplitl [Hn' Hcl']
  · iexists hh', cl''; iframe; ipureintro; exact ⟨hpo.1, hpo.2.1, $w hpo.2.2⟩
  ($fin)))

set_option hygiene false in
/-- The claims' state of a name holding a file or nothing (`Hn`, its entries `hs` some of `h`'s; `hg`:
it holds nothing at `b` when the file system does not fail on `d/b`). -/
local macro "mk_outL" hs:term:max hg:term:max : tactic => `(tactic| (
  ihave Hout : os.rmSubOut j b h cl (FsNoErrAt (child d b)) $$ [Hn Hcl]
  · unfold os.rmSubOut; iexists _, cl; iframe; ipureintro; exact ⟨$hs, ClsSub.refl cl, $hg⟩))

set_option hygiene false in
/-- The claims' state of a directory's removal (`Hst`, a `rmAllOutP … P`, `Hpool`), `b` gone when `G`
(`hG : G → ¬ P`). -/
local macro "mk_outD" P:term:max G:term:max hG:term:max : tactic => `(tactic| (
  ihave Hout : os.rmSubOut j b h (l1 ++ (J, NameSet.except [], hJ0) :: l2) $G $$ [Hst Hpool]
  · iapply os.rmSubOut_ofP j b J h hJ0 l1 l2 $P $G $hG; iframe))

/-- `fmtErrorOk` is not `nil`. -/
theorem os.fmtErrorOk_ne_nil (err : GoInterface) :
    fmtErrorOk (GF := GF) err ⊢ ⌜err ≠ interface.nil⌝ := by
  cases err with
  | nil => unfold fmtErrorOk; iintro H; iexfalso; iexact H
  | ok ii => iintro -; ipureintro; intro h; cases h

/-- `wp_proofSubS` for any predicate of the OS's errors (`OsErr`). -/
theorem os.RemoveAll.wp_proofSubSErr (E : GoInterface → IProp GF) [hE : OsErr E] : os.RemoveAll.specSubSErr E (GF := GF) (hG := hG) := by
  intro d b j R qd h cl hb hcov hrk
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hcl, Hperm⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  icases os.osPathS_facts R d _ j b hb $$ Hp with %hpf
  obtain ⟨hd, hp⟩ := hpf
  icases osPathS_callKey R d _ j $$ Hp with ⟨Hp, %hkd⟩
  try wp_auto
  try rw [decide_eq_false (show child d b ≠ [] by simp [child])]
  try wp_auto
  wp_apply os.endsWithDot.wp_proofChild d b hb
  imod osLogLb_0 with #Hlb
  icases (os.osCallPerm_halves _ 1).2 $$ Hperm with ⟨Hg, Hperm⟩
  icases osCallPerm_child R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
  try wp_auto
  wp_stub os.fsWithCall.impl
  wp_apply +noauto wp_osCallBeginGuardS R _ (1 : Qp).half 0 CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hg Hlb as %t %sg %- Hg #Hlsg
  try wp_auto
  have hqg : (1 : Qp).half + (1 : Qp).half = 1 := Qp.half_add_half 1
  by_cases hdir : ∃ J, h.cur !! b = some (.dir J)
  case neg =>
    have hnd : ∀ J, h.cur !! b ≠ some (.dir J) := fun J h' => hdir ⟨J, h'⟩
    wp_apply os.model.wp_unlinkLoop_leaf d b R j (DFrac.own qd) (DFrac.own 1) h (1 : Qp).half hb hnd
      (.inl rfl) $$ [Hp Hn Hperm] as %e ⟨Hp, Hperm, %h', Hn, %hlow⟩
    · iframe; iframe #
    obtain ⟨hlo, hlw⟩ := hlow
    have hnd' : ∀ J, h'.cur !! b ≠ some (.dir J) := fun J h2 => hnd J (hlo.1 b _ h2)
    by_cases he0 : e = W64 0
    · rw [decide_eq_true he0]
      mk_outL hlo.1 hlw
      rm_finS (fun hg _ hne _ => hg hne)
        iapply errOrNil_nil
    rw [decide_eq_false he0]
    try wp_auto
    wp_apply os.model.wp_rmdirLoop_none d b R j (DFrac.own qd) (DFrac.own 1) _ (1 : Qp).half hb hnd'
      $$ [Hp Hn Hperm] as %e1 ⟨%he1, Hp, Hn, Hperm⟩
    · iframe; iframe #
    rw [decide_eq_false (show e1 ≠ W64 0 from he1)]
    try wp_auto
    by_cases he20 : e1 = W64 20
    all_goals first
      | (simp only [decide_eq_true he20, Bool.not_true]; wp_auto; generalize e = e2)
      | (simp only [decide_eq_false he20, Bool.not_false]; wp_auto; generalize e1 = e2)
    all_goals
      by_cases he22 : e2 = W64 2
      · rw [decide_eq_true he22]
        mk_outL hlo.1 hlw
        rm_finS (fun hg _ hne _ => hg hne)
          iapply errOrNil_nil
      rw [decide_eq_false he22]
      try wp_auto
      wp_apply os.splitPath.wp_proofChild d b hb hd
      wp_apply os.model.wp_openLoop_spine d R j (DFrac.own qd) (1 : Qp).half $$ [Hp Hperm]
        as %fd %eo ⟨Hp, Hperm, Ho⟩
      · iframe; iframe #
      icases Ho with (%heo | ⟨%heo, Hfd⟩)
      · by_cases heo2 : eo = W64 2
        · rw [decide_eq_true heo2]
          mk_outL hlo.1 hlw
          rm_finS (fun hg _ hne _ => hg hne)
            iapply errOrNil_nil
        rw [decide_eq_false heo2]
        try wp_auto
        simp only [decide_eq_false (show eo ≠ W64 0 from heo), Bool.not_false]
        try wp_auto
        wp_apply os.modelErrno.wp_proof
        try wp_auto
        wp_apply modelPathError_osErr E _ _ eo heo $$ Hsys as %pe #Hok
        mk_outL hlo.1 hlw
        rm_finS (fun hg _ hne _ => hg hne)
          iapply (errOrNil_of E _) $$ Hok
      · rw [decide_eq_false (show eo ≠ W64 2 by rw [heo]; decide)]
        try wp_auto
        simp only [decide_eq_true (show eo = W64 0 from heo), Bool.not_true]
        try wp_auto
        wp_stub os.fsFdKind.impl
        wp_apply wp_osFdKindDirS fd j .idle CoPset.subseteq_top $$ Hos Hfd as Hfd
        try wp_auto
        wp_apply os.model.wp_removeAllFrom_leaf fd .idle d b R j (DFrac.own qd) (DFrac.own 1) h'
          (1 : Qp).half hb hnd' (.inl rfl) $$ [Hp Hfd Hn Hperm]
          as %pe ⟨Hp, Hfd, Hperm, Hpe, %h'', Hn, %hlow'⟩
        · iframe; iframe #
        obtain ⟨hlo', -⟩ := hlow'
        try wp_auto
        wp_stub os.fsDirClose.impl
        wp_apply wp_osDirCloseS fd j _ CoPset.subseteq_top $$ Hos Hfd as %ec
        by_cases hpn : pe = null
        · rw [decide_eq_true hpn]
          mk_outL (hlo'.1.trans hlo.1) (fun hne => os.entsSub_none hlo'.1 (hlw hne))
          rm_finS (fun hg _ hne _ => hg hne)
            iapply errOrNil_nil
        rw [decide_eq_false hpn]
        try wp_auto
        wp_apply os.model.wp_prefixPath pe d $$ Hpe as Hpe
        imod os.peOk_osErr E pe hpn $$ Hpe with #Hok
        mk_outL (hlo'.1.trans hlo.1) (fun hne => os.entsSub_none hlo'.1 (hlw hne))
        rm_finS (fun hg _ hne _ => hg hne)
          iexact Hok
  case pos =>
    obtain ⟨J, hbJ⟩ := hdir
    rw [hbJ] at hcov
    obtain ⟨hJ0, hm⟩ := hcov J rfl J (.refl J)
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hm
    icases os.osClaimsW_take l1 l2 _ $$ Hcl with ⟨Hpw, HJ⟩
    ihave Hst : rmAllOut j b J h hJ0 $$ [Hn HJ]
    · iapply os.rmPresent_out; unfold os.rmPresent; iexists hJ0; iframe; ipureintro
      exact EntsSub.refl _
    ihave Hpool : os.rmPool l1 l2 $$ [Hpw]
    · unfold os.rmPool; iexists l1 ++ l2; iframe; ipureintro; exact ClsSub.refl _
    wp_apply os.model.wp_unlinkLoop_dirSt d b j J R (DFrac.own qd) h hJ0 (1 : Qp).half hb hbJ
      $$ [Hp Hst Hperm] as %e ⟨%he0, Hp, Hst, Hperm⟩
    · iframe; iframe #
    rw [decide_eq_false (show e ≠ W64 0 from he0)]
    try wp_auto
    wp_apply os.model.wp_rmdirLoop_dirStW d b j J R qd h hJ0 (1 : Qp).half (1 : Qp).half t sg (child d b)
      rfl hb hbJ hqg $$ [Hp Hst Hperm Hg] as %e1 ⟨Hp, Hst, Hperm, Hg⟩
    · iframe; iframe #
    by_cases he10 : e1 = W64 0
    · rw [decide_eq_true he10]
      mk_outD (FsNoErrAt (child d b) → e1 = ENOTEMPTY) (FsNoErrAt (child d b))
        (fun hne hP => by have := hP hne; rw [he10] at this; unfold ENOTEMPTY at this; exact absurd this (by decide))
      rm_finS (fun hg _ hne _ => hg hne)
        iapply errOrNil_nil
    rw [decide_eq_false he10]
    try wp_auto
    by_cases he20 : e1 = W64 20
    all_goals first
      | (simp only [decide_eq_true he20, Bool.not_true]; wp_auto; generalize e = e2)
      | (simp only [decide_eq_false he20, Bool.not_false]; wp_auto; generalize e1 = e2)
    all_goals
      by_cases he22 : e2 = W64 2
      · rw [decide_eq_true he22]
        first
          | mk_outD (FsNoErrAt (child d b) → e1 = ENOTEMPTY) (FsNoErrAt (child d b))
              (fun hne hP => by
                have := hP hne; rw [he20] at this; unfold ENOTEMPTY at this; exact absurd this (by decide))
          | mk_outD (FsNoErrAt (child d b) → e2 = ENOTEMPTY) (FsNoErrAt (child d b))
              (fun hne hP => by
                have := hP hne; rw [he22] at this; unfold ENOTEMPTY at this; exact absurd this (by decide))
        rm_finS (fun hg _ hne _ => hg hne)
          iapply errOrNil_nil
      rw [decide_eq_false he22]
      try wp_auto
      wp_apply os.splitPath.wp_proofChild d b hb hd
      wp_apply os.model.wp_openLoop_spineW d R j (DFrac.own qd) (1 : Qp).half $$ [Hp Hperm]
        as %fd %eo ⟨Hp, Hperm, Ho⟩
      · iframe; iframe #
      icases Ho with (%heo | ⟨%heo, Hfd⟩)
      · by_cases heo2 : eo = W64 2
        · exact absurd heo2 heo.2
        rw [decide_eq_false heo2]
        try wp_auto
        simp only [decide_eq_false (show eo ≠ W64 0 from heo.1), Bool.not_false]
        try wp_auto
        wp_apply os.modelErrno.wp_proof
        try wp_auto
        wp_apply modelPathError_osErr E _ _ eo heo.1 $$ Hsys as %pe #Hok
        icases os.fmtErrorOk_ne_nil _ $$ [] with %hne0
        · iapply (hE.fmt _) $$ Hok
        ihave Hst := os.rmAllOutP_true _ _ _ _ _ _ $$ Hst
        mk_outD True False (fun h0 => h0.elim)
        rm_finS (fun _ h0 => absurd h0 hne0)
          iapply (errOrNil_of E _) $$ Hok
      · rw [decide_eq_false (show eo ≠ W64 2 by rw [heo]; decide)]
        try wp_auto
        simp only [decide_eq_true (show eo = W64 0 from heo), Bool.not_true]
        try wp_auto
        ihave Hst := os.rmAllOutP_out _ _ _ _ _ _ $$ Hst
        wp_stub os.fsFdKind.impl
        wp_apply wp_osFdKindDirS fd j .idle CoPset.subseteq_top $$ Hos Hfd as Hfd
        try wp_auto
        wp_apply os.model.wp_removeAllFrom_subDir _ (os.model.wp_removeAllFrom_sub _) fd .idle d b j J R
          qd h hJ0 l1 l2 (1 : Qp).half (1 : Qp).half t sg (child d b) (Nat.le_succ _) hb hbJ hcov hrk hqg
          (hkd b) $$ [Hp Hfd Hst Hpool Hperm Hg] as %pe ⟨Hp, Hfd, Hperm, Hg, Hpe, Hout⟩
        · iframe; iframe #
        ihave Hout := os.rmSubOutP_out _ _ _ _ _ _ _ _ $$ Hout
        try wp_auto
        wp_stub os.fsDirClose.impl
        wp_apply wp_osDirCloseS fd j _ CoPset.subseteq_top $$ Hos Hfd as %ec
        by_cases hpn : pe = null
        · rw [decide_eq_true hpn]
          rm_finS (fun hg _ hne _ => hg ⟨hpn, hne⟩)
            iapply errOrNil_nil
        rw [decide_eq_false hpn]
        try wp_auto
        wp_apply os.model.wp_prefixPath pe d $$ Hpe as Hpe
        imod os.peOk_osErr E pe hpn $$ Hpe with #Hok
        rm_finS (fun _ h0 => by cases h0)
          iexact Hok

theorem os.RemoveAll.wp_proofSubS : os.RemoveAll.specSubS (GF := GF) (hG := hG) :=
  os.RemoveAll.wp_proofSubSErr fmtErrorOk

end proof

end EtcdGrove
end Perennial

end

/-
The proof of `os.RemoveAll.specFileS` (`Spec/os/RemoveAllFileS.lean`): `specSubS`'s file branch
(`RemoveAllSub.lean`) at any share `qc` of the call permission, half of it for `fsWithCall`'s guard, half for the
steps. Lean-first; untrusted.
-/
module

public import Perennial.Proof.internal.gomodel.Link
public import Proof.os.RemoveAllRec
public import Spec.os.RemoveAllFileS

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

set_option hygiene false in
/-- The end of `RemoveAll` at the share `qc` (`RemoveAllSub.lean`'s `rm_finS`): the guard's half back, the claim
with its entries some of `h`'s (`hs`). -/
local macro "rm_finF" hs:term:max fin:tacticSeq : tactic => `(tactic| (
  try wp_auto
  wp_apply wp_osLstatDirGuardS R (child d b) t sg qc.half hp CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hg as %isDir %e5 %- Hg
  icases osCallPerm_unchild R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
  iapply HΦ
  iframe Hp
  isplitl [Hperm Hg]
  · iapply (os.osCallPerm_halves _ qc).1; iframe
  isplitl [Hn HP]
  · iexists _; iframe Hn HP; ipureintro; exact $hs
  ($fin)))

theorem os.RemoveAll.wp_proofFileWith : os.RemoveAll.specFileWith (GF := GF) (hG := hG) := by
  intro d b j R qd qc h dq P ha hb hnd
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, HP, Hperm⟩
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
  icases (os.osCallPerm_halves _ qc).2 $$ Hperm with ⟨Hg, Hperm⟩
  icases osCallPerm_child R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
  try wp_auto
  wp_stub os.fsWithCall.impl
  wp_apply +noauto wp_osCallBeginGuardS R _ qc.half 0 CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hg Hlb as %t %sg %- Hg #Hlsg
  try wp_auto
  wp_apply os.model.wp_unlinkLoop_leafWith d b R j (DFrac.own qd) dq h qc.half hb hnd
    P (.inl ha) $$ [Hp Hn HP Hperm] as %e ⟨Hp, Hperm, %h', Hn, HP, %hlow⟩
  · iframe; iframe #
  obtain ⟨hlo, hlw⟩ := hlow
  have hnd' : ∀ J, h'.cur !! b ≠ some (.dir J) := fun J h2 => hnd J (hlo.1 b _ h2)
  by_cases he0 : e = W64 0
  · rw [decide_eq_true he0]
    rm_finF hlo.1
      simp only [fmtErrorOkOrNil]; itrivial
  rw [decide_eq_false he0]
  try wp_auto
  wp_apply os.model.wp_rmdirLoop_none d b R j (DFrac.own qd) dq _ qc.half hb hnd'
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
      rm_finF hlo.1
        simp only [fmtErrorOkOrNil]; itrivial
    rw [decide_eq_false he22]
    try wp_auto
    wp_apply os.splitPath.wp_proofChild d b hb hd
    wp_apply os.model.wp_openLoop_spine d R j (DFrac.own qd) qc.half $$ [Hp Hperm]
      as %fd %eo ⟨Hp, Hperm, Ho⟩
    · iframe; iframe #
    icases Ho with (%heo | ⟨%heo, Hfd⟩)
    · by_cases heo2 : eo = W64 2
      · rw [decide_eq_true heo2]
        rm_finF hlo.1
          simp only [fmtErrorOkOrNil]; itrivial
      rw [decide_eq_false heo2]
      try wp_auto
      simp only [decide_eq_false (show eo ≠ W64 0 from heo), Bool.not_false]
      try wp_auto
      wp_apply os.modelErrno.wp_proof
      try wp_auto
      wp_apply os.modelPathError.wp_proofOk _ _ eo heo $$ Hsys as %pe #Hok
      rm_finF hlo.1
        iapply (EtcdGrove.fmtErrorOkOrNil_of _) $$ Hok
    · rw [decide_eq_false (show eo ≠ W64 2 by rw [heo]; decide)]
      try wp_auto
      simp only [decide_eq_true (show eo = W64 0 from heo), Bool.not_true]
      try wp_auto
      wp_stub os.fsFdKind.impl
      wp_apply wp_osFdKindDirS fd j .idle CoPset.subseteq_top $$ Hos Hfd as Hfd
      try wp_auto
      wp_apply os.model.wp_removeAllFrom_leafWith fd .idle d b R j (DFrac.own qd) dq h'
        qc.half hb hnd' P (.inl ha) $$ [Hp Hfd Hn HP Hperm]
        as %pe ⟨Hp, Hfd, Hperm, Hpe, %h'', Hn, HP, %hlow'⟩
      · iframe; iframe #
      obtain ⟨hlo', -⟩ := hlow'
      try wp_auto
      wp_stub os.fsDirClose.impl
      wp_apply wp_osDirCloseS fd j _ CoPset.subseteq_top $$ Hos Hfd as %ec
      by_cases hpn : pe = null
      · rw [decide_eq_true hpn]
        rm_finF (hlo'.1.trans hlo.1)
          simp only [fmtErrorOkOrNil]; itrivial
      rw [decide_eq_false hpn]
      try wp_auto
      wp_apply os.model.wp_prefixPath pe d $$ Hpe as Hpe
      imod os.peOk_fmt pe hpn $$ Hpe with #Hok
      rm_finF (hlo'.1.trans hlo.1)
        iexact Hok

theorem os.RemoveAll.wp_proofFileS : os.RemoveAll.specFileS (GF := GF) (hG := hG) := by
  intro d b j R qd qc h hb hnd
  iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hn, Hperm⟩ HΦ
  iapply (os.RemoveAll.wp_proofFileWith d b j R qd qc h _ _ (os.RemoveAll.access_full j b) hb hnd)
    $$ [Hp Hn Hperm]
  · iframe; iframe #
  iintro !> %err ⟨Hp, Hperm, ⟨%h', Hn, -, %hs⟩, Herr⟩
  iapply HΦ; iframe; ipureintro; exact hs

end proof

end EtcdGrove
end Perennial

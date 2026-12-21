/- Join the source half at the same external rename that moves the
member's database. Only the outer adapter knows about the temporary row. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmpAttempt
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.backend
open Iris Iris.BI Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll] [go.Semantics] [go.BasicIntoValInj]

theorem defragTmp_rename (src dst : GoString) (v v' : VDB) (j : Ino)
    (F Q : Ino → IProp GF) (γ : GName) (d b : GoString) (hb h2 : NamesH)
    (hs : src = child d b) (hok : NameOk b) :
    renStep src dst v none (some (1 : Qp).half) j F Q (M := osAuMask ∖ ↑tmpN) ∗
      tmpRest (some γ) j b hb h2 ⊢
    renStep src dst v' (some (1 : Qp).half) (some (1 : Qp).half) j F
      (fun i => iprop(Q i ∗ ∃ h, tmpRest (some γ) j b h h2)) := by
  unfold renStep
  rw [onFs_eq, onFs_eq]
  simp only [fracPlus, tmpRest]
  iintro ⟨(Hno | Hk), #Hi, Hg⟩
  · ileft; iexact Hno
  iright
  iintro %R %p %bs %bt %i %i0 %h %k %l %q %hp Hsrc Hdst HF
  obtain ⟨rfl, rfl⟩ := child_eq hok hp.2.2.1 (hs.symm.trans hp.1)
  ihave Hau := Hk $$ %R %d %b %bt %i %i0 %h %k %l %q %hp Hsrc Hdst HF
  let half := (1 : Qp).half
  let A := (iprop(osNames j (.only [b]) (.own l) h ∗
    osNames j (.only [bt]) (.own (q + half)) k) : IProp GF)
  let B := renFileOut (GF := GF) j j i (.only [b]) (.only [bt]) b bt h k (.own l) (.own (q + half))
  let C := fun o => iprop(renFileOut j j i (.only [b]) (.only [bt]) b bt h k (.own l) (.own q) o ∗
    (⌜o.isSome⌝ -∗ Q i))
  iapply osAUnc_coiter _ _ _ iprop(ghostVar γ half (some (b, hb)) ∗ osAUnc A B C (osAuMask ∖ ↑tmpN))
    $$ [] [Hg Hau]
  rotate_left
  · iframe Hg Hau
  iintro !> ⟨Hg, Hau⟩
  unfold osAUncPre
  iintro Hnc
  imod inv_acc tmpN_au $$ Hi with ⟨Hrow, Hclose⟩
  imod Hrow with Hrow
  iunfold tmpRowB at Hrow
  icases Hrow with ⟨%st, Hg', Ht⟩
  ihave %he := ghostVar_agree γ _ _ _ _ $$ Hg Hg'
  subst st
  isimp only [tmpContentsB, tmpPartB] at Ht
  icases Ht with ⟨%hmem, ⟨Hother, %n, Hlb, %hsafe⟩, Hr⟩
  ihave Hacc := osAUnc_unfold A B C (osAuMask ∖ ↑tmpN) $$ Hau
  isimp only [osAUncPre, A] at Hacc
  imod Hacc $$ Hnc with ⟨⟨Hsrc, Hdst⟩, Hnc, Hcl⟩
  ihave %hh := osNames_agree j (.only [b]) _ _ h hb $$ Hsrc Hother
  subst hb
  imodintro
  iframe Hdst Hnc
  isplitl [Hsrc Hother]
  · iapply (osNames_frac j (.only [b]) l half h).2; iframe
  isplit
  · iintro ⟨Hsrc, Hdst⟩
    icases (osNames_frac j (.only [b]) l half h).1 $$ Hsrc with ⟨Hsrc, Hother⟩
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ [$Hsrc $Hdst] with Hau
    imod Hclose $$ [Hg' Hlb Hr Hother] with -
    · inext; iunfold tmpRowB; iexists some (b, h); iframe Hg'
      isimp only [tmpContentsB, tmpPartB]; iframe Hother Hr
      isplitr
      · ipureintro; exact hmem
      iexists n; iframe Hlb; ipureintro; exact hsafe
    imodintro; isplitl [Hg]; · iexact Hg
    iexact Hau
  icases Hcl with ⟨-, Hcommit⟩
  iintro %o Hout
  rcases o with _ | ⟨x, s⟩
  · isimp only [renFileOut, claimOut] at Hout
    icases Hout with ⟨Hlog, Hsrc, Hdst⟩
    icases (osNames_frac j (.only [b]) l half h).1 $$ Hsrc with ⟨Hsrc, Hother⟩
    imod Hcommit $$ %none [Hlog Hsrc Hdst] with ⟨Hout, -⟩
    · isimp only [B, renFileOut, claimOut]; iframe
    imod Hclose $$ [Hg' Hlb Hr Hother] with -
    · inext; iunfold tmpRowB; iexists some (b, h); iframe Hg'
      isimp only [tmpContentsB, tmpPartB]; iframe Hother Hr
      isplitr
      · ipureintro; exact hmem
      iexists n; iframe Hlb; ipureintro; exact hsafe
    imodintro; isplitl [Hout]; · iexact Hout
    iintro %ho; cases ho
  isimp only [renFileOut, claimOut] at Hout
  icases Hout with ⟨Hlog, Hsrc, Hdst⟩
  let h' := h.log x (renFileEnt j b j bt i k s) (GMap.delete b h.cur)
  icases (osNames_frac j (.only [b]) l half h').1 $$ Hsrc with ⟨Hsrc, Hother⟩
  imod Hcommit $$ %(some (x, s)) [Hlog Hsrc Hdst] with ⟨Hout, HQ⟩
  · isimp only [B, renFileOut, claimOut]; iframe
  imod ghostVar_update_halves (some (b, h')) γ _ _ $$ Hg Hg' with ⟨Hg, Hg'⟩
  imod Hclose $$ [Hg' Hlb Hr Hother] with -
  · inext; iunfold tmpRowB; iexists some (b, h'); iframe Hg'
    isimp only [tmpContentsB, tmpPartB]; iframe Hother Hr
    isplitr
    · ipureintro; exact hmem
    iexists n; iframe Hlb; ipureintro
    exact defragTmp_log hmem hsafe _ _ _ (by simp)
  imodintro; isplitl [Hout]; · iexact Hout
  iintro %ho
  isplitl [HQ]
  · iapply HQ $$ %ho
  iexists h'; iframe Hi Hg

end Perennial.EtcdGrove.backend
end

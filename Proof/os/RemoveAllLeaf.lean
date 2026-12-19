/-
`os.RemoveAll`'s model on its top entry (`TrustedCode/os.lean`) holding a file or nothing, in the
tree's shared mode, for `Proof/os/RemoveAll.lean`: the `unlink` and `rmdir` loops on such a name by
its path (`model.removeAllFrom` below it is `RemoveAllAt.lean`'s, over the calls relative to the
parent's fd). Lean-first; untrusted.
-/
module

public import Proof.os.ForLoeb
public import Spec.os.RemoveAllFileS
public import Proof.os.RemoveAllParts
public import Proof.os.RemoveAllNE

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

theorem EntsSub.trans {a b c : Ents} (h1 : EntsSub a b) (h2 : EntsSub b c) : EntsSub a c :=
  fun x n h => h2 x n (h1 x n h)

theorem EntsSub.refl (a : Ents) : EntsSub a a := fun _ _ h => h

theorem EntsSub.restrictN (N : NameSet) (e : Ents) : EntsSub (Fs.restrictN N e) e := by
  intro y m hy
  by_cases hN : N.Mem y
  · rwa [restrictN_lookup _ _ _ hN] at hy
  · rw [restrictN_lookup_not _ _ _ hN] at hy; cases hy

theorem EntsSub.delete (b : GoString) (e : Ents) : EntsSub (GMap.delete b e) e := by
  intro y m hy
  exact ((GMap.lookup_delete_Some e b y m).1 hy).2

theorem EntsSub.restrictN_delete {N : NameSet} {b : GoString} {e e0 : Ents} (h : EntsSub e e0) :
    EntsSub (Fs.restrictN N (GMap.delete b e)) e0 :=
  ((EntsSub.restrictN N _).trans (EntsSub.delete b e)).trans h

/-- The claim on `c` after a removal of `c` (from `hc`): its entries a part of what they were,
unchanged if `c` held nothing. -/
def LeafOk (c : GoString) (hc hc' : NamesH) : Prop :=
  EntsSub hc'.cur hc.cur ∧ (hc.cur !! c = none → hc' = hc)

theorem LeafOk.refl (c : GoString) (hc : NamesH) : LeafOk c hc hc :=
  ⟨EntsSub.refl _, fun _ => rfl⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]


/-- Open the caller's access only around the external operation. -/
theorem os.RemoveAll.wp_step (op : String) [FsRetOp op] (v : val) (j : Ino) (b : GoString)
    (dq : DFrac) (P : NamesH → IProp GF) (h : NamesH) (i : Ino) (s : Nat)
    (ha : os.RemoveAll.access j b dq P) (hi : h.cur !! b = some (.file i)) (Ψ : val → IProp GF) :
    ⊢ osNames j (.only [b]) dq h -∗ P h -∗
      (osNames j (.only [b]) (.own 1) h -∗
        WP (ExternalOp fsExt.name op (Val v)) @ ((⊤ : CoPset) \ osAuMask) {{ w,
          ∃ h' : NamesH, ⌜h' = h ∨ ∃ x, h' = h.log x ⟨.remove j b (.file i), s⟩
              (restrictN (.only [b]) (GMap.delete b h.cur))⌝ ∗
            osNames j (.only [b]) (.own 1) h' ∗ (osNames j (.only [b]) dq h' -∗ P h' -∗ Ψ w) }}) -∗
      WP (ExternalOp fsExt.name op (Val v)) {{ Ψ }} := by
  iintro Hn HP Hk
  iapply (wp_atomic (E1 := ⊤) (E2 := (⊤ : CoPset) \ osAuMask))
  iapply fupd_open_au
  imod ha h i s hi $$ [$Hn $HP] with ⟨Hn, Hcl⟩
  imodintro
  ihave Hwp := Hk $$ Hn
  iapply wp_wand $$ Hwp
  iintro %w ⟨%h', %hh, Hn, Hr⟩
  iapply fupd_close_au
  imod Hcl $$ %h' %hh Hn with ⟨Hn, HP⟩
  imodintro
  iapply Hr $$ Hn HP

theorem os.RemoveAll.access_full (j : Ino) (b : GoString) :
    os.RemoveAll.access (GF := GF) (hG := hG) j b (.own 1) (fun _ => emp) := by
  intro h i s hi
  iintro ⟨Hn, -⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  iframe Hn
  iintro %h' %hh Hn
  imod Hcl with -
  imodintro; iframe Hn

/-- `unlink` loop on a name holding a file or nothing (the whole claim on it): some errno; the
claim's entries a part of what they were. -/
theorem os.model.wp_unlinkLoop_leafWith (p c : GoString) (R : Roots) (J : Ino) (dq dqn : DFrac)
    (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hcf : ∀ J', hc.cur !! c ≠ some (.dir J'))
    (P : NamesH → IProp GF) (hw : os.RemoveAll.access J c dqn P ∨ hc.cur !! c = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗
        osNames J (.only [c]) dqn hc ∗ P hc ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.modelUnlinkLoop)) (Val #(child p c)))
    {{ (e : w64), RET #e; osPathS R p dq J ∗ osCallPerm (callKey R p) qc ∗
        ∃ hc', osNames J (.only [c]) dqn hc' ∗ P hc' ∗
          ⌜LeafOk c hc hc' ∧ (FsNoErrAt (child p c) → hc'.cur !! c = none)⌝ }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, HP, Hperm⟩
  have hcN' : (NameSet.only [c]).Mem c := by simp [NameSet.Mem]
  ihave Hst : (∃ hc', osNames J (.only [c]) dqn hc' ∗ P hc' ∗ ⌜LeafOk c hc hc'⌝ : IProp GF)
    $$ [Hn HP]
  · iexists hc; iframe; ipureintro; exact LeafOk.refl c hc
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hst HΦ
  wp_for_step
  icases Hst with ⟨%hc', Hn, HP, %hsub⟩
  imod osNames_next R J _ _ hc' CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  icases osCallPerm_child R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsUnlink.impl
  wp_apply +noauto wp_osCallBeginS R _ qc hc'.next CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  rcases hcur : hc'.cur !! c with _ | n
  · wp_apply +noauto wp_osUnlinkS_none R p c J dq dqn hc' t s0 qc hcN
      (fun i h => by rw [hcur] at h; cases h) CoPset.subseteq_top CoPset.subseteq_top
      $$ Hos Hsi Hp Hn Hk as %e %he Hperm Hp Hn
    try wp_auto
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      wp_for_post
      inext
      iapply IH $$ Hperm Hp [Hn HP] HΦ [$] [$]
      iexists hc'; iframe; ipureintro; exact hsub
    rw [decide_eq_false he4]
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe
    ipureintro; exact ⟨hsub, fun _ => hcur⟩
  · obtain ⟨i, rfl⟩ : ∃ i, n = .file i := by
      cases n with
      | file i => exact ⟨i, rfl⟩
      | dir J' => exact absurd (hsub.1 c _ hcur) (hcf J')
    have hfile : hc.cur !! c = some (.file i) := hsub.1 c _ hcur
    have ha : os.RemoveAll.access J c dqn P := by
      rcases hw with h | h
      · exact h
      · rw [hfile] at h; cases h
    wp_apply +noauto (os.RemoveAll.wp_step "Unlink" _ J c dqn P hc' i s0 ha hcur)
      $$ Hn HP
    iintro Hn
    iapply wp_osUnlinkSW R p c J i dq hc' t s0 qc hcN hcur hs osN_sub_au
      osShN_sub_au $$ Hos Hsi Hp Hn Hk
    iintro %e %hw Hperm Hp Hres
    unfold osNamesAfter
    ihave Hst : (∃ h2 : NamesH, osNames J (.only [c]) (.own 1) h2 ∗
        ⌜h2 = hc' ∨ ∃ x, h2 = hc'.log x ⟨.remove J c (.file i), s0⟩
          (restrictN (.only [c]) (GMap.delete c hc'.cur))⌝ ∗
        ⌜LeafOk c hc h2 ∧ (FsNoErrAt (child p c) → h2.cur !! c = none)⌝ : IProp GF) $$ [Hres]
    · icases Hres with (⟨%he, Hn⟩ | ⟨%x, -, Hn⟩)
      · iexists hc'; iframe Hn
        isplitr
        · ipureintro; exact Or.inl rfl
        ipureintro; exact ⟨hsub, fun hne => absurd (hw hne) he⟩
      · iexists _; iframe Hn
        isplitr
        · ipureintro; exact Or.inr ⟨x, rfl⟩
        ipureintro
        refine ⟨⟨EntsSub.restrictN_delete hsub.1, fun h => ?_⟩, fun _ => ?_⟩
        · rw [hfile] at h; cases h
        · simp [NamesH.log, restrictN_lookup _ _ _ (show (NameSet.only [c]).Mem c by simp [NameSet.Mem])]
    icases Hst with ⟨%hc2, Hn, %hh, %hlw⟩
    iexists hc2; iframe Hn
    isplitr
    · ipureintro; exact hh
    iintro Hn HP
    try wp_auto
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      wp_for_post
      inext
      iapply IH $$ Hperm Hp [Hn HP] HΦ [$] [$]
      iexists hc2; iframe; ipureintro; exact hlw.1
    rw [decide_eq_false he4]
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe; ipureintro; exact hlw

theorem os.model.wp_unlinkLoop_leaf (p c : GoString) (R : Roots) (J : Ino) (dq dqn : DFrac)
    (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hcf : ∀ J', hc.cur !! c ≠ some (.dir J'))
    (hw : dqn = DFrac.own 1 ∨ hc.cur !! c = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗
        osNames J (.only [c]) dqn hc ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.modelUnlinkLoop)) (Val #(child p c)))
    {{ (e : w64), RET #e; osPathS R p dq J ∗ osCallPerm (callKey R p) qc ∗
        ∃ hc', osNames J (.only [c]) dqn hc' ∗
          ⌜LeafOk c hc hc' ∧ (FsNoErrAt (child p c) → hc'.cur !! c = none)⌝ }} := by
  iintro %Φ H HΦ
  have ha : os.RemoveAll.access (GF := GF) (hG := hG) J c dqn (fun _ => emp) ∨ hc.cur !! c = none :=
    by
      rcases hw with rfl | h
      · exact .inl (os.RemoveAll.access_full J c)
      · exact .inr h
  iapply (os.model.wp_unlinkLoop_leafWith p c R J dq dqn hc qc hcN hcf _ ha) $$ [H]
  · icases H with ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
    iframe; iframe #
  iintro !> %e ⟨Hp, Hperm, %h', Hn, -, %hs⟩
  iapply HΦ; iframe; ipureintro; exact hs

/-- `rmdir` loop on a name holding no directory (a fraction of the claim on it): an errno. -/
theorem os.model.wp_rmdirLoop_none (p c : GoString) (R : Roots) (J : Ino) (dq dqn : DFrac)
    (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hcf : ∀ J', hc.cur !! c ≠ some (.dir J')) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗
        osNames J (.only [c]) dqn hc ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.modelRmdirLoop)) (Val #(child p c)))
    {{ (e : w64), RET #e; ⌜e ≠ 0⌝ ∗ osPathS R p dq J ∗ osNames J (.only [c]) dqn hc ∗
        osCallPerm (callKey R p) qc }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
  imod osLogLb_0 with #Hlb
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hn HΦ
  wp_for_step
  icases osCallPerm_child R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsRmdir.impl
  wp_apply +noauto wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  wp_apply +noauto wp_osRmdirS_none R p c J dq dqn hc t s0 qc hcN hcf CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk as %e %he Hperm Hp Hn
  try wp_auto
  by_cases he4 : e = W64 4
  · rw [decide_eq_true he4]
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ Hperm Hp Hn HΦ [$] [$]
  rw [decide_eq_false he4]
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe
  ipureintro; exact he

-- `os.model.wp_removeAllFrom_leaf`: `RemoveAllAt.lean` (the model over the calls relative to an fd).

end proof

end EtcdGrove
end Perennial

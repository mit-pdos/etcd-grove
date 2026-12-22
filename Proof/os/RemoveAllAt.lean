/-
`os.RemoveAll`'s model below its top entry (`TrustedCode/os.lean`, `model.removeAllFrom` over the
calls relative to its parent's fd, 2026-12-06, #88 R2): the `unlinkat`, `openat` and
`unlinkat(AT_REMOVEDIR)` loops on a name holding a file or nothing, through a shared fd on its
directory (`GooseLang/Ext/Fs/TreeSharedAt.lean`), and the whole `removeAllFrom` on such a name, which
never reaches the passes' reads (`openat` of a non-directory fails). Lean-first; untrusted.
-/
module

public import Proof.os.RemoveAllLeaf
public import GooseLang.Ext.Fs.TreeSharedAt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

/-- The name of a path that fits fits (an infix of it). -/
theorem pathFits_of_child_name {d b : GoString} (h : PathFits (child d b)) : PathFits b :=
  have hp : b <:+ child d b := ⟨d ++ [slashB], by simp [child]⟩
  ⟨Nat.lt_of_le_of_lt hp.length_le h.1, fun s hs hl => h.2 s (hs.trans hp.isInfix) hl⟩

/-- The file system not failing on `d/b` covers the calls on `b` relative to any directory fd. -/
theorem atNoErr_of_child [ExtSemantics fsExt] {d b : GoString} (h : FsNoErrAt (child d b)) :
    AtNoErr b :=
  ⟨h.1.mono (fun _ h => h.elim), pathFits_of_child_name h.2⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- `unlinkat` loop on a name holding a file or nothing (the whole claim on it, or a fraction of it
if it holds nothing), through a shared fd on its directory: some errno; the claim's entries a part
of what they were, `c` gone if the file system does not fail on `p/c`. -/
theorem os.model.wp_unlinkatLoop_leafWith (pfd : w64) (ph : DirPhS) (p c : GoString) (R : Roots) (J : Ino)
    (dq dqn : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hcf : ∀ J', hc.cur !! c ≠ some (.dir J'))
    (P : NamesH → IProp GF) (hw : os.RemoveAll.access J c dqn P ∨ hc.cur !! c = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osDirFdS pfd J ph ∗
        osNames J (.only [c]) dqn hc ∗ P hc ∗ osCallPerm (callKey R p) qc }}
      (App (App (App (Val (@! os.modelUnlinkatLoop)) (Val #pfd)) (Val #c)) (Val #(child p c)))
    {{ (e : w64), RET #e; osPathS R p dq J ∗ osDirFdS pfd J ph ∗ osCallPerm (callKey R p) qc ∗
        ∃ hc', osNames J (.only [c]) dqn hc' ∗ P hc' ∗
          ⌜LeafOk c hc hc' ∧ (FsNoErrAt (child p c) → hc'.cur !! c = none)⌝ }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hfd, Hn, HP, Hperm⟩
  have hcN' : (NameSet.only [c]).Mem c := by simp [NameSet.Mem]
  ihave Hst : (∃ hc', osNames J (.only [c]) dqn hc' ∗ P hc' ∗ ⌜LeafOk c hc hc'⌝ : IProp GF)
    $$ [Hn HP]
  · iexists hc; iframe; ipureintro; exact LeafOk.refl c hc
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hfd Hst HΦ
  wp_for_step
  icases Hst with ⟨%hc', Hn, HP, %hsub⟩
  imod osNames_next R J _ _ hc' CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  icases osCallPerm_child R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsUnlinkat.impl
  wp_apply +noauto wp_osCallBeginS R _ qc hc'.next CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  rcases hcur : hc'.cur !! c with _ | n
  · wp_apply +noauto wp_osUnlinkatS_none R p c J dq pfd ph (.only [c]) dqn hc' t s0 qc hcN hcN'
      (fun i h => by rw [hcur] at h; cases h) CoPset.subseteq_top CoPset.subseteq_top
      $$ Hos Hsi Hp Hfd Hn Hk as %e %he %-  Hperm Hp Hfd Hn
    icases osCallPerm_unchild R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
    try wp_auto
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      wp_for_post
      inext
      iapply IH $$ Hperm Hp Hfd [Hn HP] HΦ [$] [$] [$] [$]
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
    ihave Hk : osCallSG (GF := GF) t s0 (child p c) qc none $$ [Hk]
    · unfold osCallSG; iexact Hk
    haveI : FsRetOp "Unlinkat" := ⟨by decide, by decide, by decide, by simp only [StallOp]; decide⟩
    wp_apply +noauto (os.RemoveAll.wp_step "Unlinkat" _ J c dqn P hc' i s0 ha hcur)
      $$ Hn HP
    iintro Hn
    iapply wp_osUnlinkatS R p c J i dq pfd ph hc' t s0 qc none hcN hcur (.inl hs)
      osN_sub_au osShN_sub_au $$ Hos Hsi Hp Hfd Hn Hk
    iintro %e %hw Hperm Hp Hfd Hres
    iunfold osCallPermG at Hperm
    icases osCallPerm_unchild R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
    unfold osNamesAfter
    ihave Hst : (∃ h2 : NamesH, osNames J (.only [c]) (.own 1) h2 ∗
        ⌜h2 = hc' ∨ ∃ x, h2 = hc'.log x ⟨.remove J c (.file i), s0⟩
          (restrictN (.only [c]) (GMap.delete c hc'.cur))⌝ ∗
        ⌜LeafOk c hc h2 ∧ (FsNoErrAt (child p c) → h2.cur !! c = none)⌝ : IProp GF) $$ [Hres]
    · icases Hres with (⟨%he, Hn⟩ | ⟨%x, -, Hn⟩)
      · iexists hc'; iframe Hn
        isplitr
        · ipureintro; exact Or.inl rfl
        ipureintro
        exact ⟨hsub, fun hne => absurd (hw (atNoErr_of_child hne)) he⟩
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
      iapply IH $$ Hperm Hp Hfd [Hn HP] HΦ [$] [$] [$] [$]
      iexists hc2; iframe; ipureintro; exact hlw.1
    rw [decide_eq_false he4]
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe; ipureintro; exact hlw

theorem os.model.wp_unlinkatLoop_leaf (pfd : w64) (ph : DirPhS) (p c : GoString) (R : Roots) (J : Ino)
    (dq dqn : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hcf : ∀ J', hc.cur !! c ≠ some (.dir J'))
    (hw : dqn = DFrac.own 1 ∨ hc.cur !! c = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osDirFdS pfd J ph ∗
        osNames J (.only [c]) dqn hc ∗ osCallPerm (callKey R p) qc }}
      (App (App (App (Val (@! os.modelUnlinkatLoop)) (Val #pfd)) (Val #c)) (Val #(child p c)))
    {{ (e : w64), RET #e; osPathS R p dq J ∗ osDirFdS pfd J ph ∗ osCallPerm (callKey R p) qc ∗
        ∃ hc', osNames J (.only [c]) dqn hc' ∗
          ⌜LeafOk c hc hc' ∧ (FsNoErrAt (child p c) → hc'.cur !! c = none)⌝ }} := by
  iintro %Φ H HΦ
  have ha : os.RemoveAll.access (GF := GF) (hG := hG) J c dqn (fun _ => emp) ∨ hc.cur !! c = none :=
    by
      rcases hw with rfl | h
      · exact .inl (os.RemoveAll.access_full J c)
      · exact .inr h
  iapply (os.model.wp_unlinkatLoop_leafWith pfd ph p c R J dq dqn hc qc hcN hcf _ ha) $$ [H]
  · icases H with ⟨#Hos, #Hsi, Hp, Hfd, Hn, Hperm⟩
    iframe; iframe #
  iintro !> %e ⟨Hp, Hfd, Hperm, %h', Hn, -, %hs⟩
  iapply HΦ; iframe; ipureintro; exact hs

/-- `openat` loop on a name of the directory `J` (a claim on it, any fraction), through a shared fd
on `J`: an error, always if the name holds no directory, or a fresh shared fd on its directory; under
`AtNoErr`, never an error on a directory. -/
theorem os.model.wp_openatLoop (pfd : w64) (ph : DirPhS) (p c : GoString) (R : Roots) (J : Ino)
    (dq : DFrac) (N : NameSet) (dqn : DFrac) (hc : NamesH) (hcN : NameOk c) (hN : N.Mem c) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osDirFdS pfd J ph ∗ osNames J N dqn hc }}
      (App (App (Val (@! os.modelOpenDirAtLoop)) (Val #pfd)) (Val #c))
    {{ (fd e : w64), RET (PairV #fd #e); osPathS R p dq J ∗ osDirFdS pfd J ph ∗ osNames J N dqn hc ∗
        ⌜AtNoErr c → (∃ K, hc.cur !! c = some (.dir K)) → e = 0⌝ ∗
        (⌜e ≠ 0⌝ ∨ ⌜e = 0⌝ ∗ ∃ K, ⌜hc.cur !! c = some (.dir K)⌝ ∗ osDirFdS fd K .idle) }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hfd, Hn⟩
  wp_for_bind
  iloeb as IH generalizing Hp Hfd Hn HΦ
  wp_for_step
  try wp_auto
  wp_stub os.fsOpenDirAt.impl
  wp_apply +noauto wp_osOpenatS R p c J dq pfd ph N dqn hc hcN hN CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hp Hfd Hn as %fd %e %hdir %hne Hp Hfd Hn Hnew
  try wp_auto
  by_cases he0 : e = W64 0
  · subst he0
    obtain ⟨K, hK⟩ := hdir rfl
    ihave Hnew := Hnew $$ %K %rfl %hK
    rw [decide_eq_false (show W64 0 ≠ W64 4 by decide)]
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe
    isplitr
    · ipureintro; intro _ _; rfl
    iright
    isplitr
    · ipureintro; rfl
    iexists K; iframe; ipureintro; exact hK
  · iclear Hnew
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      wp_for_post
      inext
      iapply IH $$ Hp Hfd Hn HΦ [$] [$] [$] [$]
    rw [decide_eq_false he4]
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe
    isplitr
    · ipureintro; intro hA hK
      rcases hne hA hK with h | h
      · exact absurd h he0
      · exact absurd h he4
    ileft; ipureintro; exact he0

/-- `unlinkat(AT_REMOVEDIR)` loop on a name holding no directory (a fraction of the claim on it),
through a shared fd on its directory: an errno. -/
theorem os.model.wp_rmdiratLoop_none (pfd : w64) (ph : DirPhS) (p c : GoString) (R : Roots) (J : Ino)
    (dq : DFrac) (N : NameSet) (dqn : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hN : N.Mem c)
    (hcf : ∀ J', hc.cur !! c ≠ some (.dir J')) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osDirFdS pfd J ph ∗
        osNames J N dqn hc ∗ osCallPerm (callKey R p) qc }}
      (App (App (App (Val (@! os.modelRmdiratLoop)) (Val #pfd)) (Val #c)) (Val #(child p c)))
    {{ (e : w64), RET #e; ⌜e ≠ 0⌝ ∗ osPathS R p dq J ∗ osDirFdS pfd J ph ∗ osNames J N dqn hc ∗
        osCallPerm (callKey R p) qc }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hfd, Hn, Hperm⟩
  imod osLogLb_0 with #Hlb
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hfd Hn HΦ
  wp_for_step
  icases osCallPerm_child R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsRmdirat.impl
  wp_apply +noauto wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  wp_apply +noauto wp_osRmdiratS_none R p c J dq pfd ph N dqn hc t s0 qc hcN hN hcf CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hp Hfd Hn Hk as %e %he Hperm Hp Hfd Hn
  icases osCallPerm_unchild R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  by_cases he4 : e = W64 4
  · rw [decide_eq_true he4]
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ Hperm Hp Hfd Hn HΦ [$] [$] [$] [$]
  rw [decide_eq_false he4]
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe
  ipureintro; exact he

/-- **`removeAllFrom(pfd, p, c)` of a name holding a file or nothing**: its `unlinkat`; on a failure
naming a directory, a pass whose `openat` fails, then the `unlinkat(AT_REMOVEDIR)`. -/
theorem os.model.wp_removeAllFrom_leafWith (pfd : w64) (ph : DirPhS) (p c : GoString) (R : Roots) (J : Ino)
    (dq dqn : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hcf : ∀ J', hc.cur !! c ≠ some (.dir J'))
    (P : NamesH → IProp GF) (hw : os.RemoveAll.access J c dqn P ∨ hc.cur !! c = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗
        osDirFdS pfd J ph ∗ osNames J (.only [c]) dqn hc ∗ P hc ∗ osCallPerm (callKey R p) qc }}
      (App (App (App (Val (@! os.modelRemoveAllFrom)) (Val #pfd)) (Val #p)) (Val #c))
    {{ (pe : Loc), RET #pe; osPathS R p dq J ∗ osDirFdS pfd J ph ∗ osCallPerm (callKey R p) qc ∗
        os.peOk pe ∗ ∃ hc', osNames J (.only [c]) dqn hc' ∗ P hc' ∗
          ⌜LeafOk c hc hc' ∧ (FsNoErrAt (child p c) → hc'.cur !! c = none)⌝ }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hfd, Hn, HP, Hperm⟩
  have hcN' : (NameSet.only [c]).Mem c := by simp [NameSet.Mem]
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  try wp_auto
  try rw [show p ++ [47#8] ++ c = child p c by simp [child, slashB]]
  wp_apply os.model.wp_unlinkatLoop_leafWith pfd ph p c R J dq dqn hc qc hcN hcf P hw $$ [Hp Hfd Hn HP Hperm]
    as %e ⟨Hp, Hfd, Hperm, %hc', Hn, HP, %hsubw⟩
  · iframe; iframe #
  have hsub := hsubw.1
  have hcf' : ∀ J', hc'.cur !! c ≠ some (.dir J') := fun J' h => hcf J' (hsub.1 c _ h)
  by_cases he0 : e = W64 0
  · rw [decide_eq_true he0]
    try wp_auto
    iapply HΦ
    iframe
    isplitr
    · iapply os.peOk_null
    ipureintro; exact hsubw
  rw [decide_eq_false he0]
  try wp_auto
  by_cases he2 : e = W64 2
  · rw [decide_eq_true he2]
    try wp_auto
    iapply HΦ
    iframe
    isplitr
    · iapply os.peOk_null
    ipureintro; exact hsubw
  rw [decide_eq_false he2]
  try wp_auto
  by_cases hcls : ¬ (e = W64 21 ∨ e = W64 1 ∨ e = W64 13)
  · simp only [not_or] at hcls
    obtain ⟨h21, h1, h13⟩ := hcls
    simp only [decide_eq_false h21, Bool.not_false]
    try wp_auto
    simp only [decide_eq_false h1, Bool.not_false]
    try wp_auto
    simp only [decide_eq_false h13, Bool.not_false]
    try wp_auto
    wp_apply os.modelErrno.wp_proof
    try wp_auto
    wp_apply os.model.wp_pathErrorPtr_errnoV _ _ e he0 $$ Hsys as %pe Hpe
    iapply HΦ
    iframe
    ipureintro; exact hsubw
  rw [Classical.not_not] at hcls
  have he0' := he0
  clear he0 he2
  rcases hcls with rfl | rfl | rfl <;> wp_auto
  all_goals
    -- the passes' loop: on a name holding no directory its first pass returns or breaks
    wp_for_bind
    wp_for_step
    wp_apply os.model.wp_openatLoop pfd ph p c R J dq (.only [c]) dqn hc' hcN hcN' $$ [Hp Hfd Hn]
      as %fd %e' ⟨Hp, Hfd, Hn, -, Hr⟩
    · iframe; iframe #
    icases Hr with (%he' | ⟨%he', %K, %hK, -⟩)
    rotate_left
    · exact absurd hK (hcf' K)
    simp only [decide_eq_false (show e' ≠ W64 0 from he'), Bool.not_false]
    try wp_auto
    by_cases he'2 : e' = W64 2
    · rw [decide_eq_true he'2]
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe
      isplitr
      · iapply os.peOk_null
      ipureintro; exact hsubw
    rw [decide_eq_false he'2]
    try wp_auto
    by_cases he'20 : e' = W64 20
    · rw [decide_eq_true he'20]
      try wp_auto
      wp_apply os.modelErrno.wp_proof
      try wp_auto
      wp_apply os.model.wp_pathErrorPtr_errnoV _ _ _ he0' $$ Hsys as %pe Hpe
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro; exact hsubw
    rw [decide_eq_false he'20]
    try wp_auto
    wp_apply os.modelErrno.wp_proof
    try wp_auto
    wp_apply os.model.wp_pathErrorPtr_errnoV _ _ _ he' $$ Hsys as %pe Hpe
    try wp_auto
    wp_for_post
    wp_apply os.model.wp_rmdiratLoop_none pfd ph p c R J dq (.only [c]) dqn hc' qc hcN hcN' hcf'
      $$ [Hp Hfd Hn Hperm] as %e4 ⟨%he4, Hp, Hfd, Hn, Hperm⟩
    · iframe; iframe #
    try wp_auto
    rw [decide_eq_false (show e4 ≠ W64 0 from he4)]
    try wp_auto
    by_cases he42 : e4 = W64 2
    · rw [decide_eq_true he42]
      try wp_auto
      iapply HΦ
      iframe
      isplitr
      · iapply os.peOk_null
      ipureintro; exact hsubw
    rw [decide_eq_false he42]
    try wp_auto
    by_cases hpn : pe = null
    · simp only [decide_eq_true hpn, Bool.not_true]
      try wp_auto
      wp_apply os.modelErrno.wp_proof
      try wp_auto
      wp_apply os.model.wp_pathErrorPtr_errnoV _ _ _ he4 $$ Hsys as %pe' Hpe'
      iapply HΦ
      iframe
      ipureintro; exact hsubw
    · simp only [decide_eq_false hpn, Bool.not_false]
      try wp_auto
      iapply HΦ
      iframe
      ipureintro; exact hsubw

theorem os.model.wp_removeAllFrom_leaf (pfd : w64) (ph : DirPhS) (p c : GoString) (R : Roots) (J : Ino)
    (dq dqn : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hcf : ∀ J', hc.cur !! c ≠ some (.dir J'))
    (hw : dqn = DFrac.own 1 ∨ hc.cur !! c = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗
        osDirFdS pfd J ph ∗ osNames J (.only [c]) dqn hc ∗ osCallPerm (callKey R p) qc }}
      (App (App (App (Val (@! os.modelRemoveAllFrom)) (Val #pfd)) (Val #p)) (Val #c))
    {{ (pe : Loc), RET #pe; osPathS R p dq J ∗ osDirFdS pfd J ph ∗ osCallPerm (callKey R p) qc ∗
        os.peOk pe ∗ ∃ hc', osNames J (.only [c]) dqn hc' ∗
          ⌜LeafOk c hc hc' ∧ (FsNoErrAt (child p c) → hc'.cur !! c = none)⌝ }} := by
  iintro %Φ H HΦ
  have ha : os.RemoveAll.access (GF := GF) (hG := hG) J c dqn (fun _ => emp) ∨ hc.cur !! c = none :=
    by
      rcases hw with rfl | h
      · exact .inl (os.RemoveAll.access_full J c)
      · exact .inr h
  iapply (os.model.wp_removeAllFrom_leafWith pfd ph p c R J dq dqn hc qc hcN hcf _ ha) $$ [H]
  · icases H with ⟨#Hpkg, #Hos, #Hsi, Hp, Hfd, Hn, Hperm⟩
    iframe; iframe #
  iintro !> %e ⟨Hp, Hfd, Hperm, Hpe, %h', Hn, -, %hs⟩
  iapply HΦ; iframe; ipureintro; exact hs

end proof

end EtcdGrove
end Perennial

end

/-
`os.RemoveAll`'s model on a directory it removes below its top entry (`TrustedCode/os.lean`,
`model.removeAllFrom` over the calls relative to the parent's fd, 2026-12-06, #88 R2): the
`unlinkat`, `openat` and `unlinkat(AT_REMOVEDIR)` loops on the directory `d/b` (`J`) through a
shared fd on `d`'s directory, over the state `rmAllOut` (`RemoveAllDir.lean`). Lean-first; untrusted.
-/
module

public import Proof.os.RemoveAllAt
public import Proof.os.RemoveAllDir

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

/-- `unlinkat` loop on a name holding no file (a fraction of the claim on it), through a shared fd
on its directory: an errno; `EISDIR` on a directory where the file system does not fail. -/
theorem os.model.wp_unlinkatLoop_nofile (pfd : w64) (ph : DirPhS) (p c : GoString) (R : Roots)
    (J : Ino) (dq dqn : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c)
    (hnf : ∀ i, hc.cur !! c ≠ some (.file i)) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osDirFdS pfd J ph ∗
        osNames J (.only [c]) dqn hc ∗ osCallPerm (callKey R p) qc }}
      (App (App (App (Val (@! os.modelUnlinkatLoop)) (Val #pfd)) (Val #c)) (Val #(child p c)))
    {{ (e : w64), RET #e; ⌜e ≠ 0⌝ ∗
        ⌜FsNoErrAt (child p c) → (∃ J', hc.cur !! c = some (.dir J')) → e = EISDIR⌝ ∗
        osPathS R p dq J ∗ osDirFdS pfd J ph ∗ osNames J (.only [c]) dqn hc ∗
        osCallPerm (callKey R p) qc }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hfd, Hn, Hperm⟩
  have hcN' : (NameSet.only [c]).Mem c := by simp [NameSet.Mem]
  imod osLogLb_0 with #Hlb
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hfd Hn HΦ
  wp_for_step
  icases osCallPerm_child R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsUnlinkat.impl
  wp_apply +noauto wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  wp_apply +noauto wp_osUnlinkatS_none R p c J dq pfd ph (.only [c]) dqn hc t s0 qc hcN hcN' hnf
    CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hfd Hn Hk as %e %he %hw Hperm Hp Hfd Hn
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
  isplitr
  · ipureintro; exact he
  ipureintro; exact fun hne hJ => hw (atNoErr_of_child hne) hJ

/-- `unlinkat` loop on the directory `d/b` (the state `rmAllOut`), through a shared fd on `d`'s
directory `j`: an errno, no effect. -/
theorem os.model.wp_unlinkatLoop_dirStW (pfd : w64) (ph : DirPhS) (d b : GoString) (j J : Ino)
    (R : Roots) (dq : DFrac) (h hJ0 : NamesH) (qc : Qp) (hb : NameOk b) (hJ : h.cur !! b = some (.dir J)) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osDirFdS pfd j ph ∗ rmAllOut j b J h hJ0 ∗
        osCallPerm (callKey R d) qc }}
      (App (App (App (Val (@! os.modelUnlinkatLoop)) (Val #pfd)) (Val #b)) (Val #(child d b)))
    {{ (e : w64), RET #e; ⌜e ≠ 0⌝ ∗ osPathS R d dq j ∗ osDirFdS pfd j ph ∗
        os.rmAllOutP j b J h hJ0 (FsNoErrAt (child d b) → e = EISDIR) ∗ osCallPerm (callKey R d) qc }} := by
  iintro %Φ ⟨#Hos, #Hsi, Hp, Hfd, Hst, Hperm⟩ HΦ
  isimp only [rmAllOut] at Hst
  icases Hst with ⟨%h', %hJ', Hb, HJ, %hsub, Hor⟩
  icases Hor with (%hh | ⟨%x, %s, Hlog, %hlog⟩)
  · subst hh
    wp_apply os.model.wp_unlinkatLoop_nofile pfd ph d b R j dq (DFrac.own 1) h' qc hb
      (fun i hi => by rw [hJ] at hi; cases hi) $$ [Hp Hfd Hb Hperm]
      as %e ⟨%he, %hw, Hp, Hfd, Hb, Hperm⟩
    · iframe; iframe #
    iapply HΦ
    iframe
    isplitr
    · ipureintro; exact he
    unfold os.rmAllOutP
    iexists h', hJ'; iframe; isplitr
    · ipureintro; exact hsub
    ileft; ipureintro; exact ⟨rfl, fun hne => hw hne ⟨J, hJ⟩⟩
  · obtain ⟨rfl, hemp⟩ := hlog
    wp_apply os.model.wp_unlinkatLoop_nofile pfd ph d b R j dq (DFrac.own 1) _ qc hb
      (fun i hi => by rw [os.rmDir_cur_none] at hi; cases hi) $$ [Hp Hfd Hb Hperm]
      as %e ⟨%he, %hw, Hp, Hfd, Hb, Hperm⟩
    · iframe; iframe #
    iapply HΦ
    iframe
    isplitr
    · ipureintro; exact he
    unfold os.rmAllOutP
    iexists _, hJ'; iframe; isplitr
    · ipureintro; exact hsub
    iright; iexists x, s; iframe; ipureintro; exact ⟨rfl, hemp⟩

/-- `openat` loop on the directory `d/b` (the state `rmAllOut`), through a shared fd on `d`'s
directory `j`: an error, never where the file system does not fail on `d/b` while `b` is `J`; or a
fresh shared fd on `J`, `b` still `J`. -/
theorem os.model.wp_openatLoop_dirStW (pfd : w64) (ph : DirPhS) (d b : GoString) (j J : Ino)
    (R : Roots) (dq : DFrac) (h hJ0 : NamesH) (hb : NameOk b) (hJ : h.cur !! b = some (.dir J)) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osDirFdS pfd j ph ∗ rmAllOut j b J h hJ0 }}
      (App (App (Val (@! os.modelOpenDirAtLoop)) (Val #pfd)) (Val #b))
    {{ (fd e : w64), RET (PairV #fd #e); osPathS R d dq j ∗ osDirFdS pfd j ph ∗
        ((⌜e ≠ 0⌝ ∗ os.rmAllOutP j b J h hJ0 (¬ FsNoErrAt (child d b))) ∨
         (⌜e = 0⌝ ∗ osDirFdS fd J .idle ∗ os.rmPresent j b J h hJ0)) }} := by
  iintro %Φ ⟨#Hos, #Hsi, Hp, Hfd, Hst⟩ HΦ
  have hbN : (NameSet.only [b]).Mem b := by simp [NameSet.Mem]
  isimp only [rmAllOut] at Hst
  icases Hst with ⟨%h', %hJ', Hb, HJ, %hsub, Hor⟩
  icases Hor with (%hh | ⟨%x, %s, Hlog, %hlog⟩)
  · subst hh
    wp_apply os.model.wp_openatLoop pfd ph d b R j dq (.only [b]) (DFrac.own 1) h' hb hbN
      $$ [Hp Hfd Hb] as %fd %e ⟨Hp, Hfd, Hb, %hne, Ho⟩
    · iframe; iframe #
    iapply HΦ
    iframe
    icases Ho with (%he | ⟨%he, %K, %hK, Hfd'⟩)
    · ileft
      isplitr
      · ipureintro; exact he
      unfold os.rmAllOutP
      iexists h', hJ'; iframe; isplitr
      · ipureintro; exact hsub
      ileft; ipureintro; exact ⟨rfl, fun hA => he (hne (atNoErr_of_child hA) ⟨J, hJ⟩)⟩
    · rw [hJ] at hK; cases hK
      iright
      iframe
      isplitr
      · ipureintro; exact he
      unfold os.rmPresent
      iexists hJ'; iframe; ipureintro; exact hsub
  · obtain ⟨rfl, hemp⟩ := hlog
    wp_apply os.model.wp_openatLoop pfd ph d b R j dq (.only [b]) (DFrac.own 1) _ hb hbN
      $$ [Hp Hfd Hb] as %fd %e ⟨Hp, Hfd, Hb, -, Ho⟩
    · iframe; iframe #
    iapply HΦ
    iframe
    icases Ho with (%he | ⟨%he, %K, %hK, -⟩)
    rotate_left
    · rw [os.rmDir_cur_none] at hK; cases hK
    ileft
    isplitr
    · ipureintro; exact he
    unfold os.rmAllOutP
    iexists _, hJ'; iframe; isplitr
    · ipureintro; exact hsub
    iright; iexists x, s; iframe; ipureintro; exact ⟨rfl, hemp⟩

/-- `unlinkat(AT_REMOVEDIR)` loop on the directory `d/b` (`J`, the state `rmAllOut`), through a
shared fd on `d`'s directory `j`, under the guard `t` (of a path `pg` in `d`'s root's tree): an
errno; the state, perhaps with the removal logged (only on an empty `J`). -/
theorem os.model.wp_rmdiratLoop_dirStW (pfd : w64) (ph : DirPhS) (d b : GoString) (j J : Ino)
    (R : Roots) (qd : Qp) (h hJ0 : NamesH) (q g : Qp) (t sg : Nat) (pg : GoString)
    (hkg : callKey R pg = callKey R (child d b)) (hb : NameOk b) (hJ : h.cur !! b = some (.dir J))
    (hqg : q + g = 1) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗ osDirFdS pfd j ph ∗
        rmAllOut j b J h hJ0 ∗ osCallPerm (callKey R d) q ∗ osGuardS t sg pg g ∗ osLogLb sg }}
      (App (App (App (Val (@! os.modelRmdiratLoop)) (Val #pfd)) (Val #b)) (Val #(child d b)))
    {{ (e : w64), RET #e; osPathS R d (DFrac.own qd) j ∗ osDirFdS pfd j ph ∗
        os.rmAllOutP j b J h hJ0 (FsNoErrAt (child d b) → e = ENOTEMPTY) ∗ osCallPerm (callKey R d) q ∗
        osGuardS t sg pg g }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hfd, Hst, Hperm, Hg, #Hlsg⟩
  have hbN : (NameSet.only [b]).Mem b := by simp [NameSet.Mem]
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hfd Hst Hg HΦ
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsRmdirat.impl
  wp_apply +noauto wp_osCallBeginS R _ q sg CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlsg as %t1 %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  isimp only [rmAllOut] at Hst
  icases Hst with ⟨%h', %hJ', Hb, HJ, %hsub, Hor⟩
  icases Hor with (%hh | ⟨%x, %s, Hlog, %hlog⟩)
  · subst hh
    by_cases hne : ∃ c, (hJ'.cur !! c).isSome
    · obtain ⟨c, hc⟩ := hne
      wp_apply +noauto wp_osRmdiratS_nonempty R d b j J (DFrac.own qd) pfd ph (.only [b])
        (DFrac.own 1) h' (.except []) (DFrac.own 1) hJ' c t1 s0 q hb hbN hJ (by simp [NameSet.Mem]) hc
        CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hfd Hb HJ Hk
        as %e %he %hw Hperm Hp Hfd Hb HJ
      icases osCallPerm_unchild R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
      ihave Hst : os.rmAllOutP j b J h' hJ0 (FsNoErrAt (child d b) → e = ENOTEMPTY) $$ [Hb HJ]
      · unfold os.rmAllOutP; iexists h', hJ'; iframe; isplitr
        · ipureintro; exact hsub
        ileft; ipureintro; exact ⟨rfl, fun hA => hw (atNoErr_of_child hA)⟩
      try wp_auto
      by_cases he4 : e = W64 4
      · rw [decide_eq_true he4]
        try wp_auto
        ihave Hst := os.rmAllOutP_out _ _ _ _ _ _ $$ Hst
        wp_for_post
        inext
        iapply IH $$ Hperm Hp Hfd Hst Hg HΦ [$] [$] [$] [$]
      rw [decide_eq_false he4]
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe
    · have hemp : hJ'.cur = ∅ := by
        apply (GMap.lookup_empty_iff _).1
        intro c
        cases hcc : hJ'.cur !! c with
        | none => rfl
        | some _ => exact absurd ⟨c, by simp [hcc]⟩ hne
      ihave Hk : osCallSG (GF := GF) t1 s0 (child d b) q (some (t, (sg, pg), g)) $$ [Hk Hg]
      · unfold osCallSG; dsimp only; iframe
      have hwh : WholeG R (child d b) q s0 (some (t, (sg, pg), g)) := ⟨congrArg Subtype.val hqg, hs, hkg⟩
      wp_apply +noauto wp_osRmdiratS R d b j J (DFrac.own qd) pfd ph h' hJ' t1 s0 q
        (some (t, (sg, pg), g)) hwh hb hJ hemp CoPset.subseteq_top CoPset.subseteq_top
        $$ Hos Hsi Hp Hfd Hb HJ Hk as %e %hw Hperm Hp Hfd HJ Hres
      isimp only [osCallPermG] at Hperm
      icases Hperm with ⟨Hperm, Hg⟩
      icases osCallPerm_unchild R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
      unfold osNamesAfter
      ihave Hst : os.rmAllOutP j b J h' hJ0 (FsNoErrAt (child d b) → e = ENOTEMPTY) $$ [Hres HJ]
      · unfold os.rmAllOutP
        icases Hres with (⟨%he, Hb⟩ | ⟨%x, Hlog, Hb⟩)
        · iexists h', hJ'; iframe; isplitr
          · ipureintro; exact hsub
          ileft; ipureintro; exact ⟨rfl, fun hne => absurd (hw (atNoErr_of_child hne)) he⟩
        · iexists _, hJ'; iframe; isplitr
          · ipureintro; exact hsub
          iright; iexists x, s0
          isplitl
          · dsimp only [rmDirEnt]; iexact Hlog
          ipureintro; exact ⟨rfl, hemp⟩
      try wp_auto
      by_cases he4 : e = W64 4
      · rw [decide_eq_true he4]
        try wp_auto
        ihave Hst := os.rmAllOutP_out _ _ _ _ _ _ $$ Hst
        wp_for_post
        inext
        iapply IH $$ Hperm Hp Hfd Hst Hg HΦ [$] [$] [$] [$]
      rw [decide_eq_false he4]
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe
  · obtain ⟨rfl, hemp⟩ := hlog
    wp_apply +noauto wp_osRmdiratS_none R d b j (DFrac.own qd) pfd ph (.only [b]) (DFrac.own 1) _ t1 s0 q
      hb hbN (fun J' h'' => by rw [os.rmDir_cur_none] at h''; cases h'') CoPset.subseteq_top
      CoPset.subseteq_top $$ Hos Hsi Hp Hfd Hb Hk as %e %he Hperm Hp Hfd Hb
    icases osCallPerm_unchild R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
    ihave Hst : os.rmAllOutP j b J h hJ0 (FsNoErrAt (child d b) → e = ENOTEMPTY) $$ [Hb HJ Hlog]
    · unfold os.rmAllOutP; iexists _, hJ'; iframe; isplitr
      · ipureintro; exact hsub
      iright; iexists x, s
      isplitl
      · iexact Hlog
      ipureintro; exact ⟨rfl, hemp⟩
    try wp_auto
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      ihave Hst := os.rmAllOutP_out _ _ _ _ _ _ $$ Hst
      wp_for_post
      inext
      iapply IH $$ Hperm Hp Hfd Hst Hg HΦ [$] [$] [$] [$]
    rw [decide_eq_false he4]
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial

end

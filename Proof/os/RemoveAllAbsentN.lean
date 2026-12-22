/-
The proof of `os.RemoveAll.specAbsentN` (stated in
`Spec/go_etcd_io/etcd/server/v3/storage/wal/CreateCallees.lean`): `os.RemoveAll(d/b)` of an
absent `b`, with a fraction of a claim on any names `N` containing `b` (`RemoveAll.lean`'s
`specAbsentS` takes `.only [b]`). The proof is `specAbsentS`'s over the absent case of
`RemoveAllLeaf.lean`'s loops, restated for `N`; on an absent name each step only ends its call, so the
claim is unchanged (2026-11-14).

* `Fs.wp_osUnlinkAbsentSN`, `Fs.wp_osRmdirAbsentSN`: `unlink(2)`/`rmdir(2)` of an absent name with a
  fraction of a claim on names containing it: an errno, no effect (in `RemoveAllAbsentNE.lean` since
  2026-12-11, for the no-error proofs).
* `os.model.wp_{unlinkLoop,rmdirLoop,unlinkatLoop,removeAllFrom}_absentN`: the model's loops on such a
  name (`removeAllFrom` through the parent's fd, its `openat` and `unlinkat(AT_REMOVEDIR)` loops
  `RemoveAllAt.lean`'s, which take any claim).

Lean-first; untrusted.
-/
module

public import Proof.os.RemoveAll
public import Proof.os.RemoveAllAbsentNE
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.CreateCallees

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

/-- `unlink` loop on an absent name (a fraction of a claim on names containing it): an errno. -/
theorem os.model.wp_unlinkLoop_absentN (p c : GoString) (R : Roots) (J : Ino) (N : NameSet)
    (dq dqn : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hN : N.Mem c)
    (hn : hc.cur !! c = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osNames J N dqn hc ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.modelUnlinkLoop)) (Val #(child p c)))
    {{ (e : w64), RET #e; ⌜e ≠ 0⌝ ∗ osPathS R p dq J ∗ osNames J N dqn hc ∗ osCallPerm (callKey R p) qc }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
  imod osLogLb_0 with #Hlb
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hn HΦ
  wp_for_step
  icases osCallPerm_child R p c _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_stub os.fsUnlink.impl
  wp_apply +noauto wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try wp_auto
  wp_apply +noauto wp_osUnlinkAbsentSN R p c J N dq dqn hc t s0 qc hcN hN hn CoPset.subseteq_top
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

/-- `unlinkat` loop on an absent name (a fraction of a claim on names containing it), through a
shared fd on its directory: an errno. -/
theorem os.model.wp_unlinkatLoop_absentN (pfd : w64) (ph : DirPhS) (p c : GoString) (R : Roots)
    (J : Ino) (N : NameSet) (dq dqn : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hN : N.Mem c)
    (hn : hc.cur !! c = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osDirFdS pfd J ph ∗ osNames J N dqn hc ∗
        osCallPerm (callKey R p) qc }}
      (App (App (App (Val (@! os.modelUnlinkatLoop)) (Val #pfd)) (Val #c)) (Val #(child p c)))
    {{ (e : w64), RET #e; ⌜e ≠ 0⌝ ∗ osPathS R p dq J ∗ osDirFdS pfd J ph ∗ osNames J N dqn hc ∗
        osCallPerm (callKey R p) qc }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hfd, Hn, Hperm⟩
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
  wp_apply +noauto wp_osUnlinkatS_none R p c J dq pfd ph N dqn hc t s0 qc hcN hN
    (fun i h => by rw [hn] at h; cases h) CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hp Hfd Hn Hk as %e %he %- Hperm Hp Hfd Hn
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

/-- `rmdir` loop on an absent name (a fraction of a claim on names containing it): an errno. -/
theorem os.model.wp_rmdirLoop_absentN (p c : GoString) (R : Roots) (J : Ino) (N : NameSet)
    (dq dqn : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hN : N.Mem c)
    (hn : hc.cur !! c = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osNames J N dqn hc ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.modelRmdirLoop)) (Val #(child p c)))
    {{ (e : w64), RET #e; ⌜e ≠ 0⌝ ∗ osPathS R p dq J ∗ osNames J N dqn hc ∗ osCallPerm (callKey R p) qc }} := by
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
  wp_apply +noauto wp_osRmdirAbsentSN R p c J N dq dqn hc t s0 qc hcN hN hn CoPset.subseteq_top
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

/-- `removeAllFrom(p, c)` on an absent name (a fraction of a claim on names containing it): an
error pointer, nothing changed. -/
theorem os.model.wp_removeAllFrom_absentN (pfd : w64) (ph : DirPhS) (p c : GoString) (R : Roots)
    (J : Ino) (N : NameSet) (dq dqn : DFrac) (hc : NamesH) (qc : Qp) (hcN : NameOk c) (hN : N.Mem c)
    (hn : hc.cur !! c = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗
        osDirFdS pfd J ph ∗ osNames J N dqn hc ∗ osCallPerm (callKey R p) qc }}
      (App (App (App (Val (@! os.modelRemoveAllFrom)) (Val #pfd)) (Val #p)) (Val #c))
    {{ (pe : Loc), RET #pe; osPathS R p dq J ∗ osDirFdS pfd J ph ∗ osCallPerm (callKey R p) qc ∗
        os.peOk pe ∗ osNames J N dqn hc }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hfd, Hn, Hperm⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  try wp_auto
  try rw [show p ++ [47#8] ++ c = child p c by simp [child, slashB]]
  wp_apply os.model.wp_unlinkatLoop_absentN pfd ph p c R J N dq dqn hc qc hcN hN hn
    $$ [Hp Hfd Hn Hperm] as %e ⟨%he0, Hp, Hfd, Hn, Hperm⟩
  · iframe; iframe #
  rw [decide_eq_false (show e ≠ W64 0 from he0)]
  try wp_auto
  by_cases he2 : e = W64 2
  · rw [decide_eq_true he2]
    try wp_auto
    iapply HΦ
    iframe
    iapply os.peOk_null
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
  rw [Classical.not_not] at hcls
  have he0' := he0
  clear he0 he2
  rcases hcls with rfl | rfl | rfl <;> wp_auto
  all_goals
    wp_for_bind
    wp_for_step
    wp_apply os.model.wp_openatLoop pfd ph p c R J dq N dqn hc hcN hN $$ [Hp Hfd Hn]
      as %fd %e' ⟨Hp, Hfd, Hn, -, Hr⟩
    · iframe; iframe #
    icases Hr with (%he' | ⟨%he', %K, %hK, -⟩)
    rotate_left
    · rw [hn] at hK; cases hK
    simp only [decide_eq_false (show e' ≠ W64 0 from he'), Bool.not_false]
    try wp_auto
    by_cases he'2 : e' = W64 2
    · rw [decide_eq_true he'2]
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe
      iapply os.peOk_null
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
    rw [decide_eq_false he'20]
    try wp_auto
    wp_apply os.modelErrno.wp_proof
    try wp_auto
    wp_apply os.model.wp_pathErrorPtr_errnoV _ _ _ he' $$ Hsys as %pe Hpe
    try wp_auto
    wp_for_post
    wp_apply os.model.wp_rmdiratLoop_none pfd ph p c R J dq N dqn hc qc hcN hN
      (fun J' h => by rw [hn] at h; cases h) $$ [Hp Hfd Hn Hperm] as %e4 ⟨%he4, Hp, Hfd, Hn, Hperm⟩
    · iframe; iframe #
    try wp_auto
    rw [decide_eq_false (show e4 ≠ W64 0 from he4)]
    try wp_auto
    by_cases he42 : e4 = W64 2
    · rw [decide_eq_true he42]
      try wp_auto
      iapply HΦ
      iframe
      iapply os.peOk_null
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
    · simp only [decide_eq_false hpn, Bool.not_false]
      try wp_auto
      iapply HΦ
      iframe

set_option hygiene false in
/-- The end of `RemoveAll` (`RemoveAll.lean`'s): the guard's `LstatDir`, the guard's fraction (half
of `qc`) back. -/
local macro "rm_finN" qc:term:max fin:tacticSeq : tactic => `(tactic| (
  try wp_auto
  -- PORT: which stub? (LstatDirGuardS)
  wp_apply wp_osLstatDirGuardS R (child d b) t sg ($qc).half hp CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hg as %isDir %e5 %- Hg
  icases osCallPerm_unchild R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
  iapply HΦ
  iframe
  isplitl [Hperm Hg]
  · iapply (os.osCallPerm_halves _ $qc).1; iframe
  ($fin)))

theorem os.RemoveAll.wp_proofAbsentN : os.RemoveAll.specAbsentN (GF := GF) (hG := hG) := by
  intro d b j R qd N dqn h qc hb hN hn
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  icases os.osPathS_facts R d _ j b hb $$ Hp with %hpf
  obtain ⟨hd, hp⟩ := hpf
  try wp_auto
  try rw [decide_eq_false (show child d b ≠ [] by simp [child])]
  try wp_auto
  wp_apply os.endsWithDot.wp_proofChild d b hb
  imod osLogLb_0 with #Hlb
  icases (os.osCallPerm_halves _ qc).2 $$ Hperm with ⟨Hg, Hperm⟩
  icases osCallPerm_child R d b _ _ _ $$ Hp Hg with ⟨Hp, Hg⟩
  try wp_auto
  wp_stub os.fsWithCall.impl
  wp_apply +noauto wp_osCallBeginGuardS R _ qc.half 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hg Hlb as %t %sg %- Hg #Hlsg
  try wp_auto
  wp_apply os.model.wp_unlinkLoop_absentN d b R j N (DFrac.own qd) dqn h qc.half hb hN hn
    $$ [Hp Hn Hperm] as %e ⟨%he0, Hp, Hn, Hperm⟩
  · iframe; iframe #
  rw [decide_eq_false (show e ≠ W64 0 from he0)]
  try wp_auto
  wp_apply os.model.wp_rmdirLoop_absentN d b R j N (DFrac.own qd) dqn h qc.half hb hN hn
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
      rm_finN qc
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
        rm_finN qc
          simp only [fmtErrorOkOrNil]; itrivial
      rw [decide_eq_false heo2]
      try wp_auto
      simp only [decide_eq_false (show eo ≠ W64 0 from heo), Bool.not_false]
      try wp_auto
      wp_apply os.modelErrno.wp_proof
      try wp_auto
      wp_apply os.modelPathError.wp_proofOk _ _ eo heo $$ Hsys as %pe #Hok
      rm_finN qc
        iapply (EtcdGrove.fmtErrorOkOrNil_of _) $$ Hok
    · rw [decide_eq_false (show eo ≠ W64 2 by rw [heo]; decide)]
      try wp_auto
      simp only [decide_eq_true (show eo = W64 0 from heo), Bool.not_true]
      try wp_auto
      wp_stub os.fsFdKind.impl
      wp_apply wp_osFdKindDirS fd j .idle CoPset.subseteq_top $$ Hos Hfd as Hfd
      try wp_auto
      wp_apply os.model.wp_removeAllFrom_absentN fd .idle d b R j N (DFrac.own qd) dqn h qc.half hb hN hn
        $$ [Hp Hfd Hn Hperm] as %pe ⟨Hp, Hfd, Hperm, Hpe, Hn⟩
      · iframe; iframe #
      try wp_auto
      wp_stub os.fsDirClose.impl
      wp_apply wp_osDirCloseS fd j _ CoPset.subseteq_top $$ Hos Hfd as %ec
      by_cases hpn : pe = null
      · rw [decide_eq_true hpn]
        rm_finN qc
          simp only [fmtErrorOkOrNil]; itrivial
      rw [decide_eq_false hpn]
      try wp_auto
      wp_apply os.model.wp_prefixPath pe d $$ Hpe as Hpe
      imod os.peOk_fmt pe hpn $$ Hpe with #Hok
      rm_finN qc
        iexact Hok

end proof

end EtcdGrove
end Perennial

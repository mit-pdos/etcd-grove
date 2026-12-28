/-
The proof of `Spec/os/OpenFileS.lean`: the model's `EINTR` loop by Löb induction, each attempt a
`CallBegin` (the log's length at least the claim's last change, `osNames_next`) and the
extension's `Open`. Before the file was created, an attempt opens the atomic update around the
step (`wp_au_step`; the claim on `N ∋ b` whole, `wp_osOpenCreateSN`): an `EINTR` with no effect aborts, any
other result commits. After an attempt created it and returned `EINTR`, the caller's fraction of
the claim names the new file, and the retry opens it (`wp_osOpenFileS`).
-/
module

public import Proof.errors.ErrReadable
public import Proof.os.ErrorOk
public import Spec.os.OpenFileS
public import GooseLang.Ext.Fs.NoErrSpecsOpenFile
public import Proof.os.IgnoringEINTR
public import Proof.os.ForLoeb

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

private theorem os.OpenFile.wp_proofNoneCreateSnc (d b : GoString) (flag : w64) (perm : w32) (R : Roots)
    (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) (r qc : Qp) (Q : Option (Nat × Nat × Ino) → IProp GF)
    (hfl : OpenFlagsOk (flag ||| W64 0x80000).toNat) (hcr : (flag ||| W64 0x80000).toNat / O_CREAT % 2 = 1)
    (htr : (flag ||| W64 0x80000).toNat / O_TRUNC % 2 = 0) (hpm : perm &&& W32 0o600 = W32 0o600)
    (hb : NameOk b) (hN : N.Mem b) (hnd : ∀ J, h.cur !! b ≠ some (.dir J)) (hq : osCrSplit h b none r) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      osCrOwn j N b h none ∗
      osAUnc (osNames j N (DFrac.own r) h) (fun o => iprop(crOut j N b h (DFrac.own r) o ∗ crMeta o)) Q }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      ∃ o, Q o ∗ osCrOutO j N b h none o ∗
        ((∃ (fd : w64) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ crIno b h o i⌝ ∗
            os.ownFile f fd (child d b) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000))) ∨
         ⌜err ≠ interface.nil ∧ f = null⌝ ∗ errReadableOrNil err) }} := by
  obtain ⟨rfl, i0, hi0⟩ := hq
  dsimp only [osCrOwn]
  generalize hfl' : flag ||| W64 0x80000 = fl at hfl hcr htr ⊢
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, #Hlb, Hau⟩
  wp_create_perm (os.CreatePermOk_of_perm _ hpm)
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hau HΦ
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc h.next CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try rw [os.file_ty_eq]
  try rw [os.File_ty_eq]
  try rw [show flag ||| W64 524288 = fl from hfl']
  (try wp_auto)
  · wp_apply +noauto (wp_aunc_step "Open" _ (osNames j N (DFrac.own 1) h)
      (fun o => iprop(crOut j N b h (DFrac.own 1) o ∗ crMeta o)) Q) $$ Hau [Hk Hp HΦ «$res0» «$res1» perm flag name]
    iintro Hw
    iapply wp_osOpenCreateSN R d b j N dq h t s0 qc fl hfl hcr (.inl htr) hb hN hnd hs osN_sub_au osShN_sub_au
      $$ Hos Hsi Hp Hw Hk
    iintro %fd %e Hperm Hp Hres
    icases Hres with (⟨%i, %hi, Hw, Hr⟩ | ⟨%hn, %x, %i, Hlog, Hw, Hm, Hr⟩ | ⟨%he, Hw⟩)
    · -- the file existed
      icases Hr with (%he | ⟨%he, Hfd⟩)
      · by_cases he4 : e = W64 4
        · ileft
          iframe Hw
          iintro Hau
          obtain ⟨-, rfl⟩ := he
          subst he4
          try wp_auto
          try rw [os.file_ty_eq]
          try rw [os.File_ty_eq]
          wp_for_post
          inext
          iapply IH $$ Hperm Hp Hau HΦ [$] [$] [$] [$] [$]
        · iright
          iexists none
          isplitl [Hw]
          · dsimp only [crOut, crMeta]; iframe Hw
          iintro HQ
          obtain ⟨he0, rfl⟩ := he
          try wp_auto
          rw [decide_eq_false (show e ≠ W64 0 from he0)]
          try wp_auto
          rw [decide_eq_false (show e ≠ W64 4 from he4)]
          try wp_auto
          wp_apply os.modelErrno.wp_proof
          try wp_auto
          wp_apply modelPathError_osErr (errReadable (GF := GF) (hG := hG)) _ _ e he0 $$ Hsys as %pe #Hok
          try wp_auto
          wp_for_post
          iapply HΦ
          iframe
          dsimp only [osCrOutO, crMeta]
          iframe
          isplitl []
          · iempintro
          iright
          isplitr
          · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
          iapply (errReadableOrNil_of _) $$ Hok
      · iright
        iexists none
        isplitl [Hw]
        · dsimp only [crOut, crMeta]; iframe Hw
        iintro HQ
        obtain ⟨rfl, hfd0⟩ := he
        try wp_auto
        os_newfile
        wp_for_post_core
        iapply wp_fupd
        try wp_auto
        ipersist name
        ipersist f
        ipersist nonblock
        ipersist appendMode
        imodintro
        iapply HΦ
        iframe
        dsimp only [osCrOutO, crMeta]
        iframe
        ileft
        iexists fd, i
        iframe
        isplitr
        · ipureintro; exact ⟨rfl, hfd0, hi⟩
        unfold os.ownFile os.ownOff
        isplitr [off]
        · iexists _
          iframe
          (repeat' isplitl []) <;> iassumption
        · iexists _
          isplitl []
          · iexact f
          (try rw [show (W64 0 : w64) = 0 from rfl])
          iexact off
    · -- the file created: refuted, `b` was a file
      exfalso; rw [hi0] at hn; cases hn
    · -- an error, no effect
      by_cases he4 : e = W64 4
      · ileft
        iframe Hw
        iintro Hau
        obtain ⟨-, rfl⟩ := he
        subst he4
        try wp_auto
        try rw [os.file_ty_eq]
        try rw [os.File_ty_eq]
        wp_for_post
        inext
        iapply IH $$ Hperm Hp Hau HΦ [$] [$] [$] [$] [$]
      · iright
        iexists none
        isplitl [Hw]
        · dsimp only [crOut, crMeta]; iframe Hw
        iintro HQ
        obtain ⟨he0, rfl⟩ := he
        try wp_auto
        rw [decide_eq_false (show e ≠ W64 0 from he0)]
        try wp_auto
        rw [decide_eq_false (show e ≠ W64 4 from he4)]
        try wp_auto
        wp_apply os.modelErrno.wp_proof
        try wp_auto
        wp_apply modelPathError_osErr (errReadable (GF := GF) (hG := hG)) _ _ e he0 $$ Hsys as %pe #Hok
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        dsimp only [osCrOutO, crMeta]
        iframe
        isplitl []
        · iempintro
        iright
        isplitr
        · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
        iapply (errReadableOrNil_of _) $$ Hok

/-- `os.OpenFile.specCreateSnc` without the error witness (session S6: a helper of the proof below; B4-R (C1′),
2026-12-05: over `osAUnc`). -/
private abbrev os.OpenFile.tripleOldCreateSnc : Prop :=
  ∀ (d b : GoString) (flag : w64) (perm : w32) (R : Roots) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) (qo : Option Qp) (r qc : Qp)
    (Q : Option (Nat × Nat × Ino) → IProp GF),
  OpenFlagsOk (flag ||| W64 0x80000).toNat → (flag ||| W64 0x80000).toNat / O_CREAT % 2 = 1 →
  (flag ||| W64 0x80000).toNat / O_TRUNC % 2 = 0 → perm &&& W32 0o600 = W32 0o600 →
  NameOk b → N.Mem b → (∀ J, h.cur !! b ≠ some (.dir J)) → osCrSplit h b qo r →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      osCrOwn j N b h qo ∗
      osAUnc (osNames j N (DFrac.own r) h) (fun o => iprop(crOut j N b h (DFrac.own r) o ∗ crMeta o)) Q }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      ∃ o, Q o ∗ osCrOutO j N b h qo o ∗
        ((∃ (fd : w64) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ crIno b h o i⌝ ∗
            os.ownFile f fd (child d b) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000))) ∨
         ⌜err ≠ interface.nil ∧ f = null⌝ ∗ errReadableOrNil err) }}

private theorem os.OpenFile.wp_proofOldCreateSnc : os.OpenFile.tripleOldCreateSnc (GF := GF) (hG := hG) := by
  intro d b flag perm R j N dq h qo r qc Q hfl hcr htr hpm hb hN hnd hq
  rcases qo with _ | q
  · exact os.OpenFile.wp_proofNoneCreateSnc d b flag perm R j N dq h r qc Q hfl hcr htr hpm hb hN hnd hq
  dsimp only [osCrOwn, osCrOutO, osCrSplit] at hq ⊢
  generalize hfl' : flag ||| W64 0x80000 = fl at hfl hcr htr ⊢
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hn, Hau⟩
  wp_create_perm (os.CreatePermOk_of_perm _ hpm)
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  imod osNames_next R j _ _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  ihave HSt : iprop((osAUnc (osNames j N (DFrac.own r) h) (fun o => iprop(crOut j N b h (DFrac.own r) o ∗ crMeta o)) Q ∗
      osNames j N (DFrac.own q) h) ∨
    (∃ xs, Q (some xs) ∗ crOut j N b h (DFrac.own q) (some xs)))
    $$ [Hau Hn]
  · ileft; iframe
  wp_for_bind
  iloeb as IH generalizing Hperm Hp HSt HΦ
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc h.next CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try rw [os.file_ty_eq]
  try rw [os.File_ty_eq]
  try rw [show flag ||| W64 524288 = fl from hfl']
  (try wp_auto)
  icases HSt with (⟨Hau, Hn⟩ | ⟨%xs, HQ, Hout⟩)
  · wp_apply +noauto (wp_aunc_step "Open" _ (osNames j N (DFrac.own r) h)
      (fun o => iprop(crOut j N b h (DFrac.own r) o ∗ crMeta o)) Q) $$ Hau [Hn Hk Hp HΦ «$res0» «$res1» perm flag name]
    iintro Hr
    ihave Hw := (osNames_join j _ q r h hq).1 $$ [Hn Hr]
    · iframe
    iapply wp_osOpenCreateSN R d b j N dq h t s0 qc fl hfl hcr (.inl htr) hb hN hnd hs osN_sub_au osShN_sub_au
      $$ Hos Hsi Hp Hw Hk
    iintro %fd %e Hperm Hp Hres
    icases Hres with (⟨%i, %hi, Hw, Hr⟩ | ⟨%hn, %x, %i, Hlog, Hw, Hm, Hr⟩ | ⟨%he, Hw⟩)
    · -- the file existed
      icases (osNames_join j _ q r h hq).2 $$ Hw with ⟨Hn, Hr'⟩
      icases Hr with (%he | ⟨%he, Hfd⟩)
      · by_cases he4 : e = W64 4
        · ileft
          iframe Hr'
          iintro Hau
          obtain ⟨-, rfl⟩ := he
          subst he4
          try wp_auto
          try rw [os.file_ty_eq]
          try rw [os.File_ty_eq]
          wp_for_post
          inext
          iapply IH $$ Hperm Hp [Hau Hn] HΦ [$] [$] [$] [$] [$]
          ileft; iframe
        · iright
          iexists none
          isplitl [Hr']
          · dsimp only [crOut, crMeta]; iframe Hr'
          iintro HQ
          obtain ⟨he0, rfl⟩ := he
          try wp_auto
          rw [decide_eq_false (show e ≠ W64 0 from he0)]
          try wp_auto
          rw [decide_eq_false (show e ≠ W64 4 from he4)]
          try wp_auto
          wp_apply os.modelErrno.wp_proof
          try wp_auto
          wp_apply modelPathError_osErr (errReadable (GF := GF) (hG := hG)) _ _ e he0 $$ Hsys as %pe #Hok
          try wp_auto
          wp_for_post
          iapply HΦ
          iframe
          dsimp only [crOut]
          iframe
          iright
          isplitr
          · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
          iapply (errReadableOrNil_of _) $$ Hok
      · iright
        iexists none
        isplitl [Hr']
        · dsimp only [crOut, crMeta]; iframe Hr'
        iintro HQ
        obtain ⟨rfl, hfd0⟩ := he
        try wp_auto
        os_newfile
        wp_for_post_core
        iapply wp_fupd
        try wp_auto
        ipersist name
        ipersist f
        ipersist nonblock
        ipersist appendMode
        imodintro
        iapply HΦ
        iframe
        dsimp only [crOut, crMeta]
        iframe
        ileft
        iexists fd, i
        iframe
        isplitr
        · ipureintro; exact ⟨rfl, hfd0, hi⟩
        unfold os.ownFile os.ownOff
        isplitr [off]
        · iexists _
          iframe
          (repeat' isplitl []) <;> iassumption
        · iexists _
          isplitl []
          · iexact f
          (try rw [show (W64 0 : w64) = 0 from rfl])
          iexact off
    · -- the file created
      icases (osNames_join j _ q r _ hq).2 $$ Hw with ⟨Hn, Hr'⟩
      unfold osLogged
      icases Hlog with ⟨%hst, #He, #Hl⟩
      iright
      iexists some (x, s0, i)
      isplitl [Hr' Hm]
      · dsimp only [crOut, crMeta, osLogged, crEnt]; iframe; iframe #
        ipureintro; exact ⟨⟨hn, hs⟩, hst⟩
      iintro HQ
      ihave Hout : crOut j N b h (DFrac.own q) (some (x, s0, i)) $$ [Hn]
      · dsimp only [crOut, osLogged, crEnt]; iframe; iframe #
        ipureintro; exact ⟨⟨hn, hs⟩, hst⟩
      icases Hr with (%he | ⟨%he, Hfd⟩)
      · obtain ⟨he0, rfl⟩ := he
        try wp_auto
        rw [decide_eq_false (show e ≠ W64 0 from he0)]
        try wp_auto
        by_cases he4 : e = W64 4
        · rw [decide_eq_true he4]
          try wp_auto
          try rw [os.file_ty_eq]
          try rw [os.File_ty_eq]
          wp_for_post
          inext
          iapply IH $$ Hperm Hp [HQ Hout] HΦ [$] [$] [$] [$] [$]
          iright; iexists (x, s0, i); iframe
        rw [decide_eq_false (show e ≠ W64 4 from he4)]
        try wp_auto
        wp_apply os.modelErrno.wp_proof
        try wp_auto
        wp_apply modelPathError_osErr (errReadable (GF := GF) (hG := hG)) _ _ e he0 $$ Hsys as %pe #Hok
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        iright
        isplitr
        · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
        iapply (errReadableOrNil_of _) $$ Hok
      · obtain ⟨rfl, hfd0⟩ := he
        try wp_auto
        os_newfile
        wp_for_post_core
        iapply wp_fupd
        try wp_auto
        ipersist name
        ipersist f
        ipersist nonblock
        ipersist appendMode
        imodintro
        iapply HΦ
        iframe
        ileft
        iexists fd, i
        iframe
        isplitr
        · ipureintro; exact ⟨rfl, hfd0, rfl⟩
        unfold os.ownFile os.ownOff
        isplitr [off]
        · iexists _
          iframe
          (repeat' isplitl []) <;> iassumption
        · iexists _
          isplitl []
          · iexact f
          (try rw [show (W64 0 : w64) = 0 from rfl])
          iexact off
    · -- an error, no effect
      icases (osNames_join j _ q r h hq).2 $$ Hw with ⟨Hn, Hr'⟩
      by_cases he4 : e = W64 4
      · ileft
        iframe Hr'
        iintro Hau
        obtain ⟨-, rfl⟩ := he
        subst he4
        try wp_auto
        try rw [os.file_ty_eq]
        try rw [os.File_ty_eq]
        wp_for_post
        inext
        iapply IH $$ Hperm Hp [Hau Hn] HΦ [$] [$] [$] [$] [$]
        ileft; iframe
      · iright
        iexists none
        isplitl [Hr']
        · dsimp only [crOut, crMeta]; iframe Hr'
        iintro HQ
        obtain ⟨he0, rfl⟩ := he
        try wp_auto
        rw [decide_eq_false (show e ≠ W64 0 from he0)]
        try wp_auto
        rw [decide_eq_false (show e ≠ W64 4 from he4)]
        try wp_auto
        wp_apply os.modelErrno.wp_proof
        try wp_auto
        wp_apply modelPathError_osErr (errReadable (GF := GF) (hG := hG)) _ _ e he0 $$ Hsys as %pe #Hok
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        dsimp only [crOut]
        iframe
        iright
        isplitr
        · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
        iapply (errReadableOrNil_of _) $$ Hok
  · obtain ⟨x, sx, i⟩ := xs
    have hi : (h.log x (crEnt j b i sx) (<[b := .file i]> h.cur)).cur !! b = some (.file i) := by
      simp only [NamesH.log]; exact GMap.lookup_insert _ _ _
    isimp only [crOut] at Hout
    icases Hout with ⟨%hc, Hlo, Hn⟩
    wp_apply +noauto wp_osOpenFileS R d b j i N dq (DFrac.own q) _ t s0 qc fl
      hfl htr hb
      hN hi CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk
      as %fd %e %hres Hperm Hp Hn Hfd
    ihave Hout : crOut j N b h (DFrac.own q) (some (x, sx, i)) $$ [Hlo Hn]
    · dsimp only [crOut]; iframe; ipureintro; exact hc
    by_cases he0 : e = W64 0
    · subst he0
      have hfd0 : 0 ≤ fd.toInt := by rcases hres with ⟨-, h⟩ | ⟨h, -⟩; exact h; exact absurd rfl h
      ihave Hfd := (show (if W64 0 = (0 : w64) then osFd (GF := GF) fd (DFrac.own 1)
          (openFd i fl) else emp) ⊢ osFd fd (DFrac.own 1) (openFd i fl)
        by split
           · iintro H; iexact H
           · exact absurd rfl ‹_›) $$ Hfd
      try wp_auto
      os_newfile
      wp_for_post_core
      iapply wp_fupd
      try wp_auto
      ipersist name
      ipersist f
      ipersist nonblock
      ipersist appendMode
      imodintro
      iapply HΦ
      iframe
      ileft
      iexists fd, i
      iframe
      isplitr
      · ipureintro; exact ⟨rfl, hfd0, rfl⟩
      unfold os.ownFile os.ownOff
      isplitr [off]
      · iexists _
        iframe
        (repeat' isplitl []) <;> iassumption
      · iexists _
        isplitl []
        · iexact f
        (try rw [show (W64 0 : w64) = 0 from rfl])
        iexact off
    · iclear Hfd
      have hfd : fd = -1 := by rcases hres with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h he0; exact h
      subst hfd
      try wp_auto
      rw [decide_eq_false (show e ≠ W64 0 from he0)]
      try wp_auto
      by_cases he4 : e = W64 4
      · rw [decide_eq_true he4]
        try wp_auto
        try rw [os.file_ty_eq]
        try rw [os.File_ty_eq]
        wp_for_post
        inext
        iapply IH $$ Hperm Hp [HQ Hout] HΦ [$] [$] [$] [$] [$]
        iright; iexists (x, sx, i); iframe
      rw [decide_eq_false (show e ≠ W64 4 from he4)]
      try wp_auto
      wp_apply os.modelErrno.wp_proof
      try wp_auto
      wp_apply modelPathError_osErr (errReadable (GF := GF) (hG := hG)) _ _ e he0 $$ Hsys as %pe #Hok
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe
      iright
      isplitr
      · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
      iapply (errReadableOrNil_of _) $$ Hok

/-- `os.OpenFile.specCreateS` over a semantics with no errors (the former `os.OpenFile.specCreateSNoErr`). -/
private abbrev os.OpenFile.tripleNECreateS : Prop :=
  ∀ (Sio : IoSet) [FsStepSat (NoIoErr Sio)] [FsStepSat (NoMapLockErr Sio)]
    (d b : GoString) (flag : w64) (perm : w32) (R : Roots) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH)
    (qo : Option Qp) (r qc : Qp) (Q : Option (Nat × Nat × Ino) → IProp GF),
  Sio.path (child d b) ∧ PathFits (child d b) →
  OpenFlagsOk (flag ||| W64 0x80000).toNat → (flag ||| W64 0x80000).toNat / O_CREAT % 2 = 1 →
  (flag ||| W64 0x80000).toNat / O_TRUNC % 2 = 0 → perm &&& W32 0o600 = W32 0o600 →
  NameOk b → N.Mem b → (∀ J, h.cur !! b ≠ some (.dir J)) → osCrSplit h b qo r →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      osCrOwn j N b h qo ∗
      osAUnc (osNames j N (DFrac.own r) h) (fun o => iprop(crOut j N b h (DFrac.own r) o ∗ crMeta o)) Q }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      ∃ o, Q o ∗ osCrOutO j N b h qo o ∗
        ∃ (fd : w64) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ crIno b h o i⌝ ∗
          os.ownFile f fd (child d b) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
          osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000)) }}

private theorem os.OpenFile.wp_proofNoneNECreateS (Sio : IoSet) [FsStepSat (NoIoErr Sio)] [FsStepSat (NoMapLockErr Sio)]
    (d b : GoString) (flag : w64) (perm : w32) (R : Roots) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH)
    (r qc : Qp) (Q : Option (Nat × Nat × Ino) → IProp GF)
    (hS : Sio.path (child d b) ∧ PathFits (child d b))
    (hfl : OpenFlagsOk (flag ||| W64 0x80000).toNat) (hcr : (flag ||| W64 0x80000).toNat / O_CREAT % 2 = 1)
    (htr : (flag ||| W64 0x80000).toNat / O_TRUNC % 2 = 0) (hpm : perm &&& W32 0o600 = W32 0o600)
    (hb : NameOk b) (hN : N.Mem b) (hnd : ∀ J, h.cur !! b ≠ some (.dir J)) (hq : osCrSplit h b none r) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      osCrOwn j N b h none ∗
      osAUnc (osNames j N (DFrac.own r) h) (fun o => iprop(crOut j N b h (DFrac.own r) o ∗ crMeta o)) Q }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      ∃ o, Q o ∗ osCrOutO j N b h none o ∗
        ∃ (fd : w64) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ crIno b h o i⌝ ∗
          os.ownFile f fd (child d b) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
          osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000)) }} := by
  obtain ⟨rfl, i0, hi0⟩ := hq
  dsimp only [osCrOwn]
  generalize hfl' : flag ||| W64 0x80000 = fl at hfl hcr htr ⊢
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, #Hlb, Hau⟩
  wp_create_perm (os.CreatePermOk_of_perm _ hpm)
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hau HΦ
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc h.next CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try rw [os.file_ty_eq]
  try rw [os.File_ty_eq]
  try rw [show flag ||| W64 524288 = fl from hfl']
  (try wp_auto)
  · wp_apply +noauto (wp_aunc_step "Open" _ (osNames j N (DFrac.own 1) h)
      (fun o => iprop(crOut j N b h (DFrac.own 1) o ∗ crMeta o)) Q) $$ Hau [Hk Hp HΦ «$res0» «$res1» perm flag name]
    iintro Hw
    iapply wp_osOpenCreateSNE Sio R d b j N dq h t s0 qc fl hfl hcr htr hb hN hnd hs hS osN_sub_au osShN_sub_au
      $$ Hos Hsi Hp Hw Hk
    iintro %fd %e %hPe Hperm Hp Hres
    icases Hres with (⟨%i, %hi, Hw, Hr⟩ | ⟨%hn, %x, %i, Hlog, Hw, Hm, Hr⟩ | ⟨%he, Hw⟩)
    · -- the file existed
      icases Hr with (%he | ⟨%he, Hfd⟩)
      · by_cases he4 : e = W64 4
        · ileft
          iframe Hw
          iintro Hau
          obtain ⟨-, rfl⟩ := he
          subst he4
          try wp_auto
          try rw [os.file_ty_eq]
          try rw [os.File_ty_eq]
          wp_for_post
          inext
          iapply IH $$ Hperm Hp Hau HΦ [$] [$] [$] [$] [$]
        · exact absurd (hPe he.1) he4
      · iright
        iexists none
        isplitl [Hw]
        · dsimp only [crOut, crMeta]; iframe Hw
        iintro HQ
        obtain ⟨rfl, hfd0⟩ := he
        try wp_auto
        os_newfile
        wp_for_post_core
        iapply wp_fupd
        try wp_auto
        ipersist name
        ipersist f
        ipersist nonblock
        ipersist appendMode
        imodintro
        iapply HΦ
        iframe
        dsimp only [osCrOutO, crMeta]
        iframe
        try iexists fd, i
        iframe
        isplitr
        · ipureintro; exact ⟨rfl, hfd0, hi⟩
        unfold os.ownFile os.ownOff
        isplitr [off]
        · iexists _
          iframe
          (repeat' isplitl []) <;> iassumption
        · iexists _
          isplitl []
          · iexact f
          (try rw [show (W64 0 : w64) = 0 from rfl])
          iexact off
    · -- the file created: refuted, `b` was a file
      exfalso; rw [hi0] at hn; cases hn
    · -- an error, no effect
      by_cases he4 : e = W64 4
      · ileft
        iframe Hw
        iintro Hau
        obtain ⟨-, rfl⟩ := he
        subst he4
        try wp_auto
        try rw [os.file_ty_eq]
        try rw [os.File_ty_eq]
        wp_for_post
        inext
        iapply IH $$ Hperm Hp Hau HΦ [$] [$] [$] [$] [$]
      · exact absurd (hPe he.1) he4
private theorem os.OpenFile.wp_proofNECreateS : os.OpenFile.tripleNECreateS (GF := GF) (hG := hG) := by
  intro Sio _ _ d b flag perm R j N dq h qo r qc Q hS hfl hcr htr hpm hb hN hnd hq
  rcases qo with _ | q
  · exact os.OpenFile.wp_proofNoneNECreateS Sio d b flag perm R j N dq h r qc Q hS hfl hcr htr hpm hb hN hnd hq
  dsimp only [osCrOwn, osCrOutO, osCrSplit] at hq ⊢
  generalize hfl' : flag ||| W64 0x80000 = fl at hfl hcr htr ⊢
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hn, Hau⟩
  wp_create_perm (os.CreatePermOk_of_perm _ hpm)
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  imod osNames_next R j _ _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  ihave HSt : iprop((osAUnc (osNames j N (DFrac.own r) h) (fun o => iprop(crOut j N b h (DFrac.own r) o ∗ crMeta o)) Q ∗
      osNames j N (DFrac.own q) h) ∨
    (∃ xs, Q (some xs) ∗ crOut j N b h (DFrac.own q) (some xs)))
    $$ [Hau Hn]
  · ileft; iframe
  wp_for_bind
  iloeb as IH generalizing Hperm Hp HSt HΦ
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc h.next CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try rw [os.file_ty_eq]
  try rw [os.File_ty_eq]
  try rw [show flag ||| W64 524288 = fl from hfl']
  (try wp_auto)
  icases HSt with (⟨Hau, Hn⟩ | ⟨%xs, HQ, Hout⟩)
  · wp_apply +noauto (wp_aunc_step "Open" _ (osNames j N (DFrac.own r) h)
      (fun o => iprop(crOut j N b h (DFrac.own r) o ∗ crMeta o)) Q) $$ Hau [Hn Hk Hp HΦ «$res0» «$res1» perm flag name]
    iintro Hr
    ihave Hw := (osNames_join j _ q r h hq).1 $$ [Hn Hr]
    · iframe
    iapply wp_osOpenCreateSNE Sio R d b j N dq h t s0 qc fl hfl hcr htr hb hN hnd hs hS osN_sub_au osShN_sub_au
      $$ Hos Hsi Hp Hw Hk
    iintro %fd %e %hPe Hperm Hp Hres
    icases Hres with (⟨%i, %hi, Hw, Hr⟩ | ⟨%hn, %x, %i, Hlog, Hw, Hm, Hr⟩ | ⟨%he, Hw⟩)
    · -- the file existed
      icases (osNames_join j _ q r h hq).2 $$ Hw with ⟨Hn, Hr'⟩
      icases Hr with (%he | ⟨%he, Hfd⟩)
      · by_cases he4 : e = W64 4
        · ileft
          iframe Hr'
          iintro Hau
          obtain ⟨-, rfl⟩ := he
          subst he4
          try wp_auto
          try rw [os.file_ty_eq]
          try rw [os.File_ty_eq]
          wp_for_post
          inext
          iapply IH $$ Hperm Hp [Hau Hn] HΦ [$] [$] [$] [$] [$]
          ileft; iframe
        · exact absurd (hPe he.1) he4
      · iright
        iexists none
        isplitl [Hr']
        · dsimp only [crOut, crMeta]; iframe Hr'
        iintro HQ
        obtain ⟨rfl, hfd0⟩ := he
        try wp_auto
        os_newfile
        wp_for_post_core
        iapply wp_fupd
        try wp_auto
        ipersist name
        ipersist f
        ipersist nonblock
        ipersist appendMode
        imodintro
        iapply HΦ
        iframe
        dsimp only [crOut, crMeta]
        iframe
        try iexists fd, i
        iframe
        isplitr
        · ipureintro; exact ⟨rfl, hfd0, hi⟩
        unfold os.ownFile os.ownOff
        isplitr [off]
        · iexists _
          iframe
          (repeat' isplitl []) <;> iassumption
        · iexists _
          isplitl []
          · iexact f
          (try rw [show (W64 0 : w64) = 0 from rfl])
          iexact off
    · -- the file created
      icases (osNames_join j _ q r _ hq).2 $$ Hw with ⟨Hn, Hr'⟩
      unfold osLogged
      icases Hlog with ⟨%hst, #He, #Hl⟩
      iright
      iexists some (x, s0, i)
      isplitl [Hr' Hm]
      · dsimp only [crOut, crMeta, osLogged, crEnt]; iframe; iframe #
        ipureintro; exact ⟨⟨hn, hs⟩, hst⟩
      iintro HQ
      ihave Hout : crOut j N b h (DFrac.own q) (some (x, s0, i)) $$ [Hn]
      · dsimp only [crOut, osLogged, crEnt]; iframe; iframe #
        ipureintro; exact ⟨⟨hn, hs⟩, hst⟩
      icases Hr with (%he | ⟨%he, Hfd⟩)
      · obtain ⟨he0, rfl⟩ := he
        try wp_auto
        rw [decide_eq_false (show e ≠ W64 0 from he0)]
        try wp_auto
        by_cases he4 : e = W64 4
        · rw [decide_eq_true he4]
          try wp_auto
          try rw [os.file_ty_eq]
          try rw [os.File_ty_eq]
          wp_for_post
          inext
          iapply IH $$ Hperm Hp [HQ Hout] HΦ [$] [$] [$] [$] [$]
          iright; iexists (x, s0, i); iframe
        exact absurd (hPe he0) he4
      · obtain ⟨rfl, hfd0⟩ := he
        try wp_auto
        os_newfile
        wp_for_post_core
        iapply wp_fupd
        try wp_auto
        ipersist name
        ipersist f
        ipersist nonblock
        ipersist appendMode
        imodintro
        iapply HΦ
        iframe
        try iexists fd, i
        iframe
        isplitr
        · ipureintro; exact ⟨rfl, hfd0, rfl⟩
        unfold os.ownFile os.ownOff
        isplitr [off]
        · iexists _
          iframe
          (repeat' isplitl []) <;> iassumption
        · iexists _
          isplitl []
          · iexact f
          (try rw [show (W64 0 : w64) = 0 from rfl])
          iexact off
    · -- an error, no effect
      icases (osNames_join j _ q r h hq).2 $$ Hw with ⟨Hn, Hr'⟩
      by_cases he4 : e = W64 4
      · ileft
        iframe Hr'
        iintro Hau
        obtain ⟨-, rfl⟩ := he
        subst he4
        try wp_auto
        try rw [os.file_ty_eq]
        try rw [os.File_ty_eq]
        wp_for_post
        inext
        iapply IH $$ Hperm Hp [Hau Hn] HΦ [$] [$] [$] [$] [$]
        ileft; iframe
      · exact absurd (hPe he.1) he4
  · obtain ⟨x, sx, i⟩ := xs
    have hi : (h.log x (crEnt j b i sx) (<[b := .file i]> h.cur)).cur !! b = some (.file i) := by
      simp only [NamesH.log]; exact GMap.lookup_insert _ _ _
    isimp only [crOut] at Hout
    icases Hout with ⟨%hc, Hlo, Hn⟩
    wp_apply +noauto wp_osOpenFileSNE Sio R d b j i N dq (DFrac.own q) _ t s0 qc fl
      hfl htr hb
      hN hi hS CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk
      as %fd %e %hres Hperm Hp Hn Hfd
    ihave Hout : crOut j N b h (DFrac.own q) (some (x, sx, i)) $$ [Hlo Hn]
    · dsimp only [crOut]; iframe; ipureintro; exact hc
    by_cases he0 : e = W64 0
    · subst he0
      have hfd0 : 0 ≤ fd.toInt := by rcases hres with ⟨-, h⟩ | ⟨h, -⟩; exact h; exact absurd rfl h
      ihave Hfd := (show (if W64 0 = (0 : w64) then osFd (GF := GF) fd (DFrac.own 1)
          (openFd i fl) else emp) ⊢ osFd fd (DFrac.own 1) (openFd i fl)
        by split
           · iintro H; iexact H
           · exact absurd rfl ‹_›) $$ Hfd
      try wp_auto
      os_newfile
      wp_for_post_core
      iapply wp_fupd
      try wp_auto
      ipersist name
      ipersist f
      ipersist nonblock
      ipersist appendMode
      imodintro
      iapply HΦ
      iframe
      try iexists fd, i
      iframe
      isplitr
      · ipureintro; exact ⟨rfl, hfd0, rfl⟩
      unfold os.ownFile os.ownOff
      isplitr [off]
      · iexists _
        iframe
        (repeat' isplitl []) <;> iassumption
      · iexists _
        isplitl []
        · iexact f
        (try rw [show (W64 0 : w64) = 0 from rfl])
        iexact off
    · iclear Hfd
      have hfd : fd = -1 := by rcases hres with ⟨h, -⟩ | ⟨-, h, -⟩; exact absurd h he0; exact h
      subst hfd
      try wp_auto
      rw [decide_eq_false (show e ≠ W64 0 from he0)]
      try wp_auto
      by_cases he4 : e = W64 4
      · rw [decide_eq_true he4]
        try wp_auto
        try rw [os.file_ty_eq]
        try rw [os.File_ty_eq]
        wp_for_post
        inext
        iapply IH $$ Hperm Hp [HQ Hout] HΦ [$] [$] [$] [$] [$]
        iright; iexists (x, sx, i); iframe
      have hE4 : e = EINTR := by rcases hres with ⟨h, -⟩ | ⟨-, -, h⟩; exact absurd h he0; exact h
      exact absurd hE4 he4

/-- **`specCreateSnc`**: by cases on `FsNoErr ∧ PathFits (child d b)`, the error-free triple (its set
of paths covers `d/b`, which fits) or the one without the witness, whose error arm then has
`¬ FsNoErr ∨ ¬ PathFits (child d b)`. -/
theorem os.OpenFile.wp_proofCreateSnc : os.OpenFile.specCreateSnc (GF := GF) (hG := hG) := by
  intro d b flag perm R j N dq h q r qc Q hfl hcr htr hpm hb hN hnd hq
  iintro %Φ Hpre HΦ
  by_cases hne : FsNoErr ∧ PathFits (child d b)
  · obtain ⟨⟨Sio, hSio, hs1, hs2, hsp⟩, hfit⟩ := hne
    haveI := hs1
    haveI := hs2
    iapply os.OpenFile.wp_proofNECreateS Sio d b flag perm R j N dq h q r qc Q ⟨hsp _, hfit⟩ hfl hcr htr hpm hb hN hnd hq
      $$ Hpre
    inext
    iintro %f %err ⟨Hp, Hperm, %o, HQ, Hc, H⟩
    iapply HΦ
    iframe Hp Hperm
    iexists o
    iframe HQ Hc
    ileft; iexact H
  · iapply os.OpenFile.wp_proofOldCreateSnc d b flag perm R j N dq h q r qc Q hfl hcr htr hpm hb hN hnd hq $$ Hpre
    inext
    iintro %f %err ⟨Hp, Hperm, %o, HQ, Hc, H⟩
    iapply HΦ
    iframe Hp Hperm
    iexists o
    iframe HQ Hc
    icases H with (H | ⟨%he, Hok⟩)
    · ileft; iexact H
    · iright; iframe Hok; ipureintro
      exact ⟨he.1, he.2, (Classical.not_and_iff_not_or_not.1 hne)⟩

/-- **`specCreateS`**: `specCreateSnc`, an `osAU` being an `osAUnc` (`osAU_osAUnc`). -/
theorem os.OpenFile.wp_proofCreateS : os.OpenFile.specCreateS (GF := GF) (hG := hG) := by
  intro d b flag perm R j N dq h qo r qc Q hfl hcr htr hpm hb hN hnd hq
  iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hperm, Hn, Hau⟩ HΦ
  iapply os.OpenFile.wp_proofCreateSnc d b flag perm R j N dq h qo r qc Q hfl hcr htr hpm hb hN hnd hq $$ [Hp Hperm Hn Hau] HΦ
  iframe Hpkg Hos Hsi Hp Hperm Hn
  iapply osAU_osAUnc $$ Hau

end proof

end EtcdGrove
end Perennial

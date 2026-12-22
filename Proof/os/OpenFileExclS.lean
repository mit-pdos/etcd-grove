/-
The proof of `Spec/os/OpenFileExclS.lean`: the model's `EINTR` loop by Löb induction, each attempt a
`CallBegin` (the log's length at least the claim's last change, `osNames_next`) and the extension's
`Open`. Before the file was created, an attempt opens the atomic update around the step
(`wp_aunc_step`; the claim whole): of an absent name, `wp_osOpenExclAbsentS` (a create, with or without
its fd, or a failure with no effect); of a name holding something, `wp_osOpenExclSN_exists` (a failure
with no effect). An `EINTR` with no effect aborts, any other result commits. After an attempt created
the file and returned `EINTR`, the caller's fraction of the claim names the new file, and the retry fails
(`wp_osOpenExclSN_exists`).
-/
module

public import Proof.os.ErrorOk
public import Spec.os.OpenFileExclS
public import Proof.os.OpenExclN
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

theorem os.OpenFile.wp_proofCreateExclSnc : os.OpenFile.specCreateExclSnc (GF := GF) (hG := hG) := by
  intro d b flag perm R j dq h q r qc Q hfl hb hq hpm
  generalize hfl' : flag ||| W64 0x80000 = fl at hfl ⊢
  have hcr : fl.toNat / O_CREAT % 2 = 1 := (openExclOk_bits hfl).1
  have hbN : (NameSet.only [b]).Mem b := by simp [NameSet.Mem]
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hn, Hau⟩
  wp_create_perm (os.CreatePermOk_of_perm _ hpm)
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  imod osNames_next R j _ _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  ihave HSt : iprop((osAUnc (osNames j (.only [b]) (DFrac.own r) h) (fun o => iprop(crOut j (.only [b]) b h (DFrac.own r) o ∗ crMeta o)) Q ∗
      osNames j (.only [b]) (DFrac.own q) h) ∨
    (∃ xs, Q (some xs) ∗ crOut j (.only [b]) b h (DFrac.own q) (some xs)))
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
  · wp_apply +noauto (wp_aunc_step "Open" _ (osNames j (.only [b]) (DFrac.own r) h)
      (fun o => iprop(crOut j (.only [b]) b h (DFrac.own r) o ∗ crMeta o)) Q) $$ Hau [Hn Hk Hp HΦ «$res0» «$res1» perm flag name]
    iintro Hr
    ihave Hw := (osNames_join j _ q r h hq).1 $$ [Hn Hr]
    · iframe
    cases hcur : h.cur !! b with
    | none =>
      iapply wp_osOpenExclAbsentS R d b j dq h t s0 qc fl hfl hcr hb hcur hs osN_sub_au osShN_sub_au
        $$ Hos Hsi Hp Hw Hk
      iintro %fd %e Hperm Hp Hres
      icases Hres with (⟨%x, %i, %hfit, Hlog, Hw, Hm, Hr⟩ | ⟨%he, Hw⟩)
      · -- the file created
        icases (osNames_join j _ q r _ hq).2 $$ Hw with ⟨Hn, Hr'⟩
        unfold osLogged
        icases Hlog with ⟨%hst, #He, #Hl⟩
        iright
        iexists some (x, s0, i)
        isplitl [Hr' Hm]
        · dsimp only [crOut, crMeta, osLogged, crEnt]; iframe; iframe #
          ipureintro; exact ⟨⟨hcur, hs⟩, hst⟩
        iintro HQ
        ihave Hout : crOut j (.only [b]) b h (DFrac.own q) (some (x, s0, i)) $$ [Hn]
        · dsimp only [crOut, osLogged, crEnt]; iframe; iframe #
          ipureintro; exact ⟨⟨hcur, hs⟩, hst⟩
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
          wp_apply os.wp_pathError_errnoV _ _ e as %perr #Hok
          try wp_auto
          wp_for_post
          iapply HΦ
          iframe Hp Hperm
          iexists some (x, s0, i)
          iframe HQ Hout
          isplitr
          · ipureintro; intro hne; exact absurd rfl hne
          iright
          ihave %hne := os.errnoPathErr_ne _ _ $$ Hok
          isplitr
          · ipureintro; exact ⟨hne, rfl⟩
          iexists e
          iframe Hok
          ipureintro; exact he0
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
          iframe Hp Hperm
          iexists some (x, s0, i)
          iframe HQ Hout
          isplitr
          · ipureintro; intro hne; exact absurd rfl hne
          ileft
          iexists fd, x, s0, i
          iframe
          isplitr
          · ipureintro; exact ⟨rfl, hfd0, rfl, hfit rfl⟩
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
          wp_apply os.wp_pathError_errnoV _ _ e as %perr #Hok
          try wp_auto
          wp_for_post
          iapply HΦ
          iframe Hp Hperm
          iexists none
          iframe HQ
          isplitl [Hn]
          · dsimp only [crOut]; iexact Hn
          isplitr
          · ipureintro; intro _; rfl
          iright
          ihave %hne := os.errnoPathErr_ne _ _ $$ Hok
          isplitr
          · ipureintro; exact ⟨hne, rfl⟩
          iexists e
          iframe Hok
          ipureintro; exact he0
    | some n =>
      iapply wp_osOpenExclSN_exists R d b j (.only [b]) dq (DFrac.own 1) h t s0 qc fl hfl hb hbN
        (by rw [hcur]; nofun) osN_sub_au osShN_sub_au $$ Hos Hsi Hp Hw Hk
      iintro %e %he0 Hperm Hp Hw
      icases (osNames_join j _ q r h hq).2 $$ Hw with ⟨Hn, Hr'⟩
      by_cases he4 : e = W64 4
      · ileft
        iframe Hr'
        iintro Hau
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
        try wp_auto
        rw [decide_eq_false (show e ≠ W64 0 from he0)]
        try wp_auto
        rw [decide_eq_false (show e ≠ W64 4 from he4)]
        try wp_auto
        wp_apply os.modelErrno.wp_proof
        try wp_auto
        wp_apply os.wp_pathError_errnoV _ _ e as %perr #Hok
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe Hp Hperm
        iexists none
        iframe HQ
        isplitl [Hn]
        · dsimp only [crOut]; iexact Hn
        isplitr
        · ipureintro; intro _; rfl
        iright
        ihave %hne := os.errnoPathErr_ne _ _ $$ Hok
        isplitr
        · ipureintro; exact ⟨hne, rfl⟩
        iexists e
        iframe Hok
        ipureintro; exact he0
  · -- the file was created by an earlier attempt: the retry fails
    obtain ⟨x, sx, i⟩ := xs
    have hi : (h.log x (crEnt j b i sx) (<[b := .file i]> h.cur)).cur !! b = some (.file i) := by
      simp only [NamesH.log]; exact GMap.lookup_insert _ _ _
    isimp only [crOut] at Hout
    icases Hout with ⟨%hc, Hlo, Hn⟩
    wp_apply +noauto wp_osOpenExclSN_exists R d b j (.only [b]) dq (DFrac.own q) _ t s0 qc fl
      hfl hb hbN (by rw [hi]; nofun) CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk
      as %e %he0 Hperm Hp Hn
    ihave Hout : crOut j (.only [b]) b h (DFrac.own q) (some (x, sx, i)) $$ [Hlo Hn]
    · dsimp only [crOut]; iframe; ipureintro; exact hc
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
    wp_apply os.wp_pathError_errnoV _ _ e as %perr #Hok
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe Hp Hperm
    iexists some (x, sx, i)
    iframe HQ Hout
    isplitr
    · ipureintro; intro hne; exact absurd hc.1 hne
    iright
    ihave %hne := os.errnoPathErr_ne _ _ $$ Hok
    isplitr
    · ipureintro; exact ⟨hne, rfl⟩
    iexists e
    iframe Hok
    ipureintro; exact he0

/-- **`specCreateExclS`**: `specCreateExclSnc`, an `osAU` being an `osAUnc` (`osAU_osAUnc`). -/
theorem os.OpenFile.wp_proofCreateExclS : os.OpenFile.specCreateExclS (GF := GF) (hG := hG) := by
  intro d b flag perm R j dq h q r qc Q hfl hb hq hpm
  iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hperm, Hn, Hau⟩ HΦ
  iapply os.OpenFile.wp_proofCreateExclSnc d b flag perm R j dq h q r qc Q hfl hb hq hpm
    $$ [Hp Hperm Hn Hau] HΦ
  iframe Hpkg Hos Hsi Hp Hperm Hn
  iapply osAU_osAUnc $$ Hau

end proof

end EtcdGrove
end Perennial

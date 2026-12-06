/-
The proof of `Spec/os/RemoveAbsentS.lean`: Go's `os.Remove` (`Proof/os/RemoveParts.lean` follows the
same code for a file): `ignoringEINTR` around `syscall.Unlink(name)` (the stub `fsUnlink`: `CallBegin`,
then the extension's `Unlink`), each attempt failing with no effect on a name holding no file
(`wp_osUnlinkSN_none`); then `ignoringEINTR` around `syscall.Rmdir(name)`, each attempt failing on a
name holding no directory (`wp_osRmdirSN_none`); then `&PathError{"remove", name, e}`.
-/
module

public import Spec.os.RemoveAbsentS
public import Proof.os.PkgInit
public import Proof.os.ErrorOk
public import Proof.os.SharedExt
public import Proof.os.UnlinkN
public import Proof.os.IgnoringEINTR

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

theorem os.Remove.wp_proofAbsentS : os.Remove.specAbsentS (GF := GF) (hG := hG) := by
  intro d b j N R dq dqn h qc hb hbN hn
  have hnf : ∀ i, h.cur !! b ≠ some (.file i) := fun i hi => by rw [hn] at hi; cases hi
  have hnd : ∀ J, h.cur !! b ≠ some (.dir J) := fun J hJ => by rw [hn] at hJ; cases hJ
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hn⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  imod osNames_next R j _ _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  try wp_auto
  rw [recv_eq_func_mk]
  -- the unlink loop
  wp_apply (os.wp_ignoringEINTR _
    iprop(name_ptr ↦ child d b ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j N dqn h)
    (fun e => iprop(⌜e ≠ W64 0⌝ ∗ name_ptr ↦ child d b ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j N dqn h)))
    $$ [name Hp Hperm Hn] as %e ⟨%he0, Hname, Hp, Hperm, Hn⟩
  · iframe
    iintro !>
    unfold os.eintrCall
    iintro %Φ' ⟨Hname, Hp, Hperm, Hn⟩ HΦ'
    rw [← recv_eq_func_mk]
    wp_call
    try wp_auto
    irename : (_ ↦ (_ : GoInterface) : IProp GF) => Hres0c
    wp_func_call; wp_call
    try wp_auto
    irename «$res0» => Hres0u
    icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
    wp_stub syscall.fsUnlink.impl
    wp_apply +noauto wp_osCallBeginS R _ qc h.next CoPset.subseteq_top CoPset.subseteq_top
      $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
    iclear Hls
    wp_apply +noauto wp_osUnlinkSN_none R d b j N dq dqn h t s0 qc hb hbN hnf
      CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk as %e %he Hperm Hp Hn
    try wp_auto
    wp_apply wp_errnoErr
    try wp_auto
    iapply HΦ'
    try dsimp only
    by_cases he4 : e = W64 4
    · ileft
      isplitr
      · ipureintro; exact he4
      iframe
    · iright
      isplitr
      · ipureintro; exact he4
      iframe
      ipureintro; exact he
  have h0 : ¬ e = 0 := he0
  simp only [errnoErr, h0, ↓reduceIte]
  try wp_auto
  rw [recv_eq_func_mk]
  -- the rmdir loop
  wp_apply (os.wp_ignoringEINTR _
    iprop(name_ptr ↦ child d b ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j N dqn h)
    (fun e1 => iprop(⌜e1 ≠ W64 0⌝ ∗ name_ptr ↦ child d b ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j N dqn h)))
    $$ [Hname Hp Hperm Hn] as %e1 ⟨%he1, Hname, Hp, Hperm, Hn⟩
  · iframe
    iintro !>
    unfold os.eintrCall
    iintro %Φ' ⟨Hname, Hp, Hperm, Hn⟩ HΦ'
    rw [← recv_eq_func_mk]
    wp_call
    try wp_auto
    irename : (_ ↦ (_ : GoInterface) : IProp GF) => Hres0c
    wp_func_call; wp_call
    try wp_auto
    irename «$res0» => Hres0u
    icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
    wp_stub syscall.fsRmdir.impl
    wp_apply +noauto wp_osCallBeginS R _ qc h.next CoPset.subseteq_top CoPset.subseteq_top
      $$ Hos Hsi Hperm Hlb as %t1 %s1 %hs1 Hk1 Hls1
    iclear Hls1
    wp_apply +noauto wp_osRmdirSN_none R d b j N dq dqn h t1 s1 qc hb hbN hnd
      CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk1 as %e1 %he1 Hperm Hp Hn
    try wp_auto
    wp_apply wp_errnoErr
    try wp_auto
    iapply HΦ'
    try dsimp only
    by_cases he4 : e1 = W64 4
    · ileft
      isplitr
      · ipureintro; exact he4
      iframe
    · iright
      isplitr
      · ipureintro; exact he4
      iframe
      ipureintro; exact he1
  have he1' : ¬ e1 = 0 := he1
  simp only [errnoErr, he1', ↓reduceIte]
  try wp_auto
  by_cases h20 : e1 = W64 20
  · subst h20
    try simp only [decide_true, Bool.not_true]
    iapply wp_fupd
    try wp_auto
    wp_alloc pe as Hpe
    iStructNamed Hpe
    ipersist Op
    ipersist Path
    ipersist Err
    try wp_auto
    imodintro
    iapply HΦ
    isplitr
    · ipureintro; intro hc; cases hc
    isplitr
    · iapply (fmtErrorOkOrNil_of _)
      iapply os.pathError_fmtErrorOk pe _ _ _ $$ Op Path Err
      first
        | (ihave #HeOk := errnoErr_fmtErrorOk e h0 $$ Hsys
           isimp only [errnoErr, h0, ↓reduceIte] at HeOk
           iexact HeOk)
        | (ihave #HeOk := errnoErr_fmtErrorOk e1 he1' $$ Hsys
           isimp only [errnoErr, he1', ↓reduceIte] at HeOk
           iexact HeOk)
    iframe
  · try simp only [decide_eq_false h20, Bool.not_false]
    iapply wp_fupd
    try wp_auto
    wp_alloc pe as Hpe
    iStructNamed Hpe
    ipersist Op
    ipersist Path
    ipersist Err
    try wp_auto
    imodintro
    iapply HΦ
    isplitr
    · ipureintro; intro hc; cases hc
    isplitr
    · iapply (fmtErrorOkOrNil_of _)
      iapply os.pathError_fmtErrorOk pe _ _ _ $$ Op Path Err
      first
        | (ihave #HeOk := errnoErr_fmtErrorOk e h0 $$ Hsys
           isimp only [errnoErr, h0, ↓reduceIte] at HeOk
           iexact HeOk)
        | (ihave #HeOk := errnoErr_fmtErrorOk e1 he1' $$ Hsys
           isimp only [errnoErr, he1', ↓reduceIte] at HeOk
           iexact HeOk)
    iframe

end proof

end EtcdGrove
end Perennial

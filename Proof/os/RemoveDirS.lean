/-
The proof of `Spec/os/RemoveDirS.lean`: Go's `os.Remove` (`Proof/os/RemoveAbsentS.lean` follows the same code
for a name holding nothing): `ignoringEINTR` around `syscall.Unlink(name)` (the stub `fsUnlink`: `CallBegin`,
then the extension's `Unlink`), each attempt failing with no effect on a name holding no file
(`wp_osUnlinkSN_none`); then `ignoringEINTR` around `syscall.Rmdir(name)`, each attempt after a `CallBegin` with
the whole call permission: while `b` still holds `J`, an empty `J` goes through `wp_osRmdirS` (removed, or an
error with no effect), a non-empty one through `wp_osRmdirS_nonempty` (an error, no effect; `J`'s path borrowed
from `d`'s and the claim on `b`, `os.osPathS_borrow`); once `b` is gone (an `EINTR` after the removal), a retry
fails with no effect (`wp_osRmdirSN_none`). Then `nil` on the `rmdir`'s success, else `&PathError{"remove",
name, e}`.
-/
module

public import Spec.os.RemoveDirS
public import Proof.os.PkgInit
public import Proof.os.ErrorOk
public import Proof.os.SharedExt
public import Proof.os.UnlinkN
public import Proof.os.IgnoringEINTR
public import Proof.os.RemoveAllParts
public import Proof.os.RemoveAllExt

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

/-- What `b` holds during the `rmdir` loop: still `J` (the claim at `h`), or nothing (removed: `J` was
empty). -/
def os.rmDirSt (j : Ino) (b : GoString) (h hJ : NamesH) : IProp GF :=
  iprop(osNames j (.only [b]) (DFrac.own 1) h ∨
    ∃ h' : NamesH, osNames j (.only [b]) (DFrac.own 1) h' ∗ ⌜h'.cur !! b = none ∧ hJ.cur = ∅⌝)

theorem os.Remove.wp_proofDirS : os.Remove.specDirS (GF := GF) (hG := hG) := by
  intro d b j J R qd h hJ hb hd
  have hbN : (NameSet.only [b]).Mem b := by simp [NameSet.Mem]
  have hnf : ∀ i, h.cur !! b ≠ some (.file i) := fun i hi => by rw [hd] at hi; cases hi
  have habs : ∀ x s, (h.log x (⟨.remove j b (.dir J), s⟩ : LogEntry)
      (restrictN (.only [b]) (GMap.delete b h.cur))).cur !! b = none := by
    intro x s; simp only [NamesH.log]
    rw [restrictN_lookup _ _ _ hbN]; exact GMap.lookup_delete _ _
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hn, HJ⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  imod osNames_next R j _ _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  try wp_auto
  rw [recv_eq_func_mk]
  -- the unlink loop
  wp_apply (os.ignoringEINTR.wp_proof _
    iprop(name_ptr ↦ child d b ∗ osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
      osNames j (.only [b]) (DFrac.own 1) h)
    (fun e => iprop(⌜e ≠ W64 0⌝ ∗ name_ptr ↦ child d b ∗ osPathS R d (DFrac.own qd) j ∗
      osCallPerm (callKey R d) 1 ∗ osNames j (.only [b]) (DFrac.own 1) h)))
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
    wp_apply +noauto wp_osCallBeginS R _ 1 h.next CoPset.subseteq_top CoPset.subseteq_top
      $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
    iclear Hls
    wp_apply +noauto wp_osUnlinkSN_none R d b j (.only [b]) (DFrac.own qd) (DFrac.own 1) h t s0 1 hb hbN hnf
      CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk as %e %he Hperm Hp Hn
    try wp_auto
    wp_apply errnoErr.wp_proof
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
  wp_apply (os.ignoringEINTR.wp_proof _
    iprop(name_ptr ↦ child d b ∗ osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
      osNames J (.except []) (DFrac.own 1) hJ ∗ os.rmDirSt j b h hJ)
    (fun e1 => iprop(name_ptr ↦ child d b ∗ osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
      osNames J (.except []) (DFrac.own 1) hJ ∗
      ((⌜e1 ≠ W64 0⌝ ∗ osNames j (.only [b]) (DFrac.own 1) h) ∨
       ∃ h' : NamesH, osNames j (.only [b]) (DFrac.own 1) h' ∗ ⌜h'.cur !! b = none ∧ hJ.cur = ∅⌝))))
    $$ [Hname Hp Hperm HJ Hn] as %e1 ⟨Hname, Hp, Hperm, HJ, Hout⟩
  · iframe
    isplitl [Hn]
    · unfold os.rmDirSt; ileft; iexact Hn
    iintro !>
    unfold os.eintrCall
    iintro %Φ' ⟨Hname, Hp, Hperm, HJ, Hst⟩ HΦ'
    rw [← recv_eq_func_mk]
    wp_call
    try wp_auto
    irename : (_ ↦ (_ : GoInterface) : IProp GF) => Hres0c
    wp_func_call; wp_call
    try wp_auto
    irename «$res0» => Hres0u
    icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
    wp_stub syscall.fsRmdir.impl
    wp_apply +noauto wp_osCallBeginS R _ 1 h.next CoPset.subseteq_top CoPset.subseteq_top
      $$ Hos Hsi Hperm Hlb as %t1 %s1 %hs1 Hk1 Hls1
    iclear Hls1
    unfold os.rmDirSt
    icases Hst with (Hn | ⟨%h', Hn, %hh'⟩)
    · -- `b` still holds `J`
      by_cases hne : ∃ c, (hJ.cur !! c).isSome
      · obtain ⟨c, hc⟩ := hne
        rw [← Qp.half_add_half qd]
        icases (osPathS_frac R d qd.half qd.half j).1 $$ Hp with ⟨Hp1, Hp2⟩
        icases os.osPathS_borrow R d b j J qd.half h hb hd $$ [Hp1 Hn] with ⟨%ε, Hpc, Hback⟩
        · iframe
        wp_apply +noauto wp_osRmdirS_nonempty R d b j J (.except []) (DFrac.own qd.half) (DFrac.own ε)
          (DFrac.own 1) hJ c t1 s1 1 hb (by simp [NameSet.Mem]) hc CoPset.subseteq_top
          CoPset.subseteq_top $$ Hos Hsi Hp2 Hpc HJ Hk1 as %e1 %he1 Hperm Hp2 Hpc HJ
        icases Hback $$ Hpc with ⟨Hp1, Hn⟩
        ihave Hp := (osPathS_frac R d qd.half qd.half j).2 $$ [Hp1 Hp2]
        · iframe
        rw [Qp.half_add_half qd]
        try wp_auto
        wp_apply errnoErr.wp_proof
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
          ileft
          iframe
          ipureintro; exact he1
      · have hemp : hJ.cur = ∅ := by
          apply (GMap.lookup_empty_iff _).1
          intro c
          cases hcc : hJ.cur !! c with
          | none => rfl
          | some _ => exact absurd ⟨c, by simp [hcc]⟩ hne
        wp_apply +noauto wp_osRmdirS R d b j J (DFrac.own qd) h hJ t1 s1 hb hd hemp
          CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn HJ Hk1
          as %e1 Hperm Hp HJ Hres
        try wp_auto
        wp_apply errnoErr.wp_proof
        try wp_auto
        iapply HΦ'
        try dsimp only
        unfold osNamesAfter
        icases Hres with (⟨%he1, Hn⟩ | ⟨%x, -, Hn⟩)
        · by_cases he4 : e1 = W64 4
          · ileft
            isplitr
            · ipureintro; exact he4
            iframe
          · iright
            isplitr
            · ipureintro; exact he4
            iframe
            ileft
            iframe
            ipureintro; exact he1
        · by_cases he4 : e1 = W64 4
          · ileft
            isplitr
            · ipureintro; exact he4
            iframe
            iright
            iexists _
            iframe
            ipureintro; exact ⟨habs _ _, hemp⟩
          · iright
            isplitr
            · ipureintro; exact he4
            iframe
            iright
            iexists _
            iframe
            ipureintro; exact ⟨habs _ _, hemp⟩
    · -- `b` holds nothing: removed by an earlier attempt
      have hnd : ∀ J', h'.cur !! b ≠ some (.dir J') := fun J' hJ' => by rw [hh'.1] at hJ'; cases hJ'
      wp_apply +noauto wp_osRmdirSN_none R d b j (.only [b]) (DFrac.own qd) (DFrac.own 1) h' t1 s1 1 hb hbN hnd
        CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk1 as %e1 %he1 Hperm Hp Hn
      try wp_auto
      wp_apply errnoErr.wp_proof
      try wp_auto
      iapply HΦ'
      try dsimp only
      by_cases he4 : e1 = W64 4
      · ileft
        isplitr
        · ipureintro; exact he4
        iframe
        iright
        iexists h'
        iframe
        ipureintro; exact hh'
      · iright
        isplitr
        · ipureintro; exact he4
        iframe
        iright
        iexists h'
        iframe
        ipureintro; exact hh'
  -- after the rmdir loop
  by_cases he10 : e1 = 0
  · subst he10
    simp only [errnoErr, ↓reduceIte]
    try wp_auto
    iapply HΦ
    isplitr
    · iapply fmtErrorOkOrNil_nil
    iframe
    icases Hout with (⟨%hne, -⟩ | ⟨%h', Hn, %hh'⟩)
    · exact absurd rfl hne
    iexists h'
    iframe
    ipureintro
    exact ⟨Or.inl hh'.1, fun hne => absurd hh'.2 hne⟩
  have he1' : ¬ e1 = 0 := he10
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
    · iapply (fmtErrorOkOrNil_of _)
      iapply os.pathError_fmtErrorOk pe _ _ _ $$ Op Path Err
      first
        | (ihave #HeOk := errnoErr_fmtErrorOk e h0 $$ Hsys
           isimp only [errnoErr, h0, ↓reduceIte] at HeOk
           iexact HeOk)
        | (ihave #HeOk := errnoErr_fmtErrorOk _ he1' $$ Hsys
           isimp only [errnoErr, he1', ↓reduceIte] at HeOk
           iexact HeOk)
    iframe
    icases Hout with (⟨-, Hn⟩ | ⟨%h', Hn, %hh'⟩)
    · iexists h
      iframe
      ipureintro
      exact ⟨Or.inr ⟨rfl, fun hc => by cases hc⟩, fun _ => ⟨rfl, fun hc => by cases hc⟩⟩
    · iexists h'
      iframe
      ipureintro
      exact ⟨Or.inl hh'.1, fun hne => absurd hh'.2 hne⟩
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
    · iapply (fmtErrorOkOrNil_of _)
      iapply os.pathError_fmtErrorOk pe _ _ _ $$ Op Path Err
      first
        | (ihave #HeOk := errnoErr_fmtErrorOk e1 he1' $$ Hsys
           isimp only [errnoErr, he1', ↓reduceIte] at HeOk
           iexact HeOk)
        | (ihave #HeOk := errnoErr_fmtErrorOk e h0 $$ Hsys
           isimp only [errnoErr, h0, ↓reduceIte] at HeOk
           iexact HeOk)
    iframe
    icases Hout with (⟨-, Hn⟩ | ⟨%h', Hn, %hh'⟩)
    · iexists h
      iframe
      ipureintro
      exact ⟨Or.inr ⟨rfl, fun hc => by cases hc⟩, fun _ => ⟨rfl, fun hc => by cases hc⟩⟩
    · iexists h'
      iframe
      ipureintro
      exact ⟨Or.inl hh'.1, fun hne => absurd hh'.2 hne⟩

end proof

end EtcdGrove
end Perennial

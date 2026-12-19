/-
The proof of `Spec/os/CreateTemp.lean`: `prefixAndSuffix` and `joinPath` once, then the loop, each attempt
`nextRandom`'s name and one exclusive create in the whole claim (`os.wp_openExclIn`, over
`specCreateExclS`), whose error `IsExist` reads (`os.IsExist.spec`, of the `*PathError` the strengthened
error arm gives). The loop's invariant: the claim at some `hc` whose names but `CreateTemp`'s are as in
`h`. Lean-first.
-/
module

public import Spec.os.CreateTemp
public import Spec.os.nextRandom
public import Spec.os.joinPath
public import Spec.os.IsExist
public import Proof.os.CreateTempAttempt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

/-- The name an attempt opens is `dir/tmpName pattern k`. -/
theorem os.createTemp_name (dir pattern : GoString) (k : w64) (hl : dir.getLast? ≠ some slashB) :
    os.joinPathModel dir (os.tmpPfx pattern) ++ internal.strconv.fmtUint k (W64 10) ++ os.tmpSfx pattern =
      child dir (os.tmpName pattern k) := by
  rw [os.joinPathModel_child dir _ hl]
  simp [os.tmpName, child, List.append_assoc]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

theorem os.CreateTemp.wp_proof
    (wp_prefixAndSuffix : os.prefixAndSuffix.spec (GF := GF) (hG := hG))
    (wp_joinPath : os.joinPath.spec (GF := GF) (hG := hG))
    (wp_nextRandom : os.nextRandom.spec (GF := GF) (hG := hG))
    (wp_IsExist : os.IsExist.spec (GF := GF) (hG := hG))
    (hOpenX : os.OpenFile.specCreateExclS (GF := GF) (hG := hG)) :
    os.CreateTemp.spec (GF := GF) (hG := hG) := by
  intro dir pattern R j dq qc N h hdir hlast hs hn hN
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hn⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  ihave ⟨%xe, #Hxe, -, #Hxeok⟩ := os.errExist_oserror_of_pkgInit $$ Hpkg
  try wp_auto
  rw [decide_eq_false hdir]
  try wp_auto
  wp_apply wp_prefixAndSuffix pattern hs
  try wp_auto
  wp_apply wp_joinPath
  try wp_auto
  irename «prefix» => Hpfx
  irename «suffix» => Hsfx
  irename «try» => Htry
  ihave HI : (∃ (t : w64) (hc : NamesH), "Htry" ∷ try_ptr ↦ t ∗ "Hn" ∷ osNames j N (DFrac.own 1) hc ∗
      "Hp" ∷ osPathS R dir dq j ∗ "Hperm" ∷ osCallPerm (callKey R dir) qc ∗
      "%Hc" ∷ ⌜∀ b, (∀ k : w64, k.toNat < 2 ^ 32 → b ≠ os.tmpName pattern k) → hc.cur !! b = h.cur !! b⌝ ∗
      "%Hnd" ∷ ⌜∀ n, os.namesNoDir j N h n → os.namesNoDir j N hc n⌝ :
      IProp GF) $$ [Htry Hn Hp Hperm]
  · iexists _, h
    iframe
    ipureintro; exact ⟨fun _ _ => rfl, fun _ hs => hs⟩
  wp_for HI
  wp_apply wp_nextRandom $$ [$Hpkg] as %k %hk
  try wp_auto
  rw [os.createTemp_name dir pattern k hlast]
  wp_apply (os.wp_openExclIn hOpenX R dir (os.tmpName pattern k) j dq qc N hc
      (W64 2 ||| W64 64 ||| W64 128) (W32 384)
      (by unfold Fs.OpenExclOk Fs.O_CREAT Fs.O_EXCL Fs.O_CLOEXEC; decide) (by decide)
      (os.tmpName_nameOk pattern k hs hn) (hN k hk))
    $$ [$Hpkg $Hos $Hsi $Hp $Hperm $Hn] as %f %err ⟨Hp, Hperm, %h', Hn, %hother, %hnd1, Hres⟩
  have hc' : ∀ b, (∀ k : w64, k.toNat < 2 ^ 32 → b ≠ os.tmpName pattern k) → h'.cur !! b = h.cur !! b := by
    intro b hb
    rw [hother b (hb k hk), Hc b hb]
  have hnd' : ∀ n, os.namesNoDir j N h n → os.namesNoDir j N h' n := fun n hs => hnd1 n (Hnd n hs)
  try wp_auto
  icases Hres with (⟨%fd, %x, %s0, %i, ⟨%herr, %hfd, %hcur, %hfit⟩, Hl, Hm, Hf, Hoff, Hfd⟩ |
    ⟨⟨%herr, %hf⟩, %e, %he, #Hep⟩)
  · -- the file created: `IsExist(nil)` is false, return it
    subst herr
    wp_apply wp_IsExist interface.nil false $$ [$Hpkg]
    · ileft; ipureintro; exact ⟨rfl, rfl⟩
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe Hp Hperm
    iexists h'
    iframe Hn
    isplitr
    · ipureintro; exact hc'
    isplitr
    · ipureintro; exact hnd'
    ileft
    iexists k, fd, x, s0, i
    iframe Hl Hm Hf Hoff Hfd
    ipureintro; exact ⟨rfl, hk, hfd, hcur, hfit⟩
  · subst hf
    wp_apply wp_IsExist err (os.errnoIsExist e) $$ [$Hpkg]
    · iright; iexists e; iframe Hep; ipureintro; exact ⟨he, rfl⟩
    cases hb : os.errnoIsExist e
    · -- another error: return it
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe Hp Hperm
      iexists h'
      iframe Hn
      isplitr
      · ipureintro; exact hc'
      isplitr
      · ipureintro; exact hnd'
      iright
      isplitr
      · ipureintro; exact ⟨herr, rfl⟩
      iapply (os.errnoPathErr_fmtErrorOkOrNil err e he) $$ Hsys Hep
    · -- the name exists: retry, at most 10000 times
      try wp_auto
      by_cases ht : sint.Z (t + W64 1) < sint.Z (W64 10000)
      · rw [decide_eq_true ht]
        try wp_auto
        wp_for_post
        iframe
        iexists t + W64 1, h'
        iframe
        ipureintro; exact ⟨hc', hnd'⟩
      · rw [decide_eq_false ht]
        try wp_auto
        wp_alloc pe as Hpe
        iStructNamed Hpe
        ipersist Op
        ipersist Path
        ipersist Err
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe Hp Hperm
        iexists h'
        iframe Hn
        isplitr
        · ipureintro; exact hc'
        isplitr
        · ipureintro; exact hnd'
        iright
        isplitr
        · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
        iapply (EtcdGrove.fmtErrorOkOrNil_of _)
        iapply (os.pathError_fmtErrorOk pe _ _ _) $$ Op Path Err Hxeok

end proof

end EtcdGrove
end Perennial

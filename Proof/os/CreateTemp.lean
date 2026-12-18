/-
CreateTemp's loop uses one exclusive-create attempt at a time. P is the
permission to try again, including after a failed attempt that created a
file. S describes the name on success. The ordinary spec keeps the whole
claim. Defrag can instead keep a share in the member's crash invariant.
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

/-- The permission after any failure suffices for another iteration. -/
abbrev os.CreateTemp.attempt (dir pattern : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp)
    (P : IProp GF) (S : GoString → Ino → IProp GF) : Prop :=
  ∀ (k : w64), k.toNat < 2 ^ 32 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ osPathS R dir dq j ∗
      osCallPerm (callKey R dir) qc ∗ P }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child dir (os.tmpName pattern k))))
      (Val #(W64 2 ||| W64 64 ||| W64 128))) (Val #(W32 384)))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
      ((∃ (fd : w64) (x s : Nat) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧
            PathFits (child dir (os.tmpName pattern k))⌝ ∗ S (os.tmpName pattern k) i ∗
          osLogged x (crEnt j (os.tmpName pattern k) i s) ∗ osMeta i (DFrac.own 1) newMeta ∗
          os.ownFile f fd (child dir (os.tmpName pattern k)) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
          osFd fd (DFrac.own 1) (openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000))) ∨
       P ∗ ⌜err ≠ interface.nil ∧ f = null⌝ ∗ ∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e) }}

abbrev os.CreateTemp.withAttempt (dir pattern : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp)
    (P : IProp GF) (S : GoString → Ino → IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ osPathS R dir dq j ∗
      osCallPerm (callKey R dir) qc ∗ P }}
    (App (App (Val (@! os.CreateTemp)) (Val #dir)) (Val #pattern))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
      ((∃ (k fd : w64) (x s : Nat) (i : Ino), ⌜err = interface.nil ∧ k.toNat < 2 ^ 32 ∧ 0 ≤ fd.toInt ∧
            PathFits (child dir (os.tmpName pattern k))⌝ ∗ S (os.tmpName pattern k) i ∗
          osLogged x (crEnt j (os.tmpName pattern k) i s) ∗ osMeta i (DFrac.own 1) newMeta ∗
          os.ownFile f fd (child dir (os.tmpName pattern k)) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
          osFd fd (DFrac.own 1) (openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000))) ∨
       P ∗ ⌜err ≠ interface.nil ∧ f = null⌝ ∗ fmtErrorOkOrNil err) }}

omit [FsSemOk] [go.BasicIntoValInj] in
theorem os.CreateTemp.wp_loop
    (wp_prefixAndSuffix : os.prefixAndSuffix.spec (GF := GF) (hG := hG))
    (wp_joinPath : os.joinPath.spec (GF := GF) (hG := hG))
    (wp_nextRandom : os.nextRandom.spec (GF := GF) (hG := hG))
    (wp_IsExist : os.IsExist.spec (GF := GF) (hG := hG))
    (dir pattern : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp)
    (P : IProp GF) (S : GoString → Ino → IProp GF)
    (hdir : dir ≠ []) (hlast : dir.getLast? ≠ some slashB) (hs : slashB ∉ pattern)
    (attempt : os.CreateTemp.attempt dir pattern R j dq qc P S) :
    os.CreateTemp.withAttempt dir pattern R j dq qc P S := by
  unfold os.CreateTemp.withAttempt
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
  ihave HI : (∃ t : w64, "Htry" ∷ try_ptr ↦ t ∗ "Hn" ∷ P ∗
      "Hp" ∷ osPathS R dir dq j ∗ "Hperm" ∷ osCallPerm (callKey R dir) qc :
      IProp GF) $$ [Htry Hn Hp Hperm]
  · iexists _; iframe
  wp_for HI
  wp_apply wp_nextRandom $$ [$Hpkg] as %k %hk
  try wp_auto
  rw [os.createTemp_name dir pattern k hlast]
  wp_apply (attempt k hk) $$ [$Hpkg $Hos $Hsi $Hp $Hperm $Hn] as %f %err ⟨Hp, Hperm, Hres⟩
  try wp_auto
  icases Hres with (⟨%fd, %x, %s0, %i, ⟨%herr, %hfd, %hfit⟩, Hs, Hl, Hm, Hf, Hoff, Hfd⟩ |
    ⟨Hn, ⟨%herr, %hf⟩, %e, %he, #Hep⟩)
  · -- the file created: `IsExist(nil)` is false, return it
    subst herr
    wp_apply wp_IsExist interface.nil false $$ [$Hpkg]
    · ileft; ipureintro; exact ⟨rfl, rfl⟩
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe Hp Hperm
    ileft
    iexists k, fd, x, s0, i
    iframe Hs Hl Hm Hf Hoff Hfd
    ipureintro; exact ⟨rfl, hk, hfd, hfit⟩
  · subst hf
    wp_apply wp_IsExist err (os.errnoIsExist e) $$ [$Hpkg]
    · iright; iexists e; iframe Hep; ipureintro; exact ⟨he, rfl⟩
    cases hb : os.errnoIsExist e
    · -- another error: return it
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe Hp Hperm
      iright
      iframe Hn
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
        iexists t + W64 1
        iframe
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
        iright
        iframe Hn
        isplitr
        · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
        iapply (EtcdGrove.fmtErrorOkOrNil_of _)
        iapply (os.pathError_fmtErrorOk pe _ _ _) $$ Op Path Err Hxeok

theorem os.CreateTemp.wp_proof
    (wp_prefixAndSuffix : os.prefixAndSuffix.spec (GF := GF) (hG := hG))
    (wp_joinPath : os.joinPath.spec (GF := GF) (hG := hG))
    (wp_nextRandom : os.nextRandom.spec (GF := GF) (hG := hG))
    (wp_IsExist : os.IsExist.spec (GF := GF) (hG := hG))
    (hOpenX : os.OpenFile.specCreateExclS (GF := GF) (hG := hG)) :
    os.CreateTemp.spec (GF := GF) (hG := hG) := by
  intro dir pattern R j dq qc N h hdir hlast hs hn hN
  let unchanged := fun h' : NamesH => ∀ b, (∀ k : w64, k.toNat < 2 ^ 32 → b ≠ os.tmpName pattern k) →
    h'.cur !! b = h.cur !! b
  let P : IProp GF := iprop(∃ hc : NamesH, osNames j N (.own 1) hc ∗ ⌜unchanged hc⌝)
  let S := fun b i => iprop(∃ hc : NamesH, osNames j N (.own 1) hc ∗ ⌜unchanged hc ∧ hc.cur !! b = some (.file i)⌝ : IProp GF)
  have attempt : os.CreateTemp.attempt dir pattern R j dq qc P S := by
    intro k hk
    unfold P S
    iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hperm, %hc, Hn, %hprev⟩ HΦ
    wp_apply (os.wp_openExclIn hOpenX R dir (os.tmpName pattern k) j dq qc N hc
        (W64 2 ||| W64 64 ||| W64 128) (W32 384)
        (by unfold Fs.OpenExclOk Fs.O_CREAT Fs.O_EXCL Fs.O_CLOEXEC; decide) (by decide)
        (os.tmpName_nameOk pattern k hs hn) (hN k hk))
      $$ [$Hpkg $Hos $Hsi $Hp $Hperm $Hn] as %f %err ⟨Hp, Hperm, %h', Hn, %hother, Hres⟩
    have hc' : unchanged h' := fun b hb => (hother b (hb k hk)).trans (hprev b hb)
    iapply HΦ
    iframe Hp Hperm
    icases Hres with (⟨%fd, %x, %s, %i, %hf, Hrest⟩ | Herr)
    · ileft; iexists fd, x, s, i
      iframe Hrest
      isplitr; · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.2⟩
      iexists h'; iframe Hn; ipureintro; exact ⟨hc', hf.2.2.1⟩
    iright; iframe Herr; iexists h'; iframe Hn; ipureintro; exact hc'
  iintro %Φ ⟨#Hpkg, #Hos, #Hsi, Hp, Hperm, Hn⟩ HΦ
  wp_apply (os.CreateTemp.wp_loop wp_prefixAndSuffix wp_joinPath wp_nextRandom wp_IsExist
    dir pattern R j dq qc P S hdir hlast hs attempt) $$ [$Hpkg $Hos $Hsi $Hp $Hperm Hn]
    as %f %err ⟨Hp, Hperm, Hres⟩
  · unfold P; iexists h; iframe Hn; ipureintro; intro _ _; rfl
  iapply HΦ
  iframe Hp Hperm
  isimp only [P, S] at Hres
  icases Hres with (⟨%k, %fd, %x, %s, %i, %hf, ⟨%hc, Hn, %hh⟩, Hrest⟩ | ⟨⟨%hc, Hn, %hh⟩, Herr⟩)
  · iexists hc; iframe Hn
    isplitr; · ipureintro; exact hh.1
    ileft; iexists k, fd, x, s, i; iframe Hrest
    ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hh.2, hf.2.2.2⟩
  iexists hc; iframe Hn
  isplitr; · ipureintro; exact hh
  iright; iexact Herr

end proof

end EtcdGrove
end Perennial

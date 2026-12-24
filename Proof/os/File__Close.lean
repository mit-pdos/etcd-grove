/-
The proof of `Spec/os/File__Close.lean`: a store of -1 to the fd field, and `wp_osClose`.
-/
module

public import Proof.errors.OsErr
public import Spec.os.File__Close
public import Proof.os.ErrorOk
public import GooseLang.Ext.Fs.NoMapLockErrSpecs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- `os.File.Close.spec` without the error witness (session S6: a helper of the proof below). -/
private abbrev os.File.Close.tripleOld (E : GoInterface → IProp GF) : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (d : OsFd),
  {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name (DFrac.own 1) ∗
      osFd (GF := GF) fd (DFrac.own 1) d ∗ lockToks (GF := GF) fd d }}
    (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; os.ownFile f (-1 : w64) name (DFrac.own 1) ∗
      errOrNil E err }}

/-- `os.File.Close.spec` over a semantics with no errors (the former `os.File.Close.specNoErr`). -/
private abbrev os.File.Close.tripleNE : Prop :=
  ∀ (Sio : IoSet) [FsStepSat (NoIoErr Sio)], (∀ st i, Sio.ino st i) →
  ∀ (f : Loc) (fd : w64) (name : GoString) (d : OsFd),
  {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name (DFrac.own 1) ∗
      osFd (GF := GF) fd (DFrac.own 1) d ∗ lockToks (GF := GF) fd d }}
    (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
  {{ RET #(interface.nil : GoInterface); os.ownFile f (-1 : w64) name (DFrac.own 1) }}

private theorem os.File.Close.wp_proofOld (E : GoInterface → IProp GF) [OsErr E] : os.File.Close.tripleOld E (GF := GF) (hG := hG) := by
  intro f fd name d
  unfold os.ownFile
  wp_start as ⟨#Hinv, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, Hosfd, Hlt⟩
  ihave #Hf2 := Hf
  iStructNamed Hf2
  ihave %hnn := typedPointsto_not_null _ _ _ $$ Hf
  try wp_auto
  rw [decide_eq_false hnn]
  try wp_auto
  ihave %hfd0 := osFd_nonneg _ _ _ $$ Hosfd
  rw [decide_eq_false (show fd ≠ W64 (-1) by rintro rfl; exact absurd hfd0 (by decide))]
  try wp_auto
  try wp_auto
  wp_stub os.fsFdKind.impl
  wp_apply wp_osFdKind fd (DFrac.own 1) d CoPset.subseteq_top $$ Hinv Hosfd as Hosfd
  try wp_auto
  wp_stub os.fsClose.impl
  wp_apply wp_osClose fd d CoPset.subseteq_top $$ [Hinv Hosfd Hlt] as %e -
  · iframe; iexact Hinv
  by_cases he : e = W64 0
  · rw [decide_eq_true he]
    try wp_auto
    ihave #Hokn := (errOrNil_nil E)
    iapply HΦ
    iframe Hokn
    iexists inner
    iframe
    (repeat' isplitl []) <;> iassumption
  · rw [decide_eq_false he]
    try wp_auto
    wp_apply modelWrapErrno_osErr E _ inner name e he $$ Hn Hsys as %pe #Hok
    ihave #Hokn := errOrNil_of E _ $$ Hok
    iapply HΦ
    iframe Hokn
    iexists inner
    iframe
    (repeat' isplitl []) <;> iassumption

private theorem os.File.Close.wp_proofNE : os.File.Close.tripleNE (GF := GF) (hG := hG) := by
  intro Sio _ hS f fd name d
  unfold os.ownFile
  wp_start as ⟨#Hinv, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, Hosfd, Hlt⟩
  ihave #Hf2 := Hf
  iStructNamed Hf2
  ihave %hnn := typedPointsto_not_null _ _ _ $$ Hf
  try wp_auto
  rw [decide_eq_false hnn]
  try wp_auto
  ihave %hfd0 := osFd_nonneg _ _ _ $$ Hosfd
  rw [decide_eq_false (show fd ≠ W64 (-1) by rintro rfl; exact absurd hfd0 (by decide))]
  try wp_auto
  try wp_auto
  wp_stub os.fsFdKind.impl
  wp_apply wp_osFdKind fd (DFrac.own 1) d CoPset.subseteq_top $$ Hinv Hosfd as Hosfd
  try wp_auto
  wp_stub os.fsClose.impl
  wp_apply wp_osCloseNE hS fd d CoPset.subseteq_top $$ [Hinv Hosfd Hlt]
  · iframe; iexact Hinv
  iapply HΦ
  iexists inner
  iframe
  (repeat' isplitl []) <;> iassumption

/-- `wp_proof` for any predicate of the error that the OS's errors meet (`OsErr`). -/
theorem os.File.Close.wp_proofErr (E : GoInterface → IProp GF) [OsErr E] : os.File.Close.specErr E (GF := GF) (hG := hG) := by
  intro f fd name d
  iintro %Φ Hpre HΦ
  by_cases hne : FsNoErr
  · obtain ⟨Sio, hSio, hs1, hs2, hsp⟩ := hne
    haveI := hs1
    iapply os.File.Close.wp_proofNE Sio hSio f fd name d $$ Hpre
    inext
    iintro Hfo
    iapply HΦ
    iframe Hfo
    isplitl []
    · ipureintro; left; rfl
    iapply errOrNil_nil E
  · iapply os.File.Close.wp_proofOld E f fd name d $$ Hpre
    inext
    iintro %err ⟨Hfo, #Hok⟩
    iapply HΦ
    iframe Hfo Hok
    ipureintro; right; exact hne

/-- **`Close.spec`**: by cases on `FsNoErr`, the error-free triple (`nil`) or the one without the
witness. -/
theorem os.File.Close.wp_proof : os.File.Close.spec (GF := GF) (hG := hG) :=
  os.File.Close.wp_proofErr (fmtErrorOk (GF := GF) (hG := hG))

end proof

end EtcdGrove
end Perennial

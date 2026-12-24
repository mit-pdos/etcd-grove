/-
The proof of `Spec/os/WriteFileN.lean`, over `OpenFile.specCreateTruncSncN` (the caller's update passed
on), the empty `Write` (`os.File.Write.wp_empty`) and `Close`: `Proof/os/WriteFile.lean`'s
`wp_proofEmptyS` with the claim on any names and the update the caller's. Lean-first.
-/
module

public import Proof.errors.OsErr
public import Spec.os.WriteFileN
public import Spec.os.File__Close
public import Proof.os.OffLong
public import Proof.os.WriteFileLemmas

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

/-- `wp_proofEmptySncN` for any predicate of the error that the OS's errors meet (`OsErr`). -/
theorem os.WriteFile.wp_proofEmptySncNErr (E : GoInterface → IProp GF) [OsErr E] (wp_Open : os.OpenFile.specCreateTruncSncNErr E (GF := GF) (hG := hG))
    (wp_Close : os.File.Close.specErr E (GF := GF) (hG := hG)) :
    os.WriteFile.specEmptySncNErr E (GF := GF) (hG := hG) := by
  intro d b sl dqs perm R j N dq h q r qc Q hb hbN hnone hqr hpm
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, Hn, Hau, Hsl⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_auto
  wp_apply wp_Open d b (W64 1 ||| W64 64 ||| W64 512) perm R j N dq h q r qc Q
      (by simp only [OpenFlagsOk, O_CREAT, O_TRUNC, O_CLOEXEC]; decide) (by decide) (by decide)
      hpm hb hbN hnone hqr $$ [Hp Hperm Hn Hau]
    as %f %err ⟨Hp, Hperm, %o, HQ, Hout, Htr, Hr⟩
  · iframe; (repeat' isplitl []) <;> iassumption
  ihave Htr := os.crTr_false _ o $$ Htr
  icases Hr with (⟨%fd, %i, ⟨%herr, %hfd, %hio⟩, Hf, Ho, Hfd⟩ | ⟨%herr, #Hfe⟩)
  · subst herr
    wp_auto
    wp_apply os.File.Write.wp_emptyErr E f fd (child d b) (DFrac.own 1) sl dqs (W64 0) hfd
      $$ [Hf Ho Hsl] as %n %e ⟨-, Hf, Ho, Hsl, #He⟩
    · iframe; try iframe #
    have hsome : o.isSome = true := by
      rcases o with _ | ⟨x, s, i'⟩
      · simp only [crIno] at hio; rw [hnone] at hio; cases hio
      · rfl
    wp_apply wp_Close f fd (child d b) _ $$ [Hf Hfd] as %e1 ⟨-, -, #He1⟩
    · iframe; isplitr; iassumption; iapply lockToks_unlocked <;> rfl
    cases e1 <;> cases e <;> wp_auto <;>
      (iapply HΦ; isplitr; (· first | iexact He | iexact He1 | iapply errOrNil_nil E);
        iframe; ipureintro; intro _; exact hsome)
  · obtain ⟨herr, rfl⟩ := herr
    cases err with
    | nil => exact absurd rfl herr
    | ok i =>
      wp_auto
      iapply HΦ
      isplitr
      · iexact Hfe
      iframe
      ipureintro; intro hc; cases hc

theorem os.WriteFile.wp_proofEmptySncN
    (wp_Open : os.OpenFile.specCreateTruncSncNErr (fmtErrorOk (GF := GF) (hG := hG)) (GF := GF) (hG := hG))
    (wp_Close : os.File.Close.spec (GF := GF) (hG := hG)) :
    os.WriteFile.specEmptySncN (GF := GF) (hG := hG) :=
  os.WriteFile.wp_proofEmptySncNErr (fmtErrorOk (GF := GF) (hG := hG)) wp_Open wp_Close

end proof

end EtcdGrove
end Perennial

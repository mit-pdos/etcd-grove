/-
The proof of `Spec/os/WriteFileTrunc.lean`, over `os.OpenFile.wp_proofTruncS` (the truncating open of
an existing file), the empty `Write` (`os.File.Write.wp_empty`) and `Close`, as
`os.WriteFile.wp_proofEmptyS`. Lean-first.
-/
module

public import Proof.errors.OsErr
public import Spec.os.WriteFileTrunc
public import Spec.os.File__Close
public import Proof.os.OffLong
public import Proof.os.OpenFileTruncLemmas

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

/-- A file held whole after a truncation is held whole (`trFile i P` forgets `P`'s facts). -/
theorem trFile_false (i : Ino) (P : Prop) : trFile (GF := GF) i P ⊢ trFile i False :=
  trFile_mono i P False False.elim

/-- `wp_proofTruncS` for any predicate of the error that the OS's errors meet (`OsErr`). -/
theorem os.WriteFile.wp_proofTruncSErr (E : GoInterface → IProp GF) [OsErr E] (wp_Close : os.File.Close.specErr E (GF := GF) (hG := hG)) :
    os.WriteFile.specTruncSErr E (GF := GF) (hG := hG) := by
  intro d b sl dqs perm R j i N dq dqn h qc hb hN hi hpm
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, Hn, Htr, Hsl⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_auto
  wp_apply os.OpenFile.wp_proofTruncSErr E d b (W64 1 ||| W64 64 ||| W64 512) perm R j i N dq dqn h qc
      (by simp only [OpenFlagsOk, O_CREAT, O_TRUNC, O_CLOEXEC]; decide) (by decide) (os.CreatePermOk_of_perm _ hpm) hb hN hi
      $$ [Hp Hn Hperm Htr] as %f %err ⟨Hp, Hn, Hperm, Htr, Hr⟩
  · iframe; (repeat' isplitl []) <;> iassumption
  ihave Htr := trFile_false i _ $$ Htr
  icases Hr with (⟨%fd, ⟨%herr, %hfd⟩, Hf, Ho, Hfd⟩ | ⟨%herr, #Hfe, -⟩)
  · subst herr
    wp_auto
    wp_apply os.File.Write.wp_emptyErr E f fd (child d b) (DFrac.own 1) sl dqs (W64 0) hfd
      $$ [Hf Ho Hsl] as %n %e ⟨-, Hf, Ho, Hsl, #He⟩
    · iframe; try iframe #
    wp_apply wp_Close f fd (child d b) _ $$ [Hf Hfd] as %e1 ⟨-, -, #He1⟩
    · iframe; isplitr; iassumption; iapply lockToks_unlocked <;> rfl
    cases e1 <;> cases e <;> wp_auto <;>
      (iapply HΦ; isplitr; (· first | iexact He | iexact He1 | iapply errOrNil_nil E); iframe)
  · obtain ⟨herr, rfl⟩ := herr
    cases err with
    | nil => exact absurd rfl herr
    | ok e =>
      wp_auto
      iapply HΦ
      isplitr
      · iexact Hfe
      iframe

theorem os.WriteFile.wp_proofTruncS (wp_Close : os.File.Close.spec (GF := GF) (hG := hG)) :
    os.WriteFile.specTruncS (GF := GF) (hG := hG) :=
  os.WriteFile.wp_proofTruncSErr (fmtErrorOk (GF := GF) (hG := hG)) wp_Close

end proof

end EtcdGrove
end Perennial

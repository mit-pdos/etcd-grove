/- Lean-first (no Rocq counterpart).
The proof of `Spec/os/WriteFileTruncNE.lean`: `Proof/os/WriteFileTrunc.lean`'s proof where the file system cannot
fail: the truncating open succeeds (`os.OpenFile.wp_proofTruncS`'s error arm needs `¬ (FsNoErrOn … ∧ PathFits …)`), the
empty `Write` answers `(0, nil)` (`os.File.Write.specEmptyNE`, a hypothesis, #92 7629824180), `Close` answers `nil`
(`os.File.Close.spec`: an error only without `FsNoErr`).
-/
module

public import Spec.os.WriteFileTruncNE
public import Spec.os.File__WriteEmptyNE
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

theorem os.WriteFile.wp_proofTruncSNE (wp_Write : os.File.Write.specEmptyNE (GF := GF) (hG := hG))
    (wp_Close : os.File.Close.spec (GF := GF) (hG := hG)) :
    os.WriteFile.specTruncSNE (GF := GF) (hG := hG) := by
  intro d b sl dqs perm R j i N dq dqn h qc hb hN hi hpm hNE hfit
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, Hn, Htr, Hsl⟩
  wp_auto
  wp_apply os.OpenFile.wp_proofTruncS d b (W64 1 ||| W64 64 ||| W64 512) perm R j i N dq dqn h qc
      (by simp only [OpenFlagsOk, O_CREAT, O_TRUNC, O_CLOEXEC]; decide) (by decide) (os.CreatePermOk_of_perm _ hpm) hb hN hi
      $$ [Hp Hn Hperm Htr] as %f %err ⟨Hp, Hn, Hperm, Htr, Hr⟩
  · iframe; (repeat' isplitl []) <;> iassumption
  ihave Htr := trFile_mono i _ False False.elim $$ Htr
  icases Hr with (⟨%fd, ⟨%herr, %hfd⟩, Hf, Ho, Hfd⟩ | ⟨%herr, -, %hW⟩)
  · subst herr
    wp_auto
    wp_apply wp_Write f fd (child d b) (DFrac.own 1) sl dqs (W64 0) (DFrac.own 1)
      (openFd i ((W64 1 ||| W64 64 ||| W64 512) ||| W64 0x80000)) hNE (by simp only [openFd, O_RDONLY]; decide) hfd
      $$ [Hf Ho Hsl Hfd] as ⟨Hf, Ho, Hsl, Hfd⟩
    · iframe; iframe #
    wp_apply wp_Close f fd (child d b) _ $$ [Hf Hfd] as %e1 ⟨-, %he1, -⟩
    · iframe; isplitr; iassumption; iapply lockToks_unlocked <;> rfl
    have he1' : e1 = interface.nil := he1.resolve_right (fun h => h hNE)
    subst he1'
    wp_auto
    iapply HΦ
    iframe
  · exact absurd ⟨hNE.on, hfit⟩ hW

end proof

end EtcdGrove
end Perennial

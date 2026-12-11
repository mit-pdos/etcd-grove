/-
The proof of `Spec/os/WriteFileDirN.lean`, over `os.OpenFile.specCreateDirN`: `os.WriteFile`'s open fails, and its
error is returned (`Proof/os/WriteFileN.lean`'s error arm). Lean-first.
-/
module

public import Spec.os.WriteFileDirN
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

theorem os.WriteFile.wp_proofDirN (wp_Open : os.OpenFile.specCreateDirN (GF := GF) (hG := hG)) :
    os.WriteFile.specDirN (GF := GF) (hG := hG) := by
  intro d b sl dqs bs perm R j J N dq dqn h qc hb hbN hJ hpm
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, Hn, Hsl⟩
  wp_auto
  wp_apply wp_Open d b (W64 1 ||| W64 64 ||| W64 512) perm R j J N dq dqn h qc
      (by simp only [OpenFlagsOk, O_CREAT, O_TRUNC, O_CLOEXEC]; decide) (by decide) hpm hb hbN hJ
      $$ [Hp Hperm Hn] as %f %err ⟨%herr, #Hfe, Hp, Hperm, Hn⟩
  · iframe; (repeat' isplitl []) <;> iassumption
  obtain ⟨herr, rfl⟩ := herr
  cases err with
  | nil => exact absurd rfl herr
  | ok e =>
    wp_auto
    iapply HΦ
    iframe Hp Hperm Hn Hsl
    isplitr
    · ipureintro; exact herr
    iexact Hfe

end proof

end EtcdGrove
end Perennial

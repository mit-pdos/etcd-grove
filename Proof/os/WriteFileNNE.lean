/- Lean-first (no Rocq counterpart).

The proof of `Spec/os/WriteFileNNE.lean`: `Proof/os/WriteFileN.lean`'s proof where the file system cannot
fail: the open succeeds (`os.OpenFile.specCreateTruncSncNW`'s witness), the empty `Write` answers `(0, nil)`
on the fd open for writing (`os.File.Write.specEmptyNE`, the model's empty write as the
extension's step, #92 7629824180), `Close` answers `nil` (`os.File.Close.spec`: an error only without `FsNoErr`).
-/
module

public import Spec.os.WriteFileNNE
public import Spec.os.OpenFileTruncSNW
public import Spec.os.File__WriteEmptyNE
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

theorem os.WriteFile.wp_proofEmptySncNNE (wp_Open : os.OpenFile.specCreateTruncSncNW (GF := GF) (hG := hG))
    (wp_Write : os.File.Write.specEmptyNE (GF := GF) (hG := hG))
    (wp_Close : os.File.Close.spec (GF := GF) (hG := hG)) :
    os.WriteFile.specEmptySncNNE (GF := GF) (hG := hG) := by
  intro d b sl dqs perm R j N dq h q r qc Q hb hbN hnone hqr hpm hNE hfit
  have hneC : FsNoErrAt (child d b) := ⟨hNE.on, hfit⟩
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, Hn, Hau, Hsl⟩
  wp_auto
  wp_apply wp_Open d b (W64 1 ||| W64 64 ||| W64 512) perm R j N dq h q r qc Q
      (by simp only [OpenFlagsOk, O_CREAT, O_TRUNC, O_CLOEXEC]; decide) (by decide) (by decide)
      hpm hb hbN hnone hqr $$ [Hp Hperm Hn Hau]
    as %f %err ⟨Hp, Hperm, %o, HQ, Hout, Htr, Hr⟩
  · iframe; (repeat' isplitl []) <;> iassumption
  ihave Htr := os.crTr_false _ o $$ Htr
  icases Hr with (⟨%fd, %i, ⟨%herr, %hfd, %hio⟩, Hf, Ho, Hfd⟩ | ⟨%herr, -⟩)
  · subst herr
    wp_auto
    wp_apply wp_Write f fd (child d b) (DFrac.own 1) sl dqs (W64 0) (DFrac.own 1)
      (openFd i ((W64 1 ||| W64 64 ||| W64 512) ||| W64 0x80000)) hNE (by simp only [openFd, O_RDONLY]; decide) hfd
      $$ [Hf Ho Hsl Hfd] as ⟨Hf, Ho, Hsl, Hfd⟩
    · iframe; iexact Hinv
    have hsome : o.isSome = true := by
      rcases o with _ | ⟨x, s, i'⟩
      · simp only [crIno] at hio; rw [hnone] at hio; cases hio
      · rfl
    wp_apply wp_Close f fd (child d b) _ $$ [Hf Hfd] as %e1 ⟨-, %he1, -⟩
    · iframe; isplitr; iassumption; iapply lockToks_unlocked <;> rfl
    have he1' : e1 = interface.nil := he1.resolve_right (fun h => h hNE)
    subst he1'
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact hsome
  · exact absurd hneC herr.2.2

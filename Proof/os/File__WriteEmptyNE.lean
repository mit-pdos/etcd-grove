/- Lean-first (no Rocq counterpart).

The proof of `Spec/os/File__WriteEmptyNE.lean`: `os.File.Write.wp_emptyNE` (`Proof/os/OffLong.lean`: the
model's empty `Write` as the extension's `WriteEmpty` step, error-free under `FsNoErrIno`), with the spec's
`FsNoErr` weakened to `FsNoErrIno` by `FsNoErr.on` (2026-12-11, #92 7629824180).
-/
module

public import Spec.os.File__WriteEmptyNE
public import Proof.os.OffLong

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

theorem os.File.Write.wp_proofEmptyNE : os.File.Write.specEmptyNE (GF := GF) (hG := hG) := by
  intro f fd name dqf sl dqs o dqd d hNE hw hfd
  iintro %Φ ⟨#Hinv, Hf, Ho, Hsl, Hfd⟩ HΦ
  iapply os.File.Write.wp_emptyNE f fd name dqf sl dqs o dqd d hfd hw $$ [Hf Ho Hsl Hfd]
  · iframe; iexact Hinv
  inext
  iintro %n %err ⟨%h, Hfd, Hf, Ho, Hsl, -, -⟩
  obtain ⟨rfl, herr⟩ := h
  rw [herr (FsNoErr.on hNE)]
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

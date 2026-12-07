/-
A spine's two halves, for `os.RemoveAll`'s proofs (`RemoveAllSub.lean`: `model.removeAllFrom`, over the
calls relative to the parent's fd since #88 R2, is proved there for every entry, the directory of
`specDirS` included). Lean-first; untrusted.
-/
module

public import Perennial.Proof.internal.gomodel.Link
public import Proof.os.RemoveAllDir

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

/-- A spine's two halves. -/
theorem os.osPathS_halves (R : Roots) (d : GoString) (qd : Qp) (j : Ino) :
    osPathS (GF := GF) R d (DFrac.own qd.half) j ∗ osPathS R d (DFrac.own qd.half) j ⊣⊢
      osPathS R d (DFrac.own qd) j := by
  have h := osPathS_frac (GF := GF) R d qd.half qd.half j
  rw [Qp.half_add_half] at h
  exact ⟨h.2, h.1⟩

end proof

end EtcdGrove
end Perennial

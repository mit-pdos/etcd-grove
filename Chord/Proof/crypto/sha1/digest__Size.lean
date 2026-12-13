/- Lean-first (no Rocq counterpart). The proof of the library gap's spec (Chord/Spec/crypto/sha1/digest__Size.lean). -/
module

public import Chord.Spec.crypto.sha1.digest__Size
public import Perennial.Spec.crypto.sha1.digest__Reset

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.sha1.Assumptions]

theorem crypto.sha1.digest.Size.wp_proof : crypto.sha1.digest.Size.spec (GF := GF) (hG := hG) := by
  intro d
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial

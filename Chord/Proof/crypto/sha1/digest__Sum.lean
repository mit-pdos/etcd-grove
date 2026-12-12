/- Lean-first (no Rocq counterpart). The proof of the library gap's spec (Chord/Spec/crypto/sha1/digest__Sum.lean). -/
module

public import Chord.Spec.crypto.sha1.digest__Sum
public import Perennial.Spec.crypto.sha1.digest__checkSum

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

theorem crypto.sha1.digest.Sum.wp_proof
    (wp_checkSum : crypto.sha1.digest.checkSum.spec (GF := GF) (hG := hG)) :
    crypto.sha1.digest.Sum.spec (GF := GF) (hG := hG) := by
  -- not written yet: `checkSum` on the copy, `boring.Unreachable` (a hypothesis to add), the array
  -- sliced (`slice_array`) and appended (`wp_slice_append`).
  sorry

end proof

end Perennial

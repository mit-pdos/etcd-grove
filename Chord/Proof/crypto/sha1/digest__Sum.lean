/- Lean-first (no Rocq counterpart).

The proof of `crypto.sha1.digest.Sum.spec` (`Chord/Spec/crypto/sha1/digest__Sum.lean`): a copy of
the digest, its `checkSum`, then `append(nil, hash[:])`.
-/
module

public import Chord.Spec.crypto.sha1.digest__Sum
public import Perennial.Spec.crypto.sha1.digest__checkSum
public import Perennial.Spec.crypto.internal.boring.Unreachable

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
    (wp_Unreachable : crypto.internal.boring.Unreachable.spec (GF := GF) (hG := hG))
    (wp_checkSum : crypto.sha1.digest.checkSum.spec (GF := GF) (hG := hG)) :
    crypto.sha1.digest.Sum.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end Perennial

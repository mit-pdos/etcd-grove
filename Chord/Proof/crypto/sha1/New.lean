/- Lean-first (no Rocq counterpart).

The proof of `crypto.sha1.New.spec` (`Chord/Spec/crypto/sha1/New.lean`): a zero digest, `Reset`,
then the conversion to `hash.Hash` (boring is off).
-/
module

public import Chord.Spec.crypto.sha1.New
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

theorem crypto.sha1.New.wp_proof
    (wp_Reset : crypto.sha1.digest.Reset.spec (GF := GF) (hG := hG)) :
    crypto.sha1.New.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_apply wp_Reset $$ [«$r0»] as ⟨%v1, Hd, %Hv1⟩
  · iframe
  wp_auto
  iapply HΦ
  iexists v1
  iframe
  ipureintro
  exact Hv1.1

end proof

end Perennial

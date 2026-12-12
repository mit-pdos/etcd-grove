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
  intro d v m hfips hv
  wp_start as Hd
  wp_auto
  wp_apply wp_Unreachable
  try wp_auto
  wp_apply (wp_checkSum d0_ptr v m hfips hv) $$ [d0] as ⟨%v3, -⟩
  · iframe
  try wp_auto
  have e0 : arrayIndexRef w8 (sint.Z (W64 0)) hash_ptr = hash_ptr := go.arrayIndexRef_0 _ _
  have e20 : W64 20 - W64 0 = W64 ((20 : Nat) : Int) := by rfl
  rw [e0, e20]
  ihave Hsl := crypto.sha1.slice_of_array hash_ptr 20 (by omega) (crypto.sha1.sha1 m) (DFrac.own 1)
    (W64 ((20 : Nat) : Int)) (Int.le_refl _) $$ hash
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := w8) (GF := GF)
  wp_apply (wp_slice_append (V := w8) (t := go.byte) slice.nil [] _ (crypto.sha1.sha1 m) (DFrac.own 1))
    $$ [Hsl] as %s' ⟨Hs', -, -⟩
  · iframe
    iframe #
  iapply HΦ
  iframe

end proof

end Perennial

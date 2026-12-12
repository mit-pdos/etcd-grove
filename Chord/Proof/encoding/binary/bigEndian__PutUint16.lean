/- Lean-first (no Rocq counterpart).

The proof of `encoding.binary.bigEndian.PutUint16.spec`
(`Chord/Spec/encoding/binary/bigEndian__PutUint16.lean`), as Perennial's `PutUint32`'s.
-/
module

public import Chord.Spec.encoding.binary.bigEndian__PutUint16

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open encoding.binary
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.binary.Assumptions]

theorem encoding.binary.bigEndian.PutUint16.wp_proof :
    encoding.binary.bigEndian.PutUint16.spec (GF := GF) (hG := hG) :=
    fun be b space rem v Hlen_space => by
  obtain ⟨w0, w1, rfl⟩ : ∃ w0 w1, space = [w0, w1] := by
    match space, Hlen_space with
    | [w0, w1], _ => exact ⟨w0, w1, rfl⟩
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ w1 (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  (try wp_auto)
  idx_if
  wp_pures
  wp_apply wp_store_slice_index b _ _ _ $$ [Hb] with Hb
  · iframe Hb; ipureintro
    simp (disch := decide) only [sint_W64_lit]
    simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]
    omega
  iapply HΦ
  simp only [be16, List.cons_append, List.set_cons_succ, List.set_cons_zero]
  iexact Hb

end proof

end Perennial

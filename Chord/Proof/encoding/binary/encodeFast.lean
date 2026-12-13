/- Lean-first (no Rocq counterpart).

The proof of `encoding.binary.encodeFast.spec` (`Chord/Spec/encoding/binary/encodeFast.lean`): the
type switch's earlier cases fail, `uint16`'s calls `order.PutUint16(bs, v)`.
-/
module

public import Chord.Spec.encoding.binary.encodeFast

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

theorem encoding.binary.encodeFast.wp_proof
    (wp_PutUint16 : encoding.binary.bigEndian.PutUint16.spec (GF := GF) (hG := hG)) :
    encoding.binary.encodeFast.spec (GF := GF) (hG := hG) := by
  intro be b space v Hlen
  wp_start as Hb
  wp_auto
  wp_apply (wp_PutUint16 be b space [] v Hlen) $$ [Hb] as Hb
  · simp only [List.append_nil]; iexact Hb
  iapply HΦ
  simp only [List.append_nil]
  iexact Hb

end proof

end Perennial

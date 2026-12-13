/- Lean-first (no Rocq counterpart).

The proof of `encoding.binary.Write.spec` (`Chord/Spec/encoding/binary/Write.lean`): the fast
path, `intDataSize` gives 2 and no buffer, so a new 2-byte buffer, `encodeFast` into it, then the
digest's `Write` of it.
-/
module

public import Chord.Spec.encoding.binary.Write
public import Chord.Spec.encoding.binary.intDataSize
public import Chord.Spec.encoding.binary.encodeFast
public import Perennial.Spec.crypto.sha1.digest__Write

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
variable [sha1_sem : crypto.sha1.Assumptions]

theorem encoding.binary.Write.wp_proof
    (wp_intDataSize : encoding.binary.intDataSize.spec (GF := GF) (hG := hG))
    (wp_encodeFast : encoding.binary.encodeFast.spec (GF := GF) (hG := hG))
    (wp_Write : crypto.sha1.digest.Write.spec (GF := GF) (hG := hG)) :
    encoding.binary.Write.spec (GF := GF) (hG := hG) := by
  intro d dv m be v Hoff Hdv
  wp_start as Hd
  wp_auto
  wp_apply wp_intDataSize
  wp_apply (wp_slice_make2 (V := w8) (W64 2)) as %sl ⟨Hsl, -⟩
  · ipureintro; decide
  wp_apply (wp_encodeFast be sl (List.replicate 2 (zero_val w8)) v (by rfl)) $$ [Hsl] as Hsl
  · iexact Hsl
  wp_apply (wp_Write d dv m sl (DFrac.own 1) (be16 v) Hoff Hdv) $$ [Hd Hsl] as ⟨%dv', Hd, %Hdv', -⟩
  · iframe
  iapply HΦ
  iexists dv'
  iframe
  ipureintro; exact Hdv'

end proof

end Perennial

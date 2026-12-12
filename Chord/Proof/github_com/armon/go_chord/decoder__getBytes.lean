/- Lean-first (no Rocq counterpart).

The proof of `decoder.getBytes.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.decoder__getBytes

public import Perennial.Spec.github_com.tchajed.marshal.ReadBytesCopy
public import Chord.Spec.github_com.armon.go_chord.decoder__getInt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem decoder.getBytes.wp_proof
    (wp_ReadBytesCopy : github_com.tchajed.marshal.ReadBytesCopy.spec (GF := GF) (hG := hG))
    (wp_getInt : decoder.getInt.spec (GF := GF) (hG := hG)) :
    decoder.getBytes.spec (GF := GF) (hG := hG) := by
  intro d b rest hb
  wp_start as Hd
  wp_auto
  unfold lp
  rw [List.append_assoc]
  wp_apply wp_getInt d (W64 (b.length : Int)) (b ++ rest) $$ [Hd] as Hd
  · iframe Hd
  iunfold decAt at Hd
  icases Hd with ⟨%sl, Hb, #Hsl, Hok⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  have hbl : uint.nat (W64 (b.length : Int)) = b.length := by word
  have hnot : ¬ uint.Z sl.len < uint.Z (W64 (b.length : Int)) := by
    simp only [List.length_append] at Hlen
    have : uint.Z (W64 (b.length : Int)) = b.length := by word
    word
  wp_auto
  rw [decide_eq_false hnot]
  wp_auto
  wp_apply wp_ReadBytesCopy sl DFrac.discard (W64 (b.length : Int)) b rest hbl.symm $$ [Hsl]
    as %s %sl' ⟨Hs, #Hsl'⟩
  · iexact Hsl
  iapply HΦ
  iframe Hs
  iunfold decAt
  iexists sl'
  iframe Hb Hok Hsl'


end proof

end github_com.armon.go_chord

end Perennial

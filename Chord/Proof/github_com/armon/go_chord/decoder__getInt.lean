/- Lean-first (no Rocq counterpart).

The proof of `decoder.getInt.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.decoder__getInt

public import Perennial.Spec.github_com.tchajed.marshal.ReadInt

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

theorem decoder.getInt.wp_proof
    (wp_ReadInt : github_com.tchajed.marshal.ReadInt.spec (GF := GF) (hG := hG)) :
    decoder.getInt.spec (GF := GF) (hG := hG) := by
  intro d x rest
  wp_start as Hd
  iunfold decAt at Hd
  icases Hd with ⟨%sl, Hb, #Hsl, Hok⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  have hl8 : (u64Le x ++ rest).length = 8 + rest.length := by simp [u64Le_length]
  have hnot : ¬ uint.Z sl.len < uint.Z (W64 8) := by
    have : uint.Z (W64 8) = 8 := by decide
    word
  wp_auto
  rw [decide_eq_false hnot]
  wp_auto
  wp_apply wp_ReadInt rest sl DFrac.discard x $$ [Hsl] as %sl' #Hsl'
  · iexact Hsl
  iapply HΦ
  iunfold decAt
  iexists sl'
  iframe Hb Hok Hsl'


end proof

end github_com.armon.go_chord

end Perennial

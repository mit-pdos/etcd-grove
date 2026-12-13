/- Lean-first (no Rocq counterpart).

The proof of `decoder.done.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.decoder__done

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

theorem decoder.done.wp_proof : decoder.done.spec (GF := GF) (hG := hG) := by
  intro d bs
  wp_start as Hd
  iunfold decAt at Hd
  icases Hd with ⟨%sl, Hb, #Hsl, Hok⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  wp_auto
  have hd : decide (sl.len = W64 0) = decide (bs = []) := by
    apply decide_eq_decide.2
    constructor
    · intro h; apply List.eq_nil_of_length_eq_zero; rw [Hlen.1, h]; rfl
    · intro h; subst h; simp at Hlen; word
  rw [hd]
  iapply HΦ
  iunfold decAt
  iexists sl
  iframe Hb Hsl Hok


end proof

end github_com.armon.go_chord

end Perennial

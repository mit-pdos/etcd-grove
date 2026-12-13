/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.lookup.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__lookup
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__get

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

theorem TCPTransport.lookup.wp_proof (wp_get : TCPTransport.get.spec (GF := GF) (hG := hG)) :
    TCPTransport.lookup.spec (GF := GF) (hG := hG) := by
  intro ok t vn
  wp_start as ⟨%Hsmall, #Hin, #Hvn, Htok⟩
  iunfold optVnodePtr at Hvn
  icases Hvn with (%Hnil | #Hvn)
  · subst Hnil
    wp_auto
    iapply HΦ
    iframe Htok
    ileft; ipureintro; rfl
  ihave %Hnn : ⌜vn ≠ null⌝ $$ [Hvn]
  · iunfold vnodePtr at Hvn
    icases Hvn with ⟨%vv, %id, %Hnn, -⟩
    ipureintro; exact Hnn
  wp_auto
  rw [decide_eq_false Hnn]
  wp_auto
  wp_apply wp_get ok t vn $$ [Htok] as %obj %b ⟨Htok, Hr⟩
  · iframe Hin Hvn Htok
    ipureintro; exact Hsmall
  iapply HΦ
  iframe Htok Hr

end proof

end github_com.armon.go_chord

end Perennial

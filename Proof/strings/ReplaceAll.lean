/-
`strings.ReplaceAll` of one byte by one byte, from Perennial's proof of the real Go (`strings.wp_ReplaceAll`).
-/
module

public import Spec.strings.ReplaceAll
public import Perennial.Proof.strings.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.strings.Assumptions]

theorem strings.ReplaceAll.wp_proofByte : strings.ReplaceAll.specByte (GF := GF) (hG := hG) := by
  intro s a b h
  have e := _root_.Perennial.strings.replaceN_byte_all a b s
  have H := _root_.Perennial.strings.wp_ReplaceAll (GF := GF) (hG := hG) s [a] [b] (List.cons_ne_nil _ _) (by omega)
    (by rw [e, List.length_map]; exact h)
  rw [e] at H
  exact H

end proof

end EtcdGrove
end Perennial

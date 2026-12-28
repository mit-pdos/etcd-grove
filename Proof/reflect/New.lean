/-
`reflect.New`, from Perennial's spec of its translated body (see the spec).
-/
module

public import Spec.reflect.New
public import Perennial.Proof.reflect.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [reflect.Assumptions]

theorem reflect.New.wp_proof [HasExt reflectExt] : reflect.New.spec (GF := GF) (hG := hG) := by
  intro V _ _ rt T _
  iintro %Φ ⟨#Hinit, %Hrt⟩ HΦ
  subst Hrt
  wp_apply (_root_.Perennial.reflect.wp_New (V := V) (T := T)) $$ [$Hinit] as %p Hp
  icases (typedPointsto_not_null_dup _ _ _) $$ Hp with ⟨Hp, %Hn⟩
  iapply HΦ
  iframe Hp
  ipureintro
  exact ⟨rfl, Hn⟩

end proof

end EtcdGrove
end Perennial

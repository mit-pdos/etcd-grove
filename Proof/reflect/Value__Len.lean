/-
`reflect.Value.Len` of a `reflElem` of a slice type (see its spec): proved over Perennial's model of
`reflect`.
-/
module

public import Spec.reflect.Value__Len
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

theorem reflect.Value.Len.wp_proof [HasExt reflectExt] :
    reflect.Value.Len.spec (GF := GF) (hG := hG) := by
  intro dq v T p s
  iintro %Φ ⟨#Hpkg, %Hel, Hp⟩ HΦ
  obtain ⟨k, hk, rfl⟩ := Hel
  rw [go.is_underlying] at hk
  cases hk
  have hk23 : (W64 ↑(23 : Nat) ||| W64 128 ||| W64 256) &&& W64 31 = W64 23 := by decide
  wp_apply (_root_.Perennial.reflect.Value.wp_Len.1 (S := go.SliceType T) (E := T) _ p dq s rfl rfl
    hk23) $$ [$Hp]
  iintro Hp
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

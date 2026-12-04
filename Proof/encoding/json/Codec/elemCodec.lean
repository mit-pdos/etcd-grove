/-
The proof of `elemCodec` (`Spec/encoding/json/Codec/elemCodec.lean`): `reflect.New(t)` allocates
the zero `E` (`reflect.New.spec`), `Interface()` gives `any(p)` back (`reflect.Value.Interface.spec`,
a direct pointer `Value`), and the comma-ok assertion to `modelElem` is `*E`'s method set.
-/
module

public import Spec.encoding.json.Codec.elemCodec
public import Perennial.Spec.reflect.New
public import Perennial.Spec.reflect.Value__Interface

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace encoding.json

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions] [reflect.Assumptions]

theorem elemCodec.wp_proof (wp_New : reflect.New.spec (GF := GF) (hG := hG))
    (wp_Interface : reflect.Value.Interface.spec (GF := GF) (hG := hG)) :
    elemCodec.spec (GF := GF) (hG := hG) := by
  intro V _ _ E _
  wp_start as #Hinit
  wp_auto
  wp_apply wp_New (V := V) (T := E) as %p Hp
  wp_apply wp_Interface.1 _ E p rfl rfl (by show W64 22 &&& W64 31 = W64 22; decide)
    (by show W64 22 &&& W64 736 = W64 0; decide)
  cases h : go.typeSetContains (go.PointerType E) encoding.json.modelElem.ty
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe Hp
  · simp only [h, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe Hp

end proof

end encoding.json
end Perennial

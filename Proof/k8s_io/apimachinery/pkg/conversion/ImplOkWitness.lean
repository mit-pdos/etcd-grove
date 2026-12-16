/-
**Witness of `k8s.io/apimachinery/pkg/conversion`'s `implOk` axiom** (etcd-grove#94, 2026-12-15): `X.implSpec` of a
concrete model body, proved in every semantics instance with the reflection extension, with Lean's three axioms
only, so that reading the opaque `X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004,
7742502006). `EnforcePtr`: the model is the real body's success path, `reflect.ValueOf(obj).Elem()` with a nil
error (without the kind and nil checks, which the precondition decides: a non-nil `*T`); Perennial's model of
`reflect` (translated with its bodies over `reflectExt`) gives `reflElem` of the result for a `T` of a kind that
is not `go.layoutModelled`, the spec's premises.
-/
module

public import Proof.k8s_io.apimachinery.pkg.conversion.ImplOk
public import Perennial.Proof.reflect.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [reflect.Assumptions]

/-- `EnforcePtr`'s model: `reflect.ValueOf(obj).Elem()`, with a nil error. -/
def conversion.EnforcePtr.model : val :=
  (LamV "obj"
    (Let "v" (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.reflect.ValueOf []))) (Val #())) (Var "obj"))
    (Let "e" (App (App (Val (GoInstruction (MethodResolve _root_.Perennial.reflect.Value.ty go!"Elem"))) (Var "v")) (Val #()))
    (Pair (Var "e") (Val #(GoInterface.nil))))))

theorem conversion.EnforcePtr.implOk_witness
    [_root_.Perennial.k8s_io.apimachinery.pkg.conversion.Assumptions] [HasExt reflectExt] :
    conversion.EnforcePtr.implSpec (GF := GF) (hG := hG) conversion.EnforcePtr.model := by
  intro T p hm hk
  obtain ⟨k, hk⟩ := hk
  haveI : go.NotLayoutModelled T := ⟨hm⟩
  iintro %Φ ⟨#Hcv, %Hp⟩ HΦ
  ihave #Prf : isPkgInit (PROP := IProp GF) pkg_id.reflect $$ []
  · iPkgInit
  unfold conversion.EnforcePtr.model
  wp_pures
  wp_apply (_root_.Perennial.reflect.wp_ValueOf_reflPtr T p) $$ [] as %w %Hw
  wp_pures
  wp_apply (_root_.Perennial.reflect.Value.wp_Elem_reflPtr w T p k Hw hk Hp) $$ [] as %e %He
  wp_pures
  iapply HΦ
  ipureintro
  exact ⟨rfl, He⟩

end witnesses

end EtcdGrove
end Perennial

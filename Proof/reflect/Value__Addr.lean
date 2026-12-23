/-
`reflect.Value.Addr` (see its spec), from Perennial's proof of its translated body
(`Perennial/Proof/reflect/Value__Addr.lean`): a `reflElem`'s flag has `flagAddr`, so `Addr` does not panic,
and no `flagRO` bit, so the result's flag is the kind `Pointer` alone, a `reflPtr`'s. Until 2026-12-23 an
axiom, `reflect.Value.Addr.implOk`, of the `opaque` body Perennial then pinned the entry to.
-/
module

public import Spec.reflect.Value__Addr
public import Perennial.Proof.reflect.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode reflectM

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.reflect.Assumptions]

theorem reflect.Value.Addr.wp_proof [HasExt reflectExt] :
    reflect.Value.Addr.spec (GF := GF) (hG := hG) := by
  intro v T p
  iintro %Φ ⟨#Hpkg, %Hel⟩ HΦ
  obtain ⟨k, hk, rfl⟩ := Hel
  obtain ⟨-, -, haddr, -, hro, -⟩ := _root_.Perennial.reflect.elemFlag_bits k (reflectM.kindOf_lt hk)
  wp_apply (_root_.Perennial.reflect.Value.wp_Addr (GF := GF) (hG := hG) (T := T) _ rfl haddr) $$ [$Hpkg]
  iapply HΦ
  ipureintro
  dsimp only
  rw [hro]
  rfl

end proof

end EtcdGrove
end Perennial

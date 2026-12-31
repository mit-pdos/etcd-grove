/-
`reflect.Value.Set`, from Perennial's spec of its translated body (see the spec).
-/
module

public import Spec.reflect.Value__Set
public import Perennial.Proof.reflect.Link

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
variable [reflect.Assumptions]

theorem reflect.Value.Set.wp_proof [HasExt reflectExt] : reflect.Value.Set.spec (GF := GF) (hG := hG) := by
  intro v z T p V _ _ _ x y dq hm hi hid
  haveI : go.NotLayoutModelled T := ⟨hm⟩
  haveI : T ↓u _root_.Perennial.underlying T := ⟨rfl⟩
  iintro %Φ ⟨#Hinit, %Hpre, Hp, Hz⟩ HΦ
  obtain ⟨⟨k, hk, rfl⟩, hro⟩ := Hpre
  wp_apply (_root_.Perennial.reflect.Value.wp_Set (V := V) (T := T) k p x y z dq hk hi
    (not_untypedNil hk) hid) $$ [Hp Hz] as ⟨Hp, Hz⟩
  · iframe #
    iframe
    ipureintro; exact hro
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

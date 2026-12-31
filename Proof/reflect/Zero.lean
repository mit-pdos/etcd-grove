/-
`reflect.Zero`, from Perennial's spec of its translated body (see the spec).
-/
module

public import Spec.reflect.Zero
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

theorem reflect.Zero.wp_proof [HasExt reflectExt] : reflect.Zero.spec (GF := GF) (hG := hG) := by
  intro rt T V _ _ _ hd
  obtain ⟨n, b, hd⟩ := hd
  obtain ⟨k, hk⟩ := kindOf_of_directIfaceN hd
  haveI : go.NotLayoutModelled T :=
    ⟨_root_.Perennial.reflect.notLayoutModelled_of_directIfaceN hd⟩
  haveI : T ↓u _root_.Perennial.underlying T := ⟨rfl⟩
  iintro %Φ ⟨#Hinit, %Hrt⟩ HΦ
  subst Hrt
  cases b
  · wp_apply (_root_.Perennial.reflect.wp_Zero.1 (V := V) (T := T) k n hk hd) $$ [$Hinit] as %q Hq
    ihave Hz : (_root_.Perennial.reflect.valueOfRepr (GF := GF) (_root_.Perennial.reflect.Value.mk (go.tok T)
        (interface.mkOk (go.PointerType T) #q) (W64 k ||| W64 128)) T k (zero_val V)) $$ [Hq]
    · unfold _root_.Perennial.reflect.valueOfRepr
      iright
      iexists q
      iframe Hq
      ipureintro; exact ⟨⟨n, hd⟩, rfl⟩
    icases (_root_.Perennial.reflect.valueOfRepr_holds hk _ _) $$ Hz with ⟨%hro, Hz⟩
    iapply HΦ
    iframe Hz
    ipureintro; exact hro
  · obtain ⟨hi, hu⟩ := _root_.Perennial.reflect.not_interface_of_direct hd
    wp_apply (_root_.Perennial.reflect.wp_Zero.2 (V := V) (T := T) k n hk hd hi hu) $$ [$Hinit]
    ihave Hz : (_root_.Perennial.reflect.valueOfRepr (GF := GF) (_root_.Perennial.reflect.Value.mk (go.tok T)
        (interface.mkOk T #(zero_val V)) (W64 k)) T k (zero_val V)) $$ []
    · unfold _root_.Perennial.reflect.valueOfRepr
      ileft
      ipureintro; exact ⟨⟨n, hd⟩, rfl⟩
    icases (_root_.Perennial.reflect.valueOfRepr_holds hk _ _) $$ Hz with ⟨%hro, Hz⟩
    iapply HΦ
    iframe Hz
    ipureintro; exact hro

end proof

end EtcdGrove
end Perennial

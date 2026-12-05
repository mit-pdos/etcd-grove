/-
The `jsoncodec` decoding helpers' specs restated over their pure forms (`DecPure.lean`: `dAt`, `dEnd`,
`dEmpty`, `dNext`, `dMem`): at inputs where the pure form is `some r`, the helper returns `r` (as
values). Corollaries of the specs, for the proofs of jsongen's generated decoders (as membership's
`JsonDecMemberTSpecs.lean`, for its own names). #85 hashkv2, 2026-12-04.
-/
module

public import Net.Proof.models_lab.jsoncodec.DecPure
public import Net.Spec.models_lab.jsoncodec.At
public import Net.Spec.models_lab.jsoncodec.Empty
public import Net.Spec.models_lab.jsoncodec.Next
public import Net.Spec.models_lab.jsoncodec.ValueEnd
public import Net.Spec.models_lab.jsoncodec.Member

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace models_lab.jsoncodec

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

theorem wp_dAt (h : At.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (j : Nat) (c : w8)
    (ha : dAt bs (uint.nat i) = some (j, c)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.At)) (Val #b)) (Val #i))
    {{ RET (PairV #(W64 (j : Int)) #c); b ↦*{dq} bs }} := by
  obtain ⟨hi, rfl, hc, -⟩ := dAt_some ha
  exact h b dq bs i c hi hc

theorem wp_dEnd (h : ValueEnd.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (k : Nat)
    (he : dEnd bs (uint.nat i) = some k) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.ValueEnd)) (Val #b)) (Val #i))
    {{ RET #(W64 (k : Int)); b ↦*{dq} bs }} := by
  obtain ⟨hi, hd, rfl⟩ := dEnd_some he
  exact h b dq bs i hi hd

theorem wp_dNext (h : Next.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (more : Bool) (k : Nat)
    (hn : dNext bs (uint.nat i) = some (more, k)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.Next)) (Val #b)) (Val #i))
    {{ RET (PairV #more #(W64 (k : Int))); b ↦*{dq} bs }} := by
  obtain ⟨c, hi, hc, rfl, rfl, -⟩ := dNext_some hn
  exact h b dq bs i c hi hc

theorem wp_dMem (h : Member.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (key : List w8) (k : Nat)
    (hm : dMem bs (uint.nat i) = some (key, k)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.Member)) (Val #b)) (Val #i))
    {{ RET (PairV #key #(W64 (k : Int))); b ↦*{dq} bs }} := by
  obtain ⟨hi, hq, hu, rfl, rfl⟩ := dMem_some hm
  exact h b dq bs i hi hq hu

theorem wp_dEmpty (h : Empty.spec (GF := GF) (hG := hG))
    (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (em : Bool) (k : Nat)
    (he : dEmpty bs (uint.nat i) = some (em, k)) :
    {{ (b ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! models_lab.jsoncodec.Empty)) (Val #b)) (Val #i))
    {{ RET (PairV #em #(W64 (k : Int))); b ↦*{dq} bs }} := by
  obtain ⟨hi, c, hc, hr⟩ := dEmpty_some he
  have := h b dq bs i c hi hc
  by_cases hcc : c = W8 93 ∨ c = W8 125
  · rw [if_pos hcc] at hr this
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact this
  · rw [if_neg hcc] at hr this
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [show i + W64 1 = W64 ((uint.nat i + 1 : Nat) : Int) by word] at this
    exact this

end proof

end models_lab.jsoncodec
end Perennial

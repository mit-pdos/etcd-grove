/-
The proof of `Net/Spec/models_lab/pbcodec/skipScalar.lean`: one `Consume*` per wire type
(`Wire.skipScalar`), its length returned.
-/
module

public import Net.Spec.models_lab.pbcodec.skipScalar
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
public import Net.Spec.models_lab.pbcodec.ConsumeFixed32
public import Net.Spec.models_lab.pbcodec.ConsumeFixed64
public import Net.Spec.models_lab.pbcodec.ConsumeBytes

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.pbcodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

theorem skipScalar.wp_proof (wp_ConsumeVarint : ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeFixed32 : ConsumeFixed32.spec (GF := GF) (hG := hG))
    (wp_ConsumeFixed64 : ConsumeFixed64.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : ConsumeBytes.spec (GF := GF) (hG := hG)) :
    skipScalar.spec (GF := GF) (hG := hG) := by
  intro typ b dq bs
  wp_start as Hb
  wp_auto
  wp_if_destruct
  · wp_apply wp_ConsumeVarint $$ [$Hb] as %v %n %ok ⟨Hb, %Hr⟩
    iapply HΦ; iframe; ipureintro
    simp only [EtcdGrove.Wire.skipScalar, show uint.nat (W64 0) = 0 from rfl, ite_true]
    cases h : EtcdGrove.Wire.readVarint bs with
    | none => rw [h] at Hr; simpa using Hr
    | some p => rw [h] at Hr; exact ⟨Hr.1, Hr.2.2⟩
  wp_if_destruct
  · wp_apply wp_ConsumeFixed32 $$ [$Hb] as %v %n %ok ⟨Hb, %Hr⟩
    iapply HΦ; iframe; ipureintro
    simp only [EtcdGrove.Wire.skipScalar, show uint.nat (W64 5) = 5 from rfl]
    simp only [show ¬ (5 : Nat) = 0 by decide, show ¬ (5 : Nat) = 1 by decide,
      show ¬ (5 : Nat) = 2 by decide, ite_false, ite_true]
    cases h : EtcdGrove.Wire.readFixed 4 bs with
    | none => rw [h] at Hr; simpa using Hr
    | some p =>
      rw [h] at Hr
      obtain ⟨hk, -, hr⟩ := EtcdGrove.Wire.readFixed_some (x := p.1) (r := p.2) (by rw [h])
      refine ⟨Hr.1, ?_⟩
      show uint.nat n = bs.length - p.2.length
      rw [Hr.2.2, hr, List.length_drop]; omega
  wp_if_destruct
  · wp_apply wp_ConsumeFixed64 $$ [$Hb] as %v %n %ok ⟨Hb, %Hr⟩
    iapply HΦ; iframe; ipureintro
    simp only [EtcdGrove.Wire.skipScalar, show uint.nat (W64 1) = 1 from rfl]
    simp only [show ¬ (1 : Nat) = 0 by decide, ite_false, ite_true]
    cases h : EtcdGrove.Wire.readFixed 8 bs with
    | none => rw [h] at Hr; simpa using Hr
    | some p =>
      rw [h] at Hr
      obtain ⟨hk, -, hr⟩ := EtcdGrove.Wire.readFixed_some (x := p.1) (r := p.2) (by rw [h])
      refine ⟨Hr.1, ?_⟩
      show uint.nat n = bs.length - p.2.length
      rw [Hr.2.2, hr, List.length_drop]; omega
  wp_if_destruct
  · wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok HR
    simp only [EtcdGrove.Wire.skipScalar, show uint.nat (W64 2) = 2 from rfl]
    simp only [show ¬ (2 : Nat) = 0 by decide, show ¬ (2 : Nat) = 1 by decide, ite_false, ite_true]
    cases h : EtcdGrove.Wire.readLen bs with
    | none =>
      simp only [Option.map_none]
      icases HR with ⟨%Hok, Hb⟩
      iapply HΦ; iframe; ipureintro; simpa using Hok
    | some p =>
      obtain ⟨body, r⟩ := p
      simp only [Option.map_some]
      icases HR with ⟨%Hok, Hs, Hw⟩
      ihave Hb := Hw $$ Hs
      iapply HΦ; iframe; ipureintro
      exact Hok
  · iapply HΦ; iframe; ipureintro
    rename_i H0 H5 H1
    have h0 : uint.nat typ ≠ 0 := fun e => by apply H0; word
    have h5 : uint.nat typ ≠ 5 := fun e => by apply H5; word
    have h1 : uint.nat typ ≠ 1 := fun e => by apply H1; word
    have h2 : uint.nat typ ≠ 2 := fun e => by apply Hif; word
    simp [EtcdGrove.Wire.skipScalar, h0, h1, h2, h5]

end proof

end models_lab.pbcodec
end Perennial

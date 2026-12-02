/-
The proof of `Net/Spec/models_lab/pbcodec/ConsumeBytes.lean`: `ConsumeVarint` reads the length `m`,
checked against what is left; the contents are `b[n:n+m]`, whose points-to is split off `b`'s
(`ownSlice_slice`) and given back by the wand.
-/
module

public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.ConsumeVarint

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

theorem ConsumeBytes.wp_proof (wp_ConsumeVarint : ConsumeVarint.spec (GF := GF) (hG := hG)) :
    ConsumeBytes.spec (GF := GF) (hG := hG) := by
  intro b dq bs
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_apply wp_ConsumeVarint $$ [$Hb] as %v %n %ok ⟨Hb, %Hr⟩
  cases hrv : EtcdGrove.Wire.readVarint bs with
  | none =>
    rw [hrv] at Hr; subst Hr
    wp_auto
    iapply HΦ
    simp only [EtcdGrove.Wire.readLen, hrv]
    iframe
  | some p =>
    obtain ⟨x, r⟩ := p
    rw [hrv] at Hr
    obtain ⟨rfl, hv, hn⟩ := Hr
    have hsuf := EtcdGrove.Wire.readVarint_suffix hrv
    have hdrop := EtcdGrove.Wire.readVarint_drop hrv
    have hx : x < 2 ^ 64 := by rw [← hv]; exact v.isLt
    have hL : EtcdGrove.Wire.readLen bs =
        if r.length < x then none else some (r.take x, r.drop x) := by
      simp only [EtcdGrove.Wire.readLen, hrv]
    have hlenr : uint.nat (b.len - n) = r.length := by word
    wp_auto
    wp_if_destruct
    · -- the length runs past the end
      have hc : r.length < x := by word
      iapply HΦ
      rw [hL, ite_eq_left_of_eq_true _ _ (eq_true hc)]
      simp only
      isplitr
      · ipureintro; trivial
      · iexact Hb
    · have hc : ¬ r.length < x := by word
      ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
      have hb : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z (n + v) ∧ sint.Z (n + v) ≤ sint.Z b.len := by
        refine ⟨by word, by word, by word⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hb.1, hb.2.1, by have := Hwf.2; omega⟩)]
      wp_auto
      icases (ownSlice_slice n (n + v) b dq bs hb).1 $$ Hb with ⟨H1, H2, H3⟩
      iapply HΦ
      rw [hL, ite_eq_right_of_eq_false _ _ (eq_false hc)]
      simp only
      have hk : sint.nat n = bs.length - r.length := by word
      have hk2 : sint.nat (n + v) - sint.nat n = x := by word
      have hbody : subslice (sint.nat n) (sint.nat (n + v)) bs = r.take x := by
        simp only [subslice, List.drop_take]
        rw [hk2, hk, ← hdrop]
      rw [← hbody]
      isplitr
      · ipureintro
        refine ⟨trivial, ?_⟩
        simp only [List.length_drop]
        word
      isplitl [H2]
      · iexact H2
      · iintro H2
        iapply (ownSlice_slice n (n + v) b dq bs hb).2
        iframe

end proof

end models_lab.pbcodec
end Perennial

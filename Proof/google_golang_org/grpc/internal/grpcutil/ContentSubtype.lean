/-
The proof of `Spec/google_golang_org/grpc/internal/grpcutil/ContentSubtype.lean`, over grpc's
translated `ContentSubtype` and Perennial's `strings.HasPrefix`.
-/
module

public import Spec.google_golang_org.grpc.internal.grpcutil.ContentSubtype
public import Perennial.Spec.strings.HasPrefix
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.internal.grpcutil.Assumptions]
variable [strings_sem : strings.Assumptions]

theorem grpcutil.ContentSubtype.wp_proof
    (wp_HasPrefix : strings.HasPrefix.spec (GF := GF) (hG := hG)) :
    grpcutil.ContentSubtype.spec (GF := GF) (hG := hG) := by
  intro ct
  wp_start as #Hpkg
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  simp only [google_golang_org.grpc.internal.grpcutil.baseContentType]
  wp_auto
  wp_if_destruct
  · -- `ct = "application/grpc"`
    rw [show grpcutil.contentSubtypeOf go!"application/grpc" = (go!"", true) by
      simp [grpcutil.contentSubtypeOf]]
    iapply HΦ
    itrivial
  wp_apply (wp_HasPrefix ct go!"application/grpc") $$ [Hstr]
  by_cases hp : go!"application/grpc" <+: ct
  · rw [decide_eq_true hp]
    wp_auto
    obtain ⟨t, ht⟩ := hp
    have hlen : 16 < ct.length := by
      rcases t with _ | ⟨b, t⟩
      · exact absurd (by simpa using ht.symm) Hif
      · rw [← ht]; simp
    obtain ⟨c, hc⟩ : ∃ c, ct[16]? = some c := ⟨_, List.getElem?_eq_getElem hlen⟩
    have hpre : go!"application/grpc" <+: ct := ⟨t, ht⟩
    have hyes : c = W8 59 ∨ c = W8 43 →
        grpcutil.contentSubtypeOf ct = (ct.drop 17, true) := by
      rintro (rfl | rfl) <;> simp [grpcutil.contentSubtypeOf, Hif, hpre, hc]
    have hno : c ≠ W8 59 → c ≠ W8 43 → grpcutil.contentSubtypeOf ct = (go!"", false) := by
      intro h1 h2
      simp [grpcutil.contentSubtypeOf, Hif, hpre, hc]
      exact ⟨by simpa using h2, by simpa using h1⟩
    rw [hc]
    wp_auto
    wp_if_destruct
    · wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %hl
      have hb : 0 ≤ sint.Z (W64 16 + W64 1) ∧ sint.Z (W64 16 + W64 1) ≤ sint.Z (W64 (ct.length : Int)) ∧
          sint.Z (W64 (ct.length : Int)) ≤ (ct.length : Int) := by word
      have h17 : sint.nat (W64 16 + W64 1) = 17 := by word
      have hn : sint.nat (W64 (ct.length : Int)) = ct.length := by word
      rw [ite_eq_left hb, h17, hn, List.take_of_length_le (by simp), hyes (Or.inl rfl)]
      wp_auto
      iapply HΦ
      itrivial
    · wp_if_destruct
      · wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %hl
        have hb : 0 ≤ sint.Z (W64 16 + W64 1) ∧ sint.Z (W64 16 + W64 1) ≤ sint.Z (W64 (ct.length : Int)) ∧
            sint.Z (W64 (ct.length : Int)) ≤ (ct.length : Int) := by word
        have h17 : sint.nat (W64 16 + W64 1) = 17 := by word
        have hn : sint.nat (W64 (ct.length : Int)) = ct.length := by word
        rw [ite_eq_left hb, h17, hn, List.take_of_length_le (by simp), hyes (Or.inr rfl)]
        wp_auto
        iapply HΦ
        itrivial
      · rw [hno ‹¬c = W8 59› Hif]
        iapply HΦ
        itrivial
  · rw [decide_eq_false hp]
    wp_auto
    rw [show grpcutil.contentSubtypeOf ct = (go!"", false) by
      simp [grpcutil.contentSubtypeOf, Hif, hp]]
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial

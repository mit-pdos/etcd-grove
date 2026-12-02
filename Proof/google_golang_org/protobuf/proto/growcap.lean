/-
The proof of `Spec/google_golang_org/protobuf/proto/growcap.lean`: each branch gives at least `wantcap`
(the doubling only when `wantcap ≤ 2*oldcap`; the loop exits at `newcap ≥ wantcap` or `newcap ≤ 0`,
the latter replaced by `wantcap`).
-/
module

public import Spec.google_golang_org.protobuf.proto.growcap

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]

set_option goose.wp.extras true

theorem proto.growcap.wp_proof : proto.growcap.spec (GF := GF) (hG := hG) := by
  intro oc wc h0 h1
  wp_start as #Hinit
  wp_auto
  by_cases hA : sint.Z (oc * W64 2) < sint.Z wc
  · rw [decide_eq_true hA]
    wp_auto
    iapply HΦ
    ipureintro; exact Int.le_refl _
  rw [decide_eq_false hA]
  wp_auto
  by_cases hB : sint.Z oc < sint.Z (W64 1024)
  · rw [decide_eq_true hB]
    wp_auto
    iapply HΦ
    ipureintro; omega
  rw [decide_eq_false hB]
  wp_auto
  ihave HI : (∃ n : w64, "newcap" ∷ newcap_ptr ↦ n : IProp GF) $$ [newcap]
  · iexists _; iframe
  wp_for HI
  have hz : sint.Z (W64 0) = 0 := rfl
  by_cases hp : sint.Z (W64 0) < sint.Z n
  · rw [decide_eq_true hp]
    (try wp_auto)
    by_cases hq : sint.Z n < sint.Z wc
    · rw [decide_eq_true hq]
      (try wp_auto)
      try simp only [decide_true, ↓reduceIte]
      (try wp_auto)
      wp_for_post
      iframe
      iexists _
      iframe
    · rw [decide_eq_false hq]
      (try wp_auto)
      try simp only [intoVal_eq_iff, Bool.false_eq_true, decide_true, decide_false, ↓reduceIte]
      (try wp_auto)
      rw [decide_eq_false (show ¬ sint.Z n ≤ sint.Z (W64 0) by omega)]
      (try wp_auto)
      iapply HΦ
      ipureintro; omega
  · rw [decide_eq_false hp]
    (try wp_auto)
    try simp only [intoVal_eq_iff, Bool.false_eq_true, decide_true, decide_false, ↓reduceIte]
    (try wp_auto)
    rw [decide_eq_true (show sint.Z n ≤ sint.Z (W64 0) by omega)]
    (try wp_auto)
    iapply HΦ
    ipureintro; exact Int.le_refl _

end proof

end EtcdGrove
end Perennial

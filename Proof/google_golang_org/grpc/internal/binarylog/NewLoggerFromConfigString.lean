/-
Proof of `Spec/google_golang_org/grpc/internal/binarylog/NewLoggerFromConfigString.lean`, over
`strings.Split`'s spec (Perennial's); the package's own callees on the `"*"` path
(`newEmptyLogger`, `fillMethodLoggerWithConfigString`, `parseHeaderMessageLengthConfig`,
`setDefaultMethodLogger`) are stepped through.
-/
module

public import Spec.google_golang_org.grpc.internal.binarylog.NewLoggerFromConfigString
public import Perennial.Spec.strings.Split
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.google_golang_org.grpc.internal.binarylog.Assumptions]

theorem binarylog.NewLoggerFromConfigString.wp_proof
    (wp_Split : strings.Split.spec (GF := GF) (hG := hG)) :
    binarylog.NewLoggerFromConfigString.spec (GF := GF) (hG := hG) := by
  intro s hs
  wp_start as #Hstr
  wp_auto
  rcases hs with rfl | rfl
  · wp_auto
    iapply HΦ
    ipureintro
    intro _; rfl
  · rw [show decide (go!"*" = go!"") = false from rfl]
    wp_auto
    wp_func_call
    wp_call
    wp_auto
    wp_apply (wp_Split go!"*" go!"," (by decide)) $$ [Hpkg] as %sl ⟨Hsl, -⟩
    have hsp : strings.split go!"*" go!"," = [go!"*"] := by simp [strings.split, strings.splitAux]
    rw [hsp]
    ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
    have h3 : (sint.Z sl.len).toNat = 1 := Hlen.1.symm
    have hZ : sint.Z sl.len = 1 := by rw [← Int.toNat_of_nonneg Hlen.2, h3]; rfl
    ihave HI : (∃ (k : Nat) (mv : GoString) (lv : google_golang_org.grpc.internal.binarylog.logger),
        "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "method" ∷ method_ptr ↦ mv ∗ "«$r0»" ∷ «$r0_ptr» ↦ lv ∗
        "Hsl" ∷ sl ↦* [go!"*"] ∗ "%Hk" ∷ ⌜k ≤ 1⌝ ∗ "%Hlv" ∷ ⌜k = 0 → lv = zero_val _⌝ : IProp GF)
        $$ [i method «$r0» Hsl]
    · iexists 0, _, _; iframe; ipureintro; exact ⟨by omega, fun _ => rfl⟩
    wp_for HI
    by_cases hk0 : k = 0
    · subst hk0
      obtain rfl := Hlv rfl
      have hc : sint.Z (W64 ((0 : Nat) : Int)) < sint.Z sl.len := by rw [hZ]; word
      rw [if_pos (by simp; rw [hZ]; decide)]
      try rw [if_pos trivial]
      wp_auto
      have h0 : 0 ≤ sint.Z (W64 ((0 : Nat) : Int)) := by word
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index (t := go.string) sl (sint.Z (W64 ((0 : Nat) : Int))) [go!"*"] (DFrac.own 1) go!"*" h0) $$ [Hsl] as Hsl
      · iframe; ipureintro; rfl
      wp_method_call
      wp_call
      wp_auto
      wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      simp only [List.drop_one, List.tail_cons, List.take_nil]
      wp_func_call
      wp_call
      wp_auto
      simp only [_root_.Perennial.google_golang_org.grpc.internal.binarylog.maxUInt]
      wp_auto
      wp_method_call
      wp_call
      wp_auto
      wp_for_post
      iframe
      iexists 1, _, _
      rw [show W64 ((0 : Nat) : Int) + W64 1 = W64 ((1 : Nat) : Int) by word]
      iframe
      ipureintro; exact ⟨Nat.le_refl _, fun h => absurd h Nat.one_ne_zero⟩
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [if_neg (by simp; rw [hZ]; decide)]
      rw [if_neg (by simp; rw [hZ]; decide)]
      wp_auto
      iapply HΦ
      ipureintro
      intro h; cases h

end proof

end EtcdGrove
end Perennial

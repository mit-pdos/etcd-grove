/-
The proof of `Net/Spec/models_lab/pbcodec/ConsumeVarint.lean`: the loop keeps `v` the first `i`
bytes' low seven bits (`Wire.varintAcc`), each of them with its continuation bit, so that
`readVarint` is read from byte `i` on (`Wire.readVarint_prefix`).
-/
module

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

theorem int_lt (a c : Nat) (h : (a : Int) < c) : a < c := by omega
theorem int_not_lt (a c : Nat) (h : ¬ (a : Int) < c) : c ≤ a := by omega

theorem ConsumeVarint.wp_proof : ConsumeVarint.spec (GF := GF) (hG := hG) := by
  intro b dq bs
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  ihave HI : (∃ (iw vw : w64), "i" ∷ i_ptr ↦ iw ∗ "v" ∷ v_ptr ↦ vw ∗
      "%Hi" ∷ ⌜uint.nat iw ≤ 9 ∧ uint.nat vw = EtcdGrove.Wire.varintAcc bs (uint.nat iw) ∧
        ∀ j < uint.nat iw, ∃ h : j < bs.length, 128 ≤ (bs[j]'h).toNat⌝ : IProp GF) $$ [i v]
  · iexists (W64 0), (W64 0)
    iframe
    ipureintro
    refine ⟨by word, by simp [EtcdGrove.Wire.varintAcc], ?_⟩
    intro j hj; simp at hj
  wp_for HI
  obtain ⟨Hi9, Hv, Hc⟩ := Hi
  wp_if_destruct
  · wp_if_destruct
    · wp_for_post
      iapply HΦ
      iframe
      ipureintro
      have hnone : EtcdGrove.Wire.readVarint bs = none := by
        rw [EtcdGrove.Wire.readVarint_prefix (uint.nat iw) bs Hi9 Hc,
          List.drop_eq_nil_of_le (by word)]
        rfl
      rw [hnone]
    · have hil : uint.nat iw < bs.length := by rw [Hlen.1]; word
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
      wp_apply wp_load_slice_index b (sint.Z iw) bs dq (bs[uint.nat iw]'hil) (by word) $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z iw).toNat = uint.nat iw := by word
        rw [this]; simp
      obtain ⟨yb, hyb⟩ : ∃ yb, bs[uint.nat iw]'hil = yb := ⟨_, rfl⟩
      rw [hyb]
      have hyZ := byteW64Z yb
      have hyN := byteW64 yb
      have hacc := EtcdGrove.Wire.varintAcc_lt bs (uint.nat iw)
      have hyl := yb.isLt
      have hc1 : uint.Z (W64 1) = 1 := rfl
      have hc128 : uint.Z (W64 128) = 128 := rfl
      have h2_128 : yb.toNat < 2 → yb.toNat < 128 := fun h => Nat.lt_trans h (by decide)
      have hsucc := EtcdGrove.Wire.varintAcc_succ bs _ hil
      rw [hyb] at hsucc
      wp_if_destruct
      · -- the 10th byte
        have h9n : uint.nat (W64 9) = 9 := rfl
        have hil9 : 9 < bs.length := by rw [← h9n]; exact hil
        have hyb9 : bs[9]'hil9 = yb := by rw [← hyb]; rfl
        simp only [h9n] at hacc Hv Hc hsucc
        wp_if_destruct
        · -- above 1: an error
          have hgt : ¬ yb.toNat < 2 := by
            simp only [hyZ, hc1] at Hif; exact Nat.not_lt.mpr (int_lt 1 _ Hif)
          wp_for_post
          iapply HΦ
          iframe
          ipureintro
          rw [EtcdGrove.Wire.readVarint_bad10 bs Hc hil9 (by rw [hyb9]; exact hgt)]
        · have hle : yb.toNat < 2 := by
            simp only [hyZ, hc1] at Hif; exact Nat.lt_succ_of_le (Nat.le_of_not_lt (fun h => Hif (by exact_mod_cast h)))
          have hle1 : yb.toNat ≤ 1 := Nat.le_of_lt_succ hle
          have hlt128 : yb.toNat < 128 := h2_128 hle
          have hstop := EtcdGrove.Wire.readVarint_stop bs 9 (Nat.le_refl 9) Hc hil9
            (by rw [hyb9]; exact hlt128) (fun _ => by rw [hyb9]; exact hle)
          rw [hyb9] at hstop
          have hw9 : uint.nat (W64 9) ≤ 9 := Nat.le_of_eq h9n
          have hvacc : uint.nat vw < 2 ^ (7 * uint.nat (W64 9)) := by rw [Hv, h9n]; exact hacc
          have hfit : uint.nat (W64 (uint.Z yb)) % 128 * 2 ^ (7 * uint.nat (W64 9)) < 2 ^ 64 := by
            rw [hyN, h9n]; exact varint_fits 9 _ (Nat.le_refl 9) (fun _ => hle1)
          have hval := varintStep vw _ _ hw9 hvacc hfit
          rw [Hv, hyN, h9n, Nat.mod_eq_of_lt hlt128, Nat.mul_comm] at hval
          wp_if_destruct
          · wp_for_post
            iapply HΦ
            iframe
            ipureintro
            rw [hstop]
            refine ⟨rfl, hval, ?_⟩
            · simp only [List.length_drop]; (clear hyb hyb9 Hc; word)
          · exfalso; simp only [hyZ, hc128] at Hif; exact Hif (by exact_mod_cast h2_128 hle)
      · have hn9 : uint.nat iw ≠ 9 := fun h => Hif (by (clear hyb Hc; word))
        have hv' := varintStep vw _ iw Hi9 (by rw [Hv]; exact hacc)
          (by rw [hyN]; exact varint_fits _ _ Hi9 (fun h => absurd h hn9))
        rw [hyN, Hv, ← hsucc] at hv'
        wp_if_destruct
        · -- the last byte
          have hlt : yb.toNat < 128 := by simp only [hyZ, hc128] at Hif; exact int_lt _ 128 Hif
          wp_for_post
          iapply HΦ
          iframe
          ipureintro
          rw [EtcdGrove.Wire.readVarint_stop bs _ Hi9 Hc hil (by rw [hyb]; exact hlt)
            (fun h => absurd h hn9), hyb]
          refine ⟨rfl, ?_, ?_⟩
          · rw [hv', hsucc, Nat.mod_eq_of_lt hlt, Nat.mul_comm]
          · simp only [List.length_drop]; (clear hyb Hc; word)
        · -- a continuation bit: the next byte
          have hge : 128 ≤ yb.toNat := by simp only [hyZ, hc128] at Hif; exact int_not_lt _ 128 Hif
          wp_for_post
          iframe
          iexists (iw + W64 1), _
          iframe
          ipureintro
          have hi1 : uint.nat (iw + W64 1) = uint.nat iw + 1 := by (clear hyb Hc; word)
          refine ⟨by omega, by rw [hi1]; exact hv', ?_⟩
          rw [hi1]
          intro j hj
          by_cases e : j = uint.nat iw
          · exact ⟨by omega, by simp only [e, hyb]; exact hge⟩
          · exact Hc j (by omega)
  · exfalso; word

end proof

end models_lab.pbcodec
end Perennial

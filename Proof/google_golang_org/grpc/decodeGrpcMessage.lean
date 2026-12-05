/-
The proof of `grpc.decodeGrpcMessage` (`Spec/google_golang_org/grpc/decodeGrpcMessage.lean`): the empty
message; else the loop looks for a `%` followed by two bytes, and returns `decodeGrpcMessageUnchecked`'s
decoding at the first, or the message itself if there is none (it then decodes to itself,
`grpcMsgDecode_id`).
-/
module

public import Spec.google_golang_org.grpc.decodeGrpcMessage
public import Spec.google_golang_org.grpc.decodeGrpcMessageUnchecked
public import Proof.google_golang_org.grpc.MsgDecode

@[expose] public section

set_option linter.iris.style.nameCheck false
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
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.decodeGrpcMessage.wp_proof
    (wp_unchecked : grpc.decodeGrpcMessageUnchecked.spec (GF := GF) (hG := hG)) :
    grpc.decodeGrpcMessage.spec (GF := GF) (hG := hG) := by
  intro m
  wp_start as #Hpkg
  wp_auto
  wp_if_destruct
  · (try wp_auto)
    rw [show grpcMsgDecode [] = [] by simp [grpcMsgDecode]]
    iapply HΦ; itrivial
  · wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %Hm
    have Hl : (m.length : Int) ≤ 2 ^ 47 := Hm
    (try wp_auto)
    ihave HI : (∃ (j : w64), "i" ∷ i_ptr ↦ j ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ m.length⌝ ∗
        "%Hc" ∷ ⌜∀ k, k < sint.nat j → k + 2 < m.length → m[k]? ≠ some 37⌝ : IProp GF) $$ [i]
    · iexists W64 0
      iframe
      ipureintro
      refine ⟨by word, ?_⟩
      intro k hk; simp [sint.nat] at hk
    wp_for HI
    wp_if_destruct
    · have hjl : sint.Z j < m.length := by word
      have hjn : sint.nat j < m.length := by
        have e : sint.Z j = BitVec.toInt j := rfl
        unfold sint.nat; omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true Hj.1), List.getElem?_eq_getElem hjn]
      dsimp only
      (try wp_auto)
      have hsum : sint.Z (j + W64 1) = sint.Z j + 1 := by word
      have hn1 : sint.nat (j + W64 1) = sint.nat j + 1 := by
        show (sint.Z (j + W64 1)).toNat = (sint.Z j).toNat + 1
        rw [hsum]; omega
      have hJ1 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ m.length := by rw [hsum]; omega
      wp_if_destruct
      · (try wp_auto)
        wp_if_destruct
        · -- a `%` followed by two bytes: the slow path
          wp_apply (wp_unchecked m)
          (try wp_auto)
          wp_for_post
          iapply HΦ; itrivial
        · (try wp_auto)
          wp_for_post
          iframe
          iexists (j + W64 1)
          iframe
          ipureintro
          refine ⟨hJ1, ?_⟩
          intro k hk hk2
          rw [hn1] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
          · exact Hc k hk hk2
          · exfalso
            have e : sint.Z j = BitVec.toInt j := rfl
            have h2' : ¬ sint.Z (j + W64 2) < sint.Z (W64 (m.length : Int)) := by assumption
            have : sint.Z (j + W64 2) = sint.Z j + 2 := by word
            have : sint.Z (W64 (m.length : Int)) = m.length := by word
            unfold sint.nat at hk2; omega
      · (try wp_auto)
        wp_for_post
        iframe
        iexists (j + W64 1)
        iframe
        ipureintro
        refine ⟨hJ1, ?_⟩
        intro k hk hk2
        rw [hn1] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact Hc k hk hk2
        · have hne : ¬ m[sint.nat j] = W8 37 := by assumption
          rw [List.getElem?_eq_getElem hjn]
          intro h; exact hne (Option.some.inj h)
    · have hdone : m.length ≤ sint.nat j := by
        have e : sint.Z j = BitVec.toInt j := rfl
        have e2 : sint.Z (W64 (m.length : Int)) = m.length := by word
        unfold sint.nat; omega
      (try wp_auto)
      rw [grpcMsgDecode_id m (fun k hk => Hc k (by omega) hk)]
      iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

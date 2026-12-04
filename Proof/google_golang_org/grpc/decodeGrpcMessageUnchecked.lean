/-
The proof of `grpc.decodeGrpcMessageUnchecked` (`Spec/google_golang_org/grpc/decodeGrpcMessageUnchecked.lean`):
the loop over the message's bytes keeps the builder's contents followed by the decoding of the bytes left
equal to the decoding of the whole message (`MsgDecode.lean`: a byte kept, or a `%` and two bytes
`strconv.ParseUint(_, 16, 8)` reads, `parseUint_hex2`).
-/
module

public import Spec.google_golang_org.grpc.decodeGrpcMessageUnchecked
public import Proof.google_golang_org.grpc.MsgDecode
public import Perennial.Spec.strconv.ParseUint
public import Perennial.Spec.strings.Builder__WriteByte
public import Perennial.Spec.strings.Builder__String
public import Perennial.Proof.strings.BuilderWriter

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

theorem grpc.decodeGrpcMessageUnchecked.wp_proof
    (wp_ParseUint : _root_.Perennial.strconv.ParseUint.spec (GF := GF) (hG := hG))
    (wp_WriteByte : _root_.Perennial.strings.Builder.WriteByte.spec (GF := GF) (hG := hG))
    (wp_String : _root_.Perennial.strings.Builder.String.spec (GF := GF) (hG := hG)) :
    grpc.decodeGrpcMessageUnchecked.spec (GF := GF) (hG := hG) := by
  intro m
  wp_start as #Hpkg
  ihave #Hsc : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %Hm
  have Hl : (m.length : Int) ≤ 2 ^ 47 := Hm
  (try wp_auto)
  ihave Hsb := strings.ownBuilder_zero sb_ptr $$ sb
  ihave HI : (∃ (j : w64) (acc : GoString), "i" ∷ i_ptr ↦ j ∗
      "Hsb" ∷ strings.ownBuilder sb_ptr acc ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ m.length⌝ ∗
      "%Hc" ∷ ⌜acc ++ grpcMsgDecode (m.drop (sint.nat j)) = grpcMsgDecode m⌝ : IProp GF) $$ [i Hsb]
  · iexists W64 0, []
    iframe
    ipureintro
    refine ⟨by word, ?_⟩
    simp [sint.nat]
  wp_for HI
  wp_if_destruct
  · have hjl : sint.Z j < m.length := by word
    have hjn : sint.nat j < m.length := by
      have e : sint.Z j = BitVec.toInt j := rfl
      unfold sint.nat; omega
    have hdrop : m.drop (sint.nat j) = m[sint.nat j] :: m.drop (sint.nat j + 1) :=
      List.drop_eq_getElem_cons hjn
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
      · -- a `%` and two bytes: `ParseUint` of them
        have h2 : sint.Z (j + W64 2) = sint.Z j + 2 := by word
        have h3 : sint.Z (j + W64 3) = sint.Z j + 3 := by word
        have hj3 : sint.Z j + 3 ≤ m.length := by word
        obtain ⟨a, b, r, hab⟩ : ∃ a b r, m.drop (sint.nat j + 1) = a :: b :: r := by
          have hlen : 2 ≤ (m.drop (sint.nat j + 1)).length := by
            rw [List.length_drop]
            have e : sint.Z j = BitVec.toInt j := rfl
            unfold sint.nat; omega
          match hd : m.drop (sint.nat j + 1), hlen with
          | a :: b :: r, _ => exact ⟨a, b, r, rfl⟩
        have hn3 : sint.nat (j + W64 3) = sint.nat j + 3 := by
          show (sint.Z (j + W64 3)).toNat = (sint.Z j).toNat + 3
          rw [h3]; omega
        have hsl : List.take (sint.nat (j + W64 3) - sint.nat (j + W64 1))
            (List.drop (sint.nat (j + W64 1)) m) = [a, b] := by
          rw [hn3, hn1, show sint.nat j + 3 - (sint.nat j + 1) = 2 by omega, hab]; rfl
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hJ1.1, by rw [hsum, h3]; omega, by rw [h3]; omega⟩), hsl]
        wp_apply (wp_ParseUint [a, b] (W64 16) (W64 8) (by decide) (by decide) (by decide) (by decide))
          as %px %perr Hp
        rw [parseUint_hex2]
        have h37 : m[sint.nat j] = W8 37 := by assumption
        have e37 : (W8 37 : w8) = 37 := rfl
        have hdrop3 : m.drop (sint.nat j) = W8 37 :: a :: b :: r := by
          rw [hdrop, hab, h37]
        by_cases hok : ∃ x y, hexVal a = some x ∧ hexVal b = some y
        · obtain ⟨x, y, hx, hy⟩ := hok
          rw [hx, hy]
          icases Hp with %Hp
          obtain ⟨rfl, rfl⟩ := Hp
          (try wp_auto)
          wp_apply (wp_WriteByte sb_ptr acc _) $$ [$Hsb] as Hsb
          (try wp_auto)
          wp_for_post
          iframe
          iexists (j + W64 2 + W64 1), acc ++ [W8 (uint.Z (W64 ((16 * x + y : Nat) : Int)))]
          iframe
          ipureintro
          have hx16 := hexVal_lt hx
          have hy16 := hexVal_lt hy
          have hb : W8 (uint.Z (W64 ((16 * x + y : Nat) : Int))) = BitVec.ofNat 8 (16 * x + y) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_ofNat]
            word
          have hs3 : sint.Z (j + W64 2 + W64 1) = sint.Z j + 3 := by word
          have hn3' : sint.nat (j + W64 2 + W64 1) = sint.nat j + 3 := by
            show (sint.Z (j + W64 2 + W64 1)).toNat = (sint.Z j).toNat + 3
            rw [hs3]; omega
          have hdropr : m.drop (sint.nat j + 3) = r := by
            have h := congrArg (List.drop 2) hab
            simp only [List.drop_drop] at h
            rw [show sint.nat j + 3 = sint.nat j + 1 + 2 by omega, h]
            rfl
          refine ⟨by rw [hs3]; omega, ?_⟩
          rw [hn3', hdropr, hb, List.append_assoc, List.singleton_append,
            ← grpcMsgDecode_pct_ok a b r x y hx hy, ← e37, ← hdrop3, Hc]
        · cases hx : hexVal a <;> cases hy : hexVal b
          all_goals first
            | (exfalso; exact hok ⟨_, _, hx, hy⟩)
            | (dsimp only
               icases Hp with ⟨%Hpx, Hne⟩
               iunfold strconv.numErrorOf at Hne
               icases Hne with ⟨%l, %e, %Hpe, -, -⟩
               subst Hpe
               (try wp_auto)
               wp_apply (wp_WriteByte sb_ptr acc _) $$ [$Hsb] as Hsb
               wp_for_post
               iframe
               iexists (j + W64 1), acc ++ [m[sint.nat j]]
               iframe
               ipureintro
               refine ⟨hJ1, ?_⟩
               rw [hn1, List.append_assoc, List.singleton_append, h37, hab, e37,
                 ← grpcMsgDecode_pct_bad a b r hok, ← e37, ← hdrop3, Hc])
      · (try wp_auto)
        have hplain : ¬(m[sint.nat j] = 37 ∧ 2 ≤ (m.drop (sint.nat j + 1)).length) := by
          intro ⟨_, hl⟩
          rw [List.length_drop] at hl
          have e : sint.Z j = BitVec.toInt j := rfl
          have h2' : ¬ sint.Z (j + W64 2) < sint.Z (W64 (m.length : Int)) := by assumption
          have : sint.Z (j + W64 2) = sint.Z j + 2 := by word
          have : sint.Z (W64 (m.length : Int)) = m.length := by word
          unfold sint.nat at hl; omega
        wp_apply (wp_WriteByte sb_ptr acc _) $$ [$Hsb] as Hsb
        wp_for_post
        iframe
        iexists (j + W64 1), acc ++ [m[sint.nat j]]
        iframe
        ipureintro
        refine ⟨hJ1, ?_⟩
        rw [hn1, List.append_assoc, List.singleton_append, ← grpcMsgDecode_cons_plain _ _ hplain, ← hdrop, Hc]
    · (try wp_auto)
      have hplain : ¬(m[sint.nat j] = 37 ∧ 2 ≤ (m.drop (sint.nat j + 1)).length) := by
        intro ⟨h, _⟩
        have hne : ¬ m[sint.nat j] = W8 37 := by assumption
        exact hne h
      wp_apply (wp_WriteByte sb_ptr acc _) $$ [$Hsb] as Hsb
      wp_for_post
      iframe
      iexists (j + W64 1), acc ++ [m[sint.nat j]]
      iframe
      ipureintro
      refine ⟨hJ1, ?_⟩
      rw [hn1, List.append_assoc, List.singleton_append, ← grpcMsgDecode_cons_plain _ _ hplain, ← hdrop, Hc]
  · have hdone : m.drop (sint.nat j) = [] := List.drop_eq_nil_of_le (by
      have e : sint.Z j = BitVec.toInt j := rfl
      have e2 : sint.Z (W64 (m.length : Int)) = m.length := by word
      unfold sint.nat; omega)
    rw [hdone] at Hc
    have hacc : acc = grpcMsgDecode m := by
      rw [← Hc]; simp [grpcMsgDecode]
    wp_apply (wp_String sb_ptr acc) $$ [$Hsb] as Hsb
    (try wp_auto)
    rw [hacc]
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

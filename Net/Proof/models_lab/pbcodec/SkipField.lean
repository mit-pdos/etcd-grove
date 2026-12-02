/-
The proof of `Net/Spec/models_lab/pbcodec/SkipField.lean`: a scalar is `skipScalar`'s; a group is
read tag by tag with the stack `open` of the groups not yet ended (outermost first), the loop
keeping the result of `Wire.skip` as that of `Wire.skipStack` on the stack reversed from the current
position (`Wire.skipStack_*`: a tag that does not parse, an end tag, a nested group, a scalar).
-/
module

public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.ConsumeTag
public import Net.Spec.models_lab.pbcodec.skipScalar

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

/-- The innermost open group is `open`'s last element; popping it leaves the rest. -/
theorem stack_pop (os : List w64) (st : List Nat) (h : os.map uint.nat = st.reverse)
    (hne : st ≠ []) :
    ∃ (hl : os.length - 1 < os.length),
      st = uint.nat (os[os.length - 1]'hl) :: ((os.take (os.length - 1)).map uint.nat).reverse := by
  rcases List.eq_nil_or_concat os with rfl | ⟨L, x, rfl⟩
  · simp at h
    exact absurd h hne
  · try simp only [List.concat_eq_append] at h ⊢
    refine ⟨by simp, ?_⟩
    simp only [List.map_append, List.map_cons, List.map_nil] at h
    have h2 := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.reverse_reverse, List.singleton_append] at h2
    rw [← h2]
    simp

theorem stack_push (os : List w64) (st : List Nat) (x : w64) (h : os.map uint.nat = st.reverse) :
    (os ++ [x]).map uint.nat = (uint.nat x :: st).reverse := by
  simp [h]

theorem SkipField.wp_proof (wp_ConsumeTag : ConsumeTag.spec (GF := GF) (hG := hG))
    (wp_skipScalar : skipScalar.spec (GF := GF) (hG := hG)) :
    SkipField.spec (GF := GF) (hG := hG) := by
  intro num typ b dq bs
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_if_destruct
  · wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %osl ⟨Hosl, Hocap⟩
    wp_auto
    ihave HI : (∃ (o : GoSlice) (os : List w64) (st : List Nat) (iw : w64),
        "Hopen" ∷ open_ptr ↦ o ∗ "Ho" ∷ o ↦* os ∗ "Hocap" ∷ ownSliceCap w64 o (DFrac.own 1) ∗
        "i" ∷ i_ptr ↦ iw ∗
        "%Hinv" ∷ ⌜os.map uint.nat = st.reverse ∧ st ≠ [] ∧ st.length ≤ 10001 ∧
          uint.nat iw ≤ bs.length ∧
          EtcdGrove.Wire.skipE 10001 (uint.nat num) 3 bs =
            EtcdGrove.Wire.skipStack st (bs.drop (uint.nat iw))⌝ : IProp GF) $$ [«open» i Hosl Hocap]
    · iexists _, [num], [uint.nat num], (W64 0)
      iframe
      ipureintro
      refine ⟨rfl, by simp, by simp, by word, ?_⟩
      rw [show uint.nat (W64 0) = 0 from rfl, List.drop_zero, EtcdGrove.Wire.skipStack_single]
    wp_for HI
    obtain ⟨Hmap, Hne, Hst, Hiw, Heq⟩ := Hinv
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
    have hsu : sint.nat iw = uint.nat iw := by word
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
    icases (ownSlice_split_all iw b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
    rw [hsu]
    wp_apply wp_ConsumeTag $$ [$Hb2] as %num2 %typ2 %n %ok ⟨Hb2, %Hr⟩
    ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
    · iapply (ownSlice_split_all iw b dq bs ⟨by word, by word⟩).2
      rw [hsu]
      iframe
    obtain ⟨hl, hst⟩ := stack_pop os st Hmap Hne
    cases ht : EtcdGrove.Wire.readTag (2 ^ 31) (bs.drop (uint.nat iw)) with
    | none =>
      rw [ht] at Hr; subst Hr
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      rw [show uint.nat (W64 3) = 3 from rfl, Heq, hst, EtcdGrove.Wire.skipStack_tagNone ht]
    | some t =>
      obtain ⟨n2, w2, r1⟩ := t
      rw [ht] at Hr
      obtain ⟨rfl, hn2, hw2, hn⟩ := Hr
      have hr1 := EtcdGrove.Wire.readTag_drop ht
      have hs1 := EtcdGrove.Wire.readTag_suffix ht
      obtain ⟨hb1, hb2, hb3⟩ := EtcdGrove.Wire.readTag_bounds ht
      have hrl : (bs.drop (uint.nat iw)).length = bs.length - uint.nat iw := List.length_drop
      have hi' : uint.nat (iw + n) = uint.nat iw + ((bs.drop (uint.nat iw)).length - r1.length) := by
        word
      have hdrop' : bs.drop (uint.nat (iw + n)) = r1 := by
        rw [hi', ← List.drop_drop, ← hr1]
      have hi'le : uint.nat (iw + n) ≤ bs.length := by rw [hi']; omega
      have hrest : (os.take (os.length - 1)).length = os.length - 1 := by simp
      have hosl : os.length = st.length := by
        have := congrArg List.length Hmap; simpa using this
      have hrest10 : ((List.map uint.nat (List.take (os.length - 1) os)).reverse).length ≤ 10000 := by
        simp; omega
      have hHeq : EtcdGrove.Wire.skipE 10001 (uint.nat num) 3 bs =
          EtcdGrove.Wire.skipStack (uint.nat os[os.length - 1] ::
            (List.map uint.nat (List.take (os.length - 1) os)).reverse) (bs.drop (uint.nat iw)) := by
        rw [Heq, hst]
      clear Heq
      wp_auto
      by_cases hw4 : typ2 = W64 4
      · -- an end-group tag
        simp only [hw4, _root_.decide_true]
        have hw4' : w2 = 4 := by rw [← hw2, hw4]; rfl
        subst hw4'
        have hE := EtcdGrove.Wire.skipStack_end (n := uint.nat (os[os.length - 1]'hl)) hrest10 ht
        rw [hE] at hHeq
        wp_auto
        ihave %Hol := ownSlice_len _ _ _ $$ Ho
        have hos1 : 1 ≤ os.length := by
          rw [hosl]; cases st with
          | nil => exact absurd rfl Hne
          | cons _ _ => simp
        have hlastZ : (sint.Z (o.len - W64 1)).toNat = os.length - 1 := by word
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
        wp_apply wp_load_slice_index o (sint.Z (o.len - W64 1)) os (DFrac.own 1)
          (os[os.length - 1]'hl) (by word) $$ [Ho] as Ho
        · iframe; ipureintro; rw [hlastZ]; simp
        wp_if_destruct
        · -- the innermost group ends: pop it
          have he2 : n2 = uint.nat (os[os.length - 1]'hl) := hn2.symm
          rw [ite_eq_left_of_eq_true _ _ (eq_true he2)] at hHeq
          have hsl : sint.nat (o.len - W64 1) = os.length - 1 := by word
          ihave %Hcw := ownSliceCap_wf _ _ $$ Hocap
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
          icases (ownSlice_split_all (o.len - W64 1) o (DFrac.own 1) os ⟨by word, by word⟩).1 $$ Ho
            with ⟨Ho1, Ho2⟩
          ihave Hocap := ownSlice_slice_absorb_capacity o _ (W64 0) (o.len - W64 1)
            ⟨by word, by word, by word⟩ $$ [$Ho2 $Hocap]
          rw [hsl]
          wp_auto
          wp_if_destruct
          · -- the outermost group ended
            have hrest0 : (List.map uint.nat (List.take (os.length - 1) os)).reverse = [] := by
              have : os.length - 1 = 0 := by word
              rw [this]; simp
            rw [hrest0] at hHeq
            wp_for_post
            iapply HΦ
            iframe
            ipureintro
            rw [show uint.nat (W64 3) = 3 from rfl, hHeq]
            refine ⟨rfl, ?_⟩
            rw [← hdrop', List.length_drop]
            omega
          · wp_for_post
            iframe
            iexists _, List.take (os.length - 1) os,
              (List.map uint.nat (List.take (os.length - 1) os)).reverse, (iw + n)
            iframe
            ipureintro
            refine ⟨by simp, ?_, by simp; omega, hi'le, ?_⟩
            · intro e
              have : List.take (os.length - 1) os = [] := by
                simpa using e
              have h0 : os.length - 1 = 0 := by
                have := congrArg List.length this; simp at this; omega
              apply Hif
              word
            · rw [hHeq, hdrop']
        · -- the end tag of another group: an error
          have hne2 : ¬ n2 = uint.nat (os[os.length - 1]'hl) := by
            intro e; apply Hif; apply BitVec.eq_of_toNat_eq
            have : uint.nat num2 = uint.nat (os[os.length - 1]'hl) := by rw [hn2, e]
            exact this.symm
          wp_for_post
          iapply HΦ
          iframe
          ipureintro
          rw [show uint.nat (W64 3) = 3 from rfl, hHeq, ite_eq_right_of_eq_false _ _ (eq_false hne2)]
      · simp only [hw4, _root_.decide_false]
        wp_auto
        by_cases hw3 : typ2 = W64 3
        · -- a group opens inside
          simp only [hw3, _root_.decide_true]
          have hw3' : w2 = 3 := by rw [← hw2, hw3]; rfl
          subst hw3'
          have hO := EtcdGrove.Wire.skipStack_open (n := uint.nat (os[os.length - 1]'hl)) hrest10 ht
          rw [hO] at hHeq
          ihave %Hol := ownSlice_len _ _ _ $$ Ho
          wp_auto
          wp_if_destruct
          · -- nested too deep: an error
            have h10 : (List.map uint.nat (List.take (os.length - 1) os)).reverse.length = 10000 := by
              simp; word
            wp_for_post
            iapply HΦ
            iframe
            ipureintro
            rw [show uint.nat (W64 3) = 3 from rfl, hHeq, h10]
            rfl
          · have h10 : ¬ (List.map uint.nat (List.take (os.length - 1) os)).reverse.length = 10000 := by
              simp; word
            rw [ite_eq_right_of_eq_false _ _ (eq_false h10)] at hHeq
            wp_apply wp_slice_literal
            isplitr
            · ipureintro; rfl
            iintro %nsl ⟨Hnsl, Hncap⟩
            wp_apply wp_slice_append $$ [$Ho $Hocap $Hnsl] as %o' ⟨Ho', Hocap', -⟩
            wp_for_post
            iframe
            iexists o', os ++ [num2], (uint.nat num2 :: st), (iw + n)
            iframe
            ipureintro
            refine ⟨stack_push os st num2 Hmap, by simp, ?_, hi'le, ?_⟩
            · simp only [List.length_cons]
              rw [← hosl]; word
            · rw [hHeq, hdrop', hn2, hst]
        · -- a value that is not a group
          simp only [hw3, _root_.decide_false]
          wp_auto
          have hw3' : w2 ≠ 3 := fun e => hw3 (by rw [e] at hw2; word)
          have hw4' : w2 ≠ 4 := fun e => hw4 (by rw [e] at hw2; word)
          have hS := EtcdGrove.Wire.skipStack_scalar (n := uint.nat (os[os.length - 1]'hl)) hrest10 ht
            hw3' hw4'
          rw [hS] at hHeq
          have hsu' : sint.nat (iw + n) = uint.nat (iw + n) := by word
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
          icases (ownSlice_split_all (iw + n) b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
          rw [hsu', hdrop']
          wp_apply wp_skipScalar $$ [$Hb2] as %m %ok2 ⟨Hb2, %Hr2⟩
          ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
          · iapply (ownSlice_split_all (iw + n) b dq bs ⟨by word, by word⟩).2
            rw [hsu', hdrop']
            iframe
          rw [hw2] at Hr2
          cases hk : EtcdGrove.Wire.skipScalar w2 r1 with
          | none =>
            rw [hk] at Hr2; subst Hr2
            rw [hk] at hHeq
            wp_auto
            wp_for_post
            iapply HΦ
            iframe
            ipureintro
            rw [show uint.nat (W64 3) = 3 from rfl, hHeq]
          | some r2 =>
            rw [hk] at Hr2
            obtain ⟨rfl, hm⟩ := Hr2
            rw [hk] at hHeq
            have hr2 := EtcdGrove.Wire.skipScalar_drop hk
            have hs2 := EtcdGrove.Wire.skipScalar_suffix hk
            have hi'' : uint.nat (iw + n + m) = uint.nat (iw + n) + (r1.length - r2.length) := by
              rw [hi'] at hi'le ⊢
              have := congrArg List.length hdrop'
              simp only [List.length_drop] at this
              word
            wp_auto
            wp_for_post
            iframe
            iexists o, os, st, (iw + n + m)
            iframe
            ipureintro
            refine ⟨Hmap, Hne, Hst, ?_, ?_⟩
            · rw [hi'']
              have := congrArg List.length hdrop'
              simp only [List.length_drop] at this
              omega
            · rw [hHeq, hst, hi'', ← List.drop_drop, hdrop', ← hr2]
  · wp_apply wp_skipScalar $$ [$Hb] as %n %ok ⟨Hb, %Hr⟩
    iapply HΦ; iframe; ipureintro
    have h3 : uint.nat typ ≠ 3 := fun e => by apply Hif; word
    simp only [EtcdGrove.Wire.skipE]
    rw [EtcdGrove.Wire.skip_scalar _ _ _ _ _ h3]
    exact Hr

end proof

end models_lab.pbcodec
end Perennial

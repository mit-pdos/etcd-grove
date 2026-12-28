/-
`(*FlagSet).parseOne` (see its spec). The loop over the name looks for the first `=`, which is the one after
the registered name, since that has none.
-/
module

public import Spec.flag.FlagSet__parseOne
public import Proof.flag.Lemmas
public import Perennial.Golang.Theory.String

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.flag.Assumptions]

namespace flag

theorem argText_len (n s : GoString) : (argText n s).length = 3 + n.length + s.length := by
  simp [argText]; omega

theorem argText_0 (n s : GoString) : (argText n s)[0]? = some (W8 45) := rfl
theorem argText_1 (n s : GoString) : (argText n s)[1]? = some (W8 45) := rfl
theorem argText_drop (n s : GoString) : (argText n s).drop 2 = n ++ (go!"=" ++ s) := rfl

/-- An accepted name has no `=`, and does not begin with `-`. -/
theorem nameOk_char {n : GoString} (h : nameOk n) :
    (∀ i : Nat, n[i]? ≠ some (W8 61)) ∧ n[0]? ≠ some (W8 45) := by
  constructor
  · intro i hi
    refine h.2 ?_
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hi
    refine ⟨n.take i, n.drop (i + 1), ?_⟩
    rw [List.append_assoc]
    have h1 : n.drop i = W8 61 :: n.drop (i + 1) := by rw [List.drop_eq_getElem_cons hlt, he]
    have h2 := List.take_append_drop i n
    rw [h1] at h2
    exact h2
  · intro h0
    refine h.1 ?_
    cases n with
    | nil => cases h0
    | cons a tl =>
      obtain rfl := Option.some.inj h0
      exact ⟨tl, rfl⟩

end flag

theorem flag.FlagSet.parseOne.wp_proof : flag.FlagSet.parseOne.spec (GF := GF) (hG := hG) := by
  refine ⟨?_, ?_⟩
  · intro f st fl s rest P Q Hfl Hne Hargs0
    wp_start as ⟨H, #Hset, HP⟩
    unfold flag.ownFlagSet
    icases H with ⟨%v, %fm, %am, H⟩
    iNamed H
    ihave %Hlen := ownSlice_len _ _ _ $$ Hargs
    ihave %Hwfs := ownSlice_wf _ _ _ $$ Hargs
    rw [Hargs0] at Hlen ⊢
    simp only [List.length_cons] at Hlen
    obtain ⟨Hu, Hpa, Hwf⟩ := Hv
    wp_auto
    wp_if_destruct
    · rw [Hif] at Hlen
      exact absurd Hlen.1 (Nat.succ_ne_zero _)
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index _ _ _ _ (argText fl.Name' s) (by word) $$ [] as -
    · iframe Hargs
      ipureintro; rfl
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
    have hal := flag.argText_len fl.Name' s
    have h0 := flag.argText_0 fl.Name' s
    have h1 := flag.argText_1 fl.Name' s
    have hd := flag.argText_drop fl.Name' s
    obtain ⟨hno, hno0⟩ := flag.nameOk_char (Hwf.names _ Hfl)
    have hn0 : 0 < fl.Name'.length := List.length_pos_iff.2 Hne
    generalize flag.argText fl.Name' s = A at *
    rw [decide_eq_false (by word)]
    wp_auto
    have z0 : sint.nat (W64 0) = 0 := rfl
    have z0' : (0 : Int) ≤ sint.Z (W64 0) := by decide
    simp only [z0, z0', ite_true, h0]
    wp_auto
    simp only [h1]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as -
    rw [decide_eq_false (by word)]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as -
    rw [ite_eq_left (by word)]
    wp_auto
    have hB : (A.drop (sint.nat (W64 1 + W64 1))).take (sint.nat (W64 (A.length : Int)) - sint.nat (W64 1 + W64 1)) =
        fl.Name' ++ (go!"=" ++ s) := by
      rw [show sint.nat (W64 1 + W64 1) = 2 from rfl, hd, List.take_of_length_le]
      simp only [List.length_append, List.length_cons, List.length_nil]
      word
    rw [hB]
    obtain ⟨c, hc⟩ : ∃ c, fl.Name'[0]? = some c := ⟨_, List.getElem?_eq_getElem hn0⟩
    have hc1 : c ≠ W8 45 := fun e => hno0 (by rw [hc, e])
    have hc2 : c ≠ W8 61 := fun e => hno 0 (by rw [hc, e])
    have hBl : (fl.Name' ++ (go!"=" ++ s)).length = fl.Name'.length + 1 + s.length := by simp; omega
    have hB0 : (fl.Name' ++ (go!"=" ++ s))[0]? = some c := by rw [List.getElem?_append_left hn0, hc]
    have hBj : ∀ j < fl.Name'.length, (fl.Name' ++ (go!"=" ++ s))[j]? = fl.Name'[j]? := fun j hj =>
      List.getElem?_append_left hj
    have hBn : (fl.Name' ++ (go!"=" ++ s))[fl.Name'.length]? = some (W8 61) := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hBt : (fl.Name' ++ (go!"=" ++ s)).take fl.Name'.length = fl.Name' := List.take_left
    have hBd : (fl.Name' ++ (go!"=" ++ s)).drop (fl.Name'.length + 1) = s := by
      rw [List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel_left]; rfl
    generalize fl.Name' ++ (go!"=" ++ s) = B at *
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %HlB
    rw [decide_eq_false (by word)]
    wp_auto
    simp only [z0, z0', ite_true, hB0]
    wp_auto
    rw [decide_eq_false hc1]
    wp_auto
    simp only [z0, z0', ite_true, hB0]
    wp_auto
    rw [decide_eq_false hc2]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ((Hfm fl.Name').2 (List.mem_map_of_mem Hfl))
    ihave ⟨%fl', %hfl', #Hl⟩ := Hptrs $$ %_ %_ %hl
    obtain rfl := Hwf.unique hfl'.1 Hfl hfl'.2
    ihave Hl' := Hl
    iunfold flag.isFlagPtr at Hl'
    iStructNamed Hl'
    ihave HI : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "%Hj" ∷ ⌜1 ≤ j ∧ j ≤ fl'.Name'.length⌝ : IProp GF) $$ [i]
    · iexists 1
      iframe i
      ipureintro; exact ⟨Nat.le_refl _, hn0⟩
    wp_for HI
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as -
    have hj3 : sint.Z (W64 (j : Int)) = j := by word
    have hj4 : sint.Z (W64 (B.length : Int)) = B.length := by word
    have hj1 : sint.nat (W64 (j : Int)) = j := by word
    have hj2 : (0 : Int) ≤ sint.Z (W64 (j : Int)) := by rw [hj3]; omega
    have hj5 : sint.Z (W64 (j : Int)) < sint.Z (W64 (B.length : Int)) := by
      rw [hj3, hj4]
      have := Hj.2
      rw [hBl]
      push_cast
      omega
    rw [decide_eq_true hj5]
    simp only [decide_true, ↓reduceIte]
    wp_auto
    simp only [hj1, hj2, ite_true]
    rcases Nat.lt_or_eq_of_le Hj.2 with hjl | hjl
    · -- not yet at the `=`
      obtain ⟨b, hb⟩ : ∃ b, fl'.Name'[j]? = some b := ⟨_, List.getElem?_eq_getElem hjl⟩
      have hb1 : b ≠ W8 61 := fun e => hno j (by rw [hb, e])
      simp only [hBj j hjl, hb]
      wp_auto
      rw [decide_eq_false hb1]
      wp_auto
      wp_for_post
      iframe
      iexists j + 1
      rw [show W64 (((j + 1 : Nat) : Int)) = W64 (j : Int) + W64 1 by word]
      iframe i
      ipureintro; omega
    · subst hjl
      simp only [hBn]
      wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as -
      rw [ite_eq_left (by word)]
      wp_auto
      rw [ite_eq_left (by word)]
      wp_auto
      wp_for_post
      have e1 : (B.drop (sint.nat (W64 (fl'.Name'.length : Int) + W64 1))).take
          (sint.nat (W64 (B.length : Int)) - sint.nat (W64 (fl'.Name'.length : Int) + W64 1)) = s := by
        have a1 : sint.nat (W64 (fl'.Name'.length : Int) + W64 1) = fl'.Name'.length + 1 := by word
        rw [a1, hBd]
        apply List.take_of_length_le
        word
      have e2 : (B.drop 0).take (sint.nat (W64 (fl'.Name'.length : Int)) - 0) = fl'.Name' := by
        rw [hj1, List.drop_zero, Nat.sub_zero, hBt]
      rw [e1, e2]
      wp_apply flag.wp_lookup2N $$ Hformal as Hformal
      simp only [hl, Option.getD_some, Option.isSome_some, decide_true]
      wp_auto
      have hwf : ({ st.setAll [fl'.Name'] with args := rest } : flag.FlagSetSt).wf := by
        have h := flag.wf_setAll Hwf [fl'.Name'] (by
          intro n hn; rw [List.mem_singleton.1 hn]; exact List.mem_map_of_mem Hfl)
        exact ⟨h.nodup, h.names, h.sets⟩
      ihave #Hrest : (slice.slice v.args' GoString (W64 1) v.args'.len ↦*□ rest) $$ []
      · ihave ⟨-, #Hmid, -⟩ := (ownSlice_slice (W64 1) v.args'.len v.args' DFrac.discard (A :: rest)
          ⟨by decide, by word, by word⟩).1 $$ Hargs
        rw [show subslice (sint.nat (W64 1)) (sint.nat v.args'.len) (A :: rest) = rest by
          rw [show sint.nat (W64 1) = 1 from rfl, ← Hlen.1]
          simp [subslice]]
        iexact Hmid
      ihave Hfin : (∀ v' : _root_.Perennial.flag.FlagSet, ⌜v'.undef' = map.nil ∧ v'.parsed' = st.parsed ∧
            v'.args' = slice.slice v.args' GoString (W64 1) v.args'.len ∧ v'.formal' = v.formal'⌝ → f ↦ v' -∗ Q -∗
            v'.actual' ↦$ (<[fl'.Name' := l]> am) -∗ Φ (PairV #true #GoInterface.nil)) $$ [HΦ Hformal]
      · iintro %v' %hv' Hf HQ Hm
        iapply HΦ
        iframe HQ
        iexists v', fm, _
        unfold named
        iframe Hf
        rw [hv'.2.2.1, hv'.2.2.2]
        iframe Hformal
        isplitl
        · unfold flag.ownMapN
          iright; iexact Hm
        isplitl
        · iexact Hrest
        isplitl
        · ipureintro; exact ⟨hv'.1, hv'.2.1, hwf⟩
        isplitl
        · ipureintro; exact Hfm
        isplitl
        · ipureintro
          exact flag.actual_set _ _ hl Ham
        isplitl
        · simp only [flag.FlagSetSt.setAll]
          imodintro; iexact Hptrs
        · simp only [flag.FlagSetSt.setAll]
          imodintro; iexact Hvals
      ihave Hbf := Hvals $$ %_ %Hfl
      unfold flag.valueSet flag.isFlagValue
      icases Hset with ⟨%ii, %hii, #Hset⟩
      icases Hbf with ⟨%ii', %hii', #Hbf⟩
      rw [hii] at *
      obtain rfl := GoInterface.ok.inj hii'
      simp only
      cases hc : go.typeSetContains ii.ty _root_.Perennial.flag.boolFlag.ty with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        wp_auto
        wp_apply Hset $$ HP as HQ
        by_cases hf0 : v.actual' = map.nil
        · rw [decide_eq_true hf0, hf0]
          wp_auto
          ihave %he := flag.ownMapN_nil _ $$ Hactual
          subst he
          wp_apply wp_map_make1 (K := GoString) (V := Loc) as %r Hm
          wp_apply wp_mapInsert $$ Hm as Hm
          iapply Hfin $$ [] Hf HQ Hm
          ipureintro
          exact ⟨Hu, Hpa, rfl, rfl⟩
        · rw [decide_eq_false hf0]
          wp_auto
          ihave Hm := flag.ownMapN_not_nil _ _ hf0 $$ Hactual
          wp_apply wp_mapInsert $$ Hm as Hm
          iapply Hfin $$ [] Hf HQ Hm
          ipureintro
          exact ⟨Hu, Hpa, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte]
        wp_auto
        wp_apply Hbf $$ %trivial as %b -
        cases b
        · wp_auto
          wp_apply Hset $$ HP as HQ
          by_cases hf0 : v.actual' = map.nil
          · rw [decide_eq_true hf0, hf0]
            wp_auto
            ihave %he := flag.ownMapN_nil _ $$ Hactual
            subst he
            wp_apply wp_map_make1 (K := GoString) (V := Loc) as %r Hm
            wp_apply wp_mapInsert $$ Hm as Hm
            iapply Hfin $$ [] Hf HQ Hm
            ipureintro
            exact ⟨Hu, Hpa, rfl, rfl⟩
          · rw [decide_eq_false hf0]
            wp_auto
            ihave Hm := flag.ownMapN_not_nil _ _ hf0 $$ Hactual
            wp_apply wp_mapInsert $$ Hm as Hm
            iapply Hfin $$ [] Hf HQ Hm
            ipureintro
            exact ⟨Hu, Hpa, rfl, rfl⟩
        · wp_auto
          wp_apply Hset $$ HP as HQ
          by_cases hf0 : v.actual' = map.nil
          · rw [decide_eq_true hf0, hf0]
            wp_auto
            ihave %he := flag.ownMapN_nil _ $$ Hactual
            subst he
            wp_apply wp_map_make1 (K := GoString) (V := Loc) as %r Hm
            wp_apply wp_mapInsert $$ Hm as Hm
            iapply Hfin $$ [] Hf HQ Hm
            ipureintro
            exact ⟨Hu, Hpa, rfl, rfl⟩
          · rw [decide_eq_false hf0]
            wp_auto
            ihave Hm := flag.ownMapN_not_nil _ _ hf0 $$ Hactual
            wp_apply wp_mapInsert $$ Hm as Hm
            iapply Hfin $$ [] Hf HQ Hm
            ipureintro
            exact ⟨Hu, Hpa, rfl, rfl⟩
  · intro f st Hstop
    wp_start as H
    unfold flag.ownFlagSet
    icases H with ⟨%v, %fm, %am, H⟩
    iNamed H
    ihave %Hlen := ownSlice_len _ _ _ $$ Hargs
    wp_auto
    wp_if_destruct
    · iapply HΦ
      iexists v, fm, am
      iframe Hf Hformal Hactual
      iframe #
      ipureintro
      exact ⟨Hv, Hfm, Ham⟩
    · rw [ite_eq_left (by word)]
      obtain ⟨a, tl, ha⟩ : ∃ a tl, st.args = a :: tl := by
        cases h : st.args with
        | nil => rw [h] at Hlen; exfalso; simp at Hlen; word
        | cons a tl => exact ⟨a, tl, rfl⟩
      wp_apply wp_load_slice_index _ _ _ _ a (by word) $$ [] as -
      · iframe Hargs
        ipureintro; rw [ha]; rfl
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
      have hstop := Hstop a (by rw [ha]; rfl)
      -- the first argument is not a flag: whatever its length says, the guard is true
      have hguard : List.length a < 2 ∨ ∃ c, a[0]? = some c ∧ c ≠ W8 45 := by
        rcases hstop with h | h
        · exact Or.inl h
        · cases a with
          | nil => exact Or.inl (by simp)
          | cons c cs => exact Or.inr ⟨c, rfl, fun e => h (by rw [e]; rfl)⟩
      by_cases hlt : List.length a < 2
      · rw [decide_eq_true (by word)]
        wp_auto
        iapply HΦ
        iexists v, fm, am
        iframe Hf Hformal Hactual
        iframe #
        ipureintro
        exact ⟨Hv, Hfm, Ham⟩
      · obtain ⟨c, hc, hne⟩ := hguard.resolve_left hlt
        rw [decide_eq_false (by word)]
        wp_auto
        simp only [show sint.nat (W64 0) = 0 from rfl, show (0 : Int) ≤ sint.Z (W64 0) by decide, ite_true, hc]
        wp_auto
        rw [decide_eq_false hne]
        wp_auto
        iapply HΦ
        iexists v, fm, am
        iframe Hf Hformal Hactual
        iframe #
        ipureintro
        exact ⟨Hv, Hfm, Ham⟩

end proof

end EtcdGrove
end Perennial

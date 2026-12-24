/-
Proof of `Spec/syscall/Environ.lean`, over the Go model (`models/syscall/model.go`): the first loop copies
the launch environment through `envAt`, the second (Go's `copyenv`) blanks the entries whose key is an
earlier entry's (`envBlankFrom`), the third keeps the non-empty ones (`envList`).
-/
module

public import Spec.syscall.Environ
public import Spec.syscall.envAt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.syscall.Assumptions]

-- the loops are proved over the slice, element by element
attribute [-instance] pure_wp_slice_for_range

private theorem w64_succ (j : Nat) : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word

/-- `copyenv`'s map after the entries `done`: its keys are their keys. -/
private def envSeen (m : GMap GoString w64) (done : List GoString) : Prop :=
  ∀ k, (m !! k).isSome = true ↔ ∃ e ∈ done, envKey e = some k

private theorem envSeen_none {m : GMap GoString w64} {done : List GoString} {e : GoString}
    (h : envSeen m done) (he : envKey e = none) : envSeen m (done ++ [e]) := by
  intro k; rw [h k]; simp [or_and_right, exists_or, he]

private theorem envSeen_old {m : GMap GoString w64} {done : List GoString} {e k : GoString}
    (h : envSeen m done) (he : envKey e = some k) (hk : (m !! k).isSome = true) :
    envSeen m (done ++ [e]) := by
  intro k'; rw [h k']
  constructor
  · rintro ⟨e', h1, h2⟩; exact ⟨e', by simp [h1], h2⟩
  · rintro ⟨e', h1, h2⟩
    rcases List.mem_append.mp h1 with h1 | h1
    · exact ⟨e', h1, h2⟩
    · rw [List.mem_singleton.mp h1, he] at h2
      cases h2; exact (h k).mp hk

private theorem envSeen_new {m : GMap GoString w64} {done : List GoString} {e k : GoString} {v : w64}
    (h : envSeen m done) (he : envKey e = some k) : envSeen (<[k := v]> m) (done ++ [e]) := by
  intro k'
  by_cases hk : k = k'
  · subst hk
    rw [GMap.lookup_insert_eq]
    exact ⟨fun _ => ⟨e, by simp, he⟩, fun _ => rfl⟩
  · rw [GMap.lookup_insert_ne _ _ hk, h k']
    constructor
    · rintro ⟨e', h1, h2⟩; exact ⟨e', by simp [h1], h2⟩
    · rintro ⟨e', h1, h2⟩
      rcases List.mem_append.mp h1 with h1 | h1
      · exact ⟨e', h1, h2⟩
      · rw [List.mem_singleton.mp h1, he] at h2; cases h2; exact absurd rfl hk

theorem syscall.Environ.wp_proof
    (wp_envAt : syscall.envAt.spec (GF := GF) (hG := hG)) :
    syscall.Environ.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX
  generalize hL : Fs.fsEnviron (L := hG.goose_localGS) = L
  wp_start
  wp_auto
  wp_apply wp_slice_literal (V := GoString) []
  isplitr
  · ipureintro; rfl
  iintro %slE ⟨HslE, HcapE⟩
  wp_auto
  -- the launch environment, entry by entry
  ihave IH : iprop(∃ (sl : GoSlice) (n : Nat), "envs" ∷ envs_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* L.take n ∗
      "Hcap" ∷ ownSliceCap GoString sl (DFrac.own 1) ∗ "%Hn" ∷ ⌜n ≤ L.length⌝) $$ [envs HslE HcapE]
  · iexists _, 0
    simp only [List.take_zero]
    iframe
    ipureintro; exact Nat.zero_le _
  wp_for IH
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  have hlen : sl.len.toNat = n := by
    have := Hlen.1; rw [List.length_take, Nat.min_eq_left Hn] at this; word
  wp_apply wp_envAt
  rw [hL, hlen]
  wp_if_destruct
  · -- one more entry
    obtain ⟨e, he⟩ : ∃ e, L[n]? = some e := ⟨_, List.getElem?_eq_getElem Hif⟩
    rw [show L.getD n [] = e by rw [List.getD_eq_getElem?_getD, he]; rfl]
    wp_apply wp_slice_literal (V := GoString) [e]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
    wp_for_post
    iframe
    iexists _, (n + 1)
    rw [show L.take (n + 1) = L.take n ++ [e] by rw [List.take_add_one, he]; rfl]
    iframe
    ipureintro; exact Hif
  · -- the copy is complete
    have hnl : n = L.length := by omega
    subst hnl
    rw [List.take_length]
    wp_for_post
    clear Hlen
    ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
    clear hlen
    wp_apply wp_map_make1 (K := GoString) (V := w64) as %mref Hm
    ihave Hsv : (∃ v : GoString, s_ptr ↦ v : IProp GF) $$ [s]
    · iexists _; iexact s
    ihave Hiv : (∃ v : w64, i_ptr ↦ v : IProp GF) $$ [i]
    · iexists _; iexact i
    unfold slice.forRange
    wp_auto
    rename_i ip
    ihave Hinv : (∃ (n : Nat) (m : GMap GoString w64), "i" ∷ i_ptr ↦ W64 (n : Int) ∗
        "Hsl" ∷ sl ↦* envBlankAt L n ∗ "Hm" ∷ mref ↦$ m ∗
        "Hsv" ∷ (∃ v : GoString, s_ptr ↦ v) ∗ "Hiv" ∷ (∃ v : w64, ip ↦ v) ∗
        "%Hn" ∷ ⌜n ≤ L.length⌝ ∗ "%Hseen" ∷ ⌜envSeen m (L.take n)⌝ ∗
        "%Hbd" ∷ ⌜∀ x ∈ L.take n, (x.length : Int) ≤ maxAddr⌝ : IProp GF) $$ [i Hsl Hm Hsv Hiv]
    · iexists 0, ∅
      rw [envBlankAt_zero]
      iframe
      ipureintro
      refine ⟨Nat.zero_le _, fun k => ?_, by simp⟩
      simp [GMap.lookup_empty]
    clear Hn Hif
    wp_for Hinv
    by_cases hn : n < L.length
    · have hc : sint.Z (W64 (n : Int)) < sint.Z sl.len := by word
      have h0 : 0 ≤ sint.Z (W64 (n : Int)) := by word
      have hsn : (sint.Z (W64 (n : Int))).toNat = n := by word
      simp only [decide_eq_true hc, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨e, he⟩ : ∃ e, L[n]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
      have ht : L.take (n + 1) = L.take n ++ [e] := by rw [List.take_add_one, he]; rfl
      wp_apply (wp_load_slice_index (t := go.string) sl (sint.Z (W64 (n : Int))) (envBlankAt L n)
        (DFrac.own 1) e h0) $$ [Hsl] as Hsl
      · iframe; ipureintro; rw [hsn]; exact envBlankAt_getElem? he
      icases Hsv with ⟨%sv, s⟩
      icases Hiv with ⟨%iv, iv⟩
      wp_auto
      ihave HI : (∃ (j : Nat), "j" ∷ j_ptr ↦ W64 (j : Int) ∗
          "%Hj" ∷ ⌜j ≤ e.length ∧ ∀ k < j, e[k]? ≠ some 61#8⌝ : IProp GF) $$ [j]
      · iexists 0
        iframe j
        ipureintro; exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      wp_for HI
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %Hm
      have Hl : e.length < 2 ^ 63 := by unfold maxAddr at Hm; omega
      have hbd : ∀ x ∈ L.take n ++ [e], (x.length : Int) ≤ maxAddr := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact Hbd x hx
        · rw [List.mem_singleton.mp hx]; exact Hm
      wp_if_destruct
      · simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
        have Hjl : j < e.length := by have := Hj.1; clear Hj; revert Hif; word
        have Hk : sint.nat (W64 (j : Int)) = j := by clear Hj; word
        have Hk0 : 0 ≤ sint.Z (W64 (j : Int)) := by clear Hj; word
        obtain ⟨b, Hb⟩ : ∃ b, e[j]? = some b := ⟨_, List.getElem?_eq_getElem Hjl⟩
        try wp_auto
        simp only [Hk, Hk0, ↓reduceIte, Hb]
        try wp_auto
        wp_if_destruct
        · -- the entry's key is `e[:j]`
          have hek := envKey_eq_take Hb Hj.2
          have hsl : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (j : Int)) ∧
              sint.Z (W64 (j : Int)) ≤ (e.length : Int) := by clear Hj; word
          simp only [hsl, _root_.and_self, ↓reduceIte, Hk, Nat.sub_zero, List.drop_zero]
          wp_auto
          wp_apply wp_map_lookup2 go.string go.int mref m (e.take j) (DFrac.own 1) $$ Hm as Hm
          by_cases hseen : (m !! e.take j).isSome = true
          · -- an earlier entry's key: the entry is blanked
            simp only [hseen, _root_.decide_true, Bool.not_true]
            wp_auto
            simp only [h0, hc, _root_.and_self, ↓reduceIte]
            wp_apply wp_store_slice_index sl (sint.Z (W64 (n : Int))) (envBlankAt L n) ([] : GoString)
              $$ [Hsl] as Hsl
            · iframe; ipureintro; rw [envBlankAt_length]; exact ⟨h0, by omega⟩
            wp_for_post
            iapply wp_for_post_do
            wp_auto
            iframe
            iexists (n + 1), m
            obtain ⟨e', he', hk'⟩ := (Hseen _).mp hseen
            rw [← w64_succ n, envBlankAt_succ_blank he (by simp [hek]) ⟨e', he', hk'.trans hek.symm⟩,
              ht, hsn]
            iframe
            isplitl [s]
            · iexists _; iexact s
            isplitl [iv]
            · iexists _; iexact iv
            ipureintro; exact ⟨hn, envSeen_old Hseen hek hseen, hbd⟩
          · -- a new key: recorded, the entry kept
            simp only [hseen]
            wp_auto
            wp_apply wp_mapInsert go.string mref m (e.take j) (W64 (n : Int)) $$ Hm as Hm
            wp_for_post
            iapply wp_for_post_do
            wp_auto
            iframe
            iexists (n + 1), (<[e.take j := W64 (n : Int)]> m)
            rw [← w64_succ n, envBlankAt_succ_keep he (.inr fun e' he' hk' =>
              hseen ((Hseen _).mpr ⟨e', he', hk'.trans hek⟩)), ht]
            iframe
            isplitl [s]
            · iexists _; iexact s
            isplitl [iv]
            · iexists _; iexact iv
            ipureintro; exact ⟨hn, envSeen_new Hseen hek, hbd⟩
        · wp_for_post
          iframe
          iexists j + 1
          isplitl
          · rw [← w64_succ]; iexact j
          ipureintro
          refine ⟨by omega, fun k hk => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
          · exact Hj.2 k hk
          · rw [Hb]; intro h; exact ‹¬b = 61#8› (Option.some.inj h)
      · -- no `=`: the entry is kept
        simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
        have Hjl : j = e.length := by have := Hj.1; clear Hj; revert Hif; word
        have hek : envKey e = none := envKey_eq_none (Hjl ▸ Hj.2)
        simp only [Hif, decide_false, Bool.false_eq_true, ↓reduceIte]
        iapply wp_for_post_do
        wp_auto
        iframe
        iexists (n + 1), m
        rw [← w64_succ n, envBlankAt_succ_keep he (.inl hek), ht]
        iframe
        isplitl [s]
        · iexists _; iexact s
        isplitl [iv]
        · iexists _; iexact iv
        ipureintro; exact ⟨hn, envSeen_none Hseen hek, hbd⟩
    · have hc : ¬ sint.Z (W64 (n : Int)) < sint.Z sl.len := by word
      have hnl : n = L.length := by omega
      subst hnl
      rw [List.take_length] at Hbd
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wp_slice_make3 (V := GoString) (W64 0) sl.len (by word) as %a ⟨Ha, Hacap, -⟩
      ihave Hacap := ownSliceCapZero_ownSliceCap $$ Hacap
      simp only [List.replicate_zero]
      ihave %HlenB := ownSlice_len _ _ _ $$ Hsl
      have hall := envBlankAt_all L
      generalize envBlankAt L L.length = B at hall HlenB
      -- the non-empty entries
      ihave Hinv : (∃ (n : Nat) (a : GoSlice), "i" ∷ i_ptr ↦ W64 (n : Int) ∗ "Hsl" ∷ sl ↦* B ∗
          "a" ∷ a_ptr ↦ a ∗ "Ha" ∷ a ↦* (B.take n).filter (fun e => !decide (e = [])) ∗
          "Hacap" ∷ ownSliceCap GoString a (DFrac.own 1) ∗
          "Hev" ∷ (∃ v : GoString, env_ptr ↦ v) ∗ "%Hn" ∷ ⌜n ≤ B.length⌝ : IProp GF)
          $$ [i Hsl a Ha Hacap env]
      · iexists 0, a
        simp only [List.take_zero, List.filter_nil]
        iframe
        isplitl [env]
        · iexists _; iexact env
        ipureintro; exact Nat.zero_le _
      clear hn hc Hn Hseen
      wp_for Hinv
      by_cases hn : n < B.length
      · have hc : sint.Z (W64 (n : Int)) < sint.Z sl.len := by word
        have h0 : 0 ≤ sint.Z (W64 (n : Int)) := by word
        have hsn : (sint.Z (W64 (n : Int))).toNat = n := by word
        simp only [decide_eq_true hc, ↓reduceIte]
        wp_auto
        simp only [h0, hc, _root_.and_self, ↓reduceIte]
        obtain ⟨e, he⟩ : ∃ e, B[n]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
        have ht : B.take (n + 1) = B.take n ++ [e] := by rw [List.take_add_one, he]; rfl
        wp_apply (wp_load_slice_index (t := go.string) sl (sint.Z (W64 (n : Int))) B
          (DFrac.own 1) e h0) $$ [Hsl] as Hsl
        · iframe; ipureintro; rw [hsn]; exact he
        icases Hev with ⟨%ev, env⟩
        wp_auto
        wp_if_destruct
        · -- an empty string: left out
          iapply wp_for_post_do
          wp_auto
          iframe
          iexists (n + 1), a
          rw [← w64_succ n, ht, List.filter_append]
          simp only [List.filter_cons, List.filter_nil, _root_.decide_true, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, List.append_nil]
          iframe
          isplitl [env]
          · iexists _; iexact env
          ipureintro; exact hn
        · wp_apply wp_slice_literal (V := GoString) [e]
          isplitr
          · ipureintro; rfl
          iintro %sl1 ⟨Hsl1, -⟩
          wp_auto
          wp_apply wp_slice_append $$ [$Ha $Hacap $Hsl1] as %a' ⟨Ha, Hacap, -⟩
          iapply wp_for_post_do
          wp_auto
          iframe
          iexists (n + 1), a'
          rw [← w64_succ n, ht, List.filter_append]
          simp only [List.filter_cons, List.filter_nil, decide_eq_false Hif, Bool.not_false,
            ↓reduceIte]
          iframe
          isplitl [env]
          · iexists _; iexact env
          ipureintro; exact hn
      · have hc : ¬ sint.Z (W64 (n : Int)) < sint.Z sl.len := by word
        have hnl : n = B.length := by omega
        subst hnl
        simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
        wp_auto
        rw [List.take_length, hall]
        iapply HΦ
        iframe
        ipureintro; exact fun e he => Hbd e (mem_of_mem_envList he)

end proof

end EtcdGrove
end Perennial

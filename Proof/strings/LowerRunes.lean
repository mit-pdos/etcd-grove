/-
**`strings.lowersTo` is what Go's `strings.ToLower` computes**: Perennial's `strings.ToLower` returns
`strings.mapRunes unicode.toLower s` (each rune decoded, mapped by Go's table and encoded), and that is a
lower-case ASCII word `w` exactly when `strings.lowersTo s w` (`mapRunes_lowersTo`). Pure. Lean-first.
-/
module

public import Proof.strings.Lower
public import Perennial.Proof.strings.ToLowerDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open _root_.Perennial.strings (mapRunes asciiLower)

/-- What `toLower_lt` needs of an entry of Go's case table: it maps no rune above 127 to an ASCII one, but
`U+0130` and `U+212A`. -/
def strings.lowerAsciiOk (t : unicode.CaseRangeT) : Bool :=
  decide (0 ≤ sint.Z t.1 ∧ sint.Z t.2.1 ≤ 1114111 ∧
    (sint.Z t.2.1 ≤ 127 ∨
      if 1114111 < sint.Z t.2.2.2.1 then 127 < sint.Z t.1
      else 127 < sint.Z t.1 + sint.Z t.2.2.2.1 ∨
        (sint.Z t.1 = sint.Z t.2.1 ∧ (sint.Z t.1 = 304 ∨ sint.Z t.1 = 8490))))

theorem strings.caseRangesTab_lowerAsciiOk : unicode.caseRangesTab.all strings.lowerAsciiOk = true := by
  decide +kernel

/-- **The runes above 127 whose lower case is ASCII**: `U+0130` and `U+212A` (KELVIN SIGN). -/
theorem strings.toLower_lt (r : w32) (h : 127 < sint.Z r) (hl : sint.Z (unicode.toLower r) < 128) :
    r = W32 304 ∨ r = W32 8490 := by
  unfold unicode.toLower at hl
  rw [ite_eq_right (by omega)] at hl
  unfold unicode.toCase at hl
  split at hl
  · rename_i t ht
    have hin : sint.Z t.1 ≤ sint.Z r ∧ sint.Z r ≤ sint.Z t.2.1 := by
      have := List.find?_some ht
      simpa [unicode.inCaseRange] using this
    have hok := of_decide_eq_true
      (List.all_eq_true.1 strings.caseRangesTab_lowerAsciiOk t (List.mem_of_find?_eq_some ht))
    obtain ⟨h1, h2, h3⟩ := hok
    have hd : t.delta (W64 1) = t.2.2.2.1 := rfl
    unfold unicode.convertCaseOf at hl
    rw [hd] at hl
    rcases h3 with h3 | h3
    · omega
    split at hl
    · rename_i hu
      rw [ite_eq_left hu] at h3
      exfalso
      have hle : ((r - t.1) &&& ~~~(W32 1) ||| W32 (sint.Z (W64 1 &&& W64 1))).toNat < 2 ^ 21 := by
        rw [BitVec.toNat_or]
        refine Nat.or_lt_two_pow ?_ (by decide)
        rw [BitVec.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_left (by word)
      generalize ((r - t.1) &&& ~~~(W32 1) ||| W32 (sint.Z (W64 1 &&& W64 1))) = x at hle hl
      word
    · rename_i hu
      rw [ite_eq_right hu] at h3
      rcases h3 with h3 | ⟨h3, h4⟩
      · exfalso; word
      · rcases h4 with h4 | h4
        · left; word
        · right; word
  · omega

theorem strings.toLower_byte (c : w8) (h : c.toNat < 128) :
    unicode.toLower (W32 (uint.Z c)) = W32 (uint.Z (asciiLower c)) ∧ (asciiLower c).toNat < 128 := by
  have hz : sint.Z (W32 (uint.Z c)) = c.toNat := by word
  unfold unicode.toLower asciiLower
  rw [hz, ite_eq_left (by omega)]
  by_cases h1 : 65 ≤ c.toNat ∧ c.toNat ≤ 90
  · rw [ite_eq_left (by omega), ite_eq_left h1]
    constructor <;> word
  · rw [ite_eq_right (by omega), ite_eq_right h1]
    exact ⟨rfl, h⟩

/-- `mapRunes` of a string that is not empty: its first rune, then the rest. -/
theorem strings.mapRunes_first (f : w32 → w32) (s : GoString) (h : 0 < s.length) :
    mapRunes f s = go.runeString (sint.Z (f (go.decodeRune s 0).1)) ++
      mapRunes f (s.drop (go.decodeRune s 0).2) := by
  have h1 := _root_.Perennial.strings.mapRunes_drop f s 0 (Nat.zero_le _)
  have hs := go.decodeRune_snd s 0 h
  rw [List.drop_zero] at h1
  rw [h1, go.runesFrom_cons s 0 h, List.flatMap_cons, _root_.Perennial.strings.mapRunes_drop f s _ hs.2]

theorem strings.mem_lowerAlts (p : GoString) (c : w8) :
    p ∈ strings.lowerAlts c ↔ p = [c] ∨ ((W8 97 ≤ c ∧ c ≤ W8 122) ∧ p = [c - W8 32]) ∨
      (c = W8 105 ∧ p = [W8 0xC4, W8 0xB0]) ∨ (c = W8 107 ∧ p = [W8 0xE2, W8 0x84, W8 0xAA]) := by
  have hm : ∀ (P : Prop) [Decidable P] (x : GoString), p ∈ (if P then [x] else []) ↔ P ∧ p = x := by
    intro P _ x; by_cases h : P <;> simp [h]
  unfold strings.lowerAlts
  rw [List.mem_cons, List.mem_append, List.mem_append, hm, hm, hm, or_assoc]

theorem strings.lowersTo_cons (s : GoString) (c : w8) (w : GoString) :
    strings.lowersTo s (c :: w) = true ↔
      ∃ p u, p ∈ strings.lowerAlts c ∧ s = p ++ u ∧ strings.lowersTo u w = true := by
  simp only [strings.lowersTo, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨p, hp, hpre, hr⟩
    rw [List.isPrefixOf_iff_prefix] at hpre
    obtain ⟨u, rfl⟩ := hpre
    rw [List.drop_left] at hr
    exact ⟨p, u, hp, rfl, hr⟩
  · rintro ⟨p, u, hp, rfl, hr⟩
    refine ⟨p, hp, ?_, by rw [List.drop_left]; exact hr⟩
    rw [List.isPrefixOf_iff_prefix]
    exact ⟨u, rfl⟩

theorem strings.decodeRune_dotI (t : GoString) :
    go.decodeRune (W8 0xC4 :: W8 0xB0 :: t) 0 = (W32 304, 2) := by
  unfold go.decodeRune go.decodeMulti
  simp only [List.drop_zero, List.getD_cons_zero, List.getD_cons_succ, List.length_cons]
  rw [ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_left ⟨⟨by omega, by decide, by decide⟩, by decide⟩]
  rfl

theorem strings.decodeRune_kelvin (t : GoString) :
    go.decodeRune (W8 0xE2 :: W8 0x84 :: W8 0xAA :: t) 0 = (W32 8490, 3) := by
  unfold go.decodeRune go.decodeMulti
  simp only [List.drop_zero, List.getD_cons_zero, List.getD_cons_succ, List.length_cons]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_left ⟨⟨by omega, by decide, by decide⟩, ⟨by omega, by decide, by decide⟩, by decide, by decide⟩]
  rfl

theorem strings.toLower_dotI : unicode.toLower (W32 304) = W32 105 := by decide +kernel
theorem strings.toLower_kelvin : unicode.toLower (W32 8490) = W32 107 := by decide +kernel

/-- **`strings.ToLower(s)` is the lower-case ASCII word `w` exactly when `s` lower-cases to it.** -/
theorem strings.mapRunes_lowersTo (s w : GoString) (hw : strings.lowerWord w) :
    mapRunes unicode.toLower s = w ↔ strings.lowersTo s w = true := by
  induction h' : s.length using Nat.strongRecOn generalizing s w with
  | _ n ih =>
  subst h'
  rcases s with _ | ⟨b, t⟩
  · have h0 : mapRunes unicode.toLower [] = [] := rfl
    rw [h0]
    rcases w with _ | ⟨c, w⟩
    · simp [strings.lowersTo]
    · constructor
      · intro h; cases h
      · intro h
        obtain ⟨p, u, hp, hs, -⟩ := (strings.lowersTo_cons _ _ _).1 h
        rw [strings.mem_lowerAlts] at hp
        rcases hp with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hs
  rw [strings.mapRunes_first _ _ (by simp)]
  by_cases hb : b.toNat < 128
  · rw [go.decodeRune_ascii (b :: t) 0 b rfl (by word)]
    obtain ⟨h1, h2⟩ := strings.toLower_byte b hb
    simp only [h1, Nat.zero_add, List.drop_succ_cons, List.drop_zero]
    rw [unicode.utf8.runeString_ascii _ (by word) (by word),
      show W8 (sint.Z (W32 (uint.Z (asciiLower b)))) = asciiLower b by word, List.singleton_append]
    rcases w with _ | ⟨c, w⟩
    · simp [strings.lowersTo]
    have hc := hw c List.mem_cons_self
    have hw' : strings.lowerWord w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have IH := ih t.length (by simp) t w hw' rfl
    rw [List.cons.injEq, IH, strings.lowersTo_cons]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨[b], t, ?_, rfl, h⟩
      rw [strings.mem_lowerAlts]
      unfold asciiLower
      by_cases hu : 65 ≤ b.toNat ∧ b.toNat ≤ 90
      · rw [ite_eq_left hu]
        right; left
        refine ⟨⟨by word, by word⟩, ?_⟩
        rw [show b + 32 - W8 32 = b by word]
      · rw [ite_eq_right hu]; left; rfl
    · rintro ⟨p, u, hp, hs, h⟩
      rw [strings.mem_lowerAlts] at hp
      rcases hp with rfl | ⟨hA, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hs
        refine ⟨?_, h⟩
        unfold asciiLower
        rw [ite_eq_right (by word)]
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hs
        refine ⟨?_, h⟩
        unfold asciiLower
        rw [ite_eq_left (by word)]
        word
      · obtain ⟨rfl, -⟩ := List.cons.inj hs; exact absurd hb (by decide)
      · obtain ⟨rfl, -⟩ := List.cons.inj hs; exact absurd hb (by decide)
  · have hlen : 0 < (b :: t).length := by simp
    have hr := go.decodeRune_nonascii (b :: t) 0 b rfl (by word)
    have hsnd := go.decodeRune_snd (b :: t) 0 hlen
    by_cases hl : sint.Z (unicode.toLower (go.decodeRune (b :: t) 0).1) < 128
    · -- the first rune is `U+0130` or `U+212A`
      have hrune := strings.toLower_lt _ hr hl
      have hne : ¬ ((go.decodeRune (b :: t) 0).1 = go.runeError ∧ (go.decodeRune (b :: t) 0).2 = 0 + 1) := by
        rintro ⟨he, -⟩
        rw [he] at hrune
        rcases hrune with h | h <;> exact absurd h (by decide)
      have hbytes := unicode.utf8.runeString_decodeRune (b :: t) 0 hlen hne
      rw [Nat.sub_zero, List.drop_zero] at hbytes
      have hs := (List.take_append_drop (go.decodeRune (b :: t) 0).2 (b :: t)).symm
      rw [← hbytes] at hs
      have hdl : ((b :: t).drop (go.decodeRune (b :: t) 0).2).length < (b :: t).length := by
        rw [List.length_drop]; omega
      generalize (b :: t).drop (go.decodeRune (b :: t) 0).2 = u at hs hdl ⊢
      rcases hrune with h | h <;> rw [h] at hs ⊢
      · rw [strings.toLower_dotI, show go.runeString (sint.Z (W32 105)) = [W8 105] by decide +kernel,
          List.singleton_append]
        rw [show go.runeString (sint.Z (W32 304)) = [W8 0xC4, W8 0xB0] by decide +kernel] at hs
        rw [hs]
        rcases w with _ | ⟨c, w⟩
        · simp [strings.lowersTo]
        have hc := hw c List.mem_cons_self
        have hw' : strings.lowerWord w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
        have IH := ih u.length hdl u w hw' rfl
        rw [List.cons.injEq, IH, strings.lowersTo_cons]
        constructor
        · rintro ⟨rfl, h⟩
          exact ⟨_, u, (strings.mem_lowerAlts _ _).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl, h⟩
        · rintro ⟨p, u', hp, hs', h⟩
          rw [strings.mem_lowerAlts] at hp
          rcases hp with rfl | ⟨hA, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl⟩
          · obtain ⟨h1, -⟩ := List.cons.inj hs'; rw [← h1] at hc; exact absurd hc.1 (by decide)
          · obtain ⟨h1, -⟩ := List.cons.inj hs'
            exfalso
            have : c - W8 32 < W8 128 := by word
            rw [← h1] at this; exact absurd this (by decide)
          · simp only [List.cons_append, List.nil_append, List.cons.injEq, _root_.true_and] at hs'
            subst hs'; exact ⟨rfl, h⟩
          · obtain ⟨h1, -⟩ := List.cons.inj hs'; exact absurd h1 (by decide)
      · rw [strings.toLower_kelvin, show go.runeString (sint.Z (W32 107)) = [W8 107] by decide +kernel,
          List.singleton_append]
        rw [show go.runeString (sint.Z (W32 8490)) = [W8 0xE2, W8 0x84, W8 0xAA] by decide +kernel] at hs
        rw [hs]
        rcases w with _ | ⟨c, w⟩
        · simp [strings.lowersTo]
        have hc := hw c List.mem_cons_self
        have hw' : strings.lowerWord w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
        have IH := ih u.length hdl u w hw' rfl
        rw [List.cons.injEq, IH, strings.lowersTo_cons]
        constructor
        · rintro ⟨rfl, h⟩
          exact ⟨_, u, (strings.mem_lowerAlts _ _).2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), rfl, h⟩
        · rintro ⟨p, u', hp, hs', h⟩
          rw [strings.mem_lowerAlts] at hp
          rcases hp with rfl | ⟨hA, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨h1, -⟩ := List.cons.inj hs'; rw [← h1] at hc; exact absurd hc.1 (by decide)
          · obtain ⟨h1, -⟩ := List.cons.inj hs'
            exfalso
            have : c - W8 32 < W8 128 := by word
            rw [← h1] at this; exact absurd this (by decide)
          · obtain ⟨h1, -⟩ := List.cons.inj hs'; exact absurd h1 (by decide)
          · simp only [List.cons_append, List.nil_append, List.cons.injEq, _root_.true_and] at hs'
            subst hs'; exact ⟨rfl, h⟩
    · -- its image is not ASCII, and `s` starts with no encoding `lowerAlts` lists
      constructor
      · intro h
        exfalso
        obtain ⟨x, rest, hx, hge⟩ := _root_.Perennial.strings.runeString_head
          (sint.Z (unicode.toLower (go.decodeRune (b :: t) 0).1)) (by omega)
        rw [hx, List.cons_append] at h
        have := (hw x (by rw [← h]; exact List.mem_cons_self)).1
        word
      · intro h
        exfalso
        rcases w with _ | ⟨c, w⟩
        · simp [strings.lowersTo] at h
        have hc := hw c List.mem_cons_self
        obtain ⟨p, u, hp, hs, -⟩ := (strings.lowersTo_cons _ _ _).1 h
        rw [strings.mem_lowerAlts] at hp
        rcases hp with rfl | ⟨hA, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · obtain ⟨rfl, -⟩ := List.cons.inj hs; word
        · obtain ⟨rfl, -⟩ := List.cons.inj hs; word
        · rw [hs] at hl
          simp only [List.cons_append, List.nil_append] at hl
          rw [strings.decodeRune_dotI, strings.toLower_dotI] at hl
          exact hl (by decide)
        · rw [hs] at hl
          simp only [List.cons_append, List.nil_append] at hl
          rw [strings.decodeRune_kelvin, strings.toLower_kelvin] at hl
          exact hl (by decide)

end EtcdGrove
end Perennial

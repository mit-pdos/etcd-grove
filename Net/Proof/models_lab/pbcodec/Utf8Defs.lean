/-
The vocabulary of `pbcodec`'s UTF-8 check (`ValidUTF8`, `ValidString`, `cont`; #37 S5, 2026-12-03,
pb37-h-cb): `utf8Valid bs`, what Go's `unicode/utf8.Valid` says of `bs` (no overlong encodings, no
surrogates U+D800..U+DFFF, nothing above U+10FFFF, nothing cut short), by structural recursion; the
facts the proof of the translated index loop reads it by (`utf8Valid_drop_*`: one step from byte `i`).
-/
module

public import Net.Proof.models_lab.pbcodec.Base

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

namespace models_lab.pbcodec

/-- A UTF-8 continuation byte (`cont`). -/
def utf8Cont (c : w8) : Bool := 0x80 ≤ c.toNat ∧ c.toNat ≤ 0xbf

/-- **Valid UTF-8** (`ValidUTF8`, Go's `unicode/utf8.Valid`). -/
def utf8Valid : List w8 → Bool
  | [] => true
  | c :: rest =>
    if c.toNat < 0x80 then utf8Valid rest
    else if c.toNat < 0xc2 ∨ c.toNat > 0xf4 then false
    else if c.toNat < 0xe0 then
      match rest with
      | c1 :: r => utf8Cont c1 && utf8Valid r
      | [] => false
    else
      let lo := if c.toNat = 0xe0 then 0xa0 else if c.toNat = 0xf0 then 0x90 else 0x80
      let hi := if c.toNat = 0xed then 0x9f else if c.toNat = 0xf4 then 0x8f else 0xbf
      match rest with
      | c1 :: r =>
        if c1.toNat < lo ∨ c1.toNat > hi then false
        else if c.toNat < 0xf0 then
          match r with
          | c2 :: r' => utf8Cont c2 && utf8Valid r'
          | [] => false
        else
          match r with
          | c2 :: c3 :: r' => utf8Cont c2 && utf8Cont c3 && utf8Valid r'
          | _ => false
      | [] => false

/-- The second byte's lower bound after a lead byte `c` of three or four bytes. -/
def utf8Lo (c : w8) : Nat := if c.toNat = 0xe0 then 0xa0 else if c.toNat = 0xf0 then 0x90 else 0x80

/-- The second byte's upper bound after a lead byte `c` of three or four bytes. -/
def utf8Hi (c : w8) : Nat := if c.toNat = 0xed then 0x9f else if c.toNat = 0xf4 then 0x8f else 0xbf

theorem drop_cons_get (bs : List w8) (i : Nat) (h : i < bs.length) :
    bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons h

theorem utf8Valid_drop_end (bs : List w8) (i : Nat) (h : bs.length ≤ i) :
    utf8Valid (bs.drop i) = true := by
  rw [List.drop_eq_nil_of_le h]; rfl

/-- An ASCII byte: the rest from the next. -/
theorem utf8Valid_drop_ascii (bs : List w8) (i : Nat) (h : i < bs.length) (hc : bs[i].toNat < 0x80) :
    utf8Valid (bs.drop i) = utf8Valid (bs.drop (i + 1)) := by
  rw [drop_cons_get bs i h, utf8Valid.eq_def]; simp only [hc, if_true]

/-- A byte that leads nothing. -/
theorem utf8Valid_drop_bad (bs : List w8) (i : Nat) (h : i < bs.length)
    (hc0 : ¬ bs[i].toNat < 0x80) (hc : bs[i].toNat < 0xc2 ∨ bs[i].toNat > 0xf4) :
    utf8Valid (bs.drop i) = false := by
  rw [drop_cons_get bs i h, utf8Valid.eq_def]; simp only [hc0, hc, if_true, if_false]

/-- A two-byte lead. -/
theorem utf8Valid_drop_two (bs : List w8) (i : Nat) (h : i < bs.length)
    (hc0 : ¬ bs[i].toNat < 0x80) (hc1 : ¬ (bs[i].toNat < 0xc2 ∨ bs[i].toNat > 0xf4))
    (hc2 : bs[i].toNat < 0xe0) :
    utf8Valid (bs.drop i) =
      if h1 : i + 1 < bs.length then utf8Cont bs[i + 1] && utf8Valid (bs.drop (i + 2)) else false := by
  rw [drop_cons_get bs i h]
  by_cases h1 : i + 1 < bs.length
  · rw [drop_cons_get bs (i + 1) h1, dif_pos h1, utf8Valid.eq_def]
    simp only [hc0, hc1, hc2, if_false, if_true]
  · rw [List.drop_eq_nil_of_le (show bs.length ≤ i + 1 by omega), dif_neg h1, utf8Valid.eq_def]
    simp only [hc0, hc1, hc2, if_false, if_true]

/-- A three-byte lead. -/
theorem utf8Valid_drop_three (bs : List w8) (i : Nat) (h : i < bs.length)
    (hc0 : ¬ bs[i].toNat < 0x80) (hc1 : ¬ (bs[i].toNat < 0xc2 ∨ bs[i].toNat > 0xf4))
    (hc2 : ¬ bs[i].toNat < 0xe0) (hc3 : bs[i].toNat < 0xf0) :
    utf8Valid (bs.drop i) =
      if h1 : i + 1 < bs.length then
        if bs[i + 1].toNat < utf8Lo bs[i] ∨ bs[i + 1].toNat > utf8Hi bs[i] then false
        else if h2 : i + 2 < bs.length then utf8Cont bs[i + 2] && utf8Valid (bs.drop (i + 3))
        else false
      else false := by
  rw [drop_cons_get bs i h]
  by_cases h1 : i + 1 < bs.length
  · rw [drop_cons_get bs (i + 1) h1, dif_pos h1]
    by_cases h2 : i + 2 < bs.length
    · rw [drop_cons_get bs (i + 2) h2, dif_pos h2, utf8Valid.eq_def]
      simp only [hc0, hc1, hc2, hc3, if_false, if_true, utf8Lo, utf8Hi, show i + 2 + 1 = i + 3 from rfl]
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    · rw [List.drop_eq_nil_of_le (show bs.length ≤ i + 2 by omega), dif_neg h2, utf8Valid.eq_def]
      simp only [hc0, hc1, hc2, hc3, if_false, if_true, utf8Lo, utf8Hi]
      split <;> rfl
  · rw [List.drop_eq_nil_of_le (show bs.length ≤ i + 1 by omega), dif_neg h1, utf8Valid.eq_def]
    simp only [hc0, hc1, hc2, if_false, if_true]

/-- A four-byte lead. -/
theorem utf8Valid_drop_four (bs : List w8) (i : Nat) (h : i < bs.length)
    (hc0 : ¬ bs[i].toNat < 0x80) (hc1 : ¬ (bs[i].toNat < 0xc2 ∨ bs[i].toNat > 0xf4))
    (hc2 : ¬ bs[i].toNat < 0xe0) (hc3 : ¬ bs[i].toNat < 0xf0) :
    utf8Valid (bs.drop i) =
      if h1 : i + 1 < bs.length then
        if bs[i + 1].toNat < utf8Lo bs[i] ∨ bs[i + 1].toNat > utf8Hi bs[i] then false
        else if h3 : i + 3 < bs.length then
          utf8Cont bs[i + 2] && utf8Cont bs[i + 3] && utf8Valid (bs.drop (i + 4))
        else false
      else false := by
  rw [drop_cons_get bs i h]
  by_cases h1 : i + 1 < bs.length
  · rw [drop_cons_get bs (i + 1) h1, dif_pos h1]
    by_cases h3 : i + 3 < bs.length
    · rw [drop_cons_get bs (i + 2) (by omega), drop_cons_get bs (i + 3) h3, dif_pos h3, utf8Valid.eq_def]
      simp only [hc0, hc1, hc2, hc3, if_false, if_true, utf8Lo, utf8Hi, Bool.and_assoc]
    · by_cases h2 : i + 2 < bs.length
      · rw [drop_cons_get bs (i + 2) h2, List.drop_eq_nil_of_le (show bs.length ≤ i + 3 by omega),
          dif_neg h3, utf8Valid.eq_def]
        simp only [hc0, hc1, hc2, hc3, if_false, if_true, utf8Lo, utf8Hi]
        split <;> rfl
      · rw [List.drop_eq_nil_of_le (show bs.length ≤ i + 2 by omega), dif_neg h3, utf8Valid.eq_def]
        simp only [hc0, hc1, hc2, hc3, if_false, if_true, utf8Lo, utf8Hi]
        split <;> rfl
  · rw [List.drop_eq_nil_of_le (show bs.length ≤ i + 1 by omega), dif_neg h1, utf8Valid.eq_def]
    simp only [hc0, hc1, hc2, if_false, if_true]

end models_lab.pbcodec
end Perennial

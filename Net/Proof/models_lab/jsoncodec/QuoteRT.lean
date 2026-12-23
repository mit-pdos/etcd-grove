/-
**The string decoder inverts the string encoder** (member-rt, 2026-12-04, R1 of `notes/recover-proof.md`,
"Next session"): `unqFrom` of `jsonQuote s` (what `json.Marshal` writes for `s`, `Quote.lean`) is
`quoteDec s 0`, and `unqEnd` stops at its closing quote (`unq_jsonQuote`); `quoteDec s 0 = s` when `s` is
valid UTF-8 (`quoteDec_utf8`: elsewhere each byte starting no valid sequence comes back as U+FFFD,
which is what `json.Marshal` wrote). The scanner's string loop takes `jsonQuote s` whole, for every `s`
(`strL_quoteFrom`). Pure.
-/
module

public import Net.Proof.models_lab.jsoncodec.Unquote
public import Net.Proof.models_lab.jsoncodec.Scan.Lits
public import Proof.unicode.utf8.Valid

@[expose] public section

namespace Perennial
namespace models_lab.jsoncodec

/-! ## Index shifts: the decoder's step reads only from its index on -/

theorem getD_shift (pre bs : List w8) (k : Nat) (d : w8) :
    (pre ++ bs).getD (pre.length + k) d = bs.getD k d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem drop_shift (pre bs : List w8) (k : Nat) : (pre ++ bs).drop (pre.length + k) = bs.drop k := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    rw [List.length_cons, show pre.length + 1 + k = (pre.length + k) + 1 by omega, List.cons_append,
      List.drop_succ_cons, ih]

theorem hex4V_shift (pre bs : List w8) (k : Nat) :
    hex4V (pre ++ bs) (pre.length + k) = hex4V bs k := by
  unfold hex4V
  simp only [List.length_append, Nat.add_assoc, getD_shift, Nat.add_le_add_iff_left]

theorem hex4Ok_shift (pre bs : List w8) (k : Nat) :
    hex4Ok (pre ++ bs) (pre.length + k) = hex4Ok bs k := by
  unfold hex4Ok
  simp only [List.length_append, Nat.add_assoc, getD_shift, Nat.add_le_add_iff_left]

theorem surPair_shift (pre bs : List w8) (k : Nat) :
    surPair (pre ++ bs) (pre.length + k) = surPair bs k := by
  unfold surPair
  simp only [List.length_append, Nat.add_assoc, getD_shift, hex4V_shift, hex4Ok_shift,
    Nat.add_lt_add_iff_left]

theorem seqLenAt_shift (pre bs : List w8) (k : Nat) :
    seqLenAt (pre ++ bs) (pre.length + k) = seqLenAt bs k := by
  unfold seqLenAt
  simp only [Nat.add_assoc, getD_shift]

theorem escU_shift (pre bs : List w8) (k : Nat) :
    escU (pre ++ bs) (pre.length + k) = ((escU bs k).1, pre.length + (escU bs k).2) := by
  unfold escU
  simp only [Nat.add_assoc, hex4V_shift, hex4Ok_shift, surPair_shift]
  by_cases h1 : hex4Ok bs (k + 2) = false
  · simp [h1]
  by_cases h2 : uint.Z (hex4V bs (k + 2)) < uint.Z (W64 55296) ∨
      uint.Z (W64 57343) < uint.Z (hex4V bs (k + 2))
  · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
  rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
  by_cases h3 : surPair bs k = true
  · rw [if_pos h3, if_pos h3]
  · rw [if_neg h3, if_neg h3]

theorem escF_shift (pre bs : List w8) (k : Nat) :
    escF (pre ++ bs) (pre.length + k) = ((escF bs k).1, pre.length + (escF bs k).2) := by
  unfold escF
  simp only [List.length_append, Nat.add_assoc, Nat.add_le_add_iff_left, getD_shift]
  by_cases h : bs.length ≤ k + 1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    cases escSimple (bs.getD (k + 1) (W8 0)) with
    | some c => rfl
    | none =>
      dsimp only
      by_cases h2 : bs.getD (k + 1) (W8 0) = W8 117
      · rw [if_pos h2, if_pos h2]; exact escU_shift pre bs k
      · rw [if_neg h2, if_neg h2]

theorem stepF_shift (pre bs : List w8) (k : Nat) :
    stepF (pre ++ bs) (pre.length + k) = ((stepF bs k).1, pre.length + (stepF bs k).2) := by
  unfold stepF
  simp only [getD_shift, seqLenAt_shift]
  by_cases h1 : bs.getD k (W8 0) = W8 92
  · rw [if_pos h1, if_pos h1]; exact escF_shift pre bs k
  rw [if_neg h1, if_neg h1]
  by_cases h2 : (bs.getD k (W8 0)).toNat < 0x80
  · rw [if_pos h2, if_pos h2]; simp [Nat.add_assoc]
  rw [if_neg h2, if_neg h2]
  by_cases h3 : seqLenAt bs k = 1
  · rw [if_pos h3, if_pos h3]; simp [Nat.add_assoc]
  · rw [if_neg h3, if_neg h3, drop_shift, Nat.add_assoc]

theorem stepF_shift0 (pre bs : List w8) :
    stepF (pre ++ bs) pre.length = ((stepF bs 0).1, pre.length + (stepF bs 0).2) := by
  simpa using stepF_shift pre bs 0

theorem unq_piece (pre p X d : List w8)
    (hst : stepF (p ++ X) 0 = (d, p.length)) (hp : p ≠ []) (hq : p.getD 0 (W8 0) ≠ W8 34) :
    unqFrom (pre ++ (p ++ X)) pre.length = d ++ unqFrom ((pre ++ p) ++ X) (pre ++ p).length ∧
    unqEnd (pre ++ (p ++ X)) pre.length = unqEnd ((pre ++ p) ++ X) (pre ++ p).length := by
  obtain ⟨a, p', rfl⟩ : ∃ a p', p = a :: p' := by
    cases p with
    | nil => exact absurd rfl hp
    | cons a p' => exact ⟨a, p', rfl⟩
  have hlt : pre.length < (pre ++ (a :: p' ++ X)).length := by simp
  have hq' : (pre ++ (a :: p' ++ X)).getD pre.length (W8 0) ≠ W8 34 := by
    have := getD_shift pre (a :: p' ++ X) 0 (W8 0)
    simp only [Nat.add_zero] at this
    rw [this]; simpa using hq
  rw [unqFrom_step _ _ hlt hq', unqEnd_step _ _ hlt hq', stepF_shift0, hst]
  simp [List.append_assoc]

/-! ## The pieces `quoteFrom` writes -/

theorem hexDigit_ok : ∀ n, n < 16 → JsonScan.isHexB (hexDigit n) = true ∧ hexW (hexDigit n) = W64 (n : Int) := by
  decide +kernel

theorem stepF_esc2 (e d : w8) (he : escSimple e = some d) (X : List w8) :
    stepF (W8 92 :: e :: X) 0 = ([d], 2) := by
  unfold stepF escF
  have g0 : (W8 92 :: e :: X).getD 0 (W8 0) = W8 92 := rfl
  have g1 : (W8 92 :: e :: X).getD (0 + 1) (W8 0) = e := rfl
  rw [g0, if_pos rfl, if_neg (by simp), g1, he]

/-- The arithmetic of `\u00XX` (`XX` the hexadecimal digits of an ASCII byte). -/
theorem u00_arith : ∀ n, n < 128 →
    hexW (W8 48) * W64 4096 + hexW (W8 48) * W64 256 + W64 ((n / 16 : Nat) : Int) * W64 16 +
      W64 ((n % 16 : Nat) : Int) = W64 (n : Int) ∧
    uint.Z (W64 (n : Int)) < uint.Z (W64 55296) ∧ uint.Z (W64 (n : Int)) < uint.Z (W64 0x80) ∧
    W8 (uint.Z (W64 (n : Int))) = BitVec.ofNat 8 n := by
  decide +kernel

theorem ofNat8_toNat (c : w8) : BitVec.ofNat 8 c.toNat = c := by
  apply BitVec.eq_of_toNat_eq; simp

theorem stepF_u00 (c : w8) (hc : c.toNat < 0x80) (X : List w8) :
    stepF ([W8 92, W8 117, W8 48, W8 48, hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)] ++ X) 0 =
      ([c], 6) := by
  obtain ⟨ha1, ha2⟩ := hexDigit_ok (c.toNat / 16) (by omega)
  obtain ⟨hb1, hb2⟩ := hexDigit_ok (c.toNat % 16) (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := u00_arith c.toNat hc
  rw [ofNat8_toNat] at e4
  have hs : escSimple (W8 117) = none := by decide
  have h48 : JsonScan.isHexB (W8 48) = true := by decide
  have hok : hex4Ok ([W8 92, W8 117, W8 48, W8 48, hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)] ++ X)
      (0 + 2) = true := by
    show (decide (0 + 2 + 4 ≤ X.length + 6) && JsonScan.isHexB (W8 48) && JsonScan.isHexB (W8 48) &&
      JsonScan.isHexB (hexDigit (c.toNat / 16)) && JsonScan.isHexB (hexDigit (c.toNat % 16))) = true
    rw [ha1, hb1, h48, decide_eq_true (by omega)]; rfl
  have hv : hex4V ([W8 92, W8 117, W8 48, W8 48, hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)] ++ X)
      (0 + 2) = W64 (c.toNat : Int) := by
    show (if 0 + 2 + 4 ≤ X.length + 6 then hexW (W8 48) * W64 4096 + hexW (W8 48) * W64 256 +
      hexW (hexDigit (c.toNat / 16)) * W64 16 + hexW (hexDigit (c.toNat % 16)) else W64 0) = _
    rw [if_pos (by omega), ha2, hb2]; exact e1
  have g0 : ([W8 92, W8 117, W8 48, W8 48, hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)] ++ X).getD 0
      (W8 0) = W8 92 := rfl
  have g1 : ([W8 92, W8 117, W8 48, W8 48, hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)] ++ X).getD (0 + 1)
      (W8 0) = W8 117 := rfl
  unfold stepF escF escU encR
  rw [g0, if_pos rfl, if_neg (by simp), g1, hs]
  dsimp only
  rw [if_pos rfl, hok, if_neg (by decide), hv, if_pos (Or.inl e2), if_pos e3, e4]

/-- **`appendEscapedASCII`'s bytes for an ASCII byte decode back to it.** -/
theorem stepF_escASCII (c : w8) (hc : c.toNat < 0x80) (X : List w8) :
    stepF (escASCII c ++ X) 0 = ([c], (escASCII c).length) := by
  unfold escASCII
  by_cases h1 : c = W8 34 ∨ c = W8 92
  · rw [if_pos h1]
    have he : escSimple c = some c := by
      unfold escSimple; rw [if_pos (by rcases h1 with h | h <;> simp [h])]
    exact stepF_esc2 c c he X
  rw [if_neg h1]
  by_cases h2 : c = W8 8
  · rw [if_pos h2]; subst h2; exact stepF_esc2 (W8 98) (W8 8) (by decide) X
  rw [if_neg h2]
  by_cases h3 : c = W8 12
  · rw [if_pos h3]; subst h3; exact stepF_esc2 (W8 102) (W8 12) (by decide) X
  rw [if_neg h3]
  by_cases h4 : c = W8 10
  · rw [if_pos h4]; subst h4; exact stepF_esc2 (W8 110) (W8 10) (by decide) X
  rw [if_neg h4]
  by_cases h5 : c = W8 13
  · rw [if_pos h5]; subst h5; exact stepF_esc2 (W8 114) (W8 13) (by decide) X
  rw [if_neg h5]
  by_cases h6 : c = W8 9
  · rw [if_pos h6]; subst h6; exact stepF_esc2 (W8 116) (W8 9) (by decide) X
  rw [if_neg h6]
  by_cases h7 : c.toNat < 0x20 ∨ htmlB c = true
  · rw [if_pos h7]; exact stepF_u00 c hc X
  · rw [if_neg h7]
    have hp : plainB c := ⟨fun e => h1 (Or.inl e), fun e => h1 (Or.inr e), hc⟩
    exact stepF_plain (c :: X) 0 hp

theorem escASCII_ne_n : ∀ n, n < 128 → (escASCII (BitVec.ofNat 8 n) ≠ [] ∧
    (escASCII (BitVec.ofNat 8 n)).getD 0 (W8 0) ≠ W8 34) := by
  decide +kernel

theorem escASCII_ne (c : w8) (hc : c.toNat < 0x80) :
    escASCII c ≠ [] ∧ (escASCII c).getD 0 (W8 0) ≠ W8 34 := by
  have := escASCII_ne_n c.toNat hc
  rwa [ofNat8_toNat] at this

/-! ## Raw multi-byte sequences -/

theorem seqLenB_congr (c c1 c2 c3 c2' c3' : w8) :
    (seqLenB c c1 c2 c3 = 2 → seqLenB c c1 c2' c3' = 2) ∧
    (seqLenB c c1 c2 c3 = 3 → seqLenB c c1 c2 c3' = 3) := by
  constructor <;> intro h <;> unfold seqLenB at h ⊢ <;> (repeat' split at h) <;> (repeat' split) <;> omega

theorem seqLenB_cont (c c1 c2 c3 : w8) :
    (2 ≤ seqLenB c c1 c2 c3 → 128 ≤ c1.toNat) ∧ (3 ≤ seqLenB c c1 c2 c3 → 128 ≤ c2.toNat) ∧
      (4 ≤ seqLenB c c1 c2 c3 → 128 ≤ c3.toNat) := by
  have hl := loB_ge c
  have h128 : uint.Z (W8 128) = 128 := rfl
  unfold seqLenB
  rw [h128]
  simp only [uint.Z] at hl ⊢
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> (repeat' split at h) <;> omega

theorem getD_take_drop (s : List w8) (i k m : Nat) (X : List w8) (hm : m < k) (hk : i + k ≤ s.length) :
    ((s.drop i).take k ++ X).getD m (W8 0) = s.getD (i + m) (W8 0) := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hm, List.getElem?_drop]

theorem take_drop_length (s : List w8) (i k : Nat) (hk : i + k ≤ s.length) :
    ((s.drop i).take k).length = k := by
  simp; omega

/-- A raw valid sequence of `quoteFrom`'s (`seqLenAt s i = k ≥ 2`) decodes as itself. -/
theorem stepF_raw (s : List w8) (i : Nat) (X : List w8) (hi : i < s.length)
    (hc : ¬ (s.getD i (W8 0)).toNat < 0x80) (hk : seqLenAt s i ≠ 1) :
    stepF ((s.drop i).take (seqLenAt s i) ++ X) 0 =
      ((s.drop i).take (seqLenAt s i), seqLenAt s i) := by
  have hle := seqLenAt_le s i hi
  have hpos := seqLenAt_pos s i
  have hK : seqLenAt s i = seqLenB (s.getD i (W8 0)) (s.getD (i + 1) (W8 0)) (s.getD (i + 2) (W8 0))
      (s.getD (i + 3) (W8 0)) := rfl
  have h4 := seqLenB_le4 (s.getD i (W8 0)) (s.getD (i + 1) (W8 0)) (s.getD (i + 2) (W8 0))
    (s.getD (i + 3) (W8 0))
  have g : ∀ m, m < seqLenAt s i → ((s.drop i).take (seqLenAt s i) ++ X).getD m (W8 0) =
      s.getD (i + m) (W8 0) := fun m hm => getD_take_drop s i _ m X hm hle
  have g0 := g 0 (by omega)
  simp only [Nat.add_zero] at g0
  have hsl : seqLenAt ((s.drop i).take (seqLenAt s i) ++ X) 0 = seqLenAt s i := by
    show seqLenB (((s.drop i).take (seqLenAt s i) ++ X).getD 0 (W8 0))
      (((s.drop i).take (seqLenAt s i) ++ X).getD (0 + 1) (W8 0))
      (((s.drop i).take (seqLenAt s i) ++ X).getD (0 + 2) (W8 0))
      (((s.drop i).take (seqLenAt s i) ++ X).getD (0 + 3) (W8 0)) = seqLenAt s i
    simp only [Nat.zero_add]
    rw [g0, g 1 (by omega)]
    rcases (by omega : seqLenAt s i = 2 ∨ seqLenAt s i = 3 ∨ seqLenAt s i = 4) with h | h | h
    · rw [h]; rw [hK] at h; exact (seqLenB_congr _ _ _ _ _ _).1 h
    · rw [g 2 (by omega), h]; rw [hK] at h; exact (seqLenB_congr _ _ _ _ (W8 0) _).2 h
    · rw [g 2 (by omega), g 3 (by omega), h]; rw [hK] at h; exact h
  have hn92 : ¬ s.getD i (W8 0) = W8 92 := by
    intro e; rw [e] at hc; exact hc (by decide)
  have hlen := take_drop_length s i _ hle
  unfold stepF
  rw [g0, hsl, if_neg hn92, if_neg hc, if_neg hk, List.drop_zero, Nat.zero_add,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- `U+FFFD` written raw decodes as itself. -/
theorem stepF_fffd (X : List w8) : stepF (go!"\uFFFD" ++ X) 0 = (fffd, 3) := by
  have g0 : (go!"\uFFFD" ++ X).getD 0 (W8 0) = 239#8 := rfl
  have g1 : (go!"\uFFFD" ++ X).getD (0 + 1) (W8 0) = 191#8 := rfl
  have g2 : (go!"\uFFFD" ++ X).getD (0 + 2) (W8 0) = 189#8 := rfl
  have hs : seqLenAt (go!"\uFFFD" ++ X) 0 = 3 := by
    unfold seqLenAt; rw [g0, g1, g2]; unfold seqLenB; simp +decide [loB, hiB]
  unfold stepF
  rw [g0, if_neg (by decide), if_neg (by decide), hs, if_neg (by decide)]
  rfl

theorem stepF_u2028 (X : List w8) : stepF (go!"\\u2028" ++ X) 0 = ([W8 0xe2, W8 0x80, W8 0xa8], 6) := by
  have hok : hex4Ok (go!"\\u2028" ++ X) (0 + 2) = true := by
    show (decide (0 + 2 + 4 ≤ X.length + 6) && JsonScan.isHexB 50#8 && JsonScan.isHexB 48#8 &&
      JsonScan.isHexB 50#8 && JsonScan.isHexB 56#8) = true
    rw [decide_eq_true (by omega)]; rfl
  have hv : hex4V (go!"\\u2028" ++ X) (0 + 2) = W64 0x2028 := by
    show (if 0 + 2 + 4 ≤ X.length + 6 then hexW 50#8 * W64 4096 + hexW 48#8 * W64 256 +
      hexW 50#8 * W64 16 + hexW 56#8 else W64 0) = _
    rw [if_pos (by omega)]; decide
  have hs : escSimple 117#8 = none := by decide
  unfold stepF escF
  rw [show (go!"\\u2028" ++ X).getD 0 (W8 0) = 92#8 from rfl, if_pos (by decide), if_neg (by simp)]
  show (match escSimple 117#8 with
    | some c => ([c], 0 + 2)
    | none => if (117#8 : w8) = W8 117 then escU (go!"\\u2028" ++ X) 0 else ([W8 92], 0 + 1)) = _
  rw [hs]
  dsimp only
  rw [if_pos (by decide)]
  unfold escU
  rw [hok, if_neg (by decide), hv, if_pos (Or.inl (by decide))]
  unfold encR
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  decide

theorem stepF_u2029 (X : List w8) : stepF (go!"\\u2029" ++ X) 0 = ([W8 0xe2, W8 0x80, W8 0xa9], 6) := by
  have hok : hex4Ok (go!"\\u2029" ++ X) (0 + 2) = true := by
    show (decide (0 + 2 + 4 ≤ X.length + 6) && JsonScan.isHexB 50#8 && JsonScan.isHexB 48#8 &&
      JsonScan.isHexB 50#8 && JsonScan.isHexB 57#8) = true
    rw [decide_eq_true (by omega)]; rfl
  have hv : hex4V (go!"\\u2029" ++ X) (0 + 2) = W64 0x2029 := by
    show (if 0 + 2 + 4 ≤ X.length + 6 then hexW 50#8 * W64 4096 + hexW 48#8 * W64 256 +
      hexW 50#8 * W64 16 + hexW 57#8 else W64 0) = _
    rw [if_pos (by omega)]; decide
  have hs : escSimple 117#8 = none := by decide
  unfold stepF escF
  rw [show (go!"\\u2029" ++ X).getD 0 (W8 0) = 92#8 from rfl, if_pos (by decide), if_neg (by simp)]
  show (match escSimple 117#8 with
    | some c => ([c], 0 + 2)
    | none => if (117#8 : w8) = W8 117 then escU (go!"\\u2029" ++ X) 0 else ([W8 92], 0 + 1)) = _
  rw [hs]
  dsimp only
  rw [if_pos (by decide)]
  unfold escU
  rw [hok, if_neg (by decide), hv, if_pos (Or.inl (by decide))]
  unfold encR
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  decide

/-! ## The decoder over `quoteFrom` -/

/-- **What the decoder gives back for `quoteFrom s i`**: each ASCII byte, each valid multi-byte sequence,
and U+FFFD for each byte starting no valid sequence (as `quoteFrom` wrote it). -/
def quoteDec (s : List w8) (i : Nat) : List w8 :=
  if _h : i < s.length then
    if (s.getD i (W8 0)).toNat < 0x80 then s.getD i (W8 0) :: quoteDec s (i + 1)
    else (if seqLenAt s i = 1 then fffd else (s.drop i).take (seqLenAt s i)) ++
      quoteDec s (i + seqLenAt s i)
  else []
termination_by s.length - i
decreasing_by
  · omega
  · have := seqLenAt_pos s i; omega

theorem take3 (s : List w8) (i : Nat) (h : i + 3 ≤ s.length) :
    (s.drop i).take 3 = [s.getD i (W8 0), s.getD (i + 1) (W8 0), s.getD (i + 2) (W8 0)] := by
  apply List.ext_getElem?
  intro m
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | rfl | hm
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < s.length by omega)]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i + 1 < s.length by omega)]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i + 2 < s.length by omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- **The decoder reads `quoteFrom s i`, then its closing quote**: it returns `quoteDec s i` and stops at
the quote. -/
theorem unq_quoteFrom (s : List w8) : ∀ (i : Nat) (pre rest : List w8),
    unqFrom (pre ++ (quoteFrom s i ++ 34#8 :: rest)) pre.length = quoteDec s i ∧
    unqEnd (pre ++ (quoteFrom s i ++ 34#8 :: rest)) pre.length = pre.length + (quoteFrom s i).length := by
  intro i
  induction hk : s.length - i using Nat.strongRecOn generalizing i with
  | ind n ih =>
  intro pre rest
  by_cases hi : i < s.length
  · by_cases hc : (s.getD i (W8 0)).toNat < 0x80
    · rw [quoteFrom_ascii s i hi hc]
      rw [quoteDec]; simp only [hi, hc, ↓reduceDIte, ↓reduceIte]
      obtain ⟨hne, hq⟩ := escASCII_ne (s.getD i (W8 0)) hc
      have hp := unq_piece pre (escASCII (s.getD i (W8 0))) (quoteFrom s (i + 1) ++ 34#8 :: rest)
        [s.getD i (W8 0)] (stepF_escASCII _ hc _) hne hq
      obtain ⟨ih1, ih2⟩ := ih (s.length - (i + 1)) (by omega) (i + 1) rfl
        (pre ++ escASCII (s.getD i (W8 0))) rest
      simp only [List.append_assoc] at hp ⊢
      rw [hp.1, hp.2]
      simp only [List.append_assoc] at ih1 ih2
      rw [ih1, ih2]
      simp only [List.singleton_append, List.length_append, true_and]
      omega
    · rw [quoteFrom_nonascii s i hi hc]
      rw [quoteDec]; simp only [hi, hc, ↓reduceDIte, ↓reduceIte]
      have hle := seqLenAt_le s i hi
      have hpos := seqLenAt_pos s i
      obtain ⟨ih1, ih2⟩ := ih (s.length - (i + seqLenAt s i)) (by omega) (i + seqLenAt s i) rfl
        (pre ++ nonASCIIPiece s i (seqLenAt s i)) rest
      have key : ∀ (d : List w8), stepF (nonASCIIPiece s i (seqLenAt s i) ++
            (quoteFrom s (i + seqLenAt s i) ++ 34#8 :: rest)) 0 =
            (d, (nonASCIIPiece s i (seqLenAt s i)).length) →
          nonASCIIPiece s i (seqLenAt s i) ≠ [] →
          (nonASCIIPiece s i (seqLenAt s i)).getD 0 (W8 0) ≠ W8 34 →
          d = (if seqLenAt s i = 1 then fffd else (s.drop i).take (seqLenAt s i)) →
          unqFrom (pre ++ (nonASCIIPiece s i (seqLenAt s i) ++ quoteFrom s (i + seqLenAt s i) ++
              34#8 :: rest)) pre.length =
            (if seqLenAt s i = 1 then fffd else (s.drop i).take (seqLenAt s i)) ++
              quoteDec s (i + seqLenAt s i) ∧
          unqEnd (pre ++ (nonASCIIPiece s i (seqLenAt s i) ++ quoteFrom s (i + seqLenAt s i) ++
              34#8 :: rest)) pre.length =
            pre.length + (nonASCIIPiece s i (seqLenAt s i) ++ quoteFrom s (i + seqLenAt s i)).length := by
        intro d hst hne hq hd
        have hp := unq_piece pre _ _ d hst hne hq
        simp only [List.append_assoc] at hp ⊢
        rw [hp.1, hp.2]
        simp only [List.append_assoc] at ih1 ih2
        rw [ih1, ih2, hd]
        simp only [List.length_append, true_and]
        omega
      by_cases h1 : seqLenAt s i = 1
      · have hn : nonASCIIPiece s i (seqLenAt s i) = go!"�" := by
          unfold nonASCIIPiece; rw [if_pos h1]
        apply key fffd
        · rw [hn, stepF_fffd]; rfl
        · rw [hn]; simp
        · rw [hn]; decide
        · rw [if_pos h1]
      · have h3 : seqLenAt s i = 3 → (s.drop i).take (seqLenAt s i) =
            [s.getD i (W8 0), s.getD (i + 1) (W8 0), s.getD (i + 2) (W8 0)] := by
          intro e; rw [e]; exact take3 s i (by omega)
        by_cases h2 : seqLenAt s i = 3 ∧ s.getD i (W8 0) = W8 0xe2 ∧ s.getD (i + 1) (W8 0) = W8 0x80 ∧
            s.getD (i + 2) (W8 0) = W8 0xa8
        · have hn : nonASCIIPiece s i (seqLenAt s i) = go!"\\u2028" := by
            unfold nonASCIIPiece; rw [if_neg h1, if_pos h2]
          apply key [W8 0xe2, W8 0x80, W8 0xa8]
          · rw [hn, stepF_u2028]; rfl
          · rw [hn]; simp
          · rw [hn]; decide
          · rw [if_neg h1, h3 h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
        · by_cases h2' : seqLenAt s i = 3 ∧ s.getD i (W8 0) = W8 0xe2 ∧
              s.getD (i + 1) (W8 0) = W8 0x80 ∧ s.getD (i + 2) (W8 0) = W8 0xa9
          · have hn : nonASCIIPiece s i (seqLenAt s i) = go!"\\u2029" := by
              unfold nonASCIIPiece; rw [if_neg h1, if_neg h2, if_pos h2']
            apply key [W8 0xe2, W8 0x80, W8 0xa9]
            · rw [hn, stepF_u2029]; rfl
            · rw [hn]; simp
            · rw [hn]; decide
            · rw [if_neg h1, h3 h2'.1, h2'.2.1, h2'.2.2.1, h2'.2.2.2]
          · have hn : nonASCIIPiece s i (seqLenAt s i) = (s.drop i).take (seqLenAt s i) := by
              unfold nonASCIIPiece; rw [if_neg h1, if_neg h2, if_neg h2']
            have hlen := take_drop_length s i _ hle
            apply key ((s.drop i).take (seqLenAt s i))
            · rw [hn, stepF_raw s i _ hi hc h1, hlen]
            · rw [hn]; intro e; rw [e] at hlen; simp at hlen; omega
            · rw [hn]
              have := getD_take_drop s i (seqLenAt s i) 0 [] (by omega) hle
              simp only [List.append_nil, Nat.add_zero] at this
              rw [this]; intro e; rw [e] at hc; exact hc (by decide)
            · rw [if_neg h1]
  · rw [quoteFrom_end s i (by omega), quoteDec]
    simp only [hi, ↓reduceDIte, List.nil_append, Nat.add_zero, List.length_nil]
    have hs : ¬ (pre.length < (pre ++ 34#8 :: rest).length ∧
        (pre ++ 34#8 :: rest).getD pre.length (W8 0) ≠ W8 34) := by
      have := getD_shift pre (34#8 :: rest) 0 (W8 0)
      simp only [Nat.add_zero] at this
      rw [this]; simp
    exact ⟨unqFrom_stop _ _ hs, unqEnd_stop _ _ hs⟩

/-- **`unqFrom` of `jsonQuote s` is `quoteDec s 0`, and `unqEnd` its closing quote.** -/
theorem unq_jsonQuote (s pre rest : List w8) :
    unqFrom (pre ++ jsonQuote s ++ rest) (pre.length + 1) = quoteDec s 0 ∧
    unqEnd (pre ++ jsonQuote s ++ rest) (pre.length + 1) = pre.length + (jsonQuote s).length - 1 := by
  have e : pre ++ jsonQuote s ++ rest = (pre ++ [W8 34]) ++ (quoteFrom s 0 ++ 34#8 :: rest) := by
    unfold jsonQuote; simp
  have hl : (pre ++ [W8 34]).length = pre.length + 1 := by simp
  obtain ⟨h1, h2⟩ := unq_quoteFrom s 0 (pre ++ [W8 34]) rest
  rw [hl] at h1 h2
  rw [e, h1, h2]
  refine ⟨rfl, ?_⟩
  unfold jsonQuote; simp; omega

/-! ## Valid UTF-8 comes back unchanged -/

/-- The lead-byte table (`utf8Lead`) against `seqLenB`'s comparisons, byte by byte. -/
def utf8LeadOkB (n : Nat) : Bool :=
  match EtcdGrove.utf8Lead n with
  | some (k, lo, hi) => decide (194 ≤ n ∧ n ≤ 244 ∧ lo = (loB (BitVec.ofNat 8 n)).toNat ∧
      hi = (hiB (BitVec.ofNat 8 n)).toNat ∧ (k = 1 ↔ n < 224) ∧ (k = 2 ↔ 224 ≤ n ∧ n < 240) ∧
      (k = 3 ↔ 240 ≤ n))
  | none => true

theorem utf8Lead_tab : ∀ n, n < 256 → 128 ≤ n → utf8LeadOkB n = true := by
  decide +kernel

theorem seqLenB_eqK (c c1 c2 c3 : w8) (h1 : 194 ≤ c.toNat) (h1' : c.toNat ≤ 244)
    (h3 : (loB c).toNat ≤ c1.toNat) (h4 : c1.toNat ≤ (hiB c).toNat) :
    (c.toNat < 224 → seqLenB c c1 c2 c3 = 2) ∧
    (224 ≤ c.toNat → c.toNat < 240 → 128 ≤ c2.toNat → c2.toNat ≤ 191 → seqLenB c c1 c2 c3 = 3) ∧
    (240 ≤ c.toNat → 128 ≤ c2.toNat → c2.toNat ≤ 191 → 128 ≤ c3.toNat → c3.toNat ≤ 191 →
      seqLenB c c1 c2 c3 = 4) := by
  have e194 : uint.Z (W8 194) = 194 := rfl
  have e244 : uint.Z (W8 244) = 244 := rfl
  have e224 : uint.Z (W8 224) = 224 := rfl
  have e240 : uint.Z (W8 240) = 240 := rfl
  have e128 : uint.Z (W8 128) = 128 := rfl
  have e191 : uint.Z (W8 191) = 191 := rfl
  unfold seqLenB
  rw [e194, e244, e224, e240, e128, e191]
  simp only [uint.Z]
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> (repeat' split) <;> omega

theorem ofNat_toNat8 (c : w8) : BitVec.ofNat 8 c.toNat = c := by
  apply BitVec.eq_of_toNat_eq; simp

open EtcdGrove in
/-- A valid sequence starting with a byte `≥ 0x80`: `seqLenB` gives its length (at least 2), and the
rest after it is valid. -/
theorem utf8_seq (c : w8) (r : List w8) (hc : ¬ c.toNat < 0x80) (h : utf8ValidB (c :: r) = true) :
    2 ≤ seqLenB c (r.getD 0 (W8 0)) (r.getD 1 (W8 0)) (r.getD 2 (W8 0)) ∧
    utf8ValidB (r.drop (seqLenB c (r.getD 0 (W8 0)) (r.getD 1 (W8 0)) (r.getD 2 (W8 0)) - 1)) = true := by
  have hlt : c.toNat < 256 := c.isLt
  have tab := utf8Lead_tab c.toNat hlt (by omega)
  unfold utf8LeadOkB at tab
  unfold utf8ValidB at h
  rw [if_neg hc] at h
  cases hL : utf8Lead c.toNat with
  | none => rw [hL] at h; simp at h
  | some t =>
    obtain ⟨k, lo, hi⟩ := t
    rw [hL] at tab h
    rw [decide_eq_true_eq, ofNat8_toNat] at tab
    obtain ⟨t1, t2, tlo, thi, tk1, tk2, tk3⟩ := tab
    subst tlo thi
    rcases (by omega : c.toNat < 224 ∨ (224 ≤ c.toNat ∧ c.toNat < 240) ∨ 240 ≤ c.toNat) with hr | hr | hr
    · have : k = 1 := tk1.2 hr
      subst this
      rcases r with _ | ⟨c1, r'⟩
      · simp at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨a1, a2⟩, a3⟩ := h
        have hk := (seqLenB_eqK c c1 (r'.getD 0 (W8 0)) (r'.getD 1 (W8 0)) t1 t2 a1 a2).1 hr
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [hk]
        simpa using a3
    · have : k = 2 := tk2.2 hr
      subst this
      rcases r with _ | ⟨c1, _ | ⟨c2, r'⟩⟩
      · simp at h
      · simp at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, a3⟩ := h
        have hk := (seqLenB_eqK c c1 c2 (r'.getD 0 (W8 0)) t1 t2 a1 a2).2.1 hr.1 hr.2 b1 b2
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [hk]
        simpa using a3
    · have : k = 3 := tk3.2 hr
      subst this
      rcases r with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, r'⟩⟩⟩
      · simp at h
      · simp at h
      · simp at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨a1, a2⟩, b1, b2⟩, d1, d2⟩, a3⟩ := h
        have hk := (seqLenB_eqK c c1 c2 c3 t1 t2 a1 a2).2.2 hr b1 b2 d1 d2
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [hk]
        simpa using a3

open EtcdGrove in
/-- **Valid UTF-8 comes back unchanged.** -/
theorem quoteDec_utf8 (s : List w8) : ∀ i, utf8ValidB (s.drop i) = true → quoteDec s i = s.drop i := by
  intro i
  induction hk : s.length - i using Nat.strongRecOn generalizing i with
  | ind n ih =>
  intro hv
  by_cases hi : i < s.length
  · have hd : s.drop i = s.getD i (W8 0) :: s.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [quoteDec]; simp only [hi, ↓reduceDIte]
    by_cases hc : (s.getD i (W8 0)).toNat < 0x80
    · rw [if_pos hc, hd]
      rw [hd] at hv; unfold utf8ValidB at hv; rw [if_pos hc] at hv
      rw [ih _ (by omega) (i + 1) rfl hv]
    · rw [if_neg hc]
      rw [hd] at hv
      obtain ⟨h2, hv'⟩ := utf8_seq _ _ hc hv
      have hsl : seqLenAt s i = seqLenB (s.getD i (W8 0)) ((s.drop (i + 1)).getD 0 (W8 0))
          ((s.drop (i + 1)).getD 1 (W8 0)) ((s.drop (i + 1)).getD 2 (W8 0)) := by
        unfold seqLenAt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [← hsl] at h2 hv'
      have hle := seqLenAt_le s i hi
      rw [if_neg (by omega)]
      have hdd : (s.drop (i + 1)).drop (seqLenAt s i - 1) = s.drop (i + seqLenAt s i) := by
        rw [List.drop_drop, show i + 1 + (seqLenAt s i - 1) = i + seqLenAt s i by omega]
      rw [hdd] at hv'
      rw [ih _ (by omega) (i + seqLenAt s i) rfl hv']
      have hdd2 : s.drop (i + seqLenAt s i) = (s.drop i).drop (seqLenAt s i) := by
        rw [List.drop_drop]
      rw [hdd2, List.take_append_drop]
  · rw [quoteDec]; simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_nil_of_le (by omega)]

theorem quoteDec_utf8_0 (s : List w8) (h : EtcdGrove.utf8Valid s) : quoteDec s 0 = s := by
  have h' : EtcdGrove.utf8ValidB (s.drop 0) = true := by rw [List.drop_zero]; exact h
  have := quoteDec_utf8 s 0 h'
  rwa [List.drop_zero] at this

/-! ## The scanner's string loop over `quoteFrom` -/

theorem strL_byte (c : w8) (X : List w8) (j : Nat) (h1 : c ≠ 34#8) (h2 : ¬ c < 32#8) (h3 : c ≠ 92#8) :
    JsonScan.strL (c :: X) j = JsonScan.strL X (j + 1) := by
  rw [JsonScan.strL.eq_def]; simp [h1, h2, h3]

theorem strL_esc2 (e : w8) (he : JsonScan.escB e = true) (hu : e ≠ 117#8) (X : List w8) (j : Nat) :
    JsonScan.strL (92#8 :: e :: X) j = JsonScan.strL X (j + 2) := by
  rw [JsonScan.strL.eq_def]; simp [he, hu]

theorem strL_u (a b c d : w8) (ha : JsonScan.isHexB a = true) (hb : JsonScan.isHexB b = true)
    (hc : JsonScan.isHexB c = true) (hd : JsonScan.isHexB d = true) (X : List w8) (j : Nat) :
    JsonScan.strL (92#8 :: 117#8 :: a :: b :: c :: d :: X) j = JsonScan.strL X (j + 6) := by
  rw [JsonScan.strL.eq_def]; simp [ha, hb, hc, hd]

theorem strL_hi (c : w8) (hc : 128 ≤ c.toNat) (X : List w8) (j : Nat) :
    JsonScan.strL (c :: X) j = JsonScan.strL X (j + 1) := by
  apply strL_byte
  · intro e; rw [e] at hc; exact absurd hc (by decide)
  · rw [BitVec.lt_def]; simp; omega
  · intro e; rw [e] at hc; exact absurd hc (by decide)

theorem strL_hiList (p : List w8) (hp : ∀ c ∈ p, 128 ≤ c.toNat) (X : List w8) (j : Nat) :
    JsonScan.strL (p ++ X) j = JsonScan.strL X (j + p.length) := by
  induction p generalizing j with
  | nil => simp
  | cons c p ih =>
    rw [List.cons_append, strL_hi c (hp c (by simp)), ih (fun x hx => hp x (by simp [hx])),
      List.length_cons, Nat.add_assoc, Nat.add_comm 1 p.length]

theorem strL_escASCII (c : w8) (hc : c.toNat < 0x80) (X : List w8) (j : Nat) :
    JsonScan.strL (escASCII c ++ X) j = JsonScan.strL X (j + (escASCII c).length) := by
  unfold escASCII
  by_cases h1 : c = W8 34 ∨ c = W8 92
  · rw [if_pos h1]; rcases h1 with rfl | rfl <;>
      exact (strL_esc2 _ (by decide) (by decide) X j).trans (by rfl)
  rw [if_neg h1]
  by_cases h2 : c = W8 8
  · rw [if_pos h2]; subst h2; exact (strL_esc2 98#8 (by decide) (by decide) X j).trans (by rfl)
  rw [if_neg h2]
  by_cases h3 : c = W8 12
  · rw [if_pos h3]; subst h3; exact (strL_esc2 102#8 (by decide) (by decide) X j).trans (by rfl)
  rw [if_neg h3]
  by_cases h4 : c = W8 10
  · rw [if_pos h4]; subst h4; exact (strL_esc2 110#8 (by decide) (by decide) X j).trans (by rfl)
  rw [if_neg h4]
  by_cases h5 : c = W8 13
  · rw [if_pos h5]; subst h5; exact (strL_esc2 114#8 (by decide) (by decide) X j).trans (by rfl)
  rw [if_neg h5]
  by_cases h6 : c = W8 9
  · rw [if_pos h6]; subst h6; exact (strL_esc2 116#8 (by decide) (by decide) X j).trans (by rfl)
  rw [if_neg h6]
  by_cases h7 : c.toNat < 0x20 ∨ htmlB c = true
  · rw [if_pos h7]
    obtain ⟨ha1, -⟩ := hexDigit_ok (c.toNat / 16) (by omega)
    obtain ⟨hb1, -⟩ := hexDigit_ok (c.toNat % 16) (by omega)
    exact (strL_u 48#8 48#8 _ _ (by decide) (by decide) ha1 hb1 X j).trans (by rfl)
  · rw [if_neg h7]
    have e34 : (W8 34 : w8) = 34#8 := by decide
    have e92 : (W8 92 : w8) = 92#8 := by decide
    rw [List.singleton_append, strL_byte]
    · rfl
    · intro e; exact h1 (Or.inl (e.trans e34.symm))
    · rw [BitVec.lt_def]; simp; omega
    · intro e; exact h1 (Or.inr (e.trans e92.symm))

theorem take_drop_hi (s : List w8) (i : Nat) (hi : i < s.length)
    (hc : ¬ (s.getD i (W8 0)).toNat < 0x80) :
    ∀ c ∈ (s.drop i).take (seqLenAt s i), 128 ≤ c.toNat := by
  intro c hcm
  have hle := seqLenAt_le s i hi
  have hK : seqLenAt s i = seqLenB (s.getD i (W8 0)) (s.getD (i + 1) (W8 0)) (s.getD (i + 2) (W8 0))
      (s.getD (i + 3) (W8 0)) := rfl
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hcm
  have hm' : m < seqLenAt s i := by simp at hm; omega
  have hg := getD_take_drop s i (seqLenAt s i) m [] hm' hle
  rw [List.append_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some] at hg
  rw [hg]
  have hcont := seqLenB_cont (s.getD i (W8 0)) (s.getD (i + 1) (W8 0)) (s.getD (i + 2) (W8 0))
    (s.getD (i + 3) (W8 0))
  have h4 := seqLenB_le4 (s.getD i (W8 0)) (s.getD (i + 1) (W8 0)) (s.getD (i + 2) (W8 0))
    (s.getD (i + 3) (W8 0))
  rw [hK] at hm'
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  · rw [Nat.add_zero]; omega
  · exact hcont.1 (by omega)
  · exact hcont.2.1 (by omega)
  · exact hcont.2.2 (by omega)

/-- **The scanner's string loop reads `quoteFrom s i` through**, for every `s`. -/
theorem strL_quoteFrom (s : List w8) : ∀ (i : Nat) (X : List w8) (j : Nat),
    JsonScan.strL (quoteFrom s i ++ X) j = JsonScan.strL X (j + (quoteFrom s i).length) := by
  intro i
  induction hk : s.length - i using Nat.strongRecOn generalizing i with
  | ind n ih =>
  intro X j
  by_cases hi : i < s.length
  · by_cases hc : (s.getD i (W8 0)).toNat < 0x80
    · rw [quoteFrom_ascii s i hi hc, List.append_assoc, strL_escASCII _ hc,
        ih _ (by omega) (i + 1) rfl, List.length_append, Nat.add_assoc]
    · have hpos := seqLenAt_pos s i
      rw [quoteFrom_nonascii s i hi hc, List.append_assoc]
      have hpiece : JsonScan.strL (nonASCIIPiece s i (seqLenAt s i) ++
          (quoteFrom s (i + seqLenAt s i) ++ X)) j =
          JsonScan.strL (quoteFrom s (i + seqLenAt s i) ++ X)
            (j + (nonASCIIPiece s i (seqLenAt s i)).length) := by
        unfold nonASCIIPiece
        by_cases h1 : seqLenAt s i = 1
        · rw [if_pos h1]; exact strL_hiList _ (by decide) _ _
        rw [if_neg h1]
        by_cases h2 : seqLenAt s i = 3 ∧ s.getD i (W8 0) = W8 0xe2 ∧ s.getD (i + 1) (W8 0) = W8 0x80 ∧
            s.getD (i + 2) (W8 0) = W8 0xa8
        · rw [if_pos h2]; exact strL_u 50#8 48#8 50#8 56#8 (by decide) (by decide) (by decide) (by decide) _ j
        rw [if_neg h2]
        by_cases h3 : seqLenAt s i = 3 ∧ s.getD i (W8 0) = W8 0xe2 ∧ s.getD (i + 1) (W8 0) = W8 0x80 ∧
            s.getD (i + 2) (W8 0) = W8 0xa9
        · rw [if_pos h3]; exact strL_u 50#8 48#8 50#8 57#8 (by decide) (by decide) (by decide) (by decide) _ j
        rw [if_neg h3]
        exact strL_hiList _ (take_drop_hi s i hi hc) _ _
      rw [hpiece, ih _ (by omega) (i + seqLenAt s i) rfl, List.length_append, Nat.add_assoc]
  · rw [quoteFrom_end s i (by omega)]; simp

theorem strL_jsonQuote (s rest : List w8) (j : Nat) :
    JsonScan.strL (quoteFrom s 0 ++ 34#8 :: rest) j = (0, j + (quoteFrom s 0).length + 1) := by
  rw [strL_quoteFrom, JsonScan.strL_q_cons]

end models_lab.jsoncodec
end Perennial

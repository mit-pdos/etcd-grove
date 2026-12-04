/-
What `jsoncodec`'s string decoder returns, as Lean functions of the input bytes: `unqFrom bs j`, the
decoded contents of the string whose contents start at `bs[j]` (what `Str`/`unquote` return), and
`unqEnd bs j`, the index of its closing quote (or `bs.length` if there is none). Mirrors of the Go
code (`models/jsoncodec/jsoncodec.go`: `unquote`, `unqStep`, `unqEsc`, `hex4`, `hexVal`,
`appendRune`, `seqLenBytes`), stated over the same comparisons, so that the specs over them say
which bytes are returned for every input; the claim that these are real encoding/json's bytes
(Go 1.27.3: escapes, surrogate pairs, U+FFFD for an unpaired surrogate and for each byte of invalid
UTF-8) is the Go code's, tested there (`TestStrDecode`), not these definitions'. Pure.
-/
module

public import Net.Proof.models_lab.jsoncodec.Quote

@[expose] public section

namespace Perennial

namespace models_lab.jsoncodec

/-- `hexVal(c)`: the value of the hexadecimal digit `c` (`0` if it is not one). -/
def hexN (c : w8) : Nat :=
  if JsonScan.isDig c then c.toNat - 48
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then c.toNat - 97 + 10
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then c.toNat - 65 + 10
  else 0

theorem hexN_lt (c : w8) : hexN c < 16 := by
  unfold hexN JsonScan.isDig
  have := c.isLt
  repeat' split
  all_goals (try simp_all) <;> (try bv_omega) <;> omega

/-- `hex4(b, k)`'s value: the four hexadecimal digits at `bs[k:k+4]` (`0` if they are not in `bs`). -/
def hex4N (bs : List w8) (k : Nat) : Nat :=
  if k + 4 ≤ bs.length then
    hexN (bs.getD k (W8 0)) * 4096 + hexN (bs.getD (k + 1) (W8 0)) * 256 +
      hexN (bs.getD (k + 2) (W8 0)) * 16 + hexN (bs.getD (k + 3) (W8 0))
  else 0

/-- `hex4(b, k)`'s flag: four hexadecimal digits at `bs[k:k+4]`, in `bs`. -/
def hex4Ok (bs : List w8) (k : Nat) : Bool :=
  decide (k + 4 ≤ bs.length) && JsonScan.isHexB (bs.getD k (W8 0)) &&
    JsonScan.isHexB (bs.getD (k + 1) (W8 0)) && JsonScan.isHexB (bs.getD (k + 2) (W8 0)) &&
    JsonScan.isHexB (bs.getD (k + 3) (W8 0))

theorem hex4N_lt (bs : List w8) (k : Nat) : hex4N bs k < 65536 := by
  unfold hex4N
  have h0 := hexN_lt (bs.getD k (W8 0))
  have h1 := hexN_lt (bs.getD (k + 1) (W8 0))
  have h2 := hexN_lt (bs.getD (k + 2) (W8 0))
  have h3 := hexN_lt (bs.getD (k + 3) (W8 0))
  split <;> omega

theorem hex4Ok_le (bs : List w8) (k : Nat) (h : hex4Ok bs k = true) : k + 4 ≤ bs.length := by
  unfold hex4Ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

/-- `appendRune(out, r)`'s bytes, over the same operations as the Go code (`utf8.AppendRune` of a
code point below `0x110000` that is not a surrogate). -/
def encR (r : w64) : List w8 :=
  if uint.Z r < uint.Z (W64 0x80) then [W8 (uint.Z r)]
  else if uint.Z r < uint.Z (W64 0x800) then
    [W8 (uint.Z (W64 0xc0 ||| (r >>> W64 6))), W8 (uint.Z (W64 0x80 ||| (r &&& W64 0x3f)))]
  else if uint.Z r < uint.Z (W64 0x10000) then
    [W8 (uint.Z (W64 0xe0 ||| (r >>> W64 12))),
      W8 (uint.Z (W64 0x80 ||| ((r >>> W64 6) &&& W64 0x3f))),
      W8 (uint.Z (W64 0x80 ||| (r &&& W64 0x3f)))]
  else
    [W8 (uint.Z (W64 0xf0 ||| (r >>> W64 18))),
      W8 (uint.Z (W64 0x80 ||| ((r >>> W64 12) &&& W64 0x3f))),
      W8 (uint.Z (W64 0x80 ||| ((r >>> W64 6) &&& W64 0x3f))),
      W8 (uint.Z (W64 0x80 ||| (r &&& W64 0x3f)))]

/-- U+FFFD's UTF-8 (`EF BF BD`). -/
def fffd : List w8 := [W8 0xef, W8 0xbf, W8 0xbd]

/-- The code point of the surrogate pair `v1`, `v2` (`0x10000 + (v1-0xd800)<<10 + (v2-0xdc00)`). -/
def pairCP (v1 v2 : Nat) : Nat := 0x10000 + (v1 - 0xd800) * 1024 + (v2 - 0xdc00)

/-- The byte a one-character escape `\e` stands for (`\" \\ \/ \b \f \n \r \t`), or none. -/
def escSimple (e : w8) : Option w8 :=
  if e = W8 34 ∨ e = W8 92 ∨ e = W8 47 then some e
  else if e = W8 98 then some (W8 8)
  else if e = W8 102 then some (W8 12)
  else if e = W8 110 then some (W8 10)
  else if e = W8 114 then some (W8 13)
  else if e = W8 116 then some (W8 9)
  else none

/-- A high surrogate escape at `bs[j]` followed by `\u` and a low surrogate. -/
def surPair (bs : List w8) (j : Nat) : Bool :=
  decide (hex4N bs (j + 2) ≤ 0xdbff) && decide (j + 7 < bs.length) &&
    decide (bs.getD (j + 6) (W8 0) = W8 92) && decide (bs.getD (j + 7) (W8 0) = W8 117) &&
    hex4Ok bs (j + 8) && decide (0xdc00 ≤ hex4N bs (j + 8)) && decide (hex4N bs (j + 8) ≤ 0xdfff)

theorem surPair_ok (bs : List w8) (j : Nat) (h : surPair bs j = true) : hex4Ok bs (j + 8) = true := by
  unfold surPair at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

/-- `unqEsc` at a `\u` escape at `bs[j]`: the bytes it appends and the index after it. -/
def escU (bs : List w8) (j : Nat) : List w8 × Nat :=
  if hex4Ok bs (j + 2) = false then ([W8 92], j + 1)
  else if hex4N bs (j + 2) < 0xd800 ∨ 0xdfff < hex4N bs (j + 2) then
    (encR (W64 (hex4N bs (j + 2) : Int)), j + 6)
  else if surPair bs j = true then
    (encR (W64 (pairCP (hex4N bs (j + 2)) (hex4N bs (j + 8)) : Int)), j + 12)
  else (fffd, j + 6)

/-- `unqEsc(out, b, j)` at a backslash `bs[j]`: the bytes it appends and the index after the
escape sequence. -/
def escF (bs : List w8) (j : Nat) : List w8 × Nat :=
  if bs.length ≤ j + 1 then ([W8 92], j + 1)
  else match escSimple (bs.getD (j + 1) (W8 0)) with
    | some c => ([c], j + 2)
    | none => if bs.getD (j + 1) (W8 0) = W8 117 then escU bs j else ([W8 92], j + 1)

/-- `unqStep(out, b, j)`: the bytes it appends for the piece at `bs[j]` and the index after it. -/
def stepF (bs : List w8) (j : Nat) : List w8 × Nat :=
  if bs.getD j (W8 0) = W8 92 then escF bs j
  else if (bs.getD j (W8 0)).toNat < 0x80 then ([bs.getD j (W8 0)], j + 1)
  else if seqLenAt bs j = 1 then (fffd, j + 1)
  else ((bs.drop j).take (seqLenAt bs j), j + seqLenAt bs j)

theorem escU_bd (bs : List w8) (j : Nat) :
    j < (escU bs j).2 ∧ (j < bs.length → (escU bs j).2 ≤ bs.length) := by
  unfold escU
  by_cases c1 : hex4Ok bs (j + 2) = false
  · rw [if_pos c1]; dsimp only; omega
  rw [if_neg c1]
  have h6 := hex4Ok_le bs (j + 2) (by simpa using c1)
  by_cases c2 : hex4N bs (j + 2) < 0xd800 ∨ 0xdfff < hex4N bs (j + 2)
  · rw [if_pos c2]; dsimp only; omega
  rw [if_neg c2]
  by_cases c3 : surPair bs j = true
  · rw [if_pos c3]; dsimp only
    have := hex4Ok_le bs (j + 8) (surPair_ok bs j c3); omega
  · rw [if_neg c3]; dsimp only; omega

theorem escF_bd (bs : List w8) (j : Nat) :
    j < (escF bs j).2 ∧ (j < bs.length → (escF bs j).2 ≤ bs.length) := by
  unfold escF
  by_cases c1 : bs.length ≤ j + 1
  · rw [if_pos c1]; dsimp only; omega
  rw [if_neg c1]
  generalize escSimple (bs.getD (j + 1) (W8 0)) = o
  rcases o with _ | c
  · dsimp only
    by_cases c2 : bs.getD (j + 1) (W8 0) = W8 117
    · rw [if_pos c2]; exact escU_bd bs j
    · rw [if_neg c2]; dsimp only; omega
  · dsimp only; omega

theorem stepF_bd (bs : List w8) (j : Nat) :
    j < (stepF bs j).2 ∧ (j < bs.length → (stepF bs j).2 ≤ bs.length) := by
  unfold stepF
  have := seqLenAt_pos bs j
  by_cases c1 : bs.getD j (W8 0) = W8 92
  · rw [if_pos c1]; exact escF_bd bs j
  rw [if_neg c1]
  by_cases c2 : (bs.getD j (W8 0)).toNat < 0x80
  · rw [if_pos c2]; dsimp only; omega
  rw [if_neg c2]
  by_cases c3 : seqLenAt bs j = 1
  · rw [if_pos c3]; dsimp only; omega
  · rw [if_neg c3]; dsimp only
    exact ⟨by omega, fun h => seqLenAt_le bs j h⟩

theorem stepF_gt (bs : List w8) (j : Nat) : j < (stepF bs j).2 := (stepF_bd bs j).1

theorem stepF_le (bs : List w8) (j : Nat) (h : j < bs.length) : (stepF bs j).2 ≤ bs.length :=
  (stepF_bd bs j).2 h

/-- **The decoded contents of the string whose contents start at `bs[j]`**, up to its closing quote
(or the end of `bs`): what `unquote` (and `Str`) return. -/
def unqFrom (bs : List w8) (j : Nat) : List w8 :=
  if _h : j < bs.length ∧ bs.getD j (W8 0) ≠ W8 34 then
    (stepF bs j).1 ++ unqFrom bs (stepF bs j).2
  else []
termination_by bs.length - j
decreasing_by have := stepF_gt bs j; omega

/-- The index of the closing quote of the string whose contents start at `bs[j]` (or
`bs.length`), as the decoder reaches it. -/
def unqEnd (bs : List w8) (j : Nat) : Nat :=
  if _h : j < bs.length ∧ bs.getD j (W8 0) ≠ W8 34 then unqEnd bs (stepF bs j).2
  else j
termination_by bs.length - j
decreasing_by have := stepF_gt bs j; omega

theorem unqFrom_step (bs : List w8) (j : Nat) (h : j < bs.length) (hq : bs.getD j (W8 0) ≠ W8 34) :
    unqFrom bs j = (stepF bs j).1 ++ unqFrom bs (stepF bs j).2 := by
  rw [unqFrom]; simp only [h, hq, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]

theorem unqEnd_step (bs : List w8) (j : Nat) (h : j < bs.length) (hq : bs.getD j (W8 0) ≠ W8 34) :
    unqEnd bs j = unqEnd bs (stepF bs j).2 := by
  rw [unqEnd]; simp only [h, hq, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]

theorem unqFrom_stop (bs : List w8) (j : Nat) (h : ¬ (j < bs.length ∧ bs.getD j (W8 0) ≠ W8 34)) :
    unqFrom bs j = [] := by
  rw [unqFrom]; simp only [h, ↓reduceDIte]

theorem unqEnd_stop (bs : List w8) (j : Nat) (h : ¬ (j < bs.length ∧ bs.getD j (W8 0) ≠ W8 34)) :
    unqEnd bs j = j := by
  rw [unqEnd]; simp only [h, ↓reduceDIte]

/-- A plain byte (not a quote, not a backslash, ASCII) decodes as itself. -/
def plainB (c : w8) : Prop := c ≠ W8 34 ∧ c ≠ W8 92 ∧ c.toNat < 0x80

theorem stepF_plain (bs : List w8) (j : Nat) (h : plainB (bs.getD j (W8 0))) :
    stepF bs j = ([bs.getD j (W8 0)], j + 1) := by
  unfold stepF
  rw [if_neg h.2.1, if_pos h.2.2]

/-- The bytes from `a` to `j` plain, and `bs[j]` the closing quote or `j` the end: `unqFrom` is
those bytes, `unqEnd` is `j`. -/
theorem unq_plain (bs : List w8) (a j : Nat) (haj : a ≤ j) (hj : j ≤ bs.length)
    (hp : ∀ k, a ≤ k → k < j → plainB (bs.getD k (W8 0)))
    (hend : j = bs.length ∨ bs.getD j (W8 0) = W8 34) :
    unqFrom bs a = (bs.drop a).take (j - a) ∧ unqEnd bs a = j := by
  induction h : j - a generalizing a with
  | zero =>
    have hj' : a = j := by omega
    subst hj'
    have hs : ¬ (a < bs.length ∧ bs.getD a (W8 0) ≠ W8 34) := by
      rcases hend with h | h
      · omega
      · exact fun ⟨_, h2⟩ => h2 h
    rw [unqFrom_stop bs a hs, unqEnd_stop bs a hs]
    simp
  | succ n ih =>
    have hpa := hp a (Nat.le_refl a) (by omega)
    have hlt : a < bs.length := by omega
    rw [unqFrom_step bs a hlt hpa.1, unqEnd_step bs a hlt hpa.1, stepF_plain bs a hpa]
    obtain ⟨ih1, ih2⟩ := ih (a + 1) (by omega) (fun k hk1 hk2 => hp k (by omega) hk2) (by omega)
    refine ⟨?_, ih2⟩
    rw [ih1, List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt]
    simp

/-- A plain string's contents `s` (the `okB` bytes the encoders write) followed by its closing
quote at `bs[a]`: `unqFrom` is `s`, `unqEnd` is the quote's index. -/
theorem unq_okB (bs : List w8) (a : Nat) (s rest : List w8) (hs : ∀ c ∈ s, JsonScan.okB c)
    (hb : bs.drop a = s ++ 34#8 :: rest) :
    unqFrom bs a = s ∧ unqEnd bs a = a + s.length := by
  have hlen : a + s.length + 1 ≤ bs.length := by
    have := congrArg List.length hb; simp at this; omega
  have hget : ∀ k < s.length, bs.getD (a + k) (W8 0) = s.getD k (W8 0) := by
    intro k hk
    have := congrArg (fun l => l.getD k (W8 0)) hb
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at this ⊢
    rw [this, List.getElem?_append_left hk]
  have hq : bs.getD (a + s.length) (W8 0) = W8 34 := by
    have := congrArg (fun l => l.getD s.length (W8 0)) hb
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at this ⊢
    rw [this]; simp
  obtain ⟨h1, h2⟩ := unq_plain bs a (a + s.length) (by omega) (by omega) (fun k hk1 hk2 => by
      have e := hget (k - a) (by omega)
      rw [show a + (k - a) = k by omega] at e
      rw [e]
      have hm : s.getD (k - a) (W8 0) ∈ s := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp
      have hok := hs _ hm
      refine ⟨hok.2.2.1, hok.2.2.2, ?_⟩
      have := hok.2.1; omega) (Or.inr hq)
  refine ⟨?_, h2⟩
  rw [h1, hb, show a + s.length - a = s.length by omega]
  simp

end models_lab.jsoncodec
end Perennial

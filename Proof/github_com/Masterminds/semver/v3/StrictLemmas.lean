/-
**Pure lemmas for `semver.StrictNewVersion`'s proof** (2026-12-22): Go's cuts (`strings.SplitN`,
`strings.Contains`, `strings.Split`), its character check (`containsOnly`: `strings.IndexFunc` with
`strings.ContainsRune`) and `strconv.ParseUint`, in the terms of the model `semver.parseStrict`
(`splitOn`, `takeWhile`, `isNumB`, `isIdentB`, `numP`); and `parseStrict_cut`, what `parseStrict` is once
the string is cut at its first two dots. Lean-first.
-/
module

public import Proof.github_com.Masterminds.semver.v3.ParseStrict
public import Proof.github_com.Masterminds.semver.v3.ParseLemmas
public import Perennial.Proof.strings.SplitNDefs
public import Perennial.Proof.strings.IndexFuncDefs
public import Perennial.Proof.internal.strconv.ParseUintBasics

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace semver

/-! ### Cutting at a byte -/

/-- `s` up to its first `c`. -/
abbrev upTo (c : w8) (s : List w8) : List w8 := s.takeWhile (· ≠ c)

/-- `s` after its first `c`. -/
abbrev after (c : w8) (s : List w8) : List w8 := s.drop ((upTo c s).length + 1)

theorem upTo_noSep {c : w8} {s : List w8} (h : c ∉ s) : upTo c s = s := by
  have := takeWhile_append_all (p := fun x => decide (x ≠ c)) (l := s) [] (fun x hx => by
    simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact h hx)
  rw [List.append_nil, List.takeWhile_nil, List.append_nil] at this
  exact this

theorem upTo_append_sep {c : w8} {a : List w8} (r : List w8) (h : c ∉ a) :
    upTo c (a ++ c :: r) = a := by
  have := takeWhile_append_all (p := fun x => decide (x ≠ c)) (l := a) (c :: r) (fun x hx => by
    simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact h hx)
  rw [List.takeWhile_cons, ite_eq_right (by simp), List.append_nil] at this
  exact this

theorem upTo_length_le (c : w8) (s : List w8) : (upTo c s).length ≤ s.length :=
  (List.takeWhile_sublist _).length_le

theorem not_mem_upTo (c : w8) (s : List w8) : c ∉ upTo c s := by
  intro h
  have := List.all_eq_true.1 (List.all_takeWhile (p := fun x => decide (x ≠ c)) (l := s)) c h
  simp at this

/-- A string with a `c` is cut at its first one. -/
theorem cut_at {c : w8} {s : List w8} (h : c ∈ s) : s = upTo c s ++ c :: after c s := by
  induction s with
  | nil => cases h
  | cons a s ih =>
    by_cases ha : a = c
    · subst ha; simp [upTo, after]
    · have hs : c ∈ s := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      have e : upTo c (a :: s) = a :: upTo c s := by simp [upTo, ha]
      have e2 : after c (a :: s) = after c s := by
        unfold after; rw [e]; simp only [List.length_cons, List.drop_succ_cons]
      rw [e, e2, List.cons_append, ← ih hs]

theorem upTo_length_lt {c : w8} {s : List w8} : (upTo c s).length < s.length ↔ c ∈ s := by
  constructor
  · intro h
    refine Classical.byContradiction fun hc => ?_
    rw [upTo_noSep hc] at h; omega
  · intro h
    have := congrArg List.length (cut_at h)
    simp only [List.length_append, List.length_cons] at this
    omega

/-- A cut at a first `c` is unique. -/
theorem cut_unique {c : w8} {a b r t : List w8} (ha : c ∉ a) (hb : c ∉ b)
    (h : a ++ c :: r = b ++ c :: t) : a = b ∧ r = t := by
  have h1 := congrArg (upTo c) h
  rw [upTo_append_sep r ha, upTo_append_sep t hb] at h1
  subst h1
  exact ⟨rfl, by simpa using List.append_cancel_left h⟩

/-! ### `strings.Split`, `strings.SplitN` and `strings.Contains` on one byte -/

theorem singleton_infix {c : w8} {s : List w8} : [c] <:+: s ↔ c ∈ s := by
  constructor
  · intro h; exact h.subset (List.mem_singleton_self c)
  · intro h; exact ⟨upTo c s, after c s, by simpa using (cut_at h).symm⟩

theorem split_noSep {c : w8} {s : List w8} (h : c ∉ s) : strings.split s [c] = [s] := by
  refine strings.split_not_found s [c] fun j hj => h ?_
  rw [internal.bytealg.singleton_prefix_drop] at hj
  exact List.mem_of_getElem? hj

theorem split_append_sep {c : w8} {a : List w8} (r : List w8) (h : c ∉ a) :
    strings.split (a ++ c :: r) [c] = a :: strings.split r [c] := by
  rw [strings.split_found (a ++ c :: r) [c] (by simp) a.length (by simp) (fun j hj hp => by
    rw [internal.bytealg.singleton_prefix_drop, List.getElem?_append_left hj] at hp
    exact h (List.mem_of_getElem? hp))]
  rw [List.take_left, List.length_singleton, drop_len_succ]

/-- `strings.Split` on one byte is the model's `splitOn`. -/
theorem split_eq_splitOn (c : w8) : ∀ (n : Nat) (s : List w8), s.length ≤ n →
    strings.split s [c] = splitOn c s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [split_noSep (by simp)]; rfl
  | succ n ih =>
    intro s hs
    by_cases h : c ∈ s
    · have hl := congrArg List.length (cut_at h)
      simp only [List.length_append, List.length_cons] at hl
      have hn := not_mem_upTo c s
      rw [cut_at h, split_append_sep _ hn, splitOn_append_sep _ (fun x hx => by rintro rfl; exact hn hx),
        ih _ (by omega)]
    · rw [split_noSep h, splitOn_noSep (fun x hx => by rintro rfl; exact h hx)]

theorem splitN_noSep {c : w8} {s : List w8} (h : c ∉ s) (n : Nat) (hn : 0 < n) :
    strings.splitN s [c] n = [s] := by
  rw [strings.splitN_pos s [c] (by simp) n hn, split_noSep h, ite_eq_left (show [s].length ≤ n from hn)]

theorem splitN_one (c : w8) (s : List w8) : strings.splitN s [c] (1 : Nat) = [s] := by
  rw [strings.splitN_pos s [c] (by simp) 1 (by omega)]
  have hi := strings.intercalate_split s [c]
  split
  · rename_i hl
    rcases hs : strings.split s [c] with _ | ⟨g, _ | ⟨g', gs⟩⟩
    · exact absurd hs (strings.split_ne_nil _ _)
    · rw [hs] at hi; simpa using hi
    · rw [hs] at hl; simp at hl
  · simpa using hi

theorem splitN_append_sep {c : w8} {a : List w8} (r : List w8) (h : c ∉ a) (n : Nat) (hn : 0 < n) :
    strings.splitN (a ++ c :: r) [c] ((n + 1 : Nat) : Int) = a :: strings.splitN r [c] n := by
  rw [strings.splitN_pos _ [c] (by simp) (n + 1) (by omega), strings.splitN_pos r [c] (by simp) n hn,
    split_append_sep r h]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases hl : (strings.split r [c]).length ≤ m + 1
  · rw [ite_eq_left (by simp only [List.length_cons]; omega), ite_eq_left hl]
  · rw [ite_eq_right (by simp only [List.length_cons]; omega), ite_eq_right hl]
    simp only [Nat.add_sub_cancel, List.take_succ_cons, List.drop_succ_cons, List.cons_append]

/-- `strings.SplitN(s, c, 2)` of a string with a `c`: what precedes the first one and what follows. -/
theorem splitN_two {c : w8} {s : List w8} (h : c ∈ s) :
    strings.splitN s [c] 2 = [upTo c s, after c s] := by
  have := splitN_append_sep (after c s) (not_mem_upTo c s) 1 (by omega)
  rw [← cut_at h, splitN_one] at this
  exact this

/-- `strings.SplitN(s, c, 3)`: three fields, `s` cut at its first two `c`s, or fewer. -/
theorem splitN_three (c : w8) (s : List w8) :
    (∃ a b r, c ∉ a ∧ c ∉ b ∧ s = a ++ c :: (b ++ c :: r) ∧ strings.splitN s [c] 3 = [a, b, r]) ∨
      ((strings.splitN s [c] 3).length < 3 ∧ ∀ a b r, s ≠ a ++ c :: (b ++ c :: r)) := by
  by_cases h : c ∈ s
  · have e := splitN_append_sep (after c s) (not_mem_upTo c s) 2 (by omega)
    rw [← cut_at h] at e
    by_cases h2 : c ∈ after c s
    · left
      refine ⟨upTo c s, upTo c (after c s), after c (after c s), not_mem_upTo c s,
        not_mem_upTo c (after c s), ?_, ?_⟩
      · rw [← cut_at h2]; exact cut_at h
      · rw [← splitN_two h2]; exact e
    · right
      have e3 := splitN_noSep h2 2 (by omega)
      constructor
      · rw [show (3 : Int) = ((2 + 1 : Nat) : Int) from rfl, e, e3]; simp
      · intro a b r hs
        apply h2
        by_cases ha : c ∈ a
        · have hc := cut_at ha
          rw [hc, List.append_assoc] at hs
          have := (cut_unique (not_mem_upTo c s) (not_mem_upTo c a) ((cut_at h).symm.trans hs)).2
          rw [this]; simp
        · have := (cut_unique (not_mem_upTo c s) ha ((cut_at h).symm.trans hs)).2
          rw [this]; simp
  · right
    constructor
    · rw [show (3 : Int) = ((3 : Nat) : Int) from rfl, splitN_noSep h 3 (by omega)]; simp
    · intro a b r hs; apply h; rw [hs]; simp

/-! ### `containsOnly` -/

/-- Every rune passes a check that holds only of ASCII bytes of `comp`: every byte is in `comp`. -/
theorem runesFrom_all_mem {comp : GoString} (hc : ∀ b ∈ comp, uint.Z b < 0x80) (s : GoString)
    (fuel : Nat) : ∀ k : Nat, s.length - k ≤ fuel →
      (∀ e ∈ go.runesFrom s fuel k, 0 ≤ strings.indexRune comp e.2) →
      ∀ (p : Nat) (b : w8), k ≤ p → s[p]? = some b → b ∈ comp := by
  induction fuel with
  | zero =>
    intro k hf _ p b hkp hb
    have := (List.getElem?_eq_some_iff.1 hb).1; omega
  | succ fuel ih =>
    intro k hf hall p b hkp hb
    have hp := (List.getElem?_eq_some_iff.1 hb).1
    have hk : k < s.length := by omega
    simp only [go.runesFrom, hk, ↓reduceIte] at hall
    have hsk : s[k]? = some s[k] := List.getElem?_eq_getElem hk
    have h0 := (strings.indexRune_ascii_chars comp hc _).1 (hall _ (List.mem_cons_self ..))
    dsimp only at h0
    have hlt : uint.Z s[k] < 0x80 := by
      refine Classical.byContradiction fun hge => ?_
      have := go.decodeRune_nonascii s k _ hsk (by omega)
      omega
    have hd := go.decodeRune_ascii s k _ hsk hlt
    rw [hd] at h0 hall
    have hb0 : W8 (sint.Z (W32 (uint.Z s[k]))) = s[k] := by word
    dsimp only at h0
    rw [hb0] at h0
    rcases Nat.eq_or_lt_of_le hkp with rfl | hlt'
    · rw [hsk] at hb; cases hb; exact h0.2.2
    · exact ih (k + 1) (by omega) (fun e he => hall e (List.mem_cons_of_mem _ he)) p b (by omega) hb

/-- No rune of `s` is outside `comp` (ASCII) exactly when every byte of `s` is in `comp`. -/
theorem indexPred_only {comp : GoString} (hc : ∀ b ∈ comp, uint.Z b < 0x80) (s : GoString) :
    strings.indexPred (fun r => !decide (0 ≤ strings.indexRune comp r)) s = -1 ↔ ∀ b ∈ s, b ∈ comp := by
  rw [strings.indexPred_neg_iff]
  constructor
  · intro h b hb
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hb
    refine runesFrom_all_mem hc s s.length 0 (by omega) (fun e he => ?_) p b (Nat.zero_le _) hp
    have := h e he
    simpa using this
  · intro h e he
    obtain ⟨hl, he2⟩ := go.runes_mem s e he
    have hs : s[e.1]? = some s[e.1] := List.getElem?_eq_getElem hl
    have hm := h _ (List.getElem_mem hl)
    have hlt := hc _ hm
    rw [go.decodeRune_ascii s e.1 _ hs hlt] at he2
    dsimp only at he2
    have hb0 : W8 (sint.Z (W32 (uint.Z s[e.1]))) = s[e.1] := by word
    have : 0 ≤ strings.indexRune comp e.2 := by
      rw [strings.indexRune_ascii_chars comp hc, he2, hb0]
      exact ⟨by word, by word, hm⟩
    simp [this]

/-- The package's constant `num` (`version.go:89`). -/
def numChars : GoString := go!"0123456789"
/-- The package's constant `allowed` (`version.go:90`). -/
def allowedChars : GoString := go!"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ-0123456789"

theorem mem_numChars (c : w8) : c ∈ numChars ↔ isNumB c = true := by
  revert c; decide
set_option maxRecDepth 100000 in
theorem mem_allowedChars (c : w8) : c ∈ allowedChars ↔ isIdentB c = true := by
  revert c; decide

theorem numChars_ascii : ∀ b ∈ numChars, uint.Z b < 0x80 := by decide
theorem allowedChars_ascii : ∀ b ∈ allowedChars, uint.Z b < 0x80 := by decide

theorem all_numChars (s : List w8) : (∀ b ∈ s, b ∈ numChars) ↔ s.all isNumB = true := by
  rw [List.all_eq_true]; exact forall_congr' fun c => by rw [mem_numChars]
theorem all_allowedChars (s : List w8) : (∀ b ∈ s, b ∈ allowedChars) ↔ s.all isIdentB = true := by
  rw [List.all_eq_true]; exact forall_congr' fun c => by rw [mem_allowedChars]

theorem isIdentB_of_isNumB {c : w8} (h : isNumB c = true) : isIdentB c = true := by
  unfold isIdentB; simp [h]

/-! ### Leading zeros and the identifiers -/

/-- The leading-zero check `len(p) > 1 && p[0] == '0'`. -/
def zeroLed (p : List w8) : Prop := 1 < p.length ∧ p.head? = some (W8 48)
instance (p : List w8) : Decidable (zeroLed p) := by unfold zeroLed; infer_instance

/-- An identifier `validateMetadata` accepts. -/
def metaOk (g : List w8) : Prop := g ≠ [] ∧ g.all isIdentB = true
/-- An identifier `validatePrerelease` accepts. -/
def preOk (g : List w8) : Prop := metaOk g ∧ (g.all isNumB = true → ¬ zeroLed g)

theorem identsOk_iff (s : List w8) : identsOk s = true ↔ ∀ g ∈ strings.split s [W8 46], metaOk g := by
  rw [split_eq_splitOn _ _ s (Nat.le_refl _)]
  unfold identsOk metaOk
  rw [List.all_eq_true]
  exact forall_congr' fun g => by simp only [decide_eq_true_eq]

theorem preIdents_iff (s : List w8) :
    (identsOk s = true ∧ preZerosOk s = true) ↔ ∀ g ∈ strings.split s [W8 46], preOk g := by
  rw [identsOk_iff, split_eq_splitOn _ _ s (Nat.le_refl _)]
  unfold preZerosOk preOk zeroLed
  rw [List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩ g hg
    refine ⟨h1 g hg, fun hn hz => ?_⟩
    have := h2 g hg
    simp only [decide_eq_true_eq] at this
    rcases this with h | h | h
    · rw [hn] at h; cases h
    · omega
    · exact h hz.2
  · intro h
    refine ⟨fun g hg => (h g hg).1, fun g hg => ?_⟩
    simp only [decide_eq_true_eq]
    by_cases hn : g.all isNumB = true
    · by_cases hl : g.length ≤ 1
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr fun hz => (h g hg).2 hn ⟨by omega, hz⟩)
    · exact Or.inl (by simpa using hn)

/-! ### `strconv.ParseUint(_, 10, 64)` -/

theorem decVal_foldl_ge (s : List w8) : ∀ n : Nat,
    n ≤ s.foldl (fun n c => 10 * n + (c.toNat - 48)) n := by
  induction s with
  | nil => intro n; exact Nat.le_refl _
  | cons c s ih => intro n; exact Nat.le_trans (by omega) (ih (10 * n + (c.toNat - 48)))

theorem parseDigits_num (s : List w8) : ∀ n : Nat, n < 2 ^ 64 → s.all isNumB = true →
    internal.strconv.parseDigits 10 (2 ^ 64 - 1) s n =
      if s.foldl (fun n c => 10 * n + (c.toNat - 48)) n < 2 ^ 64 then
        .ok (s.foldl (fun n c => 10 * n + (c.toNat - 48)) n) else .errRange := by
  induction s with
  | nil => intro n hn _; rw [List.foldl_nil, ite_eq_left hn]; rfl
  | cons c s ih =>
    intro n hn h
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hc := h.1
    unfold isNumB at hc
    simp only [decide_eq_true_eq] at hc
    have hd : internal.strconv.digitVal c = some (c.toNat - 48) := by
      unfold internal.strconv.digitVal
      rw [ite_eq_left (show 48 ≤ uint.nat c ∧ uint.nat c ≤ 57 from by constructor <;> word)]
    rw [List.foldl_cons]
    by_cases hm : 10 * n + (c.toNat - 48) < 2 ^ 64
    · rw [internal.strconv.parseDigits_cons_ok hd (by omega) (by omega), Nat.mul_comm n 10]
      exact ih _ hm h.2
    · have := decVal_foldl_ge s (10 * n + (c.toNat - 48))
      rw [ite_eq_right (by omega)]
      simp only [internal.strconv.parseDigits, hd]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- `strconv.ParseUint(s, 10, 64)` of digits is the model's `numP`. -/
theorem parseUint_num {s : List w8} (h : s.all isNumB = true) :
    (∃ n : Nat, internal.strconv.parseUint s 10 64 = .ok n ∧ numP s = some (W64 (n : Int))) ∨
      ((∀ n, internal.strconv.parseUint s 10 64 ≠ .ok n) ∧ numP s = none) := by
  by_cases hs : s = []
  · subst hs; right; exact ⟨fun n h => by simp [internal.strconv.parseUint] at h, by decide⟩
  · rw [internal.strconv.parseUint_of_ne hs]
    have hp := parseDigits_num s 0 (by omega) h
    have he : internal.strconv.effBitSize 64 = 64 := by decide
    rw [he, hp]
    have hv : s.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 = decVal s := rfl
    rw [hv]
    unfold numP
    by_cases hlt : decVal s < 2 ^ 64
    · left; exact ⟨decVal s, by rw [ite_eq_left hlt], by rw [ite_eq_left ⟨hs, h, hlt⟩]⟩
    · right
      exact ⟨fun n hn => by (rw [ite_eq_right hlt] at hn; cases hn), by rw [ite_eq_right (fun hc => hlt hc.2.2)]⟩

theorem all_num_of_numP {s : List w8} (h : (numP s).isSome = true) : s ≠ [] ∧ s.all isNumB = true := by
  unfold numP at h
  split at h
  · rename_i hc; exact ⟨hc.1, hc.2.1⟩
  · cases h

/-! ### `parseStrict` of a string cut at its first two dots -/

theorem splitOn_three {c : w8} {s : List w8} (h : (splitOn c s).length = 3) :
    ∃ a b r, c ∉ a ∧ c ∉ b ∧ c ∉ r ∧ s = a ++ c :: (b ++ c :: r) ∧ splitOn c s = [a, b, r] := by
  have cut : ∀ t : List w8, c ∈ t → c ∉ upTo c t ∧ splitOn c t = upTo c t :: splitOn c (after c t) := by
    intro t ht
    have hn := not_mem_upTo c t
    refine ⟨hn, ?_⟩
    conv => lhs; rw [cut_at ht]
    exact splitOn_append_sep _ (fun x hx => by rintro rfl; exact hn hx)
  have one : ∀ t : List w8, c ∉ t → splitOn c t = [t] := fun t ht =>
    splitOn_noSep (fun x hx => by rintro rfl; exact ht hx)
  by_cases h1 : c ∈ s
  · rw [(cut s h1).2] at h ⊢
    by_cases h2 : c ∈ after c s
    · rw [(cut _ h2).2] at h ⊢
      by_cases h3 : c ∈ after c (after c s)
      · rw [(cut _ h3).2] at h
        by_cases h4 : c ∈ after c (after c (after c s))
        · rw [(cut _ h4).2] at h; simp at h
        · rw [one _ h4] at h; simp at h
      · refine ⟨_, _, _, (cut s h1).1, (cut _ h2).1, h3, ?_, by rw [one _ h3]⟩
        rw [← cut_at h2]; exact cut_at h1
    · rw [one _ h2] at h; simp at h
  · rw [one _ h1] at h; simp at h

theorem num_noSep {s : List w8} (h : s.all isNumB = true) : W8 43 ∉ s ∧ W8 45 ∉ s ∧ W8 46 ∉ s ∧ W8 118 ∉ s := by
  have := List.all_eq_true.1 h
  exact ⟨fun hm => (digit_ne (this _ hm)).1 rfl, fun hm => (digit_ne (this _ hm)).2.1 rfl,
    fun hm => (digit_ne (this _ hm)).2.2.1 rfl, fun hm => (digit_ne (this _ hm)).2.2.2 rfl⟩

/-- What `parseStrict` accepts starts with three dotted numbers, `parseStrict`'s core. -/
theorem parseStrict_shape [GooseExts] {s : GoString} {x : github_com.Masterminds.semver.v3.Version}
    (h : parseStrict s = some x) :
    ∃ a b c rest : List w8, a.all isNumB = true ∧ b.all isNumB = true ∧ c.all isNumB = true ∧
      s = a ++ W8 46 :: (b ++ W8 46 :: (c ++ rest)) ∧
      upTo (W8 45) (upTo (W8 43) s) = a ++ W8 46 :: (b ++ W8 46 :: c) := by
  unfold parseStrict at h
  obtain ⟨hsh, hp⟩ : strictShape s = true ∧ parse s = some x := by
    split at h
    · exact ⟨by assumption, h⟩
    · cases h
  unfold strictShape at hsh
  simp only [decide_eq_true_eq] at hsh
  obtain ⟨hv, hl, -⟩ := hsh
  obtain ⟨a, b, c, -, -, -, hcore, hsp⟩ := splitOn_three hl
  have hnums : ∀ g ∈ coreParts s, (numP g).isSome = true := by
    unfold parse at hp
    cases hf : parseFields s with
    | none => rw [hf] at hp; cases hp
    | some f =>
      unfold parseFields at hf
      by_cases hlen : 256 < s.length
      · rw [ite_eq_left hlen] at hf; cases hf
      rw [ite_eq_right hlen] at hf
      dsimp only at hf
      rw [ite_eq_right hv] at hf
      have hc := (ite_some_none_eq_some hf).1.2.1
      intro g hg
      exact List.all_eq_true.1 hc _ (List.mem_map_of_mem hg)
  unfold coreParts at hnums
  rw [hsp] at hnums
  have hpre : (upTo (W8 45) (upTo (W8 43) s)) <+: s :=
    (List.takeWhile_prefix _).trans (List.takeWhile_prefix _)
  obtain ⟨rest, hr⟩ := hpre
  refine ⟨a, b, c, rest, (all_num_of_numP (hnums a (by simp))).2, (all_num_of_numP (hnums b (by simp))).2,
    (all_num_of_numP (hnums c (by simp))).2, ?_, hcore⟩
  rw [← hr]
  show upTo (W8 45) (upTo (W8 43) s) ++ rest = _
  rw [show upTo (W8 45) (upTo (W8 43) s) = a ++ W8 46 :: (b ++ W8 46 :: c) from hcore]
  simp only [List.append_assoc, List.cons_append]

theorem parseStrict_nil [GooseExts] : parseStrict [] = none := by
  unfold parseStrict; rw [ite_eq_right (by decide)]

theorem parseStrict_long [GooseExts] {s : GoString} (h : 256 < s.length) : parseStrict s = none := by
  unfold parseStrict parse parseFields
  rw [ite_eq_left h]; split <;> rfl

theorem parseStrict_two [GooseExts] {s : GoString} (h : ∀ a b r, s ≠ a ++ W8 46 :: (b ++ W8 46 :: r)) :
    parseStrict s = none := by
  cases hp : parseStrict s with
  | none => rfl
  | some x => obtain ⟨a, b, c, rest, -, -, -, hs, -⟩ := parseStrict_shape hp; exact absurd hs (h _ _ _)

/-- The patch number of `C` (what follows the second dot), its prerelease and its metadata. -/
abbrev patchOf (C : List w8) : List w8 := upTo (W8 45) (upTo (W8 43) C)
abbrev preOf (C : List w8) : List w8 := if W8 45 ∈ upTo (W8 43) C then after (W8 45) (upTo (W8 43) C) else []
abbrev metaOf (C : List w8) : List w8 := if W8 43 ∈ C then after (W8 43) C else []

/-- `parseStrict`'s conditions on the three fields `StrictNewVersion` cuts. -/
def cutOk (A B C : List w8) : Prop :=
  (W8 43 ∈ C → identsOk (metaOf C) = true) ∧
  (W8 45 ∈ upTo (W8 43) C → identsOk (preOf C) = true ∧ preZerosOk (preOf C) = true) ∧
  (∀ p ∈ [A, B, patchOf C], p.all isNumB = true ∧ ¬ zeroLed p) ∧
  (numP A).isSome = true ∧ (numP B).isSome = true ∧ (numP (patchOf C)).isSome = true

/-- **What `parseStrict` is of a string cut at its first two dots.** -/
theorem parseStrict_cut [GooseExts] {A B C : List w8} (hA : W8 46 ∉ A) (hB : W8 46 ∉ B)
    (hlen : (A ++ W8 46 :: (B ++ W8 46 :: C)).length ≤ 256) :
    (cutOk A B C → parseStrict (A ++ W8 46 :: (B ++ W8 46 :: C)) =
      some ⟨(numP A).getD (W64 0), (numP B).getD (W64 0), (numP (patchOf C)).getD (W64 0), preOf C, metaOf C,
        A ++ W8 46 :: (B ++ W8 46 :: C)⟩) ∧
    (¬ cutOk A B C → parseStrict (A ++ W8 46 :: (B ++ W8 46 :: C)) = none) := by
  obtain ⟨s, hs⟩ : ∃ s : List w8, s = A ++ W8 46 :: (B ++ W8 46 :: C) := ⟨_, rfl⟩
  rw [← hs] at hlen ⊢
  by_cases hnum : A.all isNumB = true ∧ B.all isNumB = true ∧ (patchOf C).all isNumB = true
  · obtain ⟨nA, nB, nC⟩ := hnum
    have dA := num_noSep nA
    have dB := num_noSep nB
    have dC := num_noSep nC
    -- the model's cuts
    have tw : ∀ (c : w8) (r : List w8), c ∉ A → c ∉ B → c ≠ W8 46 →
        upTo c (A ++ W8 46 :: (B ++ W8 46 :: r)) = A ++ W8 46 :: (B ++ W8 46 :: upTo c r) := by
      intro c r h1 h2 h3
      have e : ∀ t : List w8, A ++ W8 46 :: (B ++ W8 46 :: t) = (A ++ W8 46 :: (B ++ [W8 46])) ++ t := by
        intro t; simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [e r, e (upTo c r)]
      refine takeWhile_append_all _ fun x hx => ?_
      simp only [ne_eq, decide_eq_true_eq]
      rintro rfl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx | hx | hx
      · exact h1 hx
      · exact h3 hx
      · exact h2 hx
      · exact h3 hx
    have e1 : upTo (W8 43) s = A ++ W8 46 :: (B ++ W8 46 :: upTo (W8 43) C) := by
      rw [hs]; exact tw _ _ dA.1 dB.1 (by decide)
    have e2 : upTo (W8 45) (upTo (W8 43) s) = A ++ W8 46 :: (B ++ W8 46 :: patchOf C) := by
      rw [e1]; exact tw _ _ dA.2.1 dB.2.1 (by decide)
    have hparts : splitOn (W8 46) (upTo (W8 45) (upTo (W8 43) s)) = [A, B, patchOf C] := by
      rw [e2, splitOn_append_sep _ (fun x hx => by rintro rfl; exact hA hx),
        splitOn_append_sep _ (fun x hx => by rintro rfl; exact hB hx),
        splitOn_noSep (fun x hx => by rintro rfl; exact dC.2.2.1 hx)]
    have hv : s.head? ≠ some (W8 118) := by
      rw [hs]
      cases A with
      | nil => simp only [List.nil_append, List.head?_cons]; decide
      | cons a A =>
        simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
        rintro rfl; exact dA.2.2.2 (List.mem_cons_self ..)
    have dr : ∀ (t : List w8) (r : List w8),
        (A ++ W8 46 :: (B ++ W8 46 :: r)).drop ((A ++ W8 46 :: (B ++ W8 46 :: t)).length + 1) =
          r.drop (t.length + 1) := by
      intro t r
      have e : ∀ t : List w8, A ++ W8 46 :: (B ++ W8 46 :: t) = (A ++ W8 46 :: (B ++ [W8 46])) ++ t := by
        intro t; simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [e r, e t]
      generalize A ++ W8 46 :: (B ++ [W8 46]) = L
      rw [List.length_append, Nat.add_assoc, ← List.drop_drop, List.drop_left]
    have ll : ∀ t r : List w8, (A ++ W8 46 :: (B ++ W8 46 :: t)).length < (A ++ W8 46 :: (B ++ W8 46 :: r)).length ↔
        t.length < r.length := by
      intro t r; simp only [List.length_append, List.length_cons]; omega
    have l1 : (upTo (W8 45) (upTo (W8 43) s)).length < (upTo (W8 43) s).length ↔ W8 45 ∈ upTo (W8 43) C := by
      rw [e2, e1, ll]; exact upTo_length_lt
    have l2 : (upTo (W8 43) s).length < s.length ↔ W8 43 ∈ C := by
      rw [e1]; conv => lhs; rhs; rw [hs]
      rw [ll]; exact upTo_length_lt
    have d1 : (upTo (W8 43) s).drop ((upTo (W8 45) (upTo (W8 43) s)).length + 1) =
        after (W8 45) (upTo (W8 43) C) := by rw [e2, e1]; exact dr _ _
    have d2 : s.drop ((upTo (W8 43) s).length + 1) = after (W8 43) C := by
      rw [e1]; conv => lhs; rw [hs]
      exact dr _ _
    have hshape : strictShape s = true ↔ ∀ p ∈ [A, B, patchOf C], ¬ zeroLed p := by
      unfold strictShape
      rw [decide_eq_true_eq, show coreParts s = [A, B, patchOf C] from hparts]
      constructor
      · rintro ⟨-, -, h⟩ p hp hz
        rcases h p hp with h | h
        · exact absurd hz.1 (by omega)
        · exact h hz.2
      · intro h
        refine ⟨hv, rfl, fun p hp => ?_⟩
        by_cases hl : p.length ≤ 1
        · exact Or.inl hl
        · exact Or.inr fun hz => h p hp ⟨by omega, hz⟩
    have hparse : parse s = if (∀ p ∈ [A, B, patchOf C], (numP p).isSome = true) ∧
        (W8 45 ∈ upTo (W8 43) C → identsOk (preOf C) = true ∧ preZerosOk (preOf C) = true) ∧
        (W8 43 ∈ C → identsOk (metaOf C) = true) then
        some ⟨(numP A).getD (W64 0), (numP B).getD (W64 0), (numP (patchOf C)).getD (W64 0), preOf C, metaOf C, s⟩
        else none := by
      unfold parse parseFields
      rw [ite_eq_right (by omega)]
      dsimp only
      rw [ite_eq_right hv]
      show Option.map _ (if ((splitOn (W8 46) (upTo (W8 45) (upTo (W8 43) s))).map numP).length ≤ 3 ∧
        ((splitOn (W8 46) (upTo (W8 45) (upTo (W8 43) s))).map numP).all Option.isSome = true ∧
        ((upTo (W8 45) (upTo (W8 43) s)).length < (upTo (W8 43) s).length →
          identsOk ((upTo (W8 43) s).drop ((upTo (W8 45) (upTo (W8 43) s)).length + 1)) = true ∧
          preZerosOk ((upTo (W8 43) s).drop ((upTo (W8 45) (upTo (W8 43) s)).length + 1)) = true) ∧
        ((upTo (W8 43) s).length < s.length → identsOk (s.drop ((upTo (W8 43) s).length + 1)) = true) then
          some ((((splitOn (W8 46) (upTo (W8 45) (upTo (W8 43) s))).map numP).getD 0 none).getD (W64 0),
            (((splitOn (W8 46) (upTo (W8 45) (upTo (W8 43) s))).map numP).getD 1 none).getD (W64 0),
            (((splitOn (W8 46) (upTo (W8 45) (upTo (W8 43) s))).map numP).getD 2 none).getD (W64 0),
            if (upTo (W8 45) (upTo (W8 43) s)).length < (upTo (W8 43) s).length then
              (upTo (W8 43) s).drop ((upTo (W8 45) (upTo (W8 43) s)).length + 1) else [],
            if (upTo (W8 43) s).length < s.length then s.drop ((upTo (W8 43) s).length + 1) else [])
        else none) = _
      rw [hparts, d1, d2]
      simp only [l1, l2]
      have hcond : (([A, B, patchOf C].map numP).length ≤ 3 ∧ ([A, B, patchOf C].map numP).all Option.isSome = true ∧
          (W8 45 ∈ upTo (W8 43) C → identsOk (after (W8 45) (upTo (W8 43) C)) = true ∧
            preZerosOk (after (W8 45) (upTo (W8 43) C)) = true) ∧
          (W8 43 ∈ C → identsOk (after (W8 43) C) = true)) ↔
          ((∀ p ∈ [A, B, patchOf C], (numP p).isSome = true) ∧
          (W8 45 ∈ upTo (W8 43) C → identsOk (preOf C) = true ∧ preZerosOk (preOf C) = true) ∧
          (W8 43 ∈ C → identsOk (metaOf C) = true)) := by
        constructor
        · rintro ⟨-, h1, h2, h3⟩
          refine ⟨fun p hp => List.all_eq_true.1 h1 _ (List.mem_map_of_mem hp), fun h => ?_, fun h => ?_⟩
          · unfold preOf; rw [ite_eq_left h]; exact h2 h
          · unfold metaOf; rw [ite_eq_left h]; exact h3 h
        · rintro ⟨h1, h2, h3⟩
          refine ⟨by simp, List.all_eq_true.2 fun o ho => ?_, fun h => ?_, fun h => ?_⟩
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho; exact h1 p hp
          · have := h2 h; unfold preOf at this; rwa [ite_eq_left h] at this
          · have := h3 h; unfold metaOf at this; rwa [ite_eq_left h] at this
      by_cases hc : ((∀ p ∈ [A, B, patchOf C], (numP p).isSome = true) ∧
          (W8 45 ∈ upTo (W8 43) C → identsOk (preOf C) = true ∧ preZerosOk (preOf C) = true) ∧
          (W8 43 ∈ C → identsOk (metaOf C) = true))
      · rw [ite_eq_left (hcond.2 hc), ite_eq_left hc]; rfl
      · rw [ite_eq_right (fun h => hc (hcond.1 h)), ite_eq_right hc]; rfl
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      have hall : ∀ p ∈ [A, B, patchOf C], (numP p).isSome = true := by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      unfold parseStrict
      rw [ite_eq_left (hshape.2 fun p hp => (h3 p hp).2), hparse, ite_eq_left ⟨hall, h2, h1⟩]
    · intro hn
      unfold parseStrict
      by_cases hz : ∀ p ∈ [A, B, patchOf C], ¬ zeroLed p
      · rw [ite_eq_left (hshape.2 hz), hparse, ite_eq_right]
        rintro ⟨h1, h2, h3⟩
        refine hn ⟨h3, h2, fun p hp => ⟨?_, hz p hp⟩, h1 _ (by simp), h1 _ (by simp), h1 _ (by simp)⟩
        exact (all_num_of_numP (h1 p hp)).2
      · rw [ite_eq_right (fun h => hz (hshape.1 h))]
  · constructor
    · intro h
      exact absurd ⟨(h.2.2.1 A (by simp)).1, (h.2.2.1 B (by simp)).1, (h.2.2.1 _ (by simp)).1⟩ hnum
    · intro _
      cases hp : parseStrict s with
      | none => rfl
      | some x =>
        exfalso
        obtain ⟨a, b, c, rest, na, nb, nc, hs', hcore⟩ := parseStrict_shape hp
        obtain ⟨rfl, h2⟩ := cut_unique hA (num_noSep na).2.2.1 (hs.symm.trans hs')
        obtain ⟨rfl, rfl⟩ := cut_unique hB (num_noSep nb).2.2.1 h2
        refine hnum ⟨na, nb, ?_⟩
        -- the patch number is `c`: the core of `s` is cut from `c ++ rest`
        have tw : ∀ (c' : w8) (r : List w8), c' ∉ A → c' ∉ B → c' ≠ W8 46 →
            upTo c' (A ++ W8 46 :: (B ++ W8 46 :: r)) = A ++ W8 46 :: (B ++ W8 46 :: upTo c' r) := by
          intro c' r h1 h2 h3
          have e : ∀ t : List w8, A ++ W8 46 :: (B ++ W8 46 :: t) = (A ++ W8 46 :: (B ++ [W8 46])) ++ t := by
            intro t; simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [e r, e (upTo c' r)]
          refine takeWhile_append_all _ fun x hx => ?_
          simp only [ne_eq, decide_eq_true_eq]
          rintro rfl
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hx | hx | hx | hx
          · exact h1 hx
          · exact h3 hx
          · exact h2 hx
          · exact h3 hx
        rw [hs', tw _ _ (num_noSep na).1 (num_noSep nb).1 (by decide),
          tw _ _ (num_noSep na).2.1 (num_noSep nb).2.1 (by decide)] at hcore
        have h3 := (cut_unique (num_noSep na).2.2.1 (num_noSep na).2.2.1 hcore).2
        have h4 := (cut_unique (num_noSep nb).2.2.1 (num_noSep nb).2.2.1 h3).2
        show (upTo (W8 45) (upTo (W8 43) (c ++ rest))).all isNumB = true
        rw [h4]; exact nc

end semver
end EtcdGrove
end Perennial

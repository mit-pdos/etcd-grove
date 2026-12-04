/-
**Lemmas about `semver.parse`** (B7's L1-L3, `notes/axiom-review/semver-parse.md` §5; recover-b7l,
2026-12-04, `notes/recover-proof.md`): untrusted facts about the trusted model `semver.parseFields`
(`Parse.lean`) and the rendering `semver.render` (`Str.lean`, `Version.String()`):

- `parseFields_wf` (L1): the prerelease and metadata a parse gives are empty or well-formed
  identifiers (the prerelease without numeric identifiers with leading zeros);
- `parseFields_render`/`parse_render` (L2): a version with such a prerelease and metadata whose
  rendering is at most 256 bytes parses back from its rendering, the rendering as `original`;
- `lessThan_original` (L3): `LessThan` does not read `original`.

Lean-first.
-/
module

public import Proof.github_com.Masterminds.semver.v3.Parse
public import Proof.github_com.Masterminds.semver.v3.CompareModel

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace semver

/-! ### `splitOn` -/

/-- A byte of `l` is the separator or in one of `splitOn sep l`'s groups. -/
theorem mem_splitOn {sep c : w8} {l : List w8} (h : c ∈ l) :
    c = sep ∨ ∃ g ∈ splitOn sep l, c ∈ g := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [splitOn.eq_2]
    rcases List.mem_cons.1 h with hca | h'
    · subst hca
      by_cases ha : c = sep
      · exact Or.inl ha
      · rw [if_neg ha]; right
        split
        · exact ⟨[c], List.mem_singleton_self _, List.mem_singleton_self _⟩
        · exact ⟨c :: _, List.mem_cons_self .., List.mem_cons_self ..⟩
    · rcases ih h' with h1 | ⟨g, hg, hcg⟩
      · exact Or.inl h1
      · right
        by_cases ha : a = sep
        · rw [if_pos ha]; exact ⟨g, List.mem_cons_of_mem _ hg, hcg⟩
        · rw [if_neg ha]
          split
          · rename_i heq; rw [heq] at hg; cases hg
          · rename_i g' gs heq
            rw [heq] at hg
            rcases List.mem_cons.1 hg with hgg | hg
            · subst hgg; exact ⟨a :: _, List.mem_cons_self .., List.mem_cons_of_mem _ hcg⟩
            · exact ⟨g, List.mem_cons_of_mem _ hg, hcg⟩

/-- `splitOn` of a list without the separator: the list itself. -/
theorem splitOn_noSep {sep : w8} {l : List w8} (h : ∀ c ∈ l, c ≠ sep) : splitOn sep l = [l] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [splitOn.eq_2, if_neg (h a (List.mem_cons_self ..)),
      ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

/-- `splitOn` at a first separator. -/
theorem splitOn_append_sep {sep : w8} {l : List w8} (r : List w8) (h : ∀ c ∈ l, c ≠ sep) :
    splitOn sep (l ++ sep :: r) = l :: splitOn sep r := by
  induction l with
  | nil => rw [List.nil_append, splitOn.eq_2, if_pos rfl]
  | cons a l ih =>
    rw [List.cons_append, splitOn.eq_2, if_neg (h a (List.mem_cons_self ..)),
      ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

/-- Every byte of well-formed identifiers is an identifier byte or a dot. -/
theorem mem_of_identsOk {l : List w8} (h : identsOk l = true) {c : w8} (hc : c ∈ l) :
    isIdentB c = true ∨ c = W8 46 := by
  rcases mem_splitOn (sep := W8 46) hc with h1 | ⟨g, hg, hcg⟩
  · exact Or.inr h1
  · left
    unfold identsOk at h
    have := List.all_eq_true.1 h g hg
    simp only [decide_eq_true_eq] at this
    exact List.all_eq_true.1 this.2 c hcg

/-- Well-formed identifiers have no `+`. -/
theorem ne_plus_of_identsOk {l : List w8} (h : identsOk l = true) {c : w8} (hc : c ∈ l) :
    c ≠ W8 43 := by
  rintro rfl
  rcases mem_of_identsOk h hc with h1 | h1
  · revert h1; decide
  · revert h1; decide

/-! ### `takeWhile` -/

theorem takeWhile_append_all {p : w8 → Bool} {l : List w8} (r : List w8)
    (h : ∀ c ∈ l, p c = true) : (l ++ r).takeWhile p = l ++ r.takeWhile p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append, List.takeWhile_cons, if_pos (h a (List.mem_cons_self ..)),
      ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), List.cons_append]

theorem drop_len_succ (l : List w8) (a : w8) (r : List w8) : (l ++ a :: r).drop (l.length + 1) = r := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append, List.length_cons, List.drop_succ_cons]; exact ih

/-! ### Numbers -/

/-- `decVal` of a decimal is its value. -/
theorem decVal_decimalNat (k : Nat) : decVal (_root_.Perennial.fmt.decimalNat k) = k := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    have hd : (_root_.Perennial.fmt.digitByte (k % 10)).toNat = 48 + k % 10 := by
      have : k % 10 < 10 := Nat.mod_lt _ (by omega)
      unfold _root_.Perennial.fmt.digitByte; word
    by_cases h : k < 10
    · rw [_root_.Perennial.fmt.decimalNat_of_lt h]
      unfold decVal
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Nat.mod_eq_of_lt h] at hd; rw [hd]; omega
    · have ih' := ih (k / 10) (by omega)
      unfold decVal at ih' ⊢
      rw [_root_.Perennial.fmt.decimalNat_of_ge (by omega), List.foldl_append, ih']
      simp only [List.foldl_cons, List.foldl_nil]
      rw [hd]; omega

/-- The bytes of `%d` of a `uint64` are digits. -/
theorem isNumB_decimal (n : w64) :
    ∀ c ∈ _root_.Perennial.fmt.decimal (uint.Z n), isNumB c = true := by
  intro c hc
  have := (decDigits_decimal n).2 c hc
  unfold isNumB; simp only [decide_eq_true_eq]; exact this

/-- `numP` of `%d` of a `uint64` is the number. -/
theorem numP_decimal (n : w64) : numP (_root_.Perennial.fmt.decimal (uint.Z n)) = some n := by
  have hne := (decDigits_decimal n).1
  have hv : decVal (_root_.Perennial.fmt.decimal (uint.Z n)) = n.toNat := by
    rw [_root_.Perennial.fmt.decimal_of_nonneg (by word), decVal_decimalNat]; simp [uint.Z]
  have hc : _root_.Perennial.fmt.decimal (uint.Z n) ≠ [] ∧
      (_root_.Perennial.fmt.decimal (uint.Z n)).all isNumB = true ∧
      decVal (_root_.Perennial.fmt.decimal (uint.Z n)) < 2 ^ 64 :=
    ⟨hne, List.all_eq_true.2 (isNumB_decimal n), by rw [hv]; exact n.isLt⟩
  unfold numP
  rw [if_pos hc, hv]
  congr 1
  apply uint_Z_inj.1
  rw [uint_Z_W64 _ (by omega) (by have := n.isLt; omega)]

/-! ### L1: what a parse gives -/

theorem ite_some_none_eq_some {α : Type _} {P : Prop} [Decidable P] {x y : α}
    (h : (if P then some x else none) = some y) : P ∧ x = y := by
  by_cases hP : P
  · rw [if_pos hP] at h; exact ⟨hP, Option.some.inj h⟩
  · rw [if_neg hP] at h; cases h

/-- **L1**: the prerelease of a parsed version is empty or well-formed identifiers without a
numeric one with a leading zero, its metadata empty or well-formed identifiers. -/
theorem parseFields_wf {s : GoString} {a b c : w64} {p m : GoString}
    (h : parseFields s = some (a, b, c, p, m)) :
    (p = [] ∨ identsOk p = true ∧ preZerosOk p = true) ∧ (m = [] ∨ identsOk m = true) := by
  unfold parseFields at h
  by_cases hl : 256 < s.length
  · rw [if_pos hl] at h; cases h
  rw [if_neg hl] at h
  dsimp only at h
  obtain ⟨hc, h⟩ := ite_some_none_eq_some h
  obtain ⟨-, -, hpre, hbld⟩ := hc
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, -, -, hp, hm⟩ := h
  generalize (if s.head? = some (W8 118) then s.tail else s) = t at hpre hbld hp hm
  constructor
  · split at hp
    · rename_i hlt; subst hp; exact Or.inr (hpre hlt)
    · exact Or.inl hp.symm
  · split at hm
    · rename_i hlt; subst hm; exact Or.inr (hbld hlt)
    · exact Or.inl hm.symm

/-- L1 for `parse`. -/
theorem parse_wf [GooseExts] {s : GoString} {x : github_com.Masterminds.semver.v3.Version}
    (h : parse s = some x) :
    (x.pre' = [] ∨ identsOk x.pre' = true ∧ preZerosOk x.pre' = true) ∧
      (x.metadata' = [] ∨ identsOk x.metadata' = true) := by
  unfold parse at h
  cases hf : parseFields s with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    obtain ⟨a, b, c, p, m⟩ := f
    cases h
    exact parseFields_wf hf

/-! ### L2: a rendering parses back -/

/-- A digit is not `+`, `-`, `.` or `v`. -/
theorem digit_ne {c : w8} (hc : isNumB c = true) :
    c ≠ W8 43 ∧ c ≠ W8 45 ∧ c ≠ W8 46 ∧ c ≠ W8 118 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert hc; decide)

/-- **L2, the fields**: the rendering of a version whose prerelease and metadata are as L1 says,
at most 256 bytes long, parses to its fields. -/
theorem parseFields_render [GooseExts] (x : github_com.Masterminds.semver.v3.Version)
    (hp : x.pre' = [] ∨ identsOk x.pre' = true ∧ preZerosOk x.pre' = true)
    (hm : x.metadata' = [] ∨ identsOk x.metadata' = true)
    (hlen : (render x).length ≤ 256) :
    parseFields (render x) = some (x.major', x.minor', x.patch', x.pre', x.metadata') := by
  -- the three numbers
  obtain ⟨A, hA⟩ : ∃ A, A = _root_.Perennial.fmt.decimal (uint.Z x.major') := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = _root_.Perennial.fmt.decimal (uint.Z x.minor') := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = _root_.Perennial.fmt.decimal (uint.Z x.patch') := ⟨_, rfl⟩
  have hAd : ∀ c ∈ A, isNumB c = true := hA ▸ isNumB_decimal _
  have hBd : ∀ c ∈ B, isNumB c = true := hB ▸ isNumB_decimal _
  have hCd : ∀ c ∈ C, isNumB c = true := hC ▸ isNumB_decimal _
  have hAne : A ≠ [] := hA ▸ (decDigits_decimal _).1
  -- the rendering: `core ++ P ++ M`
  obtain ⟨core, hcore⟩ : ∃ core, core = A ++ W8 46 :: (B ++ W8 46 :: C) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : List w8, P = (if x.pre' = [] then [] else W8 45 :: x.pre') := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : List w8,
      M = (if x.metadata' = [] then [] else W8 43 :: x.metadata') := ⟨_, rfl⟩
  have hdot : (go!"." : GoString) = [W8 46] := by decide
  have hmin : (go!"-" : GoString) = [W8 45] := by decide
  have hplus : (go!"+" : GoString) = [W8 43] := by decide
  have hr : render x = core ++ P ++ M := by
    rw [hcore, hP, hM, hA, hB, hC]; unfold render; rw [hdot, hmin, hplus]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hcore_d : ∀ c ∈ core, isNumB c = true ∨ c = W8 46 := by
    intro c hc
    rw [hcore] at hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | hc | hc | hc | hc
    · exact Or.inl (hAd c hc)
    · exact Or.inr hc
    · exact Or.inl (hBd c hc)
    · exact Or.inr hc
    · exact Or.inl (hCd c hc)
  have hcore_ne : ∀ c ∈ core, c ≠ W8 43 ∧ c ≠ W8 45 := by
    intro c hc
    rcases hcore_d c hc with h | h
    · exact ⟨(digit_ne h).1, (digit_ne h).2.1⟩
    · rw [h]; exact ⟨by decide, by decide⟩
  have hP_ne : ∀ c ∈ P, c ≠ W8 43 := by
    intro c hc
    rw [hP] at hc
    split at hc
    · cases hc
    · rename_i hpe
      rcases List.mem_cons.1 hc with h | hc
      · rw [h]; decide
      · rcases hp with hp | hp
        · exact absurd hp hpe
        · exact ne_plus_of_identsOk hp.1 hc
  -- the pieces `parseFields` cuts
  have hhead : (core ++ P ++ M).head? ≠ some (W8 118) := by
    obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil hAne
    have hdA : d ∈ A := by rw [hd]; exact List.mem_cons_self ..
    rw [hcore, hd]
    simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
    exact (digit_ne (hAd d hdA)).2.2.2
  have ha : (core ++ P ++ M).takeWhile (fun c => decide (c ≠ W8 43)) = core ++ P := by
    rw [takeWhile_append_all _ (fun c hc => by
      simp only [ne_eq, decide_eq_true_eq]
      rcases List.mem_append.1 hc with hc | hc
      · exact (hcore_ne c hc).1
      · exact hP_ne c hc)]
    by_cases hme : x.metadata' = []
    · rw [hM, if_pos hme]; simp
    · rw [hM, if_neg hme]; simp
  have hco : (core ++ P).takeWhile (fun c => decide (c ≠ W8 45)) = core := by
    rw [takeWhile_append_all _ (fun c hc => by
      simp only [ne_eq, decide_eq_true_eq]; exact (hcore_ne c hc).2)]
    by_cases hpe : x.pre' = []
    · rw [hP, if_pos hpe]; simp
    · rw [hP, if_neg hpe]; simp
  have hpre : (if core.length < (core ++ P).length then (core ++ P).drop (core.length + 1)
      else []) = x.pre' := by
    by_cases hpe : x.pre' = []
    · rw [hP, if_pos hpe, List.append_nil, if_neg (Nat.lt_irrefl _), hpe]
    · rw [hP, if_neg hpe,
        if_pos (show core.length < (core ++ W8 45 :: x.pre').length by simp), drop_len_succ]
  have hpreC : core.length < (core ++ P).length →
      identsOk ((core ++ P).drop (core.length + 1)) = true ∧
        preZerosOk ((core ++ P).drop (core.length + 1)) = true := by
    by_cases hpe : x.pre' = []
    · rw [hP, if_pos hpe, List.append_nil]; intro h; exact absurd h (Nat.lt_irrefl _)
    · rw [hP, if_neg hpe, drop_len_succ]; intro _
      rcases hp with hp | hp
      · exact absurd hp hpe
      · exact hp
  have hbld : (if (core ++ P).length < (core ++ P ++ M).length then
      (core ++ P ++ M).drop ((core ++ P).length + 1) else []) = x.metadata' := by
    by_cases hme : x.metadata' = []
    · rw [hM, if_pos hme, List.append_nil, if_neg (Nat.lt_irrefl _), hme]
    · rw [hM, if_neg hme,
        if_pos (show (core ++ P).length < (core ++ P ++ W8 43 :: x.metadata').length by simp),
        drop_len_succ]
  have hbldC : (core ++ P).length < (core ++ P ++ M).length →
      identsOk ((core ++ P ++ M).drop ((core ++ P).length + 1)) = true := by
    by_cases hme : x.metadata' = []
    · rw [hM, if_pos hme, List.append_nil]; intro h; exact absurd h (Nat.lt_irrefl _)
    · rw [hM, if_neg hme, drop_len_succ]; intro _
      rcases hm with hm | hm
      · exact absurd hm hme
      · exact hm
  have hnums : (splitOn (W8 46) core).map numP = [some x.major', some x.minor', some x.patch'] := by
    have hnoA : ∀ c ∈ A, c ≠ W8 46 := fun c hc => (digit_ne (hAd c hc)).2.2.1
    have hnoB : ∀ c ∈ B, c ≠ W8 46 := fun c hc => (digit_ne (hBd c hc)).2.2.1
    have hnoC : ∀ c ∈ C, c ≠ W8 46 := fun c hc => (digit_ne (hCd c hc)).2.2.1
    rw [hcore, splitOn_append_sep _ hnoA, splitOn_append_sep _ hnoB, splitOn_noSep hnoC]
    simp only [List.map_cons, List.map_nil, hA, hB, hC, numP_decimal]
  -- now the definition
  have hl' : ¬ 256 < (core ++ P ++ M).length := by rw [← hr]; omega
  rw [hr]
  unfold parseFields
  rw [if_neg hl']
  dsimp only
  rw [if_neg hhead, ha, hco, hnums]
  split
  · rw [hpre, hbld]
    try rfl
  · rename_i hn
    exact (hn ⟨by simp, by simp, hpreC, hbldC⟩).elim

/-- **L2** (`parse_render`): a version whose prerelease and metadata are as L1 says and whose
rendering is at most 256 bytes long parses back from its rendering, with the rendering as its
`original` (`semver.MustParse(v.String())` of such a `v` returns `v` but for `original`). -/
theorem parse_render [GooseExts] (x : github_com.Masterminds.semver.v3.Version)
    (hp : x.pre' = [] ∨ identsOk x.pre' = true ∧ preZerosOk x.pre' = true)
    (hm : x.metadata' = [] ∨ identsOk x.metadata' = true)
    (hlen : (render x).length ≤ 256) :
    parse (render x) = some { x with original' := render x } := by
  unfold parse
  rw [parseFields_render x hp hm hlen]
  try rfl

/-- L2 from a parse: a parsed version's rendering, if at most 256 bytes long, parses back. -/
theorem parse_render_of_parse [GooseExts] {s : GoString} {x : github_com.Masterminds.semver.v3.Version}
    (h : parse s = some x) (hlen : (render x).length ≤ 256) :
    parse (render x) = some { x with original' := render x } :=
  parse_render x (parse_wf h).1 (parse_wf h).2 hlen

/-! ### L3 -/

/-- **L3**: `LessThan` does not read the `original` string. -/
theorem lessThan_original [GooseExts] (y x : github_com.Masterminds.semver.v3.Version)
    (o : GoString) : lessThan y { x with original' := o } ↔ lessThan y x := Iff.rfl

end semver
end EtcdGrove
end Perennial

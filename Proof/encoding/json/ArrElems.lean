/-
**A valid array splits into its elements** (the encoding/json model's slice route,
`unmarshalSlice`): `arrElems bs`, the element bytes as the model's loop cuts them out of `bs`
(`data[k:end]`, from the element's first byte, or the whitespace after the `,` before it, to the end
`JSONModelScan(data[k:], true)` finds); `arr_split`: if the scan of `bs` is Done and its first value
byte is `[`, the first element's position is in bounds, `arrElems bs` is `some`, and each element
is taken whole (its own scan is Done at its end, so it is one valid JSON value). Pure; a defs module.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.ScanTake
public import Proof.encoding.json.ElemsScan

@[expose] public section

noncomputable section

namespace Perennial

namespace encoding.json

/-- The index after the whitespace at `k` (`k + skipSpace(data[k:])`). -/
def skipFrom (bs : List w8) (k : Nat) : Nat := k + leadSpace (bs.drop k)

/-- **`unmarshalSlice`'s loop from `k`** (an element's start), with fuel `f`: scan the element
(`JSONModelScan(data[k:], true)`, Done at `e`), then past the whitespace a `]` ends the array and a
`,` leads to the next element; `none` if the model would be stuck or out of bounds. -/
def arrLoop (bs : List w8) : Nat → Nat → Option (List (List w8))
  | 0, _ => none
  | f + 1, k =>
    if (JsonScan.scanL (bs.drop k) true).1 = 0 then
      if bs[skipFrom bs (k + (JsonScan.scanL (bs.drop k) true).2)]? = some 93#8 then
        some [(bs.drop k).take (JsonScan.scanL (bs.drop k) true).2]
      else if bs[skipFrom bs (k + (JsonScan.scanL (bs.drop k) true).2)]? = some 44#8 then
        ((bs.drop k).take (JsonScan.scanL (bs.drop k) true).2 :: ·) <$>
          arrLoop bs f (skipFrom bs (k + (JsonScan.scanL (bs.drop k) true).2) + 1)
      else none
    else none

/-- **The elements of an array** as `unmarshalSlice` cuts them out (`none` if `bs`'s first value
byte is not `[`, or the model's loop would not finish). -/
def arrElems (bs : List w8) : Option (List (List w8)) :=
  if bs[leadSpace bs]? = some 91#8 then
    if bs[skipFrom bs (leadSpace bs + 1)]? = some 93#8 then some []
    else arrLoop bs bs.length (skipFrom bs (leadSpace bs + 1))
  else none

theorem leadSpace_takeWhile (l : List w8) : leadSpace l = (l.takeWhile JsonScan.spB).length := by
  unfold leadSpace
  simp only [isSpaceB_spB]

theorem skipFrom_eq (bs : List w8) (k : Nat) : skipFrom bs k = JsonScan.skipEnd bs k := by
  unfold skipFrom JsonScan.skipEnd
  rw [leadSpace_takeWhile]

theorem arrLoop_ok (bs : List w8) : ∀ (f k : Nat) (eOK : Bool), bs.length + 1 ≤ f + k →
    (JsonScan.goL (bs.drop k) k [91#8] 0 eOK true).1 = 0 →
    (eOK = false ∨ ∃ c r, bs.drop k = c :: r ∧ JsonScan.spB c = false ∧ c ≠ 93#8) →
    ∃ es, arrLoop bs f k = some es ∧ ∀ e ∈ es, JsonScan.scanL e true = (0, e.length) := by
  intro f
  induction f with
  | zero =>
    intro k eOK hf hD _
    rw [List.drop_eq_nil_of_le (by omega), JsonScan.goL_nil] at hD
    simp at hD
  | succ f ih =>
    intro k eOK hf hD hok
    obtain ⟨m, hm1, hm2, h0, h1⟩ :=
      JsonScan.goL_elem true [91#8] (by simp) _ (bs.drop k) rfl 0 k eOK hok hD
    have hs : JsonScan.scanL (bs.drop k) true = (0, m) := by
      unfold JsonScan.scanL; rw [h0]; simp
    have helem : JsonScan.scanL ((bs.drop k).take m) true = (0, ((bs.drop k).take m).length) := by
      rw [JsonScan.scanL_take _ m hs, List.length_take]
      congr 1; omega
    rw [h1, JsonScan.drop_drop'] at hD
    obtain ⟨c, r, hcr, hcase⟩ := JsonScan.goL_after true (bs.drop (k + m)) (k + m) hD
    have hk' : skipFrom bs (k + m) = k + m + ((bs.drop (k + m)).takeWhile JsonScan.spB).length := by
      rw [skipFrom_eq]; rfl
    have e1 : bs.drop (k + m + ((bs.drop (k + m)).takeWhile JsonScan.spB).length) = c :: r := by
      rw [← JsonScan.drop_drop']; exact hcr
    have hget := JsonScan.get_of_drop _ _ e1
    rcases hcase with ⟨rfl, -⟩ | ⟨rfl, h2⟩
    · refine ⟨[(bs.drop k).take m], ?_, ?_⟩
      · simp only [arrLoop, hs, hk', hget, eq_self_iff_true, if_true, ite_true, ↓reduceIte]
      · intro e he
        simp only [List.mem_singleton] at he
        subst he; exact helem
    · have hr : bs.drop (k + m + ((bs.drop (k + m)).takeWhile JsonScan.spB).length + 1) = r := by
        rw [← JsonScan.drop_drop', e1]; rfl
      rw [h2, ← hr] at hD
      obtain ⟨es, hes, hval⟩ := ih _ false (by omega) hD (Or.inl rfl)
      refine ⟨(bs.drop k).take m :: es, ?_, ?_⟩
      · simp only [arrLoop, hs, hk', hget, hes, eq_self_iff_true, if_true, ite_true, ↓reduceIte,
          show (some (44#8 : w8) = some 93#8) = False by simp,
          if_false, ite_false]
        rfl
      · intro e he
        rcases List.mem_cons.mp he with he | he
        · subst he; exact helem
        · exact hval e he

/-- **A valid array splits into its elements.** If the scan of `bs` with `eof` is Done and `bs`'s
first value byte is `[`: the first element's position (`skipFrom bs (leadSpace bs + 1)`) is in
bounds, and `arrElems bs` gives the elements, each of which scans whole. -/
theorem arr_split (bs : List w8) (hv : (JsonScan.scanL bs true).1 = 0)
    (h : bs[leadSpace bs]? = some 91#8) :
    skipFrom bs (leadSpace bs + 1) < bs.length ∧
      ∃ es, arrElems bs = some es ∧ ∀ e ∈ es, JsonScan.scanL e true = (0, e.length) := by
  have hi : leadSpace bs = JsonScan.skipEnd bs 0 := by
    rw [← skipFrom_eq]; simp [skipFrom]
  have hk := skipFrom_eq bs (leadSpace bs + 1)
  generalize hK : skipFrom bs (leadSpace bs + 1) = k at hk ⊢
  -- the scan up to the first element
  have hD : (JsonScan.goL (bs.drop k) k [91#8] 0 true true).1 = 0 := by
    unfold JsonScan.scanL at hv
    have e0 := JsonScan.goL_skip bs 0 [] 0 false true
    simp only [List.drop_zero] at e0
    rw [e0, ← hi, JsonScan.drop_cons_of bs _ _ h,
      JsonScan.goL_open (leadSpace bs) [] false true 91#8 _ (Or.inl rfl) (by simp)] at hv
    simp only [if_neg (show (91#8 : w8) ≠ 123#8 by decide)] at hv
    rw [JsonScan.goL_skip bs (leadSpace bs + 1), ← hk] at hv
    exact hv
  have hkl : k < bs.length := by
    apply Classical.byContradiction
    intro hge
    rw [List.drop_eq_nil_of_le (by omega), JsonScan.goL_nil] at hD
    simp at hD
  refine ⟨hkl, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, bs[k]? = some c := ⟨bs[k], List.getElem?_eq_getElem hkl⟩
  have hsp : JsonScan.spB c = false := JsonScan.skipEnd_ns bs _ c (by rw [← hk]; exact hc)
  unfold arrElems
  rw [if_pos h, hK]
  by_cases h93 : c = 93#8
  · subst h93
    refine ⟨[], by rw [if_pos hc], by simp⟩
  · rw [if_neg (show ¬ bs[k]? = some 93#8 by rw [hc]; simp [h93])]
    have hk1 : 1 ≤ k := by rw [← hK]; unfold skipFrom; omega
    exact arrLoop_ok bs bs.length k true (by omega) hD
      (Or.inr ⟨c, bs.drop (k + 1), JsonScan.drop_cons_of bs k c hc, hsp, h93⟩)

end encoding.json
end Perennial

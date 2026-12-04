/-
Pure facts for the proof of `unmarshalSlice` (the encoding/json model's slice route): one step of
the model's loop (`arrLoop_step`: the element scanned whole, then `]` ends the array or `,` leads to
the next element), and an element taken whole is one valid JSON value (`elem_valid`). A defs module.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.ArrElems
public import Net.Proof.models_lab.jsoncodec.Scan.Bounds

@[expose] public section

noncomputable section

namespace Perennial

namespace encoding.json

/-- The scanner's status is 0, 1 or 2 (Done, More, Error). -/
theorem goL_st (eof : Bool) : ∀ (n : Nat) (cs : List w8), cs.length = n →
    ∀ (i : Nat) (stk : List w8) (st : Nat) (eOK : Bool),
    (JsonScan.goL cs i stk st eOK eof).1 ≤ 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cs hn i stk st eOK
    rcases cs with _ | ⟨c, r⟩
    · rw [JsonScan.goL_nil]; simp
    rw [JsonScan.goL.eq_def]
    simp only [List.length_cons] at hn ⊢
    have IH : ∀ (cs' : List w8), cs'.length < n → ∀ i' stk' st' eOK',
        (JsonScan.goL cs' i' stk' st' eOK' eof).1 ≤ 2 :=
      fun cs' h i' stk' st' eOK' => ih cs'.length h cs' rfl i' stk' st' eOK'
    have hs := JsonScan.scalarL_st (c :: r) i (eof && stk.isEmpty)
    have hstr := JsonScan.strL_st r (i + 1)
    generalize JsonScan.scalarL (c :: r) i (eof && stk.isEmpty) = P at *
    generalize JsonScan.strL r (i + 1) = Q at *
    repeat' split
    all_goals first
      | omega
      | exact IH r (by omega) _ _ _ _
      | exact IH _ (by simp; omega) _ _ _ _
      | skip

/-- `jsoncodec.Scan`'s Done as a word is Done. -/
theorem scanF_done {bs : List w8} {eof : Bool} (h : (JsonScan.scanF bs eof).1 = W64 0) :
    (JsonScan.scanL bs eof).1 = 0 := by
  have hst := goL_st eof bs.length bs rfl 0 [] 0 false
  unfold JsonScan.scanF at h
  unfold JsonScan.scanL at h ⊢
  generalize (JsonScan.goL bs 0 [] 0 false eof).1 = n at h hst ⊢
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · rfl
  · simp at h
  · simp at h

/-- **One step of `unmarshalSlice`'s loop**: from an element's start `k`, its scan is Done at
`k + m`, and past the whitespace there a `]` ends the array (the element is the last) or a `,` leads
to the rest from the byte after it. -/
theorem arrLoop_step {bs : List w8} {f k : Nat} {rest : List (List w8)}
    (h : arrLoop bs f k = some rest) :
    ∃ f' m, f = f' + 1 ∧ JsonScan.scanL (bs.drop k) true = (0, m) ∧
      ((bs[skipFrom bs (k + m)]? = some 93#8 ∧ rest = [(bs.drop k).take m]) ∨
       (bs[skipFrom bs (k + m)]? = some 44#8 ∧ ∃ rest',
          arrLoop bs f' (skipFrom bs (k + m) + 1) = some rest' ∧
          rest = (bs.drop k).take m :: rest')) := by
  cases f with
  | zero => simp [arrLoop] at h
  | succ f' =>
    refine ⟨f', (JsonScan.scanL (bs.drop k) true).2, rfl, ?_⟩
    unfold arrLoop at h
    by_cases h1 : (JsonScan.scanL (bs.drop k) true).1 = 0
    · rw [if_pos h1] at h
      refine ⟨Prod.ext h1 rfl, ?_⟩
      generalize (JsonScan.scanL (bs.drop k) true).2 = m at h ⊢
      by_cases h2 : bs[skipFrom bs (k + m)]? = some 93#8
      · rw [if_pos h2] at h
        exact Or.inl ⟨h2, (Option.some.inj h).symm⟩
      · rw [if_neg h2] at h
        by_cases h3 : bs[skipFrom bs (k + m)]? = some 44#8
        · rw [if_pos h3] at h
          cases hr : arrLoop bs f' (skipFrom bs (k + m) + 1) with
          | none => rw [hr] at h; simp at h
          | some r' =>
            rw [hr] at h
            exact Or.inr ⟨h3, r', rfl, (Option.some.inj h).symm⟩
        · rw [if_neg h3] at h; simp at h
    · rw [if_neg h1] at h; simp at h

/-- An element whose own scan is Done at its end is one valid JSON value. -/
theorem elem_valid {e : List w8} (h : JsonScan.scanL e true = (0, e.length))
    (hl : e.length < 2 ^ 64) : models_lab.jsoncodec.jsonValid JsonScan.scanF e := by
  have hu : uint.nat (W64 (e.length : Int)) = e.length := by
    word
  unfold models_lab.jsoncodec.jsonValid JsonScan.scanF
  rw [h]
  refine ⟨rfl, ?_, ?_⟩
  · show uint.nat (W64 ((e.length : Nat) : Int)) ≤ e.length
    exact Nat.le_of_eq hu
  · intro c hc
    rw [show uint.nat (W64 ((e.length : Nat) : Int)) = e.length from hu, List.drop_length] at hc
    simp at hc

/-- The model's loop's element: `data[k:k+m]` is `(bs.drop k).take m`. -/
theorem sub_elem (bs : List w8) (k m : Nat) : subslice k (k + m) bs = (bs.drop k).take m :=
  (subslice_take_drop' k m bs).symm

/-- The slot after the decoded pointers, in the slice's nil capacity, set to the next element's. -/
theorem slots_set {A : Type} (z : A) (los : List (A × Bool)) (r : Nat) (hr : 0 < r) (lo : A × Bool) :
    (los.map Prod.fst ++ List.replicate r z).set los.length lo.1 =
      (los ++ [lo]).map Prod.fst ++ List.replicate (r - 1) z := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [List.set_append_right _ _ (by simp), List.length_map, Nat.sub_self, List.replicate_succ,
    List.set_cons_zero, List.map_append, List.append_assoc]
  simp

theorem slots_get {A : Type} (z : A) (los : List (A × Bool)) (r : Nat) (hr : 0 < r) :
    (los.map Prod.fst ++ List.replicate r z)[los.length]? = some z := by
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.sub_self]
  rw [List.getElem?_replicate]; simp [hr]

end encoding.json
end Perennial

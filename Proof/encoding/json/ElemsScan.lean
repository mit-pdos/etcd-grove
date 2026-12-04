/-
`jsoncodec.Scan` (`JsonScan.scanF`, the scanner every generated `JSONModelScan` method calls) meets
the element routes' premise on the scanner: it finds a value only in bytes with a byte that is not
whitespace (`scanNonSpace`). Pure.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.Elems
public import Net.Proof.models_lab.jsoncodec.Scan.Idx

@[expose] public section

noncomputable section

namespace Perennial

namespace encoding.json

theorem takeWhile_mem_pred {p : w8 → Bool} : ∀ {l : List w8} {x : w8}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: l, x, h => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ha
      · exact takeWhile_mem_pred h
    · rw [List.takeWhile_cons_of_neg ha] at h; simp at h

theorem isSpaceB_spB (c : w8) : isSpaceB c = JsonScan.spB c := by
  simp [isSpaceB, JsonScan.spB]

/-- On whitespace alone `Scan` returns More (1), never Done. -/
theorem scanNonSpace_scanF : scanNonSpace JsonScan.scanF := by
  intro bs h
  apply Classical.byContradiction
  intro hge
  have hle : leadSpace bs ≤ bs.length := by
    unfold leadSpace; exact List.IsPrefix.length_le (List.takeWhile_prefix _)
  have heq : bs.takeWhile (fun c => isSpaceB c) = bs :=
    (List.takeWhile_prefix _).eq_of_length (by unfold leadSpace at hle hge; omega)
  have hall : ∀ c ∈ bs, JsonScan.spB c = true := by
    intro c hc
    rw [← heq] at hc
    rw [← isSpaceB_spB]
    exact takeWhile_mem_pred hc
  have hs : JsonScan.scanL bs true = (1, bs.length) := by
    unfold JsonScan.scanL
    have := JsonScan.goL_spaces' bs [] hall 0 [] 0 false true
    rw [List.append_nil] at this
    rw [this]
    simp [JsonScan.goL]
  simp only [JsonScan.scanF, hs] at h
  exact absurd h (by decide)

/-- An object's JSON (first byte `{`) is not `null` to `isNull`. -/
theorem isNullB_brace (r : List w8) : isNullB (123#8 :: r) = false := by
  have hl : leadSpace (123#8 :: r) = 0 := by
    simp [leadSpace, List.takeWhile_cons, isSpaceB]
  simp only [isNullB, hl, List.getElem?_cons_zero, Option.some.injEq]
  decide

end encoding.json
end Perennial

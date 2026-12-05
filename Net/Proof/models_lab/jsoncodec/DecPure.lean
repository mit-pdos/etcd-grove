/-
**The decoding helpers of `models.lab/jsoncodec` as partial functions of the input** (#85 hashkv2,
2026-12-04): `dAt` (`At`), `dEnd` (`ValueEnd`), `dEmpty` (`Empty`), `dNext` (`Next`), `dMem`
(`Member`), positions as `Nat`, each `none` outside its spec's premises (`Net/Spec/models_lab/
jsoncodec/`), `some r` where the helper returns `r`. A generated decoder's pure transcription is
written over them (`etcdserverpb.hkvDec`), and `ObjWalk.lean` proves they are `some` at every step of
the walk over a valid JSON object. Generic (no Go type's); membership's `JsonDecMemberT.lean` has
the same definitions under its own names (`membership.jAt`, ...), written first. Pure.
-/
module

public import Net.Proof.models_lab.jsoncodec.Scan.Idx
public import Net.Proof.models_lab.jsoncodec.Unquote

@[expose] public section

noncomputable section

namespace Perennial
namespace models_lab.jsoncodec

/-- `At(b, i)`: the first index after the whitespace at `i`, and its byte. -/
def dAt (bs : List w8) (i : Nat) : Option (Nat × w8) :=
  if i ≤ bs.length then (bs[JsonScan.skipEnd bs i]?).map fun c => (JsonScan.skipEnd bs i, c)
  else none

/-- `ValueEnd(b, j)`: the index after the complete value at `j`. -/
def dEnd (bs : List w8) (j : Nat) : Option Nat :=
  if j ≤ bs.length ∧ (JsonScan.scanL (bs.drop j) true).1 = 0 then
    some (j + (JsonScan.scanL (bs.drop j) true).2)
  else none

/-- `Empty(b, j)` at an opening bracket: whether the container closes right away, the index after. -/
def dEmpty (bs : List w8) (j : Nat) : Option (Bool × Nat) :=
  if j < bs.length then
    (bs[JsonScan.skipEnd bs (j + 1)]?).map fun c =>
      if c = W8 93 ∨ c = W8 125 then (true, JsonScan.skipEnd bs (j + 1) + 1) else (false, j + 1)
  else none

/-- `Next(b, k)`: whether a `,` follows, and the index after that byte. -/
def dNext (bs : List w8) (k : Nat) : Option (Bool × Nat) :=
  (dAt bs k).map fun jc => (decide (jc.2 = W8 44), jc.1 + 1)

/-- `Member(b, k)`: the key's contents and the index after the byte after it (the colon). -/
def dMem (bs : List w8) (k : Nat) : Option (List w8 × Nat) :=
  if k ≤ bs.length ∧ bs[JsonScan.skipEnd bs k]? = some (W8 34) ∧
      unqEnd bs (JsonScan.skipEnd bs k + 1) < bs.length then
    some (unqFrom bs (JsonScan.skipEnd bs k + 1),
      JsonScan.skipEnd bs (unqEnd bs (JsonScan.skipEnd bs k + 1) + 1) + 1)
  else none

/-! ## Inversion lemmas -/

theorem dAt_some {bs : List w8} {i j : Nat} {c : w8} (h : dAt bs i = some (j, c)) :
    i ≤ bs.length ∧ j = JsonScan.skipEnd bs i ∧ bs[JsonScan.skipEnd bs i]? = some c ∧
      j < bs.length := by
  unfold dAt at h
  split at h
  · rename_i hi
    cases hc : bs[JsonScan.skipEnd bs i]? with
    | none => rw [hc] at h; cases h
    | some c' =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hi, rfl, rfl, (List.getElem?_eq_some_iff.mp hc).1⟩
  · cases h

theorem dEnd_some {bs : List w8} {j k : Nat} (h : dEnd bs j = some k) :
    j ≤ bs.length ∧ (JsonScan.scanL (bs.drop j) true).1 = 0 ∧
      k = j + (JsonScan.scanL (bs.drop j) true).2 := by
  unfold dEnd at h
  split at h
  · rename_i hh; cases h; exact ⟨hh.1, hh.2, rfl⟩
  · cases h

theorem dEmpty_some {bs : List w8} {j k : Nat} {e : Bool} (h : dEmpty bs j = some (e, k)) :
    j < bs.length ∧ ∃ c, bs[JsonScan.skipEnd bs (j + 1)]? = some c ∧
      (if c = W8 93 ∨ c = W8 125 then (true, JsonScan.skipEnd bs (j + 1) + 1) else (false, j + 1)) =
        (e, k) := by
  unfold dEmpty at h
  split at h
  · rename_i hj
    cases hc : bs[JsonScan.skipEnd bs (j + 1)]? with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨hj, c, rfl, h⟩
  · cases h

theorem dNext_some {bs : List w8} {k k2 : Nat} {more : Bool} (h : dNext bs k = some (more, k2)) :
    ∃ c, k ≤ bs.length ∧ bs[JsonScan.skipEnd bs k]? = some c ∧ more = decide (c = W8 44) ∧
      k2 = JsonScan.skipEnd bs k + 1 ∧ JsonScan.skipEnd bs k < bs.length := by
  unfold dNext at h
  cases ha : dAt bs k with
  | none => rw [ha] at h; cases h
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [ha] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hi, rfl, hc, hj⟩ := dAt_some ha
    exact ⟨c, hi, hc, h.1.symm, h.2.symm, hj⟩

theorem dMem_some {bs : List w8} {k k1 : Nat} {key : List w8} (h : dMem bs k = some (key, k1)) :
    k ≤ bs.length ∧ bs[JsonScan.skipEnd bs k]? = some (W8 34) ∧
      unqEnd bs (JsonScan.skipEnd bs k + 1) < bs.length ∧
      key = unqFrom bs (JsonScan.skipEnd bs k + 1) ∧
      k1 = JsonScan.skipEnd bs (unqEnd bs (JsonScan.skipEnd bs k + 1) + 1) + 1 := by
  unfold dMem at h
  split at h
  · rename_i hh
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hh.1, hh.2.1, hh.2.2, h.1.symm, h.2.symm⟩
  · cases h

end models_lab.jsoncodec
end Perennial

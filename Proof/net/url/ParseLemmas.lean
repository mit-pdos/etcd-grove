/-
Pure facts about `url.Parse`'s model (`Proof/net/url/ParseDefs.lean`) that its proofs use: a scheme
`getScheme` returns is ASCII letters, digits, `+`, `-` and `.`, so Go's `strings.ToLower` of it is
`lowerAscii` of it (`toLower_scheme`, through `Spec/strings/ToLower.lean`'s `lowersTo`).
-/
module

public import Proof.net.url.ParseDefs
public import Proof.strings.Lower

@[expose] public section

noncomputable section

namespace Perennial

namespace net.url

/-- A byte a scheme may hold. -/
def schemeByte (b : w8) : Prop := isLetter b = true ∨ isSchemeRest b = true

private theorem getSchemeAux_scheme (raw : GoString) :
    ∀ (cs : List w8) (i : Nat), cs = raw.drop i → (∀ b ∈ raw.take i, schemeByte b) →
      ∀ sch rest, getSchemeAux raw i cs = some (sch, rest) → ∀ b ∈ sch, schemeByte b
  | [], i, _, _, sch, rest, h => by
    simp only [getSchemeAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; simp
  | c :: cs, i, hcs, hpre, sch, rest, h => by
    have hc : raw[i]? = some c := by
      rw [← List.head?_drop, ← hcs]; rfl
    have hcs' : cs = raw.drop (i + 1) := by
      rw [← List.drop_drop, ← hcs]; rfl
    have hpre' : schemeByte c → ∀ b ∈ raw.take (i + 1), schemeByte b := by
      intro hcb b hb
      rw [List.take_add_one, hc] at hb
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hpre b hb
      · exact hcb
    unfold getSchemeAux at h
    split at h
    · exact getSchemeAux_scheme raw cs (i + 1) hcs' (hpre' (Or.inl (by assumption))) sch rest h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; simp
      · exact getSchemeAux_scheme raw cs (i + 1) hcs' (hpre' (Or.inr (by assumption))) sch rest h
    split at h
    · split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hpre
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; simp

/-- The scheme `getScheme` returns holds only scheme bytes. -/
theorem getSchemeF_scheme (raw sch rest : GoString) (h : getSchemeF raw = some (sch, rest)) :
    ∀ b ∈ sch, schemeByte b :=
  getSchemeAux_scheme raw raw 0 (by simp) (by simp) sch rest h

private theorem schemeByte_nat (b : w8) (h : schemeByte b) :
    (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨ (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨
      b.toNat = 43 ∨ b.toNat = 45 ∨ b.toNat = 46 := by
  have hz : uint.Z b = (b.toNat : Int) := rfl
  unfold schemeByte isLetter isSchemeRest at h
  simp only [decide_eq_true_eq, hz] at h
  rcases h with (h | h) | (h | h | h | h)
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · subst h; simp
  · subst h; simp
  · subst h; simp

private theorem lowerByte_ascii (b : w8) (h : schemeByte b) :
    lowerByte b < W8 128 ∧ ¬ (W8 65 ≤ lowerByte b ∧ lowerByte b ≤ W8 90) := by
  have h' := schemeByte_nat b h
  unfold lowerByte
  split
  · refine ⟨by bv_omega, fun hh => by bv_omega⟩
  · refine ⟨by bv_omega, fun hh => by bv_omega⟩

private theorem lowerByte_alt (b : w8) (h : schemeByte b) :
    [b] ∈ EtcdGrove.strings.lowerAlts (lowerByte b) := by
  have h' := schemeByte_nat b h
  unfold EtcdGrove.strings.lowerAlts
  by_cases hu : W8 65 ≤ b ∧ b ≤ W8 90
  · have hl : lowerByte b = b + W8 32 := by unfold lowerByte; rw [if_pos hu]
    rw [hl]
    have h1 : W8 97 ≤ b + W8 32 ∧ b + W8 32 ≤ W8 122 := by constructor <;> bv_omega
    have h2 : b + W8 32 - W8 32 = b := by bv_omega
    rw [if_pos h1, h2]
    simp
  · have hl : lowerByte b = b := by unfold lowerByte; rw [if_neg hu]
    rw [hl]; exact List.mem_cons_self

private theorem lowersTo_lowerAscii (s : GoString) (h : ∀ b ∈ s, schemeByte b) :
    EtcdGrove.strings.lowersTo s (lowerAscii s) = true := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [lowerAscii, List.map_cons] at *
    unfold EtcdGrove.strings.lowersTo
    rw [List.any_eq_true]
    refine ⟨[b], lowerByte_alt b (h b List.mem_cons_self), ?_⟩
    simp only [List.isPrefixOf, beq_self_eq_true, Bool.and_self,
      List.length_singleton, List.drop_succ_cons, List.drop_zero, Bool.true_and]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **Go's `strings.ToLower` of a scheme is `lowerAscii` of it**: by `ToLower.spec`'s post, for a
string of scheme bytes. -/
theorem toLower_scheme (s r : GoString) (h : ∀ b ∈ s, schemeByte b)
    (hr : ∀ w : GoString, EtcdGrove.strings.lowerWord w →
      (r = w ↔ EtcdGrove.strings.lowersTo s w = true)) : r = lowerAscii s := by
  refine (hr (lowerAscii s) ?_).2 (lowersTo_lowerAscii s h)
  intro b hb
  simp only [lowerAscii, List.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact lowerByte_ascii a (h a ha)

private theorem getSchemeAux_rest (raw : GoString) :
    ∀ (cs : List w8) (i : Nat) (sch rest : GoString),
      getSchemeAux raw i cs = some (sch, rest) → rest.length ≤ raw.length
  | [], i, sch, rest, h => by
    simp only [getSchemeAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact Nat.le_refl _
  | c :: cs, i, sch, rest, h => by
    unfold getSchemeAux at h
    split at h
    · exact getSchemeAux_rest raw cs (i + 1) sch rest h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact Nat.le_refl _
      · exact getSchemeAux_rest raw cs (i + 1) sch rest h
    split at h
    · split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact Nat.le_refl _

/-- What follows the scheme is no longer than the URL. -/
theorem getSchemeF_rest_length (raw sch rest : GoString) (h : getSchemeF raw = some (sch, rest)) :
    rest.length ≤ raw.length :=
  getSchemeAux_rest raw raw 0 sch rest h

/-- `strings.Count` of a one-byte separator is at most the length. -/
theorem count_single_le (s : GoString) (c : w8) : strings.count s [c] ≤ s.length := by
  unfold strings.count
  simp only [reduceCtorEq, ↓reduceIte]
  rw [strings.countOcc_single c s.length s (Nat.le_refl _)]
  exact List.count_le_length

theorem lowerAscii_eq_nil (s : GoString) : lowerAscii s = [] ↔ s = [] := by
  simp [lowerAscii]

end net.url

end Perennial

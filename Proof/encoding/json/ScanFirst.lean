module

public import Proof.encoding.json.SliceLoop
public import Proof.encoding.json.ScanTake

@[expose] public section

namespace JsonScan
open Perennial

/-- If a scan succeeds, rebasing its cursor and setting the end-of-input
flag preserves success and the number of consumed bytes. The flag can
only affect the scanner when its stack is empty and it sees a scalar. -/
theorem goL_done_rebase (d : Nat) : ∀ (n : Nat) (cs : List w8), cs.length = n →
    ∀ (i : Nat) (stk : List w8) (st : Nat) (eOK eof : Bool) (m : Nat),
    goL cs (i + d) stk st eOK eof = (0, m) →
    ∃ k, goL cs i stk st eOK true = (0, k) ∧ m = k + d := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cs hn i stk st eOK eof m h
    rcases cs with _ | ⟨c, r⟩
    · rw [goL_nil] at h; cases h
    have hc : i + d + 1 = i + 1 + d := by omega
    have hd (j : Nat) : j + d - (i + d) = j - i := by omega
    have IH (l : List w8) (hl : l.length < n) := ih _ hl l rfl
    rw [goL.eq_def] at h ⊢
    simp only [hc, strL_shift d r (i + 1), scalarL_shift _ i d, hd] at h
    simp only [List.length_cons] at hn
    simp only
    -- Inside a container both runs pass false to the scalar scanner.
    cases stk <;> simp only [List.isEmpty_cons, List.isEmpty_nil, Bool.and_true, Bool.and_false] at h ⊢
    all_goals
      repeat' first
        | exact IH r (by omega) _ _ _ _ _ _ h
        | exact IH (r.drop _) (by simp; omega) _ _ _ _ _ _ h
        | exact ⟨i + 1, rfl, (congrArg Prod.snd h).symm⟩
        | exact False.elim (by have he := congrArg Prod.fst h; change (2 : Nat) = 0 at he; cases he)
        | (split at h <;> rename_i hcond <;> try simp only [hcond, ↓reduceIte])
    all_goals try exact False.elim (hcond (congrArg Prod.fst h))
    all_goals try contradiction
    -- Only a completed top-level scalar remains.
    have hs : (scalarL (c :: r) i eof).1 = 0 := Classical.byContradiction (by assumption)
    have eq : scalarL (c :: r) i true = scalarL (c :: r) i eof := by
      cases eof
      · exact scalarL_eof _ _ hs
      · rfl
    simp only [Bool.false_eq_true, ↓reduceIte, eq, hs, ne_eq, not_true_eq_false]
    exact ⟨_, rfl, (congrArg Prod.snd h).symm⟩

end JsonScan

namespace Perennial.encoding.json
open JsonScan

/-- readValue gives the decoder precisely the scanned value without
leading whitespace. A second value or trailing junk may still follow. -/
theorem readValue_valid (bs : List w8) (eof : Bool)
    (hl : bs.length < 2 ^ 63) (hs : (scanF bs eof).1 = W64 0) :
    leadSpace bs < uint.nat (scanF bs eof).2 ∧
    uint.nat (scanF bs eof).2 ≤ bs.length ∧
    models_lab.jsoncodec.jsonValid scanF (subslice (leadSpace bs) (uint.nat (scanF bs eof).2) bs) := by
  have hd := scanF_done hs
  have hb := scanL_le bs eof
  have hw : uint.nat (scanF bs eof).2 = (scanL bs eof).2 := by
    unfold scanF
    simp only
    word
  rw [hw]
  generalize h : scanL bs eof = p at hd hb ⊢
  obtain ⟨st, m⟩ := p
  change st = 0 at hd
  subst st
  change m ≤ bs.length at hb
  have hi : leadSpace bs = skipEnd bs 0 := by
    rw [← skipFrom_eq]; simp [skipFrom]
  have h0 := goL_skip bs 0 [] 0 false eof
  simp only [List.drop_zero, ← hi] at h0
  unfold scanL at h
  rw [h0] at h
  obtain ⟨k, hk, hm⟩ := goL_done_rebase (leadSpace bs) _ (bs.drop (leadSpace bs)) rfl
    0 [] 0 false eof m (by rw [Nat.zero_add]; exact h)
  have hk' : scanL (bs.drop (leadSpace bs)) true = (0, k) := hk
  have hp := goL_lo true _ _ rfl 0 [] 0 false (by rw [hk])
  rw [hk] at hp
  simp only at hp ⊢
  refine ⟨by omega, hb, ?_⟩
  rw [show m = leadSpace bs + k by omega, sub_elem]
  have hlen : ((bs.drop (leadSpace bs)).take k).length = k := by simp; omega
  apply elem_valid
  · rw [hlen]; exact scanL_take _ _ hk'
  · omega

/-- The first readValue starts at position zero. Its slice indices are
signed, although Scan returns the end as a uint64. -/
theorem firstValue_slice (bs : List w8) (eof : Bool) (len endPos : w64)
    (hlen : bs.length = sint.nat len ∧ 0 ≤ sint.Z len)
    (hs : scanF bs eof = (W64 0, endPos)) :
    let start := W64 (leadSpace bs : Int)
    0 ≤ sint.Z start ∧ sint.Z start < sint.Z endPos ∧ sint.Z endPos ≤ sint.Z len ∧
    models_lab.jsoncodec.jsonValid scanF (subslice (sint.nat start) (sint.nat endPos) bs) := by
  have hlen' : bs.length < 2 ^ 63 := by word
  have hv := readValue_valid bs eof hlen' (by rw [hs])
  rw [hs] at hv
  obtain ⟨hstart, hend, hvalid⟩ := hv
  change leadSpace bs < uint.nat endPos at hstart
  change uint.nat endPos ≤ bs.length at hend
  have hu : sint.nat endPos = uint.nat endPos := by word
  have hsi : sint.nat (W64 (leadSpace bs : Int)) = leadSpace bs := by word
  refine ⟨by word, by word, by word, ?_⟩
  rw [hu, hsi]
  exact hvalid

end Perennial.encoding.json

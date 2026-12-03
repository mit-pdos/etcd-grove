/-
When `url.Parse.spec`'s premise `parseOk` holds (`Proof/net/url/ParseDefs.lean`): the model excludes
only branches of `parseAuthority` (an IP-literal host, an `http`/`https` host of two colons or more),
which `parse` reaches only for a rest starting with `//`. So `parseOk` holds of every URL whose first
byte is a digit (no scheme, no authority: `parseOk_digit`), and of `passthrough:///a` for every `a`
without `#` or `?` (an empty authority: `parseOk_passthrough`), the two forms of grpc's dial targets
(`Proof/google_golang_org/grpc/ParseOkDial.lean`).
-/
module

public import Proof.net.url.ParseDefs

@[expose] public section

noncomputable section

namespace Perennial

namespace net.url

theorem withPath_not_excluded (r : URLRec) (rest : GoString) :
    (withPath r rest).isExcluded = false := by
  unfold withPath; split <;> rfl

/-- `parse` after the query split reaches `parseAuthority` only for a rest starting with `//`. -/
theorem parseRest_not_excluded (sch : GoString) (q : GoString × GoString × Bool)
    (h : ¬ go!"//" <+: q.1) : (parseRest sch q).isExcluded = false := by
  unfold parseRest
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rename_i h3; exact absurd h3.2 h
  · exact withPath_not_excluded _ _

/-- The fragment does not matter. -/
theorem parseOk_of_parseF (raw : GoString)
    (h : (parseF (internal.stringslite.cut raw go!"#").1).isExcluded = false) : parseOk raw := by
  unfold parseOk parseURL
  dsimp only
  cases hF : parseF (internal.stringslite.cut raw go!"#").1 with
  | ok r =>
    simp only [URes.bind]
    split
    · rfl
    · split <;> rfl
  | err => rfl
  | excluded => rw [hF] at h; exact h

theorem cut_fst_prefix (s sep : GoString) : (internal.stringslite.cut s sep).1 <+: s := by
  unfold internal.stringslite.cut
  dsimp only
  split
  · exact List.take_prefix _ _
  · exact List.prefix_refl _

theorem queryOf_fst_prefix (s : GoString) : (queryOf s).1 <+: s := by
  unfold queryOf
  split
  · exact List.dropLast_prefix _
  · exact cut_fst_prefix _ _

/-- A digit is not a scheme's first byte. -/
private theorem getSchemeF_digit (b : w8) (t : GoString) (hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    getSchemeF (b :: t) = some ([], b :: t) := by
  have hz : uint.Z b = (b.toNat : Int) := rfl
  have h1 : isLetter b = false := by
    simp only [isLetter, hz, decide_eq_false_iff_not]; omega
  have h2 : isSchemeRest b = true := by
    simp only [isSchemeRest, hz, decide_eq_true_eq]; left; omega
  simp [getSchemeF, getSchemeAux, h1, h2]

/-- **Every URL whose first byte is a digit is `parseOk`**: it has no scheme, so no authority. -/
theorem parseOk_digit (b : w8) (t : GoString) (hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    parseOk (b :: t) := by
  apply parseOk_of_parseF
  have hpre := cut_fst_prefix (b :: t) go!"#"
  generalize (internal.stringslite.cut (b :: t) go!"#").1 = x at hpre ⊢
  have hnot : ∀ y, y <+: x → ¬ go!"//" <+: y := by
    intro y hy h2
    have := (h2.trans hy).trans hpre
    simp only [List.cons_prefix_cons] at this
    have hb' := this.1
    subst hb'
    simp at hb
  unfold parseF
  split
  · rfl
  split
  · rfl
  have hsch : getSchemeF x = some ([], x) := by
    cases x with
    | nil => rfl
    | cons c u =>
      have hc : c = b := (List.cons_prefix_cons.1 hpre).1
      subst hc
      exact getSchemeF_digit c u hb
  rw [hsch]
  exact parseRest_not_excluded _ _ (hnot _ (queryOf_fst_prefix x))

private theorem not_mem_prefix_drop (s : GoString) (c : w8) (hs : c ∉ s) :
    ∀ j, ¬ [c] <+: s.drop j := by
  intro j h
  apply hs
  have := h.subset (List.mem_singleton_self c)
  exact List.mem_of_mem_drop this

/-- **`passthrough:///a` is `parseOk`** for `a` without `#` or `?`: its authority is empty. -/
theorem parseOk_passthrough (a : GoString) (h35 : W8 35 ∉ a) (h63 : W8 63 ∉ a) :
    parseOk (go!"passthrough:///" ++ a) := by
  apply parseOk_of_parseF
  have hcut : ∀ c : w8, c ∉ go!"passthrough:///" → c ∉ a →
      internal.stringslite.cut (go!"passthrough:///" ++ a) [c] =
        (go!"passthrough:///" ++ a, [], false) := by
    intro c h1 h2
    unfold internal.stringslite.cut
    rw [internal.bytealg.index_eq_neg _ _ (not_mem_prefix_drop _ c
      (by rw [List.mem_append]; exact fun h => h.elim h1 h2))]
    rfl
  have h35' : (35#8 : w8) ∉ a := h35
  have h63' : (63#8 : w8) ∉ a := h63
  rw [hcut (35#8) (by decide) h35']
  dsimp only
  unfold parseF
  split
  · rfl
  split
  · rfl
  have hsch : getSchemeF (go!"passthrough:///" ++ a) = some (go!"passthrough", go!"///" ++ a) := by
    simp (config := { decide := true }) [getSchemeF, getSchemeAux, isLetter, isSchemeRest]
  rw [hsch]
  have hq : queryOf (go!"///" ++ a) = (go!"///" ++ a, [], false) := by
    unfold queryOf
    rw [if_neg]
    · have : internal.stringslite.cut (go!"///" ++ a) [63#8] = (go!"///" ++ a, [], false) := by
        unfold internal.stringslite.cut
        rw [internal.bytealg.index_eq_neg _ _ (not_mem_prefix_drop _ (63#8)
          (by rw [List.mem_append]; exact fun h => h.elim (by decide) h63'))]
        rfl
      simp only [this]
    · rintro ⟨hs, -⟩
      have := hs.subset (List.mem_singleton_self _)
      simp only [List.mem_append] at this
      rcases this with h | h
      · revert h; decide
      · exact h63' h
  dsimp only
  rw [hq]
  unfold parseRest
  dsimp only
  rw [if_neg (by simp), if_neg (by simp),
    if_pos ⟨Or.inl (by simp [lowerAscii]), by simp⟩]
  have hidx : internal.bytealg.index (List.drop 2 (go!"///" ++ a)) go!"/" = 0 :=
    internal.bytealg.index_eq_of _ _ 0 (by simp) (by intro j hj; omega)
  rw [hidx]
  simp only [show (0 : Int) ≤ 0 from Int.le_refl 0, ↓reduceIte, Int.toNat_zero, List.take_zero]
  have hA : (parseAuthorityF (lowerAscii go!"passthrough") []).isExcluded = false := by
    have h1 : strings.lastIndex [] go!"@" = -1 := by decide
    have h2 : strings.lastIndex [] go!"[" = -1 := by decide
    have h3 : internal.bytealg.index [] go!":" = -1 := by decide
    unfold parseAuthorityF parseHostF
    simp only [h1, h2, h3]
    unfold hostTail
    split <;> rfl
  cases h : parseAuthorityF (lowerAscii go!"passthrough") [] with
  | ok uh => exact withPath_not_excluded _ _
  | err => rfl
  | excluded => rw [h] at hA; exact hA

end net.url

end Perennial

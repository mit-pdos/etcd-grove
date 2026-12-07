/-
Lean-first (no Rocq counterpart).

# txnwork: the pure lemmas of `Model`'s proof

- `step` against the model's one operation (`stepL_sound`, `stepL_complete`: `stepL`'s three cases
  are `TStep.ok`/`errW`/`errR`, up to the order of the pending inputs), and the bound it keeps
  (`stepL_bounded`);
- `Step`'s loops (`stepAllL`, `mem_stepAllL`, `sorted_foldl_stepOneL`, `stepAllL_bounded`) on
  the candidates (the state itself for an error, `err_complete`; `closure`'s up to the answer's
  revision otherwise, `ok_complete`): the result represents `tpost` (`step_lazy_ok`), empty only
  when `tpost` is (`reachOf_nonempty`), so `Step`'s verdict and next state are the model's
  (`step_result`);
- `Init`'s configuration (`bounded_gInit`, `gok_init`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CloLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.anishathalye.porcupine.Theory
open Classical

section pure
variable [GooseExts]

/-! ## Answers -/

theorem ansOf_err (y : OutM) : ansOf y = .err ↔ y.err = true := by
  unfold ansOf; split <;> simp_all

theorem ansOf_ok {y o : OutM} (h : ansOf y = .ok o) : y.err = false ∧ y = o := by
  unfold ansOf at h; split at h
  · cases h
  · next he => cases h; exact ⟨by simpa using he, rfl⟩

/-! ## `step` -/

/-! ## `insertPend` -/

/-- `insertPend`'s loop stops at `pendIdx`: every input before `j` is below `x`, and `j` is the
end or an input not below. -/
theorem pendIdx_eq (ms : List InM) (x : InM) (j : Nat) (hj : j ≤ ms.length)
    (hlt : ∀ p ∈ ms.take j, cmpInO p x = .lt)
    (hstop : j = ms.length ∨ ∃ h : j < ms.length, cmpInO ms[j] x ≠ .lt) : pendIdx ms x = j := by
  unfold pendIdx
  have hk : ∀ k (hk : k < j), cmpInO (ms[k]'(by omega)) x = .lt := fun k hk =>
    hlt _ (by rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp⟩)
  rcases hstop with rfl | ⟨h, hne⟩
  · rw [List.findIdx_eq_length]
    intro p hp
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.1 hp
    simp [hk k hk']
  · rw [List.findIdx_eq h]
    exact ⟨by simpa using hne, fun k hk' => by simp [hk k (by omega)]⟩

/-- `insertPend` adds `x` to the pending inputs, up to order. -/
theorem insertPendL_perm (ms : List InM) (x : InM) : (insertPendL ms x).Perm (x :: ms) := by
  unfold insertPendL
  have := @List.perm_middle _ x (ms.take (pendIdx ms x)) (ms.drop (pendIdx ms x))
  rw [List.take_append_drop] at this
  exact this

theorem length_insertPendL (ms : List InM) (x : InM) : (insertPendL ms x).length = ms.length + 1 :=
  by rw [(insertPendL_perm ms x).length_eq]; rfl

/-- A step keeps the invariant, the bound one more. -/
theorem stepL_bounded (n : Nat) (hn : n < 2 ^ 63) (g : GCfg) (x : InM) (hx : WorkIn x)
    (y : OutM) (hb : Bounded n g) (g' : GCfg) (hg' : g' ∈ stepL g x y) :
    Bounded (n + 1) g' := by
  have hb3 := hb.2.2
  unfold stepL at hg'
  split at hg'
  · split at hg'
    · simp only [List.mem_singleton] at hg'; subst hg'
      refine ⟨hb.1, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 ((insertPendL_perm g.pend x).mem_iff.1 hp) with rfl | hp
        · exact hx
        · exact hb.2.1 p hp
      · show uint.nat g.st.rev + (insertPendL g.pend x).length ≤ n + 1
        rw [length_insertPendL]; omega
    · simp only [List.mem_singleton] at hg'; subst hg'
      exact ⟨hb.1, hb.2.1, by omega⟩
  · simp only at hg'
    split at hg'
    · simp only [List.mem_singleton] at hg'; subst hg'
      have hr := mstepL_rev_le x g.st (by omega)
      refine ⟨mrunL_good x hx g.st hb.1, hb.2.1, ?_⟩
      show uint.nat (mstepL x g.st).1.rev + g.pend.length ≤ n + 1
      omega
    · cases hg'

/-- A configuration's step by `stepL` is a `TStep` of its model configuration. -/
theorem stepL_sound (g : GCfg) (x : InM) (y : OutM) (g' : GCfg) (hg' : g' ∈ stepL g x y) :
    ∃ c₁, TStep (absCfg g) x (ansOf y) c₁ ∧ CfgEquiv c₁ (absCfg g') := by
  unfold stepL at hg'
  by_cases he : y.err = true
  · rw [(ansOf_err y).2 he]
    rw [if_pos he] at hg'
    by_cases hw : isWriteL x = true
    · rw [if_pos hw, List.mem_singleton] at hg'; subst hg'
      exact ⟨_, .errW (absCfg g) x hw, ⟨rfl, (insertPendL_perm g.pend x).symm⟩⟩
    · rw [if_neg hw, List.mem_singleton] at hg'; subst g'
      exact ⟨_, .errR (absCfg g) x (by simpa using hw), CfgEquiv.refl _⟩
  · rw [if_neg he] at hg'
    simp only at hg'
    split at hg'
    · next heq =>
      rw [List.mem_singleton] at hg'; subst hg'
      have e1 : ansOf y = .ok y := by unfold ansOf; rw [if_neg he]
      rw [e1]
      exact ⟨_, .ok (absCfg g) x y heq, CfgEquiv.refl _⟩
    · cases hg'

/-- A `TStep` of a configuration equivalent to `g`'s is one of `stepL g`, up to equivalence. -/
theorem stepL_complete (g : GCfg) (x : InM) (y : OutM) (c c₁ : MC) (he : CfgEquiv (absCfg g) c)
    (hs : TStep c x (ansOf y) c₁) :
    ∃ g' ∈ stepL g x y, CfgEquiv (absCfg g') c₁ := by
  have hst : c.st = g.st := he.1.symm
  unfold stepL
  generalize hO : ansOf y = o at hs
  cases hs with
  | ok o h =>
    obtain ⟨hE, rfl⟩ := ansOf_ok hO
    rw [hE]
    rw [hst] at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, h, List.mem_singleton, exists_eq_left]
    exact ⟨rfl, he.2⟩
  | errW hw =>
    have hE : y.err = true := (ansOf_err y).1 hO
    simp only [hE, ↓reduceIte, hw, List.mem_singleton, exists_eq_left]
    exact ⟨he.1, (insertPendL_perm g.pend x).trans (he.2.cons x)⟩
  | errR hw =>
    have hE : y.err = true := (ansOf_err y).1 hO
    simp only [hE, ↓reduceIte, hw, Bool.false_eq_true, List.mem_singleton, exists_eq_left]
    exact he

/-! ## `Step`'s loops -/

theorem sorted_foldl_stepOneL (x : InM) (y : OutM) (l acc : List GCfg) (hs : CfgSorted acc) :
    CfgSorted (l.foldl (stepOneL x y) acc) := by
  induction l generalizing acc with
  | nil => exact hs
  | cons g l ih => exact ih _ (sorted_foldl_addConfigL _ acc hs)

theorem mem_stepAllL (gs : List GCfg) (x : InM) (y : OutM) (h : GCfg) :
    h ∈ stepAllL gs x y ↔ ∃ g ∈ gs, h ∈ stepL g x y := by
  unfold stepAllL
  suffices H : ∀ acc, h ∈ gs.foldl (stepOneL x y) acc ↔ h ∈ acc ∨ ∃ g ∈ gs, h ∈ stepL g x y by
    simpa using H []
  induction gs with
  | nil => simp
  | cons g gs ih =>
    intro acc
    simp only [List.foldl_cons, ih, stepOneL, mem_foldl_addConfigL, List.mem_cons]
    constructor
    · rintro ((h1 | h1) | ⟨g', hg', h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨g, Or.inl rfl, h1⟩
      · exact Or.inr ⟨g', Or.inr hg', h2⟩
    · rintro (h1 | ⟨g', (rfl | hg'), h2⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨g', hg', h2⟩

/-- `Step`'s loops keep the invariant, the bound one more. -/
theorem stepAllL_bounded (n : Nat) (hn : n < 2 ^ 63) (gs : List GCfg) (x : InM)
    (hx : WorkIn x) (y : OutM) (hb : ∀ g ∈ gs, Bounded n g) :
    ∀ g' ∈ stepAllL gs x y, Bounded (n + 1) g' := by
  intro g' hg'
  obtain ⟨g, hg, hs⟩ := (mem_stepAllL gs x y g').1 hg'
  exact stepL_bounded n hn g x hx y (hb g hg) g' hs

/-! ## `Step` -/

/-- Late effects lift past a new pending write. -/
theorem reach_cons (x : InM) {a b : MC} (h : linkv.PReach TS a b) :
    linkv.PReach TS ⟨a.st, x :: a.pend⟩ ⟨b.st, x :: b.pend⟩ := by
  induction h with
  | refl => exact .refl _
  | @step c₀ c₁ c₂ hs _ ih =>
    refine linkv.PReach.trans ?_ ih
    cases hs with
    | apply i hm =>
      have hm' : i ∈ x :: c₀.pend := List.mem_cons_of_mem x hm
      refine .step (.apply _ i hm') (linkv.PReach.single (.perm _ _ ?_))
      by_cases hx : x = i
      · subst hx
        rw [List.erase_cons_head]
        exact (List.perm_cons_erase hm).symm
      · rw [List.erase_cons_tail (by simpa using hx)]
    | perm p hp => exact linkv.PReach.single (.perm _ _ (hp.cons x))

/-- **`Step`'s result**: `stepAllL cands x y` represents `tpost S x (ansOf y)` when the
candidates `cands` are reached from `S`'s configurations `gs`, and every configuration reached
from `gs` that steps by `(x, ansOf y)` steps to one reached from `stepAllL cands x y`. -/
theorem step_lazy_ok (gs cands : List GCfg) (S : linkv.PSet GSt InM) (x : InM) (y : OutM)
    (hS : GOk gs S)
    (hsound : ∀ g' ∈ cands, ∃ g ∈ gs, linkv.PReach TS (absCfg g) (absCfg g'))
    (hcomp : ∀ g ∈ gs, ∀ c c₁, linkv.PReach TS (absCfg g) c → TStep c x (ansOf y) c₁ →
      ∃ g₁ ∈ stepAllL cands x y, linkv.PReach TS (absCfg g₁) c₁) :
    GOk (stepAllL cands x y) (tpost S x (ansOf y)) := by
  unfold GOk at hS ⊢
  subst hS
  funext c'
  apply propext
  constructor
  · rintro ⟨c₀, c, c₁, ⟨g, hg, hr₀⟩, hr, hs, hr₁⟩
    obtain ⟨g₁, hg₁, hr'⟩ := hcomp g hg c c₁ (hr₀.trans hr) hs
    exact ⟨g₁, hg₁, hr'.trans hr₁⟩
  · rintro ⟨g₁, hg₁, hr⟩
    obtain ⟨g', hg', hs⟩ := (mem_stepAllL cands x y g₁).1 hg₁
    obtain ⟨g, hg, hr₀⟩ := hsound g' hg'
    obtain ⟨c₁, hs₁, he₁⟩ := stepL_sound g' x y g₁ hs
    exact ⟨absCfg g, absCfg g', c₁, ⟨g, hg, .refl _⟩, hr₀, hs₁, he₁.reach.trans hr⟩

/-- An error's step needs no late effect first: the candidates are the configurations
themselves. -/
theorem err_complete (gs : List GCfg) (x : InM) (y : OutM) (he : y.err = true) :
    ∀ g ∈ gs, ∀ c c₁, linkv.PReach TS (absCfg g) c → TStep c x (ansOf y) c₁ →
      ∃ g₁ ∈ stepAllL gs x y, linkv.PReach TS (absCfg g₁) c₁ := by
  intro g hg c c₁ hr hs
  have hO : ansOf y = .err := (ansOf_err y).2 he
  rw [hO] at hs
  generalize hA : (linkv.Ans.err : linkv.Ans OutM) = a at hs
  cases hs with
  | ok o h => cases hA
  | errW hw =>
    obtain ⟨g₁, hg₁, he₁⟩ := stepL_complete g x y (absCfg g) ⟨g.st, x :: g.pend⟩
      (CfgEquiv.refl _) (hO ▸ TStep.errW (absCfg g) x hw)
    exact ⟨g₁, (mem_stepAllL gs x y g₁).2 ⟨g, hg, hg₁⟩, he₁.reach.trans (reach_cons x hr)⟩
  | errR hw =>
    obtain ⟨g₁, hg₁, he₁⟩ := stepL_complete g x y (absCfg g) (absCfg g)
      (CfgEquiv.refl _) (hO ▸ TStep.errR (absCfg g) x hw)
    exact ⟨g₁, (mem_stepAllL gs x y g₁).2 ⟨g, hg, hg₁⟩, he₁.reach.trans hr⟩

/-- An answer that is not a refusal carries the model's revision. -/
theorem outEqualL_rev {x : InM} {ops : List TOp} {a b : OutM} (h : outEqualL x ops a b = true)
    (hf : a.fail = W64 0) : b.fail = W64 0 ∧ a.rev = b.rev := by
  unfold outEqualL at h
  by_cases h1 : (a.err = true ∨ b.err = true ∨ a.fail ≠ b.fail)
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  have hfe : a.fail = b.fail := Classical.byContradiction fun hne => h1 (Or.inr (Or.inr hne))
  rw [if_neg (by rw [hf]; exact fun h' => h' rfl)] at h
  by_cases h3 : a.rev ≠ b.rev
  · rw [if_pos h3] at h; cases h
  · exact ⟨hfe ▸ hf, Classical.not_not.1 h3⟩

/-- The model's output, not a refusal, is at the store's revision after the call. -/
theorem mrunL_out_rev (x : InM) (st : GSt) (h : (mrunL x st).2.1.fail = W64 0) :
    (mrunL x st).2.1.rev = (mrunL x st).1.rev := by
  revert h
  unfold mrunL
  repeat' (first | split | simp only)
  all_goals first | trivial | (intro _; trivial)

/-- An answer's step needs only the late effects up to its revision (`maxRevL`): the candidates
are `closure`'s, bounded by it. -/
theorem ok_complete (gs cands : List GCfg) (n : Nat) (hn : n < 2 ^ 62) (x : InM) (y : OutM)
    (he : y.err = false) (hb : ∀ g ∈ gs, Bounded n g)
    (hc : ClosureOk gs cands (maxRevL y.fail y.rev)) :
    ∀ g ∈ gs, ∀ c c₁, linkv.PReach TS (absCfg g) c → TStep c x (ansOf y) c₁ →
      ∃ g₁ ∈ stepAllL cands x y, linkv.PReach TS (absCfg g₁) c₁ := by
  intro g hg c c₁ hr hs
  have hR : RevLe (maxRevL y.fail y.rev) c := by
    unfold RevLe maxRevL
    by_cases hf : y.fail ≠ W64 0
    · rw [if_pos hf]
      word
    · rw [if_neg hf]
      have hf0 : y.fail = W64 0 := Classical.not_not.1 hf
      have hO : ansOf y = .ok y := by unfold ansOf; simp [he]
      rw [hO] at hs
      generalize hA : (linkv.Ans.ok y : linkv.Ans OutM) = a at hs
      cases hs with
      | ok o heq =>
        cases hA
        obtain ⟨hbf, hrv⟩ := outEqualL_rev heq hf0
        have hr2 := mrunL_out_rev x c.st hbf
        obtain ⟨-, hcb⟩ := reach_rev hr n hn (hb g hg).2.2
        rw [hrv, hr2]
        rcases mrunL_rev x c.st with e | e
        · rw [e]; exact Int.le_refl _
        · rw [e]
          have : uint.nat (c.st.rev + W64 1) = uint.nat c.st.rev + 1 := by word
          rw [sint_rev c.st.rev (by omega), sint_rev (c.st.rev + W64 1) (by omega)]
          omega
      | errW hw => cases hA
      | errR hw => cases hA
  obtain ⟨g', hg', heq⟩ := hc.2 g hg c hr hR
  obtain ⟨g₁, hg₁, he₁⟩ := stepL_complete g' x y c c₁ heq hs
  exact ⟨g₁, (mem_stepAllL cands x y g₁).2 ⟨g', hg', hg₁⟩, he₁.reach⟩

/-- A representation is empty only when its list is. -/
theorem reachOf_nonempty (gs : List GCfg) : (∃ c, reachOf gs c) ↔ gs ≠ [] := by
  constructor
  · rintro ⟨c, g, hg, -⟩ h; subst h; cases hg
  · intro h
    cases gs with
    | nil => exact absurd rfl h
    | cons g _ => exact ⟨absCfg g, g, List.mem_cons_self, .refl _⟩

/-- The table's entry for `io` (`linkvtxnS`'s `ioOk`) is its decoding. -/
theorem decL_of_find (L : List (github_com.anishathalye.porcupine.OpV × (InM × OutM)))
    (io : github_com.anishathalye.porcupine.OpV) (x : InM) (y : OutM)
    (h : (L.find? fun e => decide (e.1 = io)).map Prod.snd = some (x, y)) :
    decL L io = some (x, ansOf y) := by
  unfold decL
  revert h
  cases L.find? (fun e => decide (e.1 = io)) with
  | none => intro h; cases h
  | some e =>
    intro h
    simp only [Option.map_some, Option.some.injEq] at h ⊢
    rw [h]

/-- **`Step`'s verdict and next state** on an operation the table decodes as `(x, ansOf y)`:
the model's, from `Step`'s result `out`, which represents `tpost S x (ansOf y)`. -/
theorem step_result (L : List (github_com.anishathalye.porcupine.OpV × (InM × OutM)))
    (io : github_com.anishathalye.porcupine.OpV) (out : List GCfg) (S : linkv.PSet GSt InM)
    (x : InM) (y : OutM) (hd : decL L io = some (x, ansOf y))
    (hok : GOk out (tpost S x (ansOf y))) :
    ((tM (decL L)).step S io).isSome = decide (out ≠ []) ∧
    ∀ S', (tM (decL L)).step S io = some S' → GOk out S' := by
  have hpost : tpost S x (ansOf y) = reachOf out := hok
  have hst : (tM (decL L)).step S io = tSeq.step S (x, ansOf y) := by
    simp [tM, hd]
  rw [hst]
  refine ⟨?_, ?_⟩
  · simp only [tSeq]
    split
    · next h =>
      rw [hpost] at h
      simp [(reachOf_nonempty out).1 h]
    · next h =>
      have : ¬ out ≠ [] := fun hne => h (hpost ▸ (reachOf_nonempty out).2 hne)
      simp only [Option.isSome_none]
      exact (decide_eq_false this).symm
  · intro S' h
    simp only [tSeq] at h
    split at h
    · cases h; exact hok
    · cases h

/-! ## `Init` -/

theorem bounded_gInit : Bounded 1 gInit := by
  have h1 : uint.nat (W64 1) = 1 := by unfold uint.nat; word
  refine ⟨⟨List.Pairwise.nil, fun e he => (by cases he)⟩, ⟨fun p hp => (by cases hp), ?_⟩⟩
  show uint.nat (W64 1) + 0 ≤ 1
  omega

/-- The initial state: one configuration. -/
theorem gok_init : GOk [gInit] (linkv.pInit TS) := by
  unfold GOk
  funext c
  apply propext
  simp only [reachOf, List.mem_singleton, exists_eq_left]
  constructor
  · rintro rfl; exact .refl _
  · intro hr
    exact linkv.pInit_closed _ _ rfl hr

end pure

end etcd_txnlin
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart).

# txnwork: the pure lemmas of `Model`'s proof

- `step` against the model's one operation (`stepL_sound`, `stepL_complete`: `stepL`'s three cases
  are `TStep.ok`/`errW`/`errR`, up to the order of the pending inputs), and the bound it keeps
  (`stepL_bounded`);
- `Step`'s loops (`stepAllL`, `mem_stepAllL`, `sorted_foldl_stepOneL`, `stepAllL_bounded`), then
  `closure`: the result represents `tpost` (`step_closure_ok`), empty only when `tpost` is
  (`setOf_nonempty`), so `Step`'s verdict and next state are the model's (`step_result`);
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
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hx
        · exact hb.2.1 p hp
      · simp only [List.length_cons]; omega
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
    TStep (absCfg g) x (ansOf y) (absCfg g') := by
  unfold stepL at hg'
  by_cases he : y.err = true
  · rw [(ansOf_err y).2 he]
    rw [if_pos he] at hg'
    by_cases hw : isWriteL x = true
    · rw [if_pos hw, List.mem_singleton] at hg'; subst hg'
      exact .errW (absCfg g) x hw
    · rw [if_neg hw, List.mem_singleton] at hg'; subst g'
      exact .errR (absCfg g) x (by simpa using hw)
  · rw [if_neg he] at hg'
    simp only at hg'
    split at hg'
    · next heq =>
      rw [List.mem_singleton] at hg'; subst hg'
      have e1 : ansOf y = .ok y := by unfold ansOf; rw [if_neg he]
      rw [e1]
      exact .ok (absCfg g) x y heq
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
    exact ⟨he.1, he.2.cons x⟩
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

/-- **`Step`'s result**: the `closure` `out` of `stepAllL gs x y` represents
`tpost S x (ansOf y)` and is closed. -/
theorem step_closure_ok (gs out : List GCfg) (S : linkv.PSet GSt InM) (x : InM) (y : OutM)
    (hS : GOk gs S) (hc : ClosureOk (stepAllL gs x y) out) (hcl : GClosed out) :
    GOk out (tpost S x (ansOf y)) := by
  refine ⟨hcl, ?_⟩
  obtain ⟨hgs, rfl⟩ := hS
  funext c'
  apply propext
  constructor
  · rintro ⟨c₀, c, c₁, ⟨g₀, hg₀, he₀⟩, hr₀, hs, hr₁⟩
    obtain ⟨g, hg, he⟩ := hgs g₀ hg₀ c (he₀.reach.trans hr₀)
    obtain ⟨g₁, hg₁, he₁⟩ := stepL_complete g x y c c₁ he hs
    have hm : g₁ ∈ stepAllL gs x y := (mem_stepAllL gs x y g₁).2 ⟨g, hg, hg₁⟩
    exact hc.2 g₁ hm c' (he₁.reach.trans hr₁)
  · rintro ⟨g', hg', he'⟩
    obtain ⟨g₁, hg₁, hr⟩ := hc.1 g' hg'
    obtain ⟨g, hg, hs⟩ := (mem_stepAllL gs x y g₁).1 hg₁
    have hcs := stepL_sound g x y g₁ hs
    exact ⟨absCfg g, absCfg g, absCfg g₁, ⟨g, hg, CfgEquiv.refl _⟩, .refl _, hcs,
      hr.trans he'.reach⟩

/-- A representation is empty only when its list is. -/
theorem setOf_nonempty (gs : List GCfg) : (∃ c, setOf gs c) ↔ gs ≠ [] := by
  constructor
  · rintro ⟨c, g, hg, -⟩ h; subst h; cases hg
  · intro h
    cases gs with
    | nil => exact absurd rfl h
    | cons g _ => exact ⟨absCfg g, g, List.mem_cons_self, CfgEquiv.refl _⟩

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
the model's, from `closure`'s result `out` on `stepAllL gs x y`. -/
theorem step_result (L : List (github_com.anishathalye.porcupine.OpV × (InM × OutM)))
    (io : github_com.anishathalye.porcupine.OpV) (gs out : List GCfg) (S : linkv.PSet GSt InM)
    (x : InM) (y : OutM) (hd : decL L io = some (x, ansOf y)) (hS : GOk gs S)
    (hc : ClosureOk (stepAllL gs x y) out) (hcl : GClosed out) :
    ((tM (decL L)).step S io).isSome = decide (out ≠ []) ∧
    ∀ S', (tM (decL L)).step S io = some S' → GOk out S' := by
  have hok := step_closure_ok gs out S x y hS hc hcl
  have hpost : tpost S x (ansOf y) = setOf out := hok.2
  have hst : (tM (decL L)).step S io = tSeq.step S (x, ansOf y) := by
    simp [tM, hd]
  rw [hst]
  refine ⟨?_, ?_⟩
  · simp only [tSeq]
    split
    · next h =>
      rw [hpost] at h
      simp [(setOf_nonempty out).1 h]
    · next h =>
      have : ¬ out ≠ [] := fun hne => h (hpost ▸ (setOf_nonempty out).2 hne)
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
  have hset : linkv.pInit TS = setOf [gInit] := by
    funext c
    apply propext
    simp only [linkv.pInit, setOf, List.mem_singleton, exists_eq_left, CfgEquiv]
    constructor
    · rintro rfl; exact ⟨rfl, List.Perm.refl _⟩
    · rintro ⟨h1, h2⟩
      have : c = ⟨c.st, c.pend⟩ := rfl
      rw [this, ← h1, ← List.Perm.eq_nil h2.symm]
      rfl
  refine ⟨?_, hset⟩
  intro g hg c hr
  simp only [List.mem_singleton] at hg
  subst hg
  have hc : linkv.pInit TS c := linkv.pInit_closed _ _ rfl hr
  refine ⟨gInit, List.mem_singleton_self _, ?_⟩
  rw [hc]; exact CfgEquiv.refl _

end pure

end etcd_txnlin
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart).

# The clock's environment assumption: sanity facts, and the pure core of its transfer (proved)

About `Clock.EnvAssumption` (`EnvAssumption.lean`, etcd-grove#90 S3):

* **It constrains only readings' values.** A thread step that is no reading (no `TakesExtStep` of the
  clock's `"now"`), and every crash, satisfy it (`extReading_of_noReading`, `envAssumption_crash`).
* **A perfect clock satisfies it** (`readingOk_perfect`): a reading whose monotonic value advanced by exactly
  the real time since the boot's previous one, positive, with its wall clock in Go's window.
* **From every state a reading it allows exists** (`reading_exists`), with the real time it picks, unless the
  boot's monotonic clock would have to pass `int64`'s maximum: the boot's first reading always; a later one
  whenever its previous value is positive and stays below `2^63` when advanced by a whole number `n` of
  nanoseconds at least the real time elapsed since it. So it forbids no program step: only, from such a state,
  the readings outside the bound.
* **The pure core of the transfer** (`histOk_pair`): the drift bound between consecutive readings of a boot
  (`HistOk`, the step form with S2's recorded real times) gives it between any two of them, in their order;
  the step bounds add up (`driftOk_trans`). With `clockPairOk` (`histOk_clockPairOk`) this is the form
  `Clock.readingDrift.law` states of S2's ghost readings.
* `RobustWithAssumption.and_left`: a statement under an assumption holds under it and another (it covers
  fewer executions): the existing statements under `etcdEnvAssumption` carry over to
  `etcdEnvAssumption.and Clock.EnvAssumption`. `of_and_when_false`: an assumption made only when `P`
  (`Assumption.when`) changes nothing where `P` fails; `and_when_true`: where `P` holds, it is the assumption.
-/
module

public import GooseLang.Ext.Clock.EnvAssumption
public import Robustness.AssumptionAnd
public import Robustness.Transfer

@[expose] public section

noncomputable section

namespace Perennial
namespace Clock

open Robustness

/-! ## The drift bound's algebra (ρ = 10%) -/

/-- A drift bound orders its readings in real time (`ρ > 0`). -/
theorem driftOk_real_le {x y : w64 × Rat} (h : driftOk x y) : x.2 ≤ y.2 := by
  unfold driftOk at h
  obtain ⟨h1, h2⟩ := h
  unfold rho at h1 h2
  grind

/-- A reading is within the drift bound of itself. -/
theorem driftOk_refl (x : w64 × Rat) : driftOk x x := by
  unfold driftOk
  simp only [Int.sub_self, Rat.sub_self, Rat.mul_zero, Rat.intCast_zero]
  exact ⟨Rat.le_refl, Rat.le_refl⟩

/-- **The step bounds add up**: within the bound of `y`, itself within the bound of `x`, is within the bound
of `x` (the condition is linear). -/
theorem driftOk_trans {x y z : w64 × Rat} (h1 : driftOk x y) (h2 : driftOk y z) : driftOk x z := by
  unfold driftOk at h1 h2 ⊢
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  have e : ((sint.Z z.1 - sint.Z x.1 : Int) : Rat) =
      ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) + ((sint.Z z.1 - sint.Z y.1 : Int) : Rat) := by
    push_cast; grind
  rw [e]
  constructor <;> grind

/-- **A perfect clock**: a monotonic value that advanced by exactly the real time elapsed is within the drift
bound. -/
theorem driftOk_perfect {x y : w64 × Rat} (hτ : x.2 ≤ y.2)
    (h : ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) = y.2 - x.2) : driftOk x y := by
  unfold driftOk
  rw [h]
  unfold rho
  constructor <;> grind

/-! ## The step form gives every pair (the transfer's core) -/

/-- **A boot's readings, in order, each within the drift bound of the previous one** (the step form, with
S2's recorded real times). -/
def HistOk : List (w64 × Rat) → Prop
  | x :: y :: rest => driftOk x y ∧ HistOk (y :: rest)
  | _ => True

theorem histOk_tail {x : w64 × Rat} {l : List (w64 × Rat)} (h : HistOk (x :: l)) : HistOk l := by
  match l, h with
  | [], _ => trivial
  | _ :: _, h => exact h.2

/-- A history extended by a reading within the bound of its last one. -/
theorem histOk_append {l : List (w64 × Rat)} {x y : w64 × Rat} (h : HistOk l)
    (hl : l.getLast? = some x) (hd : driftOk x y) : HistOk (l ++ [y]) := by
  induction l with
  | nil => simp at hl
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      exact ⟨hd, trivial⟩
    | cons b t' =>
      have hl' : (b :: t').getLast? = some x := by
        rw [List.getLast?_cons_cons] at hl; exact hl
      exact ⟨h.1, ih h.2 hl'⟩

/-- The first reading of a history is within the bound of each later one. -/
theorem histOk_head {x : w64 × Rat} {l : List (w64 × Rat)} (h : HistOk (x :: l)) :
    ∀ (j : Nat) (y : w64 × Rat), l[j]? = some y → driftOk x y := by
  induction l generalizing x with
  | nil => intro j y hj; simp at hj
  | cons a t ih =>
    intro j y hj
    obtain ⟨hxa, ht⟩ := h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; exact hxa
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      exact driftOk_trans hxa (ih ht j y hj)

/-- **Every pair of a boot's readings, in order, is within the drift bound** (`DriftOk`'s pairwise form from
the step form, `driftOk_iff_step`'s direction that matters, with S2's real times as the labelling). -/
theorem histOk_pair {l : List (w64 × Rat)} (h : HistOk l) :
    ∀ (i j : Nat) (x y : w64 × Rat), l[i]? = some x → l[j]? = some y → i ≤ j → driftOk x y := by
  induction l with
  | nil => intro i j x y hi; simp at hi
  | cons a t ih =>
    intro i j x y hi hj hij
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj; exact driftOk_refl _
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        exact histOk_head h j y hj
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        exact ih (histOk_tail h) i j x y hi hj (by omega)

/-- **The pairwise bound, in either order** (`clockPairOk`, `Clock.readingDrift.law`'s conclusion): any two
readings of a history in the step form. -/
theorem histOk_clockPairOk {l : List (w64 × Rat)} (h : HistOk l) (i j : Nat) (x y : w64 × Rat)
    (hi : l[i]? = some x) (hj : l[j]? = some y) : clockPairOk x y := by
  rcases Nat.le_total i j with hij | hji
  · have hd := histOk_pair h i j x y hi hj hij
    exact .inl ⟨driftOk_real_le hd, hd⟩
  · have hd := histOk_pair h j i y x hj hi hji
    exact .inr ⟨driftOk_real_le hd, hd⟩

/-! ## Sanity: what the assumption constrains -/

section env
variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- **A thread step that is no clock reading satisfies the assumption**: one that no reading of it as an
extension step (`TakesExtStep`) makes a step of the clock's `"now"`. -/
theorem extReading_of_noReading [ElemExt clockExt] {c c' : DistCfg}
    (h : ∀ ext op v σ e' σ', TakesExtStep c c' ext op v σ e' σ' → ext ≠ clockExt.name ∨ op ≠ "now") :
    extReading c c' := by
  refine .inr fun ext op v σ e' σ' ht he ho => ?_
  rcases h ext op v σ e' σ' ht with h' | h'
  · exact absurd he h'
  · exact absurd ho h'

/-- A step that changes nothing satisfies it. -/
theorem extReading_refl [ElemExt clockExt] (c : DistCfg) : extReading c c := .inl rfl

/-- **Every crash satisfies it**: its crash part is `True`. -/
theorem envAssumption_crash [ElemExt clockExt] (σ σ' : state) : (EnvAssumption).crash σ σ' := trivial

/-- **A perfect clock's reading is allowed**: advanced by exactly the real time since the boot's previous
reading (if any), positive, with the wall clock in Go's window. -/
theorem readingOk_perfect {s s' : ClockLocal} {sec : w64} {nsec : w32}
    (hd : ∀ τ τ', s.lastReal = some τ → s'.lastReal = some τ' →
      τ ≤ τ' ∧ ((sint.Z s'.last - sint.Z s.last : Int) : Rat) = τ' - τ)
    (hp : 0 < sint.Z s'.last) (hw : time.wallMonoWindow sec) :
    ReadingOk s s' (Val (PairV (PairV #sec #nsec) #s'.last)) := by
  refine ⟨fun τ τ' h1 h2 => ?_, fun sec' nsec' mono he => ?_⟩
  · obtain ⟨hτ, he⟩ := hd τ τ' h1 h2
    exact driftOk_perfect hτ he
  · injection he with he
    injection he with he hm
    injection he with hs _
    have hs' := GoGlobalContext.intoVal_inj_w64 hs
    have hm' := GoGlobalContext.intoVal_inj_w64 hm
    subst hs' hm'
    exact ⟨hp, hw⟩

/-- `int64` addition without overflow. -/
theorem sint_add_nat {x : w64} {n : Nat} (hx : 0 ≤ sint.Z x) (h : sint.Z x + n < 2 ^ 63) :
    sint.Z (x + W64 (n : Int)) = sint.Z x + n := by
  have hx' := sint_bounds x
  have hn : sint.Z (W64 (n : Int)) = n := by
    unfold sint.Z
    rw [BitVec.toInt_ofInt]
    rw [Int.bmod_def]
    split <;> omega
  have e : sint.Z (x + W64 (n : Int)) = (sint.Z x + sint.Z (W64 (n : Int))).bmod (2 ^ 64) := by
    unfold sint.Z; exact BitVec.toInt_add _ _
  rw [e, hn, Int.bmod_def]
  split <;> omega

/-- **From every state, a reading the assumption allows exists** (it forbids no program step): S2's step
of `"now"` from the machine's clock state `s` and the clocks' shared state `g` that satisfies `ReadingOk`,
unless the boot's monotonic clock must pass `int64`'s maximum. The boot's first reading always (a positive
value, the current real time, the wall clock at the Unix epoch); a later one, its previous value positive,
advanced by any whole number `n` of nanoseconds at least the real time elapsed since it (a perfect clock),
if that stays below `2^63`. -/
theorem reading_exists (h : GMap Loc (NonAtomic val)) (s : ClockLocal) (g : ClockGlobal) (n : Nat)
    (hs : ∀ τ, s.lastReal = some τ → g.now - τ ≤ n ∧ 0 < sint.Z s.last ∧ sint.Z s.last + n < 2 ^ 63) :
    ∃ e' s' g', ClockStep "now" #() h s g e' h s' g' ∧ ReadingOk s s' e' := by
  have hw0 : time.wallMonoWindow (W64 0) := by unfold time.wallMonoWindow; decide
  cases hl : s.lastReal with
  | none =>
    let mono : w64 := if 0 < sint.Z s.last then s.last else W64 1
    have h1 : sint.Z (W64 1) = 1 := by decide
    have hpos : 0 < sint.Z mono := by
      show 0 < sint.Z (if 0 < sint.Z s.last then s.last else W64 1)
      split <;> omega
    have hle : sint.Z s.last ≤ sint.Z mono := by
      show sint.Z s.last ≤ sint.Z (if 0 < sint.Z s.last then s.last else W64 1)
      split <;> omega
    refine ⟨_, _, _, ⟨rfl, rfl, W64 0, W32 0, mono, g.now, by decide, by decide, hle, Rat.le_refl,
      (fun r hr => by rw [hl] at hr; cases hr), rfl, rfl, rfl⟩, ?_⟩
    refine ⟨fun τ τ' h1 _ => (by rw [hl] at h1; cases h1), fun sec' nsec' mono' he => ?_⟩
    injection he with he
    injection he with he hm
    injection he with hs' _
    have hs'' := GoGlobalContext.intoVal_inj_w64 hs'
    have hm' := GoGlobalContext.intoVal_inj_w64 hm
    subst hs'' hm'
    exact ⟨hpos, hw0⟩
  | some τ =>
    obtain ⟨hn, hp, hov⟩ := hs τ hl
    have hadd := sint_add_nat (Int.le_of_lt hp) hov
    have hτ : τ ≤ τ + (n : Rat) := by
      have : (0 : Rat) ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
      grind
    refine ⟨_, _, _, ⟨rfl, rfl, W64 0, W32 0, s.last + W64 (n : Int), τ + n, by decide, by decide,
      by omega, by grind, (fun r hr => by rw [hl] at hr; injection hr with hr; subst hr; exact hτ), rfl, rfl,
      rfl⟩, ?_⟩
    refine ⟨fun τ1 τ' h1 h2 => ?_, fun sec' nsec' mono' he => ?_⟩
    · rw [hl] at h1; cases h1
      simp only [Option.some.injEq] at h2
      subst h2
      apply driftOk_perfect hτ
      simp only
      rw [hadd]
      push_cast
      grind
    · injection he with he
      injection he with he hm
      injection he with hs' _
      have hs'' := GoGlobalContext.intoVal_inj_w64 hs'
      have hm' := GoGlobalContext.intoVal_inj_w64 hm
      subst hs'' hm'
      exact ⟨by omega, hw0⟩

end env

/-! ## Statements under several assumptions -/

/-- **A statement under `A` holds under `A` and `B`** (it covers fewer executions). -/
theorem _root_.Perennial.Robustness.RobustWithAssumption.and_left [GooseExts] [GooseSemantics]
    [GoGlobalContext] [lctx : GoLocalContext] {A B : Assumption} {crashing stable : List (Expr × state)}
    {g : GlobalState} {threads bound : Nat} (h : RobustWithAssumption A crashing stable g threads bound) :
    RobustWithAssumption (A.and B) crashing stable g threads bound :=
  RobustWithAssumption.mono (A := A.and B) (A' := A) (fun _ _ hs => hs.1) (fun _ _ hc => hc.1) h

/-- **Without `P`, `A.when P` assumes nothing**: under `¬ P`, a statement under `B.and (A.when P)` is the
statement under `B` (with `and_left`, the converse: the two cover the same executions). -/
theorem _root_.Perennial.Robustness.RobustWithAssumption.of_and_when_false [GooseExts] [GooseSemantics]
    [GoGlobalContext] [lctx : GoLocalContext] {A B : Assumption} {P : Prop} (hP : ¬ P)
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (h : RobustWithAssumption (B.and (A.when P)) crashing stable g threads bound) :
    RobustWithAssumption B crashing stable g threads bound :=
  RobustWithAssumption.mono (A := B) (A' := B.and (A.when P)) (fun _ _ hs => ⟨hs, fun p => absurd p hP⟩)
    (fun _ _ hc => ⟨hc, fun p => absurd p hP⟩) h

/-- **With `P`, `A.when P` is `A`**: a statement under `B.and A` holds under `B.and (A.when P)`. -/
theorem _root_.Perennial.Robustness.RobustWithAssumption.and_when_true [GooseExts] [GooseSemantics]
    [GoGlobalContext] [lctx : GoLocalContext] {A B : Assumption} {P : Prop} (hP : P)
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (h : RobustWithAssumption (B.and A) crashing stable g threads bound) :
    RobustWithAssumption (B.and (A.when P)) crashing stable g threads bound :=
  RobustWithAssumption.mono (A := B.and (A.when P)) (A' := B.and A) (fun _ _ hs => ⟨hs.1, hs.2 hP⟩)
    (fun _ _ hc => ⟨hc.1, hc.2 hP⟩) h

end Clock
end Perennial

end

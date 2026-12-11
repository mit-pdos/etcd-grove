/-
Lean-first (no Rocq counterpart).

# The drift bound between two readings of a boot, from S2's history (etcd-grove#90, S5)

S2's clock keeps the boot's readings in its state interpretation (`machineHist`, Perennial
`clock-hist/2026-12-07` @ 8386854bd) with the chain of every restriction `R` its semantics satisfies along
them (`clockChain`): a read hands both to the caller (`wp_clockNowAU`, `Clock.readAU`), and a caller keeps its
reading as `bootReading x` (`RealTime.lean`). Under S3's restriction (`ClockStepSat ReadingCond`, the step form of
`Clock.EnvAssumption`), two readings of a boot are within the drift bound of each other (`readingDrift`): the
two histories are one a prefix of the other, both readings lie in the longer one, and the step bounds along it
add up (`EnvFacts.lean`'s `histOk_clockPairOk`).

This replaces the interim drift law `Clock.interim_readingDrift_law` (a `sorry`, `notes/lease-timing-s5.md`
§13-§15): the bound is a fact of the readings S2's state interpretation records, under the clock's step
restriction, not an entailment between arbitrary ghost tokens.
-/
module

public import GooseLang.Ext.Clock.EnvFacts

@[expose] public section

noncomputable section

namespace Perennial
namespace Clock

open Iris Iris.BI Iris.ProofMode

/-! ## Pure: S3's condition along a history gives the step form -/

/-- **S3's condition along a boot's readings gives the step form of the drift bound** over their monotonic
values and real times. -/
theorem histOk_of_chain : ∀ {p : Option (w64 × Nat)} {l : List ClockRead},
    clockChain ReadingCond p l → HistOk (l.map ClockRead.key)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, x :: y :: t, ⟨_, hy, ht⟩ =>
    ⟨((readingCond_eq _ _).1 hy).1 x.key rfl, histOk_of_chain (p := some x.key) (l := y :: t) ⟨hy, ht⟩⟩

/-- The last reading of a nonempty history is one of its readings. -/
theorem key_mem_of_last {l : List ClockRead} {x : w64 × Nat}
    (h : l.getLast?.map ClockRead.key = some x) :
    ∃ i, i < l.length ∧ (l.map ClockRead.key)[i]? = some x := by
  cases l with
  | nil => simp at h
  | cons a l' =>
    refine ⟨l'.length, by simp, ?_⟩
    rw [List.getLast?_eq_getElem?] at h
    rw [List.getElem?_map]
    simpa using h

/-- A reading of a history is one of every longer history it starts. -/
theorem key_mem_append {l : List ClockRead} (t : List ClockRead) {i : Nat} {x : w64 × Nat}
    (hi : i < l.length) (h : (l.map ClockRead.key)[i]? = some x) :
    ((l ++ t).map ClockRead.key)[i]? = some x := by
  rw [List.map_append, List.getElem?_append_left (by simpa using hi)]
  exact h

/-- **Two readings of histories one a prefix of the other, each with S3's condition along it**, are within the
drift bound of each other. -/
theorem pairOk_of_hists {p : Option (w64 × Nat)} {l1 l2 : List ClockRead} {x y : w64 × Nat}
    (h1 : l1.getLast?.map ClockRead.key = some x) (h2 : l2.getLast?.map ClockRead.key = some y)
    (hp : l1 <+: l2 ∨ l2 <+: l1) (c1 : clockChain ReadingCond p l1) (c2 : clockChain ReadingCond p l2) :
    clockPairOk x y := by
  obtain ⟨i, hi, hix⟩ := key_mem_of_last h1
  obtain ⟨j, hj, hjy⟩ := key_mem_of_last h2
  rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact histOk_clockPairOk (histOk_of_chain c2) i j x y (key_mem_append t hi hix) hjy
  · exact histOk_clockPairOk (histOk_of_chain c1) i j x y hix (key_mem_append t hj hjy)

/-- **A reading S3 allows has a positive monotonic value, below `2^62`.** (S3 bounds it by `2^60` since
2026-12-09, #90 7543894695; this states the weaker bound its users take: `< 2^60` is `readingCond_eq`'s.) -/
theorem readingCond_mono {p : Option (w64 × Nat)} {x : ClockRead} (h : ReadingCond p x) :
    0 < sint.Z x.2.2.1 ∧ sint.Z x.2.2.1 < 2 ^ 62 :=
  ⟨((readingCond_eq _ _).1 h).2.1, by have := ((readingCond_eq _ _).1 h).2.2.1; omega⟩

/-- **At a read** (`readAU`'s fact `R prev (sec, nsec, mono, τ')` for every restriction of the semantics), under S3's
restriction, the monotonic value is positive and below `2^62`. -/
theorem read_mono_pos {prev : Option (w64 × Nat)} {sec : w64} {nsec : w32} {mono : w64} {τ' : Nat}
    (hR : ∀ R : Option (w64 × Nat) → ClockRead → Prop, ClockStepSat R → R prev (sec, nsec, mono, τ'))
    (hS : ClockStepSat ReadingCond) : 0 < sint.Z mono ∧ sint.Z mono < 2 ^ 62 :=
  readingCond_mono (hR _ hS)

/-! ## The drift bound between two readings of a boot -/

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoGlobalContext]

/-- **The drift bound between two readings of a boot, under S3's restriction**: if every reading of the clock's
semantics satisfies `ReadingCond` (`ClockStepSat ReadingCond`: over `clockSemStall ReadingCond`, what a run under
`Clock.EnvAssumption` transfers to), two readings `x`, `y` of this boot are within the drift bound of each other,
in their real-time order (`clockPairOk`). -/
theorem readingDrift (x y : w64 × Nat) :
    bootReading (GF := GF) (hG := hG) x ∗ bootReading (GF := GF) (hG := hG) y ⊢
      ⌜ClockStepSat ReadingCond → clockPairOk x y⌝ := by
  unfold bootReading
  iintro ⟨⟨%l1, #H1, %h1, %c1⟩, ⟨%l2, #H2, %h2, %c2⟩⟩
  ihave %hp := machineHist_prefix (L := hG.goose_localGS) l1 l2 $$ [H1 H2]
  · isplitl [H1]
    · iexact H1
    · iexact H2
  ipureintro
  intro hS
  exact pairOk_of_hists h1 h2 hp (c1 _ hS) (c2 _ hS)

/-- **The drift bound from two history fragments** (the form a proof that keeps `machineHist` and the chain fact
of `readAU` itself uses): two readings `x`, `y`, the last of histories `l1`, `l2` of this boot along which S3's
condition holds, are within the drift bound of each other. -/
theorem machineHist_drift {l1 l2 : List ClockRead} {x y : w64 × Nat}
    (h1 : l1.getLast?.map ClockRead.key = some x) (h2 : l2.getLast?.map ClockRead.key = some y)
    (c1 : clockChain ReadingCond (machineBootPrev (L := hG.goose_localGS)) l1)
    (c2 : clockChain ReadingCond (machineBootPrev (L := hG.goose_localGS)) l2) :
    machineHist (L := hG.goose_localGS) l1 ∗ machineHist (L := hG.goose_localGS) l2 ⊢ ⌜clockPairOk x y⌝ := by
  iintro ⟨#H1, #H2⟩
  ihave %hp := machineHist_prefix (L := hG.goose_localGS) l1 l2 $$ [H1 H2]
  · isplitl [H1]
    · iexact H1
    · iexact H2
  ipureintro
  exact pairOk_of_hists h1 h2 hp c1 c2

end ghost

end Clock
end Perennial

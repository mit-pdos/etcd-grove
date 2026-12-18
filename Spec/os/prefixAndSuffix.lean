/-
`os.prefixAndSuffix(pattern)` (`os/tempfile.go:64`), of a pattern without `/`: the pattern split at its
last `*` (`os.tmpPfx`, `os.tmpSfx`; all of it and nothing when it has none), and a nil error. (A pattern
with `/` returns `errPatternHasSeparator`, a variable `os`'s package fact says nothing of: not covered.)
`os.tmpName pattern k`, the name `CreateTemp(dir, pattern)` tries with `nextRandom`'s number `k`, and
`os.tmpName_nameOk`: it is a valid name (`NameOk`) when the pattern has no `/` and no NUL. Proved in
`Proof/os/prefixAndSuffix.lean`, over Perennial's `bytealg.LastIndexByteString`. Lean-first.
-/
module

public import Code.os
public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory
public import Perennial.Spec.internal.bytealg.LastIndexByteString
public import Perennial.Proof.internal.strconv.FormatBasics
public import GooseLang.Ext.Fs.Paths

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- The index of the pattern's last `*` (byte 42), or `-1`. -/
def os.tmpStar (pattern : GoString) : Int := internal.bytealg.lastIndexByte pattern (W8 42)

/-- `prefixAndSuffix`'s prefix: the pattern up to its last `*`, or all of it. -/
def os.tmpPfx (pattern : GoString) : GoString :=
  if os.tmpStar pattern = -1 then pattern else pattern.take (os.tmpStar pattern).toNat

/-- `prefixAndSuffix`'s suffix: the pattern after its last `*`, or nothing. -/
def os.tmpSfx (pattern : GoString) : GoString :=
  if os.tmpStar pattern = -1 then [] else pattern.drop ((os.tmpStar pattern).toNat + 1)

/-- The name `CreateTemp(dir, pattern)` tries with `nextRandom`'s number `k`. -/
def os.tmpName (pattern : GoString) (k : w64) : GoString :=
  os.tmpPfx pattern ++ internal.strconv.fmtUint k (W64 10) ++ os.tmpSfx pattern

theorem os.tmpPfx_sub (pattern : GoString) : ∀ c ∈ os.tmpPfx pattern, c ∈ pattern := by
  intro c hc
  unfold os.tmpPfx at hc
  split at hc
  · exact hc
  · exact List.mem_of_mem_take hc

theorem os.tmpSfx_sub (pattern : GoString) : ∀ c ∈ os.tmpSfx pattern, c ∈ pattern := by
  intro c hc
  unfold os.tmpSfx at hc
  split at hc
  · simp at hc
  · exact List.mem_of_mem_drop hc

/-- Every byte of a decimal form is a digit (`'0'`..`'9'`, bytes 48 to 57). -/
theorem os.fmtUint10_digits (k : w64) :
    ∀ c ∈ internal.strconv.fmtUint k (W64 10), 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  have hb : 2 ≤ (W64 10).toNat := by decide
  intro c hc
  unfold internal.strconv.fmtUint at hc
  rw [dif_pos hb] at hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  have hd10 : d < 10 := internal.strconv.baseDigits_lt _ hb _ d hd
  unfold internal.strconv.digitChar
  rw [if_pos hd10]
  simp only [W8, BitVec.toNat_ofInt]
  omega

theorem os.fmtUint10_ne_nil (k : w64) : internal.strconv.fmtUint k (W64 10) ≠ [] := by
  have hb : 2 ≤ (W64 10).toNat := by decide
  unfold internal.strconv.fmtUint
  rw [dif_pos hb]
  simpa using internal.strconv.baseDigits_ne_nil _ hb _

/-- **`CreateTemp`'s names are valid names** (`NameOk`), of a pattern with no `/` and no NUL: not
empty and not `.` or `..` (they hold a digit), no `/` and no NUL (the pattern's bytes and digits). -/
theorem os.tmpName_nameOk (pattern : GoString) (k : w64) (hs : slashB ∉ pattern) (hn : nulB ∉ pattern) :
    NameOk (os.tmpName pattern k) := by
  have hdig := os.fmtUint10_digits k
  obtain ⟨c0, cs, hc0⟩ : ∃ c0 cs, internal.strconv.fmtUint k (W64 10) = c0 :: cs := by
    cases h : internal.strconv.fmtUint k (W64 10) with
    | nil => exact absurd h (os.fmtUint10_ne_nil k)
    | cons c0 cs => exact ⟨c0, cs, rfl⟩
  have hc0d := hdig c0 (by rw [hc0]; simp)
  have hmem : c0 ∈ os.tmpName pattern k := by unfold os.tmpName; rw [hc0]; simp
  have hall : ∀ c ∈ os.tmpName pattern k, c ∈ pattern ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
    intro c hc
    unfold os.tmpName at hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact Or.inl (os.tmpPfx_sub _ _ hc)
    · exact Or.inr (hdig c hc)
    · exact Or.inl (os.tmpSfx_sub _ _ hc)
  have hdot : c0 ≠ dotB := by
    intro h; subst h; simp [dotB] at hc0d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h] at hmem; simp at hmem
  · intro h; rw [h] at hmem; simp at hmem; exact hdot hmem
  · intro h; rw [h] at hmem; simp at hmem; exact hdot hmem
  · intro h
    rcases hall _ h with h' | h'
    · exact hs h'
    · simp [slashB] at h'
  · intro h
    rcases hall _ h with h' | h'
    · exact hn h'
    · simp [nulB] at h'

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.prefixAndSuffix.spec : Prop :=
  ∀ (pattern : GoString), slashB ∉ pattern →
  {{ (True : IProp GF) }}
    (App (Val (@! os.prefixAndSuffix)) (Val #pattern))
  {{ RET (PairV (PairV #(os.tmpPfx pattern) #(os.tmpSfx pattern)) #interface.nil); True }}

end spec

end EtcdGrove
end Perennial

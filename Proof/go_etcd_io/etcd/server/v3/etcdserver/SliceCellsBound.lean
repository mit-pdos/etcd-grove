/-
**A fully owned slice whose elements hold a heap cell has fewer than `maxAddr` (`2^47`) elements** (split from
`KvHashSliceBound.lean`, 2026-12-23, statement unchanged, so that `types.NewURLs`' proof uses it too): Perennial's
`ownSlice_length_lt_maxAddr_of_cells` for a struct element. It belongs in Perennial (`notes/perennial-changes.md`).
Lean-first.
-/
module

public import Perennial.Golang.Theory.SliceBounds

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode BigSepL

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [preSem : go.PreSemantics]

/-- `ownSlice_length_lt_maxAddr_of_cells` for an element whose points-to holds a fully owned heap cell at `h l` of
value `g v`. -/
theorem ownSlice_length_lt_maxAddr_of_cellsF {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (h : Loc → Loc) (g : V → val)
    (hcell : ∀ (l : Loc) (v : V), typedPointsto (GF := GF) l v (DFrac.own 1) ⊢
      (heapPointsto (h l) (DFrac.own 1) (g v) : IProp GF))
    (s : GoSlice) (vs : List V) :
    (s ↦* vs : IProp GF) ⊢ ⌜(vs.length : Int) < maxAddr⌝ := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  rw [typedPointsto_unseal]; unfold typedPointstoWrap
  simp only [TypedPointsto.typedPointstoDef]
  iintro (%H | ⟨⟨⟨%_, He⟩, _⟩, %_⟩)
  · obtain ⟨_, rfl⟩ := H
    ipureintro; simp [maxAddr]
  · icases (bigSepL_mono_of_forall (PROP := IProp GF) (l := vs)
        (Φ := fun i ve => typedPointsto (arrayIndexRef V (i : Int) s.ptr) ve (DFrac.own 1))
        (Ψ := fun i ve => heapPointsto (h (arrayIndexRef V (i : Int) s.ptr)) (DFrac.own 1) (g ve))
        (fun {_ x} => hcell _ x)) $$ He with He
    icases own_cells_addrs (fun i => h (arrayIndexRef V (i : Int) s.ptr)) vs (fun _ v => g v)
      $$ He with %Hih
    obtain ⟨Hnd, Hb⟩ := Hih
    ipureintro
    have hm0 : (0 : Int) ≤ maxAddr := by simp [maxAddr]
    have em : ((maxAddr.toNat : Nat) : Int) = maxAddr := Int.toNat_of_nonneg hm0
    have hlt := nodup_length_lt_of_bounded
      ((List.range vs.length).map (fun (i : Nat) => (h (arrayIndexRef V (i : Int) s.ptr)).addr.toNat))
      maxAddr.toNat (by simp [maxAddr]) Hnd (by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have := Hb i (List.mem_range.1 hi)
        have e : (((h (arrayIndexRef V (i : Int) s.ptr)).addr.toNat : Nat) : Int) =
            (h (arrayIndexRef V (i : Int) s.ptr)).addr := Int.toNat_of_nonneg (by omega)
        omega)
    simp only [List.length_map, List.length_range] at hlt
    omega

end lemmas

end EtcdGrove
end Perennial

end

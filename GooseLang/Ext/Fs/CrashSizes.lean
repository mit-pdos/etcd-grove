/-
`OsWf.sizes` (`Ghost.lean`: the size is a crash size, every crash size at most `maxBytes`) of the
files `OsFile.land`, `OsFile.synced` and `OsFile.ofDisk` build (`Impl.lean`), in a module of its own
so that `Tests.lean`, which does not import `Ghost.lean`, has them too. Untrusted.
-/
module

public import GooseLang.Ext.Fs.Impl

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

/-- `OsWf.sizes` of a landed file, from the file's and the new size's bound. -/
theorem OsFile.sizes_land {f : OsFile} {c : OsChange} {e sz : Nat}
    (h : f.crashSizes f.size ∧ ∀ s, f.crashSizes s → s ≤ maxBytes) (hsz : sz ≤ maxBytes) :
    (f.land c e sz).crashSizes (f.land c e sz).size ∧
      ∀ s, (f.land c e sz).crashSizes s → s ≤ maxBytes := by
  have hm := h.2 _ h.1
  refine ⟨Or.inr ?_, fun s hs => ?_⟩
  · show (if c.kind.isTrunc then sz = sz else min f.size sz ≤ sz ∧ sz ≤ max f.size sz)
    split
    · rfl
    · exact ⟨Nat.min_le_right _ _, Nat.le_max_right _ _⟩
  · rcases (hs : f.crashSizes s ∨
        (if c.kind.isTrunc then s = sz else min f.size sz ≤ s ∧ s ≤ max f.size sz)) with hs | hs
    · exact h.2 s hs
    · split at hs
      · subst hs; exact hsz
      · exact Nat.le_trans hs.2 (Nat.max_le.2 ⟨hm, hsz⟩)

/-- `OsWf.sizes` of a synced file. -/
theorem OsFile.sizes_synced {f : OsFile} {busy : Nat → Prop} [DecidablePred busy]
    (h : f.crashSizes f.size ∧ ∀ s, f.crashSizes s → s ≤ maxBytes) :
    (f.synced busy).crashSizes (f.synced busy).size ∧
      ∀ s, (f.synced busy).crashSizes s → s ≤ maxBytes :=
  ⟨(rfl : f.size = f.size), fun s hs => by
    have hs' : s = f.size := hs
    subst hs'; exact h.2 _ h.1⟩

/-- `OsWf.sizes` of a file read from disk. -/
theorem OsFile.sizes_ofDisk {img : Nat → w8} {sz : Nat} (hsz : sz ≤ maxBytes) :
    (OsFile.ofDisk img sz).crashSizes (OsFile.ofDisk img sz).size ∧
      ∀ s, (OsFile.ofDisk img sz).crashSizes s → s ≤ maxBytes :=
  ⟨(rfl : sz = sz), fun s hs => by
    have hs' : s = sz := hs
    subst hs'; exact hsz⟩

end Fs
end Perennial

end

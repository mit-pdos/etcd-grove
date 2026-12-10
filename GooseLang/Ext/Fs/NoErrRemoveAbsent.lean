/-
What `NoIoErr` on one covered path `d/b` (`FsNoErrAt`, `NoErrRemoveSteps.lean`) says of an `unlink(2)`
or `rmdir(2)` of `d/b` when `b` is absent from the directory `d`: it answers `ENOENT` (`NoIoErr`'s
`PathErrno`: no outcome with errno 0 exists, and the parent is a directory). For
`os.RemoveAll.specAbsentN`'s witness (`RemoveAll` of an absent name returns `nil` when the file system
does not fail on it: the model's `unlink` and `rmdir` both answer `ENOENT`, which `RemoveAll` takes for
success; #85, A6.1, 2026-12-10). Untrusted.
-/
module

public import GooseLang.Ext.Fs.NoErrRemoveSteps

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

section step
variable [GooseExts] [GoGlobalContext] [go.BasicIntoValInj] [S : ExtSemantics fsExt] [FsSemOk]
variable {tf : GoTypeFns}

/-- **`unlink(2)` of a covered `d/b`, `b` absent from the directory `d`**: `ENOENT`. -/
theorem unlink_absent_noErrAt {d b : GoString} {j : Ino} {k : Nat} (hne : FsNoErrAt (child d b))
    {h : GMap Loc (NonAtomic val)} {st : OsState} {g : Unit} {e' : Expr}
    {h' : GMap Loc (NonAtomic val)} {st' : OsState} {g' : Unit}
    (hd : st.lookup d = some (.dir j)) (hb : NameOk b) (hw : FsTreeWf st)
    (hn : st.tree.entry j b = none)
    (hs : S.step tf "Unlink" (PairV (osTokV k) (#(child d b))) h st g e' h' st' g') :
    e' = Val (#ENOENT) := by
  obtain ⟨⟨Sio, -, h1, -, hp⟩, hfit⟩ := hne
  have hcov : IoCovers Sio "Unlink" (PairV (osTokV k) (#(child d b))) st :=
    ⟨k, child d b, rfl, hp _ rfl, hfit⟩
  have hl : st.lookup (child d b) = st.tree.entry j b := lookup_child hw.roots hd hb
  have hno : ¬ ∃ e'' st'', IsFsStep "Unlink" (PairV (osTokV k) (#(child d b))) st e'' st'' ∧
      ErrnoZero "Unlink" e'' := by
    rintro ⟨e'', st'', ⟨p2, k2, s2, hv2, -, -, hr⟩, hz⟩
    obtain ⟨rfl, rfl⟩ := tokPath_inj hv2
    simp only [ErrnoZero] at hz
    rcases hr with ⟨-, i, -, -, hli, -⟩ | ⟨e, he, rfl, -⟩
    · rw [hl, hn] at hli; cases hli
    · injection hz with hz; exact he (go.intoVal_inj hz)
  obtain ⟨k3, p3, hv3, hen, -⟩ := noIoErr_pathErrno (Sio := Sio) hs hcov hno
  obtain ⟨rfl, rfl⟩ := tokPath_inj hv3
  exact hen ⟨by rw [hl, hn], _, parent_child hd hb⟩

/-- **`rmdir(2)` of a covered `d/b`, `b` absent from the directory `d`**: `ENOENT`. -/
theorem rmdir_absent_noErrAt {d b : GoString} {j : Ino} {k : Nat} (hne : FsNoErrAt (child d b))
    {h : GMap Loc (NonAtomic val)} {st : OsState} {g : Unit} {e' : Expr}
    {h' : GMap Loc (NonAtomic val)} {st' : OsState} {g' : Unit}
    (hd : st.lookup d = some (.dir j)) (hb : NameOk b) (hw : FsTreeWf st)
    (hn : st.tree.entry j b = none)
    (hs : S.step tf "Rmdir" (PairV (osTokV k) (#(child d b))) h st g e' h' st' g') :
    e' = Val (#ENOENT) := by
  obtain ⟨⟨Sio, -, h1, -, hp⟩, hfit⟩ := hne
  have hcov : IoCovers Sio "Rmdir" (PairV (osTokV k) (#(child d b))) st :=
    ⟨k, child d b, rfl, hp _ rfl, hfit⟩
  have hl : st.lookup (child d b) = st.tree.entry j b := lookup_child hw.roots hd hb
  have hno : ¬ ∃ e'' st'', IsFsStep "Rmdir" (PairV (osTokV k) (#(child d b))) st e'' st'' ∧
      ErrnoZero "Rmdir" e'' := by
    rintro ⟨e'', st'', ⟨p2, k2, s2, hv2, -, -, hr⟩, hz⟩
    obtain ⟨rfl, rfl⟩ := tokPath_inj hv2
    simp only [ErrnoZero] at hz
    rcases hr with ⟨-, J', -, -, ⟨hli, -⟩, -⟩ | ⟨e, he, rfl, -⟩
    · rw [hl, hn] at hli; cases hli
    · injection hz with hz; exact he (go.intoVal_inj hz)
  obtain ⟨k3, p3, hv3, hen, -⟩ := noIoErr_pathErrno (Sio := Sio) hs hcov hno
  obtain ⟨rfl, rfl⟩ := tokPath_inj hv3
  exact hen ⟨by rw [hl, hn], _, parent_child hd hb⟩

end step

end Fs
end Perennial

end

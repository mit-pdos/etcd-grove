/- Lean-first (no Rocq counterpart).

What `NoIoErr` on one covered path `d/b` (`FsNoErrAt`) says of an `unlink(2)` or `rmdir(2)` of it when
`b` is absent from the directory `d`: `ENOENT` (`PathErrno`'s `Unlink`/`Rmdir` cases), from the
semantics' own step, as `NoErrRemoveSteps.lean`'s for a present `b` (2026-12-11, for
`os.RemoveAll.specAbsentSNE`). Untrusted.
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

/-- **`unlink(2)` of a covered absent `d/b`**: `ENOENT`. -/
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
  have hl : st.lookup (child d b) = none := by rw [lookup_child hw.roots hd hb, hn]
  have hno : ¬ ∃ e'' st'', IsFsStep "Unlink" (PairV (osTokV k) (#(child d b))) st e'' st'' ∧
      ErrnoZero "Unlink" e'' := by
    rintro ⟨e'', st'', ⟨p2, k2, s2, hv2, -, -, hr⟩, hz⟩
    obtain ⟨rfl, rfl⟩ := tokPath_inj hv2
    simp only [ErrnoZero] at hz
    rcases hr with ⟨-, i, -, -, hli, -⟩ | ⟨e, he, rfl, -⟩
    · rw [hl] at hli; cases hli
    · injection hz with hz; exact he (go.intoVal_inj hz)
  obtain ⟨k3, p3, hv3, hnone, -⟩ := noIoErr_pathErrno (Sio := Sio) hs hcov hno
  obtain ⟨rfl, rfl⟩ := tokPath_inj hv3
  exact hnone ⟨hl, ⟨_, parent_child hd hb⟩⟩

/-- **`rmdir(2)` of a covered absent `d/b`**: `ENOENT`. -/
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
  have hl : st.lookup (child d b) = none := by rw [lookup_child hw.roots hd hb, hn]
  have hno : ¬ ∃ e'' st'', IsFsStep "Rmdir" (PairV (osTokV k) (#(child d b))) st e'' st'' ∧
      ErrnoZero "Rmdir" e'' := by
    rintro ⟨e'', st'', ⟨p2, k2, s2, hv2, -, -, hr⟩, hz⟩
    obtain ⟨rfl, rfl⟩ := tokPath_inj hv2
    simp only [ErrnoZero] at hz
    rcases hr with ⟨-, J', -, -, ⟨hli, -⟩, -⟩ | ⟨e, he, rfl, -⟩
    · rw [hl] at hli; cases hli
    · injection hz with hz; exact he (go.intoVal_inj hz)
  obtain ⟨k3, p3, hv3, hnone, -⟩ := noIoErr_pathErrno (Sio := Sio) hs hcov hno
  obtain ⟨rfl, rfl⟩ := tokPath_inj hv3
  exact hnone ⟨hl, ⟨_, parent_child hd hb⟩⟩

end step

end Fs
end Perennial

end

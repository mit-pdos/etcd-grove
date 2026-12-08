/-
**A directory read under no I/O error** (hNS H7, N1-b; ledger 2026-12-08): every step of a read of a
covered directory fd (`IoCovers "DirReadNext"`, by inode) whose untouched names were all seen ends with
errno 0 or `ENOENT`, when every inode is covered (`NoIoErr`'s `DirReadNext` clause): a step with errno 0
exists from the state (a name seen and not yet returned, else the end), so `NoIoErr` makes the step's
outcome `ErrnoZero`. A step lemma under a state fact, as `openat_noErr` (`TreeSharedAt.lean`); it
changes no trusted definition. Untrusted.
-/
module

public import GooseLang.Ext.Fs.FsNoErr

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

section step
variable [GooseExts] [GoGlobalContext] [S : ExtSemantics fsExt]
variable {tf : GoTypeFns}

/-- Every step of a directory read on a covered fd whose untouched names were all seen ends with
errno 0 or `ENOENT`, when every inode is covered (`NoIoErr`'s `DirReadNext` clause). -/
theorem dirReadNext_noErr {Sio : IoSet} [h1 : FsStepSat (NoIoErr Sio)] (hS : ∀ st i, Sio.ino st i)
    {fd : w64} {df : OsDirFd} {u s r : GoString → Bool} {h : GMap Loc (NonAtomic val)}
    {st : OsState} {e' : Expr} {h' : GMap Loc (NonAtomic val)} {st' : OsState}
    (hdf : st.proc.dfds !! fd = some df) (hcur : df.rd.cur st df.ino = some (u, s, r))
    (hus : ∀ b, u b = true → s b = true)
    (hs : S.step tf "DirReadNext" (#fd) h st () e' h' st' ()) :
    ∃ (b : GoString) (dn e : w64), e' = Val (PairV (#b) (PairV (#dn) (#e))) ∧ (e = 0 ∨ e = ENOENT) := by
  have hcov : IoCovers Sio "DirReadNext" (#fd) st := ⟨fd, df, rfl, hdf, hS _ _⟩
  have hex : ∃ e'' st'', IsFsStep "DirReadNext" (#fd) st e'' st'' ∧ ErrnoZero "DirReadNext" e'' := by
    by_cases hb : ∃ b, s b = true ∧ r b = false
    · obtain ⟨b, hsb, hrb⟩ := hb
      exact ⟨_, _, ⟨fd, df, u, s, r, rfl, hdf, hcur, .inl ⟨b, hsb, hrb, rfl, rfl⟩⟩,
        b, 0, 0, rfl, .inl rfl⟩
    · have hall : ∀ b, u b = true → present st df.ino b = true → r b = true := by
        intro b hu _
        cases hr : r b with
        | true => rfl
        | false => exact absurd ⟨b, hus b hu, hr⟩ hb
      exact ⟨_, _, ⟨fd, df, u, s, r, rfl, hdf, hcur, .inr (.inl ⟨hall, rfl, rfl⟩)⟩,
        [], 1, 0, rfl, .inl rfl⟩
  have hz := (h1.sat "DirReadNext" (#fd) h st () e' h' st' () hs (by simp [StallOp]) hcov).1 hex
  exact hz

end step

end Fs
end Perennial

end

/-
`ClearCut.lean`'s cut-clearing sync with no error (Lean-first, no Rocq counterpart): `wp_osFsyncDC`
under `NoIoErr`, every inode covered, as `wp_osFsyncNE` is `wp_osFsync`'s. For a client whose spec,
like `syscall.Fdatasync.spec`, splits on `FsNoErrIno` (when it holds the sync returns 0).
-/
module

public import GooseLang.Ext.Fs.ClearCut
public import GooseLang.Ext.Fs.NoIoErrSpecs

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- **`wp_osFsyncDC` with no error** (under `NoIoErr`, every inode covered): the file durable, its
cut cleared. -/
theorem wp_osFsyncDCNE {Sio : IoSet} [FsStepSat (NoIoErr Sio)] (hS : ∀ st i, Sio.ino st i)
    (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (lo : Nat) (xs : List ByteG)
    (rs : List (Nat × DFrac × List ByteG)) (hdur : ∀ r ∈ rs, ∀ y ∈ r.2.2, y = durB y.1)
    (hall : ∀ b, b < m.size →
      (lo ≤ b ∧ b < lo + xs.length) ∨ ∃ r ∈ rs, r.1 ≤ b ∧ b < r.1 + r.2.2.length)
    (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino (DFrac.own 1) m -∗
      osBytes (L := L) d.ino lo (DFrac.own 1) xs -∗
      ([∗list] r ∈ rs, osBytes (L := L) d.ino r.1 r.2.1 r.2.2) -∗
      (osMeta (L := L) d.ino (DFrac.own 1) { m.synced with cut := none } -∗
        osBytes (L := L) d.ino lo (DFrac.own 1) (xs.map (fun x => durB x.1)) -∗
        osFd (L := L) fd dq d -∗ ([∗list] r ∈ rs, osBytes (L := L) d.ino r.1 r.2.1 r.2.2) -∗
        Φ (#(0 : w64))) -∗
      WP (ExternalOp fsExt.name "Fsync" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv Hfd Hm Hb Hrs HΦ
  iapply wp_ext_post "Fsync" (#fd) (by simp) (· = #(0 : w64)) (fsync_noErr hS fd) Φ
  iapply wp_osFsyncDC fd dq d m lo xs rs hdur hall hE _ $$ Hinv Hfd Hm Hb Hrs
  iintro %e Hr Hfd Hrs %he
  have he0 : e = 0 := go.intoVal_inj he
  subst he0
  icases Hr with (⟨-, Hm, Hb⟩ | ⟨%h0, -, -⟩)
  · iapply HΦ $$ Hm Hb Hfd Hrs
  · exact absurd rfl h0.1

end specs

end Fs
end Perennial

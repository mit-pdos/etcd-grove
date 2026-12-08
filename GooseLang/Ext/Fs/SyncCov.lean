/-
**What a sync is given of a file's bytes** (#88, track i88b: `syscall.Fdatasync.spec`'s coverage), and
the one `Fsync` lemma over it (Lean-first, no Rocq counterpart): `SyncCov` (none of the bytes, one run
holding every byte that may not be durable, or every byte), `SyncCov.Ok` (the run is what the coverage
takes), `OsMeta.syncedBy` (the `OsMeta` after a successful sync of that coverage), and `wp_osFsyncCov`,
`wp_osFsyncCovNE`, a case split over `wp_osFsyncB`, `wp_osFsync` and `wp_osFsyncDC` (and their
no-error forms). Untrusted: no semantics change (`Impl.lean` untouched).
-/
module

public import GooseLang.Ext.Fs.ClearCutNE
public import GooseLang.Ext.Fs.NoErrSpecsOpen

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- **What a sync is given of the file's bytes** (`syscall.Fdatasync.spec`'s coverage), and so what it
makes of the file's `OsMeta` (`OsMeta.syncedBy`):
* `noBytes`: none (`wp_osFsyncB`): `m.bsynced c`, the byte resources relating to the state's through
  the cut `c`;
* `run`: one run holding every byte that may not be durable (`OsMeta.Covers`, `wp_osFsync`):
  `m.synced`, the cut kept;
* `whole`: every byte, from 0 to the size (`wp_osFsyncDC`): `m.synced` with no cut. -/
inductive SyncCov where
  | noBytes | run | whole
  deriving DecidableEq

/-- The run `[lo, lo + n)` is what the coverage `cv` is given. -/
def SyncCov.Ok : SyncCov → OsMeta → Nat → Nat → Prop
  | .noBytes, _, _, n => n = 0
  | .run, m, lo, n => m.Covers lo n
  | .whole, m, lo, n => lo = 0 ∧ n = m.size

/-- The `OsMeta` after a successful sync of coverage `cv` (`c`: the cut a `noBytes` one sets). -/
def OsMeta.syncedBy (m : OsMeta) : SyncCov → Nat → OsMeta
  | .noBytes, c => m.bsynced c
  | .run, _ => m.synced
  | .whole, _ => { m.synced with cut := none }

@[simp] theorem OsMeta.syncedBy_size (m : OsMeta) (cv : SyncCov) (c : Nat) :
    (m.syncedBy cv c).size = m.size := by cases cv <;> rfl
@[simp] theorem OsMeta.syncedBy_maps (m : OsMeta) (cv : SyncCov) (c : Nat) :
    (m.syncedBy cv c).maps = m.maps := by cases cv <;> rfl

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- `fsync(fd)` with the bytes the coverage `cv` takes: `wp_osFsyncB` (no bytes, `xs = []`),
`wp_osFsync` (a covering run) or `wp_osFsyncDC` (every byte, `rs := []`). -/
theorem wp_osFsyncCov (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (cv : SyncCov) (lo : Nat)
    (xs : List ByteG) (hcv : cv.Ok m lo xs.length) (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino (DFrac.own 1) m -∗
      osBytes (L := L) d.ino lo (DFrac.own 1) xs -∗
      (∀ e : w64,
        ((⌜e = 0⌝ ∗ (∃ c, osMeta (L := L) d.ino (DFrac.own 1) (m.syncedBy cv c)) ∗
            osBytes (L := L) d.ino lo (DFrac.own 1) (xs.map (fun x => durB x.1))) ∨
         (⌜e ≠ 0 ∧ e ≠ EINTR⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) m ∗
            osBytes (L := L) d.ino lo (DFrac.own 1) xs)) -∗
        osFd (L := L) fd dq d -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Fsync" (Val (#fd))) @ s; E {{ Φ }} := by
  cases cv with
  | noBytes =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hcv
    subst hx
    simp only [OsMeta.syncedBy, List.map_nil]
    iintro #Hinv Hfd Hm Hbs HΦ
    iapply wp_osFsyncB fd dq d m hE Φ $$ Hinv Hfd Hm
    iintro %e Hr Hfd
    iapply HΦ $$ %e [Hr Hbs] Hfd
    icases Hr with (⟨%he, %c, Hm⟩ | ⟨%he, Hm⟩)
    · ileft; isplitr
      · ipureintro; exact he
      isplitl [Hm]
      · iexists c; iexact Hm
      · iexact Hbs
    · iright; iframe; ipureintro; exact he
  | run =>
    simp only [OsMeta.syncedBy]
    iintro #Hinv Hfd Hm Hbs HΦ
    iapply wp_osFsync fd dq d m lo xs hcv hE Φ $$ Hinv Hfd Hm Hbs
    iintro %e Hr Hfd
    iapply HΦ $$ %e [Hr] Hfd
    icases Hr with (⟨%he, Hm, Hbs⟩ | H)
    · ileft; iframe Hbs; isplitr
      · ipureintro; exact he
      iexists 0; iexact Hm
    · iright; iexact H
  | whole =>
    obtain ⟨rfl, hn⟩ := hcv
    simp only [OsMeta.syncedBy]
    iintro #Hinv Hfd Hm Hbs HΦ
    iapply wp_osFsyncDC fd dq d m 0 xs [] (fun _ h => nomatch h)
      (fun b hb => .inl ⟨Nat.zero_le _, by omega⟩) hE Φ $$ Hinv Hfd Hm Hbs []
    · iapply BigSepL.bigSepL_nil.2; iempintro
    iintro %e Hr Hfd -
    iapply HΦ $$ %e [Hr] Hfd
    icases Hr with (⟨%he, Hm, Hbs⟩ | H)
    · ileft; iframe Hbs; isplitr
      · ipureintro; exact he
      iexists 0; iexact Hm
    · iright; iexact H

/-- `wp_osFsyncCov` with no error (under `NoIoErr`, every inode covered): `wp_osFsyncBNE`,
`wp_osFsyncNE`, `wp_osFsyncDCNE`. -/
theorem wp_osFsyncCovNE {Sio : IoSet} [FsStepSat (NoIoErr Sio)] (hS : ∀ st i, Sio.ino st i)
    (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (cv : SyncCov) (lo : Nat) (xs : List ByteG)
    (hcv : cv.Ok m lo xs.length) (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino (DFrac.own 1) m -∗
      osBytes (L := L) d.ino lo (DFrac.own 1) xs -∗
      (∀ c, osMeta (L := L) d.ino (DFrac.own 1) (m.syncedBy cv c) -∗
        osBytes (L := L) d.ino lo (DFrac.own 1) (xs.map (fun x => durB x.1)) -∗
        osFd (L := L) fd dq d -∗ Φ (#(0 : w64))) -∗
      WP (ExternalOp fsExt.name "Fsync" (Val (#fd))) @ s; E {{ Φ }} := by
  cases cv with
  | noBytes =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hcv
    subst hx
    simp only [OsMeta.syncedBy, List.map_nil]
    iintro #Hinv Hfd Hm Hbs HΦ
    iapply wp_osFsyncBNE hS fd dq d m hE Φ $$ Hinv Hfd Hm
    iintro %c Hm Hfd
    iapply HΦ $$ %c Hm [Hbs] Hfd
    iexact Hbs
  | run =>
    simp only [OsMeta.syncedBy]
    iintro #Hinv Hfd Hm Hbs HΦ
    iapply wp_osFsyncNE hS fd dq d m lo xs hcv hE Φ $$ Hinv Hfd Hm Hbs
    iintro Hm Hbs Hfd
    iapply HΦ $$ %0 Hm Hbs Hfd
  | whole =>
    obtain ⟨rfl, hn⟩ := hcv
    simp only [OsMeta.syncedBy]
    iintro #Hinv Hfd Hm Hbs HΦ
    iapply wp_osFsyncDCNE hS fd dq d m 0 xs [] (fun _ h => nomatch h)
      (fun b hb => .inl ⟨Nat.zero_le _, by omega⟩) hE Φ $$ Hinv Hfd Hm Hbs []
    · iapply BigSepL.bigSepL_nil.2; iempintro
    iintro Hm Hbs Hfd -
    iapply HΦ $$ %0 Hm Hbs Hfd

end specs

end Fs
end Perennial

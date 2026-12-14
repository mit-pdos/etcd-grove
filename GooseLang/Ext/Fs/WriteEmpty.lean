/-
WP specs of a zero-byte `write(2)` (`WriteEmpty`, `Impl.lean`; 2026-12-11, etcd-grove#92): any errno,
nothing changing; on a writable fd of a file, errno 0 when the file system does not fail on any file
(`FsNoErrIno`: `NoIoErr`'s `WriteEmpty` clause). The `os` model's `Write` of an empty slice issues it
(`models/os/model.go`). Untrusted.
-/
module

public import GooseLang.Ext.Fs.Specs
public import GooseLang.Ext.Fs.NoIoErrSpecs

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- A zero-byte `write(fd)` with a resource `P` that tells a fact `R` of the state: an errno that the
semantics' steps from such a state give (`hR`; `P` back), nothing changing. -/
theorem wp_osWriteEmptyG (fd : w64) (hE : ↑osN ⊆ E) (P : IProp GF) (R : OsState → Prop)
    (Ψ : w64 → Prop)
    (hP : ∀ st Γb Γm Γf Γt h, osWorld (L := L) st Γb Γm Γf Γt h -∗ P -∗ ⌜R st⌝)
    (hR : ∀ h st e' h' st', R st →
      ExtSemantics.step (E := fsExt) GoLocalContext.typeFns "WriteEmpty" (#fd) h st () e' h' st' () →
      ∀ e : w64, e' = Val (#e) → Ψ e)
    (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ P -∗ (∀ e : w64, ⌜Ψ e⌝ -∗ P -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "WriteEmpty" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv HP HΦ
  iapply wp_os_stepX "WriteEmpty" _ Φ (by simp [val.isPanic]) hE (by simp [DataOp]) $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  icases hP st Γb Γm Γf Γt h $$ Hw HP with %hRst
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  icases cellsRes_lookup h _ $$ Hσ Hcells with %Hag
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, h, st, ⟨fd, 0, rfl, rfl, rfl⟩, mapsFresh_same rfl, heapRendered_same hwf rfl rfl Hag⟩
  inext
  iintro %e' %h' %st' %Hst
  obtain ⟨⟨Hst0, Hfr, Hr⟩, Hsem⟩ := Hst
  have Hst := Hst0
  simp only [IsFsStep] at Hst
  obtain ⟨fd', e, -, rfl, rfl⟩ := Hst
  have hΨ := hR _ _ _ _ _ hRst Hsem e rfl
  imod cells_same hwf hwf Hr Hfr rfl rfl $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
  · iframe
  imodintro
  iexists Γb, Γm, Γf, Γt
  iframe
  isplitr
  · ipureintro; exact ⟨hwf, hcoh⟩
  iapply wp_value'
  iapply HΦ $$ %e %hΨ HP

/-- **A zero-byte `write(fd)`**: any errno, nothing changing. -/
theorem wp_osWriteEmpty (fd : w64) (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ (∀ e : w64, Φ (#e)) -∗
      WP (ExternalOp fsExt.name "WriteEmpty" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv HΦ
  iapply wp_osWriteEmptyG fd hE emp (fun _ => True) (fun _ => True)
    (fun _ _ _ _ _ _ => by iintro - -; ipureintro; trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) Φ
    $$ Hinv [] [HΦ]
  · iempintro
  iintro %e - -
  iapply HΦ

/-- **A zero-byte `write(fd)` of a writable fd of a file** (`osFd`, any fraction): errno 0 when the
file system does not fail on any file (`NoIoErr`'s `WriteEmpty` clause, every inode covered). -/
theorem wp_osWriteEmptyW (fd : w64) (dq : DFrac) (d : OsFd) (hw : d.writable = true)
    (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗
      (∀ e : w64, ⌜FsNoErrIno → e = 0⌝ -∗ osFd (L := L) fd dq d -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "WriteEmpty" (Val (#fd))) @ s; E {{ Φ }} := by
  have hP : ∀ st Γb Γm Γf Γt h, osWorld (L := L) st Γb Γm Γf Γt h -∗ osFd (L := L) fd dq d -∗
      ⌜FdOpen st fd d⌝ := by
    intro st Γb Γm Γf Γt h
    iintro Hw Hfd
    unfold osWorld osFd
    icases Hw with ⟨%Hwc, -, -, HAf, -⟩
    icases gFdElem_lookup _ _ _ _ _ _ $$ HAf Hfd with %Hfdl
    ipureintro
    have hfd : st.proc.fds !! fd = some d := Hwc.2.fds ▸ Hfdl
    exact hfd
  have hR : ∀ h st e' h' st', FdOpen st fd d →
      ExtSemantics.step (E := fsExt) GoLocalContext.typeFns "WriteEmpty" (#fd) h st () e' h' st' () →
      ∀ e : w64, e' = Val (#e) → (FsNoErrIno → e = 0) := by
    intro h st e' h' st' hfd hs e he hne
    obtain ⟨Sio, hi, h1, -, -⟩ := hne
    have hcov : IoCovers Sio "WriteEmpty" (#fd) st := ⟨fd, d, rfl, hfd, hw, hi _ _⟩
    have hex : ∃ e'' st'', IsFsStep "WriteEmpty" (#fd) st e'' st'' ∧ ErrnoZero "WriteEmpty" e'' :=
      ⟨Val (#(0 : w64)), st, ⟨fd, 0, rfl, rfl, rfl⟩, rfl⟩
    have hz : e' = Val (#(0 : w64)) := (h1.sat "WriteEmpty" (#fd) h st () e' h' st' () hs
      (by simp [StallOp]) hcov).1 hex
    rw [he] at hz
    injection hz with hz
    exact go.intoVal_inj hz
  iintro #Hinv Hfd HΦ
  iapply wp_osWriteEmptyG fd hE (osFd (L := L) fd dq d) (fun st => FdOpen st fd d)
    (fun e => FsNoErrIno → e = 0) hP hR Φ $$ Hinv Hfd
  iintro %e %he Hfd
  iapply HΦ $$ %e %he Hfd

end specs

end Fs
end Perennial

end

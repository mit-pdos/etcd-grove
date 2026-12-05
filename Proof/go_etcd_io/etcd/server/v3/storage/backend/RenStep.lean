/-
# The snapshot backend's rename lent to its caller (B4-R R4 point 3, Q3; ledger 2026-12-05)

`os.Rename(<j>.snap.db, db)` (`storage.OpenSnapshotBackend`, `storage/backend.go`) logs one entry. A caller whose
crash promise is about the two names (the restart's keep slot, `srvFilesLent`: `stopped → renamed j`) must change
it at that step, not after it. `renStep src dst γ Qr` is the caller's update at the rename's commit: given the
inode-level values the rename finds (the directory spines, the two claims' histories `h h'`, the renamed file `is`,
the open database `γ`'s old file `i0`) and fractions `r1`, `r2` of the two claims, an `osAUnc` (its opening gets
the generation's `notCrashed`, `Proof/os/SharedAu.lean`) that gives the fractions back with the outcome and, when
the rename took effect, the caller's `Qr is`. The claims themselves stay with code (`fileAt`, `bPath`): the update
gets only the fractions the proof lends it.

* `renStep_plain`: the update that keeps its fractions and commits unchanged (`Qr := True`), what a caller with no
  crash promise passes (`applySnapshot`, `recoverSnapshot`'s plain route).
* `fileAtI path i D`: `fileAt path D` at a known inode (`fileAtI_fileAt`).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import Spec.os.RenameS

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode
open Fs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The caller's update at the rename of `src` onto `dst`** (see the file header): for the values the rename
finds, the fractions `r1`, `r2` of the two claims given, an `osAUnc` over them that gives them back with the
outcome, and `Qr is` if the rename took effect. (Trivial without the file system's instances, where `fileAt` is
`False`: so that the plain update needs no premise.) -/
def renStep (src dst : GoString) (γ : DBNames) (Qr : Ino → IProp GF) : IProp GF :=
  iprop(⌜theFs GF = none⌝ ∨ onFs iprop(∀ (R : Roots) (d bs bt : GoString) (j j' is i0 : Ino) (h h' : NamesH) (r1 r2 : Qp),
    ⌜src = child d bs ∧ dst = child d bt ∧ h.cur !! bs = some (.file is) ∧ h'.cur !! bt = some (.file i0)⌝ -∗
    bbolt.boltIno γ i0 -∗ osNames j (.only [bs]) (DFrac.own r1) h -∗ osNames j' (.only [bt]) (DFrac.own r2) h' -∗
    osAUnc iprop(osNames j (.only [bs]) (DFrac.own r1) h ∗ osNames j' (.only [bt]) (DFrac.own r2) h')
      (renFileOut j j' is (.only [bs]) (.only [bt]) bs bt h h' (DFrac.own r1) (DFrac.own r2))
      (fun o => iprop(renFileOut j j' is (.only [bs]) (.only [bt]) bs bt h h' (DFrac.own r1) (DFrac.own r2) o ∗
        (⌜o.isSome⌝ -∗ Qr is)))))

instance renameEntF_persistent [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (src dst : GoString) (x : Nat) :
    Persistent (renameEntF (GF := GF) src dst x) := by
  unfold renameEntF; infer_instance

/-- **The file at `path` holding `D`, at the inode `i`** (`fileAt` with its inode known). -/
def fileAtI (path : GoString) (i : Ino) (D : Data) : IProp GF :=
  onFs iprop(nameAtF path i ∗ bbolt.fileHoldsM i D)

theorem fileAtI_fileAt (path : GoString) (i : Ino) (D : Data) :
    fileAtI (GF := GF) path i D ⊢ fileAt path D := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [fileAtI, onFs_none hfs]
    iintro H; iexfalso; iexact H
  · simp only [fileAtI, fileAt, onFs_some hfs, fileAtF]
    iintro H
    iexists i
    iexact H

/-- **The plain caller's update** (see the file header): it keeps the fractions it is given, and commits unchanged. -/
theorem renStep_plain (src dst : GoString) (γ : DBNames) :
    ⊢ renStep (GF := GF) src dst γ (fun _ => iprop(True)) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · unfold renStep
    ileft; ipureintro; exact hfs
  · unfold renStep
    iright
    simp only [onFs_some hfs]
    iintro %R %d %bs %bt %j %j' %is %i0 %h %h' %r1 %r2 %_ #_ H1 H2
    iapply osAUnc_coiter _ _ _ iprop(osNames j (.only [bs]) (DFrac.own r1) h ∗
        osNames j' (.only [bt]) (DFrac.own r2) h') $$ [] [$H1 $H2]
    iintro !> Hα
    unfold osAUncPre
    iintro Hnc
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iframe Hα Hnc
    isplit
    · iintro Hα
      imod Hmask with -
      imodintro
      iexact Hα
    · iintro %o Hβ
      imod Hmask with -
      imodintro
      isplitl [Hβ]
      · iexact Hβ
      · iintro %_
        itrivial

end defs

end backend
end EtcdGrove
end Perennial

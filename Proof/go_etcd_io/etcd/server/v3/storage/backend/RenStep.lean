/-
# The snapshot backend's rename lent to its caller (B4-R R4 point 3, Q3; ledger 2026-12-05)

`os.Rename(<j>.snap.db, db)` (`storage.OpenSnapshotBackend`, `storage/backend.go`) logs one entry. A caller whose
crash promise is about the two names (the restart's keep slot, `srvFilesLent`: `stopped → renamed j`) must change
it at that step, not after it. `renStep src dst γ s1 s2 F Qr` is the caller's update at the rename's commit: given the
inode-level values the rename finds (the directory spines, the two claims' histories `h h'`, the renamed file `is`,
the open database `γ`'s old file `i0`), fractions `r1`, `r2` of the two claims and the moved file `F is` ((a),
etcd-grove-03 #50 7440876005), an `osAUnc` (its opening gets
the generation's `notCrashed`, `Proof/os/SharedAu.lean`) that gives the fractions back with the outcome and, when
the rename took effect, the caller's `Qr is` (what it leaves of the file, for code). The claims themselves stay
with code (`fileAt`, `bPath`): the update gets only the fractions the proof lends it, and the file.

* `renStep_plain`: the update that keeps its fractions and commits unchanged, passing the file through (`Qr := F`),
  what a caller with no
  crash promise passes (`applySnapshot`, `recoverSnapshot`'s plain route).
* `fileAtI path q i J F`: the claim on `path` at `q` naming the inode `i`, in the directory `J`, with `F i`
  (`fileAtI_fileAt`).
* `fileAtID path q i J F` ((O2′)): `fileAtI` with the name's crash promise at the claim's own history (`nameAtFQJD`),
  what `OpenSnapshotBackend`'s continuation receives (`fileAtID_fileAtI`).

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

/-- **A claim's fraction with the caller's share added** ((F), etcd-grove-03 #50 7437431476): `none`, a caller holding
the whole claim in code, nothing added; `some s`, a caller whose row keeps the fraction `s`. -/
def fracPlus (l : Qp) : Option Qp → Qp
  | none => l
  | some s => l + s

/-- **Code's fraction `c` and the caller's share `s` make the whole claim.** -/
def fracRest (c : Qp) : Option Qp → Prop
  | none => c = 1
  | some s => c + s = 1

/-- Code keeping half its fraction `c`, the update's fraction (code's other half and the caller's share) completes the
claim. -/
theorem fracRest_half (c : Qp) (s : Option Qp) (h : fracRest c s) : c.half + fracPlus c.half s = 1 := by
  cases s with
  | none =>
    simp only [fracRest] at h
    subst h
    exact Qp.half_add_half 1
  | some s =>
    simp only [fracRest] at h
    simp only [fracPlus]
    have hv := congrArg Subtype.val h
    apply Subtype.ext
    simp only [Qp.val_add, Qp.val_half, Qp.val_one] at hv ⊢
    grind

/-- **The caller's update at the rename of `src` onto `dst`** (see the file header): for the values the rename
finds, the fractions `l1`, `l2` of code's claims lent, an `osAUnc` over them with the caller's shares `s1`, `s2` added
(`fracPlus`: the row's fractions, which the caller's opening adds), that gives code's lent fractions back with the
outcome, and `Qr is` if the rename took effect. (Trivial without the file system's instances, where `fileAtQ` is
`False`: so that the plain update needs no premise.) ((F), 2026-12-05) The shares `s1 s2` added; until then the update
had code's lent fractions only. ((a), 2026-12-05, etcd-grove-03 #50 7440876005) The moved file's predicate `F`: the
update receives `F is` (code passes the file part to it at the commit) and `Qr is` is what it leaves; until then the
file stayed framed in code across the call. ((J1), 2026-12-05, etcd-grove-03 #50 7442029890) The destination's
directory named, `j'` (a parameter, the directory of code's `bPathQ γ dst c2 j'`): the update's claim on `dst` is in the
directory the caller knows; until then `j'` was the update's own binder, so a caller holding a share of the claim at a
known directory could not join the two. The two names' validity (`NameOk bs ∧ NameOk bt`) among the update's facts:
with it a caller knowing `dst = child d' b'` learns `bt = b'` (`child`'s injectivity needs both names valid). ((a′),
2026-12-09, #92 H7-lend, ledger "`renStep`'s source directory") The source's directory is the destination's `j'` too
(`os.Rename.spec`'s two names are in one directory, `parentOf src = parentOf dst`): until then the update's own binder, so
a caller holding a share of the source's claim could not join it to code's. -/
def renStep (src dst : GoString) (γ : DBNames) (s1 s2 : Option Qp) (j' : Ino) (F Qr : Ino → IProp GF) : IProp GF :=
  iprop(⌜theFs GF = none⌝ ∨ onFs iprop(∀ (R : Roots) (d bs bt : GoString) (is i0 : Ino) (h h' : NamesH) (l1 l2 : Qp),
    ⌜src = child d bs ∧ dst = child d bt ∧ NameOk bs ∧ NameOk bt ∧ h.cur !! bs = some (.file is) ∧
      h'.cur !! bt = some (.file i0)⌝ -∗
    bbolt.boltIno γ i0 -∗ osNames j' (.only [bs]) (DFrac.own l1) h -∗ osNames j' (.only [bt]) (DFrac.own l2) h' -∗
    F is -∗ osAUnc iprop(osNames j' (.only [bs]) (DFrac.own (fracPlus l1 s1)) h ∗
        osNames j' (.only [bt]) (DFrac.own (fracPlus l2 s2)) h')
      (renFileOut j' j' is (.only [bs]) (.only [bt]) bs bt h h' (DFrac.own (fracPlus l1 s1))
        (DFrac.own (fracPlus l2 s2)))
      (fun o => iprop(renFileOut j' j' is (.only [bs]) (.only [bt]) bs bt h h' (DFrac.own l1) (DFrac.own l2) o ∗
        (⌜o.isSome⌝ -∗ Qr is)))))

/-- `nameAtF` at code's fraction `q` of the claim ((F)). -/
def nameAtFQ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (path : GoString) (q : Qp) (i : Ino) : IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = some (.file i) ∧ PathFits path⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (DFrac.own q) h)

/-- ((J1), 2026-12-05) `nameAtFQ` with the directory named: the name `path` = `d/b`, the entry `b` of the directory
`J`. -/
def nameAtFQJ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (path : GoString) (q : Qp) (i J : Ino) : IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (qc : Qp) (h : NamesH),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = some (.file i) ∧ PathFits path⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗ osNames J (.only [b]) (DFrac.own q) h)

theorem nameAtFQ_J [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (path : GoString) (q : Qp) (i : Ino) :
    nameAtFQ (GF := GF) path q i ⊣⊢ ∃ J : Ino, nameAtFQJ path q i J := by
  unfold nameAtFQ nameAtFQJ
  constructor
  · iintro ⟨%R, %d, %b, %dq, %J, %qc, %h, H⟩
    iexists J, R, d, b, dq, qc, h
    iexact H
  · iintro ⟨%J, %R, %d, %b, %dq, %qc, %h, H⟩
    iexists R, d, b, dq, J, qc, h
    iexact H

/-- `fileFreeF` at code's fraction `q` of the claim ((F)). -/
def fileFreeFQ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (path : GoString) (q : Qp) : IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = none ∧ PathFits path⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (DFrac.own q) h)

/-- `fileAt` at code's fraction `q` of the claim ((F)), the file `F i` ((a), 2026-12-05: generalized in place over the
file predicate; today's `fileAt` at `F := fun i => onFs (bbolt.fileHoldsM i D)`; `F` over the instances by `onFs`). -/
def fileAtQ (path : GoString) (q : Qp) (F : Ino → IProp GF) : IProp GF :=
  onFs iprop(∃ i : Ino, nameAtFQ path q i ∗ F i)

/-- `bPath` at code's fraction `q` of the claim ((F)), in the directory `J` ((J1), 2026-12-05, etcd-grove-03 #50
7442029890: generalized in place with the directory named, for `renStep`'s update to join a caller's share of the claim
at a known directory; until then the directory was existential, `nameAtFQ`'s). -/
def bPathQ (γ : DBNames) (path : GoString) (q : Qp) (J : Ino) : IProp GF :=
  onFs iprop(∃ i : Ino, bbolt.boltIno γ i ∗ nameAtFQJ path q i J)

/-- `fileFree` at code's fraction `q` of the claim ((F)). -/
def fileFreeQ (path : GoString) (q : Qp) : IProp GF := onFs (fileFreeFQ path q)

theorem nameAtFQ_one [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (path : GoString) (i : Ino) :
    nameAtFQ (GF := GF) path 1 i = nameAtF path i := rfl
/-- ((J1)) The whole claim is `bPath`, in some directory. -/
theorem bPath_bPathQ (γ : DBNames) (path : GoString) : bPath (GF := GF) γ path ⊣⊢ ∃ J : Ino, bPathQ γ path 1 J := by
  unfold bPath bPathQ
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    constructor
    · iintro H; iexfalso; iexact H
    · iintro ⟨%J, H⟩; iexact H
  · letI := S; letI := ok; letI := has
    simp only [onFs_some hfs, ← nameAtFQ_one]
    constructor
    · iintro ⟨%i, #Hb, Hn⟩
      icases (nameAtFQ_J path 1 i).1 $$ Hn with ⟨%J, Hn⟩
      iexists J, i
      iframe Hb Hn
    · iintro ⟨%J, %i, #Hb, Hn⟩
      iexists i
      iframe Hb
      iapply (nameAtFQ_J path 1 i).2
      iexists J
      iexact Hn
theorem fileFreeQ_one (path : GoString) : fileFreeQ (GF := GF) path 1 = fileFree path := rfl

instance renameEntF_persistent [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (src dst : GoString) (x : Nat) :
    Persistent (renameEntF (GF := GF) src dst x) := by
  unfold renameEntF; infer_instance

/-- **The file at `path` at the inode `i`, `F i`** (`fileAt` with its inode known), at code's fraction `q` of the
claim ((F), 2026-12-05: generalized in place, `q := 1` the whole claim; (a), 2026-12-05: over the file predicate `F`,
today's at `F := fun i => onFs (bbolt.fileHoldsM i D)`; (J1), 2026-12-05, etcd-grove-03 #50 7442029890: in the
directory `J`, the destination's of `os.Rename`, for the caller's continuation to join its share of the claim). -/
def fileAtI (path : GoString) (q : Qp) (i J : Ino) (F : Ino → IProp GF) : IProp GF :=
  onFs iprop(nameAtFQJ path q i J ∗ F i)

theorem fileAtI_fileAt (path : GoString) (i J : Ino) (D : Data) :
    fileAtI (GF := GF) path 1 i J (fun i => onFs (bbolt.fileHoldsM i D)) ⊢ fileAt path D := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [fileAtI, onFs_none hfs]
    iintro H; iexfalso; iexact H
  · letI := S; letI := ok; letI := has
    simp only [fileAtI, fileAt, onFs_some hfs, fileAtF, ← nameAtFQ_one]
    iintro ⟨Hn, Hf⟩
    iexists i
    iframe Hf
    iapply (nameAtFQ_J path 1 i).2
    iexists J
    iexact Hn

/-- **The plain caller's update** (see the file header): it keeps the fractions it is given, and commits unchanged,
the file passed through. -/
theorem renStep_plain (src dst : GoString) (γ : DBNames) (J : Ino) (F : Ino → IProp GF) :
    ⊢ renStep (GF := GF) src dst γ none none J F F := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · unfold renStep
    ileft; ipureintro; exact hfs
  · unfold renStep
    iright
    simp only [onFs_some hfs]
    iintro %R %d %bs %bt %is %i0 %h %h' %r1 %r2 %_ #_ H1 H2 HF
    simp only [fracPlus]
    iapply osAUnc_coiter _ _ _ iprop((osNames J (.only [bs]) (DFrac.own r1) h ∗
        osNames J (.only [bt]) (DFrac.own r2) h') ∗ F is) $$ [] [$H1 $H2 $HF]
    iintro !> ⟨Hα, HF⟩
    unfold osAUncPre
    iintro Hnc
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iframe Hα Hnc
    isplit
    · iintro Hα
      imod Hmask with -
      imodintro
      isplitl [Hα]
      · iexact Hα
      · iexact HF
    · iintro %o Hβ
      imod Hmask with -
      imodintro
      isplitl [Hβ]
      · iexact Hβ
      · iintro %_
        iexact HF

/-- ((a), 2026-12-05) **A durable settled file is `fileAtQ` at the whole claim with its settled file**: what
`OpenSnapshotBackend` hands `os.Rename` of the snapshot file (`snapHeld`'s `fileAtDurS`), its crash promise dropped. -/
theorem fileAtDurS_fileAtQ (path : GoString) (D : Data) :
    fileAtDurS (GF := GF) path D ⊢ fileAtQ path 1 (fun i => onFs (bbolt.fileHoldsMDurS i D)) := by
  unfold fileAtDurS fileAtQ
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro H; iexact H
  · letI := S; letI := ok; letI := has
    simp only [onFs_some hfs]
    iintro H
    icases fileAtCrashFS_split path D durNamed $$ H with ⟨%j, %b, %h, %i, Hn, -, Hf⟩
    iexists i
    iframe Hf
    iunfold nameAtFQH at Hn
    icases Hn with ⟨%R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hc, Hn⟩
    iunfold nameAtFQ
    iexists R, d, b, dq, j, qc, h
    iframe Hp Hc Hn Hinv Hsh
    ipureintro; exact hp

/-- ((a)) The renamed settled file at the whole claim is the plain `fileAt` (the plain callers' continuation). -/
theorem fileAtI_durS_fileAt (path : GoString) (i J : Ino) (D : Data) :
    fileAtI (GF := GF) path 1 i J (fun i => onFs (bbolt.fileHoldsMDurS i D)) ⊢ fileAt path D := by
  refine .trans ?_ (fileAtI_fileAt path i J D)
  unfold fileAtI
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro H; iexact H
  · letI := S; letI := ok; letI := has
    simp only [onFs_some hfs]
    iintro ⟨Hn, Hf⟩
    iframe Hn
    iapply bbolt.fileHoldsMDur_holds
    iapply bbolt.fileHoldsMDurS_dur $$ Hf

/-- ((O2′), 2026-12-05, ledger) **`nameAtFQJ` with the name's crash promise**: the claim on `path` = `d/b` at `q`, naming
the inode `i`, and every crash leaving `b` naming `i` (`nameCrash h J b (durNamed i)`, at the claim's own history `h`):
the renamed name as `OpenSnapshotBackend` hands it back after syncing the directory past every entry of `h`. -/
def nameAtFQJD [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (path : GoString) (q : Qp) (i J : Ino) : IProp GF :=
  iprop(∃ (R : Roots) (d b : GoString) (dq : DFrac) (qc : Qp) (h : NamesH),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = some (.file i) ∧ PathFits path⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗ osNames J (.only [b]) (DFrac.own q) h ∗
    nameCrash h J b (durNamed i))

/-- ((O2′), 2026-12-05, ledger) **`fileAtI` with the name durable** (`nameAtFQJD`): what `OpenSnapshotBackend`'s
continuation receives. -/
def fileAtID (path : GoString) (q : Qp) (i J : Ino) (F : Ino → IProp GF) : IProp GF :=
  onFs iprop(nameAtFQJD path q i J ∗ F i)

/-- ((O2′)) Forgetting the crash promise. -/
theorem fileAtID_fileAtI (path : GoString) (q : Qp) (i J : Ino) (F : Ino → IProp GF) :
    fileAtID (GF := GF) path q i J F ⊢ fileAtI path q i J F := by
  unfold fileAtID fileAtI
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro H; iexact H
  · letI := S; letI := ok; letI := has
    simp only [onFs_some hfs]
    iintro ⟨Hn, Hf⟩
    iframe Hf
    unfold nameAtFQJD nameAtFQJ
    icases Hn with ⟨%R, %d, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn, -⟩
    iexists R, d, b, dq, qc, h
    iframe Hp Hc Hn Hinv Hsh
    ipureintro; exact hp

/-- (#92 item 8, 2026-12-10) **A directory sync makes `nameAtFQJ`'s name durable**: the log's lower bound at the
claim's `next` (`osNames_next`), and, given a commit past it, the claim's crash promise (`HistCoh`'s entries below
`next`, `crashLeaves_of_coh`): `nameAtFQJD`. The caller's sync law of `bootstrapBackend.spec`'s first start
(`syncBackendDir` after `OpenBackend` created the file, the fork's ffcd2bf). -/
theorem nameAtFQJ_syncLaw [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (path : GoString) (q : Qp) (i J : Ino) :
    nameAtFQJ (GF := GF) path q i J ⊢
      |={⊤}=> ∃ n : Nat, osLogLb n ∗
        (osCommitLb n -∗ nameAtFQJD path q i J) := by
  unfold nameAtFQJ nameAtFQJD
  iintro ⟨%R, %d, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn⟩
  imod osNames_next R J _ _ h CoPset.subseteq_top $$ Hsh Hn with ⟨Hn, #Hlb⟩
  imod osNames_histCoh R J (.only [b]) (DFrac.own q) h CoPset.subseteq_top $$ Hsh Hn with ⟨Hn, %hcoh⟩
  imodintro
  iexists h.next
  iframe Hlb
  iintro #Hcm
  iexists R, d, b, dq, qc, h
  iframe Hinv Hsh Hp Hc Hn
  isplitr
  · ipureintro; exact hp
  unfold nameCrash
  iexists h.next
  iframe Hcm
  ipureintro
  exact crashLeaves_mono (crashLeaves_of_coh hcoh (by simp [NameSet.Mem]) hcoh.1)
    (fun v hv => hv.trans hp.2.2.1)

end defs

end backend
end EtcdGrove
end Perennial

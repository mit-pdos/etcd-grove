/- The deferred closes of copyAndVerifyDB. Each call consumes the open
descriptor even if it returns an error, and neither caller checks it. -/
module

public import Proof.os.File__Close
public import Proof.os.Off

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [os.Assumptions]

def restoreClosed (f : Loc) (path : GoString) (off : w64) (err : GoInterface) : IProp GF :=
  iprop(os.ownFile f (-1 : w64) path (DFrac.own 1) ∗ os.ownOff f off ∗
    ⌜err = interface.nil ∨ ¬ FsNoErr⌝ ∗ fmtErrorOkOrNil err)

/-- Before the destination has opened only the source needs closing.
This also applies to the writable destination after OpenFile. -/
theorem wp_closeRestoreFile (f : Loc) (fd : w64) (path : GoString) (i : Ino) (wr : Bool) (off : w64) :
    {{ osInv (GF := GF) ∗ os.ownFile f fd path (DFrac.own 1) ∗
        osFd fd (DFrac.own 1) ⟨i, true, wr, none, none⟩ ∗ os.ownOff f off }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
    {{ (err : GoInterface), RET #err; restoreClosed f path off err }} := by
  iintro %Φ ⟨#Hinv, Hf, Hfd, Ho⟩ HΦ
  wp_apply os.File.Close.wp_proof f fd path ⟨i, true, wr, none, none⟩
    $$ [$Hinv $Hf $Hfd] as %err ⟨Hf, %he, Herr⟩
  · iapply lockToks_unlocked <;> rfl
  iapply HΦ
  iunfold restoreClosed
  iframe Hf Ho %he Herr

/-- Close the output first, then the source regardless of the first result.
This applies with any offsets, including after failed reads or writes.
The caller retains both files' contents and its return value by framing. -/
theorem wp_closeRestoreFiles (db : Loc) (df : w64) (out : GoString) (di : Ino) (od : w64)
    (src : Loc) (sf : w64) (path : GoString) (si : Ino) (o : w64) :
    {{ osInv (GF := GF) ∗ os.ownFile db df out (DFrac.own 1) ∗
        osFd df (DFrac.own 1) ⟨di, true, true, none, none⟩ ∗ os.ownOff db od ∗
        os.ownFile src sf path (DFrac.own 1) ∗
        osFd sf (DFrac.own 1) ⟨si, true, false, none, none⟩ ∗ os.ownOff src o }}
      (App (Val (db @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
    {{ (err : GoInterface), RET #err; restoreClosed db out od err ∗
        ∀ Ψ : val → IProp GF,
          ▷ (∀ e : GoInterface, restoreClosed src path o e -∗ Ψ #e) -∗
          WP (App (Val (src @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
            {{ Ψ }} }} := by
  iintro %Φ ⟨#Hinv, Hd, Hdf, Hod, Hs, Hsf, Ho⟩ HΦ
  wp_apply wp_closeRestoreFile db df out di true od $$ [$Hinv $Hd $Hdf $Hod] as %err Hclosed
  iapply HΦ
  iframe Hclosed
  iintro %Ψ HΨ
  iapply (wp_closeRestoreFile src sf path si false o) $$ [Hs Hsf Ho] HΨ
  iframe Hinv Hs Hsf Ho

end Perennial.EtcdGrove.backend.SnapshotPipe

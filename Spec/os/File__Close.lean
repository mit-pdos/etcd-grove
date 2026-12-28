/-
`f.Close()` on an open `*os.File` (this repository's `os`, project `bboltfs`), with the whole fd,
the tokens of its description's exclusive locks (`lockToks fd d`: `emp` for an unlocked one, which
every open gives, `lockToks_unlocked`; 2026-11-15, the lock semantics) and the whole of the
`*File`'s fd field: the model (`TrustedCode/os.lean`) sets the field to -1 and calls the extension's
`Close` (`wp_osClose`), which frees the fd and releases its locks whatever the errno. The result is
any error, which witnesses that **the file system can fail** (`⌜¬ FsNoErr⌝`: under the premises
`FsNoErr` names, `close` returns 0; session S6 folded the former `specNoErr` into this spec,
`notes/bbolt-integration-plan.md`); the `*File` keeps its name (`Name` still works). Proved in
`Proof/os/File__Close.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.errors.ErrPred
public import Proof.os.Base
public import Spec.fmt.ErrorOk
public import GooseLang.Ext.Fs.FsNoErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.File.Close.spec : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (d : OsFd),
  {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name (DFrac.own 1) ∗
      osFd (GF := GF) fd (DFrac.own 1) d ∗ lockToks (GF := GF) fd d }}
    (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err;
      os.ownFile f (-1 : w64) name (DFrac.own 1) ∗ ⌜err = interface.nil ∨ ¬ FsNoErr⌝ ∗
      fmtErrorOkOrNil err }}

/-- `spec` with any predicate `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is `spec`, at
`errReadable` its error is one a program can read (`Spec/errors/ErrReadable.lean`; p2-su-err). -/
abbrev os.File.Close.specErr (E : GoInterface → IProp GF) : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (d : OsFd),
  {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name (DFrac.own 1) ∗
      osFd (GF := GF) fd (DFrac.own 1) d ∗ lockToks (GF := GF) fd d }}
    (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err;
      os.ownFile f (-1 : w64) name (DFrac.own 1) ∗ ⌜err = interface.nil ∨ ¬ FsNoErr⌝ ∗
      errOrNil E err }}

end spec

end EtcdGrove
end Perennial

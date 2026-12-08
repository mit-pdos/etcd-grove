/-
`f.Stat()` on an open `*os.File` (this repository's `os`, project `bboltfs`), with a fraction of
the file's `OsMeta`, so that no change in flight resizes it and the size is exact. The model
(`TrustedCode/os.lean`) is the extension's `Fstat` (`wp_osFstat`), retried on `EINTR`, whose size
it stores in a fresh `fileStat`. On success the result is that `*fileStat` as a `FileInfo`, holding
the size (`os.ownFileStat`, read by `Size`, `Spec/os/fileStat__Size.lean`); on failure a nil
`FileInfo` and a non-nil error. The error is one `fmt` formats (`fmtErrorOkOrNil`) and, if
non-nil, the model's fresh `*PathError` of a nonzero errno (`os.errnoPathErr`; so never `io.EOF`, an
`*errorString`: what the WAL's decoder needs of its readers' errors, `ReadBridge.lean`). A failure
witnesses that **the file system can fail on an inode** (`⌜¬ FsNoErrIno⌝`: under the premises `FsNoErrIno` names, `fstat` returns 0; session S6 folded the former `specNoErr`/`specW` into this spec; `¬ FsNoErr` until hNS H7 N1-e, which every `FsNoErrOn Ps` refutes).
Proved in `Proof/os/File__Stat.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.os.Base
public import Spec.fmt.ErrorOk
public import Perennial.Proof.errors.Base
public import Proof.os.ErrnoPathErr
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
abbrev os.File.Stat.spec : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf dq dqm : DFrac) (d : OsFd) (m : OsMeta),
  {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ osFd (GF := GF) fd dq d ∗
      osMeta (GF := GF) d.ino dqm m }}
    (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Stat")) (Val #()))
  {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err);
      os.ownFile f fd name dqf ∗ osFd fd dq d ∗ osMeta d.ino dqm m ∗
      ((∃ fs : Loc, ⌜err = interface.nil ∧
          fi = interface.mkOk (go.GoType.PointerType os.fileStat.ty) #fs⌝ ∗
          os.ownFileStat fs (W64 m.size)) ∨
       ⌜err ≠ interface.nil ∧ fi = interface.nil ∧ ¬ FsNoErrIno⌝) ∗
      fmtErrorOkOrNil err ∗
      (⌜err = GoInterface.nil⌝ ∨ ∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e) }}

end spec

end EtcdGrove
end Perennial

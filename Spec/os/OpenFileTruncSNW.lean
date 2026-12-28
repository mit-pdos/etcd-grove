/- Lean-first (no Rocq counterpart).

`os.OpenFile(d/b, flag, perm)` with `O_CREATE|O_TRUNC` of an absent name, its error witnessed (2026-12-11, for
`fileutil.CreateDirAll.specNE`): `Spec/os/OpenFileTruncSN.lean`'s `specCreateTruncSncN`, an error only where
the file system can fail on `d/b` (`¬ FsNoErrAt (child d b)`: each failing `open(2)` answers `EINTR`
otherwise, which the model retries). Proved in `Proof/os/OpenFileTruncSNW.lean`.
-/
module

public import Spec.errors.ErrReadable
public import Spec.os.OpenFileTruncSN
public import GooseLang.Ext.Fs.NoErrRemoveSteps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.OpenFile.specCreateTruncSncNW : Prop :=
  ∀ (d b : GoString) (flag : w64) (perm : w32) (R : Roots) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH)
    (q r qc : Qp) (Q : Option (Nat × Nat × Ino) → IProp GF),
  OpenFlagsOk (flag ||| W64 0x80000).toNat → (flag ||| W64 0x80000).toNat / O_CREAT % 2 = 1 →
  (flag ||| W64 0x80000).toNat / O_TRUNC % 2 = 1 → perm &&& W32 0o600 = W32 0o600 →
  NameOk b → N.Mem b → h.cur !! b = none → q + r = 1 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      osNames j N (DFrac.own q) h ∗
      osAUnc (osNames j N (DFrac.own r) h) (crOutN j N b h (DFrac.own r)) Q }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      ∃ o, Q o ∗ crOutN j N b h (DFrac.own q) o ∗ crTr (err = interface.nil) o ∗
        ((∃ (fd : w64) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ crIno b h o i⌝ ∗
            os.ownFile f fd (child d b) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000))) ∨
         ⌜err ≠ interface.nil ∧ f = null ∧ ¬ FsNoErrAt (child d b)⌝ ∗ errReadableOrNil err) }}

end spec

end EtcdGrove
end Perennial

/-
`os.WriteFile(d/b, data, perm)` of an empty `data` (`Spec/os/WriteFile.lean`'s `specEmptyS`) for an
absent name `b` of a claim on any names `N` containing it, the caller holding a fraction of the claim and
the atomic update the rest (`os.OpenFile.specCreateTruncSncN`'s form): the create commits inside the
open's update. Outcome `o` the create's (`crOutN`); a success has created the file; the file created, if
any, comes back whole (`crTr False o`). What `fileutil.IsDirWriteable`'s probe `dir/.touch` needs in a
WAL directory, whose claim's halves are the probe's and the WAL invariant's
(`IsDirWriteable.spec` over the WAL invariant's lender, `WalFs.walTouch_lend`; 2026-12-04, its own WAL-level
spec until hNS H7 N2-os item 5 rev. 9). Proved in `Proof/os/WriteFileN.lean`. Lean-first.
-/
module

public import Spec.errors.ErrPred
public import Spec.os.WriteFile
public import Spec.os.OpenFileTruncSN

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
abbrev os.WriteFile.specEmptySncN : Prop :=
  ∀ (d b : GoString) (sl : GoSlice) (dqs : DFrac) (perm : w32) (R : Roots) (j : Ino) (N : NameSet)
    (dq : DFrac) (h : NamesH) (q r qc : Qp) (Q : Option (Nat × Nat × Ino) → IProp GF),
  NameOk b → N.Mem b → h.cur !! b = none → q + r = 1 → perm &&& W32 0o600 = W32 0o600 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j N (DFrac.own q) h ∗
      osAUnc (osNames j N (DFrac.own r) h) (crOutN j N b h (DFrac.own r)) Q ∗ sl ↦*{dqs} ([] : List w8) }}
    (App (App (App (Val (@! os.WriteFile)) (Val #(child d b))) (Val #sl)) (Val #perm))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      sl ↦*{dqs} ([] : List w8) ∗
      ∃ o, ⌜err = interface.nil → o.isSome⌝ ∗ Q o ∗ crOutN j N b h (DFrac.own q) o ∗ crTr False o }}

/-- `specEmptySncN` with any predicate `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is `specEmptySncN`, at
`errReadable` its error is one a program can read (`Spec/errors/ErrReadable.lean`; p2-su-err). -/
abbrev os.WriteFile.specEmptySncNErr (E : GoInterface → IProp GF) : Prop :=
  ∀ (d b : GoString) (sl : GoSlice) (dqs : DFrac) (perm : w32) (R : Roots) (j : Ino) (N : NameSet)
    (dq : DFrac) (h : NamesH) (q r qc : Qp) (Q : Option (Nat × Nat × Ino) → IProp GF),
  NameOk b → N.Mem b → h.cur !! b = none → q + r = 1 → perm &&& W32 0o600 = W32 0o600 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j N (DFrac.own q) h ∗
      osAUnc (osNames j N (DFrac.own r) h) (crOutN j N b h (DFrac.own r)) Q ∗ sl ↦*{dqs} ([] : List w8) }}
    (App (App (App (Val (@! os.WriteFile)) (Val #(child d b))) (Val #sl)) (Val #perm))
  {{ (err : GoInterface), RET #err; errOrNil E err ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      sl ↦*{dqs} ([] : List w8) ∗
      ∃ o, ⌜err = interface.nil → o.isSome⌝ ∗ Q o ∗ crOutN j N b h (DFrac.own q) o ∗ crTr False o }}

end spec

end EtcdGrove
end Perennial

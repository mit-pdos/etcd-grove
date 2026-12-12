/- Lean-first (no Rocq counterpart).

`os.RemoveAll` with no error (2026-12-11, `wal.Create.specNE`'s, d4 decision "Create: error-free (a)";
`notes/specs-only/ledger.md`): `os.RemoveAll.specSubS` and `specAbsentS` where the file system does not fail
(`FsNoErr`) and the paths fit: `RemoveAll(d/b)` returns `nil`, and (`specSubSNE`) `b` is gone.
-/
module

public import Spec.os.RemoveAll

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

/-- `os.RemoveAll.specSubS` with no error: `b` gone. -/
abbrev os.RemoveAll.specSubSNE : Prop :=
  ∀ (d b : GoString) (j : Ino) (R : Roots) (qd : Qp) (h : NamesH) (cl : List Claim),
  NameOk b → SubCover cl (h.cur !! b) → ClRanked cl → FsNoErr → PathFits d → PathFits (child d b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
      osNames j (.only [b]) (DFrac.own 1) h ∗ osClaimsW cl ∗ osCallPerm (callKey R d) 1 }}
    (App (Val (@! os.RemoveAll)) (Val #(child d b)))
  {{ RET #interface.nil; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
      (∃ (h' : NamesH) (cl' : List Claim), osNames j (.only [b]) (DFrac.own 1) h' ∗ osClaimsW cl' ∗
        ⌜EntsSub h'.cur h.cur ∧ ClsSub cl' cl ∧ h'.cur !! b = none⌝) }}

/-- `os.RemoveAll.specAbsentS` with no error. -/
abbrev os.RemoveAll.specAbsentSNE : Prop :=
  ∀ (d b : GoString) (j : Ino) (R : Roots) (qd : Qp) (dqn : DFrac) (h : NamesH) (qc : Qp),
  NameOk b → h.cur !! b = none → FsNoErr → PathFits d → PathFits (child d b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
      osNames j (.only [b]) dqn h ∗ osCallPerm (callKey R d) qc }}
    (App (Val (@! os.RemoveAll)) (Val #(child d b)))
  {{ RET #interface.nil; osPathS R d (DFrac.own qd) j ∗ osNames j (.only [b]) dqn h ∗
      osCallPerm (callKey R d) qc }}

end spec

end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).

`fileutil.CreateDirAll(lg, d)` with no error (2026-12-11, `wal.Create.specNE`'s, d4 decision "Create: error-free
(a)"; `notes/specs-only/ledger.md`): `fileutil.CreateDirAll.spec` where the file system does not fail (`FsNoErr`) and
`d` and the probe `d/.touch` fit: the success arm.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.CreateDirAll

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- See the file header. -/
abbrev fileutil.CreateDirAll.specNE : Prop :=
  ∀ (lg : Loc) (R : Roots) (jp : Ino) (d parent name : GoString) (qp : Qp) (h : NamesH),
  d = child parent name → NameOk name → d.length < 2 ^ 60 → h.cur !! name = none →
  FsNoErr → PathFits parent → PathFits d → PathFits (child d go!".touch") →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ osPathS R parent (DFrac.own qp) jp ∗
      osCallPerm (callKey R parent) 1 ∗ osNames jp (.only [name]) (DFrac.own 1) h }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.CreateDirAll)) (Val #lg)) (Val #d))
  {{ RET #interface.nil; osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
      ∃ (h' hJ : NamesH) (J : Ino) (n : Nat),
        ⌜h'.cur !! name = some (.dir J) ∧ h'.next ≤ n ∧ hJ.cur = ∅⌝ ∗
        osNames jp (.only [name]) (DFrac.own 1) h' ∗ osNames J (.except []) (DFrac.own 1) hJ ∗
        osCommitLb n }}

end spec

end EtcdGrove
end Perennial

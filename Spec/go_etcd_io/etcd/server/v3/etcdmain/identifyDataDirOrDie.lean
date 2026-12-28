/-
`identifyDataDirOrDie(lg, dir)` (`server/etcdmain/etcd.go:194`): what kind of data directory `dir` is, `member` at a restart and `empty` at a first
start. It exits the process if the directory cannot be read, or holds both `member` and `proxy`: it then returns nothing. Files of other names are
logged. A leftover of an interrupted start (`.touch`) is such a file. (p2-su-main, 2026-12-24) Proved in
`Proof/go_etcd_io/etcd/server/v3/etcdmain/identifyDataDirOrDie.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.DataDir
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.go_uber_org.zap.PkgInit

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
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- **`identifyDataDirOrDie(lg, dir)`** of a directory in the state `D` (`etcdmain.DataDir`: absent, or there with or without `member`): its type,
and the directory unchanged. If it returns, `member` and `proxy` are not both there. -/
abbrev etcdmain.identifyDataDirOrDie.spec : Prop :=
  ∀ (lg : Loc) (dir : GoString) (R : Roots) (qc : Qp) (D : etcdmain.DataDir),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
      etcdmain.dirTypesInit ∗ zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ D.own R dir qc }}
    (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.identifyDataDirOrDie)) (Val #lg)) (Val #dir))
  {{ RET #D.type; D.own R dir qc ∗ ⌜¬ (D.hasMember ∧ D.hasProxy)⌝ }}

end spec

end EtcdGrove
end Perennial

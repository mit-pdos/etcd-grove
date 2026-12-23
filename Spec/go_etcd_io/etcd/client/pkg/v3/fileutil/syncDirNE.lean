/- Lean-first (no Rocq counterpart).

`fileutil.syncDir(p)` with no error (2026-12-11, for `fileutil.CreateDirAll.specNE`'s parent sync):
`syncDir.spec` where the file system does not fail (`FsNoErr`) and `p` fits: `nil`, the log committed up to
the caller's bound. `OpenDir` (`OpenDir.specNE`), `Fsync` (`Fsync.specDirS`: an error only without
`FsNoErrIno`) and `Close` (`os.File.Close.wp_proofDirSNE`) cannot fail. Proved in
`Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/syncDirNE.lean`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir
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
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specNE : Prop :=
  ∀ (p : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp) (n : Nat),
  FsNoErr → PathFits p →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R p dq j ∗
      osCallPerm (GF := GF) (callKey R p) qc ∗ osLogLb (GF := GF) n }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir)) (Val #p))
  {{ RET #interface.nil; osPathS R p dq j ∗ osCallPerm (callKey R p) qc ∗ osCommitLb n }}

end spec

end EtcdGrove
end Perennial

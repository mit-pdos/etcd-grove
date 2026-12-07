/- Lean-first (no Rocq counterpart).

`syncDir(dir)` (the workload's, etcd's `syncParentDir`: `os.Open(dir)`, `Sync`, `Close`), as
`storage.syncDir.spec` (`Spec/go_etcd_io/etcd/server/v3/storage/syncDir.lean`) at this package: in the tree's
shared mode, a spine to the directory `j` at `dir` (a fraction) and a call permission fraction. **No error**:
where the file system cannot fail on `dir` (`FsNoErrOn (· = dir)`) and `dir` fits, the open
(`os.Open.wp_dirSNE`), the sync (`os.File.Sync.specDirS`, whose error needs `¬ FsNoErrIno`) and the close
(`os.File.Close.wp_dirSNE`) all succeed: `nil`, and every entry the log had when the caller knew its length is
committed (`osLogLb n` to `osCommitLb n`). (`server.defrag` panics on the error, so the spec has none; it
syncs `db`'s rename, W5.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs
public import GooseLang.Ext.Fs.FsNoErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- See the file header. -/
abbrev syncDir.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    (p : GoString) (R : Fs.Roots) (j : Fs.Ino) (dq : DFrac) (qc : Qp) (n : Nat),
  Fs.FsNoErrOn (· = p) → Fs.PathFits p →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      Fs.osInv (GF := GF) ∗ Fs.osSharedInv (GF := GF) R ∗ Fs.osPathS (GF := GF) R p dq j ∗
      Fs.osCallPerm (GF := GF) (Fs.callKey R p) qc ∗ Fs.osLogLb (GF := GF) n }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.syncDir)) (Val #p))
  {{ RET #GoInterface.nil; Fs.osPathS R p dq j ∗ Fs.osCallPerm (Fs.callKey R p) qc ∗ Fs.osCommitLb n }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial

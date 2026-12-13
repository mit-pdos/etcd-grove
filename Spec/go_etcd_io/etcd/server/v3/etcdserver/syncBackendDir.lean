/-
`syncBackendDir(cfg)` (`bootstrap.go:289`, the fork's ffcd2bf): `fileutil.OpenDir(filepath.Dir(cfg.BackendPath()))`,
`fileutil.Fsync`, `Close`: the snapshot directory `member/snap`, the directory of the backend file `db`, synced.
`bootstrapBackend` calls it on a backend file it has just created (`!beExist`), so that the file's name survives a
crash (a file's fsync commits no directory entry, fsync(2); fsdir, 2026-12-09). The same code as `storage.syncDir`
over the backend path's directory, and its spec is `storage.syncDir.spec`'s: a spine to the directory `j` at
`config.snapDirOf cfg.DataDir'` (a fraction) and a call permission fraction; where the file system cannot fail on the
directory (`FsNoErrOn`) and it fits (`PathFits`), `nil`, and every entry the log had when the caller knew its length
is committed (`osLogLb n` to `osCommitLb n`). `cfg.DataDir'`'s length bound is `BackendPath()`'s. The file
extension's instances are bound in the spec (as `storage.syncDir.spec`'s). Proved in
`Proof/go_etcd_io/etcd/server/v3/etcdserver/syncBackendDir.lean`. Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.go_etcd_io.etcd.server.v3.config.Defs
public import Proof.os.NsS
public import GooseLang.Ext.Fs.FsNoErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- See the file header. -/
abbrev syncBackendDir.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp) (n : Nat),
  cfg.DataDir'.length < 2 ^ 60 →
  FsNoErrOn (· = config.snapDirOf cfg.DataDir') → PathFits (config.snapDirOf cfg.DataDir') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R (config.snapDirOf cfg.DataDir') dq j ∗
      osCallPerm (GF := GF) (callKey R (config.snapDirOf cfg.DataDir')) qc ∗ osLogLb (GF := GF) n }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir)) (Val #cfg))
  {{ RET #GoInterface.nil; osPathS R (config.snapDirOf cfg.DataDir') dq j ∗
      osCallPerm (callKey R (config.snapDirOf cfg.DataDir')) qc ∗ osCommitLb n }}

end spec

end EtcdGrove
end Perennial

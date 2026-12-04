/-
`bootstrapSnapshot(cfg)` (`bootstrap.go:214-257` at the etcd pin `edc800c6f`; names-only, a callee of
`bootstrap`'s proof, `?` in the server's link until stage 4 proves it). Lean-first; claim #34, stage 3
(2026-11-23), `notes/bootstrap-proof-plan.md` §7.3. Its vocabulary: `Proof/.../etcdserver/BootParts.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapSnapshot(cfg)`, at a first start (`fresh`) or at a restart (`¬ fresh`)**.

*First start*: on the fresh member directory `DataDir/member`
(`bootFs.dirFreshAt`, the member state's, `bootFs.memberDir`) of a data directory that fits
(`bootCfgFresh`'s `Fs.DirFits`), the snapshotter of the snapshot directory (`bootOk`'s `Hss`), the
claims on every index's `.snap.db` name there, free (`Hsfree`), and the backend file's name, free
(`backend.fileFree (config.backendPathOf DataDir)`, what `bootstrapBackend` opens), and (claim #34,
2026-11-23, approved by the owner via the coordinator) the snapshot directory's right
(`snap.snapDirOwn`, `Hsdo`): the claim on all its other names, which the directory's invariant keeps
(until then `Hsdo` was the member state's, over an opaque predicate).

*Restart* (bootstrap restart S5, 2026-12-03, folded into this spec, the coordinator's decision): the snapshot
directory's invariant (`snapDirInvH` of `config.snapDirOf DataDir`, at some ghost names: what a restart's image
holds) and the file system's above-root invariant; the snapshotter of the snapshot directory. (2026-12-03, ninth
session: the data directory's fit `Fs.DirFits` only at a first start, a weakening; the restart arm needs only
`DataDir`'s length below `2^60`, `MemberDir()`'s and `SnapDir()`'s premise, which a restart's contract gives through
its WAL area while `DirFits` of the data directory has no source there.)

Why it is true of Go: `TouchDirAll(cfg.SnapDir())` (`:215`) makes `DataDir/member/snap` (`SnapDir()`
is `filepath.Join(MemberDir(), "snap")`, `config.go:309`: `config.snapDirOf DataDir`), new and empty,
or fails, and then `lg.Fatal` does not return; the three `RemoveMatchFile`s (`:223-254`) list the
empty directory and remove nothing (an error only logs); `snap.New(cfg.Logger, cfg.SnapDir())`
(`:256`) returns the snapshotter with `dir` the snapshot directory and `lg` the configuration's
logger. So every name of the new directory, the `<16 hex>.snap.db` ones, `db` and the rest, names nothing,
and the paths fit (`config.pathFits_snapDir_child`, `config.pathFits_backendPathOf`). At a restart the
directory exists: `TouchDirAll` and the three `RemoveMatchFile`s touch only names outside the canonical ones,
which the invariant's right claims (`bootstrapSnapDirClean.spec`, the law of this prefix), and `snap.New` is as
at a first start. No error result.

(CS-12, 2026-12-02, coordinator-E's standing rule; `notes/etcd-restart-axioms-packet.md` §3) At a first start,
the member directory at the roots `R` with its inode `jm` named and half of its spine (`bootFs.dirFreshAt`, the
member state's), until then `bootFs.dirFresh` (CS-13: deleted); and the name `snap` of the member directory durable
(`osSpineDur jm [snap] J`): `TouchDirAll`'s claim on `snap` is halved, one half discarded with its commit
bound, the other extends the spine `RemoveMatchFile` and the carve take. The tail of the spine `member/snap`
that `srvKeepRow` needs. (`R` and `jm` are unused at a restart.)

(AR-10 graceful rows, 2026-12-03; coordinator-E #50 7394149881, lend-and-return) At a first start it also takes the
data directory's leftover (`bootFs.dataLeft`: its spine's fraction and its `.touch` claim, no call permission) and
gives back both directories as a restart's `TouchDirAll`s take them (`srvRestartDirs`): the member directory keeps a
fraction of its spine, its `.touch` claim (split off its names, naming nothing: the new directory's only entry is
`snap`), and a share of the call permission (the data directory's key, one root), of which a part is the data
directory's. -/
abbrev bootstrapSnapshot.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fresh : Bool) (R : Fs.Roots) (jm : Fs.Ino),
  (fresh = true → Fs.DirFits cfg.DataDir') → cfg.DataDir'.length < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (if fresh then bootFs.dirFreshAt R (path.joinModel [cfg.DataDir', go!"member"]) jm ∗
        -- (AR-10 graceful rows, 2026-12-03) the data directory's leftover, lent
        bootFs.dataLeft cfg.DataDir'
       else (∃ (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
          snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm) ∗ backend.onFs Fs.osAboveInv) }}
    (App (Val (@! bootstrapSnapshot)) (Val #cfg))
  {{ (ss : Loc), RET #ss;
      snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
      (if fresh then
        backend.onFs (∃ J, osSpineDur jm [go!"snap"] J) ∗
        snapFreeAll (snap.snapDBPath (config.snapDirOf cfg.DataDir')) ∗
        backend.fileFree (config.backendPathOf cfg.DataDir') ∗
        snap.snapDirOwn (snap.snapDBPath (config.snapDirOf cfg.DataDir')) ∗
        -- (AR-10 graceful rows, 2026-12-03) the data and member directories as a restart's `TouchDirAll`s take them
        srvRestartDirs cfg.DataDir'
       else True) }}

end spec

end EtcdGrove
end Perennial

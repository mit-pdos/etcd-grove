/-
`ss.dbFilePath(id)` (`server/etcdserver/api/snap/db.go:121-123`): `filepath.Join(s.dir,
fmt.Sprintf("%016x.snap.db", id))`, the path `snapDBPath sd id` of index `id`'s database snapshot in the
snapshotter's directory `sd`. (#102 item 12, 2026-12-22) For a clean absolute `sd`, so that the join appends the
name, shorter than `2^60` bytes (`filepath.Join`'s premise): what a claim on the directory gives its holder
(`WalFs.osPathS_cleanAbs'`, `Fs.PathFits`). Proved, `Proof/.../snap/Snapshotter__dbFilePath.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.snap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.path.filepath.Names

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI snap

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

/-- See the file header. -/
abbrev snap.Snapshotter.dbFilePath.spec : Prop :=
  ∀ (ss : Loc) (sd : GoString) (id : w64), filepath.CleanAbs sd → sd.length < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap ∗
      isSnapshotter (GF := GF) ss sd }}
    (App (Val (ss @!! go.GoType.PointerType
        _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ty @!!
        go!"dbFilePath")) (Val #id))
  {{ RET #(snapDBPath sd id); True }}

end spec

end EtcdGrove
end Perennial

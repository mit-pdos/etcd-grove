/-
`(*walpb.Snapshot).PbModelReset()` (`proto.Reset`, `pbmodel_gen.go`; 2026-12-12, pbfrac): `*m = Snapshot{}`, on a
snapshot in any state (`snapStructAny`, `pbSnapO`'s `anyC`), leaving the registered instance's `blank`. As
etcdserverpb's (`SnapshotRequest__PbModelReset.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotOwn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ snapStructAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
      @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot) }}

end spec

end EtcdGrove
end Perennial

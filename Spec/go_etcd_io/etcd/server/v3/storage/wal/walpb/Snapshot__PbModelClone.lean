/-
`(*walpb.Snapshot).PbModelClone()` (`proto.Clone` as the protobuf model runs it, `pbmodel_gen.go`; #37
stage S3d, 2026-12-03): a nil receiver is returned as is (a typed nil); otherwise a fresh snapshot with the
frozen `*walpb.Snapshot` holding `c` (`walSnapRoC`) merged into it (`PbModelMergeFrom`, the size cache
not copied), which then holds exactly `c` (`wsnapMergeC_empty`), owned whole (`wsnapDecSt`). As raft's
`SnapshotMetadata`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotEnc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : WalSnapC),
  {{ (⌜l = null⌝ ∨ walSnapRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
      @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then
        ⌜i = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty) #l⌝
      else ∃ l' : Loc,
        ⌜i = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty) #l'⌝ ∗
        wsnapDecSt l' c }}

end spec

end EtcdGrove
end Perennial

/-
`proto.Size` of an owned `*raftpb.Snapshot` (`recoverSnapshot`'s log line, `bootstrap.go`:
`zap.Int("snapshot-size", proto.Size(snapshot))`): a hypothesis of `recoverSnapshot`'s proof (bootstrap
restart S4-A, 2026-12-02), **proved** since 2026-12-04 (#37 crash line): `proto.SizeSnapshot.wp_proof`
(`Proof/.../proto/SizeSnapshot.lean`, over raftpb `Snapshot`'s `PbModelSize`), linked closed as
`proto.SizeSnapshot.wp_proof_linked` (`Proof/.../proto/ProtoWalSnapLinked.lean`). `proto.Size` only reads
the message (protobuf-go v1.36.12, `proto/size.go`), and `recoverSnapshot` logs the number only, so the spec says
nothing of it: some `int`, the snapshot given back. (2026-12-02, the coordinator's decision) Stated at the
snapshot's wire content (`ownSnapCC`, `PbContentOwn.lean`), whose conf state may carry unknown fields (a clone
of a WAL record's, `proto.CloneWalCs.spec`); until then over `ownSnapM`'s parts at a named metadata pointer
(`ownSnapAt`), which admit none. Proved through the per-type model method (`PbModelSize` at any fraction,
the size caches inside each level's `pbMsg`), as `proto.SizeMessage`, not as an instance of `proto.SizePb.spec`
(whose frozen `roC` would not give an owned snapshot back). Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbContentOwn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev proto.SizeSnapshot.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (s : SnapC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ ownSnapCC p dq s }}
    (App (Val (@! google_golang_org.protobuf.proto.Size))
      (Val #(interface.mkOk (go.GoType.PointerType raftpb.Snapshot.ty) #p)))
  {{ (n : w64), RET #n; ownSnapCC p dq s }}

end spec

end EtcdGrove
end Perennial

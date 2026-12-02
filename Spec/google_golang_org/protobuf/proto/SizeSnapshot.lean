/-
`proto.Size` of an owned `*raftpb.Snapshot` (`recoverSnapshot`'s log line, `bootstrap.go`:
`zap.Int("snapshot-size", proto.Size(snapshot))`): **a PROPOSED hypothesis** of `recoverSnapshot`'s proof
(bootstrap restart S4-A, 2026-12-02), not proved here and not an axiom, pending review. `proto.Size` only reads
the message (protobuf-go v1.36.12, `proto/size.go`), and `recoverSnapshot` logs the number only, so the spec says
nothing of it: some `int`, the snapshot given back. Stated over `ownSnapM`'s parts at a named metadata pointer
`pm` (`ownSnapM` hides it), so that a caller reading `p.Metadata` after the call knows it is `pm`. To become an instance of `proto.SizePb.spec` once
`raftpb.Snapshot` is a registered type (`pbModelOf`). Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.InvPb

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

/-- **`ownSnapM p dq s`'s parts at the metadata pointer `pm`** (its body, `pm` named). -/
def ownSnapAt (p : Loc) (dq : DFrac) (s : SnapshotM) (ds : GoSlice) (pm : Loc) (uf : List w8) : IProp GF :=
  iprop(p.[raftpb.Snapshot, go!"Data"] ↦{dq} ds ∗ ds ↦*{dq} s.Data' ∗
    p.[raftpb.Snapshot, go!"Metadata"] ↦{dq} pm ∗ smOpt pm dq s.Metadata' ∗ pbMsg raftpb.Snapshot p uf)

/-- See the file header. -/
abbrev proto.SizeSnapshot.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (s : SnapshotM) (ds : GoSlice) (pm : Loc) (uf : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ ownSnapAt p dq s ds pm uf }}
    (App (Val (@! google_golang_org.protobuf.proto.Size))
      (Val #(interface.mkOk (go.GoType.PointerType raftpb.Snapshot.ty) #p)))
  {{ (n : w64), RET #n; ownSnapAt p dq s ds pm uf }}

end spec

end EtcdGrove
end Perennial

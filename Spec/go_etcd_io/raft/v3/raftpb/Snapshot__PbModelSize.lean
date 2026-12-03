/-
`(*raftpb.Snapshot).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37 stage S3d)
on a `*Snapshot` at `dq` holding exactly `s` (`ownSnapCC`, its metadata at its content: `smOptCC`), its
size cache in its `protobuf` invariant (`pbMsg`, with the size cache's flag, whose carrier is the snapshot's
frozen fields with its metadata's and conf state's, `PbLevelCells.lean`): it returns `s`'s size (`snapSize`,
the length of `snapEncC s`: `Data` as a length-delimited record, the metadata as one of its size, by
`SnapshotMetadata.PbModelSize` at the same `cached`, the unknown fields). Uncached it recomputes and stores the
cache, which makes a frozen snapshot (`dq = □`) fresh for good (`rsnapFresh`: its flag, its metadata's and its
conf state's); cached, it returns the cache minus one if the cache is above 0, else recomputes with the nested
sizes cached too, so **a cached call needs the witness** (`cached = true → fr = true`), as `SnapshotMetadata`'s
(ledger 2026-12-03). The size is claimed only below `2^63`. The message is given back. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.go_etcd_io.raft.v3.PbSnapEnc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev raftpb.Snapshot.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (s : SnapC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ ownSnapCC (GF := GF) l dq s ∗
      (if fr then rsnapFresh l s else True) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.Snapshot.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ownSnapCC l dq s ∗ ⌜snapSize s < 2 ^ 63 → sint.Z n = snapSize s⌝ ∗
      (⌜cached = false ∧ dq = DFrac.discard ∧ snapSize s < 2 ^ 63⌝ -∗ rsnapFresh l s) }}

end spec

end EtcdGrove
end Perennial

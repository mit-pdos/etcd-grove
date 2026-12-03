/-
`(*raftpb.SnapshotMetadata).PbModelAppend(b, cached)` (the protobuf model's append method,
`pbmodel_gen.go`; #37 stage S3d) on a `*SnapshotMetadata` at `dq` holding exactly `m` (`smPtsCC`): appends
`m`'s encoding (`metaEncC`, `PbEncLoop.lean`: the conf state as a length-delimited record of its encoding,
`Index`, `Term`, then the unknown fields) to `b` and returns it and `nil` (`b[0:N]`, or `b`'s array owned
again: `sliceKeep`). The conf state's length prefix is its `PbModelSize(cached)` and the bytes it then
appends must have that length (else the method returns a non-nil error): uncached, it is recomputed; cached,
it is read from the conf state's size cache, so **a cached call needs the witness** (`smFresh`, with the conf
state's `csFresh`: `cached = true → fr = true`), under which the prefix is the size and the call succeeds
(until 2026-12-03 a cached call took no witness and could fail: ledger 2026-12-03). The size premise
(`metaSize`) keeps the length prefix exact. The message is given back. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.go_etcd_io.raft.v3.PbSnapEnc
public import Net.Proof.models_lab.pbcodec.SliceKeep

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
abbrev raftpb.SnapshotMetadata.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (m : SnapMetaC) (b : GoSlice) (bs : List w8) (cached fr : Bool),
  (cached = true → fr = true) → metaSize m < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ smPtsCC (GF := GF) l dq m ∗
      (if fr then smFresh l m else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raftpb.SnapshotMetadata.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      smPtsCC l dq m ∗ ⌜err = GoInterface.nil⌝ ∗ b' ↦* (bs ++ metaEncC m) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial

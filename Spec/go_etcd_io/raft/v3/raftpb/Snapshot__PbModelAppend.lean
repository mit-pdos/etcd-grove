/-
`(*raftpb.Snapshot).PbModelAppend(b, cached)` (the protobuf model's append method, `pbmodel_gen.go`; #37
stage S3d) on a `*Snapshot` at `dq` holding exactly `s` (`ownSnapCC`): appends `s`'s encoding (`snapEncC`,
`PbEncLoop.lean`: `Data` as a length-delimited record, the metadata as a length-delimited record of its
encoding, then the unknown fields) to `b` and returns it and `nil` (`b[0:N]`, or `b`'s array owned again:
`sliceKeep`). The metadata's length prefix is its `PbModelSize(cached)` and the bytes it then appends must
have that length (else a non-nil error): uncached it is recomputed; cached it reads the metadata's size cache
(and the metadata reads its conf state's), so **a cached call needs the witness** (`rsnapFresh`: `cached =
true → fr = true`), under which every prefix is the size and the call succeeds (until 2026-12-03 a cached call
took no witness and could fail: ledger 2026-12-03). The size premise (`snapSize`) keeps the length prefixes
exact. The message is given back. Lean-first.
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
abbrev raftpb.Snapshot.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (s : SnapC) (b : GoSlice) (bs : List w8) (cached fr : Bool),
  (cached = true → fr = true) → snapSize s < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ ownSnapCC (GF := GF) l dq s ∗
      (if fr then rsnapFresh l s else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raftpb.Snapshot.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      ownSnapCC l dq s ∗ ⌜err = GoInterface.nil⌝ ∗ b' ↦* (bs ++ snapEncC s) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial

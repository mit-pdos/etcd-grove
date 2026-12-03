/-
`(*raftpb.Message).PbModelAppend(b, cached)` (the protobuf model's append method, `pbmodel_gen.go`; #37
stage S3d) on a `*Message` at `dq` holding exactly `c` with its responses owned too (`msgOwnCC`,
`PbMsgEnc.lean`): appends `c`'s encoding (`msgEncC`: the fields in number order, each entry, the snapshot
and each response as a length-delimited record of its own encoding, then the unknown fields) to `b` and
returns it and `nil` (`b[0:N]`, or `b`'s array owned again: `sliceKeep`). A nested message's length prefix
is its `PbModelSize(cached)` and the bytes it then appends must have that length (else a non-nil error):
uncached it is recomputed; cached it reads the nested messages' size caches, so **a cached call needs the
witness** (`msgFresh`, every nested level's flag: `cached = true → fr = true`), under which every prefix is
the size and the call succeeds (until 2026-12-03 a cached call took no witness and could fail: ledger
2026-12-03). The size premise (`msgSize`) keeps the length prefixes exact. The message is given back.
As `Snapshot`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbMsgEnc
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
abbrev raftpb.Message.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq dqe : DFrac) (cap : Bool) (c : MsgC) (b : GoSlice) (bs : List w8) (cached fr : Bool),
  (cached = true → fr = true) → msgSize c < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ msgOwnCC (GF := GF) l dq dqe cap c ∗
      (if fr then msgFresh l c else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raftpb.Message.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      msgOwnCC l dq dqe cap c ∗ ⌜err = GoInterface.nil⌝ ∗ b' ↦* (bs ++ msgEncC c) ∗
        ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial

/-
`(*raftpb.Message).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37 stage
S3d) on a `*Message` at `dq` holding exactly `c` with its responses owned too (`msgOwnCC`, `PbMsgEnc.lean`:
each response at its own content; with no responses, `msgPtsCC`), its size cache in its `protobuf`
invariant (`pbMsg`, `Message`'s carrier `False`: nothing is known of the cache): uncached, it returns `c`'s
size (`msgSize`, the length of `msgEncC c`: the scalars, each entry by `Entry.PbModelSize`, the snapshot by
`Snapshot.PbModelSize`, each response by this method, all uncached too, `Context`, the unknown fields)
and stores the cache; cached, it returns the cache minus one if the cache is above 0, else recomputes with
the nested messages' sizes cached too, so nothing is claimed of its result. The size is claimed only below
`2^63` (an `int`; the code sums in wrapping arithmetic), as `Snapshot`'s. The message is given back.
Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbMsgEnc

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
abbrev raftpb.Message.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (dq dqe : DFrac) (cap : Bool) (c : MsgC) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ msgOwnCC (GF := GF) l dq dqe cap c }}
    (App (Val (l @!! go.GoType.PointerType raftpb.Message.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; msgOwnCC l dq dqe cap c ∗ ⌜cached = false → msgSize c < 2 ^ 63 → sint.Z n = msgSize c⌝ }}

end spec

end EtcdGrove
end Perennial

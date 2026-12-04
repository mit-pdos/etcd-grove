/-
`proto.Clone` of a WAL snapshot record's frozen `*raftpb.ConfState` (`recoverSnapshot`, `bootstrap.go`:
`proto.Clone(walSnaps[idx].ConfState).(*raftpb.ConfState)`): a hypothesis of `recoverSnapshot`'s proof
(bootstrap restart S4-A, 2026-12-02), **proved** since 2026-12-04 (#37 crash line): `proto.CloneWalCs.wp_proof`
(`Proof/.../proto/CloneWalCs.lean`, over raftpb `ConfState`'s `PbModelClone`), linked closed as
`proto.CloneWalCs.wp_proof_linked` (`Proof/.../proto/ProtoWalSnapLinked.lean`).

(bootstrap restart S4-A, 2026-12-02, the coordinator's decision) **At the wire content**: the clone holds
the record's conf state `c` verbatim, its unknown fields `c.uf` included (protobuf-go v1.36.12,
`proto/merge.go:105-106`), so the post is raft's content form `csPtsCC` (`PbContentOwn.lean`) at `c`'s content
(`WalCsC.csc`), unknown fields and the `AutoLeave` presence kept, owned (the clone is fresh), its `AutoLeave`
cell frozen. Until then the post was `ownCSM p' 1 c.model`, which holds no unknown fields (`csPts`'s
`pbMsg … []`) and was therefore false of a record carrying some (a member's conf state decoded from a newer
leader's snapshot message). Proved through the per-type model methods, as `proto.CloneConfState`, not as an
instance of `proto.ClonePb.spec` (which would need a `PbTypeC` instance at the conf state). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshot
public import Proof.go_etcd_io.raft.v3.InvPb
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

/-- **A WAL record's conf state content as raft's** (`CSC`): the same fields, the `AutoLeave` presence and
the unknown fields. -/
def WalEnc.WalCsC.csc (c : WalEnc.WalCsC) : CSC :=
  ⟨c.voters, c.learners, c.votersOutgoing, c.learnersNext, c.autoLeave, c.uf⟩

/-- See the file header: `proto.Clone(p)` of the frozen conf state `p` holding `c` returns a fresh conf state,
owned, holding exactly `c`'s content. -/
abbrev proto.CloneWalCs.spec : Prop :=
  ∀ (p : Loc) (c : WalEnc.WalCsC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ walCsRoC p c }}
    (App (Val (@! google_golang_org.protobuf.proto.Clone))
      (Val #(interface.mkOk (go.GoType.PointerType raftpb.ConfState.ty) #p)))
  {{ (p' : Loc), RET #(interface.mkOk (go.GoType.PointerType raftpb.ConfState.ty) #p');
      csPtsCC p' (DFrac.own 1) c.csc false }}

end spec

end EtcdGrove
end Perennial

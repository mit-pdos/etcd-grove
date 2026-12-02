/-
`proto.Clone` of a WAL snapshot record's frozen `*raftpb.ConfState` (`recoverSnapshot`, `bootstrap.go`:
`proto.Clone(walSnaps[idx].ConfState).(*raftpb.ConfState)`): **a PROPOSED hypothesis** of
`recoverSnapshot`'s proof (bootstrap restart S4-A, 2026-12-02), not proved here and not an axiom, pending
review.

**Known to be too strong** (`notes/bootstrap-restart-s4a.md`, "The conf state's unknown fields"): the clone
holds the record's conf state `c` verbatim, its unknown fields `c.uf` included (protobuf-go v1.36.12,
`proto/merge.go:105-106`), but raft's owned conf state `ownCSM` (`csPts`) holds none (`pbMsg … []`). The post
is therefore true only of a record whose conf state has no unknown fields. The server writes the conf state
raft gives it, which is decoded from a peer's message when it came with a snapshot, so a record of a member
that received a snapshot from a newer-version leader may carry some. It stays a hypothesis until raft's
predicates admit unknown fields in a snapshot's conf state (then the post is `csPts` at `c.uf`), or the WAL's
`ValidSnapshotEntries.spec` exposes the records' contents (then the premise `c.uf = []` can be stated and
checked). It should then become an instance of `proto.ClonePb.spec` (`walpb/PbSnapshot.lean`'s conf state
is not a registered type yet). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshot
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

/-- See the file header: `proto.Clone(p)` of the frozen conf state `p` holding `c` returns a fresh conf state,
owned, holding `c`'s model. -/
abbrev proto.CloneWalCs.spec : Prop :=
  ∀ (p : Loc) (c : WalEnc.WalCsC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ walCsRoC p c }}
    (App (Val (@! google_golang_org.protobuf.proto.Clone))
      (Val #(interface.mkOk (go.GoType.PointerType raftpb.ConfState.ty) #p)))
  {{ (p' : Loc), RET #(interface.mkOk (go.GoType.PointerType raftpb.ConfState.ty) #p');
      ownCSM p' (DFrac.own 1) c.model }}

end spec

end EtcdGrove
end Perennial

/-
`(*raftNode).TransferLeadership(ctx, lead, transferee)` (raft.go: `raft.Node`'s, promoted through the
embedded `raftNodeConfig`), as `EtcdServer.MoveLeader` calls it, `s.r.TransferLeadership(...)`.
Lean-first (no Rocq counterpart); #101 item 10 (2026-12-21).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeadCheck

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `s.r.TransferLeadership(ctx, lead, transferee)`: the server's raft node's `TransferLeadership`
(the leadership check's view of the node, `srvLeadCheckOk`, whose clause is the node contract's,
`isRaftNodeIfc`), at a context the node API takes (`nodeCtx`): it returns. Nothing is promised of
the transfer: raft's `node.TransferLeadership` only steps a `MsgTransferLeader` into the node, which
may be dropped (no leader, a learner or unknown transferee, a transfer already under way), and
whose effect, if any, is on the cluster's later elections. -/
abbrev raftNode.TransferLeadership.spec : Prop :=
  ∀ (s : Loc) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (lead tr : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeadCheckOk s ∗
      nodeCtx ctx cd }}
    (App (App (App (Val (srvRAddr s @!! go.GoType.PointerType raftNode.ty @!! go!"TransferLeadership"))
      (Val #(GoInterface.ok ctx))) (Val #lead)) (Val #tr))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

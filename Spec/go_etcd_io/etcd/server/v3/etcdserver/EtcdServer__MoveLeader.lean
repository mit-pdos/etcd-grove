/-
`s.MoveLeader(ctx, lead, transferee)` (`server.go:1309-1344`). Lean-first (no Rocq counterpart);
#101 item 10 (2026-12-21).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.MoveLeader(ctx, lead, transferee)`**, any goroutine, with the request side's and the read side's
server facts (`isServerReqM`, `isServerReadM`: the cluster, the leader cell `s.lead`, the member id, the
tick interval, the logger and the raft node's `TransferLeadership`, `srvLeadCheckOk`), a reader slot of
the logger's lock (`s.Logger()`, given back) and a context the request path passes (`mvcc.txnCtx`):
`nil`, or a non-nil error the server's request path reports (`applyErrIs`, which `togRPCError` takes)
that is the value of `errors.ErrBadLeaderTransferee` or of `errors.ErrTimeoutLeaderTransfer`.

**What `nil` means, and what it does not.** Go (`server.go:1309-1344`): `ErrBadLeaderTransferee` if
`s.cluster.Member(transferee)` is `nil` or a learner; otherwise it logs, calls
`s.r.TransferLeadership(ctx, lead, transferee)` (which only asks raft for the transfer) and loops
`for s.Lead() != transferee { select { <-ctx.Done(): return ErrTimeoutLeaderTransfer; <-time.After(interval) } }`,
then logs and returns `nil`. So `nil` says only that one load of the atomic `s.lead` returned
`transferee` at some point during the call: not that `transferee` is still the leader when the call
returns (leadership may move again at once; etcd itself promises nothing more), nor that this member's
view of the leader was current. The post states no leadership fact: `s.Lead()` returns some value
(`EtcdServer.Lead.spec`), and no invariant ties `s.lead`'s values to raft's elections. Nor does it say
when `ErrBadLeaderTransferee` is returned (the membership `Member` reads is not stated over ids here). The
loop may run forever when the context is never done (`Done()` `nil`) and the leader never becomes
`transferee`: a partial-correctness triple says nothing then. -/
abbrev EtcdServer.MoveLeader.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (lead transferee : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvLgReader s ∗
      mvcc.txnCtx ctx cd }}
    (App (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"MoveLeader"))
      (Val #(GoInterface.ok ctx))) (Val #lead)) (Val #transferee))
  {{ (err : GoInterface), RET #err; srvLgReader s ∗
      (⌜err = GoInterface.nil⌝ ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
        (globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrBadLeaderTransferee ↦□ err ∨
         globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeoutLeaderTransfer ↦□ err))) }}

end spec

end EtcdGrove
end Perennial

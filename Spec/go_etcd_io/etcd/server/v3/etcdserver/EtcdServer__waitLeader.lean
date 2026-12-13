/-
`s.waitLeader(ctx)` (`v3_server.go`): proved over the cluster's `Member` since prove-srvloops (2026-11-21), until
then names only, a trust-boundary contract. Lean-first (no Rocq counterpart); the
lease-renew plan (`notes/lease-renew-plan.md`, 2026-11-01), vocabulary `LeaseRead.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.errors.Base
public import Proof.errors.NewVarCell
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.waitLeader(ctx)`** (the lease-renew plan's C4; proved since prove-srvloops), any goroutine, at a
context, with the request side's and the read side's server facts: a member `m` (read-only) and
its peer URLs `urls` (read-only) and `nil`; or `nil` and `ErrStopped` or `ErrNoLeader`
(`applyErrIs`).

**Why it is faithful.** `s.cluster.Member(s.Leader())` returns a clone of the cluster's member
(`RaftCluster.Member`: `m.Clone()`, a fresh copy, its `PeerURLs` slice copied too) or `nil`; while
`nil` it waits an election on `time.After`, `s.stopping` (`ErrStopped`) or `ctx.Done()`
(`ErrNoLeader`), then asks again; a member with no peer URL gives `ErrNoLeader`. The member is
fresh and nothing writes it after, so it may be shared read-only. (k8s 7f-4, T-f; since T-j
`v3rpc.ctxDoneErr`, which every `srvCtxWeak` and every `isContext` is) The context may be a stream
handler's weak one: it only selects on `ctx.Done()` (fork `673da07c8f` `server/etcdserver/v3_server.go:785-803`), never
calls `Err()`. (k8s 7f-4, T-f') `ctxDoneErr`'s (before T-j `srvCtxWeak`'s) `Err` clauses take a level token
(`levelTok v3rpc.ctxErrLvl`), which this call never needs, since it never calls `Err()`. (k8s 7f-4, Addendum T-j) The premise is
`v3rpc.ctxDoneErr ctx cd` (weaker than `srvCtxWeak`: `v3rpc.ctxDoneErr_of_srvCtxWeak`), which
`LeaseRenew`'s `context.WithTimeout` child also is (`v3rpc.wp_WithTimeout_weak`,
`v3rpc.ctxDoneErr_of_child`): the call only selects on `ctx.Done()`. -/
abbrev EtcdServer.waitLeader.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ v3rpc.ctxDoneErr ctx cd }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"waitLeader"))
      (Val #(GoInterface.ok ctx)))
  {{ (m : Loc) (err : GoInterface), RET (PairV #m #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (v : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member)
          (urls : List GoString), m ↦□ v ∗ v.RaftAttributes'.PeerURLs' ↦*□ urls ∗
          -- (lease 7(b) Phase A, 2026-12-09) every peer URL plain (`http://` and a host:port, no path)
          ⌜∀ u ∈ urls, types.plainPeerURL u⌝ ∗
          -- (lease 7(b) Phase B, 2026-12-11) one member's entry of the server's raft network's directory, whose
          -- every listed host answers the raft protocol (`srvLeaderUrls`): what `LeaseRenew`'s `RenewHTTP` needs
          srvLeaderUrls ρ.raft.raft urls) ∨
      (⌜m = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
        errVarIn go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs err) }}

end spec

end EtcdGrove
end Perennial

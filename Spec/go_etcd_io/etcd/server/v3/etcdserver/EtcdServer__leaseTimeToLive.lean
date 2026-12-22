/-
`s.leaseTimeToLive(ctx, r)` (`v3_server.go`), proved over its body (2026-12-22; until then a trust-boundary
contract). Lean-first (no Rocq counterpart); the lease-read plan (`notes/lease-read-plan.md`, 2026-10-31), vocabulary
`LeaseRead.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.net.http.NetCtx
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

/-- **`s.leaseTimeToLive(ctx, r)`**, any goroutine, at a context, with the request side's and the read side's server
facts, its lessor (`srvLessorRd`), the lessor's reader pool (`lessorRdPool`), its peer transport (`srvPeerRt`), the read
loop's reader (`srvReadReader`) and two level tokens, all three returned: level 0's for the lessor's and the leases'
locks, and `v3rpc.ctxErrLvl` for `context.WithTimeout`. It reads `r`.

On `nil`, a fresh response (owned) about the asked lease (the leader's literal has `ID: r.ID`; a follower's
`leasehttp.TimeToLiveHTTP` returns only a reply with that ID, `http.go:274`), with a header (owned, not nil; a reply
without one panics the gRPC handler's `fill`, `issues/etcd-leasehttp-timetolive-nil-header-panic.md`), its and its
header's unknown fields (owned, at their schemas, as protobuf-go's decoder leaves them; `nil` on the leader) and its
keys (owned, each shorter than `2 ^ 63 - 1`): what the gRPC handler fills and freezes. On an error, no response and one
of the server's or the lessor's package errors (`applyErrIs`).

**Nothing is stated of its TTL or of which keys**: on the leader it looks the lease up again, on a follower it asks the
leader, whose lessor is another one (`issues/etcd-lease-timetolive-keys-toctou.md`). Until 2026-12-22 the contract
claimed, for a sole voter in its first start (`leaseTTLRow`), that `GrantedTTL` is the lease's at an index `≥ m` and
that `ErrLeaseNotFound` means the lease is absent. A forwarded answer needs a fact of raft that no predicate here
gives (such a member has applied no lease while it is not the leader), and no proof used the claim; it was dropped (the
ledger, #102). An `ErrLeaseNotFound` may be a peer listener's 404.

**The context.** It holds nothing at the keys net/http's client reads, in the chain form (`http.netCtxOkC`), and its
causes are context errors or etcd's no-leader error (`v3rpc.ctxCauseOk`): a follower gives its `context.WithTimeout`
child to `leasehttp.TimeToLiveHTTP`, and `errors.Is` walks the cause `http.Client.Do` returns. Without either the call
could panic (`TestLeaseTimeToLiveFollowerValuePanics`, `TestLeaseTimeToLiveFollowerCausePanics`,
`examples/etcd/lease/ctxsweep_test.go`).

**The peers.** What serves `/leases/internal` at a member's peer URLs answers 200 only with a `LeaseTimeToLiveResponse`
and its header set, as etcd's lease handler does: the peer protocol `isServerReqM` carries. Otherwise a follower
panics (`issues/etcd-leasehttp-timetolive-nil-response-panic.md`). -/
abbrev EtcdServer.leaseTimeToLive.specPeer : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc) (dq : DFrac)
    (v : etcdserverpb.LeaseTimeToLiveRequest),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvLessorRd s γl ∗ srvPeerRt s ∗
      context.isContext ctx cd ∗ http.netCtxOkC ctx ∗ v3rpc.ctxCauseOk ctx ∗ lease.lessorRdPool γl ∗ levelTok lease.lessorLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗
      levelTok v3rpc.ctxErrLvl ∗ srvReadReader s γr ∗ r ↦{dq} v }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leaseTimeToLive"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok lease.lessorLvl ∗
      levelTok v3rpc.ctxErrLvl ∗ srvReadReader s γr ∗ r ↦{dq} v ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ w : etcdserverpb.LeaseTimeToLiveResponse, resp ↦ w ∗
          ⌜w.Header' ≠ null⌝ ∗ ⌜w.ID' = v.ID'⌝ ∗
          (∃ hv : etcdserverpb.ResponseHeader, w.Header' ↦ hv ∗
            ∃ uh : List w8, hv.unknownFields' ↦* uh ∗ ⌜ufWire EtcdPb.respHeaderSchema uh⌝) ∗
          (∃ u : List w8, w.unknownFields' ↦* u ∗ ⌜ufWire EtcdPb.leaseTTLRespSchema u⌝) ∗
          (∃ kbs : List GoSlice, w.Keys' ↦* kbs ∗
            [∗list] kb ∈ kbs, ∃ k : List w8, kb ↦* k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝)) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err)) }}

/-- `leaseTimeToLive.specPeer` under `leasePeersOk`, which it does not need (narrow R1, 2026-12-21). -/
abbrev EtcdServer.leaseTimeToLive.spec : Prop :=
  leasePeersOk →
  EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG)

end spec

end EtcdGrove
end Perennial

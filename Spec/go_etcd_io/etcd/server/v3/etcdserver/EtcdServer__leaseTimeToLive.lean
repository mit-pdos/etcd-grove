/-
`s.leaseTimeToLive(ctx, r)` (`v3_server.go`). Lean-first (no Rocq counterpart); the lease-read plan
(`notes/lease-read-plan.md`, 2026-10-31), vocabulary `LeaseRead.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PlainPeerUrls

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

/-- **`s.leaseTimeToLive(ctx, r)`** (`v3_server.go`; proved over its body since 2026-12-28, until then a contract), any
goroutine, at a context `ctx`, with the server's views, its lessor of `γl` (`srvLessorRd`) with the reader pool, a lower
bound `m` of the lessor's history, the peers' round tripper (`srvPeerRt`), and lent, all given back: the level-0 token of
the lessor's and the leases' leveled pools, the token `v3rpc.ctxErrLvl` (`v3rpc.wp_WithTimeout_weak`'s price of a child
whose causes are known) and a reader slot of the read loop's lock. The leader answers from its lessor
(`leaseTimeToLiveAsPrimary`), a follower with the leader's answer (`waitLeader`, then `leasehttp.TimeToLiveHTTP` at each
of the leader's peer URLs, until the request's timeout).

**On `nil`**, the response is owned with its header (the gRPC handler fills it) and its unknown fields, about the asked
lease; its keys are frozen, each shorter than `2 ^ 63 - 1` (the check of the keys appends a byte). Nothing says which
keys they are, on a follower another lessor's.

**On an error**, no response, and one of the server's or the lessor's package errors (`applyErrIs`).

**What the answer says of the lessor `γl`**: under the lease-TTL row (`leaseTTLRow`: no member of the server's raft
network answers `/leases/internal`), the answer is the server's own lessor's: a found lease's `GrantedTTL` is its TTL at
an index `≥ m`, and `ErrLeaseNotFound` means that the lease is absent from `m` on. Without the row a follower's answer
is another lessor's.

**The context**: `http.netCtxOkC` (`TimeToLiveHTTP`'s round tripper reads net/http's keys of it; without it
`TestLeaseTimeToLiveFollowerValuePanics`, `examples/etcd/lease/ctxsweep_test.go`) and `v3rpc.ctxCauseOk`
(`TimeToLiveHTTP` may return the context's cause, which `errors.Is` then walks;
`TestLeaseTimeToLiveFollowerCausePanics`). -/
abbrev EtcdServer.leaseTimeToLive.specPeer : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc) (dq : DFrac)
    (v : etcdserverpb.LeaseTimeToLiveRequest) (m : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ srvPlainPeerUrls s ∗ isServerReadM ρ.kv.au s E γr ∗ srvLessorRd s γl ∗
      context.isContext ctx cd ∗ http.netCtxOkC ctx ∗ v3rpc.ctxCauseOk ctx ∗ lease.lessorRdPool γl ∗ levelTok lease.lessorLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗
      lease.lessorLb γl m ∗ srvPeerRt s ∗ levelTok v3rpc.ctxErrLvl ∗ srvReadReader s γr ∗ r ↦{dq} v }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leaseTimeToLive"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok lease.lessorLvl ∗
      levelTok v3rpc.ctxErrLvl ∗ srvReadReader s γr ∗
      r ↦{dq} v ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ w : etcdserverpb.LeaseTimeToLiveResponse, resp ↦ w ∗
          ⌜w.Header' ≠ null⌝ ∗ ⌜w.ID' = v.ID'⌝ ∗
          (∃ hv : etcdserverpb.ResponseHeader, w.Header' ↦ hv ∗
            ∃ uh : List w8, hv.unknownFields' ↦* uh ∗ ⌜ufWire EtcdPb.respHeaderSchema uh⌝) ∗
          (∃ u : List w8, w.unknownFields' ↦* u ∗ ⌜ufWire EtcdPb.leaseTTLRespSchema u⌝) ∗
          (∃ kbs : List GoSlice, w.Keys' ↦* kbs ∗
            [∗list] kb ∈ kbs, ∃ k : List w8, kb ↦*□ k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝) ∗
          □ (leaseTTLRow ρ.raft.raft -∗
              (∃ i : Nat, ⌜m ≤ i⌝ ∗ lease.leaseTTLAt γl i v.ID' w.GrantedTTL') ∨
              lease.leaseAbsentFrom γl m v.ID')) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
          □ (∀ e : GoInterfaceOk,
              globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e -∗
              errIsTrue err (GoInterface.ok e) -∗ leaseTTLRow ρ.raft.raft -∗
              lease.leaseAbsentFrom γl m v.ID'))) }}

/-- `leaseTimeToLive.specPeer` under `leasePeersOk`, which it no longer needs (the leader's peer URLs are raft members',
`waitLeader`'s `srvLeaderUrls`, whose `200` at `/leases/internal` is decodable by raft's peer protocol). Kept for the
callers that carry the premise. -/
abbrev EtcdServer.leaseTimeToLive.spec : Prop :=
  leasePeersOk →
  EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG)

end spec

end EtcdGrove
end Perennial

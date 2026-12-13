/-
`s.LeaseRenew(ctx, id)` (`v3_server.go`): the lease keep-alive row's entry point. Lean-first (no
Rocq counterpart); the lease-renew plan (`notes/lease-renew-plan.md`, 2026-11-01), vocabulary
`LeaseRead.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Code.net.http
public import Proof.context.LibKeys
public import Proof.net.http.NetCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewErr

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

/-- **`s.LeaseRenew(ctx, id)`**, any goroutine, at a context, with the server's facts and the key
check's resources (`LeaseTimeToLive.spec`'s), reader slots of the logger's lock and of the read
loop's (`srvLgReader`, `srvReadReader`: `ensureLeadership`'s, and an unexpected error of the
forwarding's context is logged; `ensureLeadership` is called with the level-4 token,
`v3rpc.ctxErrLvl`'s, for `tickMu`'s pool at that level, `rnTickPool`: srvloops2, 2026-11-21, until then with the level-0
one, its token returned before the check and `Renew` borrow from the level-0 pools), and the server's peer round tripper (`peerRt`, a
`*http.Transport`: `NewServer` stores the bootstrap's `rafthttp.NewRoundTripper` one; a premise,
as no construction spec states the field yet): on `nil`, a TTL and the renewal's key check passed
(the last `checkLeaseRenew`'s: auth disabled at a state no older than `n`, or the principal an
admin at one or allowed to write every key of the lease `id` at a lessor index no older than `m`,
`leaseKeysVerdictFrom .write`); on an error, an error the gRPC layer can take. Nothing is stated
of the TTL.

**The margin**: the keys it checked, not the keys of the lease it renews. On the leader the check
reads the lessor and `Renew` looks the lease up again, so a key attached in between is renewed
unchecked (as `LeaseTimeToLive`'s, `issues/etcd-lease-timetolive-keys-toctou.md`); the check reads
the local lessor, which may lag the lessor that renews: a follower's, the leader's
(`nonissues/etcd-lease-renew-keys-follower-lag.md`), and the leader's own with `FastLeaseKeepAlive`
and the lease found, which skips `waitAppliedIndex` (entries committed but not yet applied). The
revision re-check is not stated (`checkLeaseRenew.spec`'s margin).
(k8s 7f-4, Addendum T-h0) The context holds nothing at net/http's keys, in the chain form
(`http.netCtxOkC ctx`), which `Tracer.Start` and `WithTimeout` carry to the context `RenewHTTP`
takes (`http.netCtxOk`). (k8s 7f-4, Addendum T-k: T-h4's form, pulled into T-k, decided by
etcd-grove-81 with the user's approval, 2026-11-13) The context may be a stream handler's weak one
(`srvCtxWeak`, the caller lending `levelTok v3rpc.ctxErrLvl`, returned): `Tracer.Start` keeps it weak,
and the forwarding's `context.WithTimeout` child is `v3rpc.wp_WithTimeout_weak`'s; its causes are
context errors or etcd's no-leader error (`v3rpc.ctxCauseOk`, carried to the child, which `RenewHTTP`
takes). The child's `Err()` may then be `ErrGRPCNoLeader` (or, read twice, `nil` the second time in
the model), so the switch's default arm is reachable: it logs "Unexpected lease renew context error"
and returns `ErrCanceled`.

(#90 keepAliveOnce, ledger "2026-12-12 keepAliveOnce chain", coordinator-E #84 7640300307) The caller's send time
`oτ0` (`lease.realTimeLbX oτ0`: real time has reached it), and the read names the request names' (`ρ.rd = γr`); on
`nil`, a positive TTL and, in the revocable mode, under S3, the lease valid until `promiseUntilK τ0 ttl` at the send
time (`leaseRenewAsPrimary`'s promise on the leader; `RenewHTTP`'s on a follower, R2). (#90 keepAliveOnce E1) The
caller's grant witness `oPg` (a keep-alive request's `KaReqM.oPg`), passed to `leaseRenewAsPrimary` on the leader: in
the revocable mode, (ledger Session 46) `id`'s grant seen committed at the KV level (`grantSeenK`). (#90 R2, ledger 2026-12-13 (iv-b)) With a grant witness, the peer addresses route `/leases` to the
lease handler (`oPg.isSome → ρ.raft.raft.lr = true`), so a forwarded `404` carries the not-found evidence. -/
abbrev EtcdServer.LeaseRenew.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γl : GName)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (id : w64) (n m : Nat) (oτ0 : Option Nat)
    (oPg : Option (List EntryModel)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
      srvAuthAt s E ∗ srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ auth.authPubLbM E.authMode n ∗
      lease.lessorLb γl m ∗ srvCtxWeak ctx cd ∗ levelTok v3rpc.ctxErrLvl ∗ context.libCtxOk ctx ∗
      □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗
      http.netCtxOkC ctx ∗ v3rpc.ctxCauseOk ctx ∗ E.RD ∗ lease.lessorRdPool γl ∗ levelTok lease.lessorLvl ∗
      srvLgReader s ∗ srvReadReader s γr ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗
      srvPeerRt s ∗ ⌜ρ.rd = γr⌝ ∗ ⌜oPg.isSome → ρ.raft.raft.lr = true⌝ ∗ lease.realTimeLbX oτ0 ∗
      □ (⌜oPg.isSome⌝ -∗ ⌜γr.kv.lm = .revocable⌝ -∗ grantSeenK γr.kv id) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"LeaseRenew"))
      (Val #(GoInterface.ok ctx))) (Val #id))
  {{ (ttl : w64) (err : GoInterface), RET (PairV #ttl #err); E.RD ∗
      levelTok lease.lessorLvl ∗ levelTok v3rpc.ctxErrLvl ∗ srvLgReader s ∗ srvReadReader s γr ∗
      ((⌜err = GoInterface.nil⌝ ∗ leaseCheckFrom (srvTLSId s) E tok n
          (fun info => leaseKeysVerdictFrom E.authMode n info γl m id .write) ∗ ⌜0 < sint.Z ttl⌝ ∗
          (⌜ρ.kv.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ ∃ e : w64,
            validUntilUnderK ρ.kv id e (promiseUntilK (τ0 : Rat) ttl))) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
         ((⌜oPg.isSome⌝ -∗ ⌜ρ.kv.lm = .revocable⌝ -∗ ⌜ρ.kv.au = true⌝ ∨ revokedK ρ.kv id) ∨
          leasehttp.notLeaseNotFound err))) }}

end spec

end EtcdGrove
end Perennial

/-
`s.LeaseHandler()` (`server.go:657-662` at the fix's pin): the peer mux's `/leases` and `/leases/internal`
handler, `nil` without a lessor, else `leasehttp.NewHandler(s.ApplyWaitCommit, s.leaseRenewAsPrimary,
s.leaseTimeToLiveAsPrimary)`. Lean-first (no Rocq counterpart); #85 (2026-12-05,
`notes/newpeerhandler-assembly.md` §5 item 3), for `etcdhttp.newPeerHandler`'s proof. (lease timing S5 stage
B, 2026-12-07, ledger) Over the fix's handler functions: the route need gains the read loop's reader slot,
the pre the proposer's view.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RenewForward

@[expose] public section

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

/-- **`s.LeaseHandler()`**, at a server whose lessor is the lessor of `γl` (`srvLessorRd`, with its
reader pool: the lease-primary functions' premises; a deployment's lessor is never nil, so Go's `nil`
branch is not taken), whose read side and proposer's view are set up (`isServerReadM`, `isServerReqM` at
`E.authOn`: `ApplyWaitCommit`'s and the lease-primary functions'), with at most `2^29` live threads (the
lease-primary functions' `2^30 - 1`, at the next power of two below it, as a leading instance binder:
`notes/bounds-plan.md`, B1): a handler `Handle` accepts (`handlerRegOk`, a non-nil pointer) that, on any
network whose protocol at `a` admits its answers (`leaseProtoOk`), handles what the mux routes to
`/leases` and to `/leases/internal`, borrowing per request a level-0 token and a reader slot of the read
loop's lock (`srvReadReader`), under a later (2026-12-07, ledger: was the level-0 token alone; the peer mux
lends the reader slot from the gRPC run pool, whose items are not timeless, as the downgrade route's). (#90 R2
texts 3+4, 2026-12-12) The protocol's renewal promise `rp` is one the server's (`renewPromiseK`, the nil arm of
`leaseRenewAsPrimary` at the request's send time) implies. -/
abbrev EtcdServer.LeaseHandler.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (γl : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLessorRd s γl ∗ lease.lessorRdPool γl ∗ isServerReadM ρ.kv.au s E γr ∗
      isServerReqM ρ.kv.au s E ρ }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"LeaseHandler")) (Val #()))
  {{ (h : GoInterface), RET #h; ⌜http.handlerRegOk h⌝ ∗
      □ ∀ (H : http.HttpNet GF) (a : GoString) (pats : List GoString) (rp : w64 → Rat → w64 → IProp GF)
          (nf gw : w64 → IProp GF),
        ⌜leasehttp.leaseProtoOkNF (H.proto a) rp nf gw⌝ -∗
        □ (∀ (id : w64) (τ0 : Rat) (ttl : w64), renewPromiseK γr.kv id τ0 ttl -∗ rp id τ0 ttl) -∗
        □ (∀ i : w64, (⌜γr.kv.lm = .revocable⌝ -∗ ⌜γr.kv.au = true⌝ ∨ revokedK γr.kv i) -∗ nf i) -∗
        □ (∀ i : w64, gw i -∗ ⌜γr.kv.lm = .revocable⌝ -∗ grantSeenK γr.kv i) -∗
        http.handlerFor H a iprop(▷ (levelTok 0 ∗ srvReadReader s γr)) pats go!"/leases" h ∗
        http.handlerFor H a iprop(▷ (levelTok 0 ∗ srvReadReader s γr)) pats go!"/leases/internal" h }}

end spec

end EtcdGrove
end Perennial

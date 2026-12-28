/-
`s.checkLeaseTimeToLive(ctx, id)` (`v3_server.go`): the key check of `LeaseTimeToLive` with `Keys`. Lean-first (no Rocq counterpart); the lease-keys plan's
Part B (2026-10-31), vocabulary `LeaseCheck.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheck
public import Proof.context.LibKeys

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

/-- **`s.checkLeaseTimeToLive(ctx, id)`**, any goroutine, with the server's auth store at the lease
checks' lower bounds (`srvAuthLeaseLb`) and its request side (`srvAuthAt`), its lessor (`srvLessorRd`),
a lower bound `n` of the auth store's published index and `m` of the lessor's history, a reader of
the store (`E.RD`), the lessor's reader pool (`lessorRdPool`, the lease-src plan, 2026-11-02: a slot
of the lessor's lock borrowed for `Lookup` and given back) and the level-0 token of the leveled
pools (`levelTok lease.lessorLvl`, with which the slot is borrowed, and then `Keys()` borrows a slot
of the lease's lock from its level-0 pool: at most `2^30 - 1` live threads): on `nil`, auth disabled at a state no older than `n`, or the
request's principal an admin at one or allowed to read (`IsRangePermitted(k, [])`) every key of the
lease `id` at a lessor index no older than `m` (`leaseKeysVerdictFrom`; none if `id` was not live
there), and the returned revision the auth store's at a state no older than `n` (what
`LeaseTimeToLive`'s re-check compares); on an error, an error the gRPC layer can take, one of the
auth package's error variables (`authApplyErrIs`; the lease-expiry plan's E3, 2026-11-05: what
tells it apart from `lease.ErrLeaseNotFound`). The keys are the local lessor's: what `LeaseTimeToLive` then
returns comes from another lookup, possibly on the leader (`issues/etcd-lease-timetolive-keys-toctou.md`). -/
abbrev EtcdServer.checkLeaseTimeToLive.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (γl : GName) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (au : Bool) (id : w64) (n m : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvAuthAt s E ∗ srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ auth.authPubLbM E.authMode n ∗
      lease.lessorLb γl m ∗ mvcc.txnCtx ctx cd ∗ context.libCtxOk ctx ∗
      □ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗
      □ (⌜au = false⌝ → ∀ i : Nat, auth.enabledVerdictFrom E.authMode i true ={⊤}=∗ False) ∗ E.RD ∗ lease.lessorRdPool γl ∗ levelTok lease.lessorLvl ∗
      ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"checkLeaseTimeToLive"))
      (Val #(GoInterface.ok ctx))) (Val #id))
  {{ (rev : w64) (err : GoInterface), RET (PairV #rev #err); E.RD ∗ levelTok lease.lessorLvl ∗
      apply.authChkErrIs E.authMode err ∗
      (∀ _ : err = GoInterface.nil, auth.revisionVerdictFrom E.authMode n rev ∗
        leaseCheckFrom (srvTLSId s) E tok n
          (fun info => leaseKeysVerdictFrom E.authMode n info γl m id .read)) }}

end spec

end EtcdGrove
end Perennial

/-
`s.checkLeaseRenew(ctx, id)` (`v3_server.go`): the key check of a keep-alive (`LeaseRenew`). Lean-first (no Rocq counterpart); the lease-keys plan's
Part B (2026-10-31), vocabulary `LeaseCheck.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheck
public import Proof.context.LibKeys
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

/-- **`s.checkLeaseRenew(ctx, id)`**, any goroutine, with the resources of
`checkLeaseTimeToLive.spec`: on `nil`, auth disabled at a state no older than `n`, or the request's
principal an admin at one or allowed to write (`IsPutPermitted(k)`) every key of the lease `id` at a
lessor index no older than `m`; on an error, an error the gRPC layer can take. **The margin**: the
revision re-check (`ErrAuthOldRevision` unless `Revision()` is the same after the keys' checks as
before) is not stated, and does not make Go check every key at one auth state. Each verdict
(`auth.permVerdictFrom`) is of a state no older than `n`, possibly older than both reads' states:
`commitRevision` publishes the new revision before `refreshRangePermCache` replaces the permission
cache (`auth/store.go:712-713`, `849-850`; `Recover` likewise, `407-408`), so a check can read the
new revision twice around a key verdict of the old cache. Nor do two reads of one revision make one
state: `AuthEnable` keeps the stored revision (`store.go:299`) and `Recover` installs the new
backend's. What closes that window in Go is `isOpPermitted`'s own check of the token's revision
(`ErrAuthOldRevision` when it is below the store's, `store.go:873`), with tokens minted on the
apply thread between auth mutations, which the model does not record. A statement would need each
verdict bounded by the end read's state, and would still be weak (`notes/lease-revcheck-plan.md`:
a post with only the two reads' states is implied by the first read alone). (k8s 7f-4, Addendum T-k) The context may also be a stream handler's weak one
(`srvCtxWeak`), which `LeaseRenew` passes once it takes one: the context is only passed to
`AuthInfoFromCtx`, which takes either. -/
abbrev EtcdServer.checkLeaseRenew.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (γl : GName) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (au : Bool) (id : w64) (n m : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvAuthAt s E ∗ srvAuthLeaseLb s E ∗ srvLessorRd s γl ∗ auth.authPubLbM E.authMode n ∗
      lease.lessorLb γl m ∗ (mvcc.txnCtx ctx cd ∨ srvCtxWeak ctx cd) ∗ context.libCtxOk ctx ∗
      □ (⌜au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗
      □ (⌜au = false⌝ → ∀ i : Nat, auth.enabledVerdictFrom E.authMode i true ={⊤}=∗ False) ∗ E.RD ∗ lease.lessorRdPool γl ∗ levelTok lease.lessorLvl ∗
      ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"checkLeaseRenew"))
      (Val #(GoInterface.ok ctx))) (Val #id))
  {{ (err : GoInterface), RET #err; ⌜err ≠ GoInterface.nil → au = true⌝ ∗
      E.RD ∗ levelTok lease.lessorLvl ∗ applyErrIs err ∗
      (∀ _ : err = GoInterface.nil, leaseCheckFrom (srvTLSId s) E tok n
        (fun info => leaseKeysVerdictFrom E.authMode n info γl m id .write)) }}

end spec

end EtcdGrove
end Perennial

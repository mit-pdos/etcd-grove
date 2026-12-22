/-
**The errors a request leaves the server with, under its context** (#101 item 7, the streamed range; ledger
2026-12-21 "stream context (8)"). Lean-first.

The read path (`EtcdServer.RangeStream` and its callees `LinearizableReadNotify`, `rangeStream`, `txn.Range`, mvcc's
`rangeKeys`) returns the errors of the server and the apply package, each with an exact error tree (`applyErrIs`), and
those its request context gives: `ctx.Err()` once done, as it is (`read.go`'s `LinearizableReadNotify`) or wrapped by
`rangeKeys`' `fmt.Errorf("rangeKeys: context cancelled: %w", ctx.Err())` (`mvcc.rangeKeysErr`). What `ctx.Err()`
returns depends on the context (`mvcc.CtxErrK.errIs`): a context error for a unary request's context
(`mvcc.ctxK`), which has an exact tree too, or also etcd's no-leader error for a stream handler's (`mvcc.weakK`), which
has none (a `*status.Error`, whose `Is` panics at a typed-nil `*status.Error` target; `v3rpc/StreamErr.lean`).

`reqErrIs κ err` is that class, one per context. At `ctxK` it is `applyErrIs` (`reqErrIs_ctxK`, with
`reqErrIs_apply`), so the unary statements read as before; at `weakK` a non-nil one is what `togRPCError` takes
(`v3rpc.srvErrIs_of_reqErrIs_weakK`, in `StreamErr.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ReqCtx
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- **An error a request leaves the server with, under the request context's `κ`** (persistent). Invariant: an
error of the server or the apply package with its exact error tree (`applyErrIs`), the request context's own
`Err()` error once done (`κ.errIs`), or `rangeKeys`' `%w` wrap of one (`mvcc.rangeKeysErr err κ.errIs`). At `ctxK`
it is `applyErrIs` (`reqErrIs_ctxK`); at `weakK` a non-nil one is `togRPCError`'s input
(`v3rpc.srvErrIs_of_reqErrIs_weakK`). -/
def reqErrIs (κ : mvcc.CtxErrK GF) (err : GoInterface) : IProp GF :=
  iprop(applyErrIs err ∨ □ κ.errIs err ∨ mvcc.rangeKeysErr err κ.errIs)

instance reqErrIs_persistent (κ : mvcc.CtxErrK GF) (err : GoInterface) :
    Persistent (reqErrIs κ err) := by
  unfold reqErrIs; infer_instance

theorem reqErrIs_apply (κ : mvcc.CtxErrK GF) (err : GoInterface) :
    applyErrIs err ⊢ reqErrIs κ err := by
  iintro #H
  iunfold reqErrIs
  ileft; iexact H

theorem reqErrIs_err (κ : mvcc.CtxErrK GF) (err : GoInterface) :
    □ κ.errIs err ⊢ reqErrIs κ err := by
  iintro #H
  iunfold reqErrIs
  iright; ileft; iexact H

theorem reqErrIs_rangeKeys (κ : mvcc.CtxErrK GF) (err : GoInterface) :
    mvcc.rangeKeysErr err κ.errIs ⊢ reqErrIs κ err := by
  iintro #H
  iunfold reqErrIs
  iright; iright; iexact H

/-- **At a unary request's context the class is `applyErrIs`** (with `reqErrIs_apply`, `reqErrIs ctxK err ⊣⊢
applyErrIs err`), given that the context errors are `applyErrIs` and `*errors.errorString`'s method set (the
premises of `applyErrIs_ctxWrap`, from the server's package facts: `applyErrIs_of_isCtxErr`, `srvInit`). -/
theorem reqErrIs_ctxK [_root_.Perennial.errors.Assumptions] (err : GoInterface)
    (hleaf : ∀ x : Loc, errLeaf ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩) :
    (□ ∀ c : GoInterface, context.isCtxErr c -∗ applyErrIs (GF := GF) c) ⊢
      reqErrIs (mvcc.ctxK (GF := GF)) err -∗ applyErrIs err := by
  unfold reqErrIs
  rw [mvcc.ctxK_errIs]
  iintro #Hctx #H
  icases H with (#Ha | #He | #Hk)
  · iexact Ha
  · iapply Hctx $$ He
  · ihave #Hw := mvcc.rangeKeysErr_ctxErrorf err $$ Hk
    iunfold mvcc.ctxErrorf at Hw
    iapply applyErrIs_ctxWrap err hleaf $$ Hw Hctx

end defs

end EtcdGrove
end Perennial

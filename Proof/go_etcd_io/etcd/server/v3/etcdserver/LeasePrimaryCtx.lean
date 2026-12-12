/-
**The contexts the lease-primary request functions run at** (#90, lease timing S5 stage B, 2026-12-06).
Lean-first.

`leaseRenewAsPrimary` and `leaseTimeToLiveAsPrimary` run at their caller's context: a gRPC stream's weak
one (`EtcdServer.LeaseRenew`'s `srvCtxWeak`, the caller lending `levelTok v3rpc.ctxErrLvl` for its
`Err()`), or a context (`leaseTimeToLive`'s, leasehttp's request's). `leaseCtx w ctx cd` is the
one or the other by `w`, with the level token inside in the weak case, so that the functions give it
back (`waitLeaseAckWindow`'s `<-ctx.Done()` and `ctx.Err()`; since `lease-fix4`, 2026-12-07,
`leaseFreshRead` reads at the server's context `s.ctx`, never at this one).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The caller's context of a lease-primary request** (see the file header): weak (`w = true`: a
stream's context with its causes, `v3rpc.ctxCauseOk`, and the level token its `Err()` borrows), or a
context (`w = false`). -/
def leaseCtx (w : Bool) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) : IProp GF :=
  match w with
  | true => iprop(srvCtxWeak ctx cd ∗ v3rpc.ctxCauseOk ctx ∗ levelTok v3rpc.ctxErrLvl)
  | false => iprop(context.isContext ctx cd)

theorem leaseCtx_true (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    leaseCtx (GF := GF) true ctx cd =
      iprop(srvCtxWeak ctx cd ∗ v3rpc.ctxCauseOk ctx ∗ levelTok v3rpc.ctxErrLvl) := rfl

theorem leaseCtx_false (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    leaseCtx (GF := GF) false ctx cd = context.isContext ctx cd := rfl

/-- **Either context is a `ctxDoneErr`** (`Done()` and, with the level token, `Err()`). -/
theorem leaseCtx_doneErr (w : Bool) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    leaseCtx (GF := GF) w ctx cd ⊢ leaseCtx w ctx cd ∗ v3rpc.ctxDoneErr ctx cd := by
  cases w
  · rw [leaseCtx_false]
    iintro #H
    isplitl
    · iexact H
    · iapply v3rpc.ctxDoneErr_of_isContext; iexact H
  · rw [leaseCtx_true]
    iintro ⟨#Hw, #Hc, Ht⟩
    isplitl [Ht]
    · iframe Hw Hc Ht
    · iapply v3rpc.ctxDoneErr_of_srvCtxWeak; iexact Hw

/-- **A context's `Err()`** returns (some error). -/
theorem isContext_wp_Err (c : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    context.isContext (GF := GF) c cd ⊢
      □ (∀ Φ : val → IProp GF, ▷ (∀ err : GoInterface, Φ #err) -∗
        WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}) := by
  iintro #H
  unfold context.isContext context.isContextDef
  icases H with ⟨-, -, #HErr, -⟩
  ihave #HErrU := HErr $$ %Broadcast.Unknown
  iintro !> %Φ HΦ
  iapply HErrU $$ []
  · itrivial
  iintro !> %err - -
  iapply HΦ

/-- **The caller's context's `Err()`**: some error, the context given back. -/
theorem leaseCtx_wp_Err (w : Bool) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    {{ leaseCtx (GF := GF) w ctx cd }}
      (App (Val #(methods ctx.ty go!"Err" ctx.v)) (Val #()))
    {{ (err : GoInterface), RET #err; leaseCtx w ctx cd }} := by
  cases w
  · rw [leaseCtx_false]
    iintro %Φ #H HΦ
    ihave #HE := isContext_wp_Err ctx cd $$ H
    iapply HE
    inext
    iintro %err
    iapply HΦ
    iexact H
  · rw [leaseCtx_true]
    iintro %Φ ⟨#Hw, #Hc, Ht⟩ HΦ
    ihave #Hw' := Hw
    iunfold srvCtxWeak at Hw'
    icases Hw' with ⟨-, -, #HErr, -⟩
    iapply HErr $$ Ht
    iintro !> %err Ht
    iapply HΦ
    iframe Hw Hc Ht

/-- (#90 S8b, pg52) **A context's `Err()` once its `Done()` is closed** (`ContextClosed`): a non-nil error
(`isContextDef`'s `"#HErr"` at `Broadcast.Done`). -/
theorem isContext_wp_ErrDone (c : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    context.isContext (GF := GF) c cd ⊢
      □ (∀ Φ : val → IProp GF, context.ContextClosed cd.Done_gn -∗
        ▷ (∀ err : GoInterface, ⌜err ≠ GoInterface.nil⌝ -∗ Φ #err) -∗
        WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}) := by
  iintro #H
  unfold context.isContext context.isContextDef
  icases H with ⟨-, -, #HErr, -⟩
  ihave #HErrD := HErr $$ %Broadcast.Done
  iintro !> %Φ Hcl HΦ
  iapply HErrD $$ Hcl
  iintro !> %err %hne -
  iapply HΦ
  ipureintro; exact hne

/-- (#90 S8b, pg52) **The caller's context's `Err()` once its `Done()` is closed** (`ContextClosed`, what a
receive from `Done()` gives): a non-nil error, the context given back (`waitLeaseAckWindow`'s `<-ctx.Done()`
arm returns no `nil`). -/
theorem leaseCtx_wp_ErrDone (w : Bool) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    {{ leaseCtx (GF := GF) w ctx cd ∗ context.ContextClosed cd.Done_gn }}
      (App (Val #(methods ctx.ty go!"Err" ctx.v)) (Val #()))
    {{ (err : GoInterface), RET #err; ⌜err ≠ GoInterface.nil⌝ ∗ leaseCtx w ctx cd }} := by
  cases w
  · rw [leaseCtx_false]
    iintro %Φ ⟨#H, Hcl⟩ HΦ
    ihave #HE := isContext_wp_ErrDone ctx cd $$ H
    iapply HE $$ Hcl
    inext
    iintro %err %hne
    iapply HΦ
    iframe H
    ipureintro; exact hne
  · rw [leaseCtx_true]
    iintro %Φ ⟨⟨#Hw, #Hc, Ht⟩, Hcl⟩ HΦ
    ihave #Hw' := Hw
    iunfold srvCtxWeak at Hw'
    icases Hw' with ⟨-, -, -, -, #HErrD, -⟩
    iapply HErrD $$ Hcl Ht
    iintro !> %err %hne - Ht
    iapply HΦ
    iframe Hw Hc Ht
    ipureintro; exact hne

end defs

end EtcdGrove
end Perennial

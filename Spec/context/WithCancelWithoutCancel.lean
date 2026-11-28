/-
`context.WithCancel(context.WithoutCancel(inctx))` (`client/v3/watch.go`'s `newWatcherGRPCStream`
since etcd-io/etcd#22982, which replaced etcd's own never-done `valCtx` by the standard library's
`WithoutCancel`): the trust boundary (the watch slice's unit W-C). Perennial specifies `WithCancel` of
a parent that is `Background()`, `TODO()` or an `isContext` (`isParentCtx`), whose `Done()` is a
channel; `withoutCancelCtx`'s `Done()` is `nil`, which only `Background()` and `TODO()` are in its
model. Until etcd-io/etcd#22982 this was `context.WithCancelValCtx`, over `&valCtx{inctx}`.
Lean-first (no Rocq counterpart).
-/
module

public import Perennial.Proof.context
public import Proof.context.LibKeysChain

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- `context.WithCancel(withoutCancelCtx{inctx})` (what `WithCancel(WithoutCancel(inctx))` calls,
`context.WithoutCancel.spec`) for a context `inctx` whose outgoing metadata is `md`: a cancellable
context (`isContext`, no deadline: `withoutCancelCtx.Deadline()` reports none; done only when
cancelled: `withoutCancelCtx.Done()` is `nil`, so `propagateCancel` returns at once, and
`withoutCancelCtx.Err()` is `nil`) and its `cancel` function, callable from anywhere: what Go's
`WithCancel` does for a parent that is never done, as Perennial's `wp_WithCancel_Background` says of
`Background()`. Its outgoing metadata is `inctx`'s (`metadata.outMD ctx' md`, and the chain form
`metadata.outgoingCtxOkC ctx'`): `ctx'` is a `*cancelCtx` whose parent is `withoutCancelCtx{inctx}`,
and `context.value` walks from a `*cancelCtx` to its parent and from a `withoutCancelCtx` to its field
`c` at every key but `&cancelCtxKey` (go1.27.3 `context.go`, `value`; grpc's key is its own
`mdOutgoingKey{}`), so the chain is the `cancelCtx` link, the `withoutCancel` link (Perennial's
`CtxLink.without`, `ctxValue_withoutCancel`) and then `inctx`'s chain. Consistent with the other
axioms over `outMD` by the convention recorded for them (`notes/axiom-review/withtimeout-outgoing.md`,
"Remarks"): it returns an existential context, and no spec equates two of them. The general fix, a
spec of Perennial's `WithCancel` for a `withoutCancelCtx` parent (`isParentCtx`), is in
`notes/perennial-changes.md`.

Unlike `WithCancelValCtx`, it takes nothing of `inctx` but its metadata: `propagateCancel` returns
when the parent's `Done()` is `nil`, before `parentCancelCtx`, and `withoutCancelCtx.Value` answers
`&cancelCtxKey` with `nil` without asking `inctx`, so `inctx` is reached only through `Value` at other
keys. -/
abbrev context.WithCancelWithoutCancel.spec : Prop :=
  ∀ (inctx : GoInterfaceOk) (md : Option (GoString → Option (List GoString))),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ metadata.outMD inctx md }}
    (App (Val (@! _root_.Perennial.context.WithCancel))
      (Val #(GoInterface.ok (interface.mk _root_.Perennial.context.withoutCancelCtx.ty
        #({ c' := (GoInterface.ok inctx) } : _root_.Perennial.context.withoutCancelCtx)))))
  {{ (ctx' : GoInterfaceOk) (γ' : context.ContextNames) (cancel : GoFunc),
      RET (PairV #(interface.ok ctx') #cancel);
      context.cancelSpec cancel γ' iprop(True) ∗
      context.isContext ctx' { Values := ∅, Deadline := none, Done_gn := γ', PDone := iprop(True) } ∗
      metadata.outMD ctx' md ∗ metadata.outgoingCtxOkC ctx' }}

end spec

end EtcdGrove
end Perennial

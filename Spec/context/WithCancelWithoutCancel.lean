/-
`context.WithCancel(context.WithoutCancel(inctx))`'s outer call (`client/v3/watch.go`'s
`newWatcherGRPCStream`, since etcd-io/etcd#22959, which replaced etcd's own never-done `valCtx` by
`WithoutCancel`; until then `Spec/context/WithCancelValCtx.lean`, a trust-boundary axiom). Proved over
Perennial's translation of Go's `context` (`Proof/context/WithCancelWithoutCancel.lean`), with
Perennial's chain link for a `withoutCancelCtx` (`ctxValue_withoutCancel`). Lean-first.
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

/-- `context.WithCancel(w)` of `w = withoutCancelCtx{inctx}` (`WithoutCancel(inctx)`'s result), for a
context `inctx` whose outgoing metadata is `md` (`metadata.outMD`): a cancellable context (`isContext`,
no deadline: `w.Deadline()` reports none; done only when cancelled: `w.Done()` is `nil`, so Go's
`propagateCancel` returns at once) and its `cancel` function, callable from anywhere; its outgoing
metadata is `md` (a `*cancelCtx` answers a key other than `&cancelCtxKey` as its parent `w`, which
answers as `inctx`: `value`'s `withoutCancelCtx` case). The post is `WithCancelValCtx`'s (before
etcd-io/etcd#22959); the premise needs nothing of `inctx` but its metadata: `w`'s methods never call
`inctx`'s. -/
abbrev context.WithCancelWithoutCancel.spec : Prop :=
  ∀ (inctx : GoInterfaceOk) (md : Option (GoString → Option (List GoString))),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ metadata.outMD inctx md }}
    (App (Val (@! _root_.Perennial.context.WithCancel))
      (Val #(interface.mkOk _root_.Perennial.context.withoutCancelCtx.ty
        #(_root_.Perennial.context.withoutCancelCtx.mk (interface.ok inctx)))))
  {{ (ctx' : GoInterfaceOk) (γ' : context.ContextNames) (cancel : GoFunc),
      RET (PairV #(interface.ok ctx') #cancel);
      context.cancelSpec cancel γ' iprop(True) ∗
      context.isContext ctx' { Values := ∅, Deadline := none, Done_gn := γ', PDone := iprop(True) } ∗
      metadata.outMD ctx' md ∗ metadata.outgoingCtxOkC ctx' }}

end spec

end EtcdGrove
end Perennial

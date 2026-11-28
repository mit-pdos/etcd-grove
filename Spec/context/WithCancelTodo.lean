/-
`context.WithCancel(context.TODO())` (`client/v3/client.go`'s `newClient`, item 5): proved in
`Proof/context/WithCancelTodo.lean` over Perennial's `wp_WithCancel_TODO_of` (mit-pdos/perennial#670,
whose `isParentCtx` admits `TODO()`; until 2026-11-24 an axiom). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxn
public import Perennial.Proof.context

@[expose] public section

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

/-- `context.WithCancel(context.TODO())`: a cancellable context (`isContext`, no deadline, done
only when cancelled) and its `cancel` function, callable from anywhere. What Go's `WithCancel`
does for a parent that is never done (`propagateCancel` returns at once: `parent.Done()` is
`nil`), as `context.WithCancelWithoutCancel` says of `WithoutCancel`'s `withoutCancelCtx`
(`context.WithCancelValCtx` of etcd's `valCtx` until etcd-io/etcd#22982). (premise-fixes-8, item 5) The new
context answers every key that is not a `*int` as `TODO()` does (`ctxValueFrom`, what Perennial
proves of `WithCancel(Background())`, `wp_WithCancel_Background_of`): Go's `ctx'` is a `*cancelCtx`
whose `Context` field, `TODO()`, is never written, and whose `Value` at such a key is its parent's
(`context.go`, `cancelCtx.Value` and `value`). -/
abbrev context.WithCancelTodo.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
    (App (Val (@! _root_.Perennial.context.WithCancel)) (Val #(GoInterface.ok todoCtxVal)))
  {{ (ctx' : GoInterfaceOk) (γ' : context.ContextNames) (cancel : GoFunc),
      RET (PairV #(interface.ok ctx') #cancel);
      context.cancelSpec cancel γ' iprop(True) ∗
      context.isContext ctx' { Values := ∅, Deadline := none, Done_gn := γ', PDone := iprop(True) } ∗
      _root_.Perennial.context.ctxValueFrom todoCtxVal ctx' }}

end spec

end EtcdGrove
end Perennial

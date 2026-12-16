/-
`context.WithCancel(&valCtx{inctx})` (`client/v3/watch.go`'s `newWatcherGRPCStream`): the trust
boundary (the watch slice's unit W-C). Perennial specifies `WithCancel` of an `isContext` parent
only, whose `Done()` channel belongs to a `*cancelCtx` chain (`isContext`'s `HParentCC`); etcd's
`valCtx` is none: its `Done()` is the package's never-closed `valCtxCh`, so Go's
`propagateCancel` takes its last branch (a goroutine waiting on the parent's or the child's
`Done()`), which Perennial's model does not cover. Its premise on `inctx` is `watchCtx` (2026-11-04,
W1 of Q1 (b); `isContext` until then): the axiom's file says why any such context will do. Since the
context sweep's fixes (2026-11-13, `notes/ctx-sweep-fixes.md`) `watchCtx` includes `isContext`'s
`Value(&cancelCtxKey)` triple, which `parentCancelCtx(&valCtx{inctx})` calls.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.context
public import Proof.google_golang_org.grpc.metadata.Outgoing
public import Proof.context.WatchCtx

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

/-- `context.WithCancel(&valCtx{inctx})` for a context `inctx` (`isContext`; `valCtx`'s fields
read-only): a cancellable context (`isContext`, no deadline: `valCtx.Deadline()` reports none;
done only when cancelled: `valCtx.Done()` is never closed and `valCtx.Err()` is `nil`) and its
`cancel` function, callable from anywhere. What Go's `WithCancel` does for a parent that is
never done (`propagateCancel`'s goroutine waits for the child's `Done()`), as Perennial's
`wp_WithCancel_Background` says of `Background()`; `inctx`'s values are reachable through
`valCtx`'s embedded `Context` (Go's promotion), which the descriptor does not record. Since G2
(2026-10-30) the post says so of the outgoing metadata: `valCtx.Value` is `inctx`'s (promotion), and
a `*cancelCtx`'s `Value` at a key other than `&cancelCtxKey` is its parent's (`context.go`,
`cancelCtx.Value`); grpc's key is its own `mdOutgoingKey{}`. Consistent with the other axioms over
`outgoingOf` by the convention recorded for them (`notes/axiom-review/withtimeout-outgoing.md`,
"Remarks"): each returns an existential context, and no spec equates two of them. The general fix,
a `Value` contract for Perennial's `WithCancel`, is in `notes/perennial-changes.md`. Since premise
fixes 8 (approved by etcd-grove-81) the post also gives the chain form `metadata.outgoingCtxOkC ctx'`:
`ctx'` is a `*cancelCtx` whose parent `&valCtx{inctx}` is of a type outside `valueSpecialTypes` that
promotes `inctx.Value`, so the chain is the `cancelCtx` link then the raw `valCtx` link, whose `Value`
at grpc's key is `inctx`'s (`watchCtx`'s `"#HOut"`, in the WP form by `outgoingCtxOk_of_C`).
(errdesc stage 1, 2026-11-20) The metadata is a per-run relation (`metadata.outMD`): of an `inctx`
whose outgoing metadata is `md`, `ctx'`'s is `md`; until then the pure `metadata.outgoingOf` of the two
contexts were equated, of a context the call allocates (`notes/errdesc-ghost-plan.md`).
(#94 `dyn`, 2026-12-15) `ctx'` is a `*cancelCtx` (`ctx'.ty = ptr context.cancelCtx.ty`): go1.27.3
`src/context/context.go:241-243` returns `c := withCancel(parent)`, and `withCancel` (`:274-281`)
returns `c := &cancelCtx{}`, on every path, so the methods `isContext ctx'` claims (`Deadline`, `Done`,
`Err`, `Value`) are `*cancelCtx`'s, which `context.Assumptions` pins to their translated bodies. -/
abbrev context.WithCancelValCtx.spec : Prop :=
  ∀ (p : Loc) (inctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF))
    (md : Option (GoString → Option (List GoString))),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      p ↦□ (go_etcd_io.etcd.client.v3.valCtx.mk (interface.ok inctx)) ∗
      EtcdGrove.context.watchCtx inctx cs ∗ metadata.outMD inctx md }}
    (App (Val (@! _root_.Perennial.context.WithCancel))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.valCtx.ty) #p)))
  {{ (ctx' : GoInterfaceOk) (γ' : context.ContextNames) (cancel : GoFunc),
      RET (PairV #(interface.ok ctx') #cancel);
      ⌜ctx'.ty = go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty⌝ ∗
      context.cancelSpec cancel γ' iprop(True) ∗
      context.isContext ctx' { Values := ∅, Deadline := none, Done_gn := γ', PDone := iprop(True) } ∗
      metadata.outMD ctx' md ∗ metadata.outgoingCtxOkC ctx' }}

end spec

end EtcdGrove
end Perennial

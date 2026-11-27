/-
`context.AfterFunc(ctx, f)` for a `*cancelCtx` (the trust boundary: Perennial translates `context`
with `AfterFunc`'s body, but has no spec of it, nor of `*afterFuncCtx`). Lean-first (no Rocq
counterpart); added for etcd-io/etcd#21600 (`Cache.Watch`'s merged context,
`notes/pr-nocrash/etcd-21600.md`).
-/
module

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

/-- `AfterFunc(ctx, f)` for a context `ctx` that is a `*cancelCtx` made by `WithCancel`
(`isCancelCtxCtx`), whose `f()` must be safe to run, in a goroutine of its own, at any time from
the call on (`WP` of `f()`, not panicking; it runs at most once): returns `stop`, which may be
called any number of times, each call returning some `bool`.

Go's `context.go` (go1.27.3): `AfterFunc` allocates `a := &afterFuncCtx{f: f}` and calls
`a.cancelCtx.propagateCancel(ctx, a)`; a `*cancelCtx` has no `AfterFunc` method (so the
`afterFuncer` case is not taken), so `a` joins `ctx`'s children (or, `ctx` being already done,
is canceled at once); `a.cancel` (by `ctx`'s cancellation, in the canceling goroutine) cancels
`a`'s own `cancelCtx` and runs `a.once.Do(func() { go a.f() })`: `f` runs at most once, in a
new goroutine (`wp_fork`: no thread token). `stop()` runs `a.once.Do(func() { stopped = true })`
and, if it stopped `f`, `a.cancel(true, Canceled, nil)`, which removes `a` from `ctx`'s children
(`removeChild`, under `ctx`'s mutex) and whose `once.Do` then does nothing; it returns `stopped`.
None of this panics: `propagateCancel` and `removeChild` are the paths `WithCancel` and its
cancel function take (proved in Perennial, `wp_WithCancel_any`), and `sync.Once.Do` with a
non-panicking function does not panic. The spec says nothing of when `f` runs, nor of what
`stop`'s result means. -/
abbrev context.AfterFunc.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (s : context.ContextDesc (IProp GF)) (f : GoFunc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ context.isContext ctx s ∗
      context.isCancelCtxCtx ctx s ∗
      WP (App (Val #f) (Val #())) {{ fun v : val => iprop(⌜v.isPanic = false⌝) }} }}
    (App (App (Val (@! context.AfterFunc)) (Val #(interface.ok ctx))) (Val #f))
  {{ (stop : GoFunc), RET #stop;
      □ (∀ Φ : val → IProp GF, ▷ (∀ b : Bool, Φ #b) -∗
        WP (App (Val #stop) (Val #())) {{ Φ }}) }}

end spec

end EtcdGrove
end Perennial

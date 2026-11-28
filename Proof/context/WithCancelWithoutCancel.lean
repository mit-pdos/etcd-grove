/-
The trust boundary: `context.WithCancel(withoutCancelCtx{inctx})` (the watch client's stream context
since etcd-io/etcd#22982, `WithCancel(WithoutCancel(inctx))`) returns a cancellable context and its
`cancel` (Perennial proves `WithCancel` for a `Background()`, `TODO()` or `isContext` parent only; see
the spec's file). True of go1.27.3's `context.go`: `withCancel` stores the parent in the new
`*cancelCtx`'s `Context` field and calls `propagateCancel`, which returns at once because the parent's
`Done()` (`withoutCancelCtx.Done`) is `nil`: no goroutine, no `parentCancelCtx` call, no child
registered; the new context is cancelled only by its `cancel`. Its `Deadline()` is the parent's
(`withoutCancelCtx.Deadline`: none) and its `Value` at grpc's key is `inctx`'s (`value` walks the
`*cancelCtx`, then the `withoutCancelCtx` to its field `c`), the chain Perennial's `ctxChain`
describes with the links `cancel c` and `without` (mit-pdos/perennial branch
`pr-nocrash-22982-withoutcancel`, which adds the second). It replaces the axiom
`context.WithCancelValCtx.wp_proof` (`WithCancel(&valCtx{inctx})`), whose `valCtx` the PR removed.
-/
module

public import Spec.context.WithCancelWithoutCancel

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

axiom context.WithCancelWithoutCancel.wp_proof :
  context.WithCancelWithoutCancel.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

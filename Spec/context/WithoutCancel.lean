/-
`context.WithoutCancel(parent)` (`client/v3/watch.go`'s `newWatcherGRPCStream`, since
etcd-io/etcd#22959). Proved over Perennial's translation of Go's (`Proof/context/WithoutCancel.lean`).
Lean-first (no Rocq counterpart).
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

/-- `context.WithoutCancel(p)` for a non-nil `p`: the value `withoutCancelCtx{p}` (Go's
`context.go`: a struct holding `p`, whose `Done()` is `nil`, `Deadline()` none, `Err()` `nil`, and
whose `Value` answers as `p` at every key but `&cancelCtxKey`, `ctxValue_withoutCancel`). -/
abbrev context.WithoutCancel.spec : Prop :=
  ∀ (p : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
    (App (Val (@! _root_.Perennial.context.WithoutCancel)) (Val #(interface.ok p)))
  {{ RET #(interface.mkOk _root_.Perennial.context.withoutCancelCtx.ty
        #(_root_.Perennial.context.withoutCancelCtx.mk (interface.ok p))); True }}

end spec

end EtcdGrove
end Perennial

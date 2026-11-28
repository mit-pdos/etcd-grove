/-
`context.WithoutCancel(inctx)` (`client/v3/watch.go`'s `newWatcherGRPCStream` since
etcd-io/etcd#22982): proved in `Proof/context/WithoutCancel.lean` over Perennial's translation of
go1.27.3's `context.go` (`WithoutCancel` returns `withoutCancelCtx{parent}`, panicking only on a `nil`
parent). Lean-first (no Rocq counterpart).
-/
module

public import Perennial.Proof.context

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

/-- `context.WithoutCancel(inctx)` of a non-`nil` context: the value `withoutCancelCtx{inctx}`, as a
`Context` (an interface of the struct type `withoutCancelCtx`, not a pointer). -/
abbrev context.WithoutCancel.spec : Prop :=
  ∀ (inctx : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
    (App (Val (@! _root_.Perennial.context.WithoutCancel)) (Val #(GoInterface.ok inctx)))
  {{ RET #(GoInterface.ok (interface.mk _root_.Perennial.context.withoutCancelCtx.ty
      #({ c' := (GoInterface.ok inctx) } : _root_.Perennial.context.withoutCancelCtx))); True }}

end spec

end EtcdGrove
end Perennial

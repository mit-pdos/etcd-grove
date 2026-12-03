/-
`newConnectivityStateManager(ctx)` (the grpc model's `clientconn.go:398-400`): the connection's state
manager, zero. Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial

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

/-- **`newConnectivityStateManager(ctx)`**: a new state manager (`csMgrOk`: its mutex over its state and
its notification channel, `nil`). -/
abbrev grpc.newConnectivityStateManager.spec : Prop :=
  ∀ (ctx : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.newConnectivityStateManager)) (Val #ctx))
  {{ (csm : Loc), RET #csm; csMgrOk csm }}

end spec

end EtcdGrove
end Perennial

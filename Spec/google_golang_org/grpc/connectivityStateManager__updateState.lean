/-
`csm.updateState(state)` (the grpc model's `clientconn.go:412`, as grpc-go v1.84.0): sets the connectivity
state manager's state, waking the waiters of a change. Lean-first (no Rocq counterpart).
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

/-- **`csm.updateState(st)`** of the connection's state manager (`csMgrOk`): returns (it closes the
pending notification channel, if any, on a change). -/
abbrev grpc.connectivityStateManager.updateState.spec : Prop :=
  ∀ (csm : Loc) (st : google_golang_org.grpc.connectivity.State),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ csMgrOk csm }}
    (App (Val (csm @!! go.GoType.PointerType google_golang_org.grpc.connectivityStateManager.ty @!!
      go!"updateState")) (Val #st))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

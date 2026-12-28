/-
`grpc.WaitForHandlers(w)` (#102 item 6, 2026-12-27: etcd's server passes `true`): `Stop` waits for the method handlers.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcServer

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

/-- `grpc.WaitForHandlers(w)` returns a neutral option. -/
abbrev grpc.WaitForHandlers.spec : Prop :=
  ∀ (w : Bool),
  {{ (True : IProp GF) }}
    (App (Val (@! google_golang_org.grpc.WaitForHandlers)) (Val #w))
  {{ (v : GoInterface), RET #v; grpcSrvOpt v .neutral }}

end spec

end EtcdGrove
end Perennial

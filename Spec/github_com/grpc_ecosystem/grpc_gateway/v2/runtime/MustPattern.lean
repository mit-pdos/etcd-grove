/-
`runtime.MustPattern(p, nil)` of the grpc gateway (`pattern.go:142`). Lean-first (real start-up, 2026-12-24).
-/
module

public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove.gateway

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Assumptions]

/-- Without an error: the pattern. (With one, Go exits the process through `grpclog.Fatalf`.) -/
abbrev MustPattern.spec : Prop :=
  ∀ (p : github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Pattern),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.grpc_ecosystem.grpc_gateway.v2.runtime }}
    (App (App (Val (@! github_com.grpc_ecosystem.grpc_gateway.v2.runtime.MustPattern)) (Val #p)) (Val #(interface.nil : GoInterface)))
  {{ RET #p; True }}

end spec

end EtcdGrove.gateway
end Perennial

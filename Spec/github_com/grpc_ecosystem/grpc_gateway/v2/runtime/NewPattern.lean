/-
`runtime.NewPattern(1, ops, pool, verb)` of the grpc gateway (`pattern.go:54`), of ops it accepts: what the
initializers of the generated `gw` packages call. Lean-first (real start-up, 2026-12-24).
-/
module

public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Pattern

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

/-- Of op codes `patRun` accepts over the pool: the compiled pattern and no error. The pattern keeps the
pool's slice; its ops and variables are fresh slices. -/
abbrev NewPattern.spec : Prop :=
  ∀ (ops pool : GoSlice) (verb : GoString) (os : List w64) (ps : List GoString) (st : PatSt) (dq dq' : DFrac),
  patRun ps os {} = some st →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.grpc_ecosystem.grpc_gateway.v2.runtime ∗ ops ↦*{dq} os ∗ pool ↦*{dq'} ps }}
    (App (App (App (App (Val (@! github_com.grpc_ecosystem.grpc_gateway.v2.runtime.NewPattern)) (Val #(W64 1))) (Val #ops)) (Val #pool)) (Val #verb))
  {{ (tops vars : GoSlice),
      RET (PairV #(github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Pattern.mk tops pool vars (W64 st.maxstack) (W64 st.tailLen) verb)
        #(interface.nil : GoInterface));
      ops ↦*{dq} os ∗ pool ↦*{dq'} ps ∗ vars ↦* st.vars ∗
      tops ↦* (st.ops.map fun o => github_com.grpc_ecosystem.grpc_gateway.v2.runtime.op.mk o.1 o.2) }}

end spec

end EtcdGrove.gateway
end Perennial

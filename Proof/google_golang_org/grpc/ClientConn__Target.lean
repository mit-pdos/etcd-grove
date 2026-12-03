/-
Proof of `Spec/google_golang_org/grpc/ClientConn__Target.lean` over the translated model
(`clientconn.go:552-554`, `return cc.target`; #81 group D, 2026-12-03: until then an axiom): the target
is read-only from `NewClient` on (`grpcConn`'s `↦□`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.google_golang_org.grpc.ClientConn__Target

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

/-- `(*ClientConn).Target()` loads the read-only `target` field. -/
theorem grpc.ClientConn.Target.wp_proof : grpc.ClientConn.Target.spec (GF := GF) (hG := hG) := by
  intro conn addrs ics dopts Ok
  wp_start as #Hc
  unfold grpcConn grpcConnCore
  icases Hc with ⟨%γ, ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #Ht, -⟩, -⟩
  try wp_method_call
  try wp_call
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

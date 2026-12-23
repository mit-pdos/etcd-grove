/-
`(*Resolver).Close()` (`google.golang.org/grpc/resolver/manual`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.google_golang_org.grpc.resolver.manual.Resolver__Close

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
variable [manual_sem : google_golang_org.grpc.resolver.manual.Assumptions]

theorem manual.Resolver.Close.wp_proof :
    manual.Resolver.Close.spec (GF := GF) (hG := hG) := by
  intro mr f
  wp_start as ⟨#Hcb, #Hf⟩
  wp_auto
  wp_apply Hf
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

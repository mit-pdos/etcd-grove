/-
The proof of `resolver.Get` (`Spec/google_golang_org/grpc/resolver/Get.lean`): a lookup in the frozen
registry's read-only map.
-/
module

public import Spec.google_golang_org.grpc.resolver.Get

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.resolver.Assumptions]

theorem resolver.Get.wp_proof : resolver.Get.spec (GF := GF) (hG := hG) := by
  intro scheme M
  unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.resolver.resolverRegistry
  wp_start as ⟨%mp, #Hm, #Hmp⟩
  wp_auto
  wp_apply (wp_map_lookup2 go.string _ mp M scheme DFrac.discard) $$ Hmp as Hmp2
  wp_if_destruct
  · iapply HΦ; itrivial
  · have hn : M !! scheme = none := by
      cases h : M !! scheme
      · rfl
      · rw [h] at Hif; simp at Hif
    rw [hn, Option.getD_none]
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

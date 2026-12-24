/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/parseBackendFreelistType.lean`: one comparison. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.parseBackendFreelistType

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.parseBackendFreelistType.wp_proof :
    embed.parseBackendFreelistType.spec (GF := GF) (hG := hG) := by
  intro t
  wp_start
  wp_auto
  wp_if_destruct
  · iapply HΦ; itrivial
  · simp only [if_neg Hif]; iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DeleteRangeResponse__GetDeleted.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__GetDeleted

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

theorem DeleteRangeResponse.GetDeleted.wp_proof : DeleteRangeResponse.GetDeleted.spec (GF := GF) (hG := hG) := by
  intro p
  wp_start as H
  wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ; itrivial
  · icases H with (%Hn | ⟨%v, #Hv⟩)
    · exact absurd Hn (by assumption)
    · try wp_auto
      iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

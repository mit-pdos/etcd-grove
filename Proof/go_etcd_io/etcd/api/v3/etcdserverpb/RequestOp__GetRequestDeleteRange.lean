/- The proxy accesses the original delete request, including its range end. -/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__GetRequestDeleteRange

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

theorem RequestOp.GetRequestDeleteRange.wp_proofField :
    RequestOp.GetRequestDeleteRange.specField (GF := GF) (hG := hG) := by
  intro p w rr
  wp_start as ⟨%Hnn, #Hr, #Hrr⟩
  wp_auto
  wp_if_destruct
  · exact absurd rfl Hnn
  · wp_end

end proof

end EtcdGrove
end Perennial

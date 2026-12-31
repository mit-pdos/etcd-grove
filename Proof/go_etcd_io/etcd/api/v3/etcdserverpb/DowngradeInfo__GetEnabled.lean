/- Proof of `Spec/.../etcdserverpb/DowngradeInfo__GetEnabled.lean`, by the two cases of the decoded field. -/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__GetEnabled

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI etcd_dist EtcdPb Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

theorem DowngradeInfo.GetEnabled.wp_proof :
    DowngradeInfo.GetEnabled.spec (GF := GF) (hG := hG) := by
  intro p d
  cases d with
  | none =>
    simp only [statusDowngradeAt, Option.map_none, Option.getD_none]
    wp_start as %Heq
    subst p
    wp_auto
    wp_end
  | some v =>
    simp only [statusDowngradeAt, Option.map_some, Option.getD_some]
    wp_start as ⟨%Hnn, #Hh⟩
    wp_auto
    wp_if_destruct
    · exact absurd rfl Hnn
    · wp_end

end proof

end EtcdGrove
end Perennial

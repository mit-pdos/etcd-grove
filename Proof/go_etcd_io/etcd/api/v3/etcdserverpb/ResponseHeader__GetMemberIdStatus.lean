module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__GetMemberIdStatus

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

theorem ResponseHeader.GetMemberId.wp_proofStatus :
    ResponseHeader.GetMemberId.statusSpec (GF := GF) (hG := hG) := by
  intro h m
  cases m with
  | none =>
    simp only [statusMemberAt, Option.map_none, Option.getD_none]
    wp_start as %Heq
    subst h
    wp_auto
    wp_end
  | some v =>
    simp only [statusMemberAt, Option.map_some, Option.getD_some]
    wp_start as ⟨%Hnn, #Hh⟩
    wp_auto
    wp_if_destruct
    · exact absurd rfl Hnn
    · wp_end

end proof

end EtcdGrove
end Perennial

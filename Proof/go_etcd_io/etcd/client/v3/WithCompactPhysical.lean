module
public import Spec.go_etcd_io.etcd.client.v3.WithCompactPhysical

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]

theorem WithCompactPhysical.wp_proof : WithCompactPhysical.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  iapply HΦ
  unfold compactPhysical
  imodintro
  iintro %p %op
  wp_start as Hop
  wp_auto
  iapply HΦ
  iexact Hop

end Perennial.EtcdGrove

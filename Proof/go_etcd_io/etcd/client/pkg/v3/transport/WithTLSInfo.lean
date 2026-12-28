/-
The proof of `transport.WithTLSInfo`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.WithTLSInfo

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.WithTLSInfo.wp_proof :
    transport.WithTLSInfo.spec (GF := GF) (hG := hG) := by
  intro t
  wp_start as -
  iapply wp_fupd
  wp_auto
  ipersist t
  imodintro
  iapply HΦ
  unfold transport.optOk
  iintro !> %lo %v %Ψ !> Hlo HΨ
  wp_auto
  iapply HΨ
  iframe

end proof

end EtcdGrove
end Perennial

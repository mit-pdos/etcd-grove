/-
The proof of `transport.createKeepaliveConn` on a `*net.TCPConn`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.createKeepaliveConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]

theorem transport.createKeepaliveConn.wp_proof :
    transport.createKeepaliveConn.spec (GF := GF) (hG := hG) := by
  intro t
  wp_start as -
  wp_auto
  iapply HΦ
  iStructNamed «$r0»
  iframe

end proof

end EtcdGrove
end Perennial

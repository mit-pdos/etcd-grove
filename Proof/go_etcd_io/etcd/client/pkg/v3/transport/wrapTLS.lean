/-
The proof of `transport.wrapTLS`, TLS off.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.wrapTLS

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

theorem transport.wrapTLS.wp_proof :
    transport.wrapTLS.spec (GF := GF) (hG := hG) := by
  intro scheme t l h1 h2
  wp_start as -
  wp_auto
  rw [decide_eq_false h1]
  wp_auto
  rw [decide_eq_false h2]
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

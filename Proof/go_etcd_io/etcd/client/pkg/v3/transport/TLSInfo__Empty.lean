/-
The proof of `(TLSInfo).Empty`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo__Empty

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

theorem transport.TLSInfo.Empty.wp_proof :
    transport.TLSInfo.Empty.spec (GF := GF) (hG := hG) := by
  intro ti
  wp_start as -
  wp_auto
  repeat' (first | wp_if_destruct | wp_auto)
  all_goals (iapply HΦ; ipureintro; simp_all)

end proof

end EtcdGrove
end Perennial

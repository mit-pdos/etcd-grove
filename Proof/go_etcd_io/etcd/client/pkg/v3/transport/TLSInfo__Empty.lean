/-
`(TLSInfo).Empty` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo__Empty

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]

theorem transport.TLSInfo.Empty.wp_proof :
    transport.TLSInfo.Empty.spec (GF := GF) (hG := hG) := by
  intro info
  wp_start
  wp_auto
  wp_if_destruct
  all_goals
    simp only [Bool.true_and, Bool.false_and]
    iapply HΦ
    ipureintro; trivial

end proof

end EtcdGrove
end Perennial

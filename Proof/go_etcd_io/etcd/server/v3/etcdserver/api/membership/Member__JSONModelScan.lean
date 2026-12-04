/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/Member__JSONModelScan.lean`
(jsongen's generated code): the call to `jsoncodec.Scan`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__JSONModelScan
public import Net.Spec.models_lab.jsoncodec.Scan

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver.api in
theorem membership.Member.JSONModelScan.wp_proof
    (wp_Scan : models_lab.jsoncodec.Scan.spec (GF := GF) (hG := hG)) :
    membership.Member.JSONModelScan.spec (GF := GF) (hG := hG) := by
  intro jr b dq bs eof
  unfold JsonScan.scanF
  wp_start as Hb
  wp_auto
  wp_apply (wp_Scan b dq bs eof) $$ Hb as Hb
  try wp_auto
  iapply HΦ $$ Hb

end proof

end EtcdGrove
end Perennial

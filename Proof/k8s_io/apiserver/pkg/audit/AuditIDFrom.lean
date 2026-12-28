/-
Proof of `Spec/k8s_io/apiserver/pkg/audit/AuditIDFrom.lean`. Lean-first.
-/
module

public import Spec.k8s_io.apiserver.pkg.audit.AuditIDFrom
public import Spec.k8s_io.apiserver.pkg.audit.AuditContextFrom
public import GeneratedProof.k8s_io.apiserver.pkg.audit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.k8s_io.apiserver.pkg.audit.Assumptions]

theorem audit.AuditIDFrom.wp_proof
    (wp_AuditContextFrom : audit.AuditContextFrom.spec (GF := GF) (hG := hG)) :
    audit.AuditIDFrom.spec (GF := GF) (hG := hG) := by
  intro ctx
  wp_start as #Hoff
  wp_auto
  wp_apply wp_AuditContextFrom ctx $$ [$Hoff]
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

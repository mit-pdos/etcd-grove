/-
Proof of `membership.newClusterOpts.specNone` (#85, 2026-12-04).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.newClusterOptsNone
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.ClusterOptions__applyOptsNone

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem membership.newClusterOpts.wp_proofNone
    (hApply : membership.ClusterOptions.applyOpts.specNone (GF := GF) (hG := hG)) :
    membership.newClusterOpts.specNone (GF := GF) (hG := hG) := by
  intro opts
  wp_start as #Hopts
  wp_auto
  irename «$r0» => Hco
  generalize «$r0_ptr» = co at *
  iStructNamed Hco
  wp_apply hApply co opts $$ []
  · iframe #
  try wp_auto
  iapply HΦ
  rw [show (W64 0 : w64) =
    (zero_val go_etcd_io.etcd.server.v3.etcdserver.api.membership.ClusterOptions).maxLearners' from rfl]
  iexact maxLearners

end proof

end EtcdGrove
end Perennial

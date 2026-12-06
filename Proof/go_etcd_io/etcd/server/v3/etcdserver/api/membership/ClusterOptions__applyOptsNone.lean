/-
Proof of `membership.ClusterOptions.applyOpts.specNone` (#85, 2026-12-04): the range over no option.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.ClusterOptions__applyOptsNone

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

attribute [-instance] pure_wp_slice_for_range

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem membership.ClusterOptions.applyOpts.wp_proofNone :
    membership.ClusterOptions.applyOpts.specNone (GF := GF) (hG := hG) := by
  intro co opts
  wp_start as #Hopts
  try wp_auto
  wp_func_lits
  wp_apply (membership.wp_slice_for_range_ro (V := GoFunc) _ opts ([] : List GoFunc) DFrac.discard _
    (fun _ => iprop(opt_ptr ↦ (zero_val GoFunc : GoFunc) ∗ co_ptr ↦ co)))
    $$ Hopts [opt co]
  · iframe
  · imodintro
    iintro %i %x %hx
    simp at hx
  iintro ⟨Hopt, co⟩ Hopts
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

/-
Proof of `Spec/go_etcd_io/etcd/client/pkg/v3/logutil/MergeOutputPaths.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.logutil.MergeOutputPaths

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.Assumptions]
theorem logutil.MergeOutputPaths.wp_proof (wp_mergePaths : logutil.mergePaths.spec (GF := GF) (hG := hG)) :
    logutil.MergeOutputPaths.spec (GF := GF) (hG := hG) := by
  intro cfg dq dq' xs xs'
  wp_start as ⟨Ho, He⟩
  wp_auto
  wp_apply wp_mergePaths _ dq xs $$ [Ho] as %s %ys ⟨Ho, Hs, %h1, %h2⟩
  · iframe #; iframe
  wp_apply wp_mergePaths _ dq' xs' $$ [He] as %s' %ys' ⟨He, Hs', %h3, %h4⟩
  · iframe #; iframe
  iapply HΦ
  iframe
  ipureintro
  exact ⟨h1, h3, h2, h4⟩

end proof

end EtcdGrove
end Perennial

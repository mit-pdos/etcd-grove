/-
The trust boundary of `cmp.Diff` (see its spec, `Spec.github_com.google.go_cmp.cmp.Diff`; reviewed:
`notes/axiom-review/k8s-7g-trust.md`). Since etcd-grove#94 N10 (2026-12-15) `Diff` is goose `trusted`, an
`opaque` body pinned by the `Assumptions`; the axiom is `cmp.Diff.implOk_eventRefs` over it (`ImplOk.lean`)
and `cmp.Diff.wp_proof_eventRefs` a theorem.
-/
module

public import Spec.github_com.google.go_cmp.cmp.Diff
public import Proof.github_com.google.go_cmp.cmp.ImplOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `cmp.Diff.spec_eventRefs` from its trust-boundary axiom `cmp.Diff.implOk_eventRefs` (`ImplOk.lean`) on the
body the `Assumptions` pin the entry to (etcd-grove#94 N10, 2026-12-15; until then this was the axiom). -/
theorem cmp.Diff.wp_proof_eventRefs [_root_.Perennial.github_com.google.go_cmp.cmp.Assumptions] :
    cmp.Diff.spec_eventRefs (GF := GF) (hG := hG) := by
  unfold cmp.Diff.spec_eventRefs
  simp only [func_unfold]
  exact cmp.Diff.implOk_eventRefs

end proof

end EtcdGrove
end Perennial

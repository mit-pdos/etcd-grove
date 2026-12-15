/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/counter__Inc.lean`, over the real body (#94 N1,
2026-12-15).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.counter__Inc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode prometheus.metric

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

theorem prometheus.counter.Inc.wp_proof : prometheus.counter.Inc.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as #Hcell
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold counterCells at Hcell
  icases Hcell with ⟨#-, #Hi⟩
  wp_auto
  wp_apply_core sync.atomic.wp_AddUint64 $$ [] [-Hat]
  · iexact Hat
  iinv Hi with Hx Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  icases Hx with ⟨%x, Hx⟩
  iexists x
  iframe Hx
  iintro Hx
  imod Hmask with -
  imod Hclose $$ [Hx] with -
  · inext; iexists (x + W64 1); iexact Hx
  imodintro
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

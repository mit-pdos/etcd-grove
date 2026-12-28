/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/histogramCounts__observe.lean`, over the real body (#102, 2026-12-28).
-/
module

public import Perennial.Golang.Theory.IfJoin
public import Spec.github_com.prometheus.client_golang.prometheus.histogramCounts__observe
public import Spec.github_com.prometheus.client_golang.prometheus.atomicAddFloat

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

theorem prometheus.histogramCounts.observe.wp_proof
    (hAdd : prometheus.atomicAddFloat.spec (GF := GF) (hG := hG)) :
    prometheus.histogramCounts.observe.spec (GF := GF) (hG := hG) := by
  intro l v bucket hbk
  wp_start as #Hc
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold histCountsOk at Hc
  icases Hc with ⟨%b, #Hbs, #Hcells, #Hsum, #Hcnt⟩
  wp_auto
  ipersist hc
  ipersist bucket
  wp_if_join (fun v => (iprop(⌜v = executeVal⌝) : IProp GF))
  · have Hlt := Hif
    ihave #Hcell : inv metricN (∃ n : w64, sliceIndexRef w64 (sint.Z bucket) b ↦ n) $$ []
    · iapply Hcells; ipureintro; exact ⟨hbk, Hlt⟩
    try simp only [hbk, Hlt, and_self, ↓reduceIte]
    try wp_auto
    wp_apply_core sync.atomic.wp_AddUint64 $$ [] [-Hat]
    · iexact Hat
    iinv Hcell with >Hx Hclose
    all_goals try exact fun _ _ => CoPset.mem_full
    icases Hx with ⟨%b, Hx⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists b
    iframe Hx
    iintro Hx
    imod Hmask with -
    imod Hclose $$ [Hx] with -
    · inext; iexists _; iframe Hx
    imodintro
    try wp_auto
    first | itrivial | (ipureintro; rfl)
  · try wp_auto
    first | itrivial | (ipureintro; rfl)
  iintro %w %Hw
  subst Hw
  wp_auto
  wp_apply hAdd _ v
  · iframe #
  try wp_auto
  · wp_apply_core sync.atomic.wp_AddUint64 $$ [] [-Hat]
    · iexact Hat
    iinv Hcnt with >Hx Hclose
    all_goals try exact fun _ _ => CoPset.mem_full
    icases Hx with ⟨%b, Hx⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists b
    iframe Hx
    iintro Hx
    imod Hmask with -
    imod Hclose $$ [Hx] with -
    · inext; iexists _; iframe Hx
    imodintro
    try wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial

/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/histogram__observe.lean`, over the real body (#102, 2026-12-28).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.histogram__observe
public import Spec.github_com.prometheus.client_golang.prometheus.histogramCounts__observe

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

theorem prometheus.histogram.observe.wp_proof
    (hObs : prometheus.histogramCounts.observe.spec (GF := GF) (hG := hG)) :
    prometheus.histogram.observe.spec (GF := GF) (hG := hG) := by
  intro l v bucket hbk
  wp_start as #Hh
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold histogramOk at Hh
  icases Hh with ⟨%sl, %bs, #Hub, #Hsl, %Hlen, #Hsch, #Hidx, #Hcnts⟩
  wp_auto
  · wp_apply_core sync.atomic.wp_AddUint64 $$ [] [-Hat]
    · iexact Hat
    iinv Hidx with >Hx Hclose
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
    have hs : 0 ≤ sint.Z ((b + W64 1) >>> W64 63) ∧ sint.Z ((b + W64 1) >>> W64 63) < 2 := by
      generalize b + W64 1 = n
      word
    simp only [hs, and_self, ↓reduceIte]
    ihave #Hc := Hcnts $$ %(sint.Z ((b + W64 1) >>> W64 63)) %hs
    icases Hc with ⟨%c, #Hcp, #Hcok⟩
    try wp_auto
    wp_apply hObs c v bucket hbk
    · iframe #
    try wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial

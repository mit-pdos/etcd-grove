/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/atomicAddFloat.lean`, over the real body (#102, 2026-12-28).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.atomicAddFloat
public import Perennial.Golang.Theory.Float
public import Perennial.Golang.Theory.FloatRound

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

theorem prometheus.atomicAddFloat.wp_proof :
    prometheus.atomicAddFloat.spec (GF := GF) (hG := hG) := by
  intro l v
  wp_start as #Hb
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave #Hmath : isPkgInit (PROP := IProp GF) pkg_id.math $$ []
  · iPkgInit
  wp_auto
  wp_for
  wp_apply_core sync.atomic.wp_LoadUint64 $$ [] [-]
  · iPkgInit
  iinv Hb with >Hx Hclose
  icases Hx with ⟨%b, Hx⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists b
  iframe Hx
  iintro Hx
  imod Hmask with -
  imod Hclose $$ [Hx] with -
  · inext; iexists b; iframe Hx
  imodintro
  try wp_auto
  wp_apply math.wp_Float64frombits
  wp_apply wp_float64_add as %f -
  wp_apply math.wp_Float64bits
  wp_apply_core sync.atomic.wp_CompareAndSwapUint64 $$ [] [-]
  · iPkgInit
  iinv Hb with >Hx Hclose
  icases Hx with ⟨%b', Hx⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists b', (DFrac.own 1)
  iframe Hx
  isplitr
  · ipureintro; split <;> rfl
  iintro Hx
  imod Hmask with -
  imod Hclose $$ [Hx] with -
  · inext; iexists _; iframe Hx
  imodintro
  try wp_auto
  wp_if_destruct
  · wp_for_post
    iapply HΦ
    try itrivial
  · wp_for_post
    iframe

end proof

end EtcdGrove
end Perennial

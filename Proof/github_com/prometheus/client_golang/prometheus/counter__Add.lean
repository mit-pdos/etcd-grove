/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/counter__Add.lean`, over the real body (#94 N1,
2026-12-15).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.counter__Add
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

theorem prometheus.counter.Add.wp_proof : prometheus.counter.Add.spec (GF := GF) (hG := hG) := by
  intro l v hv
  wp_start as #Hcell
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave #Hmath : isPkgInit (PROP := IProp GF) pkg_id.math $$ []
  · iPkgInit
  iunfold counterCells at Hcell
  icases Hcell with ⟨#Hb, #Hi⟩
  wp_auto
  rw [lt_zero_false_of_sign_clear v hv]
  wp_auto
  wp_apply wp_float64_to_uint64 as %ival -
  try wp_auto
  cases hb : float64Eq (uint64ToFloat64 ival) v
  · try wp_auto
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
  · try wp_auto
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
    · inext; iexists (x + ival); iexact Hx
    imodintro
    wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial

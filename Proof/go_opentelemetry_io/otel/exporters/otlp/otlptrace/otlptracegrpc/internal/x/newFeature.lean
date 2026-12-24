/-
Proof of `Spec/go_opentelemetry_io/otel/exporters/otlp/otlptrace/otlptracegrpc/internal/x/newFeature.lean` over the real code (real start-up's initializers, 2026-12-24).
-/
module

public import Spec.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.x.newFeature
public import Proof.k8s_io.apiserver.pkg.authorization.authorizer.SliceRange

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
variable [package_sem : go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.x.Assumptions]

theorem otel.otlptracegrpc.internal.x.newFeature.wp_proof : otel.otlptracegrpc.internal.x.newFeature.spec (GF := GF) (hG := hG) := by
  intro T V _ _ _ _ sl dq suffix parse
  wp_start as Hsl
  ihave %Hl := ownSlice_len $$ Hsl
  wp_auto
  wp_apply wp_slice_make3 (V := GoString) (W64 0) sl.len ⟨by decide, Hl.2⟩ as %o0 ⟨Ho, Hcap, -⟩
  try wp_auto
  wp_apply (authorizer.wp_slice_for_range_ro (V := GoString) _ sl suffix dq _
    (fun i => iprop(∃ (o : GoSlice) (v : GoString), keys_ptr ↦ o ∗
      o ↦* ((suffix.take i).map (go!"OTEL_GO_X_" ++ ·) : List GoString) ∗
      ownSliceCap GoString o (DFrac.own 1) ∗ s_ptr ↦ v))) $$ Hsl [keys Ho Hcap s]
  · iexists o0, _
    iframe
  · imodintro
    iintro %i %x %hx ⟨%o, %v, keys, Ho, Hcap, s⟩ Hsl
    try wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    try wp_auto
    wp_apply wp_slice_append o _ _ [(go!"OTEL_GO_X_" ++ x : GoString)] (DFrac.own 1) $$ [$Ho $Hcap $Hsl1]
      as %o' ⟨Ho, Hcap, -⟩
    try wp_auto
    isplitr
    · ipureintro; rfl
    iframe
    rw [List.take_add_one, hx, Option.toList_some, List.map_append, List.map_singleton]
    iexact Ho
  iintro ⟨%o, %v, keys, Ho, Hcap, s⟩ Hsl
  rw [List.take_length]
  try wp_auto
  iapply HΦ
  iexact Ho

end proof

end EtcdGrove
end Perennial

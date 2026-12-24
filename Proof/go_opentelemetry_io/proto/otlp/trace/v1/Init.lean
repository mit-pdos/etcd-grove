/-
Package initialization of `go_opentelemetry_io.proto.otlp.trace.v1`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. Its initializer allocates the enums' name and value maps, runs their
translated initializers (map literals) and its `init`, whose trusted model does nothing (its `TrustedCode`:
the file descriptor's registration).
-/
module

public import Proof.go_opentelemetry_io.proto.otlp.trace.v1.Base
public import Proof.go_opentelemetry_io.proto.otlp.common.v1.Init
public import Proof.go_opentelemetry_io.proto.otlp.resource.v1.Init
public import Proof.google_golang_org.protobuf.reflect.protoreflect.Init
public import Proof.google_golang_org.protobuf.runtime.protoimpl.Init
public import Proof.runtime.PkgInitExt

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_opentelemetry_io.proto.otlp.trace.v1.Assumptions]

namespace go_opentelemetry_io.proto.otlp.trace.v1

theorem wp_initialize'_lb [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.go_opentelemetry_io.proto.otlp.trace.v1 get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.proto.otlp.trace.v1 }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := Loc) Status_StatusCode_value _ as HStatus_StatusCode_value
  wp_apply wp_GlobalAlloc (V := Loc) Status_StatusCode_name _ as HStatus_StatusCode_name
  wp_apply wp_GlobalAlloc (V := Loc) Span_SpanKind_value _ as HSpan_SpanKind_value
  wp_apply wp_GlobalAlloc (V := Loc) Span_SpanKind_name _ as HSpan_SpanKind_name
  wp_apply wp_GlobalAlloc (V := Loc) SpanFlags_value _ as HSpanFlags_value
  wp_apply wp_GlobalAlloc (V := Loc) SpanFlags_name _ as HSpanFlags_name
  wp_apply (_root_.Perennial.google_golang_org.protobuf.runtime.protoimpl.wp_initialize'_lb _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (_root_.Perennial.google_golang_org.protobuf.reflect.protoreflect.wp_initialize'_lb _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (_root_.Perennial.go_opentelemetry_io.proto.otlp.resource.v1.wp_initialize'_lb _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (_root_.Perennial.go_opentelemetry_io.proto.otlp.common.v1.wp_initialize'_lb _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of SpanFlags_name))
  try wp_auto
  wp_apply (wp_map_make1 (K := w32) (V := GoString) go.int32 go.string) as %mHn Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  -- translated initializer of SpanFlags_value))
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := w32) go.string go.int32) as %mHv Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  -- translated initializer of Span_SpanKind_name))
  try wp_auto
  wp_apply (wp_map_make1 (K := w32) (V := GoString) go.int32 go.string) as %mHn Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  -- translated initializer of Span_SpanKind_value))
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := w32) go.string go.int32) as %mHv Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  -- translated initializer of Status_StatusCode_name))
  try wp_auto
  wp_apply (wp_map_make1 (K := w32) (V := GoString) go.int32 go.string) as %mHn Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hn as Hn
  try wp_auto
  -- translated initializer of Status_StatusCode_value))
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := w32) go.string go.int32) as %mHv Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hv as Hv
  try wp_auto
  -- the translated init.«0»
  wp_func_call
  wp_call
  try wp_auto
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.go_opentelemetry_io.proto.otlp.trace.v1 get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.proto.otlp.trace.v1 }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end go_opentelemetry_io.proto.otlp.trace.v1

end init

end Perennial

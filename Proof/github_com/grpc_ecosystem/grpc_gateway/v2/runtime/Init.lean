/-
Package initialization of `github_com.grpc_ecosystem.grpc_gateway.v2.runtime`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. Its initializer allocates its variables and runs their translated initializers:
`DefaultContextTimeout`, `malformedHTTPHeaders` (a map literal), `convFromType` (a map from kinds to the
conversion functions' `reflect.ValueOf`), the two errors and `currentQueryParser`. Goose `[[skip]]`s the
others (`runtime.toml` says why).
-/
module

public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Base
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.reflect.Link
public import Perennial.Proof.sort.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.utilities.Init
public import Proof.google_golang_org.grpc.grpclog.Init
public import Proof.net.http.Init
public import Proof.net.textproto.Init
public import Perennial.Proof.reflect.Link
public import Perennial.Proof.errors.NewVar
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
variable [package_sem : _root_.Perennial.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Assumptions]

namespace github_com.grpc_ecosystem.grpc_gateway.v2.runtime

theorem wp_initialize'_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.grpc_ecosystem.grpc_gateway.v2.runtime get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.grpc_ecosystem.grpc_gateway.v2.runtime }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoInterface) currentQueryParser _ as HcurrentQueryParser
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrInvalidPattern _ as HErrInvalidPattern
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrNotMatch _ as HErrNotMatch
  wp_apply wp_GlobalAlloc (V := Loc) convFromType _ as HconvFromType
  wp_apply wp_GlobalAlloc (V := Loc) malformedHTTPHeaders _ as HmalformedHTTPHeaders
  wp_apply wp_GlobalAlloc (V := w64) DefaultContextTimeout _ as HDefaultContextTimeout
  wp_apply (_root_.Perennial.github_com.grpc_ecosystem.grpc_gateway.v2.utilities.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd13⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.reflect _root_.Perennial.reflect.initialize'
      EtcdGrove.ExternalInit.reflect _root_.Perennial.reflect.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd12⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.sort _root_.Perennial.sort.initialize'
      EtcdGrove.ExternalInit.sort _root_.Perennial.sort.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd11⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.io _root_.Perennial.io.initialize'
      EtcdGrove.ExternalInit.io _root_.Perennial.io.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd10⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.errors _root_.Perennial.errors.initialize'
      EtcdGrove.ExternalInit.errors _root_.Perennial.errors.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd9⟩
  wp_apply (_root_.Perennial.google_golang_org.grpc.grpclog.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd8⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.time _root_.Perennial.time.initialize'
      EtcdGrove.ExternalInit.time _root_.Perennial.time.wp_initialize' _ Hinit.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd7⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.sync _root_.Perennial.sync.initialize'
      EtcdGrove.ExternalInit.sync _root_.Perennial.sync.wp_initialize' _ Hinit.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd6⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.strings _root_.Perennial.strings.initialize'
      EtcdGrove.ExternalInit.strings _root_.Perennial.strings.wp_initialize' _ Hinit.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.strconv _root_.Perennial.strconv.initialize'
      EtcdGrove.ExternalInit.strconv _root_.Perennial.strconv.wp_initialize' _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (_root_.Perennial.net.textproto.wp_initialize'_lb _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (_root_.Perennial.net.http.wp_initialize'_lb _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.fmt _root_.Perennial.fmt.initialize'
      EtcdGrove.ExternalInit.fmt _root_.Perennial.fmt.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of DefaultContextTimeout))
  -- translated initializer of malformedHTTPHeaders))
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Unit) go.string (go.GoType.StructType [])) as %mHmh Hmh
  try wp_auto
  wp_apply (wp_mapInsert (K := GoString) (V := Unit) go.string) $$ Hmh as Hmh
  try wp_auto
  -- translated initializer of convFromType))
  try wp_auto
  wp_apply (_root_.Perennial.reflect.wp_ValueOf.1 (t := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.string, go.error])) (u := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.string, go.error])) 19 1 _ rfl ((_root_.Perennial.reflect.directIfaceN_of_kind 0 (rfl : go.kindOf (go.GoType.FunctionType (go.signature.Signature [go.string] false [go.string, go.error])) = some 19) (by decide) (by decide)).trans (by decide)))
  wp_apply (_root_.Perennial.reflect.wp_ValueOf.1 (t := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.bool, go.error])) (u := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.bool, go.error])) 19 1 _ rfl ((_root_.Perennial.reflect.directIfaceN_of_kind 0 (rfl : go.kindOf (go.GoType.FunctionType (go.signature.Signature [go.string] false [go.bool, go.error])) = some 19) (by decide) (by decide)).trans (by decide)))
  wp_apply (_root_.Perennial.reflect.wp_ValueOf.1 (t := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.float64, go.error])) (u := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.float64, go.error])) 19 1 _ rfl ((_root_.Perennial.reflect.directIfaceN_of_kind 0 (rfl : go.kindOf (go.GoType.FunctionType (go.signature.Signature [go.string] false [go.float64, go.error])) = some 19) (by decide) (by decide)).trans (by decide)))
  wp_apply (_root_.Perennial.reflect.wp_ValueOf.1 (t := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.float32, go.error])) (u := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.float32, go.error])) 19 1 _ rfl ((_root_.Perennial.reflect.directIfaceN_of_kind 0 (rfl : go.kindOf (go.GoType.FunctionType (go.signature.Signature [go.string] false [go.float32, go.error])) = some 19) (by decide) (by decide)).trans (by decide)))
  wp_apply (_root_.Perennial.reflect.wp_ValueOf.1 (t := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.int64, go.error])) (u := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.int64, go.error])) 19 1 _ rfl ((_root_.Perennial.reflect.directIfaceN_of_kind 0 (rfl : go.kindOf (go.GoType.FunctionType (go.signature.Signature [go.string] false [go.int64, go.error])) = some 19) (by decide) (by decide)).trans (by decide)))
  wp_apply (_root_.Perennial.reflect.wp_ValueOf.1 (t := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.int32, go.error])) (u := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.int32, go.error])) 19 1 _ rfl ((_root_.Perennial.reflect.directIfaceN_of_kind 0 (rfl : go.kindOf (go.GoType.FunctionType (go.signature.Signature [go.string] false [go.int32, go.error])) = some 19) (by decide) (by decide)).trans (by decide)))
  wp_apply (_root_.Perennial.reflect.wp_ValueOf.1 (t := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.uint64, go.error])) (u := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.uint64, go.error])) 19 1 _ rfl ((_root_.Perennial.reflect.directIfaceN_of_kind 0 (rfl : go.kindOf (go.GoType.FunctionType (go.signature.Signature [go.string] false [go.uint64, go.error])) = some 19) (by decide) (by decide)).trans (by decide)))
  wp_apply (_root_.Perennial.reflect.wp_ValueOf.1 (t := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.uint32, go.error])) (u := go.GoType.FunctionType (go.signature.Signature [go.string] false [go.uint32, go.error])) 19 1 _ rfl ((_root_.Perennial.reflect.directIfaceN_of_kind 0 (rfl : go.kindOf (go.GoType.FunctionType (go.signature.Signature [go.string] false [go.uint32, go.error])) = some 19) (by decide) (by decide)).trans (by decide)))
  wp_apply (_root_.Perennial.reflect.wp_ValueOf.1 (t := go.GoType.FunctionType (go.signature.Signature [go.string] false [(go.GoType.SliceType go.byte), go.error])) (u := go.GoType.FunctionType (go.signature.Signature [go.string] false [(go.GoType.SliceType go.byte), go.error])) 19 1 _ rfl ((_root_.Perennial.reflect.directIfaceN_of_kind 0 (rfl : go.kindOf (go.GoType.FunctionType (go.signature.Signature [go.string] false [(go.GoType.SliceType go.byte), go.error])) = some 19) (by decide) (by decide)).trans (by decide)))
  try wp_auto
  wp_apply (wp_map_make1 (K := w64) (V := _root_.Perennial.reflect.Value) _root_.Perennial.reflect.Kind.ty _root_.Perennial.reflect.Value.ty) as %mHcv Hcv
  try wp_auto
  wp_apply (wp_mapInsert (K := w64) (V := _root_.Perennial.reflect.Value) _root_.Perennial.reflect.Kind.ty) $$ Hcv as Hcv
  try wp_auto
  wp_apply (wp_mapInsert (K := w64) (V := _root_.Perennial.reflect.Value) _root_.Perennial.reflect.Kind.ty) $$ Hcv as Hcv
  try wp_auto
  wp_apply (wp_mapInsert (K := w64) (V := _root_.Perennial.reflect.Value) _root_.Perennial.reflect.Kind.ty) $$ Hcv as Hcv
  try wp_auto
  wp_apply (wp_mapInsert (K := w64) (V := _root_.Perennial.reflect.Value) _root_.Perennial.reflect.Kind.ty) $$ Hcv as Hcv
  try wp_auto
  wp_apply (wp_mapInsert (K := w64) (V := _root_.Perennial.reflect.Value) _root_.Perennial.reflect.Kind.ty) $$ Hcv as Hcv
  try wp_auto
  wp_apply (wp_mapInsert (K := w64) (V := _root_.Perennial.reflect.Value) _root_.Perennial.reflect.Kind.ty) $$ Hcv as Hcv
  try wp_auto
  wp_apply (wp_mapInsert (K := w64) (V := _root_.Perennial.reflect.Value) _root_.Perennial.reflect.Kind.ty) $$ Hcv as Hcv
  try wp_auto
  wp_apply (wp_mapInsert (K := w64) (V := _root_.Perennial.reflect.Value) _root_.Perennial.reflect.Kind.ty) $$ Hcv as Hcv
  try wp_auto
  wp_apply (wp_mapInsert (K := w64) (V := _root_.Perennial.reflect.Value) _root_.Perennial.reflect.Kind.ty) $$ Hcv as Hcv
  try wp_auto
  -- translated initializer of ErrNotMatch))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrNotMatch ⟨#_, #MErrNotMatch⟩
  -- translated initializer of ErrInvalidPattern))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrInvalidPattern ⟨#_, #MErrInvalidPattern⟩
  -- translated initializer of currentQueryParser))
  try wp_auto
  repeat (wp_alloc_anon; try wp_auto)
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.grpc_ecosystem.grpc_gateway.v2.runtime get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.grpc_ecosystem.grpc_gateway.v2.runtime }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end github_com.grpc_ecosystem.grpc_gateway.v2.runtime

end init

end Perennial

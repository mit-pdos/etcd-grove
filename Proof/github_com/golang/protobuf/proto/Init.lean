/-
Package initialization of `github_com.golang.protobuf.proto`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs
their translated initializers: six `errors.New` errors, the two default `TextMarshaler`s (struct literals),
five byte slices (`[]byte` of string constants) and `zeroBytes` (`make([]byte, 0, 0)`); its `sync.Map`
caches are zero (#101 item 7, 2026-12-21: the package is translated from its model, models/golang-protobuf).
-/
module

public import Proof.github_com.golang.protobuf.proto.Base
public import Perennial.Proof.errors.Link
public import Perennial.Proof.sync.Link
public import Proof.go_etcd_io.raft.v3.Init
public import Proof.google_golang_org.protobuf.reflect.protoreflect.Init
public import Proof.google_golang_org.protobuf.runtime.protoiface.Init
public import Perennial.Proof.errors.NewVar
public import Proof.runtime.PkgInitExt
public import Proof.runtime.PkgInitExtRaft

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
variable [package_sem : _root_.Perennial.github_com.golang.protobuf.proto.Assumptions]

namespace github_com.golang.protobuf.proto

theorem wp_initialize'_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.golang.protobuf.proto get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.golang.protobuf.proto }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoSlice) zeroBytes _ as HzeroBytes
  wp_apply wp_GlobalAlloc (V := GoSlice) nan _ as Hnan
  wp_apply wp_GlobalAlloc (V := GoSlice) negInf _ as HnegInf
  wp_apply wp_GlobalAlloc (V := GoSlice) posInf _ as HposInf
  wp_apply wp_GlobalAlloc (V := GoSlice) endBraceNewline _ as HendBraceNewline
  wp_apply wp_GlobalAlloc (V := GoSlice) newline _ as Hnewline
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.github_com.golang.protobuf.proto.TextMarshaler) compactTextMarshaler _ as HcompactTextMarshaler
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.github_com.golang.protobuf.proto.TextMarshaler) defaultTextMarshaler _ as HdefaultTextMarshaler
  wp_apply wp_GlobalAlloc (V := GoInterface) errBadUTF8 _ as HerrBadUTF8
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.sync.Map) extensionCache _ as HextensionCache
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.sync.Map) messageTypeCache _ as HmessageTypeCache
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.sync.Map) numFilesCache _ as HnumFilesCache
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.sync.Map) enumCache _ as HenumCache
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.sync.Map) fileCache _ as HfileCache
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.sync.Map) propertiesCache _ as HpropertiesCache
  wp_apply wp_GlobalAlloc (V := GoInterface) errNotExtendable _ as HerrNotExtendable
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrMissingExtension _ as HErrMissingExtension
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrInternalBadWireType _ as HErrInternalBadWireType
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrTooLarge _ as HErrTooLarge
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrNil _ as HErrNil
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.sync _root_.Perennial.sync.initialize'
      EtcdGrove.ExternalInit.sync _root_.Perennial.sync.wp_initialize' _ Hinit.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply (_root_.Perennial.google_golang_org.protobuf.runtime.protoiface.wp_initialize'_lb _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.google_golang_org.protobuf.proto _root_.Perennial.google_golang_org.protobuf.proto.initialize'
      EtcdGrove.ExternalInit.google_golang_org_protobuf_proto _root_.Perennial.google_golang_org.protobuf.proto.wp_initialize' _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (_root_.Perennial.google_golang_org.protobuf.reflect.protoreflect.wp_initialize'_lb _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.errors _root_.Perennial.errors.initialize'
      EtcdGrove.ExternalInit.errors _root_.Perennial.errors.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of ErrNil))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrNil ⟨#_, #MErrNil⟩
  -- translated initializer of ErrTooLarge))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrTooLarge ⟨#_, #MErrTooLarge⟩
  -- translated initializer of ErrInternalBadWireType))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrInternalBadWireType ⟨#_, #MErrInternalBadWireType⟩
  -- translated initializer of ErrMissingExtension))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrMissingExtension ⟨#_, #MErrMissingExtension⟩
  -- translated initializer of errNotExtendable))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xerrNotExtendable ⟨#_, #MerrNotExtendable⟩
  -- translated initializer of errBadUTF8))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xerrBadUTF8 ⟨#_, #MerrBadUTF8⟩
  -- translated initializer of defaultTextMarshaler))
  -- translated initializer of compactTextMarshaler))
  -- translated initializer of newline))
  try wp_auto
  wp_apply wp_string_to_bytes go!"\n" as %_ ⟨-, -⟩
  -- translated initializer of endBraceNewline))
  try wp_auto
  wp_apply wp_string_to_bytes go!"}\n" as %_ ⟨-, -⟩
  -- translated initializer of posInf))
  try wp_auto
  wp_apply wp_string_to_bytes go!"inf" as %_ ⟨-, -⟩
  -- translated initializer of negInf))
  try wp_auto
  wp_apply wp_string_to_bytes go!"-inf" as %_ ⟨-, -⟩
  -- translated initializer of nan))
  try wp_auto
  wp_apply wp_string_to_bytes go!"nan" as %_ ⟨-, -⟩
  -- translated initializer of zeroBytes))
  try wp_auto
  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 0) (by decide)) as %_ ⟨-, -, -⟩
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.golang.protobuf.proto get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.golang.protobuf.proto }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end github_com.golang.protobuf.proto

end init

end Perennial

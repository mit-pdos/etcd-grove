/-
Package initialization of `google_golang_org.grpc.grpclog.internal`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact (`grpclogInternalInit`, `cache/v3/Base.lean`; #81 D6, 2026-12-02, until then `True`): the
logger variables `LoggerV2Impl` and `DepthLoggerV2Impl` (no initializers: each holds `nil`) as write-only
hook cells (`hookCell`), which `grpclog.SetLoggerV2`, called by package initializers, stores in. Its
initializer initializes its imports, allocates its variables and runs their translated initializers
(prove-k8s3, 2026-11-21): `severityName`, a slice literal, and the function values `sprintf`, `sprint`,
`sprintln` (`fmt`'s) and `exit` (`os.Exit`).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.log.Link
public import Proof.os.Init
public import Proof.runtime.InitInv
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
variable [package_sem : _root_.Perennial.google_golang_org.grpc.grpclog.internal.Assumptions]

namespace google_golang_org.grpc.grpclog.internal

theorem wp_initialize'_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.google_golang_org.grpc.grpclog.internal get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.grpclog.internal }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := _) exit _ as Hexit
  wp_apply wp_GlobalAlloc (V := _) sprintln _ as Hsprintln
  wp_apply wp_GlobalAlloc (V := _) sprint _ as Hsprint
  wp_apply wp_GlobalAlloc (V := _) sprintf _ as Hsprintf
  wp_apply wp_GlobalAlloc (V := _) severityName _ as HseverityName
  wp_apply wp_GlobalAlloc (V := _) DepthLoggerV2Impl _ as HDepthLoggerV2Impl
  wp_apply wp_GlobalAlloc (V := _) LoggerV2Impl _ as HLoggerV2Impl
  wp_apply (_root_.Perennial.os.wp_initialize'_lb _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.log _root_.Perennial.log.initialize'
      EtcdGrove.ExternalInit.log _root_.Perennial.log.wp_initialize' _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.io _root_.Perennial.io.initialize'
      EtcdGrove.ExternalInit.io _root_.Perennial.io.wp_initialize' _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.fmt _root_.Perennial.fmt.initialize'
      EtcdGrove.ExternalInit.fmt _root_.Perennial.fmt.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of severityName))
  try wp_auto
  wp_apply (wp_slice_literal (l := [go!"INFO", go!"WARNING", go!"ERROR", go!"FATAL"])); isplitr; (· ipureintro; rfl); iintro %sn -
  try wp_auto
  -- translated initializer of sprintf))
  -- translated initializer of sprint))
  -- translated initializer of sprintln))
  -- translated initializer of exit))
  imod (EtcdGrove.grpcInternal.hookCell_alloc (hG := hG) (V := GoInterface) ⊤ _ _) $$ HLoggerV2Impl with #CLoggerV2Impl
  imod (EtcdGrove.grpcInternal.hookCell_alloc (hG := hG) (V := GoInterface) ⊤ _ _) $$ HDepthLoggerV2Impl with #CDepthLoggerV2Impl
  iframe Hown
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal _
  is_pkg_init_finish
  try imodintro
  unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.internal.grpclogInternalInit _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.internal.loggerCells
  simp only [_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.hookCells]
  iframe #
  try (imodintro; itrivial)

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.google_golang_org.grpc.grpclog.internal get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.grpclog.internal }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end google_golang_org.grpc.grpclog.internal

end init

end Perennial

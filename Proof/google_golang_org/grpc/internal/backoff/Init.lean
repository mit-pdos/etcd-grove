/-
Package initialization of `google_golang_org.grpc.internal.backoff`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. Its initializer allocates `DefaultExponential` and `ErrResetBackoff`,
initializes its imports and runs their translated initializers (grpc-model, 2026-12-02, #81 G0): a struct
literal of `backoff.DefaultConfig` (its load: `backoff`'s fact) and `errors.New` of a constant.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.errors.Link
public import Proof.google_golang_org.grpc.backoff.Init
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
variable [package_sem : _root_.Perennial.google_golang_org.grpc.internal.backoff.Assumptions]

namespace google_golang_org.grpc.internal.backoff

theorem wp_initialize'_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.backoff get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.backoff }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrResetBackoff _ as HErrResetBackoff
  wp_apply wp_GlobalAlloc (V := google_golang_org.grpc.internal.backoff.Exponential) DefaultExponential _ as HDefaultExponential
  wp_apply (_root_.Perennial.google_golang_org.grpc.backoff.wp_initialize'_lb _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.errors _root_.Perennial.errors.initialize'
      EtcdGrove.ExternalInit.errors _root_.Perennial.errors.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of DefaultExponential))
  ihave #Hbo : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.backoff.backoffInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hd2
  unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.backoff.backoffInit
  icases Hbo with ⟨%dc, #Hdc⟩
  try wp_auto
  -- translated initializer of ErrResetBackoff))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrResetBackoff ⟨#_, #MErrResetBackoff⟩
  -- translated initializer of _root_.Perennial.google_golang_org.grpc.backoff.DefaultConfig))
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.google_golang_org.grpc.internal.backoff get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.backoff }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end google_golang_org.grpc.internal.backoff

end init

end Perennial

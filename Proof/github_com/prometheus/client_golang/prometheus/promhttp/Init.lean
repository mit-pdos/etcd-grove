/-
Package initialization of `github_com.prometheus.client_golang.prometheus.promhttp`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True` (`PkgInit.lean`). Its initializer initializes its imports, makes `pickDelegator` (a slice of 32 functions, `delegator.go`) and
runs its translated `init`, which stores functions in it.
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.promhttp.PkgInit
public import Perennial.Proof.context.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import Proof.github_com.prometheus.client_golang.prometheus.Init
public import Proof.github_com.prometheus.client_model.go.Init
public import Proof.net.http.Init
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
variable [package_sem : _root_.Perennial.github_com.prometheus.client_golang.prometheus.promhttp.Assumptions]
variable [promreg_gs : EtcdGrove.prometheus.PromRegGS GF]

namespace github_com.prometheus.client_golang.prometheus.promhttp

theorem wp_initialize'_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.prometheus.client_golang.prometheus.promhttp get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus.promhttp }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoSlice) pickDelegator _ as HpickDelegator
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.context _root_.Perennial.context.initialize'
      EtcdGrove.ExternalInit.context _root_.Perennial.context.wp_initialize' _ Hinit.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd7⟩
  wp_apply (_root_.Perennial.github_com.prometheus.client_golang.prometheus.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd6⟩
  wp_apply (_root_.Perennial.github_com.prometheus.client_model.go.wp_initialize'_lb _ Hinit.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.time _root_.Perennial.time.initialize'
      EtcdGrove.ExternalInit.time _root_.Perennial.time.wp_initialize' _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.sync _root_.Perennial.sync.initialize'
      EtcdGrove.ExternalInit.sync _root_.Perennial.sync.wp_initialize' _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (_root_.Perennial.net.http.wp_initialize'_lb _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.io _root_.Perennial.io.initialize'
      EtcdGrove.ExternalInit.io _root_.Perennial.io.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of pickDelegator))
  try wp_auto
  wp_apply wp_slice_make2 (V := GoFunc) (W64 32) $$ [] as %pd ⟨Hpd, -⟩
  · ipureintro; decide
  try wp_auto
  -- the translated init.«0»
  wp_func_call
  wp_call
  try wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hpd
  have Hl : sint.Z pd.len = 32 := by simp only [List.length_replicate] at Hlen; word
  repeat (rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [Hl]; decide))]; wp_auto; wp_apply wp_store_slice_index (V := GoFunc) pd _ _ _ $$ [Hpd] as Hpd; (iframe Hpd; ipureintro; simp only [List.length_set, List.length_replicate]; decide); try wp_auto)
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.prometheus.client_golang.prometheus.promhttp get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus.promhttp }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end github_com.prometheus.client_golang.prometheus.promhttp

end init

end Perennial

/-
Package initialization of `net.url`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact (`urlInit`, `url/PkgInit.lean`): `table` holds `encTableList`, the entries
`gen_encoding_table.go` computes, read-only for good. Its initializer allocates `table`, initializes
`strings` and stores the table's literal (phase 7 S5, 2026-11-24: translated, with `shouldEscape`,
`unescape`, `escape`, `EscapedPath`) and the two settings `godebug.New` makes (#102 item 9, 2026-12-22).
-/
module

public import Proof.net.url.PkgInit
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Proof.internal.godebug.Init
public import Proof.net.netip.Init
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
variable [package_sem : _root_.Perennial.net.url.Assumptions]

namespace net.url

theorem wp_initialize'_lb [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.net.url get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.net.url }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := Loc) urlmaxqueryparams _ as Hurlmaxqueryparams
  wp_apply wp_GlobalAlloc (V := Loc) urlstrictcolons _ as Hurlstrictcolons
  wp_apply wp_GlobalAlloc (V := GoArray w8 256) table _ as Htable
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.strings _root_.Perennial.strings.initialize'
      EtcdGrove.ExternalInit.strings _root_.Perennial.strings.wp_initialize' _ Hinit.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd6⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.strconv _root_.Perennial.strconv.initialize'
      EtcdGrove.ExternalInit.strconv _root_.Perennial.strconv.wp_initialize' _ Hinit.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply (_root_.Perennial.net.netip.wp_initialize'_lb _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (_root_.Perennial.internal.godebug.wp_initialize'_lb _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.fmt _root_.Perennial.fmt.initialize'
      EtcdGrove.ExternalInit.fmt _root_.Perennial.fmt.wp_initialize' _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.errors _root_.Perennial.errors.initialize'
      EtcdGrove.ExternalInit.errors _root_.Perennial.errors.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of table))
  try wp_auto
  -- translated initializer of urlstrictcolons))
  wp_func_call
  wp_call
  wp_auto
  irename «$r0» => HcolonsSetting
  -- translated initializer of urlmaxqueryparams))
  wp_func_call
  wp_call
  wp_auto
  irename «$r0» => HmaxSetting
  ipersist Htable
  ipersist Hurlmaxqueryparams
  ipersist Hurlstrictcolons
  ipersist HmaxSetting
  ipersist HcolonsSetting
  iframe Hown
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal _
  is_pkg_init_finish
  try (isplitl []; · (imodintro; itrivial))
  imodintro
  unfold urlInit urlSetting
  isplitl []
  · iexists _; iframe Htable
    ipureintro
    set_option maxRecDepth 100000 in decide
  isplitl []
  · iexists _; iframe Hurlmaxqueryparams; iStructNamed HmaxSetting; iexact name
  · iexists _; iframe Hurlstrictcolons; iStructNamed HcolonsSetting; iexact name

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.net.url get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.net.url }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end net.url

end init

end Perennial

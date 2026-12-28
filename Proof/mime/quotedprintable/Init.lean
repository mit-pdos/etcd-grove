/-
Package initialization of `mime.quotedprintable`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs their
translated initializers (`crlf`, `lf` and `softSuffix`, conversions of constant strings to byte slices, and the
string `lwspChar`).
-/
module

public import Proof.mime.quotedprintable.Base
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
variable [package_sem : _root_.Perennial.mime.quotedprintable.Assumptions]

namespace mime.quotedprintable

theorem wp_initialize'_lb (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.mime.quotedprintable get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.mime.quotedprintable }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := _) lwspChar _ as HlwspChar
  wp_apply wp_GlobalAlloc (V := _) softSuffix _ as HsoftSuffix
  wp_apply wp_GlobalAlloc (V := _) lf _ as Hlf
  wp_apply wp_GlobalAlloc (V := _) crlf _ as Hcrlf
  -- translated initializer of crlf))
  try wp_auto
  wp_apply wp_string_to_bytes go!"\r\n" as %scrlf -
  try wp_auto
  -- translated initializer of lf))
  try wp_auto
  wp_apply wp_string_to_bytes go!"\n" as %slf -
  try wp_auto
  -- translated initializer of softSuffix))
  try wp_auto
  wp_apply wp_string_to_bytes go!"=" as %ssoftSuffix -
  try wp_auto
  -- translated initializer of lwspChar))
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.mime.quotedprintable get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.mime.quotedprintable }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end mime.quotedprintable

end init

end Perennial

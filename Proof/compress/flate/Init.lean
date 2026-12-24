/-
Package initialization of `compress.flate`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs their
translated initializers: `levels` and
`codegenOrder` (slice literals), the array literals of its code tables, `errWriterClosed`, and three `sync.OnceValue`s
of functions that are not called.
-/
module

public import Proof.compress.flate.Base
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.math.Link
public import Perennial.Proof.math.bits.Link
public import Perennial.Proof.slices.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.sync.Link
public import Proof.bufio.Init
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
variable [package_sem : _root_.Perennial.compress.flate.Assumptions]

namespace compress.flate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem wp_initialize'_lb [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.compress.flate get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.compress.flate }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := _) offsetCodes14 _ as HoffsetCodes14
  wp_apply wp_GlobalAlloc (V := _) offsetCodes _ as HoffsetCodes
  wp_apply wp_GlobalAlloc (V := _) lengthCodes1 _ as HlengthCodes1
  wp_apply wp_GlobalAlloc (V := _) lengthCodes _ as HlengthCodes
  wp_apply wp_GlobalAlloc (V := _) codeOrder _ as HcodeOrder
  wp_apply wp_GlobalAlloc (V := _) fixedOffsetEncoding _ as HfixedOffsetEncoding
  wp_apply wp_GlobalAlloc (V := _) fixedLiteralEncoding _ as HfixedLiteralEncoding
  wp_apply wp_GlobalAlloc (V := _) huffOffset _ as HhuffOffset
  wp_apply wp_GlobalAlloc (V := _) codegenOrder _ as HcodegenOrder
  wp_apply wp_GlobalAlloc (V := _) offsetCombined _ as HoffsetCombined
  wp_apply wp_GlobalAlloc (V := _) offsetExtraBits _ as HoffsetExtraBits
  wp_apply wp_GlobalAlloc (V := _) lengthBase _ as HlengthBase
  wp_apply wp_GlobalAlloc (V := _) lengthExtraBits _ as HlengthExtraBits
  wp_apply wp_GlobalAlloc (V := _) errWriterClosed _ as HerrWriterClosed
  wp_apply wp_GlobalAlloc (V := _) levels _ as Hlevels
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.strconv _root_.Perennial.strconv.initialize'
      EtcdGrove.ExternalInit.strconv _root_.Perennial.strconv.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd9⟩
  wp_apply (_root_.Perennial.bufio.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd8⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.sync _root_.Perennial.sync.initialize'
      EtcdGrove.ExternalInit.sync _root_.Perennial.sync.wp_initialize' _ Hinit.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd7⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.math.bits _root_.Perennial.math.bits.initialize'
      EtcdGrove.ExternalInit.math_bits _root_.Perennial.math.bits.wp_initialize' _ Hinit.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd6⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.slices _root_.Perennial.slices.initialize'
      EtcdGrove.ExternalInit.slices _root_.Perennial.slices.wp_initialize' _ Hinit.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.math _root_.Perennial.math.initialize'
      EtcdGrove.ExternalInit.math _root_.Perennial.math.wp_initialize' _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.io _root_.Perennial.io.initialize'
      EtcdGrove.ExternalInit.io _root_.Perennial.io.wp_initialize' _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.fmt _root_.Perennial.fmt.initialize'
      EtcdGrove.ExternalInit.fmt _root_.Perennial.fmt.wp_initialize' _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.errors _root_.Perennial.errors.initialize'
      EtcdGrove.ExternalInit.errors _root_.Perennial.errors.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of levels))
  try wp_auto
  wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %slv ⟨Slv, -⟩
  try wp_auto
  -- translated initializer of errWriterClosed))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xerrWriterClosed ⟨#_, #MerrWriterClosed⟩
  -- translated initializer of lengthExtraBits))
  -- translated initializer of lengthBase))
  -- translated initializer of offsetExtraBits))
  -- translated initializer of offsetCombined))
  -- translated initializer of codegenOrder))
  try wp_auto
  wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %scg ⟨Scg, -⟩
  try wp_auto
  -- translated initializer of huffOffset))
  try wp_auto
  wp_func_lits
  try wp_auto
  wp_apply _root_.Perennial.sync.wp_OnceValue as %ho -
  try wp_auto
  -- translated initializer of fixedLiteralEncoding))
  try wp_auto
  wp_apply _root_.Perennial.sync.wp_OnceValue as %fl -
  try wp_auto
  -- translated initializer of fixedOffsetEncoding))
  try wp_auto
  wp_apply _root_.Perennial.sync.wp_OnceValue as %fo -
  try wp_auto
  -- translated initializer of codeOrder))
  -- translated initializer of lengthCodes))
  -- translated initializer of lengthCodes1))
  -- translated initializer of offsetCodes))
  -- translated initializer of offsetCodes14))
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.compress.flate get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.compress.flate }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end compress.flate

end init

end Perennial

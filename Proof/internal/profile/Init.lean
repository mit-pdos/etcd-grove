/-
Package initialization of `internal.profile`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs their
translated initializers: the decoders' tables (slice literals
of function literals, built and not called) and two `fmt.Errorf` errors without verbs.
-/
module

public import Proof.internal.profile.Base
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.slices.Link
public import Perennial.Proof.sort.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.time.Link
public import Proof.compress.gzip.Init
public import Proof.regexp.Init
public import Perennial.Proof.errors.NewVar
public import Proof.fmt.OutLemmas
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
variable [package_sem : _root_.Perennial.internal.profile.Assumptions]

namespace internal.profile

theorem wp_initialize'_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.internal.profile get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.internal.profile }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := _) ErrNoData _ as HErrNoData
  wp_apply wp_GlobalAlloc (V := _) errMalformed _ as HerrMalformed
  wp_apply wp_GlobalAlloc (V := _) functionDecoder _ as HfunctionDecoder
  wp_apply wp_GlobalAlloc (V := _) lineDecoder _ as HlineDecoder
  wp_apply wp_GlobalAlloc (V := _) locationDecoder _ as HlocationDecoder
  wp_apply wp_GlobalAlloc (V := _) mappingDecoder _ as HmappingDecoder
  wp_apply wp_GlobalAlloc (V := _) labelDecoder _ as HlabelDecoder
  wp_apply wp_GlobalAlloc (V := _) sampleDecoder _ as HsampleDecoder
  wp_apply wp_GlobalAlloc (V := _) valueTypeDecoder _ as HvalueTypeDecoder
  wp_apply wp_GlobalAlloc (V := _) profileDecoder _ as HprofileDecoder
  wp_apply (_root_.Perennial.regexp.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd11⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.slices _root_.Perennial.slices.initialize'
      EtcdGrove.ExternalInit.slices _root_.Perennial.slices.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd10⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.time _root_.Perennial.time.initialize'
      EtcdGrove.ExternalInit.time _root_.Perennial.time.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd9⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.io _root_.Perennial.io.initialize'
      EtcdGrove.ExternalInit.io _root_.Perennial.io.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd8⟩
  wp_apply (_root_.Perennial.compress.gzip.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd7⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.bytes _root_.Perennial.bytes.initialize'
      EtcdGrove.ExternalInit.bytes _root_.Perennial.bytes.wp_initialize' _ Hinit.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd6⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.strconv _root_.Perennial.strconv.initialize'
      EtcdGrove.ExternalInit.strconv _root_.Perennial.strconv.wp_initialize' _ Hinit.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.strings _root_.Perennial.strings.initialize'
      EtcdGrove.ExternalInit.strings _root_.Perennial.strings.wp_initialize' _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.sort _root_.Perennial.sort.initialize'
      EtcdGrove.ExternalInit.sort _root_.Perennial.sort.wp_initialize' _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.fmt _root_.Perennial.fmt.initialize'
      EtcdGrove.ExternalInit.fmt _root_.Perennial.fmt.wp_initialize' _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.errors _root_.Perennial.errors.initialize'
      EtcdGrove.ExternalInit.errors _root_.Perennial.errors.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of profileDecoder))
  try wp_auto
  wp_apply (wp_slice_literal (l := _))
  wp_func_lits
  wp_auto
  isplitr
  · ipureintro; rfl
  iintro %sprofileDecoder ⟨SprofileDecoder, -⟩
  try wp_auto
  -- translated initializer of valueTypeDecoder))
  try wp_auto
  wp_apply (wp_slice_literal (l := _))
  wp_func_lits
  wp_auto
  isplitr
  · ipureintro; rfl
  iintro %svalueTypeDecoder ⟨SvalueTypeDecoder, -⟩
  try wp_auto
  -- translated initializer of sampleDecoder))
  try wp_auto
  wp_apply (wp_slice_literal (l := _))
  wp_func_lits
  wp_auto
  isplitr
  · ipureintro; rfl
  iintro %ssampleDecoder ⟨SsampleDecoder, -⟩
  try wp_auto
  -- translated initializer of labelDecoder))
  try wp_auto
  wp_apply (wp_slice_literal (l := _))
  wp_func_lits
  wp_auto
  isplitr
  · ipureintro; rfl
  iintro %slabelDecoder ⟨SlabelDecoder, -⟩
  try wp_auto
  -- translated initializer of mappingDecoder))
  try wp_auto
  wp_apply (wp_slice_literal (l := _))
  wp_func_lits
  wp_auto
  isplitr
  · ipureintro; rfl
  iintro %smappingDecoder ⟨SmappingDecoder, -⟩
  try wp_auto
  -- translated initializer of locationDecoder))
  try wp_auto
  wp_apply (wp_slice_literal (l := _))
  wp_func_lits
  wp_auto
  isplitr
  · ipureintro; rfl
  iintro %slocationDecoder ⟨SlocationDecoder, -⟩
  try wp_auto
  -- translated initializer of lineDecoder))
  try wp_auto
  wp_apply (wp_slice_literal (l := _))
  wp_func_lits
  wp_auto
  isplitr
  · ipureintro; rfl
  iintro %slineDecoder ⟨SlineDecoder, -⟩
  try wp_auto
  -- translated initializer of functionDecoder))
  try wp_auto
  wp_apply (wp_slice_literal (l := _))
  wp_func_lits
  wp_auto
  isplitr
  · ipureintro; rfl
  iintro %sfunctionDecoder ⟨SfunctionDecoder, -⟩
  try wp_auto
  -- translated initializer of errMalformed))
  try wp_auto
  -- `fmt.Errorf("malformed profile format")`: no verb, Go returns `errors.New` of the format
  wp_apply (EtcdGrove.fmt.wp_Errorf_noPct _ _ (by decide)) $$ [] as %xerrMalformed ⟨#MerrMalformed, -⟩
  · iframe #; iapply ownSlice_nil
  -- translated initializer of ErrNoData))
  try wp_auto
  -- `fmt.Errorf("empty input file")`: no verb, Go returns `errors.New` of the format
  wp_apply (EtcdGrove.fmt.wp_Errorf_noPct _ _ (by decide)) $$ [] as %xErrNoData ⟨#MErrNoData, -⟩
  · iframe #; iapply ownSlice_nil
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.internal.profile get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.internal.profile }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end internal.profile

end init

end Perennial

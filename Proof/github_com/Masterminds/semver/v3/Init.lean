/-
Package initialization of `github_com.Masterminds.semver.v3`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact (`semverInit`, `PkgInit.lean`): the seven error variables that `StrictNewVersion` and its
helpers return each hold a fixed non-nil error. Its initializer allocates them, initializes its imports, runs
their translated initializers (`errors.New` calls and, for `ErrVersionTooLong`, `fmt.Errorf` with the constant
`MaxVersionLen`, `version.go`) and its two trusted `init` functions, whose models do nothing.
-/
module

public import Proof.github_com.Masterminds.semver.v3.PkgInit
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.fmt.Results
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
variable [package_sem : _root_.Perennial.github_com.Masterminds.semver.v3.Assumptions]

namespace github_com.Masterminds.semver.v3

theorem wp_initialize'_lb [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.Masterminds.semver.v3 get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrVersionTooLong _ as HErrVersionTooLong
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrInvalidPrerelease _ as HErrInvalidPrerelease
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrInvalidMetadata _ as HErrInvalidMetadata
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrSegmentStartsZero _ as HErrSegmentStartsZero
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrInvalidCharacters _ as HErrInvalidCharacters
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrEmptyString _ as HErrEmptyString
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrInvalidSemVer _ as HErrInvalidSemVer
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.strconv _root_.Perennial.strconv.initialize'
      EtcdGrove.ExternalInit.strconv _root_.Perennial.strconv.wp_initialize' _ Hinit.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.strings _root_.Perennial.strings.initialize'
      EtcdGrove.ExternalInit.strings _root_.Perennial.strings.wp_initialize' _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.fmt _root_.Perennial.fmt.initialize'
      EtcdGrove.ExternalInit.fmt _root_.Perennial.fmt.wp_initialize' _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.errors _root_.Perennial.errors.initialize'
      EtcdGrove.ExternalInit.errors _root_.Perennial.errors.wp_initialize' _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.bytes _root_.Perennial.bytes.initialize'
      EtcdGrove.ExternalInit.bytes _root_.Perennial.bytes.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of ErrInvalidSemVer))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrInvalidSemVer ⟨#_, #MErrInvalidSemVer⟩
  -- translated initializer of ErrEmptyString))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrEmptyString ⟨#_, #MErrEmptyString⟩
  -- translated initializer of ErrInvalidCharacters))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrInvalidCharacters ⟨#_, #MErrInvalidCharacters⟩
  -- translated initializer of ErrSegmentStartsZero))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrSegmentStartsZero ⟨#_, #MErrSegmentStartsZero⟩
  -- translated initializer of ErrInvalidMetadata))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrInvalidMetadata ⟨#_, #MErrInvalidMetadata⟩
  -- translated initializer of ErrInvalidPrerelease))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrInvalidPrerelease ⟨#_, #MErrInvalidPrerelease⟩
  -- translated initializer of ErrVersionTooLong))
  try wp_auto
  -- `fmt.Errorf("... (max %d bytes)", MaxVersionLen)`: the arguments' slice, then a non-nil error
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %svl ⟨Hsvl, -⟩
  try wp_auto
  wp_apply _root_.Perennial.fmt.wp_Errorf_argsWf _ _ _ ?wfvl $$ [$Hsvl] as %evl -
  case wfvl => exact _root_.Perennial.fmt.ArgsWf.cons_int _ _ _ (.int _) _root_.Perennial.fmt.ArgsWf.nil
  -- the translated init.«0»
  wp_func_call
  wp_call
  try wp_auto
  -- the translated init.«1»
  wp_func_call
  wp_call
  try wp_auto
  ipersist HErrInvalidSemVer
  ipersist HErrEmptyString
  ipersist HErrInvalidCharacters
  ipersist HErrSegmentStartsZero
  ipersist HErrInvalidMetadata
  ipersist HErrInvalidPrerelease
  ipersist HErrVersionTooLong
  iframe Hown
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal _
  is_pkg_init_finish
  imodintro
  unfold semverInit
  isplitr
  · iexists _; iexact HErrInvalidSemVer
  isplitr
  · iexists _; iexact HErrEmptyString
  isplitr
  · iexists _; iexact HErrInvalidCharacters
  isplitr
  · iexists _; iexact HErrSegmentStartsZero
  isplitr
  · iexists _; iexact HErrInvalidMetadata
  isplitr
  · iexists _; iexact HErrInvalidPrerelease
  iexists _; iexact HErrVersionTooLong

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.Masterminds.semver.v3 get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end github_com.Masterminds.semver.v3

end init

end Perennial

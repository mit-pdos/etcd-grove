/-
Package initialization of `regexp`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. Its initializer allocates its variables, initializes `sync`, runs its variables'
translated initializers (slice literals of constants: `noRune`, `noNext`, `anyRuneNotNL`, `anyRune`; the array
literal `matchSize`; the others zero) and its translated `init`, which sets the bits of `specialBytes` for
`QuoteMeta`'s special characters (`Proof/regexp/SpecialBytes.lean`) (env80, 2026-12-02: binarylog imports it).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.sync.Link
public import Proof.regexp.SpecialBytes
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
variable [package_sem : _root_.Perennial.regexp.Assumptions]

namespace regexp

theorem wp_initialize'_lb (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.regexp get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.regexp }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoArray w8 16) specialBytes _ as HspecialBytes
  wp_apply wp_GlobalAlloc (V := GoArray _root_.Perennial.sync.Pool 5) matchPool _ as HmatchPool
  wp_apply wp_GlobalAlloc (V := GoArray w64 5) matchSize _ as HmatchSize
  wp_apply wp_GlobalAlloc (V := GoSlice) anyRune _ as HanyRune
  wp_apply wp_GlobalAlloc (V := GoSlice) anyRuneNotNL _ as HanyRuneNotNL
  wp_apply wp_GlobalAlloc (V := GoSlice) noNext _ as HnoNext
  wp_apply wp_GlobalAlloc (V := GoSlice) noRune _ as HnoRune
  wp_apply wp_GlobalAlloc (V := GoArray w64 0) arrayNoInts _ as HarrayNoInts
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.sync.Pool) onePassPool _ as HonePassPool
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.sync.Pool) bitStatePool _ as HbitStatePool
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.sync _root_.Perennial.sync.initialize'
      EtcdGrove.ExternalInit.sync _root_.Perennial.sync.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of noRune))
  try wp_auto
  wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %snoRune ⟨SnoRune, -⟩
  try wp_auto
  -- translated initializer of noNext))
  try wp_auto
  wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %snoNext ⟨SnoNext, -⟩
  try wp_auto
  -- translated initializer of anyRuneNotNL))
  try wp_auto
  wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sanyRuneNotNL ⟨SanyRuneNotNL, -⟩
  try wp_auto
  -- translated initializer of anyRune))
  try wp_auto
  wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sanyRune ⟨SanyRune, -⟩
  try wp_auto
  -- translated initializer of matchSize))
  try wp_auto
  -- the translated init.«0», by its spec
  wp_apply (EtcdGrove.regexp.wp_init_specialBytes _) $$ HspecialBytes as ⟨%sb, HspecialBytes⟩
  try wp_auto
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.regexp get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.regexp }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end regexp

end init

end Perennial

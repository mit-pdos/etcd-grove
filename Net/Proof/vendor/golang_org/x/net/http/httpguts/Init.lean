/-
Package initialization of `vendor.golang_org.x.net.http.httpguts`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact (`tokenTable`, `httpguts/TokenTable.lean`): `isTokenTable` holds, for each byte `c`,
`net.http.fieldByte c`, read-only for good. Its initializer allocates `isTokenTable` and `validHostByte`
and stores their array literals (#61, 2026-12-16: until then its fact was `True`).
-/
module

public import Net.Proof.vendor.golang_org.x.net.http.httpguts.Base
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
variable [package_sem : _root_.Perennial.vendor.golang_org.x.net.http.httpguts.Assumptions]

namespace vendor.golang_org.x.net.http.httpguts

theorem wp_initialize'_lb (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.vendor.golang_org.x.net.http.httpguts get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.vendor.golang_org.x.net.http.httpguts }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := GoArray Bool 256) validHostByte _ as HvalidHostByte
  wp_apply wp_GlobalAlloc (V := GoArray Bool 256) isTokenTable _ as HisTokenTable
  -- translated initializer of isTokenTable))
  try wp_auto
  -- translated initializer of validHostByte))
  try wp_auto
  ipersist HisTokenTable
  iframe Hown
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal _
  is_pkg_init_finish
  try (isplitl []; · (imodintro; itrivial))
  imodintro
  unfold tokenTable
  iexists _; iframe HisTokenTable
  ipureintro
  set_option maxRecDepth 100000 in decide

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.vendor.golang_org.x.net.http.httpguts get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.vendor.golang_org.x.net.http.httpguts }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end vendor.golang_org.x.net.http.httpguts

end init

end Perennial

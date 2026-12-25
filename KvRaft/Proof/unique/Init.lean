-- The copy for the part `KvRaft/` of `Proof/unique/Init.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Package initialization of `unique`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact (`handlesInit`, `unique/PkgInit.lean`): `handles` holds a map for good, protected by
`handlesMu`. Its initializer makes the empty map.
-/
module

public import KvRaft.Proof.unique.PkgInit
public import Perennial.Proof.sync.Link
public import Perennial.Proof.sync.Link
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
variable [package_sem : _root_.Perennial.unique.Assumptions]

namespace unique

theorem wp_initialize'_lb (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.unique get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.unique }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := Loc) handles _ as Hhandles
  wp_apply wp_GlobalAlloc (V := sync.Mutex) handlesMu _ as HhandlesMu
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.sync _root_.Perennial.sync.initialize'
      EtcdGrove.ExternalInit.sync _root_.Perennial.sync.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of handles))
  try wp_auto
  letI := unique.detailKeys
  wp_apply (wp_map_make1 (K := GoInterface) (V := GoInterface) go.any go.any) as %mref Hm
  try wp_auto
  ipersist Hhandles
  ihave HI := handlesInv_empty mref $$ Hm
  imod _root_.Perennial.sync.init_Mutex (handlesInv mref) ⊤ (globalAddr handlesMu) $$ HhandlesMu [HI] with ⟨%γm, #HM⟩
  · inext; iexact HI
  iframe Hown
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal _
  is_pkg_init_finish
  try (isplitl []; · (imodintro; itrivial))
  imodintro
  unfold handlesInit
  iexists mref, γm
  iframe Hhandles
  iexact HM

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.unique get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.unique }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end unique

end init

end Perennial

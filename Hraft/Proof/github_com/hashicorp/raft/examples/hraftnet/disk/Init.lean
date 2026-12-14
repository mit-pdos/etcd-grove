/-
Package initialization of `github_com.hashicorp.raft.examples.hraftnet.disk`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact (`Base.lean`): its error variables (`ErrCorrupt`, `ErrNotFound`, `ErrMissing`, `ErrNoSnapshot`, `ErrClosed`, translated
`errors.New` calls) each hold `errors.New` of their message (`errors.newVar`). Its initializer
allocates its variables, initializes its imports and runs their translated initializers.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.Base
public import Perennial.Proof.errors.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.sync.Link
public import Hraft.Proof.github_com.hashicorp.raft.Init
public import Hraft.Proof.github_com.hashicorp.raft.examples.snapstore.Init
public import Hraft.Proof.github_com.mit_pdos.etcd_grove.examples.lib.durable.Init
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
variable [package_sem : _root_.Perennial.github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

namespace github_com.hashicorp.raft.examples.hraftnet.disk

theorem wp_initialize'_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.hashicorp.raft.examples.hraftnet.disk get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.disk }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrClosed _ as HErrClosed
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrNoSnapshot _ as HErrNoSnapshot
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrMissing _ as HErrMissing
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrNotFound _ as HErrNotFound
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrCorrupt _ as HErrCorrupt
  wp_apply (_root_.Perennial.github_com.hashicorp.raft.examples.snapstore.wp_initialize'_lb _ Hinit.2.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd7⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.strconv _root_.Perennial.strconv.initialize'
      EtcdGrove.ExternalInit.strconv _root_.Perennial.strconv.wp_initialize' _ Hinit.2.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd6⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.io _root_.Perennial.io.initialize'
      EtcdGrove.ExternalInit.io _root_.Perennial.io.wp_initialize' _ Hinit.2.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd5⟩
  wp_apply (_root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.durable.wp_initialize'_lb _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (_root_.Perennial.github_com.hashicorp.raft.wp_initialize'_lb _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.sync _root_.Perennial.sync.initialize'
      EtcdGrove.ExternalInit.sync _root_.Perennial.sync.wp_initialize' _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.errors _root_.Perennial.errors.initialize'
      EtcdGrove.ExternalInit.errors _root_.Perennial.errors.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of ErrCorrupt))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrCorrupt ⟨#SErrCorrupt, #MErrCorrupt⟩
  -- translated initializer of ErrNotFound))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrNotFound ⟨#SErrNotFound, #MErrNotFound⟩
  -- translated initializer of ErrMissing))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrMissing ⟨#SErrMissing, #MErrMissing⟩
  -- translated initializer of ErrNoSnapshot))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrNoSnapshot ⟨#SErrNoSnapshot, #MErrNoSnapshot⟩
  -- translated initializer of ErrClosed))
  try wp_auto
  wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrClosed ⟨#SErrClosed, #MErrClosed⟩
  try wp_auto
  ipersist HErrCorrupt
  ipersist HErrNotFound
  ipersist HErrMissing
  ipersist HErrNoSnapshot
  ipersist HErrClosed
  iframe Hown
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal _
  is_pkg_init_finish
  imodintro
  unfold isInit
  unfold _root_.Perennial.errors.newVar
  isplitr
  · iexists _; iframe HErrCorrupt SErrCorrupt MErrCorrupt
  isplitr
  · iexists _; iframe HErrNotFound SErrNotFound MErrNotFound
  isplitr
  · iexists _; iframe HErrMissing SErrMissing MErrMissing
  isplitr
  · iexists _; iframe HErrNoSnapshot SErrNoSnapshot MErrNoSnapshot
  iexists _; iframe HErrClosed SErrClosed MErrClosed

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.hashicorp.raft.examples.hraftnet.disk get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.disk }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end github_com.hashicorp.raft.examples.hraftnet.disk

end init

end Perennial

/-
Package initialization of `k8s_io.klog.v2.internal.buffer`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact (`klogBufferInit`, `storage/etcd3/Base.lean`): `buffers` is a
`sync.Pool` of line buffers, each owned by whoever takes it. Its initializer allocates `buffers` and stores a
`sync.Pool` literal whose `New` returns `new(Buffer)` (2026-12-28).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import Proof.k8s_io.klog.v2.internal.severity.Init
public import Perennial.Proof.bytes.BufferBasics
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
variable [package_sem : _root_.Perennial.k8s_io.klog.v2.internal.buffer.Assumptions]

namespace k8s_io.klog.v2.internal.buffer

theorem wp_initialize'_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.k8s_io.klog.v2.internal.buffer get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2.internal.buffer }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := _root_.Perennial.sync.Pool) buffers _ as Hbuffers
  wp_apply (_root_.Perennial.k8s_io.klog.v2.internal.severity.wp_initialize'_lb _ Hinit.2.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd4⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.time _root_.Perennial.time.initialize'
      EtcdGrove.ExternalInit.time _root_.Perennial.time.wp_initialize' _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.sync _root_.Perennial.sync.initialize'
      EtcdGrove.ExternalInit.sync _root_.Perennial.sync.wp_initialize' _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.bytes _root_.Perennial.bytes.initialize'
      EtcdGrove.ExternalInit.bytes _root_.Perennial.bytes.wp_initialize' _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- translated initializer of buffers))
  repeat (first | (rw [recv_eq_func_mk BAnon BAnon]; wp_auto) | (wp_func_lits; wp_auto) | wp_auto)
  imod sync.init_Pool _ _ iprop(True) k8s_io.apiserver.pkg.storage.etcd3.klogPooled ⊤ ?_ $$ [Hbuffers] with #Hpool
  rotate_left
  · iframe Hbuffers
    iapply sync.newSpec_of_true
    iright
    wp_start
    try wp_auto
    wp_alloc b as Hb
    try wp_auto
    iStructNamed Hb
    iapply HΦ
    unfold k8s_io.apiserver.pkg.storage.etcd3.klogPooled k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn
    iexists b, []
    isplitr
    · ipureintro; rfl
    isplitl [Buffer]
    · iapply bytes.ownBuffer_new; iexact Buffer
    · iexists _; iexact Tmp
  iframe Hown
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal _
  is_pkg_init_finish
  try imodintro
  unfold k8s_io.apiserver.pkg.storage.etcd3.klogBufferInit
  · iexists _; iframe #; ipureintro; simp [func.nil]
  rfl

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.k8s_io.klog.v2.internal.buffer get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2.internal.buffer }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end k8s_io.klog.v2.internal.buffer

end init

end Perennial

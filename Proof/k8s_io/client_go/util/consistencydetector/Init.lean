/-
Package initialization of `k8s_io.client_go.util.consistencydetector`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. Its initializer initializes its imports and runs its trusted `init`
(`data_consistency_detector.go`: `KUBE_WATCHLIST_INCONSISTENCY_DETECTOR` parsed into
`dataConsistencyDetectionForWatchListEnabled`), whose model is an `opaque` body, `init.«0».impl`
(`TrustedCode/k8s_io/client_go/util/consistencydetector.lean`), which the trust-boundary axiom
`init_0_implOk` says returns (etcd-grove#94, 2026-12-15; until then names-only, the trust-boundary axiom
`initFuncsOk`). It has no initialized variable.
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.cacher.Base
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

section opaqueInits
namespace k8s_io.client_go.util.consistencydetector
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The trust boundary: `k8s_io.client_go.util.consistencydetector`'s `init` (`init.«0»`) returns.** Its body is the
`opaque` `init.«0».impl` (`TrustedCode/k8s_io/client_go/util/consistencydetector.lean`: `data_consistency_detector.go`'s, an environment variable parsed into a skipped variable, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«0»_unfold`).
Go runs it at program start, and Kubernetes starts, so it returns without panicking: `os.Getenv` and
`strconv.ParseBool` (its error discarded) cannot panic, and it writes only
`dataConsistencyDetectionForWatchListEnabled`, goose-skipped (no Lean name, so no verified code reads it). The axiom mentions no table entry, so no instance can refute it by binding `init.«0»` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `init_0_implOk_witness` is its model. -/
axiom init_0_implOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val init.«0».impl) (Val #())) {{ RET #(); True }}

/-- **`init_0_implOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `init.«0».impl`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem init_0_implOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

end k8s_io.client_go.util.consistencydetector
end opaqueInits

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.k8s_io.client_go.util.consistencydetector.Assumptions]

namespace k8s_io.client_go.util.consistencydetector

theorem wp_initialize'_lb (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.k8s_io.client_go.util.consistencydetector get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.k8s_io.client_go.util.consistencydetector }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  -- the trusted init.«0»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_0_implOk`
  wp_func_call
  wp_apply init_0_implOk
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.k8s_io.client_go.util.consistencydetector get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.k8s_io.client_go.util.consistencydetector }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end k8s_io.client_go.util.consistencydetector

end init

end Perennial

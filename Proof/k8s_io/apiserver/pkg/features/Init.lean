/-
Package initialization of `k8s_io.apiserver.pkg.features`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact (`featuresInit`, `storage/etcd3/Base.lean`): `DefaultFeatureGate` holds a gate with
the specs of `k8sfeature.featureGateOk` (`util/feature/Gate.lean`: `Enabled` of the queried
features, `Set` of one to its `k8sSetValue`). Its initializer initializes its import (`util/feature`, whose
fact gives the gate, a `*featureGate`) and runs its trusted `init` (`kube_features.go:347-350`,
`DefaultMutableFeatureGate.AddVersioned(...)` and `zpagesfeatures.AddFeatureGates(...)` under
`runtime.Must`), whose model is the `opaque` body `init.«0».impl` (`TrustedCode/k8s_io/apiserver/pkg/features.lean`)
and whose trust-boundary axiom `init_0_implOk` says it registers the package's features with that gate
(etcd-grove#94 dyn, 2026-12-15; until then the axiom `init_0_ok`, about the table entry `@! init.«0»` and
a gate of any dynamic type).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base
public import Proof.k8s_io.apiserver.pkg.util.feature.Init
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
namespace k8s_io.apiserver.pkg.features
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

end k8s_io.apiserver.pkg.features
end opaqueInits

section opaqueInitsCustom
namespace k8s_io.apiserver.pkg.features
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The trust boundary: `k8s_io.apiserver.pkg.features`' `init` (`init.«0»`, `kube_features.go:347-350`)
registers the package's features (and component-base's zpages features) with the default gate.** Its body
is the `opaque` `init.«0».impl` (`TrustedCode/k8s_io/apiserver/pkg/features.lean`), to which the package's
`Assumptions` pin the function table (`init.«0»_unfold`). Given the `*featureGate` `g`
`DefaultMutableFeatureGate` holds (`featuregate.NewFeatureGate()` returns a `*featureGate`,
`feature_gate.go:352-355`; `util/feature`'s fact), it returns (`AddVersioned` of the registered table
succeeds: Go runs it at every start, under `runtime.Must`), and the gate then has the specs of
`featureGateOk` (`util/feature/Gate.lean`). It takes the package's `Assumptions`, whose
`featureGate.TypeAssumptions` pin `(*featureGate).Enabled` and `Set` to their `opaque` bodies
(`TrustedCode/k8s_io/component_base/featuregate.lean`), the methods `featureGateOk` names. (Until
etcd-grove#94 dyn, 2026-12-15, `init_0_ok`: about the table entry `@! init.«0»` and a gate `g` of any
dynamic type, whose `Enabled`/`Set` no class constrained.) No model: `featureGateOk`'s answers are over the
opaque `featureOffRaw`/`featureOnRaw`. -/
axiom init_0_implOk [_root_.Perennial.k8s_io.apiserver.pkg.features.Assumptions] : ∀ g : GoInterfaceOk,
    {{ (⌜g.ty = go.GoType.PointerType k8s_io.component_base.featuregate.featureGate.ty⌝ ∗
        globalAddr k8s_io.apiserver.pkg.util.feature.DefaultMutableFeatureGate ↦□ GoInterface.ok g : IProp GF) }}
      (App (Val init.«0».impl) (Val #()))
    {{ RET #(); EtcdGrove.k8sfeature.featureGateOk g }}

end k8s_io.apiserver.pkg.features
end opaqueInitsCustom

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.k8s_io.apiserver.pkg.features.Assumptions]

namespace k8s_io.apiserver.pkg.features

theorem wp_initialize'_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.k8s_io.apiserver.pkg.features get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.features }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply (_root_.Perennial.k8s_io.apiserver.pkg.util.feature.wp_initialize'_lb _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- the trusted init.«0»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_0_implOk`
  ihave #Hfi : (_root_.Perennial.k8s_io.apiserver.pkg.storage.etcd3.featureInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hd1
  icases Hfi with ⟨%g0, %hg0, #Hmg, #Hdg⟩
  wp_func_call
  wp_apply (init_0_implOk g0) $$ [] as #Hgate
  · iframe #; ipureintro; exact hg0
  iframe Hown
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal _
  is_pkg_init_finish
  imodintro
  iexists _
  iframe #

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.k8s_io.apiserver.pkg.features get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.features }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end k8s_io.apiserver.pkg.features

end init

end Perennial

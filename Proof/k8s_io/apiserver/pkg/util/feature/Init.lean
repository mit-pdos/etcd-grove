/-
Package initialization of `k8s_io.apiserver.pkg.util.feature`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact (`featureInit`, `storage/etcd3/Base.lean`): `DefaultMutableFeatureGate` and
`DefaultFeatureGate` hold the same feature gate. Its initializer allocates `DefaultFeatureGate`,
initializes its import (`component-base/featuregate`, names-only), runs `DefaultMutableFeatureGate`'s
untranslated initializer (`feature_gate.go`), which the trust-boundary axiom
`DefaultMutableFeatureGate_init` (`featuregate.NewFeatureGate()`: a gate) states, and
`DefaultFeatureGate`'s translated one (`DefaultFeatureGate = DefaultMutableFeatureGate`, a conversion
between interface types, which keeps the gate). (Sweep repairs 1, B5, 2026-11-08: until then
`DefaultFeatureGate_init` gave a gate whose `Enabled` answered any `bool` for any feature, false of an
unregistered one, and `DefaultMutableFeatureGate` was `opaqueInitsOk`'s, unlinked; the gate's specs
are now `features`' registration's, `features.init_0_ok`. Until 2026-11-23, #36, `DefaultFeatureGate`'s
initializer was untranslated, the trust-boundary axiom `DefaultFeatureGate_init`.)
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base
public import Proof.k8s_io.component_base.featuregate.Init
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
namespace k8s_io.apiserver.pkg.util.feature
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `DefaultMutableFeatureGate = featuregate.NewFeatureGate()` (`feature_gate.go`): a feature gate, a `*featureGate` (`NewFeatureGate` returns one, `feature_gate.go:352-355`; the dynamic type pinned since etcd-grove#94 dyn, 2026-12-15), no Kubernetes feature registered yet (`features`' `init` registers them, `features.init_0_implOk`). -/
axiom DefaultMutableFeatureGate_init [go.Semantics] :
    {{ (True : IProp GF) }} (App (Val DefaultMutableFeatureGate.init) (Val #()))
    {{ RET #(); ∃ g : GoInterfaceOk, ⌜g.ty = go.GoType.PointerType k8s_io.component_base.featuregate.featureGate.ty⌝ ∗ globalAddr DefaultMutableFeatureGate ↦ GoInterface.ok g }}

/-- **`DefaultMutableFeatureGate_init` has a model.** The same triple, of a witness body in place of the `opaque`
`DefaultMutableFeatureGate.init`, holds in every instance: interpreting the opaque as the witness turns the axiom
into this theorem (etcd-grove#94). The witness allocates the variable and stores a non-nil interface value, a `*featureGate` as `featuregate.NewFeatureGate()` returns (here a nil one: the post says only that the interface is not nil and its dynamic type). It allocates the cell at the interface type `error`: the variable's own type `featuregate.MutableVersionedFeatureGate` is axiomatized (goose's gap G1), with no typed-value instance, and an interface cell is the same whatever its method set. -/
theorem DefaultMutableFeatureGate_init_witness [go.Semantics] :
    {{ (True : IProp GF) }} (App (Val (λ: <>,
      go.GlobalAlloc DefaultMutableFeatureGate go.error #() ;;
      GlobalVarAddr DefaultMutableFeatureGate #() <-[go.error] #(interface.mkOk (go.GoType.PointerType
          k8s_io.component_base.featuregate.featureGate.ty) #(null : Loc)) : val)) (Val #()))
    {{ RET #(); ∃ g : GoInterfaceOk, ⌜g.ty = go.GoType.PointerType k8s_io.component_base.featuregate.featureGate.ty⌝ ∗ globalAddr DefaultMutableFeatureGate ↦ GoInterface.ok g }} := by
  wp_start
  wp_apply wp_GlobalAlloc (V := GoInterface) DefaultMutableFeatureGate go.error as HG
  iapply HΦ
  iexists _
  iframe HG
  ipureintro; rfl

end k8s_io.apiserver.pkg.util.feature
end opaqueInits

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.k8s_io.apiserver.pkg.util.feature.Assumptions]

namespace k8s_io.apiserver.pkg.util.feature

theorem wp_initialize'_lb [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.k8s_io.apiserver.pkg.util.feature get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.util.feature }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  wp_apply wp_GlobalAlloc (V := GoInterface) DefaultFeatureGate _ as HDefaultFeatureGate
  wp_apply (_root_.Perennial.k8s_io.component_base.featuregate.wp_initialize'_lb _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  wp_apply DefaultMutableFeatureGate_init as ⟨%gDefaultMutableFeatureGate, %hgDefaultMutableFeatureGate, HDefaultMutableFeatureGate⟩
  -- translated initializer of DefaultFeatureGate))
  try wp_auto
  -- translated initializer of DefaultMutableFeatureGate))
  ipersist HDefaultMutableFeatureGate
  ipersist HDefaultFeatureGate
  iframe Hown
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal _
  is_pkg_init_finish
  imodintro
  iexists gDefaultMutableFeatureGate
  iframe #
  try (ipureintro; exact hgDefaultMutableFeatureGate)

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.k8s_io.apiserver.pkg.util.feature get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.util.feature }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end k8s_io.apiserver.pkg.util.feature

end init

end Perennial

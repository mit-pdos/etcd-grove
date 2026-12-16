/-
Package initialization of `k8s_io.apiserver.pkg.storage.feature`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`checkerInit`, `storage/etcd3/Base.lean`): `CheckClient` on
`DefaultFeatureSupportChecker`'s checker returns, stated as the call's own WP, the variable's load
included. Its initializer initializes its imports and runs its variables' untranslated initializers
(`feature_support_checker.go`); the trust-boundary axiom `DefaultFeatureSupportChecker_init` states the
one the fact reads (`newDefaultFeatureSupportChecker()`: a `*defaultFeatureSupportChecker`), and the
fact is `storagefeature.checkerInit_of_pin` of it, over the axiom on the method's opaque body
(`storagefeature.defaultFeatureSupportChecker.CheckClient.implOk`, `ImplOk.lean`; etcd-grove#94 N9b,
2026-12-15: until then the init axiom's post was the fact itself, a WP of the interface's table entry);
`opaqueInitsOk` the others.
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base
public import Perennial.Proof.context.Link
public import Proof.go_etcd_io.etcd.client.v3.Init
public import Proof.k8s_io.apiserver.pkg.storage.Init
public import Proof.k8s_io.apiserver.pkg.storage.feature.ImplOkWitness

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
namespace k8s_io.apiserver.pkg.storage.feature
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `DefaultFeatureSupportChecker = newDefaultFeatureSupportChecker()` (`feature_support_checker.go:42`, `:77`): a `*defaultFeatureSupportChecker` (etcd-grove#94 N9b: the dynamic type pinned, so that the fact `checkerInit` is about the method's opaque body, `checkerInit_of_pin`; until then the post was `checkerInit` itself) (the variable never changes after). -/
axiom DefaultFeatureSupportChecker_init :
    {{ (True : IProp GF) }} (App (Val DefaultFeatureSupportChecker.init) (Val #()))
    {{ RET #(); ∃ p : Loc, globalAddr DefaultFeatureSupportChecker ↦ (interface.mkOk (go.GoType.PointerType defaultFeatureSupportChecker.ty) #p : GoInterface) }}

/-- **`DefaultFeatureSupportChecker_init` has a model.** The same triple, of a witness body in place of the `opaque`
`DefaultFeatureSupportChecker.init`, holds in every instance: interpreting the opaque as the witness turns the axiom
into this theorem (etcd-grove#94). The witness allocates the variable and stores a `*defaultFeatureSupportChecker`, as `newDefaultFeatureSupportChecker()` returns (here a nil one: the post says only the dynamic type). It allocates the cell at the interface type `error`, as `DefaultMutableFeatureGate_init_witness` does: an interface cell is the same whatever its method set. -/
theorem DefaultFeatureSupportChecker_init_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>,
      go.GlobalAlloc DefaultFeatureSupportChecker go.error #() ;;
      GlobalVarAddr DefaultFeatureSupportChecker #() <-[go.error] #(interface.mkOk (go.GoType.PointerType
          defaultFeatureSupportChecker.ty) #(null : Loc)) : val)) (Val #()))
    {{ RET #(); ∃ p : Loc, globalAddr DefaultFeatureSupportChecker ↦ (interface.mkOk (go.GoType.PointerType defaultFeatureSupportChecker.ty) #p : GoInterface) }} := by
  wp_start
  wp_apply wp_GlobalAlloc (V := GoInterface) DefaultFeatureSupportChecker go.error as HG
  iapply HΦ
  iexists _
  iexact HG

end k8s_io.apiserver.pkg.storage.feature
end opaqueInits

end Perennial

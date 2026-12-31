/-
Package initialization of `k8s_io.client_go.features`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer initializes its imports, runs the untranslated
initializers of its variables (`X.init`, axioms of the translation), which the trust-boundary axiom
`opaqueInitsOk` says run without panicking, and its trusted `init` (`features.go`: the env-var gates over
the feature table, stored in `featureGates`), whose model is an `opaque` body, `init.«0».impl`
(`TrustedCode/k8s_io/client_go/features.lean`), which the trust-boundary axiom `init_0_implOk` says
returns (etcd-grove#94, 2026-12-15; until then names-only, the trust-boundary axiom `initFuncsOk`).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.cacher.Base
public import Perennial.Proof.context.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.sync.atomic.Link
public import Proof.k8s_io.apimachinery.pkg.util.naming.Init
public import Proof.k8s_io.apimachinery.pkg.util.runtime.Init
public import Proof.k8s_io.apimachinery.pkg.util.version.Init
public import Proof.k8s_io.klog.v2.Init
public import Proof.os.Init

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
namespace k8s_io.client_go.features
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The trust boundary: `k8s_io.client_go.features`'s untranslated variable initializers run.**
Goose translates them names-only, so each `X.init` is an axiom of the translation; Go
runs them at program start, and etcd starts, so each returns without panicking.
Satisfiable whatever the semantics (the `X.init`s are uninterpreted constants). -/
axiom opaqueInitsOk :
    ∀ v ∈ ([internalPackages.init,
        featureGates.init,
        defaultVersionedKubernetesFeatureGates.init] : List val),
    {{ (True : IProp GF) }} (App (Val v) (Val #())) {{ RET #(); True }}

/-- **The trust boundary: `k8s_io.client_go.features`'s `init` (`init.«0»`) returns.** Its body is the
`opaque` `init.«0».impl` (`TrustedCode/k8s_io/client_go/features.lean`: `features.go`'s, the env-var gates over the feature table stored in `featureGates`, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«0»_unfold`).
Go runs it at program start, and Kubernetes starts, so it returns without panicking: it copies the
feature table (map loops, no index), names its call site (`naming.GetNameFromCallsite`, `runtime.Callers`),
and makes the first `Store` into `featureGates`' fresh `atomic.Value` (a non-nil `*featureGatesWrapper`, so
neither of `Store`'s panics). What it writes is reachable only from the names-only `featureGates`, of which
no proof owns anything (what `FeatureGates()` answers is the premise `features.gateIs`). The axiom mentions no table entry, so no instance can refute it by binding `init.«0»` to another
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

end k8s_io.client_go.features
end opaqueInits

end Perennial

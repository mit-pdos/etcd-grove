/-
Package initialization of `k8s_io.apimachinery.pkg.apis.«meta».v1`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer allocates
`schemeBuilder` (no initializer: nil) and `localSchemeBuilder`, initializes its imports, runs
`localSchemeBuilder`'s translated initializer (`&schemeBuilder`), its trusted `init.0`
(`register.go`: types registered into `scheme` through `reflect`), whose model is an `opaque` body,
`init.«0».impl` (`TrustedCode/k8s_io/apimachinery/pkg/apis/meta/v1.lean`), which the trust-boundary
axiom `init_0_implOk` says returns (etcd-grove#94, 2026-12-15; until then names-only, the
trust-boundary axiom `initFuncsOk`), and its translated `init.1` (`zz_generated.conversion.go`;
prove-metav1, 2026-11-27, until then `initFuncsOk`), which appends `RegisterConversions` to
`schemeBuilder` (`runtime.SchemeBuilder.Register.wp_proof`). (`ParameterCodec`, until then
`opaqueInitsOk`, is skipped: its goose config.)
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base
public import Perennial.Proof.time.Link
public import Proof.k8s_io.apimachinery.pkg.runtime.Init
public import Proof.k8s_io.apimachinery.pkg.runtime.schema.Init
public import Proof.k8s_io.apimachinery.pkg.types.Init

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
namespace k8s_io.apimachinery.pkg.apis.«meta».v1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The trust boundary: `k8s_io.apimachinery.pkg.apis.«meta».v1`'s `init` (`init.«0»`) returns.** Its body is the
`opaque` `init.«0».impl` (`TrustedCode/k8s_io/apimachinery/pkg/apis/meta/v1.lean`: `register.go`'s, types registered into `scheme`, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«0»_unfold`).
Go runs it at program start, and Kubernetes starts, so it returns without panicking: it registers fixed
types and conversion functions into the fresh `scheme` (skipped: no Lean name, so no verified code reads
it), the same registrations at every start. The axiom mentions no table entry, so no instance can refute it by binding `init.«0»` to another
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

end k8s_io.apimachinery.pkg.apis.«meta».v1
end opaqueInits

end Perennial

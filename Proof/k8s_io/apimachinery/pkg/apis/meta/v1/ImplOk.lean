/-
**`k8s.io/apimachinery/pkg/apis/meta/v1`'s names-only functions and methods over `opaque` bodies**
(etcd-grove#94 N9b, 2026-12-15; coordinator-E's batch plan 7742304004). Each function the proofs call but
goose does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/k8s_io/apimachinery/pkg/apis/meta/v1.toml`): its body is an `opaque X.impl` (`TrustedCode/k8s_io/apimachinery/pkg/apis/meta/v1.lean`), the same
in every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`/`MethodUnfold`).
`X.implSpec impl` is `X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is
`X.implSpec X.impl`, and `X.wp_proof : X.spec` is a theorem from it. Witnesses: `ImplOkWitness.lean`
where one exists (`notes/axiom-review/pinN9b-k8s.md`).
-/
module

public import Spec.k8s_io.apimachinery.pkg.apis.meta.v1.LabelSelectorAsSelector

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace labels

open Iris Iris.BI

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `LabelSelectorAsSelector.spec` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev LabelSelectorAsSelector.implSpec (impl : val) : Prop :=
  ∀ (ls : Loc) (S : Option SelV),
  {{ lsOwn (GF := GF) ls S }}
    (App (Val impl) (Val #ls))
  {{ (sel : k8s_io.apimachinery.pkg.labels.Selector) (err : GoInterface), RET (PairV #sel #err);
      ⌜err ≠ interface.nil ∧ ¬ selValid S⌝ ∨ (⌜err = interface.nil ∧ selValid S⌝ ∗ selOk sel S) }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The trust boundary of `LabelSelectorAsSelector` (until etcd-grove#94 N9b the axiom `LabelSelectorAsSelector.wp_proof`, over the table entry);
it takes labels' `Assumptions`, which pin the methods `selOk` claims of the selector, of its two possible dynamic types
(`nothingSelector.Empty`/`Matches` translated, `internalSelector.Empty` translated, `internalSelector.Matches` trusted:
etcd-grove#94 dyn, 2026-12-15); see its spec (`Spec/k8s_io/apimachinery/pkg/apis/meta/v1/LabelSelectorAsSelector.lean`) and its proof file. -/
axiom LabelSelectorAsSelector.implOk [_root_.Perennial.k8s_io.apimachinery.pkg.apis.«meta».v1.Assumptions]
    [_root_.Perennial.k8s_io.apimachinery.pkg.labels.Assumptions] : LabelSelectorAsSelector.implSpec (GF := GF) (hG := hG) k8s_io.apimachinery.pkg.apis.«meta».v1.LabelSelectorAsSelector.impl

end axioms

end labels
end EtcdGrove
end Perennial

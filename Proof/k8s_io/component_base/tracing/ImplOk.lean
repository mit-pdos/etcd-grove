/-
**component-base tracing's names-only functions and methods over `opaque` bodies** (etcd-grove#94 N9a,
2026-12-15; coordinator-E 7742304004, 7742572960). `Start`, `(*Span).AddEvent` and `(*Span).End`, whose axioms
named the table entries, are goose `trusted` (`Code/k8s_io/component_base/tracing.toml`): each body an
`opaque X.impl` (`TrustedCode/k8s_io/component_base/tracing.lean`), to which the package's `Assumptions` pin the
entry (`FuncUnfold`, `MethodUnfold (ptr Span)`). `X.implSpec impl` is `X.spec` with `impl` in place of the entry,
the axiom `X.implOk` is `X.implSpec X.impl`, and `X.wp_proof` (the files `<X>.lean`) is a theorem from it.
Witnesses: `ImplOkWitness.lean` (all three). `Start`'s post leaves the returned context's dynamic type free (its
`dyn` rows: the dyn batch's, not this one's).
-/
module

public import Spec.k8s_io.component_base.tracing.Start
public import Spec.k8s_io.component_base.tracing.Span__AddEvent
public import Spec.k8s_io.component_base.tracing.Span__End

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.component_base.tracing.Assumptions]

/-- `tracing.Start.spec` of the body `impl` in place of the table entry. -/
abbrev tracing.Start.implSpec (impl : val) : Prop :=
  ∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (name : GoString) (attrs : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.component_base.tracing ∗ ctxOk ci cd ∗
      ctxErrClient ci cd ∗ k8sctx.k8sCtxOk ci }}
    (App (App (App (Val impl) (Val #(GoInterface.ok ci)))
      (Val #name)) (Val #attrs))
  {{ (ci' : GoInterfaceOk) (sp : Loc), RET (PairV #(GoInterface.ok ci') #sp);
      ⌜sp ≠ null⌝ ∗ ctxOk ci' cd ∗ ctxErrClient ci' cd ∗ k8sctx.k8sCtxOk ci' ∗
      □ (ctxNeverDone (GoInterface.ok ci) -∗ ctxNeverDone (GoInterface.ok ci')) }}

/-- `tracing.Span.AddEvent.spec` of the body `impl` in place of the table entry. -/
abbrev tracing.Span.AddEvent.implSpec (impl : val) : Prop :=
  ∀ (sp : Loc) (name : GoString) (attrs : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.component_base.tracing ∗ ⌜sp ≠ null⌝ }}
    (App (App (App (Val impl) (Val #sp)) (Val #name)) (Val #attrs))
  {{ RET #(); True }}

/-- `tracing.Span.End.spec` of the body `impl` in place of the table entry. -/
abbrev tracing.Span.End.implSpec (impl : val) : Prop :=
  ∀ (sp : Loc) (d : time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.component_base.tracing ∗ ⌜sp ≠ null⌝ }}
    (App (App (Val impl) (Val #sp)) (Val #d))
  {{ RET #(); True }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.component_base.tracing.Assumptions]

include sem in
/-- The trust boundary of `tracing.Start` (until etcd-grove#94 N9a the axiom `tracing.Start.wp_proof`, over the
table entry); see its spec (`Spec/k8s_io/component_base/tracing/Start.lean`). -/
axiom tracing.Start.implOk [_root_.Perennial.k8s_io.component_base.tracing.Assumptions] [_root_.Perennial.context.Assumptions] :
  tracing.Start.implSpec (GF := GF) (hG := hG) k8s_io.component_base.tracing.Start.impl

include sem in
/-- The trust boundary of `(*Span).AddEvent` (until etcd-grove#94 N9a the axiom `tracing.Span.AddEvent.wp_proof`);
see its spec (`Spec/k8s_io/component_base/tracing/Span__AddEvent.lean`). -/
axiom tracing.Span.AddEvent.implOk [_root_.Perennial.k8s_io.component_base.tracing.Assumptions] :
  tracing.Span.AddEvent.implSpec (GF := GF) (hG := hG) k8s_io.component_base.tracing.Span.AddEvent.impl

include sem in
/-- The trust boundary of `(*Span).End` (until etcd-grove#94 N9a the axiom `tracing.Span.End.wp_proof`);
see its spec (`Spec/k8s_io/component_base/tracing/Span__End.lean`). -/
axiom tracing.Span.End.implOk [_root_.Perennial.k8s_io.component_base.tracing.Assumptions] :
  tracing.Span.End.implSpec (GF := GF) (hG := hG) k8s_io.component_base.tracing.Span.End.impl

end axioms

end EtcdGrove
end Perennial

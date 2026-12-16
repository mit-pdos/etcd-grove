/-
**`k8s.io/apimachinery/pkg/util/runtime`'s names-only functions and methods over `opaque` bodies**
(etcd-grove#94 N9b, 2026-12-15; coordinator-E's batch plan 7742304004). Each function the proofs call but
goose does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/k8s_io/apimachinery/pkg/util/runtime.toml`): its body is an `opaque X.impl` (`TrustedCode/k8s_io/apimachinery/pkg/util/runtime.lean`), the same
in every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`/`MethodUnfold`).
`X.implSpec impl` is `X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is
`X.implSpec X.impl`, and `X.wp_proof : X.spec` is a theorem from it. Witnesses: `ImplOkWitness.lean`
where one exists (`notes/axiom-review/pinN9b-k8s.md`).
-/
module

public import Spec.k8s_io.apimachinery.pkg.util.runtime.HandleCrashWithLogger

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

/-- `utilruntime.HandleCrashWithLogger.spec` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev utilruntime.HandleCrashWithLogger.implSpec (impl : val) : Prop :=
  ∀ (l : github_com.go_logr.logr.Logger) (hs : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.runtime }}
    (App (App (Val impl) (Val #l)) (Val #hs))
  {{ RET #(); True }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

include sem in
/-- The trust boundary of `utilruntime.HandleCrashWithLogger` (until etcd-grove#94 N9b the axiom `utilruntime.HandleCrashWithLogger.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/apimachinery/pkg/util/runtime/HandleCrashWithLogger.lean`) and its proof file. -/
axiom utilruntime.HandleCrashWithLogger.implOk [_root_.Perennial.k8s_io.apimachinery.pkg.util.runtime.Assumptions] : utilruntime.HandleCrashWithLogger.implSpec (GF := GF) (hG := hG) k8s_io.apimachinery.pkg.util.runtime.HandleCrashWithLogger.impl

end axioms

end EtcdGrove
end Perennial

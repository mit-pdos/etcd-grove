/-
**`k8s.io/apiserver/pkg/audit`'s names-only functions and methods over `opaque` bodies**
(etcd-grove#94 N9b, 2026-12-15; coordinator-E's batch plan 7742304004). Each function the proofs call but
goose does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/k8s_io/apiserver/pkg/audit.toml`): its body is an `opaque X.impl` (`TrustedCode/k8s_io/apiserver/pkg/audit.lean`), the same
in every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`/`MethodUnfold`).
`X.implSpec impl` is `X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is
`X.implSpec X.impl`, and `X.wp_proof : X.spec` is a theorem from it. Witnesses: `ImplOkWitness.lean`
where one exists (`notes/axiom-review/pinN9b-k8s.md`).
-/
module

public import Spec.k8s_io.apiserver.pkg.audit.GetAuditIDTruncated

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

/-- `audit.GetAuditIDTruncated.spec` of the body `impl` in place of the table entry (etcd-grove#94 N9b). -/
abbrev audit.GetAuditIDTruncated.implSpec (impl : val) : Prop :=
  ∀ (ctx : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.audit ∗
      context.valueAt ctx audit.auditKeyAny (fun _ => True) }}
    (App (Val impl) (Val #(GoInterface.ok ctx)))
  {{ (s : GoString), RET #s; True }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

include sem in
/-- The trust boundary of `audit.GetAuditIDTruncated` (until etcd-grove#94 N9b the axiom `audit.GetAuditIDTruncated.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/apiserver/pkg/audit/GetAuditIDTruncated.lean`) and its proof file. -/
axiom audit.GetAuditIDTruncated.implOk [_root_.Perennial.k8s_io.apiserver.pkg.audit.Assumptions] : audit.GetAuditIDTruncated.implSpec (GF := GF) (hG := hG) k8s_io.apiserver.pkg.audit.GetAuditIDTruncated.impl

end axioms

end EtcdGrove
end Perennial

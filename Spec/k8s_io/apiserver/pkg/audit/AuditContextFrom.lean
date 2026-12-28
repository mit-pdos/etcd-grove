/-
`audit.AuditContextFrom(ctx)` (`k8s.io/apiserver` `pkg/audit/context.go:374`) of a context with no audit context
(`audit.auditOff`): nil. Lean-first (no Rocq counterpart).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base
public import Proof.k8s_io.apiserver.pkg.audit.CtxKeys

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev audit.AuditContextFrom.spec : Prop :=
  ∀ (ctx : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.audit ∗ audit.auditOff ctx }}
    (App (Val (@! k8s_io.apiserver.pkg.audit.AuditContextFrom)) (Val #(GoInterface.ok ctx)))
  {{ RET #null; True }}

end spec

end EtcdGrove
end Perennial

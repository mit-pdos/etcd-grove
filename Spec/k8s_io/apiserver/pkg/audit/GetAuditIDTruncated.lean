/-
`audit.GetAuditIDTruncated(ctx)` (`k8s.io/apiserver` `pkg/audit/context.go:407`) of a context with no audit context
(`audit.auditOff`): the empty string. With one it reads the `*AuditContext`'s audit ID, which this spec does not cover: the
stores verified here run without auditing. Lean-first (no Rocq counterpart).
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
abbrev audit.GetAuditIDTruncated.spec : Prop :=
  ∀ (ctx : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.audit ∗ audit.auditOff ctx }}
    (App (Val (@! k8s_io.apiserver.pkg.audit.GetAuditIDTruncated)) (Val #(GoInterface.ok ctx)))
  {{ RET #(go!""); True }}

end spec

end EtcdGrove
end Perennial

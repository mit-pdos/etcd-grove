/-
**`resolver.Close()`** (`resolver.go`; #102 item 7, 2026-12-22): once it returns, the resolver reports nothing
more, and the caller has its `ClientConn`'s resource back, at the revision last reported.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.resolver.ResDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.resolver.Assumptions]

/-- See the file header. -/
abbrev resolver.Close.spec : Prop :=
  ∀ (r : Loc) (R : Nat → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.resolver ∗ isResolver r R }}
    (App (Val (r @!! go.GoType.PointerType resolver.resolver.ty @!! go!"Close")) (Val #()))
  {{ RET #(); ∃ c : Nat, R c }}

end spec

end naming
end EtcdGrove
end Perennial

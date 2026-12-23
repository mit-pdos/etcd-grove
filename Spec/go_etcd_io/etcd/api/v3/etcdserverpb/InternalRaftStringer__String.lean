/-
`etcdserverpb.InternalRaftStringer.String()` (`api/etcdserverpb/raft_internal_stringer.go:30-73`): the raft request with its
passwords left out and its values' sizes in place of the values. Lean-first (no Rocq counterpart); as-warnof, 2026-12-23,
for the server's warnings `txn.WarnOfExpensiveRequest` and `WarnOfFailedRequest`.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `(*InternalRaftStringer).String()` of a stringer `s` (read-only) of a decoded request `p`: it returns a string. -/
abbrev InternalRaftStringer.String.spec : Prop :=
  ∀ (s p : Loc) (rq : apply.IRRModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      s ↦□ etcdserverpb.InternalRaftStringer.mk p ∗ apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq }}
    (App (Val (s @!! go.GoType.PointerType etcdserverpb.InternalRaftStringer.ty @!! go!"String")) (Val #()))
  {{ (r : GoString), RET #r; True }}

end spec

end EtcdGrove
end Perennial

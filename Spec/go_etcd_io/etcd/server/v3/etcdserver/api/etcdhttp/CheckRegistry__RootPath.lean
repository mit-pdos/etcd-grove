/-
`reg.RootPath()` (`server/etcdserver/api/etcdhttp/health.go`): the path of the registry's own endpoint.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- `reg.RootPath()` is `/` and the registry's check type (`/livez`, `/readyz`), at any fraction of the field. -/
abbrev etcdhttp.CheckRegistry.RootPath.spec : Prop :=
  ∀ (reg : Loc) (ct : GoString) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry go!"checkType" reg ↦{dq} ct }}
    (App (Val (reg @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry.ty @!! go!"RootPath")) (Val #()))
  {{ RET #(go!"/" ++ ct); structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry go!"checkType" reg ↦{dq} ct }}

end spec

end EtcdGrove
end Perennial

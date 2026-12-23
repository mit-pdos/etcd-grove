/-
`reg.Register(name, check)` (`server/etcdserver/api/etcdhttp/health.go`): the check added to the registry's map.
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

/-- `reg.Register(name, check)`, by the owner of the registry's map (`HandleHealth` registers every check before any handler runs): the map with `chk` at `name`, a former one replaced. -/
abbrev etcdhttp.CheckRegistry.Register.spec : Prop :=
  ∀ (reg mp : Loc) (m : GMap GoString GoFunc) (name : GoString) (chk : GoFunc) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry go!"checks" reg ↦{dq} mp ∗ mp ↦$ m }}
    (App (App (Val (reg @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry.ty @!! go!"Register")) (Val #name)) (Val #chk))
  {{ RET #(); structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry go!"checks" reg ↦{dq} mp ∗ mp ↦$ (<[name := chk]> m) }}

end spec

end EtcdGrove
end Perennial

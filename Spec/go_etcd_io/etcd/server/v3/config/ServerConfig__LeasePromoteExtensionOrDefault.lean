/-
`config.ServerConfig.LeasePromoteExtensionOrDefault` (the fork's `config.go` at etcd `102a12b5d8`): `D`,
`LeasePromoteExtension` if positive, else one second (lease timing S5 stage B, #90, 2026-12-06).
Lean-first; vocabulary `Proof/go_etcd_io/etcd/server/v3/config/LeaseWindow.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.config.LeaseWindow

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `c.LeasePromoteExtensionOrDefault()` at the field's value `x` (read-only): `config.leaseD x`. -/
abbrev config.ServerConfig.LeasePromoteExtensionOrDefault.spec : Prop :=
  ∀ (c : Loc) (x : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config ∗
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"LeasePromoteExtension" c ↦□ x }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.config.ServerConfig.ty
      @!! go!"LeasePromoteExtensionOrDefault")) (Val #()))
  {{ RET #(config.leaseD x); True }}

end spec

end EtcdGrove
end Perennial

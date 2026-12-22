/-
`version.Manager.DowngradeEnable` (`server/etcdserver/version/version.go`): #102 item 10, 2026-12-22. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.ManagerDefs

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

/-- **`m.DowngradeEnable(ctx, t)`** (`version.go:67`) of a version `x` that `t` points to: `DowngradeValidate`, then the server's
`DowngradeEnable`, for which the caller gives the permission `En x`, but only for a target that passes the validation: a
caller whose target no cluster version allows owes nothing. `nil` only for a target that passed. Every path is covered, at
any `CV`, `DG` and `En`. (`EtcdServer.downgradeEnable` uses it at a target that never passes: there the second call is not
reached.) -/
abbrev version.Manager.DowngradeEnable.spec : Prop :=
  ∀ (Tok : IProp GF) (ctx : GoInterfaceOk) (CV : github_com.Masterminds.semver.v3.Version → Prop) (DG : Bool → Prop)
    (En : github_com.Masterminds.semver.v3.Version → IProp GF) (Cn : IProp GF) (m : Loc) (sv : GoInterface) (t : Loc)
    (x : github_com.Masterminds.semver.v3.Version),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version ∗ version.isManager m sv ∗
      version.managerServerOk Tok ctx CV DG En Cn sv ∗ Tok ∗ t ↦□ x ∗
      (⌜(∃ cv, CV cv ∧ version.allowedFrom cv x) ∧ DG false⌝ -∗ En x) }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.version.Manager.ty @!! go!"DowngradeEnable"))
      (Val #(GoInterface.ok ctx))) (Val #t))
  {{ (err : GoInterface), RET #err; Tok ∗ applyErrIs err ∗
      ⌜err = GoInterface.nil → (∃ cv, CV cv ∧ version.allowedFrom cv x) ∧ DG false⌝ }}

end spec

end EtcdGrove
end Perennial

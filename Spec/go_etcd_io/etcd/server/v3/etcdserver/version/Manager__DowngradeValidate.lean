/-
`version.Manager.DowngradeValidate` (`server/etcdserver/version/version.go`): #102 item 10, 2026-12-22. Lean-first (no Rocq counterpart).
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

/-- **`m.DowngradeValidate(ctx, t)`** (`version.go:39`) of a version `x` that `t` points to: `nil` only if the cluster has a
version, `x` is the one it may be downgraded to (`version.allowedFrom`), and the downgrade record is not enabled; else an
error the request path reports. It proposes nothing.

Margin: which error is not stated (`ErrClusterVersionUnavailable` with no cluster version, `ErrInvalidDowngradeTargetVersion`,
`ErrDowngradeInProcess`, or the read's), nor that these three facts are enough for `nil` (the read may fail). -/
abbrev version.Manager.DowngradeValidate.spec : Prop :=
  ∀ (Tok : IProp GF) (ctx : GoInterfaceOk) (CV : github_com.Masterminds.semver.v3.Version → Prop) (DG : Bool → Prop)
    (En : github_com.Masterminds.semver.v3.Version → IProp GF) (Cn : IProp GF) (m : Loc) (sv : GoInterface) (t : Loc)
    (x : github_com.Masterminds.semver.v3.Version),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version ∗ version.isManager m sv ∗
      version.managerServerOk Tok ctx CV DG En Cn sv ∗ Tok ∗ t ↦□ x }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.version.Manager.ty @!! go!"DowngradeValidate"))
      (Val #(GoInterface.ok ctx))) (Val #t))
  {{ (err : GoInterface), RET #err; Tok ∗ applyErrIs err ∗
      ⌜err = GoInterface.nil → (∃ cv, CV cv ∧ version.allowedFrom cv x) ∧ DG false⌝ }}

end spec

end EtcdGrove
end Perennial

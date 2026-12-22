/-
`version.Manager.DowngradeCancel` (`server/etcdserver/version/version.go`): #102 item 10, 2026-12-22. Lean-first (no Rocq counterpart).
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

/-- **`m.DowngradeCancel(ctx)`** (`version.go:76`): if the downgrade record is enabled, the server's `DowngradeCancel`, for which
the caller gives the permission `Cn`, but only if a record can be enabled; else `ErrNoInflightDowngrade`. `nil` only if the
record was enabled. Every path is covered, at any `DG` and `Cn`. (`EtcdServer.downgradeCancel` uses it where no record is
enabled: there the second call is not reached.) -/
abbrev version.Manager.DowngradeCancel.spec : Prop :=
  ∀ (Tok : IProp GF) (ctx : GoInterfaceOk) (CV : github_com.Masterminds.semver.v3.Version → Prop) (DG : Bool → Prop)
    (En : github_com.Masterminds.semver.v3.Version → IProp GF) (Cn : IProp GF) (m : Loc) (sv : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version ∗ version.isManager m sv ∗
      version.managerServerOk Tok ctx CV DG En Cn sv ∗ Tok ∗
      (⌜DG true⌝ -∗ Cn) }}
    (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.version.Manager.ty @!! go!"DowngradeCancel"))
      (Val #(GoInterface.ok ctx)))
  {{ (err : GoInterface), RET #err; Tok ∗ applyErrIs err ∗ ⌜err = GoInterface.nil → DG true⌝ }}

end spec

end EtcdGrove
end Perennial

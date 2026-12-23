/-
`version.NewManager` (`server/etcdserver/version/version.go`): #102 item 10, 2026-12-22. Lean-first (no Rocq counterpart).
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

/-- **`NewManager(lg, sv)`** (`version.go:32`): a manager of the server `sv`. -/
abbrev version.NewManager.spec : Prop :=
  ∀ (lg : Loc) (sv : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.version.NewManager)) (Val #lg)) (Val #sv))
  {{ (m : Loc), RET #m; version.isManager m sv }}

end spec

end EtcdGrove
end Perennial

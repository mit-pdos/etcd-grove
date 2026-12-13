/-
`storage.passthroughQuota.Available` (`server/storage/quota.go`; #89 step 1, 2026-12-10, translated with its
body). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.Init

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- `q.Available(v)` (`func (*passthroughQuota) Available(any) bool { return true }`, `quota.go:50`):
`true`, for any receiver and argument (the quota `NewBackendQuota` returns for a negative
`--quota-backend-bytes`: quotas disabled). -/
abbrev storage.passthroughQuota.Available.spec : Prop :=
  ∀ (q : Loc) (v : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage }}
    (App (Val (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.passthroughQuota.ty
      @!! go!"Available")) (Val #v))
  {{ (b : Bool), RET #b; ⌜b = true⌝ }}

end spec

end EtcdGrove
end Perennial

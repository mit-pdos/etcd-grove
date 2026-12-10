/-
`storage.passthroughQuota.Cost` (`server/storage/quota.go`; #89 step 1, 2026-12-10, translated with its
body). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.storage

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

/-- `q.Cost(v)` (`func (*passthroughQuota) Cost(any) int { return 0 }`, `quota.go:51`): returns, for any receiver and argument. -/
abbrev storage.passthroughQuota.Cost.spec : Prop :=
  ∀ (q : Loc) (v : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage }}
    (App (Val (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.passthroughQuota.ty
      @!! go!"Cost")) (Val #v))
  {{ (c : w64), RET #c; True }}

end spec

end EtcdGrove
end Perennial

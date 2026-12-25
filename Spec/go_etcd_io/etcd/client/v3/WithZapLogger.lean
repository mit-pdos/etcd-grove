/-
`clientv3.WithZapLogger(lg)` (`client/v3/client.go`; the in-process client of `v3client.New`, real start-up P9). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvCtxClient

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `WithZapLogger(lg)`, `lg` nil or a zap logger: an option of `NewCtxClient` (`clientOptOk`; it stores `lg` as the
client's logger, and `NewCtxClient` replaces a nil one by zap's no-op logger). -/
abbrev WithZapLogger.spec : Prop :=
  ∀ (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ zapLoggerOrNil lg }}
    (App (Val (@! go_etcd_io.etcd.client.v3.WithZapLogger)) (Val #lg))
  {{ (f : GoFunc), RET #f; clientOptOk f }}

end spec

end EtcdGrove
end Perennial

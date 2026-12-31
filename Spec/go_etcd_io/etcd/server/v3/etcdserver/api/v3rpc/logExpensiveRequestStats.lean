/-
`v3rpc.logExpensiveRequestStats` (`v3rpc/interceptor.go`): one `lg.Warn` of nine fields. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Base
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- See the file header: it returns, with zap's logger. -/
abbrev v3rpc.logExpensiveRequestStats.spec : Prop :=
  ∀ (lg : Loc) (start : _root_.Perennial.time.Time) (dur : w64) (remote rty : GoString) (qc qs rc rs : w64) (content : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗ zapLoggerOk lg }}
    (App (App (App (App (App (App (App (App (App (App (Val (@! v3rpc.logExpensiveRequestStats)) (Val #lg)) (Val #start)) (Val #dur)) (Val #remote))
      (Val #rty)) (Val #qc)) (Val #qs)) (Val #rc)) (Val #rs)) (Val #content))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

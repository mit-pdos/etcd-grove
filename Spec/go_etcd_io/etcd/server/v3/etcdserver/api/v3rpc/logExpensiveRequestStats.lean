/-
`v3rpc.logExpensiveRequestStats` (`v3rpc/interceptor.go`): the last step of `logUnaryRequestStats`. Lean-first (no Rocq
counterpart); 2026-12-22.
-/
module

public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvQuota

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

/-- **`logExpensiveRequestStats(lg, start, d, remote, method, reqCount, reqSize, respCount, respSize, content)`** logs the
nine values with `lg.Warn` (a slow call, the debug level disabled) and returns: any values, a zap logger. -/
abbrev v3rpc.logExpensiveRequestStats.spec : Prop :=
  ∀ (lg : Loc) (start : time.Time) (d : w64) (remote method : GoString)
    (reqCount reqSize respCount respSize : w64) (content : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗ zapLoggerOk lg }}
    (App (App (App (App (App (App (App (App (App (App (Val (@! v3rpc.logExpensiveRequestStats))
      (Val #lg)) (Val #start)) (Val #d)) (Val #remote)) (Val #method)) (Val #reqCount)) (Val #reqSize))
      (Val #respCount)) (Val #respSize)) (Val #content))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

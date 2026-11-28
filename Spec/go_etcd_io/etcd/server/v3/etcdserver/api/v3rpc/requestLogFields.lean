/-
`v3rpc.requestLogFields(req)` (`v3rpc/interceptor.go`; etcd#21401, pr-nocrash follow-up 3). Lean-first
(no Rocq counterpart); the vocabulary is `ReqIdChain.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ReqIdChain
public import Spec.go_uber_org.zap.String

@[expose] public section

set_option linter.unusedSectionVars false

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

/-- **`requestLogFields(req)`**, of a request whose logged fields are read-only (`v3rpc.logReqOk`):
a slice of zap fields, owned with its capacity (what `append` takes). -/
abbrev v3rpc.requestLogFields.spec : Prop :=
  ∀ (req : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.logReqOk req }}
    (App (Val (@! v3rpc.requestLogFields)) (Val #req))
  {{ (sl : GoSlice), RET #sl; ∃ fs : List go_uber_org.zap.zapcore.Field,
      sl ↦* fs ∗ ownSliceCap go_uber_org.zap.zapcore.Field sl (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial

/-
`v3rpc.logUnaryResponseStats(ctx, log, duration, info, startTime, resp, fields...)`
(`v3rpc/interceptor.go`; etcd#21401, pr-nocrash follow-up 3). Lean-first (no Rocq counterpart); the
vocabulary is `ReqIdChain.lean`.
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

/-- **`logUnaryResponseStats(ctx, log, d, info, t, resp, fields...)`**: with a log function that
returns on any message and fields (`log`: a zap logger's `Warn` or `Debug`), the call's `info`
(`FullMethod`, read-only), a context whose request id `FromContext` reads (`context.reqIdOk`), the
fields' slice owned with its capacity (it appends to it), and the response's resource `Qr resp` with
the laws of what it reads of it (`v3rpc.logRespLaws`), it returns, giving `Qr resp` back. -/
abbrev v3rpc.logUnaryResponseStats.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (log : GoFunc) (d : time.Duration) (info : Loc) (t : time.Time)
    (resp : GoInterface) (fsl : GoSlice) (fs : List go_uber_org.zap.zapcore.Field) (Qr : GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      (□ ∀ (m : GoString) (sl : GoSlice) (Φ : val → IProp GF), ▷ Φ #() -∗
        WP (App (App (Val #log) (Val #m)) (Val #sl)) {{ Φ }}) ∗
      srvInfoIs info ∗ context.reqIdOk ctx ∗ v3rpc.logRespLaws Qr ∗ Qr resp ∗
      fsl ↦* fs ∗ ownSliceCap go_uber_org.zap.zapcore.Field fsl (DFrac.own 1) }}
    (App (App (App (App (App (App (App (Val (@! v3rpc.logUnaryResponseStats))
      (Val #(GoInterface.ok ctx))) (Val #log)) (Val #d)) (Val #info)) (Val #t)) (Val #resp))
      (Val #fsl))
  {{ RET #(); Qr resp }}

end spec

end EtcdGrove
end Perennial

/-
`v3rpc.newLogUnaryInterceptor` (`v3rpc/interceptor.go`; unit P3b). Lean-first (no Rocq
counterpart); the vocabulary is `Proof/google_golang_org/grpc/InvGrpc.lean` and
`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/InvQuota.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvQuota
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.UnaryChain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ReqIdChain

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`newLogUnaryInterceptor(s)`** returns an interceptor meeting the chain's contract with request
ids (`srvInterceptorOkT`, `ReqIdChain.lean`; etcd#21401, pr-nocrash follow-up 3), for requests whose
logged fields are read-only (`v3rpc.logReqOk`) and responses read by the laws `v3rpc.logRespLaws`, at
the handler-context resource `reqIdTok ρ` (the request id's token): its run holds a reader slot of
`s.lgMu` (`s.Logger()`), draws a request id (`s.RequestID()`: the server's generator, with an id
credit), stores it in a child of the context (`requestid.NewContext`) and calls the handler on the
child with the id's token; the logger a zap logger (premise fixes 6: its core's `Enabled` is `false`,
so no debug log), after the handler it logs a slow call's request fields and response
(`requestLogFields`, `logUnaryResponseStats` with `lg.Warn`) when it took longer than
`s.Cfg.WarningUnaryRequestDuration`. (2026-11-24) It is the closure of the function's code over a
variable holding `s` (`v3rpc.isLogUnaryIc`, `UnaryChain.lean`), which the members' axiom reads to
name etcd's chain. (Until the PR: `srvInterceptorOk`, a call on the same context, the logging a
trusted `logUnaryRequestStats`.) -/
abbrev v3rpc.newLogUnaryInterceptor.spec : Prop :=
  ∀ (s lg : Loc) (wd : w64) (g : Loc) (ρ : ReqNames) (Φ : w64 → List w8 → GName → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗
      srvCfgFieldAddr s go!"WarningUnaryRequestDuration" ↦□ wd ∗
      srvReqIDGenAddr s ↦□ g ∗ idGen ρ.ids g Φ ∗ idCred ρ.ids 1 }}
    (App (Val (@! v3rpc.newLogUnaryInterceptor)) (Val #s))
  {{ (ic : GoFunc), RET #ic; v3rpc.logIcOk ic s ρ ∗ v3rpc.isLogUnaryIc ic s }}

end spec

end EtcdGrove
end Perennial

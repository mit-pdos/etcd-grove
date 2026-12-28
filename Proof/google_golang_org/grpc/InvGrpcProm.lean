/-
**grpc-prometheus's server metrics** (split out of `InvGrpcServer.lean`, 2026-11-25,
`notes/phase7-endstate.md` §4): `promSrvMetrics m`, persistent: a `*ServerMetrics` `m`
as `NewServerMetrics` makes it, its fields read-only (its counters and histograms, safe from any goroutine);
defined since #102, 2026-12-28 (until then opaque). (Its options, `promSrvMetricsOpt`, are defined in
`Proof/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus/Defs.lean`.)
-/
module

public import GeneratedProof.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus
public import Proof.github_com.prometheus.client_golang.prometheus.Labels
public import Proof.github_com.prometheus.client_golang.prometheus.PkgInit
public import Perennial.Proof.ProofPrelude
public import Perennial.GooseLang.Lang
public import Proof.google_golang_org.grpc.InvGrpcBase

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- The labels of grpc-prometheus's server metrics (providers/prometheus v1.1.0, `server_metrics.go:36`);
the handled counter has `grpc_code` besides. -/
def promSrvLabels : List GoString := [go!"grpc_type", go!"grpc_service", go!"grpc_method"]

section fields
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- `&m.f` of a `*ServerMetrics` -/
abbrev promSrvRef (f : GoString) (m : Loc) : Loc :=
  structFieldRef github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics f m

end fields

section metrics
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **grpc-prometheus's server metrics `m`** (persistent; until #102, 2026-12-28, an opaque predicate): a
`*ServerMetrics` as `NewServerMetrics` makes it without context labels (`server_metrics.go:30-81`), its
fields read-only: the four counter vectors, of the labels `promSrvLabels` (the handled counter's with
`grpc_code`), the histogram vector, nil unless an option enabled it, and no context label names. With the
prometheus package's initialization, which the vectors' `WithLabelValues` take. The null `*ServerMetrics`
is not one (its fields are at no address). -/
def promSrvMetrics (m : Loc) : IProp GF :=
  iprop(∃ started handled received sent hist : Loc,
    isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
    promSrvRef go!"serverStartedCounter" m ↦□ started ∗ promSrvRef go!"serverHandledCounter" m ↦□ handled ∗
    promSrvRef go!"serverStreamMsgReceived" m ↦□ received ∗ promSrvRef go!"serverStreamMsgSent" m ↦□ sent ∗
    promSrvRef go!"serverHandledHistogram" m ↦□ hist ∗ promSrvRef go!"contextLabelNames" m ↦□ slice.nil ∗
    ⌜prometheus.vecLabels .counter started promSrvLabels ∧
      prometheus.vecLabels .counter handled (promSrvLabels ++ [go!"grpc_code"]) ∧
      prometheus.vecLabels .counter received promSrvLabels ∧ prometheus.vecLabels .counter sent promSrvLabels ∧
      (hist = null ∨ prometheus.vecLabels .histogram hist promSrvLabels)⌝)

instance promSrvMetrics_persistent (m : Loc) : Persistent (promSrvMetrics (GF := GF) m) := by
  unfold promSrvMetrics; infer_instance

end metrics

section pass
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Iris.ProofMode

/-- **The interceptor `ic` passes the call through, with its per-run resource `R`, for requests with
`Q`** (persistent; etcd-grove#94 pinE, coordinator-E's ruling (4a) 7777268758, 2026-12-16): as
`srvInterceptorOk` (`InvGrpcBase.lean`), but it always calls the handler (once, on the same context and
request) and returns its result: no early `(nil, err)` of its own, hence no claim about an error it would
make. It reads the handler's error only under what the handler's call gives of it (`srvErrOk err`, the
caller's: grpc-prometheus's reporter calls `status.FromError(err)`, `status.FromContextError(err)`, which
call methods of `err`). What grpc-prometheus's `UnaryServerInterceptor` returns
(`grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk`); `srvInterceptorPass_ok`/`_nr` give the
contracts the server's chain takes. -/
def srvInterceptorPass (ic : GoFunc) (R : IProp GF) (Q : GoInterface → IProp GF) : IProp GF :=
  iprop(□ ∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (req : GoInterface)
      (info : Loc) (h : GoFunc) (Ψ : val → IProp GF),
    R -∗ context.isContext ci cd -∗ grpcRunCtx ci -∗ srvInfoIs info -∗ srvInfoUtf8 info -∗ □ Q req -∗
    (R -∗ WP (srvHandlerCall h #(GoInterface.ok ci) #req)
        {{ v, ∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
          go_etcd_io.etcd.cache.v3.srvErrOk err ∗ R ∗ (R -∗ Ψ v) }}) -∗
    WP (srvInterceptorCall ic #(GoInterface.ok ci) #req #info h) {{ Ψ }})

instance srvInterceptorPass_persistent (ic : GoFunc) (R : IProp GF) (Q : GoInterface → IProp GF) :
    Persistent (srvInterceptorPass (GF := GF) ic R Q) := by
  unfold srvInterceptorPass; infer_instance

/-- A pass-through interceptor is transparent (its early-error continuation is never taken). -/
theorem srvInterceptorPass_ok (ic : GoFunc) (R : IProp GF) (Q : GoInterface → IProp GF) :
    srvInterceptorPass (GF := GF) ic R Q ⊢ srvInterceptorOk ic R Q := by
  unfold srvInterceptorPass srvInterceptorOk
  iintro #H !> %ci %cd %req %info %h %Ψ HR #Hctx #Hrc #Hinfo #Hu #HQ Hk
  iapply H $$ HR Hctx Hrc Hinfo Hu HQ
  icases Hk with ⟨Hk, -⟩
  iintro HR
  ispecialize Hk $$ HR
  iapply (wp_wand (Φ := fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
    go_etcd_io.etcd.cache.v3.srvErrOk err ∗ EtcdPb.respLogOk resp ∗ R ∗ (R -∗ Ψ v)))) $$ Hk
  iintro %v ⟨%resp, %err, %Hv, Hse, -, HR, HΨ⟩
  iexists resp, err
  iframe
  ipureintro; exact Hv

/-- A pass-through interceptor refuses nothing (it answers no error of its own). -/
theorem srvInterceptorPass_nr (ic : GoFunc) (R : IProp GF) (Q : GoInterface → IProp GF) :
    srvInterceptorPass (GF := GF) ic R Q ⊢ srvInterceptorNR ic R Q := by
  unfold srvInterceptorPass srvInterceptorNR
  iintro #H !> %ci %cd %req %info %h %Ψ HR #Hctx #Hrc #Hinfo #Hu #HQ Hk
  iapply H $$ HR Hctx Hrc Hinfo Hu HQ
  icases Hk with ⟨Hk, -⟩
  iintro HR
  ispecialize Hk $$ HR
  iapply (wp_wand (Φ := fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
    go_etcd_io.etcd.cache.v3.srvErrOk err ∗ EtcdPb.respLogOk resp ∗ R ∗ (R -∗ Ψ v)))) $$ Hk
  iintro %v ⟨%resp, %err, %Hv, Hse, -, HR, HΨ⟩
  iexists resp, err
  iframe
  ipureintro; exact Hv

end pass

end EtcdGrove
end Perennial

/-
**grpc-prometheus's server metrics** (split out of `InvGrpcServer.lean`, 2026-11-25,
`notes/phase7-endstate.md` §4): `promSrvMetrics m`, persistent, opaque (`□` of the opaque `promSrvMetricsRaw`): a `*ServerMetrics` `m`
made by `NewServerMetrics` (its counters and histograms, safe from any goroutine), whose
interceptors are transparent. (Its options, `promSrvMetricsOpt`, are defined in
`Proof/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus/Defs.lean`.)
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.GooseLang.Lang
public import Proof.google_golang_org.grpc.InvGrpcBase

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- `promSrvMetrics`' fact, raw (opaque; until etcd-grove#94 pinS mw, 2026-12-16, `promSrvMetrics` itself was an
`axiom` predicate, with its persistence a second axiom: an `opaque` is no claim, and the persistence is now the
definition's). -/
opaque promSrvMetricsRaw {GF : BundledGFunctors} [GooseExts] (m : Loc) : IProp GF

/-- **grpc-prometheus's server metrics `m`** (persistent; see the file header): made only by
`NewServerMetrics`' trust-boundary axiom (`grpc_prometheus.NewServerMetrics.implOk`). -/
def promSrvMetrics {GF : BundledGFunctors} [GooseExts] (m : Loc) : IProp GF := iprop(□ promSrvMetricsRaw m)

instance promSrvMetrics_persistent {GF : BundledGFunctors} [GooseExts] (m : Loc) :
    Persistent (promSrvMetrics (GF := GF) m) := by
  unfold promSrvMetrics; infer_instance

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
  iapply (wp_wand_r (Φ := fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
    srvOutOk resp err ∗ R ∗ (R -∗ Ψ v))))
  isplitl [Hk]
  · iexact Hk
  iintro %v ⟨%resp, %err, %Hv, #Hse, HR, HΨ⟩
  iexists resp, err
  iframe HR HΨ
  isplitr
  · ipureintro; exact Hv
  · iapply srvOutOk_err $$ Hse

/-- A pass-through interceptor refuses nothing (it answers no error of its own). -/
theorem srvInterceptorPass_nr (ic : GoFunc) (R : IProp GF) (Q : GoInterface → IProp GF) :
    srvInterceptorPass (GF := GF) ic R Q ⊢ srvInterceptorNR ic R Q := by
  unfold srvInterceptorPass srvInterceptorNR
  iintro #H !> %ci %cd %req %info %h %Ψ HR #Hctx #Hrc #Hinfo #Hu #HQ Hk
  iapply H $$ HR Hctx Hrc Hinfo Hu HQ
  icases Hk with ⟨Hk, -⟩
  iintro HR
  ispecialize Hk $$ HR
  iapply (wp_wand_r (Φ := fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
    srvOutOk resp err ∗ R ∗ (R -∗ Ψ v))))
  isplitl [Hk]
  · iexact Hk
  iintro %v ⟨%resp, %err, %Hv, #Hse, HR, HΨ⟩
  iexists resp, err
  iframe HR HΨ
  isplitr
  · ipureintro; exact Hv
  · iapply srvOutOk_err $$ Hse

end pass

end EtcdGrove
end Perennial

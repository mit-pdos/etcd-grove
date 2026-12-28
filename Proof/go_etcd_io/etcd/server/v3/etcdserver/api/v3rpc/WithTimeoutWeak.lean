/-
**`context.WithTimeout` over the server's contexts** (k8s 7f-4, Addendum T-j, T-k): over a stream
handler's context, whose `Err()` may return etcd's no-leader error (`v3rpc.wp_WithTimeout_srv`: what
`EtcdServer.LeaseRenew` calls, through `Tracer.Start`'s `WithValue`), and over `context.Background()`
(`v3rpc.wp_WithTimeout_background`: `EtcdServer.getPeerHashKVs`), the child's causes stated in both. From
Perennial's `context.wp_WithTimeoutX`, proved over the real code for a parent with any errors. Until
2026-12-28 one axiom, `v3rpc.wp_WithTimeout_weak`. Go: `examples/premisefix/streamctx`
`TestWithTimeoutWeak`, `TestCauseCancellable`. Lean-first.
-/
module

public import Perennial.Spec.context.WithTimeout
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- **What `WithTimeout(parent, timeout)` returns** on the server (persistent): a cancel function that may
be called any number of times, and a context `ctx'` with the deadline `d` and the names `γ'` whose errors
are context errors or etcd's no-leader error (`v3rpc.ctxChildErr`) and whose causes are context errors
(`v3rpc.ctxCauseOk`), and which answers `parent`'s values (`ctxValueFrom`). -/
def v3rpc.timeoutChild (parent ctx' : GoInterfaceOk) (γ' : context.ContextNames) (cancel : GoFunc)
    (d : time.Time) : IProp GF :=
  iprop(□ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
      WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
    v3rpc.ctxChildErr ctx'
      { Values := ∅, Deadline := some d, PDone := iprop(True), Done_gn := γ' } ∗
    context.ctxValueFrom parent ctx' ∗ v3rpc.ctxCauseOk ctx')

instance v3rpc.timeoutChild_persistent (parent ctx' : GoInterfaceOk) (γ' : context.ContextNames)
    (cancel : GoFunc) (d : time.Time) :
    Persistent (v3rpc.timeoutChild (GF := GF) parent ctx' γ' cancel d) := by
  unfold v3rpc.timeoutChild; infer_instance

/-- **`context.WithTimeout(parent, timeout)` over a context of the server** (`v3rpc.ctxCauseOk parent`),
the caller lending `levelTok v3rpc.ctxErrLvl` (returned), which the parent's `Err()` needs. A child of
etcd's done require-leader wrapper stores `ErrGRPCNoLeader`, which is why its errors are `srvErrs`. -/
theorem v3rpc.wp_WithTimeout_srv [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (parent : GoInterfaceOk) (timeout : time.Duration) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ levelTok v3rpc.ctxErrLvl ∗
        v3rpc.ctxCauseOk parent }}
      (App (App (Val (@! _root_.Perennial.context.WithTimeout)) (Val #(interface.ok parent)))
        (Val #(timeout)))
    {{ (ctx' : GoInterfaceOk) (γ' : context.ContextNames) (cancel : GoFunc) (d : time.Time),
        RET (PairV #(interface.ok ctx') #cancel);
        levelTok v3rpc.ctxErrLvl ∗ v3rpc.timeoutChild parent ctx' γ' cancel d }} := by
  iintro %Φ ⟨#Hpkg, Htok, #Hpar⟩ HΦ
  iunfold v3rpc.ctxCauseOk at Hpar
  icases Hpar with ⟨%s, #Hpar, -⟩
  ihave #Hsub := _root_.Perennial.context.CtxErrs.sub_refl (v3rpc.srvErrs (GF := GF))
  ihave #Hdp := _root_.Perennial.context.deadlineParent_isParentX _ _ _ _ _ $$ Hpar Hsub
  ihave #HC := v3rpc.srvErrs_hasCanceled $$ Hpkg
  ihave #HD := v3rpc.srvErrs_hasDeadline $$ Hpkg
  iapply _root_.Perennial.context.wp_WithTimeoutX v3rpc.srvErrs v3rpc.srvErrs
    (levelTok v3rpc.ctxErrLvl) ∅ parent _ timeout $$ [$Hpkg $Hdp $HC $HD $Htok]
  iintro !> %ctx' %c %γ' %cancel %d ⟨#Hcancel, %hs, #Hf, -, #Hc, Htok⟩
  iapply HΦ
  iframe Htok
  unfold v3rpc.timeoutChild
  isplitl []; · iexact Hcancel
  isplitl []; · iapply v3rpc.ctxChildErr_of_ctxX; iframe #
  isplitl []; · iapply _root_.Perennial.context.ctxValueFrom_deadline ctx' parent c hs $$ Hf
  iapply v3rpc.ctxCauseOk_of_ctxX $$ Hc

/-- **`context.WithTimeout(context.Background(), timeout)`**: `v3rpc.wp_WithTimeout_srv`'s child, over a
parent that is never done (nothing lent). -/
theorem v3rpc.wp_WithTimeout_background [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (timeout : time.Duration) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (App (Val (@! _root_.Perennial.context.WithTimeout))
        (Val #(interface.ok _root_.Perennial.context.backgroundCtxVal))) (Val #(timeout)))
    {{ (ctx' : GoInterfaceOk) (γ' : context.ContextNames) (cancel : GoFunc) (d : time.Time),
        RET (PairV #(interface.ok ctx') #cancel);
        v3rpc.timeoutChild _root_.Perennial.context.backgroundCtxVal ctx' γ' cancel d }} := by
  iintro %Φ #Hpkg HΦ
  ihave #Hdl := _root_.Perennial.context.deadlineSpec_background (GF := GF)
  ihave #Hnd := _root_.Perennial.context.nilDoneCtx_background (GF := GF)
  ihave #Hdp := _root_.Perennial.context.deadlineParent_nilDone v3rpc.srvErrs iprop(True)
    v3rpc.srvErrs _ $$ Hnd Hdl
  ihave #HC := v3rpc.srvErrs_hasCanceled $$ Hpkg
  ihave #HD := v3rpc.srvErrs_hasDeadline $$ Hpkg
  iapply _root_.Perennial.context.wp_WithTimeoutX v3rpc.srvErrs v3rpc.srvErrs
    iprop(True) ∅ _root_.Perennial.context.backgroundCtxVal none timeout $$ [$Hpkg $Hdp $HC $HD]
  iintro !> %ctx' %c %γ' %cancel %d ⟨#Hcancel, %hs, #Hf, -, #Hc, -⟩
  iapply HΦ
  unfold v3rpc.timeoutChild
  isplitl []; · iexact Hcancel
  isplitl []; · iapply v3rpc.ctxChildErr_of_ctxX; iframe #
  isplitl []; · iapply _root_.Perennial.context.ctxValueFrom_deadline ctx' _ c hs $$ Hf
  iapply v3rpc.ctxCauseOk_of_ctxX $$ Hc

end proofs

end EtcdGrove
end Perennial

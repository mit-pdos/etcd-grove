/-
`s.rangeOpen(ctx, r, withTotalCount)` (`v3_server.go`, the fork's `dd036f082`): `txn.Range` on the
store under `readBackend`, `ErrStopped` once `Cleanup` closed the backend. Lean-first (no Rocq
counterpart); readclose, 2026-12-09 (#84 7556515091).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.Range

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.storage.mvcc
open mvcc.api (MvccState MvccName)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.rangeOpen(ctx, r, withTotal)`**: `txn.Range(ctx, s.Logger(), s.KV(), r, withTotal)` (its
spec, `txn.Range.spec`, with the trace it returns existential: `rangeOpen` drops it) under
`readBackend`, with the server's logger (`s.lg`, its reader slot given back) and store (`s.kv`), and
a reader slot of `s.bemu` (given back); or, once `Cleanup` closed the backend, no response,
`ErrStopped`'s value, and the trace and the read's atomic update back (the read did not run). -/
abbrev EtcdServer.rangeOpen.spec : Prop :=
  ∀ (s : Loc) (lg : Loc) (kv : GoInterface) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (nd : Bool) (γ : MvccName) (r : Loc) (o : OpFull) (withTotal : Bool) (ot : Option Loc)
    (te : Bool) (Q : MvccState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvLgReader s ∗ srvKVAddr s ↦□ kv ∗ srvBemuReader s ∗
      □ mvcc.api.isMvcc kv γ ∗ mvcc.api.mvccReaders γ 1 ∗
      txn.rangeRequestIs r o ∗ mvcc.txnCtx ctx cd ∗
      traceutil.ctxTraceIs ctx ot ∗ traceutil.ownTraceOpt ot te ∗
      (if nd then mvcc.neverDone cd else iprop(True)) ∗ ⌜txn.validSortTarget o⌝ ∗
      txn.readAU γ Q }}
    (App (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"rangeOpen"))
      (Val #(GoInterface.ok ctx))) (Val #r)) (Val #withTotal))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      mvcc.api.mvccReaders γ 1 ∗ srvLgReader s ∗ srvBemuReader s ∗
      ((∃ trace : Loc, ⌜trace ≠ null⌝ ∗ (∃ te' : Bool, traceutil.ownTrace trace te') ∗
          ⌜∀ t0, ot = some t0 → te = false → trace = t0⌝ ∗
          ∃ σ : MvccState, Q σ ∗ ⌜txn.Reach σ⌝ ∗
            txn.rangeResult resp err σ.log (W64 (σ.rev : Int)) σ.crev o withTotal ∗
            txn.rangeHdr resp err ∗ txn.rangeRtIf resp err ∗
            ⌜nd = true → err = GoInterface.nil ∨ sint.Z (W64 (σ.rev : Int)) < sint.Z o.base.rev ∨
              sint.Z (mvcc.rangeRev (W64 (σ.rev : Int)) o.base.rev) < σ.crev⌝) ∨
       (⌜resp = null⌝ ∗
          globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped ↦□ err ∗
          traceutil.ownTraceOpt ot te ∗ txn.readAU γ Q)) }}

end spec

end EtcdGrove
end Perennial

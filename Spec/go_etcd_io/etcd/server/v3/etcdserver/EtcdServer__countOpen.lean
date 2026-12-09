/-
`s.countOpen(ctx, key, rangeEnd, revision)` (`v3_server.go`, the fork's `dd036f082`): `txn.Count` on
the store under `readBackend`, `ErrStopped` once `Cleanup` closed the backend. Lean-first (no Rocq
counterpart); readclose, 2026-12-09 (#84 7556515091).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.Count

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

/-- **`s.countOpen(ctx, key, rangeEnd, revision)`**: `txn.Count(ctx, s.Logger(), s.KV(), key,
rangeEnd, revision)` (its spec, `txn.Count.spec`) under `readBackend`, with the server's logger
(`s.lg`, its reader slot given back) and store (`s.kv`), and a reader slot of `s.bemu` (given back);
or, once `Cleanup` closed the backend, `0`, `ErrStopped`'s value, and the trace and the read's atomic
update back (the read did not run). -/
abbrev EtcdServer.countOpen.spec : Prop :=
  ∀ (s : Loc) (lg : Loc) (kv : GoInterface) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (γ : MvccName) (key rangeEnd : GoSlice) (k e : GoString) (revision : w64) (ot : Option Loc)
    (te : Bool) (Q : MvccState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvLgReader s ∗ srvKVAddr s ↦□ kv ∗ srvBemuReader s ∗
      □ mvcc.api.isMvcc kv γ ∗ mvcc.api.mvccReaders γ 1 ∗
      key ↦*□ k ∗ rangeEnd ↦*□ e ∗
      mvcc.txnCtx ctx cd ∗ traceutil.ctxTraceIs ctx ot ∗ traceutil.ownTraceOpt ot te ∗
      ⌜sint.Z key.len < 2 ^ 63 - 1⌝ ∗ ⌜rangeEnd = slice.nil ∨ e ≠ []⌝ ∗
      txn.readAU γ Q }}
    (App (App (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"countOpen"))
      (Val #(GoInterface.ok ctx))) (Val #key)) (Val #rangeEnd)) (Val #revision))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      mvcc.api.mvccReaders γ 1 ∗ srvLgReader s ∗ srvBemuReader s ∗
      ((∃ σ : MvccState, Q σ ∗ ⌜txn.Reach σ⌝ ∗
        ((⌜err = GoInterface.nil ∧ sint.Z revision ≤ (σ.rev : Int) ∧
            n = W64 ((rangeIn (mvcc.stateAt σ.log (sint.nat (mvcc.rangeRev (W64 (σ.rev : Int)) revision)))
              (txn.countOp k (txn.rangeEndOf rangeEnd e) revision)).length : Int)⌝) ∨
         (⌜(σ.rev : Int) < sint.Z revision ∧ n = W64 0⌝ ∗ ∃ ef : GoInterfaceOk,
            globalAddr ErrFutureRev ↦□ GoInterface.ok ef ∗ ⌜err = GoInterface.ok ef⌝) ∨
         (⌜sint.Z revision ≤ (σ.rev : Int) ∧
            sint.Z (mvcc.rangeRev (W64 (σ.rev : Int)) revision) < σ.crev ∧ n = W64 0⌝ ∗
            ∃ ec : GoInterfaceOk,
            globalAddr ErrCompacted ↦□ GoInterface.ok ec ∗ ⌜err = GoInterface.ok ec⌝))) ∨
       (⌜n = W64 0⌝ ∗
          globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped ↦□ err ∗
          traceutil.ownTraceOpt ot te ∗ txn.readAU γ Q)) }}

end spec

end EtcdGrove
end Perennial

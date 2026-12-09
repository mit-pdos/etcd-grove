/-
`apply.applierV3backend.Range` (backend.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Chain.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`a.Range(r)`**: `txn.Range(context.TODO(), lg, kv, r, true)` at the sole writer: `rangeResult` at `log` (with the total count); nothing written. (Strict M1, 2026-11-05: with the thread's token, `KV.Range`'s, beside the chain's
KV resources, as `applierTriples`' Range triple.) -/
abbrev apply.applierV3backend.Range.spec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (p r : Loc) (rq : IRRModel) (o : OpFull) (log : mvcc.Log)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.backendIs E Ch p ∗
      apply.applyTok E ∗ apply.rangePre E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info r rq o log }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"Range")) (Val #r))
  {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
      apply.rangePost E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info rq o log resp err ∗
      apply.traceRes trace ∗ apply.applyTok E }}

end spec

end EtcdGrove
end Perennial

/-
`apply.quotaApplierV3.Put` (quota.go). Lean-first (no Rocq counterpart); the vocabulary is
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

/-- **`a.Put(p)`**: the quota's `Available(p)`, then the inner applier's `Put`; `ErrNoSpace` in place of its `nil` if the quota said no (the put committed: `chainStep`'s `applied log' true`). -/
abbrev apply.quotaApplierV3.Put.spec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (c : apply.Chain) (inner : GoInterface) (p r : Loc) (rq : IRRModel) (o : OpFull) (log F : mvcc.Log)
    (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (γc : auth.AuthBkNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.quotaIs p inner ∗ apply.applierSpec E Ch c inner ∗
      apply.putPre E Ch (.quota c) (interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p) info r rq o log Pre Q Post ∗ srvApi.kvLogLb E.γs F ∗ apply.applyTokC E γc }}
    (App (Val (p @!! go.GoType.PointerType quotaApplierV3.ty @!! go!"Put")) (Val #r))
  {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
      apply.kvPostF E (.quota c) (interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p) info rq log F (apply.putAnswerIs log o resp err) Pre Post ∗
      apply.traceRes trace ∗ apply.applyTokC E γc }}

end spec

end EtcdGrove
end Perennial

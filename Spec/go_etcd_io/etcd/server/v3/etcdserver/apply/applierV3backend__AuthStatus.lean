/-
`apply.applierV3backend.AuthStatus` (backend.go). Lean-first (no Rocq counterpart); the vocabulary is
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

/-- **`a.AuthStatus()`**: the auth store's `IsAuthEnabled` and `Revision`, a fresh response with `newHeader()`; nothing written.
The reply is complete when returned (nothing writes it later: `EtcdServer.AuthStatus` and the v3rpc handler return it as
it is), so it comes back frozen (`apply.adminRespRo`: `Header`, `Enabled`, `AuthRevision` and the header's fields
read-only, both levels' hidden cells in protobuf's invariant), what `dispatch`'s deferred `proto.Size` is lent
(#81 R-W D9 extended to `AuthStatus`, ledger 2026-12-05). -/
abbrev apply.applierV3backend.AuthStatus.spec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (p : Loc) (log : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.backendIs E Ch p ∗
      apply.applyTok E ∗ apply.kvOwn E log }}
    (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"AuthStatus")) (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); apply.applyTok E ∗ apply.kvOwn E log ∗ applyErrIs err ∗
      ⌜err = GoInterface.nil → resp ≠ null⌝ ∗ apply.adminRespRo (EtcdPb.pbAuthStatusRespC (GF := GF)) resp err }}

end spec

end EtcdGrove
end Perennial

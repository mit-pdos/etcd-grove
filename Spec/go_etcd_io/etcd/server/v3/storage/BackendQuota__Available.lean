/-
`storage.BackendQuota.Available` (`server/storage/quota.go:126-134`; #89 step 1, 2026-12-10, translated
with its body). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- `q.Available(r)` (`quota.go:126-134`): `cost := q.Cost(r)`; `true` at a zero cost, else
`q.be.Size() + int64(cost) < q.maxBackendBytes` (wrapping `int64` arithmetic: no panic). It reads
the receiver's two fields, which no one writes after `NewBackendQuota` (read-only), calls `Cost`
(the request data `apply.quotaReqOk`) and the backend's `Size` through the `Backend` interface
(`apply.quotaBackend be`: the concrete `*backend` and its metrics invariant). The answer is some
boolean: whether the backend is under its quota is not modelled here. -/
abbrev storage.BackendQuota.Available.spec : Prop :=
  ∀ (q : Loc) (be : GoInterface) (mx : w64) (t : go.GoType) (r : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.BackendQuota go!"be" q ↦□ be ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.BackendQuota go!"maxBackendBytes" q ↦□ mx ∗
      apply.quotaBackend be ∗ apply.quotaReqOk t r }}
    (App (Val (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendQuota.ty
      @!! go!"Available")) (Val #(interface.mkOk t #r)))
  {{ (b : Bool), RET #b; True }}

end spec

end EtcdGrove
end Perennial

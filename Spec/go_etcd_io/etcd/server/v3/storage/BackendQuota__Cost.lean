/-
`storage.BackendQuota.Cost` (`server/storage/quota.go`; proved since etcdstorage, 2026-11-20). Lean-first (no Rocq
counterpart); the vocabulary is `Proof/go_etcd_io/etcd/server/v3/storage/QuotaCost.lean`, `QuotaReqOk.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.QuotaReqOk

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

/-- `q.Cost(r)` (`quota.go:136-174`) of a put, a transaction or a lease grant (`storage.quotaReqOkM` at the
request's model `rm`, read-only; a transaction's as the wire has it, each put's value included): **the
request's cost** (`storage.QuotaReq.cost`: a put `256 + len(Key) + len(Value)`, a transaction its larger
branch sum, a nested transaction its own cost, a lease grant `64`) when it fits an `int` (`rm.fits`); Go's
`int` sums may wrap beyond, where the answer is some `int`. So a transaction's answer is positive iff it
has a put (`storage.txnCost_pos_iff`): the capped applier's refusal is a function of the request. The
receiver's fields are unused (the capped applier passes a zero quota). (#89 step 2, 2026-12-10: until then
`apply.quotaReqOk t r`, which `storage.quotaReqOk_M` gives at some model, and any answer.) -/
abbrev storage.BackendQuota.Cost.spec : Prop :=
  ∀ (q : Loc) (t : go.GoType) (r : Loc) (rm : storage.QuotaReq),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ storage.quotaReqOkM t r rm }}
    (App (Val (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendQuota.ty
      @!! go!"Cost")) (Val #(interface.mkOk t #r)))
  {{ (c : w64), RET #c; ⌜rm.fits → sint.Z c = rm.cost⌝ }}

end spec

end EtcdGrove
end Perennial

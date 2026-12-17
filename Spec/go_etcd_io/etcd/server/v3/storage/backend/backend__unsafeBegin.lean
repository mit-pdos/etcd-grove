/-
`backend.unsafeBegin` (`backend.go`). `b.unsafeBegin(write)`: a bbolt transaction begun on the database `b.db` (`lg.Fatal` on an error): the write transaction (with the writer's token) or a read transaction, over the committed data.
Lean-first (no Rocq counterpart); see `InvBatch.lean` and `InvBackend.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BeginCtx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `b.unsafeBegin(write)`: a bbolt transaction begun on the database `b.db` (`lg.Fatal` on an error): the write transaction (with the writer's token) or a read transaction, over the committed data (holding the caller's `threadTok`, bbolt's reader slot, 2026-11-06 `notes/begin-tok-plan.md`: since B10, #88, its level-`0` token, the rest kept beside the transaction, `rdRest`). -/
abbrev backend.backend.unsafeBegin.spec : Prop :=
  ∀ (γv : VDB) (γd : DBNames) (b db : Loc) (q : Qp) (D : Data) (w : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ beginCtx b ∗ bF go!"db" b ↦{DFrac.own q} db ∗ ownDBN db γv γd D ∗
      (if w then wrTok γd else threadTok) }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"unsafeBegin")) (Val #w))
  {{ (tx : Loc), RET #tx; bF go!"db" b ↦{DFrac.own q} db ∗ ownDBN db γv γd D ∗ isDB db γd ∗ txDB tx γd db ∗
      (if w then ownWTx tx γd D D else txLive tx γd 1 (bbolt.TxView.ro D) ∗ rdRest γd) }}

end spec

end EtcdGrove
end Perennial

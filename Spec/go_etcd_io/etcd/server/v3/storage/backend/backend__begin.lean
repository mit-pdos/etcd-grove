/-
`backend.begin` (`backend.go`). `b.begin(write)`: `unsafeBegin` under a reader's slot of `b.mu`, then the size metrics stored.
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

/-- `b.begin(write)`: `unsafeBegin` under a reader's slot of `b.mu`, then the size metrics stored (a read transaction holds the caller's `threadTok`, 2026-11-06 `notes/begin-tok-plan.md`: its level-`0` token, the rest beside it, `rdRest`, B10). -/
abbrev backend.backend.begin.spec : Prop :=
  ∀ (γd : DBNames) (b db : Loc) (D : Data) (w : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ beginCtx b ∗ sync.ownRWMutex (bF go!"mu" b) (fun q => bF go!"db" b ↦{DFrac.own q} db) ∗ ownDB db γd D ∗ (if w then wrTok γd else threadTok) }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"begin")) (Val #w))
  {{ (tx : Loc), RET #tx; sync.ownRWMutex (bF go!"mu" b) (fun q => bF go!"db" b ↦{DFrac.own q} db) ∗ ownDB db γd D ∗ txDB tx γd db ∗ (if w then ownWTx tx γd D D else txLive tx γd 1 (bbolt.TxView.ro D) ∗ rdRest γd) }}

end spec

end EtcdGrove
end Perennial

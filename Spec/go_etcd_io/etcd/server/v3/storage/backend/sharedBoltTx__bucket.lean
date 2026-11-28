/-
`sharedBoltTx.bucket` (the backend, `read_tx.go`; etcd-io/etcd#22215). `st.bucket(bucket)`: the bucket's
handle in the interval's bbolt read transaction, from the buckets cache (under `txMu.RLock()`) or, if
not cached, from the transaction (under `txMu.Lock()`), cached.
Lean-first (no Rocq counterpart); the cache's protocol is `intvInv` (`InvBackend.lean`), as
`baseReadTx.UnsafeRange`'s was before the PR moved it here.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadLemmas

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

/-- `st.bucket(bucket)` of a read transaction's `sharedBoltTx` `st` (its bbolt transaction `rtx`,
open over `D`; its buckets cache `cm`, with the interval's invariant; a slot of its `txMu` `tm`), for a
bucket of the table: the bucket's handle (`bktFact`: nil if `D` has no such bucket). -/
abbrev backend.sharedBoltTx.bucket.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (st : Loc) (dq : DFrac) (rtx : Loc) (D : Data) (q : Qp) (cm : GoMap)
    (tm : Loc) (bk : GoInterface) (bi : BucketInfo),
  P.Wf → P.has bi →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      rtxOf st ↦{dq} rtx ∗ rbktOf st ↦{dq} cm ∗ rtmuOf st ↦□ tm ∗
      sync.ownRWMutex tm (fun q => tmTok γ q) ∗ sync.isRWMutexGuard tm (fun q => tmTok γ q) ∗
      txLive rtx γ.db q (bbolt.TxView.ro D) ∗ □ intvInv γ P rtx cm D ∗ isBucket bk bi }}
    (App (Val (st @!! go.GoType.PointerType sharedBoltTx.ty @!! go!"bucket")) (Val #bk))
  {{ (bkv : Loc), RET #bkv; rtxOf st ↦{dq} rtx ∗ rbktOf st ↦{dq} cm ∗
      sync.ownRWMutex tm (fun q => tmTok γ q) ∗ txLive rtx γ.db q (bbolt.TxView.ro D) ∗
      bktFact γ rtx D bi.name bkv }}

end spec

end EtcdGrove
end Perennial

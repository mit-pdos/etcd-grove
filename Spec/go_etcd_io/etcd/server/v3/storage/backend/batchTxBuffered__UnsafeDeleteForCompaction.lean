/-
`UnsafeDeleteForCompaction` (the backend; etcd-io/etcd#21982). `t.UnsafeDeleteForCompaction(bucket, key)` under the
lock: bbolt's writer deletes the entry, counted as no pending delete (`Unlock` then need not commit: the readers
may see the entry until the next commit).
Lean-first (no Rocq counterpart); see `InvBackend.lean` and `notes/pr-nocrash/etcd-21982.md`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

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

/-- `t.UnsafeDeleteForCompaction(bucket, key)` under the lock (in the client-facing mode): bbolt's writer deletes the
entry, one more pending operation and no pending delete (`BSess.delC`: the body calls the embedded `batchTx`'s, which
calls `batchTx.UnsafeDelete`, not `batchTxBuffered.UnsafeDelete`). The compaction's delete: from a safe-range bucket
that is not tracked (the `Key` bucket), at a key the readers see if the writer's contents have it (the compaction
deletes what its range read of the committed data returned), not a compaction key (`fkKey`), the write buffer empty for
the bucket (the job's session puts nothing there: so the readers never see a put the writer's contents lack), with the
client's half of the deleted entries (`dlPut`, given back updated) and the key registered as deletable (`dlIs`: the
batch lock keeps every deleted entry's registration, `dlAll`, so that whichever commit comes next keeps the physical
view thin of the logical one). The key is the caller's slice (`own`) or one read from the transaction itself
(`txBytes`). -/
abbrev backend.batchTxBuffered.UnsafeDeleteForCompaction.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (st : BSess)
    (bk : GoInterface) (bi : BucketInfo) (key : GoSlice) (kb : GoString) (dk : DFrac) (own : Bool),
  P.has bi → sint.Z st.pend + 1 < 2 ^ 58 → P.hk bi.name kb = false → ¬ fkKey bi.name kb →
  P.SB bi.name = true → P.RB bi.name = false →
  (∀ i, P.BT.lookup bi.name = some i → bkOf st.W.bks i = []) →
  ((sData P st.S).lookup (bi.name, kb) ≠ none → (vData P (st.C, st.R)).lookup (bi.name, kb) ≠ none) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗
      bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st ∗ isBucket bk bi ∗
      (if own then key ↦*{dk} kb else txBytes st.tx γ.db key kb) ∗
      dlPut γ P bi.name ∗ dlIs γ (bi.name, kb) }}
    (App (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"UnsafeDeleteForCompaction")) (Val #bk)) (Val #key))
  {{ RET #(); batchLocked γ P b (st.delC bi kb) ∗
      (if own then key ↦*{dk} kb else txBytes st.tx γ.db key kb) ∗ dlPut γ P bi.name }}

end spec

end EtcdGrove
end Perennial

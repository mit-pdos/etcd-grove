/-
`UnsafeDelete` (the backend). `t.UnsafeDelete(bucket, key)` under the lock: bbolt's writer deletes the entry; a pending
delete (the `Unlock` commits).
Lean-first (no Rocq counterpart); see `InvBackend.lean` and `notes/decisions.md`, "The backend:
the buffers, bbolt as a key-value contract, the locks and the views".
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

/-- `t.UnsafeDelete(bucket, key)` under the lock: bbolt's writer deletes the entry; a pending
delete (the `Unlock` commits). In any bucket, a safe-range one too (the compaction's; 3.1: which
keys the readers may then miss is `Unlock`'s deleting branch's premise, `thinV`), but not at a hook's
own key (`P.hk`); in a tracked bucket (`P.RB`, D22, 2026-10-23) with the client's part of
that bucket (`rbPut`: since decision 3, 2026-11-01, of its bucket only; a holder of `rbOwn` splits it with `rbPutAll_split`),
given back updated. The key is the caller's slice (`own`) or one read
from the transaction itself (`txBytes`: the compaction deletes the keys its range returned). Not a
compaction key (`fkKey`, the M2 storage plan's items 27/29, 2026-10-30: the backend tracks their
values from the open, `fkOkG`; only mvcc writes them, and never deletes one). (Until
question 2, 2026-10-29: not in a safe-range bucket, an owned key only; a Draft `specC` had this
statement beside it, with a premise `dlIs` at a safe-range key that nothing used: review round 12,
R12-1.) In a safe-range bucket (the user's decision, 2026-11-04, probe M2: a snapshot's observation
knows the safe-range bucket exactly), with the client's half of the deleted entries (`dlPut`: inside
`fkOwn`), given back updated, and an entry of the writer's contents the readers see (so that the
deleted entries stay the logical view's: the compaction deletes what its range read of the
committed data returned). (A1.4 of `auth-schema-srv`, 2026-11-17) In either mode `c` of the batch lock (`true`: a claimed
session's), with the part of either kind (`k`: the claimed part `rbPutR`, only in a claimed session, the
write recorded as the bucket's claimed write `st.cw`); `c = k = false` is the statement until A1.4. (#92 landing 2a,
ledger 2026-12-18) In a safe-range bucket, with a share of the safe-range delete right (`srdPut`: `srdRight γ b q`, the
compaction job's from `LockForSafeRangeDelete`; nothing elsewhere), given back. -/
abbrev backend.batchTxBuffered.UnsafeDelete.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (st : BSess)
    (bk : GoInterface) (bi : BucketInfo) (key : GoSlice) (kb : GoString) (dk : DFrac) (own : Bool) (q : Qp),
  P.has bi → sint.Z st.pend + 1 < 2 ^ 58 → P.hk bi.name kb = false → ¬ fkKey bi.name kb →
  (P.SB bi.name = true → (sData P st.S).lookup (bi.name, kb) ≠ none →
    (vData P (st.C, st.R)).lookup (bi.name, kb) ≠ none) →
  ∀ (c k : Bool) {_hkc : k ≤ c},
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗
      bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st c ∗ isBucket bk bi ∗
      (if own then key ↦*{dk} kb else txBytes st.tx st.nm key kb) ∗
      rbPut γ P bi.name st.S k ∗ dlPut γ P bi.name ∗ srdPut γ P b bi.name q }}
    (App (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"UnsafeDelete")) (Val #bk)) (Val #key))
  {{ RET #(); batchLocked γ P b (st.del bi kb k) c ∗
      (if own then key ↦*{dk} kb else txBytes st.tx st.nm key kb) ∗ rbPut γ P bi.name (st.del bi kb k).S k ∗
      dlPut γ P bi.name ∗ srdPut γ P b bi.name q }}

end spec

end EtcdGrove
end Perennial

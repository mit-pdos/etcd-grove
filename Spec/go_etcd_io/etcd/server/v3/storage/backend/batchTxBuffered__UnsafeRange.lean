/-
`UnsafeRange` (the backend). `t.UnsafeRange(bucket, key, endKey, limit)` under the lock: the range of bbolt's writer's
contents (it sees the session's writes), as slices valid while bbolt's write transaction is `st.tx` (until the next commit); a
capability to read them under the lock in a state with that transaction (2026-10-12: it was
`st'.C = st.C`, false: a commit that leaves the data unchanged still replaces the
transaction).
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

/-- (G1, 2026-11-28: generic in the backend's mode `md`; `spec` is its plain text.) `t.UnsafeRange(bucket, key, endKey, limit)` under the lock: the range of bbolt's writer's
contents (it sees the session's writes), as slices valid while bbolt's write transaction is `st.tx` (until the next commit); a
capability to read them under the lock in a state with that transaction (2026-10-12: it was
`st'.C = st.C`, false: a commit that leaves the data unchanged still replaces the
transaction). In either mode `c` of the lock (auth-schema-srv A6 (c), 2026-11-18: a claimed session reads too;
until then the client-facing mode only). -/
abbrev backend.batchTxBuffered.UnsafeRange.specM (md : BMode hlc GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo) (key endKey : GoSlice) (kb eb : GoString) (dk de : DFrac) (limit : w64),
  (endKey = slice.nil ↔ eb = []) → ∀ (c : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b md ∗ bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st c ∗ isBucket bk bi ∗ key ↦*{dk} kb ∗
      endKey ↦*{de} eb }}
    (App (App (App (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"UnsafeRange")) (Val #bk)) (Val #key)) (Val #endKey)) (Val #limit))
  {{ (keys vals : GoSlice), RET (PairV #keys #vals); batchLocked γ P b st c ∗
      key ↦*{dk} kb ∗ endKey ↦*{de} eb ∗
      kvsOutRd γ.db st.tx keys vals (cursorRange (bktEnts (bktOf st.S bi.name)) kb eb limit) ∗
      □ (∀ (s : GoSlice) (v : GoString) (st' : BSess), rdB γ.db st.tx s v -∗ batchLocked γ P b st' c -∗
          ⌜st'.tx = st.tx⌝ -∗
          ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ batchLocked γ P b st' c)) }}

/-- `t.UnsafeRange(bucket, key, endKey, limit)` under the lock: the range of bbolt's writer's
contents (it sees the session's writes), as slices valid while bbolt's write transaction is `st.tx` (until the next commit); a
capability to read them under the lock in a state with that transaction (2026-10-12: it was
`st'.C = st.C`, false: a commit that leaves the data unchanged still replaces the
transaction). In either mode `c` of the lock (auth-schema-srv A6 (c), 2026-11-18: a claimed session reads too;
until then the client-facing mode only). -/
abbrev backend.batchTxBuffered.UnsafeRange.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo) (key endKey : GoSlice) (kb eb : GoString) (dk de : DFrac) (limit : w64),
  (endKey = slice.nil ↔ eb = []) → ∀ (c : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st c ∗ isBucket bk bi ∗ key ↦*{dk} kb ∗
      endKey ↦*{de} eb }}
    (App (App (App (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"UnsafeRange")) (Val #bk)) (Val #key)) (Val #endKey)) (Val #limit))
  {{ (keys vals : GoSlice), RET (PairV #keys #vals); batchLocked γ P b st c ∗
      key ↦*{dk} kb ∗ endKey ↦*{de} eb ∗
      kvsOutRd γ.db st.tx keys vals (cursorRange (bktEnts (bktOf st.S bi.name)) kb eb limit) ∗
      □ (∀ (s : GoSlice) (v : GoString) (st' : BSess), rdB γ.db st.tx s v -∗ batchLocked γ P b st' c -∗
          ⌜st'.tx = st.tx⌝ -∗
          ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ batchLocked γ P b st' c)) }}

end spec

end EtcdGrove
end Perennial

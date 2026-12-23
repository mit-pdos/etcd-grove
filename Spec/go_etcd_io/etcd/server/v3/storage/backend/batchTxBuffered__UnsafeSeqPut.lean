/-
`UnsafeSeqPut` (the backend). `t.UnsafeSeqPut(bucket, key, value)` under the lock: as `UnsafePut`, the key above the
bucket's buffered keys (its `verify` check).
Lean-first (no Rocq counterpart); see `InvBackend.lean` and `notes/decisions.md`, "The backend:
the buffers, bbolt as a key-value contract, the locks and the views".
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DelKeys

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

/-- `t.UnsafeSeqPut(bucket, key, value)` under the lock: as `UnsafePut`, the key above the
bucket's buffered keys (its `verify` check), and in a safe-range bucket above the committed keys
(until the backend-compaction stage's thin-view round, 2026-10-29: above the writer's contents,
which held the committed keys while no safe-range key was deleted; one statement since, the
compacting variant `specC` folded in), and there a well-formed key (`P.KV`; the backend-model
predicate stage, 2026-12-05: so `fkV` stays true); not a value-checked key
(`P.hvk`: a hook's own key or, 2026-12-22, #102 item 11, the storage version's (`svKey`) when `P.VK`), nor in a tracked bucket
(`P.RB`, D22, 2026-10-23), nor a compaction key (`fkKey`, the backend-compaction stage,
2026-10-29); in a safe-range bucket not a deleted entry (`st.dl`; the user's decision,
2026-11-04, probe M2). (A1.4 of `auth-schema-srv`, 2026-11-17) In either mode `c` of the batch lock (an untracked bucket: no
part, no claimed write). -/
abbrev backend.batchTxBuffered.UnsafeSeqPut.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo) (key value : GoSlice) (kb vb : GoString),
  P.has bi → 0 < kb.length → kb.length ≤ maxKeySize →
  (∀ e ∈ bkOf st.W.bks bi.id, strLt e.1 kb) → sint.Z st.pend + 1 < 2 ^ 58 → P.hvk bi.name kb = false → P.RB bi.name = false → ¬ fkKey bi.name kb →
  (P.SB bi.name = true → (∀ kc vc, (bktOf st.C bi.name).lookup kc = some vc → strLt kc kb) ∧
    st.dl.lookup (bi.name, kb) = none ∧ P.KV kb) →
  ∀ (c : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st c ∗ isBucket bk bi ∗ key ↦*□ kb ∗ value ↦*□ vb }}
    (App (App (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"UnsafeSeqPut")) (Val #bk)) (Val #key)) (Val #value))
  {{ RET #(); batchLocked γ P b (st.put bi kb vb true) c }}

end spec

end EtcdGrove
end Perennial

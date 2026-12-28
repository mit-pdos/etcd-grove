/-
`UnsafePut` (the backend). `t.UnsafePut(bucket, key, value)` under the lock: bbolt's writer and the write buffer get the
entry (a key of `1..MaxKeySize` bytes, read-only for good; in a safe-range bucket a key above the
committed keys (the backend-compaction stage's thin-view round; until then the writer's contents);
a value above `MaxValueSize` is fatal). A key may be put again in one session.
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

/-- `t.UnsafePut(bucket, key, value)` under the lock: bbolt's writer and the write buffer get the
entry (a key of `1..MaxKeySize` bytes, read-only for good: both keep the slices; in a safe-range
bucket, a key above the committed keys; a hook's own key (`P.hk`) with the client's half of them, `hkPut`, which it
gives back updated; a tracked bucket (`P.RB`, D22, 2026-10-23) with the client's part of that
bucket, `rbPut` (since decision 3, 2026-11-01, of its bucket only; a holder of `rbOwn` splits it with `rbPutAll_split`), likewise; a compaction key (`fkKey`, the backend-compaction stage,
2026-10-29) with the client's half of their flag, `fkPut`, given back at some value: the code
raises it to at least `1`, which the post does not say, no caller needing it), and a well-formed
value (`P.FV`, question 4, 2026-10-29: so the backend's bit `fkV` stays true); in a safe-range
bucket a well-formed key (`P.KV`), and at a value-checked key (`P.hvk`: a hook's own key or, since
2026-12-22, #102 item 11, the storage version's
(`svKey`) when `P.VK`, which any writer may put) a well-formed value (`P.HV`; the
backend-model predicate stage, 2026-12-05: so `fkV` and `hvV` stay true), a non-ok hook key (`P.hk` but not
`P.ok`: etcd's consistent index, term and raft term) only in the hook's window (`st.cnt.hw`; I-L `hkSC`, 2026-12-12: so
the writer's such keys stay the committed ones outside the window), and not a deleted entry (`st.dl`; the user's decision, 2026-11-04, probe M2: the deleted entries
stay missing from the writer's contents). A value above `MaxValueSize` makes bbolt fail and the backend's `lg.Fatal`
exit: the call does not return (`nonissues/etcd-backend-put-value-too-large-fatal.md`). So a put that returns had an entry
within bbolt's bound (`bbolt.bboltEntryMax`, key and value together), which the post says (#91, landing B2, 2026-12-23). A key may be put
again in one session: the write-back keeps the last value (the fork's fix, etcd-io/etcd#21987;
until 2026-10-18 the premise `kb ∉ … ∨ wbDupOk st bi.id` excluded it,
`issues/etcd-backend-duplicate-put-stale-read.md`). (A1.4 of `auth-schema-srv`, 2026-11-17) In either mode `c` of the batch lock (`true`: a claimed
session's), with the part of either kind (`k`: the claimed part `rbPutR`, only in a claimed session, the
write recorded as the bucket's claimed write `st.cw`); `c = k = false` is the statement until A1.4. -/
abbrev backend.batchTxBuffered.UnsafePut.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo) (key value : GoSlice) (kb vb : GoString),
  P.has bi → 0 < kb.length → kb.length ≤ maxKeySize →
  sint.Z st.pend + 1 < 2 ^ 58 →
  (P.SB bi.name = true → (∀ kc vc, (bktOf st.C bi.name).lookup kc = some vc → strLt kc kb) ∧
    st.dl.lookup (bi.name, kb) = none ∧ P.KV kb) →
  (fkKey bi.name kb → P.FV vb) → (P.hvk bi.name kb = true → P.HV kb vb) →
  (P.hk bi.name kb = true → P.ok bi.name kb = false → st.cnt.hw = true) →
  ∀ (c k : Bool) {_hkc : k ≤ c},
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ batchLocked γ P b st c ∗ isBucket bk bi ∗ key ↦*□ kb ∗ value ↦*□ vb ∗ hkPut γ P bi.name kb st.S ∗ rbPut γ P bi.name st.S k ∗ fkPut γ bi.name kb }}
    (App (App (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"UnsafePut")) (Val #bk)) (Val #key)) (Val #value))
  {{ RET #(); ⌜kb.length + vb.length ≤ bbolt.bboltEntryMax⌝ ∗ batchLocked γ P b (st.put bi kb vb false k) c ∗ hkPut γ P bi.name kb (st.put bi kb vb false k).S ∗
      rbPut γ P bi.name (st.put bi kb vb false k).S k ∗ fkPut γ bi.name kb }}

end spec

end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart).

# The keys of a prefixed transaction's reply (#100 GAP 4, 2026-12-19)

`txnPrefix.Commit` strips the prefix `q` off every key of the inner view's reply (`unprefixTxnResponse`), whose
spec takes each such key at least `q` long (`OpRespM.keysGeL`). The inner view at `p` answers the transaction
prefixed by `p ++ q` (`txnOutV`): its responses answer the server's run of the wire's branch (`opRespsRel`). Every
operation of a prefixed transaction acts under the prefix (`TxnOp.under`: a get's and a delete's range, a put's
key; `TxnOp.under_pfx`), on the wire too (`TxnOp.under_wire`), and a response answering an operation under `P`
holds keys with the prefix `P` only (`OpRespM.keysPfx`, `opRespRel_keysPfx`: a get's key-values are of the
range's selection, a put's previous key-value is of its key, a delete's of its range, `opRespRel`). Stripped of
`p`, these keys are at least `q` long (`OpRespM.keysGe_unpfx`), and the two strips compose
(`OpRespM.unpfxL_unpfxL`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.Keys

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open client

section pure
variable [GooseExts]

mutual
/-- **The operation acts under the prefix `P`**: a get's and a delete's range hold keys with the prefix only, a
put's key has it, a nested transaction's operations act under it. -/
def TxnOp.under (P : GoString) : TxnOp → Prop
  | .get o => KeyRangeUnder P o.key o.base.rangeEnd
  | .put k _ _ => P <+: k
  | .delete o => KeyRangeUnder P o.key o.base.rangeEnd
  | .putKeep k _ => P <+: k
  | .putIgnVal k _ => P <+: k
  | .txn _ ts es => TxnOp.underL P ts ∧ TxnOp.underL P es
/-- `TxnOp.under` of each operation. -/
def TxnOp.underL (P : GoString) : List TxnOp → Prop
  | [] => True
  | t :: ts => TxnOp.under P t ∧ TxnOp.underL P ts
end

mutual
/-- **Every key of the response has the prefix `P`** (nested transactions' too). -/
def OpRespM.keysPfx (P : GoString) : OpRespM → Prop
  | .range _ kvs _ _ => ∀ v ∈ kvs, P <+: v.key
  | .put _ prev => ∀ v ∈ prev, P <+: v.key
  | .delete _ _ prevs => ∀ v ∈ prevs, P <+: v.key
  | .txn _ _ rs => OpRespM.keysPfxL P rs
/-- `OpRespM.keysPfx` of each response. -/
def OpRespM.keysPfxL (P : GoString) : List OpRespM → Prop
  | [] => True
  | r :: rs => OpRespM.keysPfx P r ∧ OpRespM.keysPfxL P rs
end

mutual
/-- **A prefixed operation acts under the prefix.** -/
theorem TxnOp.under_pfx (P : GoString) : ∀ op : TxnOp, (op.pfx P).under P
  | .get o => by simp only [TxnOp.pfx, TxnOp.under]; exact keyRangeUnder_opPfx P o
  | .put k _ _ => by simp only [TxnOp.pfx, TxnOp.under]; exact List.prefix_append P k
  | .delete o => by simp only [TxnOp.pfx, TxnOp.under]; exact keyRangeUnder_opPfx P o
  | .putKeep k _ => by simp only [TxnOp.pfx, TxnOp.under]; exact List.prefix_append P k
  | .putIgnVal k _ => by simp only [TxnOp.pfx, TxnOp.under]; exact List.prefix_append P k
  | .txn _ ts es => by
    simp only [TxnOp.pfx, TxnOp.under]
    exact ⟨TxnOp.underL_pfxL P ts, TxnOp.underL_pfxL P es⟩
theorem TxnOp.underL_pfxL (P : GoString) : ∀ ts : List TxnOp, TxnOp.underL P (TxnOp.pfxL P ts)
  | [] => by simp only [TxnOp.pfxL, TxnOp.underL]
  | t :: ts => by
    simp only [TxnOp.pfxL, TxnOp.underL]
    exact ⟨TxnOp.under_pfx P t, TxnOp.underL_pfxL P ts⟩
end

mutual
/-- **The wire's operation acts where the operation does** (`rangeWireOf`, `deleteWireOf` keep the key and the
range end). -/
theorem TxnOp.under_wire (P : GoString) : ∀ op : TxnOp, op.under P → (opWire op).under P
  | .get o, h => by
    simp only [opWire, TxnOp.under] at h ⊢
    exact h
  | .delete o, h => by
    simp only [opWire, TxnOp.under] at h ⊢
    exact h
  | .put _ _ _, h => by simpa [opWire] using h
  | .putKeep _ _, h => by simpa [opWire] using h
  | .putIgnVal _ _, h => by simpa [opWire] using h
  | .txn cs ts es, h => by
    rw [opWire_txn]
    simp only [TxnOp.under] at h ⊢
    exact ⟨TxnOp.underL_wire P ts h.1, TxnOp.underL_wire P es h.2⟩
theorem TxnOp.underL_wire (P : GoString) :
    ∀ ts : List TxnOp, TxnOp.underL P ts → TxnOp.underL P (ts.map opWire)
  | [], _ => by simp only [List.map_nil, TxnOp.underL]
  | t :: ts, h => by
    simp only [List.map_cons, TxnOp.underL] at h ⊢
    exact ⟨TxnOp.under_wire P t h.1, TxnOp.underL_wire P ts h.2⟩
end

/-- **The wire model of a transaction prefixed by `P` acts under `P`**, in both branches. -/
theorem txnWire_pfx_under (P : GoString) (t : TxnModel) :
    TxnOp.underL P (txnWireOf (t.pfx P)).thenOps ∧ TxnOp.underL P (txnWireOf (t.pfx P)).elseOps := by
  simp only [txnWireOf, TxnModel.pfx]
  exact ⟨TxnOp.underL_wire P _ (TxnOp.underL_pfxL P _), TxnOp.underL_wire P _ (TxnOp.underL_pfxL P _)⟩

/-- A get's key-values are of its selection (`rangeKvsOk`: sorted, cut, keys-only of it). -/
theorem rangeKvsOk_key_sel (o : OpFull) (sel kvs : List EtcdKv) (h : rangeKvsOk o sel kvs) :
    ∀ kv ∈ kvs, ∃ v ∈ sel, v.key = kv.key := by
  obtain ⟨l, hperm, -, -, -, rfl⟩ := h
  intro kv hkv
  split at hkv
  · simp at hkv
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hkv
  have hvl : v ∈ l := by
    split at hv
    · exact List.mem_of_mem_take hv
    · exact hv
  refine ⟨v, hperm.mem_iff.1 hvl, ?_⟩
  split <;> rfl

mutual
/-- **A response answering the server's run of an operation under `P` holds keys with the prefix `P`.** -/
theorem opRespRel_keysPfx (P : GoString) (s0 : List EtcdKv) (r : w64) :
    ∀ (op : TxnOp) (s : List EtcdKv) (m : OpRespM), op.under P →
      opRespRel false op (txn.srvOp s0 r s op).2 m → m.keysPfx P
  | .get o, s, m, hu, h => by
    simp only [TxnOp.under] at hu
    cases m with
    | range rev kvs more count =>
      simp only [txn.srvOp, opRespRel, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨-, ⟨kvs', hk, rfl⟩, -⟩ := h
      simp only [OpRespM.keysPfx]
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      obtain ⟨u, hu', hue⟩ := rangeKvsOk_key_sel o _ kvs' hk w hw
      have hin : inRange o.key o.base.rangeEnd u.key = true :=
        (List.mem_filter.1 (List.mem_filter.1 hu').1).2
      have hz : (txn.leaseZ (txn.fastKeysOnly o) w).key = w.key := by
        unfold txn.leaseZ; split <;> rfl
      rw [hz, ← hue]
      exact hu u.key hin
    | _ => simp [txn.srvOp, opRespRel] at h
  | .put k v l, s, m, hu, h => by
    simp only [TxnOp.under] at hu
    cases m with
    | put rev prev =>
      simp only [txn.srvOp, opRespRel] at h
      simp only [OpRespM.keysPfx]
      intro kv hkv
      rw [h kv hkv]; exact hu
    | _ => simp [txn.srvOp, opRespRel] at h
  | .putKeep k v, s, m, hu, h => by
    simp only [TxnOp.under] at hu
    cases m with
    | put rev prev =>
      simp only [txn.srvOp, opRespRel] at h
      simp only [OpRespM.keysPfx]
      intro kv hkv
      rw [h kv hkv]; exact hu
    | _ => simp [txn.srvOp, opRespRel] at h
  | .putIgnVal k l, s, m, hu, h => by
    simp only [TxnOp.under] at hu
    cases m with
    | put rev prev =>
      simp only [txn.srvOp, opRespRel] at h
      simp only [OpRespM.keysPfx]
      intro kv hkv
      rw [h kv hkv]; exact hu
    | _ => simp [txn.srvOp, opRespRel] at h
  | .delete o, s, m, hu, h => by
    simp only [TxnOp.under] at hu
    cases m with
    | delete rev d prevs =>
      simp only [txn.srvOp, opRespRel] at h
      simp only [OpRespM.keysPfx]
      intro kv hkv
      exact hu kv.key (h.2 kv hkv)
    | _ => simp [txn.srvOp, opRespRel] at h
  | .txn cs ts es, s, m, hu, h => by
    simp only [TxnOp.under] at hu
    rw [txn.srvOp_txn] at h
    cases m with
    | txn rev ok' ms =>
      simp only [opRespRel] at h
      obtain ⟨-, h⟩ := h
      simp only [OpRespM.keysPfx]
      cases hc : cs.all (cmpHolds s0)
      · rw [hc] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact opRespsRel_keysPfx P s0 r es s ms hu.2 h
      · rw [hc] at h
        simp only [↓reduceIte] at h
        exact opRespsRel_keysPfx P s0 r ts s ms hu.1 h
    | _ => simp [opRespRel] at h
/-- `opRespRel_keysPfx` of each operation, in order. -/
theorem opRespsRel_keysPfx (P : GoString) (s0 : List EtcdKv) (r : w64) :
    ∀ (ops : List TxnOp) (s : List EtcdKv) (ms : List OpRespM), TxnOp.underL P ops →
      opRespsRel false ops (txn.srvOps s0 r s ops).2 ms → OpRespM.keysPfxL P ms
  | [], s, ms, _, h => by
    cases ms with
    | nil => simp only [OpRespM.keysPfxL]
    | cons m ms => simp [txn.srvOps, opRespsRel] at h
  | op :: ops, s, ms, hu, h => by
    rw [txn.srvOps_cons] at h
    simp only [TxnOp.underL] at hu
    cases ms with
    | nil => simp [opRespsRel] at h
    | cons m ms =>
      simp only [opRespsRel] at h
      simp only [OpRespM.keysPfxL]
      exact ⟨opRespRel_keysPfx P s0 r op s m hu.1 h.1, opRespsRel_keysPfx P s0 r ops _ ms hu.2 h.2⟩
end

/-- **The responses of a transaction acting under `P`, as the server answers it, hold keys with the prefix `P`**
(`txnOutV`'s `opRespsRel`). -/
theorem txnResp_keysPfx (P : GoString) (r : w64) (s : List EtcdKv) (W : TxnModel)
    (hW : TxnOp.underL P W.thenOps ∧ TxnOp.underL P W.elseOps) (ok : Bool) (ms : List OpRespM)
    (hok : ok = (txn.srvRunTxn r s W).1)
    (h : opRespsRel false (W.branch ok) (txn.srvRunTxn r s W).2.2 ms) : OpRespM.keysPfxL P ms := by
  subst hok
  unfold txn.srvRunTxn at h
  simp only at h
  refine opRespsRel_keysPfx P s r _ s ms ?_ h
  unfold TxnModel.branch
  split
  · exact hW.1
  · exact hW.2

/-- `opRespsRel_keysPfx` of gets, each read in its own key-values (`txn.getRes`: a read-only transaction's gets at the
revisions they name). -/
theorem getRes_keysPfx (P : GoString) (H : w64 → List EtcdKv) :
    ∀ (ops : List TxnOp) (ms : List OpRespM), (∀ op ∈ ops, txn.opIsGet op = true) → TxnOp.underL P ops →
      opRespsRel false ops (ops.map (txn.getRes H)) ms → OpRespM.keysPfxL P ms
  | [], ms, _, _, h => by
    cases ms with
    | nil => simp only [OpRespM.keysPfxL]
    | cons m ms => simp [opRespsRel] at h
  | op :: ops, ms, hg, hu, h => by
    simp only [TxnOp.underL] at hu
    cases ms with
    | nil => simp [opRespsRel] at h
    | cons m ms =>
      simp only [List.map_cons, opRespsRel] at h
      simp only [OpRespM.keysPfxL]
      refine ⟨?_, getRes_keysPfx P H ops ms (fun o ho => hg o (List.mem_cons_of_mem _ ho)) hu.2 h.2⟩
      have hop := hg op List.mem_cons_self
      cases op with
      | get o => exact opRespRel_keysPfx P (H o.base.rev) (W64 0) (.get o) (H o.base.rev) m hu.1 h.1
      | _ => simp [txn.opIsGet] at hop

/-- **`txnResp_keysPfx` at a state** (`txnOutV`'s `txnRespsAt`). -/
theorem txnRespsAt_keysPfx (P : GoString) (σ : KVState) (W : TxnModel)
    (hW : TxnOp.underL P W.thenOps ∧ TxnOp.underL P W.elseOps) (ok : Bool) (ms : List OpRespM)
    (hok : ok = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs W).1)
    (h : txnRespsAt σ W ok ms) : OpRespM.keysPfxL P ms := by
  cases hro : txn.txnReadonly W with
  | false => exact txnResp_keysPfx P _ σ.kvs W hW ok ms hok (h.run fun h' => by rw [hro] at h'; cases h')
  | true =>
    have h1 := h.1
    have hb : ok = txn.txnOk σ.kvs W := hok
    unfold txnRunRes txn.runRes at h1
    rw [if_pos hro, ← hb] at h1
    refine getRes_keysPfx P _ _ ms (txn.readonly_branch W hro ok) ?_ h1
    unfold TxnModel.branch
    split
    · exact hW.1
    · exact hW.2

mutual
/-- **A response with keys under `p ++ q`, stripped of `p`, has keys at least `q` long.** -/
theorem OpRespM.keysGe_unpfx (p q : GoString) :
    ∀ m : OpRespM, m.keysPfx (p ++ q) → (m.unpfx p.length).keysGe q.length
  | .range _ kvs _ _, h => by
    simp only [OpRespM.keysPfx] at h
    simp only [OpRespM.unpfx, OpRespM.keysGe]
    exact map_unpfx_keysGe p q kvs h
  | .put _ prev, h => by
    simp only [OpRespM.keysPfx] at h
    simp only [OpRespM.unpfx, OpRespM.keysGe]
    intro v hv
    cases prev with
    | none => simp at hv
    | some w =>
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact unpfx_keysGe p q w (h w (by simp))
  | .delete _ _ prevs, h => by
    simp only [OpRespM.keysPfx] at h
    simp only [OpRespM.unpfx, OpRespM.keysGe]
    exact map_unpfx_keysGe p q prevs h
  | .txn _ _ rs, h => by
    simp only [OpRespM.keysPfx] at h
    simp only [OpRespM.unpfx, OpRespM.keysGe]
    exact OpRespM.keysGeL_unpfxL p q rs h
theorem OpRespM.keysGeL_unpfxL (p q : GoString) :
    ∀ rs : List OpRespM, OpRespM.keysPfxL (p ++ q) rs →
      OpRespM.keysGeL q.length (OpRespM.unpfxL p.length rs)
  | [], _ => by simp only [OpRespM.unpfxL, OpRespM.keysGeL]
  | r :: rs, h => by
    simp only [OpRespM.keysPfxL] at h
    simp only [OpRespM.unpfxL, OpRespM.keysGeL]
    exact ⟨OpRespM.keysGe_unpfx p q r h.1, OpRespM.keysGeL_unpfxL p q rs h.2⟩
end

mutual
/-- **Two strips of a response compose.** -/
theorem OpRespM.unpfx_unpfx (a b : Nat) : ∀ m : OpRespM, (m.unpfx a).unpfx b = m.unpfx (a + b)
  | .range _ kvs _ _ => by simp only [OpRespM.unpfx, EtcdKv.map_unpfx_unpfx]
  | .put _ prev => by
    cases prev <;> simp [OpRespM.unpfx, EtcdKv.unpfx_unpfx]
  | .delete _ _ prevs => by simp only [OpRespM.unpfx, EtcdKv.map_unpfx_unpfx]
  | .txn _ _ rs => by simp only [OpRespM.unpfx, OpRespM.unpfxL_unpfxL a b rs]
theorem OpRespM.unpfxL_unpfxL (a b : Nat) :
    ∀ rs : List OpRespM, OpRespM.unpfxL b (OpRespM.unpfxL a rs) = OpRespM.unpfxL (a + b) rs
  | [] => by simp only [OpRespM.unpfxL]
  | r :: rs => by simp only [OpRespM.unpfxL, OpRespM.unpfx_unpfx a b r, OpRespM.unpfxL_unpfxL a b rs]
end

end pure

end EtcdGrove
end Perennial

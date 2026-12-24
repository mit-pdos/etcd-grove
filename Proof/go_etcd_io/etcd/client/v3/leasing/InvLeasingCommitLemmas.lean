/-
Lemmas for `txn.go`'s `eval`, `commitToCache`, `revokeFallback`, `serverTxn` and `Commit`
(`InvLeasingKV.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingKVLemmas
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseCacheLemmas
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseCacheWrite
public import Spec.go_etcd_io.etcd.client.v3.leasing.txnLeasing__revokeFallback

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3 leasing

/-- `mapM` of `txnOpOf` as `map`. -/
theorem mapM_txnOpOf : ∀ (os : List OpFull) (ops : List TxnOp),
    os.mapM txnOpOf = some ops → os.map txnOpOf = ops.map some
  | [], ops, h => by simp at h; subst h; rfl
  | o :: os, ops, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases h1 : txnOpOf o with
    | none => simp [h1] at h
    | some a =>
      cases h2 : os.mapM txnOpOf with
      | none => simp [h1, h2] at h
      | some l =>
        simp [h1, h2] at h
        subst h
        simp [h1, mapM_txnOpOf os l h2]

section pure
variable [GooseExts]

/-- A state reached from `st0` by changing entries in place (keeping their `*leaseKey`s): well
formed, with `st0`'s installed list, readiness, map contents and map. -/
def CacheSame (st0 st : LeaseCacheSt) : Prop :=
  LeaseCacheWf st ∧ st.installed = st0.installed ∧ st.readyN = st0.readyN ∧ st.lis = st0.lis ∧
    st.emap = st0.emap

theorem cacheSame_refl (st0 : LeaseCacheSt) (h : LeaseCacheWf st0) : CacheSame st0 st0 :=
  ⟨h, rfl, rfl, rfl, rfl⟩

theorem cacheSame_modify (st0 st : LeaseCacheSt) (k : GoString) (f : LeaseEntry → LeaseEntry)
    (hli : ∀ e, (f e).li = e.li) (h : CacheSame st0 st) : CacheSame st0 (st.modify k f) := by
  obtain ⟨hwf, hi, hr, hl, he⟩ := h
  have ho := modify_other k f st
  refine ⟨modify_wf k f st hli hwf, ?_, ?_, ?_, ?_⟩
  · rw [ho.2.2.2.2.2.2, hi]
  · unfold LeaseCacheSt.readyN; rw [ho.1]; exact hr
  · rw [modify_lis k f st hli, hl]
  · rw [ho.1, he]

theorem del_fields (e : LeaseEntry) (h : Loc) (hm : HdrM) :
    (e.del h hm).li = e.li ∧ (e.del h hm).rev = e.rev ∧ (e.del h hm).lease = e.lease ∧
      (e.del h hm).acq = e.acq := by
  unfold LeaseEntry.del; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The cache's step so far in `commitToCache`**, from `st0` to `st`, as the tokens see it: each key
of the caller's went through the operations `L k` (or has no entry), the other keys' tokens still
hold. -/
def CacheFollow (γ : LeasingNames) (K : GoString → Bool) (F : GoString → Option LeaseVal) (hm : HdrM)
    (L : GoString → List OpFull) (st0 st : LeaseCacheSt) : Prop :=
  ∀ k ∈ γ.keys,
    (K k = true → KeyOk st0 k (F k) → ∃ v', KeyOk st k v' ∧ tokOps hm k (L k) (F k) v') ∧
    (K k = false → ∀ v, KeyOk st0 k v → KeyOk st k v)

theorem cacheFollow_refl (γ : LeasingNames) (K : GoString → Bool) (F : GoString → Option LeaseVal)
    (hm : HdrM) (st0 : LeaseCacheSt) : CacheFollow γ K F hm (fun _ => []) st0 st0 :=
  fun k _ => ⟨fun _ h => ⟨F k, h, tokOps_nil hm k (F k)⟩, fun _ _ h => h⟩

/-- The operation `o` on `k0`'s entry. -/
theorem cacheFollow_modify {γ : LeasingNames} {K : GoString → Bool}
    {F : GoString → Option LeaseVal} {hm : HdrM} {L : GoString → List OpFull}
    {st0 st : LeaseCacheSt} (h : CacheFollow γ K F hm L st0 st) (k0 : GoString) (o : OpFull)
    (f : LeaseEntry → LeaseEntry) (hK : k0 ∈ γ.keys → K k0 = true)
    (hf : ∀ e, (f e).val = e.val.op hm k0 o) :
    CacheFollow γ K F hm (fun k => if k = k0 then L k ++ [o] else L k) st0 (st.modify k0 f) := by
  intro k hk
  by_cases hkk : k = k0
  · subst hkk
    refine ⟨fun hKk h0 => ?_, fun hKk => by rw [hK hk] at hKk; cases hKk⟩
    obtain ⟨v1, hv1, ht⟩ := (h k hk).1 hKk h0
    obtain ⟨v2, hv2, ht2⟩ := keyOk_modify k f (fun w => w.op hm k o) hf
      (fun w => (w.op_fields hm k o).1) st hv1
    exact ⟨v2, hv2, by simpa using tokOps_snoc ht ht2⟩
  · refine ⟨fun hKk h0 => ?_, fun hKk v h0 =>
      keyOk_modify_ne (Ne.symm hkk) f st ((h k hk).2 hKk v h0)⟩
    obtain ⟨v1, hv1, ht⟩ := (h k hk).1 hKk h0
    exact ⟨v1, keyOk_modify_ne (Ne.symm hkk) f st hv1, by simpa [hkk] using ht⟩

/-- An operation that changes no entry: it does not touch the key, or the key has none. -/
theorem cacheFollow_skip {γ : LeasingNames} {K : GoString → Bool} {F : GoString → Option LeaseVal}
    {hm : HdrM} {L L' : GoString → List OpFull} {st0 st : LeaseCacheSt}
    (h : CacheFollow γ K F hm L st0 st)
    (hs : ∀ k, L' k = L k ∨ ∃ o, L' k = L k ++ [o] ∧ (¬ opTouches k o ∨ st.entries !! k = none)) :
    CacheFollow γ K F hm L' st0 st := by
  intro k hk
  refine ⟨fun hKk h0 => ?_, (h k hk).2⟩
  obtain ⟨v1, hv1, ht⟩ := (h k hk).1 hKk h0
  rcases hs k with hs | ⟨o, hs, hn | hn⟩
  · exact ⟨v1, hv1, by rw [hs]; exact ht⟩
  · refine ⟨v1, hv1, ?_⟩
    rw [hs]
    refine tokOps_snoc ht ?_
    cases v1 with
    | none => exact Or.inl rfl
    | some w => exact Or.inr ⟨w, rfl, by unfold LeaseVal.op; rw [ite_eq_right hn]⟩
  · exact ⟨none, keyOk_none hn, Or.inl rfl⟩

/-- The operations each key went through while a range delete `o` visits the entries' keys `ks`
(the first `i` so far), after `done`. -/
def visitOps (ks : List GoString) (done : List OpFull) (o : OpFull) (i : Nat) (k : GoString) :
    List OpFull :=
  if k ∈ ks.take i then done ++ [o] else done

theorem visitOps_succ {ks : List GoString} {i : Nat} {kk : GoString} (hk : ks[i]? = some kk)
    (hn : ks.Nodup) (done : List OpFull) (o : OpFull) :
    visitOps ks done o (i + 1) =
      fun k => if k = kk then visitOps ks done o i k ++ [o] else visitOps ks done o i k := by
  have hnot : kk ∉ ks.take i := by
    intro hm
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hm
    have hj' : j < i := by simp at hj; omega
    have h1 : ks[j]? = some kk := by
      rw [← he, List.getElem_take]; exact List.getElem?_eq_getElem _
    have hi : i < ks.length := by
      rcases Nat.lt_or_ge i ks.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hk; cases hk
    have := (List.getElem?_inj (by omega) hn).1 (h1.trans hk.symm)
    omega
  funext k
  unfold visitOps
  rw [List.take_add_one, hk]
  by_cases h : k = kk
  · subst h; simp [hnot]
  · simp [h]

theorem LeaseVal.op_del (hm : HdrM) (k : GoString) (w : LeaseVal) {o : OpFull} (h : o.t = W64 3)
    (ht : opTouches k o) : w.op hm k o = w.del hm := by
  unfold LeaseVal.op
  rw [ite_eq_left ht, ite_eq_right (by rw [h]; decide)]

theorem lis_none {st : LeaseCacheSt} {k : GoString} (h : st.lis !! k = none) :
    st.entries !! k = none := by
  unfold LeaseCacheSt.lis at h
  rw [GMap.lookup_fmap] at h
  cases he : st.entries !! k with
  | none => rfl
  | some e => rw [he] at h; cases h

theorem runOps_length (r : w64) : ∀ (ops : List TxnOp) (s : List EtcdKv),
    (runOps r s ops).2.length = ops.length
  | [], s => by simp [runOps]
  | op :: ops, s => by simp [runOps, runOps_length r ops]

theorem chosenL_leaves : ∀ (os : List OpFull) (rs : List TxnOpResult), rs.length = os.length →
    OpT.chosenL (os.map OpT.leaf) rs = os
  | [], _, _ => by simp [OpT.chosenL]
  | o :: os, [], h => by simp at h
  | o :: os, r :: rs, h => by
    simp only [List.map_cons, OpT.chosenL, OpT.chosen]
    rw [chosenL_leaves os rs (by simpa using h)]; rfl

/-- The operations that ran of the user's transaction, sent nested: its chosen branch. -/
theorem userTxn_chosen (r : w64) (s : List EtcdKv) (ms : List CmpModel) (tos eos : List OpFull)
    (tops eops : List TxnOp) (ht : tos.mapM txnOpOf = some tops) (he : eos.mapM txnOpOf = some eops) :
    OpT.chosenL [OpT.txn OpFull.txnInit ms (tos.map OpT.leaf) (eos.map OpT.leaf)]
      [TxnOpResult.txn (runTxn r s ⟨ms, tops, eops⟩).1 (runTxn r s ⟨ms, tops, eops⟩).2.2] =
      if (runTxn r s ⟨ms, tops, eops⟩).1 = true then tos else eos := by
  have h1 : tops.length = tos.length := by
    simpa using (congrArg List.length (mapM_txnOpOf tos tops ht)).symm
  have h2 : eops.length = eos.length := by
    simpa using (congrArg List.length (mapM_txnOpOf eos eops he)).symm
  cases hok : (runTxn r s ⟨ms, tops, eops⟩).1
  · have hl : (runTxn r s ⟨ms, tops, eops⟩).2.2.length = eos.length := by
      have : ms.all (cmpHolds s) = false := hok
      simp only [runTxn, this, TxnModel.branch, Bool.false_eq_true, ↓reduceIte, runOps_length, h2]
    simp [OpT.chosenL, OpT.chosen, chosenL_leaves eos _ hl]
  · have hl : (runTxn r s ⟨ms, tops, eops⟩).2.2.length = tos.length := by
      have : ms.all (cmpHolds s) = true := hok
      simp only [runTxn, this, TxnModel.branch, ↓reduceIte, runOps_length, h1]
    simp [OpT.chosenL, OpT.chosen, chosenL_leaves tos _ hl]

/-- A nested transaction of a transaction's operations runs as the transaction. -/
theorem applyTxnOp_txn (r : w64) (s : List EtcdKv) (m : TxnModel) :
    applyTxnOp r s (.txn m.cmps m.thenOps m.elseOps) =
      ((runTxn r s m).2.1, .txn (runTxn r s m).1 (runTxn r s m).2.2) := by
  unfold runTxn TxnModel.branch
  simp only [applyTxnOp]
  split <;> rename_i h <;> simp [h]

/-- `txnOpOf` never gives a nested transaction. -/
theorem txnOpOf_not_txn {o : OpFull} {op : TxnOp} (h : txnOpOf o = some op) :
    ∀ cs ts es, op ≠ .txn cs ts es := by
  intro cs ts es heq
  subst heq
  unfold txnOpOf at h
  repeat (first | (split at h) | (simp at h))

theorem mapM_txnOpOf_not_txn : ∀ (os : List OpFull) (ops : List TxnOp),
    os.mapM txnOpOf = some ops → ∀ op ∈ ops, ∀ cs ts es, op ≠ .txn cs ts es
  | [], ops, h => by simp at h; subst h; simp
  | o :: os, ops, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases h1 : txnOpOf o with
    | none => simp [h1] at h
    | some a =>
      cases h2 : os.mapM txnOpOf with
      | none => simp [h1, h2] at h
      | some l =>
        simp [h1, h2] at h
        subst h
        intro op hop
        simp only [List.mem_cons] at hop
        rcases hop with rfl | hop
        · exact txnOpOf_not_txn h1
        · exact mapM_txnOpOf_not_txn os l h2 op hop

/-- The outer transaction of `serverTxn`, when its comparisons held: the user's transaction ran. -/
theorem runTxn_outer (r : w64) (s : List EtcdKv) (m : TxnModel) (ms : List CmpModel)
    (fb : List TxnOp)
    (h : (runTxn r s { cmps := ms, thenOps := [.txn m.cmps m.thenOps m.elseOps], elseOps := fb }).1 = true) :
    (runTxn r s { cmps := ms, thenOps := [.txn m.cmps m.thenOps m.elseOps], elseOps := fb }).2.1 =
        (runTxn r s m).2.1 ∧
    (runTxn r s { cmps := ms, thenOps := [.txn m.cmps m.thenOps m.elseOps], elseOps := fb }).2.2 =
        [.txn (runTxn r s m).1 (runTxn r s m).2.2] ∧
    txnWrote (runTxn r s { cmps := ms, thenOps := [.txn m.cmps m.thenOps m.elseOps], elseOps := fb }).2.2 =
        txnWrote (runTxn r s m).2.2 := by
  have h' : ms.all (cmpHolds s) = true := h
  have e : (runTxn r s { cmps := ms, thenOps := [.txn m.cmps m.thenOps m.elseOps], elseOps := fb }) =
      (true, (runTxn r s m).2.1, [.txn (runTxn r s m).1 (runTxn r s m).2.2]) := by
    unfold runTxn
    simp only [h', TxnModel.branch, ↓reduceIte, runOps]
    have := applyTxnOp_txn r s m
    simp only [runTxn, TxnModel.branch] at this
    rw [this]
  rw [e]
  refine ⟨rfl, rfl, ?_⟩
  simp [txnWrote, TxnOpResult.wrote, TxnOpResult.wroteL_eq]

/-! ### The size of `serverTxn`'s transaction (`LTxnBuild.sizeOk`) -/

/-- A plain operation's `TxnOp` keeps its strings, and is one node. -/
theorem txnOpOf_bytesLe {N : Nat} {o : OpFull} {op : TxnOp} (h : txnOpOf o = some op)
    (hs : OpShape N N N o) : op.bytesLe N ∧ op.nodes = 1 := by
  obtain ⟨h1, h2, h3⟩ := hs
  unfold txnOpOf at h
  repeat' (first | (split at h) | (simp only [Option.some.injEq, reduceCtorEq] at h))
  all_goals (subst h; refine ⟨?_, by rw [TxnOp.nodes]; simp⟩; rw [TxnOp.bytesLe]; omega)

theorem mapM_txnOpOf_mem : ∀ (os : List OpFull) (ops : List TxnOp),
    os.mapM txnOpOf = some ops → ops.length = os.length ∧ ∀ op ∈ ops, ∃ o ∈ os, txnOpOf o = some op
  | [], ops, h => by simp at h; subst h; simp
  | o :: os, ops, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases h1 : txnOpOf o with
    | none => simp [h1] at h
    | some a =>
      cases h2 : os.mapM txnOpOf with
      | none => simp [h1, h2] at h
      | some l =>
        simp [h1, h2] at h
        subst h
        obtain ⟨hl, hm⟩ := mapM_txnOpOf_mem os l h2
        refine ⟨by simp [hl], ?_⟩
        intro op hop
        simp only [List.mem_cons] at hop
        rcases hop with rfl | hop
        · exact ⟨o, List.mem_cons_self .., h1⟩
        · obtain ⟨o', ho', h'⟩ := hm op hop
          exact ⟨o', List.mem_cons_of_mem _ ho', h'⟩

theorem sum_map_one {α : Type} : ∀ l : List α, (l.map (fun _ => (1 : Nat))).sum = l.length
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_one l]; omega

theorem nodes_sum_of_plain (os : List OpFull) (ops : List TxnOp) (N : Nat)
    (h : os.mapM txnOpOf = some ops) (hs : ∀ o ∈ os, OpShape N N N o) :
    (ops.map TxnOp.nodes).sum = os.length ∧ ∀ op ∈ ops, op.bytesLe N := by
  obtain ⟨hl, hm⟩ := mapM_txnOpOf_mem os ops h
  have hb : ∀ op ∈ ops, op.bytesLe N ∧ op.nodes = 1 := by
    intro op hop
    obtain ⟨o, ho, h'⟩ := hm op hop
    exact txnOpOf_bytesLe h' (hs o ho)
  refine ⟨?_, fun op hop => (hb op hop).1⟩
  rw [← hl]
  have : ops.map TxnOp.nodes = ops.map (fun _ => 1) :=
    List.map_congr_left (fun op hop => (hb op hop).2)
  rw [this, sum_map_one]

/-- The operations of a transaction within `LTxnBuild.sizeOk` have keys and range ends of at most
`2 ^ 27` bytes (what `guardRanges` takes). -/
theorem LTxnBuild.sizeOk_ops {pfx : GoString} {b : LTxnBuild} (h : b.sizeOk pfx) :
    ∀ o ∈ b.thenOs ++ b.elseOs, o.key.length ≤ 2 ^ 27 ∧ o.base.rangeEnd.length ≤ 2 ^ 27 := by
  intro o ho
  obtain ⟨N, -, hs, hb⟩ := h
  obtain ⟨h1, h2, -⟩ := hs o ho
  have hn : 1 ≤ b.thenOs.length + b.elseOs.length := by
    have : 0 < (b.thenOs ++ b.elseOs).length := List.length_pos_of_mem ho
    simp only [List.length_append] at this; omega
  have : 6 * (3 * (pfx.length + N) + 256) ≤ 2 ^ 30 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hb
  omega

/-- **`serverTxn`'s transaction fits a gRPC message**: the guards `ms` (at most three per
operation) and the fallback gets `fos` (at most one per operation) on the operations' prefixed keys
and range ends, and the user's transaction nested, of a transaction within `LTxnBuild.sizeOk`. -/
theorem serverTxn_sizeOk (pfx : GoString) (b : LTxnBuild) (tops eops : List TxnOp)
    (ms : List CmpModel) (fos : List OpFull) (hsz : b.sizeOk pfx)
    (Ht : b.thenOps = some tops) (He : b.elseOps = some eops)
    (hms : ms.length ≤ 3 * (b.thenOs ++ b.elseOs).length ∧
      ∀ c ∈ ms, guardOf pfx (b.thenOs ++ b.elseOs) c.key c.rangeEnd c.val)
    (hfos : fos.length ≤ (b.thenOs ++ b.elseOs).length ∧
      ∀ f ∈ fos, guardOf pfx (b.thenOs ++ b.elseOs) f.key f.base.rangeEnd f.val) :
    txnSizeOk (TxnModel.mk ms [TxnOp.txn b.cmps tops eops] (fos.map TxnOp.get)) := by
  obtain ⟨N, hc, hs, hb⟩ := hsz
  have hs' : ∀ o ∈ b.thenOs ++ b.elseOs, OpShape (pfx.length + N) (pfx.length + N)
      (pfx.length + N) o := by
    intro o ho; obtain ⟨g1, g2, g3⟩ := hs o ho; exact ⟨by omega, by omega, by omega⟩
  have hts := fun o ho => hs' o (List.mem_append_left b.elseOs ho)
  have hes := fun o ho => hs' o (List.mem_append_right b.thenOs ho)
  obtain ⟨htn, htb⟩ := nodes_sum_of_plain b.thenOs tops _ Ht hts
  obtain ⟨hen, heb⟩ := nodes_sum_of_plain b.elseOs eops _ He hes
  have hg : ∀ k e v, guardOf pfx (b.thenOs ++ b.elseOs) k e v →
      k.length ≤ pfx.length + N ∧ e.length ≤ pfx.length + N ∧ v.length ≤ pfx.length + N := by
    intro k e v ⟨o, ho, h1, h2, h3⟩
    obtain ⟨g1, g2, g3⟩ := hs o ho
    subst h3; simp only [List.length_nil]; omega
  apply txnSizeOk_of_bounds (N := pfx.length + N)
      (M := 5 * (b.cmps.length + b.thenOs.length + b.elseOs.length) + 1)
  · refine ⟨?_, ?_, ?_⟩
    · intro c hcm
      exact hg _ _ _ (hms.2 c hcm)
    · intro op hop
      simp only [List.mem_singleton] at hop
      subst hop
      rw [TxnOp.bytesLe_txn]
      refine ⟨?_, htb, heb⟩
      intro c hcm
      obtain ⟨g1, g2, g3⟩ := hc c hcm
      exact ⟨by omega, by omega, by omega⟩
    · intro op hop
      simp only [List.mem_map] at hop
      obtain ⟨f, hf, rfl⟩ := hop
      rw [TxnOp.bytesLe]
      exact hg _ _ _ (hfos.2 f hf)
  · simp only [TxnModel.nodes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      TxnOp.nodes_txn, htn, hen, List.map_map]
    have : (fos.map (TxnOp.nodes ∘ TxnOp.get)).sum = fos.length := by
      have : fos.map (TxnOp.nodes ∘ TxnOp.get) = fos.map (fun _ => 1) :=
        List.map_congr_left (fun _ _ => by simp [TxnOp.nodes])
      rw [this, sum_map_one]
    rw [this]
    have := hms.1; have := hfos.1
    simp only [List.length_append] at *
    omega
  · exact hb


end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]

/-- A transaction being built has operations a transaction can run. -/
theorem ownTxnLeasing_ops (txn lkv : Loc) (γ : LeasingNames) (pfx : GoString)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (b : LTxnBuild) :
    ownTxnLeasing txn lkv γ pfx ctx cs b ⊢
      ⌜∃ tops eops, b.thenOps = some tops ∧ b.elseOps = some eops⌝ := by
  unfold ownTxnLeasing
  iintro ⟨%t, %B, %csl, %tsl, %esl, %tops, %eops, -, -, -, -, -, -, -, -, -, -, -, -, -, -, %h⟩
  ipureintro; exact ⟨tops, eops, h⟩

/-- **Reading a transaction being built**: its fields (owned), what they hold (read-only, the
slices' elements and the KV), and the way back. -/
theorem ownTxnLeasing_acc (txn lkv : Loc) (γ : LeasingNames) (pfx : GoString)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (b : LTxnBuild) :
    ownTxnLeasing txn lkv γ pfx ctx cs b ⊢ ∃ (csl tsl esl : GoSlice) (tops eops : List TxnOp),
      structFieldRef txnLeasing go!"lkv" txn ↦ lkv ∗
      structFieldRef txnLeasing go!"ctx" txn ↦ GoInterface.ok ctx ∗
      structFieldRef txnLeasing go!"cs" txn ↦ csl ∗
      structFieldRef txnLeasing go!"opst" txn ↦ tsl ∗
      structFieldRef txnLeasing go!"opse" txn ↦ esl ∗
      □ (isLeasingKV lkv γ pfx ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
        cmpsSetAt csl b.cmps ∗
        opsAt tsl b.thenOs ∗ opsAt esl b.elseOs) ∗
      ⌜b.thenOps = some tops ∧ b.elseOps = some eops⌝ ∗
      (structFieldRef txnLeasing go!"lkv" txn ↦ lkv -∗
        structFieldRef txnLeasing go!"ctx" txn ↦ GoInterface.ok ctx -∗
        structFieldRef txnLeasing go!"cs" txn ↦ csl -∗
        structFieldRef txnLeasing go!"opst" txn ↦ tsl -∗
        structFieldRef txnLeasing go!"opse" txn ↦ esl -∗ ownTxnLeasing txn lkv γ pfx ctx cs b) := by
  unfold ownTxnLeasing
  iintro ⟨%t, %B, %csl, %tsl, %esl, %tops, %eops, Ht, HB, #HBs, Hl, #Hlkv, Hc, #Hctx, #HctxC, Hcs, Hcso,
    Hts, Htso, Hes, Heso, %Hops⟩
  iexists csl, tsl, esl, tops, eops
  iframe Hl Hc Hcs Hts Hes
  unfold cmpsOwn opsOwn
  icases Hcso with ⟨%cvs, #Hcv, Hccap, %Hcl, #Hcall⟩
  icases Htso with ⟨%tvs, #Htv, Htcap, %Htl, #Htall⟩
  icases Heso with ⟨%evs, #Hev, Hecap, %Hel, #Heall⟩
  isplitr
  · imodintro
    iframe #
    unfold cmpsSetAt opsAt
    isplitr
    · iexists cvs; iframe #; ipureintro; exact Hcl
    isplitr
    · iexists tvs; iframe #; ipureintro; exact Htl
    · iexists evs; iframe #; ipureintro; exact Hel
  isplitr
  · ipureintro; exact Hops
  iintro Hl Hc Hcs Hts Hes
  iexists t, B, csl, tsl, esl, tops, eops
  iframe
  iframe #
  ipureintro; exact ⟨Hcl, Htl, Hel, Hops⟩

/-- Plain operations' trees do not depend on the capacity flag. -/
theorem opListAtC_leaves_true : ∀ (vs : List go_etcd_io.etcd.client.v3.Op) (os : List OpFull),
    opListAtC (GF := GF) false vs (os.map OpT.leaf) ⊢ opListAtC true vs (os.map OpT.leaf)
  | [], [] => by simp only [List.map_nil, opListAtC]; iintro -; itrivial
  | v :: vs, o :: os => by
    simp only [List.map_cons, opListAtC, opTAtC]
    iintro ⟨H1, H2⟩
    iframe H1
    iapply opListAtC_leaves_true vs os $$ H2
  | [], _ :: _ => by simp only [List.map_cons, opListAtC]; iintro H; iexact H
  | _ :: _, [] => by simp only [List.map_nil, opListAtC]; iintro H; iexact H

/-- Plain operations as the trees `gatherOps` takes. -/
theorem opsAt_gather (sl : GoSlice) (os : List OpFull) (ops : List TxnOp)
    (h : os.mapM txnOpOf = some ops) :
    opsAt (GF := GF) sl os ⊢ ∃ vs, sl ↦*□ vs ∗ opListAtC true vs (os.map OpT.leaf) := by
  iintro H
  ihave H := opsAt_leaves sl os ops (mapM_txnOpOf os ops h) $$ H
  unfold opsTAt
  icases H with ⟨%vs, #Hs, #Hl⟩
  iexists vs
  iframe Hs
  iapply opListAtC_leaves_true $$ Hl

/-- Two slices' worth of operations, concatenated. -/
theorem opsAt_app (sl : GoSlice) (vs1 vs2 : List go_etcd_io.etcd.client.v3.Op)
    (os1 os2 : List OpFull) (h1 : vs1.length = os1.length) (h2 : vs2.length = os2.length) :
    sl ↦*□ (vs1 ++ vs2) ∗
      (□ ∀ (i : Nat) (v : go_etcd_io.etcd.client.v3.Op) (o : OpFull), ⌜vs1[i]? = some v⌝ -∗
        ⌜os1[i]? = some o⌝ -∗ opFullAt v o) ∗
      (□ ∀ (i : Nat) (v : go_etcd_io.etcd.client.v3.Op) (o : OpFull), ⌜vs2[i]? = some v⌝ -∗
        ⌜os2[i]? = some o⌝ -∗ opFullAt v o) ⊢ opsAt (GF := GF) sl (os1 ++ os2) := by
  iintro ⟨#Hs, #H1, #H2⟩
  unfold opsAt
  iexists vs1 ++ vs2
  iframe Hs
  isplitr
  · ipureintro; simp [h1, h2]
  imodintro
  iintro %i %v %o %Hv %Ho
  by_cases hi : i < vs1.length
  · rw [List.getElem?_append_left hi] at Hv
    rw [List.getElem?_append_left (by omega)] at Ho
    iapply H1 $$ %i %v %o %Hv %Ho
  · rw [List.getElem?_append_right (by omega)] at Hv
    rw [List.getElem?_append_right (by omega)] at Ho
    rw [h1] at Hv
    iapply H2 $$ %(i - os1.length) %v %o %Hv %Ho

/-- The leasing KV's cache. -/
theorem isLeasingKV_cache (lkv : Loc) (γ : LeasingNames) (pfx : GoString) :
    isLeasingKV (GF := GF) lkv γ pfx ⊢ lkvCache lkv γ pfx := by
  unfold isLeasingKV
  iintro ⟨%cl, %kv, %ctx, %cs, %cancel, %osl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Hc, -⟩
  iexact Hc

/-- The leasing KV's client `KV`, with its transactions, and its prefix. -/
theorem isLeasingKV_kv (lkv : Loc) (γ : LeasingNames) (pfx : GoString) :
    isLeasingKV (GF := GF) lkv γ pfx ⊢ ∃ kv : GoInterfaceOk,
      structFieldRef leasingKV go!"kv" lkv ↦□ GoInterface.ok kv ∗ 
      isEtcdTxnKVOn kv [] (leasing.leasingOwn pfx) ∗
      structFieldRef leasingKV go!"pfx" lkv ↦□ pfx ∗ ⌜pfx ≠ [] ∧ pfx.length ≤ 2 ^ 26⌝ := by
  unfold isLeasingKV
  iintro ⟨%cl, %kv, %ctx, %cs, %cancel, %osl, %Hp, -, #Hkv, #Hpfx, -, -, -, -, -, #Htxn, -⟩
  iexists kv
  iframe #
  ipureintro; exact Hp

/-- What leasing sends of its own, anyone may send. -/
theorem isLeasingKV_sends (lkv : Loc) (γ : LeasingNames) (pfx : GoString) :
    isLeasingKV (GF := GF) lkv γ pfx ⊢ lkvSends lkv (leasing.leasingOwn pfx) := by
  iintro #H
  ihave ⟨%kv, #Hkv, #Htxn, -⟩ := isLeasingKV_kv $$ H
  unfold lkvSends
  iexists kv
  iframe #

/-- **A transaction that anyone may send needs no resource**; the caller's tokens may be what makes
it one (`tokGuard`). -/
theorem commitRight_sends (lkv : Loc) (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool)
    (F : GoString → Option LeaseVal) (b : LTxnBuild) (T : TxnModel → Prop)
    (h : ∀ tops eops t, b.thenOps = some tops → b.elseOps = some eops →
      leasing.isServerTxnOf pfx (tokGuard γ K F) (b.model tops eops) t → T t) :
    lkvSends (GF := GF) lkv T ⊢
      commitRight lkv γ pfx K F b iprop(True) (fun _ _ => iprop(True)) := by
  unfold lkvSends commitRight
  iintro ⟨%kv, #Hkv, #Htxn⟩
  iexists shapeRight T
  isplitl
  · unfold lkvCommits
    iexists kv
    iframe Hkv
    iapply isEtcdTxnKVOn_right $$ Htxn
  isplitl
  · itrivial
  iintro !> %tops %eops %t %ht -
  unfold shapeRight
  isplitl
  · ipureintro; exact h tops eops t ht.1 ht.2.1 ht.2.2
  iintro %r %s
  split <;> itrivial

/-- A plain operation's response, nested or not, is `txnOpRespAt`'s. -/
theorem txnOpRespN_flat1 (p : Loc) (op : TxnOp) (res : TxnOpResult)
    (h : ∀ cs ts es, op ≠ .txn cs ts es) :
    txnOpRespN (GF := GF) p op res ⊢ txnOpRespAt p op res := by
  cases op with
  | txn cs ts es => exact absurd rfl (h cs ts es)
  | _ => unfold txnOpRespN; exact .rfl

/-- The responses of plain operations, in `txnRespAt`'s form. -/
theorem txnOpsRespN_flat : ∀ (ps : List Loc) (ops : List TxnOp) (rs : List TxnOpResult),
    (∀ op ∈ ops, ∀ cs ts es, op ≠ .txn cs ts es) →
    txnOpsRespN (GF := GF) ps ops rs ⊢ ⌜ps.length = ops.length ∧ rs.length = ops.length⌝ ∗
      □ ∀ (i : Nat) (p : Loc) (op : TxnOp) (res : TxnOpResult), ⌜ps[i]? = some p⌝ -∗
        ⌜ops[i]? = some op⌝ -∗ ⌜rs[i]? = some res⌝ -∗ txnOpRespAt p op res
  | [], [], [], _ => by
    iintro -
    isplitr
    · ipureintro; simp
    imodintro
    iintro %i %p %op %res %hp
    simp at hp
  | p :: ps, op :: ops, r :: rs, h => by
    simp only [txnOpsRespN]
    iintro ⟨#H1, #H2⟩
    ihave ⟨%hl, #Hall⟩ := txnOpsRespN_flat ps ops rs (fun op' hop => h op' (List.mem_cons_of_mem _ hop)) $$ H2
    ihave #H1' := txnOpRespN_flat1 p op r (h op List.mem_cons_self) $$ H1
    isplitr
    · ipureintro; simp [hl.1, hl.2]
    imodintro
    iintro %i %p' %op' %res' %hp %ho %hr
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hp ho hr
      subst hp ho hr
      iexact H1'
    · simp only [List.getElem?_cons_succ] at hp ho hr
      iapply Hall $$ %i %p' %op' %res' %hp %ho %hr
  | [], [], _ :: _, _ => by simp only [txnOpsRespN]; iintro H; iexfalso; iexact H
  | [], _ :: _, _, _ => by simp only [txnOpsRespN]; iintro H; iexfalso; iexact H
  | _ :: _, [], _, _ => by simp only [txnOpsRespN]; iintro H; iexfalso; iexact H
  | _ :: _, _ :: _, [], _ => by simp only [txnOpsRespN]; iintro H; iexfalso; iexact H

/-- An owned key-value, read-only. -/
theorem cachedKvOwn_kvValAt_c (c : CachedKv) :
    cachedKvOwn (GF := GF) c (DFrac.own 1) ⊢ |==> kvValAt c.p c.kv := by
  haveI := (cachedKvOwn_dfractional (GF := GF) c).dfractional_persistent
  iintro H
  imod (cachedKvOwn_dfractional c).dfractional_persist (DFrac.own 1) $$ H with #H
  imodintro
  unfold cachedKvOwn kvValAt
  icases H with ⟨-, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8⟩
  iexists c.keySl, c.valSl
  iframe #

theorem cachedKvOwns_kvPtrsAt : ∀ (cs : List CachedKv),
    ([∗list] c ∈ cs, cachedKvOwn (GF := GF) c (DFrac.own 1)) ⊢
      |==> kvPtrsAt (cs.map CachedKv.p) (cs.map CachedKv.kv)
  | [] => by
    iintro -
    imodintro
    unfold kvPtrsAt
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %p %v %hp
    simp at hp
  | c :: cs => by
    iintro ⟨H1, H2⟩
    imod cachedKvOwn_kvValAt_c c $$ H1 with #H1
    imod cachedKvOwns_kvPtrsAt cs $$ H2 with H2
    unfold kvPtrsAt
    icases H2 with ⟨%hl, #Hall⟩
    imodintro
    isplitr
    · ipureintro; simp [hl]
    imodintro
    iintro %i %p %v %hp %hv
    rcases i with _ | i
    · simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hp hv
      subst hp hv
      iexact H1
    · simp only [List.map_cons, List.getElem?_cons_succ] at hp hv
      iapply Hall $$ %i %p %v %hp %hv

/-- The owned responses of the fallback gets, read-only (`revokeFallback`'s premise), with a bound
`n` on the keys of the gets' selections bounding the keys they list. -/
theorem fallbackResps_ro (n : Nat) : ∀ (ps : List Loc) (fos : List OpFull) (rs : List TxnOpResult),
    (∀ x ∈ rs, ∀ sel c, x = .range sel c → ∀ w ∈ sel, w.key.length ≤ n) →
    txnOpsRespOwn (GF := GF) ps (fos.map TxnOp.get) rs ⊢
      |==> ∃ kvss : List (List EtcdKv), ⌜ps.length = kvss.length⌝ ∗
        ⌜∀ kvs ∈ kvss, ∀ v ∈ kvs, v.key.length ≤ n⌝ ∗
        [∗list] i ↦ p ∈ ps, ∃ kvs, ⌜kvss[i]? = some kvs⌝ ∗ rangeKvsRO p kvs
  | [], [], [], _ => by
    iintro -
    imodintro
    iexists []
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; simp
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | p :: ps, o :: fos, r :: rs, hrs => by
    simp only [List.map_cons, txnOpsRespOwn]
    iintro ⟨H1, H2⟩
    imod fallbackResps_ro n ps fos rs (fun x hx => hrs x (List.mem_cons_of_mem _ hx)) $$ H2
      with ⟨%kvss, %hl, %hk, H2⟩
    cases r with
    | range sel c =>
      simp only [txnOpRespOwn]
      icases H1 with ⟨%hp, %w, %rr, #Hu, #Hw, %hrr, H1⟩
      unfold rangeRespOwn rangeBodyOwn
      icases H1 with ⟨%h, -, %sl, %cs, %more, Hk, Hsl, -, Hcs, %Hok, -, -⟩
      ipersist Hk
      imod ownSlice_persist $$ Hsl with #Hsl
      imod cachedKvOwns_kvPtrsAt cs $$ Hcs with #Hcs
      imodintro
      iexists (cs.map CachedKv.kv) :: kvss
      isplitr
      · ipureintro; simp [hl]
      isplitr
      · ipureintro
        intro kvs hkvs
        rcases List.mem_cons.1 hkvs with rfl | hkvs
        · exact rangeKvsOk_keys Hok (hrs _ List.mem_cons_self sel c rfl)
        · exact hk kvs hkvs
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iexists cs.map CachedKv.kv
        isplitr
        · ipureintro; rfl
        unfold rangeKvsRO
        iexists w, rr, sl, cs.map CachedKv.p
        iframe #
        ipureintro; exact ⟨hp, hrr⟩
      iapply BigSepL.bigSepL_mono ?_ $$ H2
      intro i p' _
      iintro ⟨%kvs, %hk, H⟩
      iexists kvs
      iframe
      ipureintro; simpa using hk
    | _ => simp only [txnOpRespOwn]; iexfalso; iexact H1
  | [], [], _ :: _, _ => by simp only [List.map_nil, txnOpsRespOwn]; iintro H; iexfalso; iexact H
  | [], _ :: _, _, _ => by simp only [List.map_cons, txnOpsRespOwn]; iintro H; iexfalso; iexact H
  | _ :: _, [], _, _ => by simp only [List.map_nil, txnOpsRespOwn]; iintro H; iexfalso; iexact H
  | _ :: _, _ :: _, [], _ => by simp only [List.map_cons, txnOpsRespOwn]; iintro H; iexfalso; iexact H

/-- A run of gets leaves the state and selects from it. -/
theorem runOps_gets (r : w64) (s : List EtcdKv) : ∀ fos : List OpFull,
    runOps r s (fos.map TxnOp.get) = (s, fos.map fun o => .range (rangeSel s o) (rangeIn s o).length)
  | [] => by simp [runOps]
  | o :: fos => by simp [runOps, applyTxnOp, runOps_gets r s fos]

/-- The gets' selections have the state's keys. -/
theorem runOps_gets_keys (r : w64) (s : List EtcdKv) (fos : List OpFull) (n : Nat)
    (hs : ∀ w ∈ s, w.key.length ≤ n) :
    ∀ x ∈ (runOps r s (fos.map TxnOp.get)).2, ∀ sel c, x = .range sel c →
      ∀ w ∈ sel, w.key.length ≤ n := by
  rw [runOps_gets]
  intro x hx sel c hxe w hw
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hx
  cases hxe
  unfold rangeSel rangeIn at hw
  exact hs w ((List.mem_filter.1 (List.mem_filter.1 hw).1).1)

/-- The user's transaction `OpTxn(cs, opst, opse)` as an operation tree. -/
theorem userTxn_tree (uv : go_etcd_io.etcd.client.v3.Op) (ms : List CmpModel) (tsl esl : GoSlice)
    (tos eos : List OpFull) (tops eops : List TxnOp)
    (ht : tos.mapM txnOpOf = some tops) (he : eos.mapM txnOpOf = some eops)
    (hs : uv.thenOps' = tsl ∧ uv.elseOps' = esl) :
    opFullAt (GF := GF) uv OpFull.txnInit ∗ cmpsAt uv.cmps' ms ∗ opsAt tsl tos ∗ opsAt esl eos ⊢
      opTAtC false uv (.txn OpFull.txnInit ms (tos.map OpT.leaf) (eos.map OpT.leaf)) := by
  iintro ⟨#H1, #H2, #H3, #H4⟩
  ihave #H3' := opsAt_leaves tsl tos tops (mapM_txnOpOf tos tops ht) $$ H3
  ihave #H4' := opsAt_leaves esl eos eops (mapM_txnOpOf eos eops he) $$ H4
  unfold opsTAt
  icases H3' with ⟨%tvs, #Htv, #Htl⟩
  icases H4' with ⟨%evs, #Hev, #Hel⟩
  obtain ⟨h1, h2⟩ := hs
  unfold opTAtC
  simp only [Bool.false_eq_true, ↓reduceIte]
  iframe #
  rw [h1, h2]
  iframe #
  ipureintro; rfl

theorem userTxn_txnOps (ms : List CmpModel) (tos eos : List OpFull) (tops eops : List TxnOp)
    (ht : tos.mapM txnOpOf = some tops) (he : eos.mapM txnOpOf = some eops) :
    OpT.txnOps [.txn OpFull.txnInit ms (tos.map OpT.leaf) (eos.map OpT.leaf)] =
      some [.txn ms tops eops] := by
  simp [OpT.txnOps, OpT.txnOp, txnOps_leaves tos tops (mapM_txnOpOf tos tops ht),
    txnOps_leaves eos eops (mapM_txnOpOf eos eops he)]

end lemmas

end EtcdGrove
end Perennial

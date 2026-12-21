/-
Lean-first (no Rocq counterpart).

# txnwork: a transaction's run, the server's against the model's (kvscw, #84, 2026-12-06)

The server's run of the transaction `callTxn` sends for a generated input `x` (`srvOps` of the wire
operations `wOpsL`, nested transactions' verdicts at the start state `s0`) and the model's (`runTx`'s
loop, `runStepL`, nested verdicts on `pre = s0`'s entries) change the store alike, operation by
operation, at every depth (`run_store`): the entries of the state after the server's changes are the
model's store, and the model's "changed" flag is set exactly when the server has a change. So
(`mrunL_txn_state`), for a transaction the model does not refuse, the model's state after it is
`gstOf` of the server's (`kvOpStep`), and its output's revision and verdict are the server's. (The
results are compared by `outEqual`: `OutEqual.lean`'s `txn_outEqual`, a nested range's `More` from
`opRespRel`'s get arm.) Heap-free; a defs module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.IgnRefine

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork client
open go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-! ## Workload keys -/

/-- Every key of the state is a workload key. -/
def KeysIn (s : List EtcdKv) : Prop := ∀ v ∈ s, v.key ∈ wksL

theorem insR_mem (k : GoString) (r : VR) :
    ∀ (es : List entry) (e : entry), e ∈ insR k r es → e.key' = k ∨ e ∈ es
  | [], e, h => by
    simp only [insR, List.mem_cons, List.not_mem_nil, or_false] at h
    left; rw [h]
  | a :: es, e, h => by
    unfold insR at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · right; rw [h]; exact List.mem_cons_self
      · rcases insR_mem k r es e h with h | h
        · left; exact h
        · right; exact List.mem_cons_of_mem _ h
    · split at h
      · rcases List.mem_cons.1 h with h | h
        · left; rw [h]
        · right; exact List.mem_cons_of_mem _ h
      · rcases List.mem_cons.1 h with h | h
        · left; rw [h]
        · right; exact h

/-- A state of workload keys is small. -/
theorem keysIn_len (s : List EtcdKv) (hs : s.Pairwise etcdKvLess) (hk : KeysIn s) : s.length ≤ 1024 := by
  have := kvs_length_le_wks (s.map entOf) (keysSorted_map s hs)
    (fun e he => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he; exact hk v hv)
  simpa using this

/-! ## One operation -/

/-- **A put's change, as entries**: `putIgn` at the revision `r`. -/
theorem putStore (s : List EtcdKv) (hs : s.Pairwise etcdKvLess) (r : w64) (o : OpFull)
    (key val : GoString) (ign : w64)
    (hok : o.key = key) (hval : o.val = val) (hiv : o.ignoreValue = decide (ign &&& W64 1 ≠ W64 0)) :
    (mvcc.applyChanges r s [txn.putChangeOf o (mvcc.findKey key s)]).map entOf =
      putIgnL (s.map entOf) r key val ign := by
  simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange, txn.putChangeOf,
    putKv, hok]
  rw [map_btInsert_entOf]
  have hl2 := lookupL_map s hs key
  unfold putIgnL putL
  simp only [hl2]
  have hf' : s.find? (fun v => decide (v.key = key)) = mvcc.findKey key s := rfl
  rw [hf']
  cases hf : mvcc.findKey key s with
  | none =>
    by_cases h1 : ign &&& W64 1 = W64 0
    · simp only [hiv, h1, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
          ite_true, ite_false, txn.putValOf, Bool.false_eq_true]
      simp [setKeyL_eq_insR, entOf, kvOfE, hval, zVR]
    · simp only [hiv, h1, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
          ite_true, ite_false, txn.putValOf, Bool.false_eq_true]
      simp [setKeyL_eq_insR, entOf, kvOfE, hval, zVR]
  | some e =>
    have he : e.key = key := by
      have := List.find?_some (show s.find? (fun v => decide (v.key = key)) = some e from hf)
      simpa using this
    by_cases h1 : ign &&& W64 1 = W64 0
    · simp only [hiv, h1, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
          ite_true, ite_false, txn.putValOf, Bool.false_eq_true]
      simp [setKeyL_eq_insR, entOf, kvOfE, hval, he]
    · simp only [hiv, h1, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
          ite_true, ite_false, txn.putValOf, Bool.false_eq_true]
      simp [setKeyL_eq_insR, entOf, kvOfE, hval, he]

theorem runStepL_put (x : InM) (pre : List entry) (r : w64) (fr : Int) (acc : RunAcc) (op : TOp)
    (k1 : op.Kind' = W64 1) :
    runStepL x pre r fr acc op =
      (putIgnL acc.1 r op.Key' op.Val' op.Ign', acc.2.1 ++ [zRes (W64 1)], acc.2.2.1 ++ [op], true) := by
  unfold runStepL; rw [if_pos k1]

theorem runStepL_del (x : InM) (pre : List entry) (r : w64) (fr : Int) (acc : RunAcc) (op : TOp)
    (k2 : op.Kind' = W64 2) :
    (runStepL x pre r fr acc op).1 = (delRangeL acc.1 op.Key' op.End').1 ∧
      (runStepL x pre r fr acc op).2.2.2 =
        (acc.2.2.2 || decide (0 < sint.Z (delRangeL acc.1 op.Key' op.End').2)) := by
  unfold runStepL; rw [if_neg (by rw [k2]; decide), if_pos k2]; exact ⟨rfl, rfl⟩

theorem runStepL_get (x : InM) (pre : List entry) (r : w64) (fr : Int) (acc : RunAcc) (op : TOp)
    (k0 : op.Kind' = W64 0) :
    (runStepL x pre r fr acc op).1 = acc.1 ∧ (runStepL x pre r fr acc op).2.2.2 = acc.2.2.2 := by
  unfold runStepL; rw [if_neg (by rw [k0]; decide), if_neg (by rw [k0]; decide), if_pos k0]
  exact ⟨rfl, rfl⟩

theorem runStepL_txn (x : InM) (pre : List entry) (r : w64) (fr : Int) (acc : RunAcc) (op : TOp)
    (k3 : op.Kind' = W64 3) :
    (runStepL x pre r fr acc op).1 = (runTxL x pre acc.1 r (nodeTxL x fr (sint.Z op.Sub'))).1 ∧
      (runStepL x pre r fr acc op).2.2.2 =
        (acc.2.2.2 || (runTxL x pre acc.1 r (nodeTxL x fr (sint.Z op.Sub'))).2.2.2.1) := by
  unfold runStepL
  rw [if_neg (by rw [k3]; decide), if_neg (by rw [k3]; decide), if_neg (by rw [k3]; decide), if_pos k3]
  exact ⟨rfl, rfl⟩

theorem ite_wOpsL (x : InM) (i : Int) (c : Bool) (a b : List TOp) :
    (if c = true then wOpsL x i a else wOpsL x i b) = wOpsL x i (if c = true then a else b) := by
  split <;> rfl

/-- The statement of `run_store` for one branch. -/
def RunOk (x : InM) (s0 : List EtcdKv) (r : w64) (fr : Int) (ops : List TOp) : Prop :=
  ∀ (s : List EtcdKv) (acc : RunAcc), s.Pairwise etcdKvLess → KeysIn s → acc.1 = s.map entOf →
    (ops.foldl (runStepL x (s0.map entOf) r fr) acc).1 =
        (mvcc.applyChanges r s (txn.srvOps s0 r s (wOpsL x fr ops)).1).map entOf ∧
      (ops.foldl (runStepL x (s0.map entOf) r fr) acc).2.2.2 =
        (acc.2.2.2 || decide ((txn.srvOps s0 r s (wOpsL x fr ops)).1 ≠ [])) ∧
      KeysIn (mvcc.applyChanges r s (txn.srvOps s0 r s (wOpsL x fr ops)).1)

/-- **The model's run of a branch is the server's**, at every depth: the store, the changed flag. -/
theorem run_store (x : InM) (hx : ChkOk x) (s0 : List EtcdKv) (hs0 : s0.Pairwise etcdKvLess)
    (hl0 : leaseZ s0) (r : w64) :
    ∀ (n : Nat) (fr : Int) (ops : List TOp), brMeasure x fr ops = n → OpsIn x ops →
      RunOk x s0 r fr ops := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro fr ops hn hops
  have hsub : ∀ op ∈ ops, ∀ l : List TOp, (l = (nodeTxL x fr (sint.Z op.Sub')).thn ∨
      l = (nodeTxL x fr (sint.Z op.Sub')).els) → RunOk x s0 r (nodeTxL x fr (sint.Z op.Sub')).idx l := by
    intro op hop l hl
    have hne : ops ≠ [] := List.ne_nil_of_mem hop
    have hs := nodeTx_ops_sub x fr (sint.Z op.Sub')
    refine IH _ ?_ _ _ rfl ?_
    · rw [← hn]; exact brMeasure_lt x fr _ ops hne l hl
    · intro o ho
      rcases hl with rfl | rfl
      · exact hs o (List.mem_append_left _ ho)
      · exact hs o (List.mem_append_right _ ho)
  clear hn IH
  induction ops with
  | nil =>
    intro s acc _ hk hacc
    simp [wOpsL_nil, txn.srvOps_nil, hacc, hk, mvcc.applyChanges]
  | cons op ops ih =>
    intro s acc hs hk hacc
    have hin : ∀ o ∈ op :: ops, o ∈ allOpsL x := hops
    have hg := hx.ops op (hin op List.mem_cons_self)
    rw [wOpsL_cons x hx.ops fr op ops hin, txn.srvOps_cons, List.foldl_cons]
    -- one operation
    have hone : (runStepL x (s0.map entOf) r fr acc op).1 =
          (mvcc.applyChanges r s (txn.srvOp s0 r s (wOne x fr op)).1).map entOf ∧
        (runStepL x (s0.map entOf) r fr acc op).2.2.2 =
          (acc.2.2.2 || decide ((txn.srvOp s0 r s (wOne x fr op)).1 ≠ [])) ∧
        KeysIn (mvcc.applyChanges r s (txn.srvOp s0 r s (wOne x fr op)).1) := by
      rcases kind4 op hg with k | k | k | k
      · -- a range
        obtain ⟨e1, e2⟩ := runStepL_get x (s0.map entOf) r fr acc op k
        have hw : wOne x fr op = .get (rangeW op.Key' op.End' op.Opt') := by
          unfold wOne; rw [if_neg (by rw [k]; decide), if_neg (by rw [k]; decide), if_pos k]
        rw [e1, e2, hw]
        simp [txn.srvOp, mvcc.applyChanges, hacc, hk]
      · -- a put
        have hp := (hg.2.2.2.1 k)
        have hw : wOne x fr op = txn.putTxnOp (putWireOf (opPutModel op.Key' op.Val' (putOptsM op.Ign'))) := by
          unfold wOne; rw [if_pos k]
        rw [runStepL_put x _ r fr acc op k, hw, txn.srvOp_putTxnOp]
        have ho := putWireOf_putOpts op.Key' op.Val' op.Ign'
        have hkey : (putWireOf (opPutModel op.Key' op.Val' (putOptsM op.Ign'))).key = op.Key' := by
          rw [ho]; rfl
        rw [hkey]
        have hst := putStore s hs r (putWireOf (opPutModel op.Key' op.Val' (putOptsM op.Ign'))) op.Key'
          op.Val' op.Ign' hkey (by rw [ho]; rfl) (by rw [ho]; rfl)
        refine ⟨by rw [hst, hacc], by simp, ?_⟩
        intro v hv
        have hm : entOf v ∈ putIgnL (s.map entOf) r op.Key' op.Val' op.Ign' := by
          rw [← hst]; exact List.mem_map_of_mem hv
        unfold putIgnL putL at hm
        split at hm <;> (rw [setKeyL_eq_insR] at hm; rcases insR_mem _ _ _ _ hm with h | h)
        · simp only [entOf] at h; rw [h]; exact hp.1
        · obtain ⟨w, hw, hwe⟩ := List.mem_map.1 h
          have : w.key = v.key := by simp only [entOf] at hwe; exact congrArg entry.key' hwe
          rw [← this]; exact hk w hw
        · simp only [entOf] at h; rw [h]; exact hp.1
        · obtain ⟨w, hw, hwe⟩ := List.mem_map.1 h
          have : w.key = v.key := by simp only [entOf] at hwe; exact congrArg entry.key' hwe
          rw [← this]; exact hk w hw
      · -- a delete
        have hd := hg.2.2.2.2 k
        have hkne := wks_ne _ hd.1
        obtain ⟨hwk, hwe⟩ := deleteWireOf_delOpts op.Key' op.End' hkne
        obtain ⟨e1, e2⟩ := runStepL_del x (s0.map entOf) r fr acc op k
        have hw : wOne x fr op = .delete (delW op.Key' op.End') := by
          unfold wOne; rw [if_neg (by rw [k]; decide), if_pos k]
        rw [e1, e2, hw, txn.srvOp_delete, txn.applyChanges_delChanges, hwk, hwe, hacc]
        have hfil : (s.map entOf).filter (fun y => !inRangeL y.key' op.Key' op.End') =
            (s.filter (fun v => !inRange op.Key' op.End' v.key)).map entOf := by
          rw [List.filter_map]; rfl
        have hcnt : ((s.map entOf).filter (fun y => inRangeL y.key' op.Key' op.End')).length =
            (rangeIn s (delW op.Key' op.End')).length := by
          unfold rangeIn; rw [hwk, hwe, List.filter_map, List.length_map]; rfl
        have hlen : (rangeIn s (delW op.Key' op.End')).length ≤ 1024 :=
          Nat.le_trans (List.length_filter_le _ _) (keysIn_len s hs hk)
        refine ⟨?_, ?_, ?_⟩
        · unfold delRangeL; rw [hfil]
        · unfold delRangeL txn.delChanges
          simp only [hcnt]
          congr 1
          by_cases h0 : rangeIn s (delW op.Key' op.End') = []
          · rw [h0]; simp
          · have hpos : 0 < (rangeIn s (delW op.Key' op.End')).length := List.length_pos_iff.2 h0
            have hz : 0 < sint.Z (W64 ((rangeIn s (delW op.Key' op.End')).length : Int)) := by word
            rw [decide_eq_true hz]
            simp [h0]
        · intro v hv
          exact hk v (List.mem_filter.1 hv).1
      · -- a nested transaction
        obtain ⟨e1, e2⟩ := runStepL_txn x (s0.map entOf) r fr acc op k
        rw [e1, e2, wOne_txnW x fr op k, txn.srvOp_txn, runTxL_unfold]
        simp only
        rw [← holdsAllL_cmpM s0 hl0, ite_wOpsL]
        have h := hsub op List.mem_cons_self
          (if holdsAllL (s0.map entOf) (nodeTxL x fr (sint.Z op.Sub')).cmps = true then
            (nodeTxL x fr (sint.Z op.Sub')).thn else (nodeTxL x fr (sint.Z op.Sub')).els)
          (by split <;> simp) s (acc.1, [], [], false) hs hk hacc
        refine ⟨h.1, ?_, h.2.2⟩
        rw [h.2.1]
        simp
    obtain ⟨h1, h2, h3⟩ := hone
    have ih' := ih (fun o h => hops o (List.mem_cons_of_mem _ h))
      (fun o h => hsub o (List.mem_cons_of_mem _ h))
      (mvcc.applyChanges r s (txn.srvOp s0 r s (wOne x fr op)).1) (runStepL x (s0.map entOf) r fr acc op)
      (mvcc.applyChanges_sorted _ _ hs) h3 h1
    rw [txn.applyChanges_append]
    refine ⟨ih'.1, ?_, ih'.2.2⟩
    rw [ih'.2.1, h2]
    cases hc : decide ((txn.srvOp s0 r s (wOne x fr op)).1 = []) <;>
      simp_all [List.append_eq_nil_iff]

/-! ## Leases -/

/-- The wire operations' puts name no lease. -/
theorem lease_path (x : InM) (hx : ChkOk x) (s0 : List EtcdKv) (L : List w64) :
    ∀ (n : Nat) (fr : Int) (ops : List TOp), brMeasure x fr ops = n → OpsIn x ops →
      txn.PathsLeaseOk s0 L (wOpsL x fr ops) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro fr ops hn hops
  have hsub : ∀ op ∈ ops, ∀ l : List TOp, (l = (nodeTxL x fr (sint.Z op.Sub')).thn ∨
      l = (nodeTxL x fr (sint.Z op.Sub')).els) →
      txn.PathsLeaseOk s0 L (wOpsL x (nodeTxL x fr (sint.Z op.Sub')).idx l) := by
    intro op hop l hl
    have hne : ops ≠ [] := List.ne_nil_of_mem hop
    have hs := nodeTx_ops_sub x fr (sint.Z op.Sub')
    refine IH _ ?_ _ _ rfl ?_
    · rw [← hn]; exact brMeasure_lt x fr _ ops hne l hl
    · intro o ho
      rcases hl with rfl | rfl
      · exact hs o (List.mem_append_left _ ho)
      · exact hs o (List.mem_append_right _ ho)
  clear hn IH
  induction ops with
  | nil => rw [wOpsL_nil]; simp only [txn.PathsLeaseOk]
  | cons op ops ih =>
    have hin : ∀ o ∈ op :: ops, o ∈ allOpsL x := hops
    rw [wOpsL_cons x hx.ops fr op ops hin]
    simp only [txn.PathsLeaseOk]
    refine ⟨?_, ih (fun o h => hops o (List.mem_cons_of_mem _ h))
      (fun o h => hsub o (List.mem_cons_of_mem _ h))⟩
    have hg := hx.ops op (hin op List.mem_cons_self)
    rcases kind4 op hg with k | k | k | k
    · simp [k, wOne, txn.PathLeaseOk]
    · have hr := (hg.2.2.2.1 k).2
      unfold wOne
      rw [if_pos k, putWireOf_putOpts]
      unfold txn.putTxnOp txn.putOpOf
      rcases ign_cases op.Ign' ⟨hr.1, hr.2.1⟩ with h | h | h | h <;> rw [h] <;>
        simp (config := { decide := true }) [txn.PathLeaseOk]
    · simp [k, wOne, txn.PathLeaseOk]
    · rw [wOne_txnW x fr op k]
      simp only [txn.PathLeaseOk]
      split
      · exact hsub op List.mem_cons_self _ (Or.inl rfl)
      · exact hsub op List.mem_cons_self _ (Or.inr rfl)

/-! ## The transaction -/

theorem runTxL_top (x : InM) (pre kvs : List entry) (r : w64) :
    runTxL x pre kvs r (topTxL x) =
      (((if holdsAllL pre x.cmps then x.thn else x.els).foldl (runStepL x pre r (-1)) (kvs, [], [], false)).1,
        ((if holdsAllL pre x.cmps then x.thn else x.els).foldl (runStepL x pre r (-1)) (kvs, [], [], false)).2.1,
        ((if holdsAllL pre x.cmps then x.thn else x.els).foldl (runStepL x pre r (-1)) (kvs, [], [], false)).2.2.1,
        ((if holdsAllL pre x.cmps then x.thn else x.els).foldl (runStepL x pre r (-1)) (kvs, [], [], false)).2.2.2,
        holdsAllL pre x.cmps) := by
  rw [runTxL_unfold]; rfl

theorem branch_txnOk (x : InM) (σ : KVState) (hl : leaseZ σ.kvs) :
    (txnWireOf (txnOfIn x)).branch (txn.txnOk σ.kvs (txnWireOf (txnOfIn x))) =
      wOpsL x (-1) (if holdsAllL (σ.kvs.map entOf) x.cmps then x.thn else x.els) := by
  have hok : txn.txnOk σ.kvs (txnWireOf (txnOfIn x)) = holdsAllL (σ.kvs.map entOf) x.cmps := by
    rw [txnWireOf_txnOfIn, holdsAllL_cmpM σ.kvs hl]
  rw [hok, txnWireOf_txnOfIn]
  unfold TxnModel.branch
  split <;> simp_all

/-- **For a transaction the model does not refuse, the model's state after it is the server's**
(`kvOpStep`), and its output's revision and verdict are the server's. -/
theorem mrunL_txn_state (x : InM) (hx : ChkOk x) (hkind : x.kind = W64 3) (σ : KVState)
    (hk : KeysIn σ.kvs) (hl : leaseZ σ.kvs) (htm : tooManyOpsL x (topTxL x) (W64 128) = false)
    (hbo : ((branchOkL x (-1) x.thn).2 && (branchOkL x (-1) x.els).2) = true)
    (hig : ignOkL x (gstOf σ).kvs (topTxL x) = true) :
    (mrunL x (gstOf σ)).1 = gstOf (kvOpStep (.txn (txnWireOf (txnOfIn x))) σ) ∧
      (mrunL x (gstOf σ)).2.1 = { zOut with
        rev := W64 ((kvOpStep (.txn (txnWireOf (txnOfIn x))) σ).rev : Int),
        ok := (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf (txnOfIn x))).1,
        res := (mrunL x (gstOf σ)).2.1.res } := by
  have hs := σ.kvs_sorted
  have hg : (gstOf σ).kvs = σ.kvs.map entOf := rfl
  have hr : (gstOf σ).rev + W64 1 = W64 ((σ.rev + 1 : Nat) : Int) := by
    unfold gstOf; simp only; rw [w64_succ]
  rw [Bool.and_eq_true] at hbo
  -- the model's run
  have hm : mrunL x (gstOf σ) =
      (⟨(runTxL x (gstOf σ).kvs (gstOf σ).kvs ((gstOf σ).rev + W64 1) (topTxL x)).1,
          if (runTxL x (gstOf σ).kvs (gstOf σ).kvs ((gstOf σ).rev + W64 1) (topTxL x)).2.2.2.1 then
            (gstOf σ).rev + W64 1 else (gstOf σ).rev⟩,
        { zOut with
          rev := if (runTxL x (gstOf σ).kvs (gstOf σ).kvs ((gstOf σ).rev + W64 1) (topTxL x)).2.2.2.1 then
            (gstOf σ).rev + W64 1 else (gstOf σ).rev,
          ok := (runTxL x (gstOf σ).kvs (gstOf σ).kvs ((gstOf σ).rev + W64 1) (topTxL x)).2.2.2.2,
          res := (runTxL x (gstOf σ).kvs (gstOf σ).kvs ((gstOf σ).rev + W64 1) (topTxL x)).2.1 },
        (runTxL x (gstOf σ).kvs (gstOf σ).kvs ((gstOf σ).rev + W64 1) (topTxL x)).2.2.1) := by
    have htm' := htm; have hig' := hig
    simp only [topTxL] at htm' hig'
    unfold mrunL
    rw [if_neg (by rw [hkind]; decide), if_neg (by rw [hkind]; decide), if_neg (by rw [hkind]; decide)]
    simp only [htm', hig', hbo.1, hbo.2, topTxL, Bool.not_true, Bool.or_false, Bool.false_eq_true,
      ite_false]
  rw [hm, hr, hg]
  rw [runTxL_top]
  have hrun := run_store x hx σ.kvs hs hl (W64 ((σ.rev + 1 : Nat) : Int)) _ (-1)
    (if holdsAllL (σ.kvs.map entOf) x.cmps then x.thn else x.els) rfl
    (fun o h => by
      unfold allOpsL
      split at h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_left _ (List.mem_append_right _ h))
    σ.kvs (σ.kvs.map entOf, [], [], false) hs hk rfl
  -- the server's step
  have hpi : txn.PathsIgnOk σ.kvs
      ((txnWireOf (txnOfIn x)).branch (txn.txnOk σ.kvs (txnWireOf (txnOfIn x)))) := by
    rw [branch_txnOk x σ hl]
    exact (ignOk_path x hx σ.kvs hs hl _ (topTxL x) rfl
      (fun o h => by unfold allOpsL; exact List.mem_append_left _ h)).1 hig
  have hpl : txn.PathsLeaseOk σ.kvs σ.leases.ids
      ((txnWireOf (txnOfIn x)).branch (txn.txnOk σ.kvs (txnWireOf (txnOfIn x)))) := by
    rw [branch_txnOk x σ hl]
    exact lease_path x hx σ.kvs _ _ (-1) _ rfl
      (fun o h => by
        unfold allOpsL
        split at h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_left _ (List.mem_append_right _ h))
  have hstep : kvOpStep (.txn (txnWireOf (txnOfIn x))) σ =
      σ.commit (txn.srvOps σ.kvs (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
        (wOpsL x (-1) (if holdsAllL (σ.kvs.map entOf) x.cmps then x.thn else x.els))).1 := by
    simp only [kvOpStep]
    rw [if_pos ⟨hpi, hpl⟩]
    unfold txn.srvRunTxn
    simp only
    rw [branch_txnOk x σ hl]
  have hok : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf (txnOfIn x))).1 =
      holdsAllL (σ.kvs.map entOf) x.cmps := by
    unfold txn.srvRunTxn
    simp only
    rw [txnWireOf_txnOfIn, holdsAllL_cmpM σ.kvs hl]
  rw [hstep, hok, hrun.1, hrun.2.1]
  simp only [Bool.false_or]
  by_cases h0 : (txn.srvOps σ.kvs (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
      (wOpsL x (-1) (if holdsAllL (σ.kvs.map entOf) x.cmps then x.thn else x.els))).1 = []
  · rw [h0]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    simp [KVState.commit, gstOf, mvcc.applyChanges]
  · simp only [ne_eq, h0, not_false_eq_true, decide_true, ite_true]
    unfold gstOf
    rw [KVState.commit_kvs _ _ h0, KVState.commit_rev _ _ h0]
    exact ⟨rfl, rfl⟩

/-! ## The refusals -/

/-- **The handler's duplicate-key refusal is the model's `Fail 2`**, at every state; the state is left. -/
theorem mrunL_txn_dup (x : InM) (hx : ChkOk x) (hkind : x.kind = W64 3) (st : GSt)
    (htm : tooManyOpsL x (topTxL x) (W64 128) = false)
    (hd : txnRefusal (txnWireOf (txnOfIn x)) ≠ none) :
    mrunL x st = (st, failOutM (W64 2), []) := by
  rw [txnRefusal_iff x hx htm] at hd
  have hbo : ((branchOkL x (-1) x.thn).2 && (branchOkL x (-1) x.els).2) = false := by
    cases h : ((branchOkL x (-1) x.thn).2 && (branchOkL x (-1) x.els).2)
    · rfl
    · rw [h] at hd; simp at hd
  have htm' := htm
  simp only [topTxL] at htm'
  have hb' : Bool.or (!(branchOkL x (-1) x.thn).2) (!(branchOkL x (-1) x.els).2) = true := by
    cases h1 : (branchOkL x (-1) x.thn).2 <;> cases h2 : (branchOkL x (-1) x.els).2 <;> simp_all
  unfold mrunL
  rw [if_neg (by rw [hkind]; decide), if_neg (by rw [hkind]; decide), if_neg (by rw [hkind]; decide)]
  simp only [topTxL, htm', hb', Bool.false_eq_true, ite_false, ite_true]
  rfl

/-- **The apply's key-not-found refusal is the model's `Fail 1`**, at the state it is refused at;
neither changes the state. -/
theorem mrunL_txn_knf (x : InM) (hx : ChkOk x) (hkind : x.kind = W64 3) (σ : KVState)
    (hl : leaseZ σ.kvs) (htm : tooManyOpsL x (topTxL x) (W64 128) = false)
    (hbo : ((branchOkL x (-1) x.thn).2 && (branchOkL x (-1) x.els).2) = true)
    (hr : txnRefusedAt (txnWireOf (txnOfIn x)) σ) :
    mrunL x (gstOf σ) = (gstOf σ, failOutM (W64 1), []) ∧
      kvOpStep (.txn (txnWireOf (txnOfIn x))) σ = σ := by
  have hig := (txnRefusedAt_iff x hx σ hl).1 hr
  refine ⟨?_, ?_⟩
  · have htm' := htm; have hig' := hig
    simp only [topTxL] at htm' hig'
    rw [Bool.and_eq_true] at hbo
    unfold mrunL
    rw [if_neg (by rw [hkind]; decide), if_neg (by rw [hkind]; decide), if_neg (by rw [hkind]; decide)]
    simp only [topTxL, htm', hig', hbo.1, hbo.2, Bool.not_true, Bool.or_false, Bool.false_eq_true,
      ite_false, Bool.not_false, ite_true]
    rfl
  · simp only [kvOpStep]
    rw [if_neg]
    intro h
    exact hr.2 h.1

end pure

end etcd_txnlin
end EtcdGrove
end Perennial

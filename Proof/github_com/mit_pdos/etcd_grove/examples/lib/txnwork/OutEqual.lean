/-
Lean-first (no Rocq counterpart).

# txnwork: a committed transaction's output against the model's (kvscw, #84, 2026-12-06)

The success case of `call`'s transaction arm, as pure lemmas: the reply of a transaction the server
committed (`txnOkAt`: its verdict and responses the server's run at `σ`, `opRespsRel`), read by
`txnRes` (`txnResL`), passes `outEqual` against the Go model's output at `gstOf σ` (`txn_outEqual`).

- **The results, through nested transactions** (`res_run`, by `run_store`'s induction): each
  response's results are the model's for its operation by `resEqual` (`ResRel`): a put's nothing, a
  delete's count, a nested transaction's verdict followed by its own, a range's `rangeMatch`.
- **A nested range** (`rangeKvs_refine`): the twin of `range_refine` for the response relation of a
  range inside a transaction (`rangeKvsOk` of the selection at the state the operations before it
  left, its count, its `More` as a top-level range's: `opRespRel`'s get arm); the `More` conjunct
  holds below the largest limit, which every limit `Gen` draws is (`more_of_rel`).

Independent of how `Apply` commits: only the reply's relation to the server's run is used. Heap-free;
a defs module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnCallDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.RangeRefine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnResDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork client
open go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-! ## A nested range -/

/-- The model's range on `s`'s entries (`rangeAllL_gstOf` at any sorted state). -/
theorem rangeAllL_map (s : List EtcdKv) (key e : GoString) (o : ROpt) (rw : OpFull)
    (hw : RangeWOk key e o rw) :
    rangeAllL (s.map entOf) key e o =
      (((if effOrderL o ≠ W64 0 then sortKVsL ((rangeIn s rw).map kvOfE) o.Target' (effOrderL o)
          else (rangeIn s rw).map kvOfE)).map (bko o.KeysOnly'),
       W64 ((((if effOrderL o ≠ W64 0 then sortKVsL ((rangeIn s rw).map kvOfE) o.Target' (effOrderL o)
          else (rangeIn s rw).map kvOfE)).map (bko o.KeysOnly')).length : Int)) := by
  have hX : (((s.map entOf).filter (fun x => inRangeL x.key' key e)).map
      (fun x => (⟨x.key', x.r'⟩ : KV))) = (rangeIn s rw).map kvOfE := by
    unfold rangeIn
    rw [hw.key, hw.rangeEnd, List.filter_map, List.map_map]
    congr 1
  unfold rangeAllL
  simp only
  rw [hX, keysOnly_map]

theorem kvOfE_leaseZ (f : Bool) (v : EtcdKv) : kvOfE (txn.leaseZ f v) = kvOfE v := by
  unfold txn.leaseZ; split <;> rfl

theorem kvOfE_keysOnly (ko : Bool) (v : EtcdKv) :
    kvOfE (if ko then { v with value := [] } else v) = bko ko (kvOfE v) := by
  cases ko <;> rfl

/-- A prefix cut at a positive limit, as `rangeMatch` counts it. -/
theorem take_if_limit {α : Type} (Z : List α) (L : Int) :
    (if 0 < L then Z.take L.toNat else Z) =
      Z.take (if 0 < L ∧ L < Z.length then L.toNat else Z.length) := by
  by_cases hp : 0 < L
  · by_cases hl : L < Z.length
    · simp [hp, hl]
    · simp only [hp, ite_true, hl, and_false, ite_false, List.take_length]
      exact List.take_of_length_le (by omega)
  · simp [hp]

/-- **A range's response in a transaction passes `rangeMatch`** against the model's range on the
same state (`range_refine`'s twin for `opRespRel`'s get arm): its key-values `rangeKvsOk` of the
selection (leases zeroed by a fast keys-only read), its count the range's, its `More` a top-level
range's. -/
theorem rangeKvs_refine (s : List EtcdKv) (hs : s.Pairwise etcdKvLess) (hlen : s.length < 2 ^ 63)
    (key e : GoString) (o : ROpt) (hk : key ≠ []) (ho : optOkG o) (kvs' : List EtcdKv) (more : Bool)
    (hok : rangeKvsOk (rangeW key e o) (rangeSel s (rangeW key e o)) kvs')
    (hm : more = (!(rangeW key e o).base.countOnly &&
      txn.srvMore (rangeW key e o) (rangeSel s (rangeW key e o)))) :
    rangeMatchL o ((kvs'.map (txn.leaseZ (txn.fastKeysOnly (rangeW key e o)))).map kvOfE)
      (W64 ((rangeIn s (rangeW key e o)).length : Int)) more
      (rangeAllL (s.map entOf) key e o).1 (rangeAllL (s.map entOf) key e o).2
      (moreL o (rangeAllL (s.map entOf) key e o).2) = true := by
  have hw := rangeW_ok key e o hk ho
  generalize rangeW key e o = rw at hw hok hm ⊢
  rw [rangeAllL_map s key e o rw hw]
  simp only
  have hsel : rangeSel s rw = rangeIn s rw := by
    unfold rangeSel; exact List.filter_eq_self.2 (fun v _ => hw.filt v)
  rw [hsel] at hok hm
  rw [hw.countOnly] at hm
  simp only [Bool.not_false, Bool.true_and] at hm
  -- the range's key-values: sorted keys
  have hsk : (s.map EtcdKv.key).Pairwise go.GoStringLt := by
    have := keysSorted_map s hs
    unfold KeysSorted at this
    rw [List.pairwise_map] at this ⊢
    exact this
  generalize hR : rangeIn s rw = R at hok hm ⊢
  have hRsub : (R.map EtcdKv.key).Sublist (s.map EtcdKv.key) := by
    rw [← hR]; exact (List.filter_sublist).map _
  have hRnd : (R.map EtcdKv.key).Nodup :=
    (hsk.imp (by intro a b h he; subst he; exact go.goStringLt_irrefl _ h)).sublist hRsub
  have hRlen : R.length < 2 ^ 63 := Nat.lt_of_le_of_lt (by simpa using hRsub.length_le) hlen
  generalize hX : R.map kvOfE = X
  have hXnd : ((X.map (bko o.KeysOnly')).map KV.Key').Nodup := by
    rw [← hX, List.map_map, List.map_map]
    have : (KV.Key' ∘ bko o.KeysOnly') ∘ kvOfE = EtcdKv.key := by
      funext v; simp only [Function.comp, bko_key]; rfl
    rw [this]; exact hRnd
  have hXlen : X.length = R.length := by rw [← hX, List.length_map]
  obtain ⟨l, hperm, h0, h1, h2, hkvs⟩ := hok
  rw [hw.countOnly] at hkvs
  simp only [Bool.false_eq_true, ite_false] at hkvs
  have hlR : l.length = R.length := hperm.length_eq
  -- the reply's key-values: `l` cut at the limit, keys-only applied
  have hgot : (kvs'.map (txn.leaseZ (txn.fastKeysOnly rw))).map kvOfE =
      (l.map (fun v => bko o.KeysOnly' (kvOfE v))).take
        (if 0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < l.length then (sint.Z o.Limit').toNat
         else l.length) := by
    rw [hkvs, hw.limit, take_if_limit, List.map_map, List.map_map, List.map_take]
    congr 1
    apply List.map_congr_left
    intro v _
    simp only [Function.comp, kvOfE_leaseZ, kvOfE_keysOnly, hw.keysOnly]
  have hmore : more = decide (0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < R.length) := by
    rw [hm]; unfold txn.srvMore; rw [hw.limit]
  rw [hgot, hmore]
  rcases effOrderL_cases o ho with ⟨h0', -, -⟩ | ⟨h12, -⟩
  · -- no sort: the reply is the model's key-values, cut
    have hl : l = R := h0 (by rw [hw.eff, h0'])
    subst hl
    simp only [h0', ne_eq, not_true_eq_false, ite_false]
    have hA : l.map (fun v => bko o.KeysOnly' (kvOfE v)) = X.map (bko o.KeysOnly') := by
      rw [← hX, List.map_map]; rfl
    have hAlen : (X.map (bko o.KeysOnly')).length = l.length := by rw [List.length_map, hXlen]
    rw [hA, ← hAlen]
    exact rangeMatch_take o _ _ _ _ (by rw [hAlen]; exact hRlen) rfl (by rw [hAlen])
      (by rw [hAlen]) rfl (fun _ => rfl) (fun _ h => h) hXnd
  · -- sorted: the reply and the model's are sorted permutations of one list
    have hne : effOrderL o ≠ W64 0 := by rcases h12 with h | h <;> rw [h] <;> decide
    simp only [hne, ne_eq, not_false_eq_true, ite_true]
    generalize hord : effOrderL o = ord at h12 hne
    generalize hG : l.map (fun v => bko o.KeysOnly' (kvOfE v)) = G
    have hGp : G.Perm (X.map (bko o.KeysOnly')) := by
      rw [← hG, ← hX, List.map_map]
      exact hperm.map _
    have hAp : ((sortKVsL X o.Target' ord).map (bko o.KeysOnly')).Perm (X.map (bko o.KeysOnly')) :=
      (sortKVsL_perm _ _ _).map _
    have hGs : G.Pairwise (fun a b => leO ord (tvK o.Target' a) (tvK o.Target' b)) := by
      rw [← hG]
      apply pairwise_tv l _ (fun v => tvK o.Target' (kvOfE v)) (o.KeysOnly' = true ∧ o.Target' = W64 4)
        o.Target' ord (fun v => tvK_bko o.Target' o.KeysOnly' (kvOfE v))
      have heff : rw.effSortOrder = ord := by rw [hw.eff, hord]
      rcases h12 with h | h
      · have h1' := h1 (by rw [heff, h])
        rw [hw.target] at h1'
        refine h1'.imp (fun {a b} hab => ?_)
        unfold leO; rw [h, if_neg (by decide)]; exact (kvLeBy_iff _ _ _).1 hab
      · have h2' := h2 (by rw [heff, h])
        rw [hw.target] at h2'
        refine h2'.imp (fun {a b} hab => ?_)
        unfold leO; rw [h, if_pos rfl]; exact (kvLeBy_iff _ _ _).1 hab
    have hAs : ((sortKVsL X o.Target' ord).map (bko o.KeysOnly')).Pairwise
        (fun a b => leO ord (tvK o.Target' a) (tvK o.Target' b)) := by
      apply pairwise_tv _ _ (tvK o.Target') (o.KeysOnly' = true ∧ o.Target' = W64 4) o.Target' ord
        (fun v => tvK_bko o.Target' o.KeysOnly' v)
      refine (sortKVsL_sorted o.Target' ord X).imp (fun {a b} hab => ?_)
      rw [Rk_iff] at hab
      unfold leO; exact hab
    generalize hA : (sortKVsL X o.Target' ord).map (bko o.KeysOnly') = A at hAp hAs
    have hGA : G.Perm A := hGp.trans hAp.symm
    have htv : G.map (tvK o.Target') = A.map (tvK o.Target') :=
      List.Perm.eq_of_pairwise (le := leO ord) (fun _ _ _ _ h1 h2 => leO_antisymm h1 h2)
        (List.pairwise_map.2 hGs) (List.pairwise_map.2 hAs) (hGA.map _)
    have hGnd : (G.map KV.Key').Nodup := (hXnd.perm (hGp.map _).symm)
    have hT : o.Target' = W64 0 → G = A := by
      intro hT0
      refine List.Perm.eq_of_pairwise (le := fun a b => leO ord (tvK o.Target' a) (tvK o.Target' b))
        (fun a b ha hb h1 h2 => ?_) hGs hAs hGA
      have := leO_antisymm h1 h2
      rw [hT0, tvK_zero, tvK_zero] at this
      exact eq_of_mem_key _ hXnd a (hGp.subset ha) b (hAp.subset hb) (Sum.inr.inj this)
    have hGlen : G.length = A.length := hGA.length_eq
    have hAlen : A.length = R.length := by rw [hAp.length_eq, List.length_map, hXlen]
    have hgoal := rangeMatch_take o G A (W64 (A.length : Int))
      (decide (0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < A.length))
      (by rw [hAlen]; exact hRlen) hGlen rfl rfl htv hT (fun x h => hGA.subset h) hGnd
    have hll : l.length = A.length := by rw [hlR, hAlen]
    rw [hll, ← hAlen]
    exact hgoal

/-- **A nested range's `More`** from its response relation, for a limit `Gen` draws. -/
theorem more_of_rel (key e : GoString) (o : ROpt) (ho : optOkG o) (rw : OpFull) (hw : RangeWOk key e o rw)
    (sel : List EtcdKv) (more : Bool)
    (h : sint.Z rw.base.limit < 2 ^ 63 - 1 → more = (!rw.base.countOnly && txn.srvMore rw sel)) :
    more = (!rw.base.countOnly && txn.srvMore rw sel) :=
  h (by rw [hw.limit]; have := ho.2.2.2.2.2.1; omega)

/-! ## The results, pointwise -/

/-- **Results related by `resEqual`**, one by one, with the model's operations. -/
def ResRel (ops : List TOp) (xs ys : List TResM) : Prop :=
  xs.length = ys.length ∧ ops.length = ys.length ∧
    ∀ i < xs.length, resEqualL (ops.getD i zTOp) (xs.getD i (zRes (W64 0)))
      (ys.getD i (zRes (W64 0))) = true

theorem getD_app_left {α : Type} (l l' : List α) (d : α) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type} (l l' : List α) (d : α) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem ResRel_nil : ResRel [] [] [] := ⟨rfl, rfl, fun i h => absurd h (by simp)⟩

theorem ResRel_append {o1 o2 : List TOp} {a1 a2 b1 b2 : List TResM} (h1 : ResRel o1 a1 b1)
    (h2 : ResRel o2 a2 b2) : ResRel (o1 ++ o2) (a1 ++ a2) (b1 ++ b2) := by
  obtain ⟨e1, f1, g1⟩ := h1
  obtain ⟨e2, f2, g2⟩ := h2
  refine ⟨by simp [e1, e2], by simp [f1, f2], ?_⟩
  intro i hi
  by_cases hl : i < a1.length
  · rw [getD_app_left _ _ _ _ (by omega), getD_app_left _ _ _ _ hl,
      getD_app_left _ _ _ _ (by omega)]
    exact g1 i hl
  · rw [getD_app_right _ _ _ _ (by omega), getD_app_right _ _ _ _ (by omega),
      getD_app_right _ _ _ _ (by omega), f1, e1]
    rw [← e1]
    exact g2 (i - a1.length) (by simp at hi; omega)

theorem ResRel_one (op : TOp) (a b : TResM) (h : resEqualL op a b = true) : ResRel [op] [a] [b] :=
  ⟨rfl, rfl, fun i hi => by
    have : i = 0 := by simp at hi; omega
    subst this; simpa using h⟩

theorem ResRel_cons (op : TOp) (a b : TResM) (h : resEqualL op a b = true) {os : List TOp}
    {xs ys : List TResM} (hr : ResRel os xs ys) : ResRel (op :: os) (a :: xs) (b :: ys) :=
  ResRel_append (o1 := [op]) (a1 := [a]) (b1 := [b]) (ResRel_one op a b h) hr

/-- `resL` from the `k + 1`-th of `op :: ops` is `resL` from the `k`-th of `ops`. -/
theorem resL_shift (x : InM) (idx : Int) (op : TOp) (ops : List TOp) :
    ∀ (k : Nat) (ms : List OpRespM), resL x idx (op :: ops) (k + 1) ms = resL x idx ops k ms
  | k, [] => by simp [resL]
  | k, m :: ms => by
    simp only [resL, List.getD_cons_succ]
    rw [resL_shift x idx op ops (k + 1) ms]

theorem resL_cons (x : InM) (idx : Int) (op : TOp) (ops : List TOp) (m : OpRespM) (ms : List OpRespM) :
    resL x idx (op :: ops) 0 (m :: ms) = resOneL x idx op m ++ resL x idx ops 0 ms := by
  simp only [resL, List.getD_cons_zero]
  rw [resL_shift]

/-- `run_store`'s one step: the store after an operation, kept sorted and of workload keys. -/
theorem run_one (x : InM) (hx : ChkOk x) (s0 : List EtcdKv) (hs0 : s0.Pairwise etcdKvLess)
    (hl0 : leaseZ s0) (r : w64)
    (fr : Int) (op : TOp) (hop : op ∈ allOpsL x) (s : List EtcdKv) (acc : RunAcc)
    (hs : s.Pairwise etcdKvLess) (hk : KeysIn s) (hacc : acc.1 = s.map entOf) :
    (runStepL x (s0.map entOf) r fr acc op).1 =
        (mvcc.applyChanges r s (txn.srvOp s0 r s (wOne x fr op)).1).map entOf ∧
      KeysIn (mvcc.applyChanges r s (txn.srvOp s0 r s (wOne x fr op)).1) := by
  have h := run_store x hx s0 hs0 hl0 r _ fr [op] rfl (fun o ho => by
    simp only [List.mem_singleton] at ho; subst ho; exact hop) s acc hs hk hacc
  rw [wOpsL_cons x hx.ops fr op [] (fun o ho => by
    simp only [List.mem_singleton] at ho; subst ho; exact hop), wOpsL_nil, txn.srvOps_cons,
    txn.srvOps_nil] at h
  simp only [List.foldl_cons, List.foldl_nil, List.append_nil] at h
  exact ⟨h.1, h.2.2⟩

/-- The statement of `res_run` for one branch. -/
def ResOk (x : InM) (s0 : List EtcdKv) (r : w64) (fr : Int) (ops : List TOp) : Prop :=
  ∀ (s : List EtcdKv) (acc : RunAcc) (ms : List OpRespM), s.Pairwise etcdKvLess → KeysIn s →
    acc.1 = s.map entOf →
    opRespsRel false (wOpsL x fr ops) (txn.srvOps s0 r s (wOpsL x fr ops)).2 ms →
    ∃ R O, (ops.foldl (runStepL x (s0.map entOf) r fr) acc).2.1 = acc.2.1 ++ R ∧
      (ops.foldl (runStepL x (s0.map entOf) r fr) acc).2.2.1 = acc.2.2.1 ++ O ∧
      ResRel O (resL x fr ops 0 ms) R

theorem oe31 : (W64 3 : w64) ≠ W64 1 := by decide
theorem oe32 : (W64 3 : w64) ≠ W64 2 := by decide
theorem oe30 : (W64 3 : w64) ≠ W64 0 := by decide
theorem oe13 : (W64 1 : w64) ≠ W64 3 := by decide

/-- **The reply's results are the model's, by `resEqual`**, at every depth: for a branch the server
ran from the state the model's store is, the results `txnRes` reads from the responses and the
model's run's results (and their operations) are related one by one. -/
theorem res_run (x : InM) (hx : ChkOk x) (s0 : List EtcdKv) (hs0 : s0.Pairwise etcdKvLess)
    (hl0 : leaseZ s0) (r : w64) :
    ∀ (n : Nat) (fr : Int) (ops : List TOp), brMeasure x fr ops = n → OpsIn x ops →
      ResOk x s0 r fr ops := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro fr ops hn hops
  have hsub : ∀ op ∈ ops, ∀ l : List TOp, (l = (nodeTxL x fr (sint.Z op.Sub')).thn ∨
      l = (nodeTxL x fr (sint.Z op.Sub')).els) → ResOk x s0 r (nodeTxL x fr (sint.Z op.Sub')).idx l := by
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
    intro s acc ms _ _ _ hrel
    rw [wOpsL_nil, txn.srvOps_nil] at hrel
    cases ms with
    | nil => exact ⟨[], [], by simp, by simp, by simpa [resL] using ResRel_nil⟩
    | cons m ms => simp [opRespsRel] at hrel
  | cons op ops ih =>
    intro s acc ms hs hk hacc hrel
    have hin : ∀ o ∈ op :: ops, o ∈ allOpsL x := hops
    have hg := hx.ops op (hin op List.mem_cons_self)
    rw [wOpsL_cons x hx.ops fr op ops hin, txn.srvOps_cons] at hrel
    cases ms with
    | nil => simp [opRespsRel] at hrel
    | cons m ms =>
    simp only [opRespsRel] at hrel
    obtain ⟨hr1, hrs⟩ := hrel
    obtain ⟨hst, hk'⟩ := run_one x hx s0 hs0 hl0 r fr op (hin op List.mem_cons_self) s acc hs hk hacc
    -- the tail
    obtain ⟨R2, O2, e1, e2, hR2⟩ := ih (fun o h => hops o (List.mem_cons_of_mem _ h))
      (fun o h => hsub o (List.mem_cons_of_mem _ h))
      (mvcc.applyChanges r s (txn.srvOp s0 r s (wOne x fr op)).1) (runStepL x (s0.map entOf) r fr acc op)
      ms (mvcc.applyChanges_sorted _ _ hs) hk' hst hrs
    -- one operation: its results and the model's
    have hone : ∃ R1 O1, (runStepL x (s0.map entOf) r fr acc op).2.1 = acc.2.1 ++ R1 ∧
        (runStepL x (s0.map entOf) r fr acc op).2.2.1 = acc.2.2.1 ++ O1 ∧
        ResRel O1 (resOneL x fr op m) R1 := by
      rcases kind4 op hg with k | k | k | k
      · -- a range
        have hw : wOne x fr op = .get (rangeW op.Key' op.End' op.Opt') := by
          unfold wOne; rw [if_neg (by rw [k]; decide), if_neg (by rw [k]; decide), if_pos k]
        rw [hw] at hr1
        simp only [txn.srvOp] at hr1
        obtain ⟨hkey, -, hopt⟩ := hg.2.2.1 k
        cases m with
        | range rev kvs more count =>
          simp only [opRespRel, Bool.false_eq_true, ite_false] at hr1
          obtain ⟨hc, ⟨kvs', hok, hkv⟩, hm⟩ := hr1
          have hm' := more_of_rel op.Key' op.End' op.Opt' hopt _ (rangeW_ok op.Key' op.End' op.Opt' (wks_ne _ hkey) hopt)
            _ more hm
          have hlen : s.length < 2 ^ 63 := by have := keysIn_len s hs hk; omega
          have hmatch := rangeKvs_refine s hs hlen op.Key' op.End' op.Opt' (wks_ne _ hkey) hopt kvs'
            more hok hm'
          rw [← hkv, ← hc, ← hacc] at hmatch
          refine ⟨_, _, by unfold runStepL; rw [if_neg (by rw [k]; decide),
            if_neg (by rw [k]; decide), if_pos k], by unfold runStepL; rw [if_neg (by rw [k]; decide),
            if_neg (by rw [k]; decide), if_pos k], ?_⟩
          rw [resOneL_range x fr op rev kvs more count k]
          apply ResRel_one
          simpa [resEqualL, zRes, w02] using hmatch
        | _ => simp [opRespRel] at hr1
      · -- a put
        have hw : wOne x fr op = txn.putTxnOp (putWireOf (opPutModel op.Key' op.Val' (putOptsM op.Ign'))) := by
          unfold wOne; rw [if_pos k]
        refine ⟨[zRes (W64 1)], [op], by rw [runStepL_put x _ r fr acc op k],
          by rw [runStepL_put x _ r fr acc op k], ?_⟩
        rw [resOneL_put x fr op m k]
        apply ResRel_one
        simp [resEqualL, zRes]
      · -- a delete
        have hd := hg.2.2.2.2 k
        have hkne := wks_ne _ hd.1
        obtain ⟨hwk, hwe⟩ := deleteWireOf_delOpts op.Key' op.End' hkne
        have hw : wOne x fr op = .delete (delW op.Key' op.End') := by
          unfold wOne; rw [if_neg (by rw [k]; decide), if_pos k]
        rw [hw, txn.srvOp_delete] at hr1
        cases m with
        | delete rev d prevs =>
          simp only [opRespRel] at hr1
          obtain ⟨hr1, -⟩ := hr1
          have hcnt : ((s.map entOf).filter (fun y => inRangeL y.key' op.Key' op.End')).length =
              (rangeIn s (delW op.Key' op.End')).length := by
            unfold rangeIn; rw [hwk, hwe, List.filter_map, List.length_map]; rfl
          refine ⟨[{ zRes (W64 2) with n := (delRangeL acc.1 op.Key' op.End').2 }], [op],
            by unfold runStepL; rw [if_neg (by rw [k]; decide), if_pos k],
            by unfold runStepL; rw [if_neg (by rw [k]; decide), if_pos k], ?_⟩
          rw [resOneL_del x fr op rev d prevs k]
          apply ResRel_one
          simp only [resEqualL, zRes, ne_eq, not_true_eq_false, ite_false, ite_true]
          simp only [decide_eq_true_eq]
          rw [hr1, hacc]
          unfold delRangeL
          rw [hcnt]
        | _ => simp [opRespRel] at hr1
      · -- a nested transaction
        have k1 : op.Kind' ≠ W64 1 := by rw [k]; exact oe31
        have k2 : op.Kind' ≠ W64 2 := by rw [k]; exact oe32
        have k0 : op.Kind' ≠ W64 0 := by rw [k]; exact oe30
        rw [wOne_txnW x fr op k, txn.srvOp_txn] at hr1
        generalize hT : nodeTxL x fr (sint.Z op.Sub') = T at hr1
        have hcm := (holdsAllL_cmpM s0 hl0 T.cmps).symm
        rw [hcm] at hr1
        generalize hH : holdsAllL (s0.map entOf) T.cmps = hb at hr1
        cases m with
        | txn rev ok' ms' =>
          simp only [opRespRel] at hr1
          obtain ⟨hok', hbr⟩ := hr1
          -- the sub-branch the verdict chooses
          have hbr' : opRespsRel false (wOpsL x T.idx (if hb = true then T.thn else T.els))
              (txn.srvOps s0 r s (wOpsL x T.idx (if hb = true then T.thn else T.els))).2 ms' := by
            cases hb <;> simpa using hbr
          have hsb := hsub op List.mem_cons_self (if hb = true then T.thn else T.els)
            (by rw [hT]; split <;> simp)
          rw [hT] at hsb
          obtain ⟨R1, O1, f1, f2, hR1⟩ := hsb s (acc.1, [], [], false) ms' hs hk hacc hbr'
          simp only [List.nil_append] at f1 f2
          refine ⟨{ zRes (W64 3) with ok := hb } :: R1, op :: O1, ?_, ?_, ?_⟩
          · unfold runStepL
            rw [if_neg k1, if_neg k2, if_neg k0, if_pos k, hT, runTxL_unfold, hH]
            simp only [f1]
          · unfold runStepL
            rw [if_neg k1, if_neg k2, if_neg k0, if_pos k, hT, runTxL_unfold, hH]
            simp only [f2]
          · rw [resOneL_txn x fr op rev ok' ms' k1 k2 k0, hT]
            apply ResRel_cons
            · simp only [resEqualL, zRes, ne_eq, not_true_eq_false, ite_false, oe32, oe30, ite_true,
                hok', decide_true]
            · unfold txnResL branchL
              rw [hok']
              exact hR1
        | _ => simp [opRespRel] at hr1
    obtain ⟨R1, O1, d1, d2, hR1⟩ := hone
    refine ⟨R1 ++ R2, O1 ++ O2, ?_, ?_, ?_⟩
    · rw [List.foldl_cons, e1, d1, List.append_assoc]
    · rw [List.foldl_cons, e2, d2, List.append_assoc]
    · rw [resL_cons]
      exact ResRel_append hR1 hR2

/-! ## The transaction's output -/

/-- **A committed transaction's output passes `outEqual`** against the model's at `gstOf σ`: the
reply of `txnOkAtW` (the server's verdict, responses and revision at `σ`), read by `txnRes`, for a
generated transaction the model does not refuse for too many operations. -/
theorem txn_outEqualW (x : InM) (hx : ChkOk x) (hkind : x.kind = W64 3) (σ : KVState)
    (hk : KeysIn σ.kvs) (hl : leaseZ σ.kvs) (htm : tooManyOpsL x (topTxL x) (W64 128) = false)
    (ok : Bool) (ms : List OpRespM) (rv : w64) (hok : txnOkAtW (txW x) σ ok ms rv) :
    outEqualL x (mrunL x (gstOf σ)).2.2 { zOut with rev := rv, ok := ok, res := txnResL x (topTxL x) ok ms }
      (mrunL x (gstOf σ)).2.1 = true := by
  obtain ⟨hv, hrel, hrv, hnr, hnone⟩ := hok
  have hs := σ.kvs_sorted
  -- the model does not refuse
  have hbo : ((branchOkL x (-1) x.thn).2 && (branchOkL x (-1) x.els).2) = true := by
    rw [txnRefusal_iff x hx htm] at hnone
    by_cases h : ((branchOkL x (-1) x.thn).2 && (branchOkL x (-1) x.els).2) = true
    · exact h
    · rw [if_neg h] at hnone
      cases hnone
  have hig : ignOkL x (gstOf σ).kvs (topTxL x) = true := by
    cases h : ignOkL x (gstOf σ).kvs (topTxL x)
    · exact absurd ((txnRefusedAt_iff x hx σ hl).2 h) hnr
    · rfl
  obtain ⟨-, hout⟩ := mrunL_txn_state x hx hkind σ hk hl htm hbo hig
  -- the model's run
  have hr : (gstOf σ).rev + W64 1 = W64 ((σ.rev + 1 : Nat) : Int) := by
    unfold gstOf; simp only; rw [w64_succ]
  have hm : (mrunL x (gstOf σ)).2.1.res =
        (runTxL x (gstOf σ).kvs (gstOf σ).kvs ((gstOf σ).rev + W64 1) (topTxL x)).2.1 ∧
      (mrunL x (gstOf σ)).2.2 =
        (runTxL x (gstOf σ).kvs (gstOf σ).kvs ((gstOf σ).rev + W64 1) (topTxL x)).2.2.1 := by
    have htm' := htm; have hig' := hig
    simp only [topTxL] at htm' hig'
    rw [Bool.and_eq_true] at hbo
    unfold mrunL
    rw [if_neg (by rw [hkind]; decide), if_neg (by rw [hkind]; decide), if_neg (by rw [hkind]; decide)]
    simp only [htm', hig', hbo.1, hbo.2, topTxL, Bool.not_true, Bool.or_false, Bool.false_eq_true,
      ite_false]
    constructor <;> trivial
  -- the verdict
  have hok : ok = holdsAllL (σ.kvs.map entOf) x.cmps := by
    rw [hv]
    unfold txn.srvRunTxn
    show txn.txnOk σ.kvs (txnWireOf (txnOfIn x)) = _
    rw [txnWireOf_txnOfIn, holdsAllL_cmpM σ.kvs hl]
  -- the results
  have hrel' : opRespsRel false (wOpsL x (-1) (if holdsAllL (σ.kvs.map entOf) x.cmps then x.thn else x.els))
      (txn.srvOps σ.kvs (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
        (wOpsL x (-1) (if holdsAllL (σ.kvs.map entOf) x.cmps then x.thn else x.els))).2 ms := by
    have hb := branch_txnOk x σ hl
    unfold txn.srvRunTxn at hrel
    simp only at hrel
    rw [hv] at hrel
    unfold txn.srvRunTxn at hrel
    simp only at hrel
    rw [hb] at hrel
    exact hrel
  obtain ⟨R, O, e1, e2, hR⟩ := res_run x hx σ.kvs hs hl (W64 ((σ.rev + 1 : Nat) : Int)) _ (-1)
    (if holdsAllL (σ.kvs.map entOf) x.cmps then x.thn else x.els) rfl
    (fun o h => by
      unfold allOpsL
      split at h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_left _ (List.mem_append_right _ h))
    σ.kvs (σ.kvs.map entOf, [], [], false) ms hs hk rfl hrel'
  simp only [List.nil_append] at e1 e2
  have hres : (mrunL x (gstOf σ)).2.1.res = R := by
    rw [hm.1, hr, runTxL_top]; exact e1
  have hops : (mrunL x (gstOf σ)).2.2 = O := by
    rw [hm.2, hr, runTxL_top]; exact e2
  have hcl : txnResL x (topTxL x) ok ms =
      resL x (-1) (if holdsAllL (σ.kvs.map entOf) x.cmps then x.thn else x.els) 0 ms := by
    unfold txnResL branchL topTxL
    rw [hok]
  -- the revision
  have hrev : rv = W64 ((kvOpStep (.txn (txnWireOf (txnOfIn x))) σ).rev : Int) := by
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
        σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf (txnOfIn x))).2.1 := by
      simp only [kvOpStep]
      rw [if_pos ⟨hpi, hpl⟩]
    rw [hrv, hstep]
    split
    · rename_i hro
      have h0 : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf (txnOfIn x))).2.1 = [] := by
        unfold txn.srvRunTxn
        exact txn.srvOps_gets_nil _ _ _ _ (txn.readonly_branch _ hro _)
      rw [h0, KVState.commit_nil]
    · rfl
  obtain ⟨l1, l2, l3⟩ := hR
  rw [hops, hout, hres, hcl, ← hv, ← hrev]
  unfold outEqualL
  simp only [zOut, hkind, oe30, oe31, oe32]
  simpa [l1, l2] using l3

/-- **A committed transaction's output passes `outEqual`** (`txn_outEqualW` at `txnOkAt`'s reply). -/
theorem txn_outEqual (x : InM) (hx : ChkOk x) (hkind : x.kind = W64 3) (σ : KVState)
    (hk : KeysIn σ.kvs) (hl : leaseZ σ.kvs) (htm : tooManyOpsL x (topTxL x) (W64 128) = false)
    (ok : Bool) (ms : List OpRespM) (rv : w64) (hok : txnOkAt (txW x) σ ok ms rv) :
    outEqualL x (mrunL x (gstOf σ)).2.2 { zOut with rev := rv, ok := ok, res := txnResL x (topTxL x) ok ms }
      (mrunL x (gstOf σ)).2.1 = true :=
  txn_outEqualW x hx hkind σ hk hl htm ok ms rv hok.weak

end pure

end etcd_txnlin
end EtcdGrove
end Perennial

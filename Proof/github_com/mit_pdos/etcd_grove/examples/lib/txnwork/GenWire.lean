/-
Lean-first (no Rocq counterpart).

# txnwork: an input `Gen` returns meets what its call's request needs (kvscw-tw18, #84, 2026-12-06)

The premises of `callRange`, `callPut`, `callDel` and `callTxn` (`opSizeOk`, `optOkG`, a key that is not
empty; for a transaction `ChkOk`, `txnDepthOk`, `txnNestOk`, `txnModelIn`, `txnSizeOk`), discharged from
`GenIn` (`genIn_range`, `genIn_put`, `genIn_del`, `genIn_txn`): what `call`'s proof needs. Heap-free; a
defs module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.OutEqual
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ResLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.IvRefine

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

/-! ## Lengths -/

theorem wks_len (k : GoString) (h : k ∈ wksL) : k.length = 5 := by
  unfold wksL at h
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  simp [keyNameL]

theorem vals_len (v : GoString) (h : v ∈ valsL) : v.length = 2 := by
  unfold valsL at h
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  simp [valNameL]

theorem endOk_len (e : GoString) (h : endOkG e) : e.length ≤ 5 := by
  rcases h with rfl | rfl | h
  · simp
  · simp [fromKeyS]
  · rw [wks_len e h]; omega

theorem ignVal_len {ign : w64} {v : GoString} (h : ignValOkG ign v) : v.length ≤ 2 := by
  obtain ⟨-, -, h⟩ := h
  split at h
  · subst h; simp
  · rw [vals_len v h]; omega

/-! ## The single operations -/

theorem getModel_size (k e : GoString) (o : ROpt) (hk : k ≠ []) :
    (opGetModel k (rangeOptsM e o)).key = k ∧
      (opGetModel k (rangeOptsM e o)).base.rangeEnd.length ≤ max e.length 1 ∧
      (opGetModel k (rangeOptsM e o)).val = [] := by
  unfold rangeOptsM endOptsM
  by_cases h1 : e = fromKeyS
  · subst h1
    by_cases hl : 0 < sint.Z o.Limit' <;> cases o.KeysOnly' <;>
      simp [hl, opGetModel, opFold, OpFull.getInit, withFromKeyM, withSortM,
        withLimitM, withKeysOnlyM, hk, fromKeyS, OpFull.newOp, OpModel.zero]
  · by_cases h2 : e = []
    · subst h2
      by_cases hl : 0 < sint.Z o.Limit' <;> cases o.KeysOnly' <;>
        simp [hl, opGetModel, opFold, OpFull.getInit, withSortM,
          withLimitM, withKeysOnlyM, OpFull.newOp, OpModel.zero, fromKeyS]
    · by_cases hl : 0 < sint.Z o.Limit' <;> cases o.KeysOnly' <;>
        simp [h1, h2, hl, opGetModel, opFold, OpFull.getInit, withRangeM, withSortM,
          withLimitM, withKeysOnlyM, OpFull.newOp, OpModel.zero] <;> omega

theorem genIn_range (m : InM) (h : GenIn m) (hk : m.kind = W64 0) :
    m.key ≠ [] ∧ optOkG m.opt ∧ opSizeOk (opGetModel m.key (rangeOptsM m.end_ m.opt)) := by
  obtain ⟨⟨-, -, hr, -⟩, -⟩ := h
  obtain ⟨hkey, he, ho⟩ := hr hk
  have hne := wks_ne _ hkey
  refine ⟨hne, ho, ?_⟩
  obtain ⟨h1, h2, h3⟩ := getModel_size m.key m.end_ m.opt hne
  have := endOk_len _ he
  unfold opSizeOk
  rw [h1, h3, wks_len _ hkey]
  simp only [List.length_nil]
  omega

theorem genIn_put (m : InM) (h : GenIn m) (hk : m.kind = W64 1) :
    (0 ≤ sint.Z m.ign ∧ sint.Z m.ign < 4) ∧ opSizeOk (opPutModel m.key m.val (putOptsM m.ign)) := by
  obtain ⟨⟨-, -, -, hp, -⟩, -⟩ := h
  obtain ⟨hkey, hiv⟩ := hp hk
  refine ⟨⟨hiv.1, hiv.2.1⟩, ?_⟩
  have hv := ignVal_len hiv
  have hkl := wks_len _ hkey
  unfold opSizeOk putOptsM
  by_cases h1 : m.ign &&& W64 1 = W64 0 <;> by_cases h2 : m.ign &&& W64 2 = W64 0 <;>
    simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;>
    simp [opPutModel, opFold, OpFull.putInit, withIgnoreValueM, withIgnoreLeaseM,
      OpFull.newOp, OpModel.zero] <;> omega

theorem genIn_del (m : InM) (h : GenIn m) (hk : m.kind = W64 2) :
    m.key ≠ [] ∧ opSizeOk (opDeleteModel m.key (delOptsM m.end_)) := by
  obtain ⟨⟨-, -, -, -, hd, -⟩, -⟩ := h
  obtain ⟨hkey, he⟩ := hd hk
  have hne := wks_ne _ hkey
  refine ⟨hne, ?_⟩
  have hel := endOk_len _ he
  have hkl := wks_len _ hkey
  unfold opSizeOk delOptsM endOptsM
  by_cases h1 : m.end_ = fromKeyS
  · rw [h1]
    simp [opDeleteModel, opFold, OpFull.deleteInit, withFromKeyM, hne, fromKeyS, OpFull.newOp,
      OpModel.zero]
    omega
  · by_cases h2 : m.end_ = []
    · rw [h2]
      simp [opDeleteModel, opFold, OpFull.deleteInit, OpFull.newOp, OpModel.zero, fromKeyS]
      omega
    · simp [h1, h2, opDeleteModel, opFold, OpFull.deleteInit, withRangeM, OpFull.newOp, OpModel.zero]
      omega

/-! ## The transaction's operations -/

theorem mem_wOpsL (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) (fr : Int) :
    ∀ ops : List TOp, (∀ o ∈ ops, o ∈ allOpsL x) → ∀ w ∈ wOpsL x fr ops, ∃ op ∈ ops, w = wOne x fr op
  | [], _, w, hw => by rw [wOpsL_nil] at hw; cases hw
  | op :: ops, hops, w, hw => by
    rw [wOpsL_cons x hok fr op ops hops] at hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨op, List.mem_cons_self, rfl⟩
    · obtain ⟨o, ho, he⟩ := mem_wOpsL x hok fr ops (fun o h => hops o (List.mem_cons_of_mem _ h)) w hw
      exact ⟨o, List.mem_cons_of_mem _ ho, he⟩

/-- **A property of every wire operation of a generated input, at every depth**: of its leaves, and of
a nested transaction whose comparisons are the input's and whose operations have it. -/
theorem wOpsL_all (x : InM) (hx : ChkOk x) (Q : TxnOp → Prop)
    (hleaf : ∀ fr op, op ∈ allOpsL x → op.Kind' ≠ W64 3 → Q (wOne x fr op))
    (hnode : ∀ (cs : List Cmp) (ts es : List TxnOp), (∀ c ∈ cs, c ∈ allCmpsL x) →
      (∀ o ∈ ts, Q o) → (∀ o ∈ es, Q o) → Q (.txn (cs.map cmpM) ts es)) :
    ∀ (n : Nat) (fr : Int), msr x fr true = n → ∀ ops : List TOp, (∀ o ∈ ops, o ∈ allOpsL x) →
      ∀ w ∈ wOpsL x fr ops, Q w := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro fr hn ops hops w hw
  obtain ⟨op, hop, rfl⟩ := mem_wOpsL x hx.ops fr ops hops w hw
  by_cases k3 : op.Kind' = W64 3
  · rw [wOne_txnW x fr op k3]
    obtain ⟨t, ht⟩ : ∃ t, t = nodeTxL x fr (sint.Z op.Sub') := ⟨_, rfl⟩
    rw [← ht]
    have hsub := nodeTx_ops_sub x fr (sint.Z op.Sub')
    have hcs := nodeTx_cmps_sub x fr (sint.Z op.Sub')
    rw [← ht] at hsub hcs
    have hbr : ∀ l : List TOp, (l = t.thn ∨ l = t.els) → ∀ o ∈ wOpsL x t.idx l, Q o := by
      intro l hl
      by_cases he : t.thn = [] ∧ t.els = []
      · rcases hl with rfl | rfl
        · rw [he.1, wOpsL_nil]; intro o ho; cases ho
        · rw [he.2, wOpsL_nil]; intro o ho; cases ho
      have hlt : msr x t.idx true < n := by
        rw [← hn, ht]
        apply msr_nodeTx
        intro _
        rw [← ht]
        by_cases h1 : t.thn = []
        · right; intro h2; exact he ⟨h1, h2⟩
        · left; exact h1
      apply IH _ hlt t.idx rfl l
      intro o ho
      apply hsub
      rcases hl with rfl | rfl
      · exact List.mem_append_left _ ho
      · exact List.mem_append_right _ ho
    exact hnode _ _ _ hcs (hbr t.thn (Or.inl rfl)) (hbr t.els (Or.inr rfl))
  · exact hleaf fr op (hops op hop) k3

/-- The top transaction's operations are the input's. -/
theorem top_ops_sub (x : InM) : ∀ o ∈ x.thn ++ x.els, o ∈ allOpsL x := by
  intro o ho; unfold allOpsL; exact List.mem_append_left _ ho

/-- Every wire operation of a generated input's transaction, at every depth. -/
theorem wTop_all (x : InM) (hx : ChkOk x) (Q : TxnOp → Prop)
    (hleaf : ∀ fr op, op ∈ allOpsL x → op.Kind' ≠ W64 3 → Q (wOne x fr op))
    (hnode : ∀ (cs : List Cmp) (ts es : List TxnOp), (∀ c ∈ cs, c ∈ allCmpsL x) →
      (∀ o ∈ ts, Q o) → (∀ o ∈ es, Q o) → Q (.txn (cs.map cmpM) ts es)) :
    (∀ w ∈ wOpsL x (-1) x.thn, Q w) ∧ (∀ w ∈ wOpsL x (-1) x.els, Q w) :=
  ⟨wOpsL_all x hx Q hleaf hnode _ _ rfl _ (fun o h => top_ops_sub x o (List.mem_append_left _ h)),
   wOpsL_all x hx Q hleaf hnode _ _ rfl _ (fun o h => top_ops_sub x o (List.mem_append_right _ h))⟩

/-- A leaf's wire operation: a put's, a delete's, or a range's get. -/
theorem wOne_leaf (x : InM) (fr : Int) (op : TOp) (hg : opOkG op) (k3 : op.Kind' ≠ W64 3) :
    (op.Kind' = W64 1 ∧ wOne x fr op = txn.putTxnOp (putWireOf (opPutModel op.Key' op.Val' (putOptsM op.Ign')))) ∨
    (op.Kind' = W64 2 ∧ wOne x fr op = .delete (delW op.Key' op.End')) ∨
    (op.Kind' = W64 0 ∧ wOne x fr op = .get (rangeW op.Key' op.End' op.Opt')) := by
  unfold wOne
  by_cases k1 : op.Kind' = W64 1
  · left; exact ⟨k1, by rw [if_pos k1]⟩
  rw [if_neg k1]
  by_cases k2 : op.Kind' = W64 2
  · right; left; exact ⟨k2, by rw [if_pos k2]⟩
  rw [if_neg k2]
  by_cases k0 : op.Kind' = W64 0
  · right; right; exact ⟨k0, by rw [if_pos k0]⟩
  exfalso
  obtain ⟨h0, h4, -⟩ := hg
  rcases (show sint.Z op.Kind' = 0 ∨ sint.Z op.Kind' = 1 ∨ sint.Z op.Kind' = 2 ∨ sint.Z op.Kind' = 3 by omega)
    with h | h | h | h
  · exact k0 (by word)
  · exact k1 (by word)
  · exact k2 (by word)
  · exact k3 (by word)

theorem putTxnOp_not_get (o : OpFull) : ∀ g, txn.putTxnOp o ≠ .get g := by
  intro g
  unfold txn.putTxnOp
  split
  · simp
  · split <;> simp

/-! ## A get's request -/

theorem noCut_calc (key e : GoString) (T O L : w64) (K : Bool) (hT0 : 0 ≤ sint.Z T) (hT1 : sint.Z T < 5)
    (hO0 : 0 ≤ sint.Z O) (hO1 : sint.Z O < 3) (hL1 : sint.Z L ≤ 1024)
    (hsn : sortNoneLimitL { Target' := T, Order' := O, Limit' := L, KeysOnly' := K } = false) :
    ¬ txn.cutEarly (txn.rangeOpOf key e (W64 0) L
      (W32 (sint.Z (sortOrdM { Target' := T, Order' := O, Limit' := L, KeysOnly' := K })))
      (W32 (sint.Z T)) false K false (W64 0) (W64 0) (W64 0) (W64 0)) := by
  by_cases h0 : 0 < sint.Z L
  · have h1 : sint.Z L < 9223372036854775807 := by omega
    rcases small5 T hT0 hT1 with rfl | rfl | rfl | rfl | rfl <;>
      rcases small3 O hO0 hO1 with rfl | rfl | rfl <;>
      simp only [txn.cutEarly, OpFull.effSortOrder, txn.rangeLimitOfOld, txn.isDefaultOrd,
        txn.hasRevFilters, txn.rangeOpOf, sortOrdM, zs0, zs1, zs2, zs3, zs4, zt0, zt1, zt2, zt3, zt4] at hsn ⊢ <;>
      simp [h0, h1, zn0, zn1, zn2, zn3, zn4, zm0, zm1, zm2, zm3, zm4, sortNoneLimitL] at hsn ⊢
  · rcases small5 T hT0 hT1 with rfl | rfl | rfl | rfl | rfl <;>
      rcases small3 O hO0 hO1 with rfl | rfl | rfl <;>
      simp only [txn.cutEarly, OpFull.effSortOrder, txn.rangeLimitOfOld, txn.isDefaultOrd,
        txn.hasRevFilters, txn.rangeOpOf, sortOrdM, zs0, zs1, zs2, zs3, zs4, zt0, zt1, zt2, zt3, zt4] <;>
      simp [h0, zn0, zn1, zn2, zn3, zn4, zm0, zm1, zm2, zm3, zm4]

/-- **A range `Gen` draws is not a sort cut early** (`txn.cutEarly` is the excluded `sortNoneLimit`). -/
theorem rangeW_noCut (key e : GoString) (o : ROpt) (hk : key ≠ []) (ho : optOkG o) :
    ¬ txn.cutEarly (rangeW key e o) := by
  obtain ⟨hT0, hT1, hO0, hO1, hL0, hL1, hsn⟩ := ho
  have hlim : (if 0 < sint.Z o.Limit' then o.Limit' else W64 0) = o.Limit' := by
    split
    · rfl
    · word
  rw [rangeW_eq key e o hk, hlim]
  obtain ⟨T, O, L, K⟩ := o
  exact noCut_calc key e T O L K hT0 hT1 hO0 hO1 hL1 hsn

/-! ## The transaction's flags -/

theorem genIn_chk (m : InM) (h : GenIn m) (hk : m.kind = W64 3) :
    ChkOk m ∧ tooManyOpsL m (topTxL m) (W64 128) = false := by
  refine ⟨chkOk_of_gen m h.1 hk, ?_⟩
  obtain ⟨⟨-, -, -, -, -, -, h3⟩, -⟩ := h
  exact (h3 hk).2.2.2.2.2.2.2

/-- A top-level operation of a generated transaction that is a get is a range's. -/
theorem wTop_get (m : InM) (hx : ChkOk m) (o : OpFull)
    (ho : TxnOp.get o ∈ (txW m).thenOps ++ (txW m).elseOps) :
    ∃ op ∈ m.thn ++ m.els, op.Kind' = W64 0 ∧ o = rangeW op.Key' op.End' op.Opt' := by
  rw [show txW m = _ from txnWireOf_txnOfIn m] at ho
  simp only at ho
  have hw : ∃ op ∈ m.thn ++ m.els, TxnOp.get o = wOne m (-1) op := by
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨op, hop, he⟩ := mem_wOpsL m hx.ops (-1) m.thn
        (fun o h => top_ops_sub m o (List.mem_append_left _ h)) _ ho
      exact ⟨op, List.mem_append_left _ hop, he⟩
    · obtain ⟨op, hop, he⟩ := mem_wOpsL m hx.ops (-1) m.els
        (fun o h => top_ops_sub m o (List.mem_append_right _ h)) _ ho
      exact ⟨op, List.mem_append_right _ hop, he⟩
  obtain ⟨op, hop, he⟩ := hw
  refine ⟨op, hop, ?_⟩
  by_cases k3 : op.Kind' = W64 3
  · rw [wOne_txnW m _ op k3] at he; cases he
  rcases wOne_leaf m (-1) op (hx.ops op (top_ops_sub m op hop)) k3 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨k0, h⟩
  · rw [h] at he; exact absurd he.symm (putTxnOp_not_get _ _)
  · rw [h] at he; cases he
  · rw [h] at he; cases he; exact ⟨k0, rfl⟩

/-- A top-level get of a generated transaction reads at revision `0` and is not cut early. -/
theorem genIn_modelIn (m : InM) (hx : ChkOk m) : txnModelIn (txW m) := by
  intro o ho
  obtain ⟨op, hop, k0, rfl⟩ := wTop_get m hx o ho
  have hg := hx.ops op (top_ops_sub m op hop)
  obtain ⟨hkey, -, hopt⟩ := hg.2.2.1 k0
  have hne := wks_ne _ hkey
  exact ⟨(rangeW_ok _ _ _ hne hopt).rev, rangeW_noCut _ _ _ hne hopt⟩

/-- A wire operation of a generated transaction's top level is not a serializable get. -/
theorem genIn_serializable (m : InM) (hx : ChkOk m) (hne : m.thn ++ m.els ≠ []) :
    txn.txnSerializable (txW m) = false := by
  unfold txn.txnSerializable
  rw [Bool.eq_false_iff]
  intro hall
  rw [List.all_eq_true] at hall
  have hnot : ∀ w ∈ (txW m).thenOps ++ (txW m).elseOps, txn.opIsSerGet w = false := by
    intro w hw
    cases w with
    | get o =>
      obtain ⟨op, hop, k0, rfl⟩ := wTop_get m hx o hw
      obtain ⟨hkey, -, hopt⟩ := (hx.ops op (top_ops_sub m op hop)).2.2.1 k0
      simp only [txn.opIsSerGet]
      exact (rangeW_ok _ _ _ (wks_ne _ hkey) hopt).serializable
    | _ => rfl
  have hlen : ((txW m).thenOps ++ (txW m).elseOps).length = (m.thn ++ m.els).length := by
    rw [show txW m = _ from txnWireOf_txnOfIn m]
    simp only [List.length_append]
    rw [wOpsL_length m hx.ops _ _ (fun o h => top_ops_sub m o (List.mem_append_left _ h)),
      wOpsL_length m hx.ops _ _ (fun o h => top_ops_sub m o (List.mem_append_right _ h))]
  obtain ⟨w, hw⟩ : ∃ w, w ∈ (txW m).thenOps ++ (txW m).elseOps := by
    cases hl : (txW m).thenOps ++ (txW m).elseOps with
    | nil => rw [hl] at hlen; exact absurd (List.length_eq_zero_iff.1 hlen.symm) hne
    | cons w _ => exact ⟨w, List.mem_cons_self⟩
  have h1 := hall w hw
  rw [hnot w hw] at h1
  cases h1

theorem wOne_mem_wOpsL (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) (fr : Int) :
    ∀ ops : List TOp, (∀ o ∈ ops, o ∈ allOpsL x) → ∀ op ∈ ops, wOne x fr op ∈ wOpsL x fr ops
  | [], _, _, h => by cases h
  | o :: ops, hops, op, hop => by
    rw [wOpsL_cons x hok fr o ops hops]
    rcases List.mem_cons.1 hop with rfl | hop
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _
        (wOne_mem_wOpsL x hok fr ops (fun o h => hops o (List.mem_cons_of_mem _ h)) op hop)

/-- **A read-only generated transaction does not write** (its top-level operations are ranges). The
converse fails: a nested transaction of ranges only is not a get (`txn.txnReadonly` is false) and does
not write (`isWriteL` is false). -/
theorem genIn_readonly_imp (m : InM) (hx : ChkOk m) (hk : m.kind = W64 3)
    (hro : txn.txnReadonly (txW m) = true) : isWriteL m = false := by
  unfold txn.txnReadonly at hro
  rw [List.all_eq_true] at hro
  have hall : ∀ op ∈ m.thn ++ m.els, op.Kind' = W64 0 := by
    intro op hop
    have hmem : wOne m (-1) op ∈ (txW m).thenOps ++ (txW m).elseOps := by
      rw [show txW m = _ from txnWireOf_txnOfIn m]
      rcases List.mem_append.1 hop with h | h
      · exact List.mem_append_left _ (wOne_mem_wOpsL m hx.ops _ _
          (fun o h => top_ops_sub m o (List.mem_append_left _ h)) op h)
      · exact List.mem_append_right _ (wOne_mem_wOpsL m hx.ops _ _
          (fun o h => top_ops_sub m o (List.mem_append_right _ h)) op h)
    have hg := hro _ hmem
    by_cases k3 : op.Kind' = W64 3
    · rw [wOne_txnW m _ op k3] at hg; cases hg
    rcases wOne_leaf m (-1) op (hx.ops op (top_ops_sub m op hop)) k3 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨k0, -⟩
    · rw [h] at hg
      unfold txn.putTxnOp at hg
      split at hg
      · cases hg
      · split at hg <;> cases hg
    · rw [h] at hg; cases hg
    · exact k0
  unfold isWriteL
  rw [txWritesL_unfold]
  have hany : (topTxL m).thn ++ (topTxL m).els = m.thn ++ m.els := rfl
  rw [hany, hk]
  have h0 : (m.thn ++ m.els).any (fun op =>
      Bool.or (Bool.or (decide (op.Kind' = W64 1)) (decide (op.Kind' = W64 2)))
        (decide (op.Kind' = W64 3) && txWritesL m (nodeTxL m (topTxL m).idx (sint.Z op.Sub')))) = false := by
    rw [List.any_eq_false]
    intro op hop
    rw [hall op hop]
    simp only [show decide ((W64 0 : w64) = W64 1) = false by decide,
      show decide ((W64 0 : w64) = W64 2) = false by decide,
      show decide ((W64 0 : w64) = W64 3) = false by decide]
    simp
  rw [h0]
  simp

/-! ## No sort cut early, at every depth -/

theorem opsNoCut_iff : ∀ ops : List TxnOp, txn.OpsNoCut ops ↔ ∀ o ∈ ops, txn.OpNoCut o
  | [] => by simp [txn.OpsNoCut]
  | o :: ops => by simp [txn.OpsNoCut, opsNoCut_iff ops]

theorem wOne_noCut (x : InM) (fr : Int) (op : TOp) (hg : opOkG op) (k3 : op.Kind' ≠ W64 3) :
    txn.OpNoCut (wOne x fr op) := by
  rcases wOne_leaf x fr op hg k3 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨k0, h⟩
  · rw [h]; unfold txn.putTxnOp; split
    · simp [txn.OpNoCut]
    · split <;> simp [txn.OpNoCut]
  · rw [h]; simp [txn.OpNoCut]
  · rw [h]
    obtain ⟨hkey, -, hopt⟩ := hg.2.2.1 k0
    exact rangeW_noCut _ _ _ (wks_ne _ hkey) hopt

/-- **No get of a generated transaction, at any depth, is a sort cut early.** -/
theorem genIn_noCut (m : InM) (hx : ChkOk m) :
    txn.OpsNoCut (txW m).thenOps ∧ txn.OpsNoCut (txW m).elseOps := by
  have h := wTop_all m hx txn.OpNoCut
    (fun fr op hop k3 => wOne_noCut m fr op (hx.ops op hop) k3)
    (fun cs ts es _ ht he => by
      show txn.OpsNoCut ts ∧ txn.OpsNoCut es
      exact ⟨(opsNoCut_iff ts).2 ht, (opsNoCut_iff es).2 he⟩)
  rw [show txW m = _ from txnWireOf_txnOfIn m]
  exact ⟨(opsNoCut_iff _).2 h.1, (opsNoCut_iff _).2 h.2⟩

/-! ## Plain, keep-lease puts admitted, at every depth (kvscw P5, #84, 2026-12-06) -/

theorem opsPlainK_iff : ∀ ops : List TxnOp, txn.opsPlainK ops ↔ ∀ o ∈ ops, txn.opPlainK o
  | [] => by simp [txn.opsPlainK]
  | o :: ops => by simp [txn.opsPlainK, opsPlainK_iff ops]

/-- A put `Gen` draws names no lease (its options only `IgnoreValue`/`IgnoreLease`): `opPlainK`. -/
theorem put_plainK (k v : GoString) (ign : w64) :
    txn.opPlainK (txn.putTxnOp (putWireOf (opPutModel k v (putOptsM ign)))) := by
  unfold putOptsM
  by_cases h1 : ign &&& W64 1 = W64 0 <;> by_cases h2 : ign &&& W64 2 = W64 0
  all_goals simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
  all_goals simp [opFold, op_simps, withIgnoreValueM, withIgnoreLeaseM, putWireOf, txn.putOpOf,
    txn.putTxnOp, txn.opPlainK]

theorem wOne_plainK (x : InM) (fr : Int) (op : TOp) (hg : opOkG op) (k3 : op.Kind' ≠ W64 3) :
    txn.opPlainK (wOne x fr op) := by
  rcases wOne_leaf x fr op hg k3 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨k0, h⟩
  · rw [h]; exact put_plainK _ _ _
  · rw [h]; simp [txn.opPlainK]
  · rw [h]
    obtain ⟨hkey, -, hopt⟩ := hg.2.2.1 k0
    exact (rangeW_ok _ _ _ (wks_ne _ hkey) hopt).rev

/-- **A generated transaction is plain, keep-lease puts admitted** (`txn.txnPlainK`: its gets at revision
`0` at every depth, its puts with no lease or keeping the key's). What its write's update needs
(`txnUpd`). -/
theorem genIn_plainK (m : InM) (hx : ChkOk m) : txn.txnPlainK (txW m) := by
  have h := wTop_all m hx txn.opPlainK
    (fun fr op hop k3 => wOne_plainK m fr op (hx.ops op hop) k3)
    (fun cs ts es _ ht he => by
      show txn.opsPlainK ts ∧ txn.opsPlainK es
      exact ⟨(opsPlainK_iff ts).2 ht, (opsPlainK_iff es).2 he⟩)
  rw [show txW m = _ from txnWireOf_txnOfIn m]
  exact ⟨(opsPlainK_iff _).2 h.1, (opsPlainK_iff _).2 h.2⟩

/-! ## The bytes -/

theorem cmpM_bytes (c : Cmp) (hc : cmpOkG c) : (cmpM c).bytesLe 5 := by
  obtain ⟨-, -, -, -, hk, hv, -, -, he⟩ := hc
  have h1 := wks_len _ hk
  have h2 := vals_len _ hv
  have h3 : c.End'.length ≤ 5 := by
    rcases he with he | he | he
    · rw [he]; decide
    · rw [he]; decide
    · exact Nat.le_of_eq (wks_len _ he)
  unfold cmpM cmpBaseM CmpModel.bytesLe
  repeat' split
  all_goals simp [compareM, cmpKeyM, cmpWithRangeM, h1, h2, h3]

theorem wOne_bytes (x : InM) (fr : Int) (op : TOp) (hg : opOkG op) (k3 : op.Kind' ≠ W64 3) :
    (wOne x fr op).bytesLe 5 := by
  rcases wOne_leaf x fr op hg k3 with ⟨k1, h⟩ | ⟨k2, h⟩ | ⟨k0, h⟩
  · rw [h, putWireOf_putOpts]
    obtain ⟨hkey, hiv⟩ := hg.2.2.2.1 k1
    have h1 := wks_len _ hkey
    have h2 := ignVal_len hiv
    unfold txn.putTxnOp
    split
    · simp [TxnOp.bytesLe, h1]
    · split <;> simp [TxnOp.bytesLe, h1] <;> omega
  · rw [h]
    obtain ⟨hkey, he⟩ := hg.2.2.2.2 k2
    have h1 := wks_len _ hkey
    have h2 := endOk_len _ he
    obtain ⟨e1, e2⟩ := deleteWireOf_delOpts op.Key' op.End' (wks_ne _ hkey)
    simp only [TxnOp.bytesLe, delW]
    rw [e1, e2]
    simp [deleteWireOf, txn.deleteOpOf, OpFull.newOp, h1]
    omega
  · rw [h]
    obtain ⟨hkey, he, -⟩ := hg.2.2.1 k0
    have h1 := wks_len _ hkey
    have h2 := endOk_len _ he
    rw [rangeW_eq _ _ _ (wks_ne _ hkey)]
    simp [TxnOp.bytesLe, txn.rangeOpOf, OpFull.newOp, h1]
    omega

/-- **Every key, range end, operand and value of a generated transaction is at most 5 bytes.** -/
theorem genIn_bytes (m : InM) (hx : GenShape m) (hk : m.kind = W64 3) : (txW m).bytesLe 5 := by
  have hc := chkOk_of_gen m hx hk
  obtain ⟨-, -, -, -, -, -, h3⟩ := hx
  obtain ⟨-, -, -, -, hcs, -, -, -⟩ := h3 hk
  have h := wTop_all m hc (TxnOp.bytesLe 5)
    (fun fr op hop k3 => wOne_bytes m fr op (hc.ops op hop) k3)
    (fun cs ts es hcs' ht he => (TxnOp.bytesLe_txn 5 _ ts es).2
      ⟨fun c hcm => by
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hcm
        exact cmpM_bytes c' (hcs c' (hcs' c' hc')), ht, he⟩)
  rw [show txW m = _ from txnWireOf_txnOfIn m]
  refine ⟨fun c hcm => ?_, h.1, h.2⟩
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hcm
  exact cmpM_bytes c' (hcs c' (List.mem_append_left _ hc'))

/-! ## The nodes -/

/-- The comparisons and operations at a place. -/
def vAt (x : InM) (j : Int) : Nat :=
  (if j < 0 then x.cmps else (x.subs.getD j.toNat ⟨[], [], []⟩).cmps).length + (opsAt x j).length

/-- The comparisons and operations at place `i` and at the places reachable from it. -/
def vTot (x : InM) (i : Int) : Nat := vAt x i + ((reachAt x i).map (vAt x)).sum

theorem sum_vTot (x : InM) (K : List Int) :
    (K.map (vTot x)).sum = (K.map (vAt x)).sum + ((K.flatMap (reachAt x)).map (vAt x)).sum := by
  induction K with
  | nil => rfl
  | cons a K ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      ih, vTot]
    try omega

theorem vTot_unfold (x : InM) (i : Int) :
    vTot x i = vAt x i + ((kidsAt x i).map (vTot x)).sum := by
  rw [vTot, reachAt_eq, List.map_append, List.sum_append, sum_vTot]
  try omega

theorem wOne_leaf_nodes (x : InM) (fr : Int) (op : TOp) (hg : opOkG op) (k3 : op.Kind' ≠ W64 3) :
    (wOne x fr op).nodes = 1 := by
  rcases wOne_leaf x fr op hg k3 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · unfold txn.putTxnOp
    split
    · simp [TxnOp.nodes]
    · split <;> simp [TxnOp.nodes]
  · simp [TxnOp.nodes]
  · simp [TxnOp.nodes]

/-- **The nodes of a generated branch's wire operations**: one per operation, and the comparisons and
operations of the places it references. -/
theorem wOpsL_nodes (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) :
    ∀ (n : Nat) (i : Int), (x.subs.length - i).toNat = n → -1 ≤ i → ∀ l : List TOp,
      (∀ o ∈ l, o ∈ allOpsL x) → ((wOpsL x i l).map TxnOp.nodes).sum ≤ l.length + ((refsIn x i l).map (vTot x)).sum := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro i hn hi l
  induction l with
  | nil => intro _; rw [wOpsL_nil]; simp
  | cons op l ihl =>
    intro hl
    have hl' : ∀ o ∈ l, o ∈ allOpsL x := fun o h => hl o (List.mem_cons_of_mem _ h)
    rw [wOpsL_cons x hok i op l hl, show refsIn x i (op :: l) = refsIn x i [op] ++ refsIn x i l
      from refsIn_append x i [op] l]
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.length_cons]
    have h1 := ihl hl'
    have h2 : (wOne x i op).nodes ≤ 1 + ((refsIn x i [op]).map (vTot x)).sum := by
      by_cases k3 : op.Kind' = W64 3
      · rw [wOne_txnW x i op k3]
        simp only [TxnOp.nodes, List.length_map]
        by_cases hv : i < sint.Z op.Sub' ∧ sint.Z op.Sub' < x.subs.length
        · obtain ⟨nd, hnd⟩ : ∃ nd, nd = x.subs.getD (sint.Z op.Sub').toNat ⟨[], [], []⟩ := ⟨_, rfl⟩
          have hc : nodeTxL x i (sint.Z op.Sub') = ⟨nd.cmps, nd.thn, nd.els, sint.Z op.Sub'⟩ := by
            unfold nodeTxL; rw [if_pos hv, hnd]
          have hsub := nodeTx_ops_sub x i (sint.Z op.Sub')
          rw [hc] at hsub ⊢
          simp only at hsub ⊢
          have hr : refsIn x i [op] = [sint.Z op.Sub'] := by simp [refsIn, rawRefs, k3, hv]
          have hlt : (x.subs.length - sint.Z op.Sub').toNat < n := by omega
          have ht := IH _ hlt (sint.Z op.Sub') rfl (by omega) nd.thn
            (fun o h => hsub o (List.mem_append_left _ h))
          have he := IH _ hlt (sint.Z op.Sub') rfl (by omega) nd.els
            (fun o h => hsub o (List.mem_append_right _ h))
          have hw := vTot_unfold x (sint.Z op.Sub')
          have hops : opsAt x (sint.Z op.Sub') = nd.thn ++ nd.els := by
            unfold opsAt nodeOps; rw [if_neg (by omega), hnd]
          have hva : vAt x (sint.Z op.Sub') = nd.cmps.length + (nd.thn ++ nd.els).length := by
            unfold vAt; rw [if_neg (by omega), ← hnd, hops]
          unfold kidsAt at hw
          rw [hops, refsIn_append, List.map_append, List.sum_append, hva, List.length_append] at hw
          rw [hr]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          omega
        · have hc : nodeTxL x i (sint.Z op.Sub') = ⟨[], [], [], x.subs.length⟩ := by
            unfold nodeTxL; rw [if_neg hv]
          rw [hc]
          simp only [wOpsL_nil, List.map_nil, List.sum_nil, List.length_nil]
          omega
      · rw [wOne_leaf_nodes x i op (hok op (hl op List.mem_cons_self)) k3]
        omega
    omega

theorem vTot_top_le (x : InM) (hnd : (allRefs x).Nodup) :
    vTot x (-1) ≤ x.cmps.length + x.thn.length + x.els.length +
      (x.subs.map fun n => n.cmps.length + n.thn.length + n.els.length).sum := by
  have hN := reachAt_nodup x hnd (-1) (Int.le_refl _)
  have hsub : reachAt x (-1) ⊆ (List.range x.subs.length).map (fun k : Nat => (k : Int)) := by
    intro j hj
    have := reachAt_gt x (-1) j hj
    exact List.mem_map.2 ⟨j.toNat, List.mem_range.2 (by omega), by omega⟩
  have h1 := subperm_sum_le (vAt x) (List.subperm_of_subset hN hsub)
  have h2 : ((List.range x.subs.length).map (fun k : Nat => (k : Int))).map (vAt x) =
      (List.range x.subs.length).map (fun k => (fun n : NodeM => n.cmps.length + (nodeOps n).length)
        (x.subs.getD k ⟨[], [], []⟩)) := by
    rw [List.map_map]
    congr 1 <;> (try funext k) <;> (try simp [Function.comp, vAt, opsAt])
  rw [h2] at h1
  have h1' := Nat.le_trans h1
    (Nat.le_of_eq (sum_range_getD x.subs ⟨[], [], []⟩ (fun n => n.cmps.length + (nodeOps n).length)))
  have h3 : (x.subs.map fun n => n.cmps.length + (nodeOps n).length).sum ≤
      (x.subs.map fun n => n.cmps.length + n.thn.length + n.els.length).sum :=
    sum_map_le _ _ _ (fun n _ => by simp only [nodeOps, List.length_append]; omega)
  have h4 : vAt x (-1) = x.cmps.length + (x.thn ++ x.els).length := by
    unfold vAt opsAt; rw [if_pos (by omega), if_pos (by omega)]
  unfold vTot
  rw [h4, List.length_append]
  omega

/-- **A generated transaction has at most `1408` comparisons and operations, at every depth.** -/
theorem genIn_nodes (m : InM) (hx : GenShape m) (hk : m.kind = W64 3) : (txW m).nodes ≤ 1408 := by
  have hc := chkOk_of_gen m hx hk
  obtain ⟨-, -, -, -, -, ⟨hnd, -⟩, h3⟩ := hx
  obtain ⟨hc1, ht1, he1, -, -, -, hsum, -⟩ := h3 hk
  have hv := vTot_top_le m hnd
  have hw := vTot_unfold m (-1)
  have ha : vAt m (-1) = m.cmps.length + (m.thn ++ m.els).length := by
    unfold vAt opsAt; rw [if_pos (by omega), if_pos (by omega)]
  have hkid : kidsAt m (-1) = refsIn m (-1) m.thn ++ refsIn m (-1) m.els := by
    unfold kidsAt opsAt; rw [if_pos (by omega), refsIn_append]
  rw [ha, hkid, List.map_append, List.sum_append, List.length_append] at hw
  have ht := wOpsL_nodes m hc.ops _ (-1) rfl (Int.le_refl _) m.thn (fun o h => top_ops_sub m o (List.mem_append_left _ h))
  have he := wOpsL_nodes m hc.ops _ (-1) rfl (Int.le_refl _) m.els (fun o h => top_ops_sub m o (List.mem_append_right _ h))
  rw [show txW m = _ from txnWireOf_txnOfIn m]
  unfold TxnModel.nodes
  simp only [List.length_map]
  omega

/-! ## The depth -/

mutual
theorem opDepth_le_nodes : (o : TxnOp) → txnOpDepth o ≤ 2 * o.nodes
  | .txn cs ts es => by
    have h1 := opsDepth_le_nodes ts
    have h2 := opsDepth_le_nodes es
    have hd : (if cs.isEmpty then 0 else 1) ≤ cs.length := by cases cs <;> simp
    simp only [txnOpDepth, TxnOp.nodes]
    omega
  | .get _ => by simp [txnOpDepth, TxnOp.nodes]
  | .put _ _ _ => by simp [txnOpDepth, TxnOp.nodes]
  | .delete _ => by simp [txnOpDepth, TxnOp.nodes]
  | .putKeep _ _ => by simp [txnOpDepth, TxnOp.nodes]
  | .putIgnVal _ _ => by simp [txnOpDepth, TxnOp.nodes]
theorem opsDepth_le_nodes : (l : List TxnOp) → txnOpsDepth l ≤ 2 * (l.map TxnOp.nodes).sum
  | [] => by simp [txnOpsDepth]
  | o :: os => by
    have h1 := opDepth_le_nodes o
    have h2 := opsDepth_le_nodes os
    simp only [txnOpsDepth, List.map_cons, List.sum_cons]
    omega
end

theorem modelDepth_le_nodes (t : TxnModel) : txnModelDepth t ≤ 2 + 2 * t.nodes := by
  have h1 := opsDepth_le_nodes t.thenOps
  have h2 := opsDepth_le_nodes t.elseOps
  unfold txnModelDepth TxnModel.nodes
  split <;> omega

theorem genIn_depth (m : InM) (hx : GenShape m) (hk : m.kind = W64 3) : txnDepthOk (txW m) := by
  have h1 := genIn_nodes m hx hk
  have h2 := modelDepth_le_nodes (txW m)
  unfold txnDepthOk EtcdPb.pbRecursionLimit
  omega

/-- **A generated transaction fits a gRPC message.** -/
theorem genIn_size (m : InM) (hx : GenShape m) (hk : m.kind = W64 3) : txnSizeOk (txW m) :=
  txnSizeOk_of_bounds (genIn_bytes m hx hk) (genIn_nodes m hx hk) (by omega)

/-! ## No nested transaction puts a key a later sibling deletes -/

theorem opsPutKeys_mem (k : GoString) : ∀ l : List TxnOp, k ∈ opsPutKeys l ↔ ∃ u ∈ l, k ∈ opPutKeys u
  | [] => by simp [opsPutKeys]
  | u :: l => by simp [opsPutKeys, opsPutKeys_mem k l]

theorem opsDelOps_mem (o : OpFull) : ∀ l : List TxnOp, o ∈ opsDelOps l ↔ ∃ u ∈ l, o ∈ opDelOps u
  | [] => by simp [opsDelOps]
  | u :: l => by simp [opsDelOps, opsDelOps_mem o l]

/-- What an operation's wire form and its model item share. -/
def OpFacts (x : InM) (fr : Int) (op : TOp) : Prop :=
  txnSibSafe (wOne x fr op) ∧
  (∀ k ∈ opPutKeys (wOne x fr op), k ≠ [] ∧ ∃ w, mItem x fr op = some w ∧ k ∈ w.puts) ∧
  (∀ o ∈ opDelOps (wOne x fr op), ∀ k, k ≠ [] → inRange o.key o.base.rangeEnd k = true →
    ∃ w, mItem x fr op = some w ∧ delCovL w k = true) ∧
  (∀ w, mItem x fr op = some w → ∀ k ∈ w.puts, k ≠ [])

/-- What a branch's wire form and its model writes share. -/
def BrFacts (x : InM) (fr : Int) (ops : List TOp) : Prop :=
  txnSibSafeL (wOpsL x fr ops) ∧
  (∀ k ∈ opsPutKeys (wOpsL x fr ops), k ≠ [] ∧ k ∈ (branchOkL x fr ops).1.puts) ∧
  (∀ o ∈ opsDelOps (wOpsL x fr ops), ∀ k, k ≠ [] → inRange o.key o.base.rangeEnd k = true →
    delCovL (branchOkL x fr ops).1 k = true) ∧
  (∀ k ∈ (branchOkL x fr ops).1.puts, k ≠ [])

theorem putTxnOp_facts (o : OpFull) :
    txnSibSafe (txn.putTxnOp o) ∧ opPutKeys (txn.putTxnOp o) = [o.key] ∧
      opDelOps (txn.putTxnOp o) = [] ∧ ∀ v, sibOkT (txn.putTxnOp o) v := by
  unfold txn.putTxnOp
  split
  · simp [txnSibSafe, opPutKeys, opDelOps, sibOkT]
  · split <;> simp [txnSibSafe, opPutKeys, opDelOps, sibOkT]

theorem leaf_facts (x : InM) (fr : Int) (op : TOp) (hg : opOkG op) (k3 : op.Kind' ≠ W64 3) :
    OpFacts x fr op ∧ ∀ v, sibOkT (wOne x fr op) v := by
  unfold OpFacts
  rcases wOne_leaf x fr op hg k3 with ⟨k1, h⟩ | ⟨k2, h⟩ | ⟨k0, h⟩
  · obtain ⟨n1, n2, n3, n4⟩ := putTxnOp_facts (putWireOf (opPutModel op.Key' op.Val' (putOptsM op.Ign')))
    have hkey : (putWireOf (opPutModel op.Key' op.Val' (putOptsM op.Ign'))).key = op.Key' := by
      rw [putWireOf_putOpts]; simp [txn.putOpOf]
    have hm : mItem x fr op = some ⟨[op.Key'], [], []⟩ := by unfold mItem; rw [if_pos k1]
    have hne := wks_ne _ (hg.2.2.2.1 k1).1
    rw [h]
    refine ⟨⟨n1, ?_, ?_, ?_⟩, n4⟩
    · rw [n2, hkey]; intro k hk
      rw [List.mem_singleton] at hk; subst hk
      exact ⟨hne, _, hm, List.mem_singleton_self _⟩
    · rw [n3]; intro o ho; cases ho
    · rw [hm]; intro w hw k hk; cases hw
      rw [List.mem_singleton] at hk; subst hk; exact hne
  · obtain ⟨hkey, he⟩ := hg.2.2.2.2 k2
    have hne := wks_ne _ hkey
    obtain ⟨e1, e2⟩ := deleteWireOf_delOpts op.Key' op.End' hne
    have hm : mItem x fr op = some ⟨[], [op.Key'], [op.End']⟩ := by
      unfold mItem; rw [if_neg (by rw [k2]; decide), if_pos k2]
    rw [h]
    refine ⟨⟨by simp [txnSibSafe], by simp [opPutKeys], ?_, ?_⟩, fun v => by simp [sibOkT]⟩
    · intro o ho k _ hin
      simp only [opDelOps, List.mem_singleton] at ho
      subst ho
      refine ⟨_, hm, ?_⟩
      simp only [delW] at hin
      rw [e1, e2] at hin
      simp [delCovL, inRangeL_eq, hin]
    · rw [hm]; intro w hw k hk; cases hw; cases hk
  · have hm : mItem x fr op = none := by
      unfold mItem
      rw [if_neg (by rw [k0]; decide), if_neg (by rw [k0]; decide), if_neg (by rw [k0]; decide)]
    rw [h]
    refine ⟨⟨by simp [txnSibSafe], by simp [opPutKeys], by simp [opDelOps], ?_⟩,
      fun v => by simp [sibOkT]⟩
    rw [hm]; intro w hw; cases hw

theorem wsOk_mItem (x : InM) (fr : Int) (op : TOp) (w : WSetM) (h : mItem x fr op = some w) :
    WsOk w := by
  unfold mItem at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h; exact wsOk_union _ _ (branchOkL_ok _ _ _) (branchOkL_ok _ _ _)
  · cases h

theorem node_facts (x : InM) (fr : Int) (op : TOp) (k3 : op.Kind' = W64 3)
    (ht : BrFacts x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn)
    (he : BrFacts x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els) :
    OpFacts x fr op := by
  unfold OpFacts
  obtain ⟨t, htd⟩ : ∃ t, t = nodeTxL x fr (sint.Z op.Sub') := ⟨_, rfl⟩
  rw [← htd] at ht he
  have hm : mItem x fr op = some (unionL (branchOkL x t.idx t.thn).1 (branchOkL x t.idx t.els).1) := by
    unfold mItem
    rw [if_neg (by rw [k3]; decide), if_neg (by rw [k3]; decide), if_pos k3, ← htd]
  have hw := wOne_txnW x fr op k3
  rw [← htd] at hw
  obtain ⟨a1, b1, c1, d1⟩ := ht
  obtain ⟨a2, b2, c2, d2⟩ := he
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hw]; exact ⟨a1, a2⟩
  · rw [hw]; intro k hk
    simp only [opPutKeys, List.mem_append] at hk
    refine ⟨?_, _, hm, ?_⟩
    · rcases hk with hk | hk
      · exact (b1 k hk).1
      · exact (b2 k hk).1
    · rw [unionL_puts]
      rcases hk with hk | hk
      · exact Or.inl (b1 k hk).2
      · exact Or.inr (b2 k hk).2
  · rw [hw]; intro o ho k hk hin
    simp only [opDelOps, List.mem_append] at ho
    refine ⟨_, hm, ?_⟩
    rw [delCovL_union _ _ (branchOkL_ok _ _ _), Bool.or_eq_true]
    rcases ho with ho | ho
    · exact Or.inl (c1 o ho k hk hin)
    · exact Or.inr (c2 o ho k hk hin)
  · rw [hm]; intro w hw k hk; cases hw
    rcases (unionL_puts _ _ k).1 hk with hk | hk
    · exact d1 k hk
    · exact d2 k hk

theorem branch_items (x : InM) (fr : Int) (ops : List TOp) (h : (branchOkL x fr ops).2 = true) :
    (∀ op ∈ ops, subOk x fr op) ∧ pairsBad (ops.filterMap (mItem x fr)) = false ∧
      (branchOkL x fr ops).1 = (ops.filterMap (mItem x fr)).foldl unionL zW := by
  rw [branchOkL_unfold] at h ⊢
  by_cases hall : ∀ op ∈ ops, subOk x fr op
  · rw [boFold_some x fr ops [] hall, List.nil_append] at h ⊢
    cases hp : pairsBad (ops.filterMap (mItem x fr))
    · refine ⟨hall, rfl, ?_⟩
      simp [boFin, hp]
    · simp [boFin, hp] at h
  · rw [boFold_none x fr ops [] (Classical.byContradiction fun hc =>
      hall (fun op hop => Classical.byContradiction fun hn => hc ⟨op, hop, hn⟩))] at h
    cases h

theorem sib_list (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) (fr : Int) : ∀ l : List TOp,
    (∀ o ∈ l, o ∈ allOpsL x) → (∀ op ∈ l, OpFacts x fr op) →
    ((l.filterMap (mItem x fr)).map wIt).Pairwise compat → txnSibSafeL (wOpsL x fr l)
  | [], _, _, _ => by rw [wOpsL_nil]; simp [txnSibSafeL]
  | op :: l, hl, hf, hp => by
    have hl' : ∀ o ∈ l, o ∈ allOpsL x := fun o h => hl o (List.mem_cons_of_mem _ h)
    have hf' : ∀ o ∈ l, OpFacts x fr o := fun o h => hf o (List.mem_cons_of_mem _ h)
    have hop := hf op List.mem_cons_self
    rw [List.filterMap_cons] at hp
    have hpt : ((l.filterMap (mItem x fr)).map wIt).Pairwise compat := by
      cases hm : mItem x fr op with
      | none => rw [hm] at hp; exact hp
      | some w =>
        simp only [hm] at hp
        rw [List.map_cons, List.pairwise_cons] at hp
        exact hp.2
    rw [wOpsL_cons x hok fr op l hl]
    simp only [txnSibSafeL]
    refine ⟨?_, hop.1, sib_list x hok fr l hl' hf' hpt⟩
    intro v hv
    by_cases k3 : op.Kind' = W64 3
    · have hu := wOne_txnW x fr op k3
      rw [hu]
      simp only [sibOkT]
      intro k hk o ho
      rw [← hu] at hk
      obtain ⟨hk0, w, hw, hkw⟩ := hop.2.1 k hk
      obtain ⟨op', hop', rfl⟩ := mem_wOpsL x hok fr l hl' v hv
      cases hin : inRange o.key o.base.rangeEnd k
      · rfl
      · exfalso
        obtain ⟨w', hw', hcov⟩ := (hf' op' hop').2.2.1 o ho k hk0 hin
        simp only [hw] at hp
        rw [List.map_cons, List.pairwise_cons] at hp
        have hc := hp.1
        have hmem : w' ∈ l.filterMap (mItem x fr) := List.mem_filterMap.2 ⟨op', hop', hw'⟩
        have := ((hc (wIt w') (List.mem_map.2 ⟨w', hmem, rfl⟩)) k hk0).1
          (by simp [wIt, hkw])
        simp [wIt] at this
        rw [this.2] at hcov
        cases hcov
    · exact (leaf_facts x fr op (hok op (hl op List.mem_cons_self)) k3).2 v

/-- **A branch the model's `branchOk` accepts has its facts**, at every depth. -/
theorem br_facts (x : InM) (hx : ChkOk x) : ∀ (n : Nat) (fr : Int) (ops : List TOp),
    brMeasure x fr ops = n → (∀ o ∈ ops, o ∈ allOpsL x) → (branchOkL x fr ops).2 = true →
    BrFacts x fr ops := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro fr ops hn hops hok
  obtain ⟨hsub, hpb, heq⟩ := branch_items x fr ops hok
  have hfacts : ∀ op ∈ ops, OpFacts x fr op := by
    intro op hop
    by_cases k3 : op.Kind' = W64 3
    · have hne : ops ≠ [] := List.ne_nil_of_mem hop
      have hs := nodeTx_ops_sub x fr (sint.Z op.Sub')
      obtain ⟨a, b⟩ := hsub op hop k3
      exact node_facts x fr op k3
        (IH _ (by rw [← hn]; exact brMeasure_lt x fr _ ops hne _ (Or.inl rfl)) _ _ rfl
          (fun o h => hs o (List.mem_append_left _ h)) a)
        (IH _ (by rw [← hn]; exact brMeasure_lt x fr _ ops hne _ (Or.inr rfl)) _ _ rfl
          (fun o h => hs o (List.mem_append_right _ h)) b)
    · exact (leaf_facts x fr op (hx.ops op (hops op hop)) k3).1
  have hws : ∀ w ∈ ops.filterMap (mItem x fr), WsOk w := by
    intro w hw
    obtain ⟨op, _, hm⟩ := List.mem_filterMap.1 hw
    exact wsOk_mItem x fr op w hm
  have hputs : ∀ w ∈ ops.filterMap (mItem x fr), ∀ k ∈ w.puts, k ≠ [] := by
    intro w hw
    obtain ⟨op, hop, hm⟩ := List.mem_filterMap.1 hw
    exact (hfacts op hop).2.2.2 w hm
  obtain ⟨hU1, hU2⟩ := foldl_union_res _ zW wsOk_zW hws
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sib_list x hx.ops fr ops hops hfacts ((pairsBad_false_iff _ hputs).1 hpb)
  · intro k hk
    obtain ⟨u, hu, hku⟩ := (opsPutKeys_mem k _).1 hk
    obtain ⟨op, hop, rfl⟩ := mem_wOpsL x hx.ops fr ops hops u hu
    obtain ⟨hk0, w, hw, hkw⟩ := (hfacts op hop).2.1 k hku
    refine ⟨hk0, ?_⟩
    rw [heq, hU1]
    exact Or.inr (List.any_eq_true.2 ⟨w, List.mem_filterMap.2 ⟨op, hop, hw⟩, decide_eq_true hkw⟩)
  · intro o ho k hk hin
    obtain ⟨u, hu, hou⟩ := (opsDelOps_mem o _).1 ho
    obtain ⟨op, hop, rfl⟩ := mem_wOpsL x hx.ops fr ops hops u hu
    obtain ⟨w, hw, hcov⟩ := (hfacts op hop).2.2.1 o hou k hk hin
    rw [heq, hU2, Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.2 ⟨w, List.mem_filterMap.2 ⟨op, hop, hw⟩, hcov⟩)
  · intro k hk
    rw [heq, hU1] at hk
    rcases hk with hk | hk
    · cases hk
    · obtain ⟨w, hw, hkw⟩ := List.any_eq_true.1 hk
      exact hputs w hw k (of_decide_eq_true hkw)

/-- **A generated transaction the handler accepts has no nested transaction putting a key a later
sibling deletes.** -/
theorem genIn_sib (m : InM) (hx : ChkOk m) (htm : tooManyOpsL m (topTxL m) (W64 128) = false)
    (hr : txnRefusal (txW m) = none) :
    txnSibSafeL (txW m).thenOps ∧ txnSibSafeL (txW m).elseOps := by
  have h := txnRefusal_iff m hx htm
  change txnRefusal (txW m) = _ at h
  rw [hr] at h
  split at h
  · rename_i hb
    rw [Bool.and_eq_true] at hb
    rw [show txW m = _ from txnWireOf_txnOfIn m]
    exact ⟨(br_facts m hx _ (-1) m.thn rfl (fun o h => top_ops_sub m o (List.mem_append_left _ h)) hb.1).1,
      (br_facts m hx _ (-1) m.els rfl (fun o h => top_ops_sub m o (List.mem_append_right _ h)) hb.2).1⟩
  · cases h

/-! ## A generated transaction -/

/-- **A generated transaction meets `callTxn`'s premises.** -/
theorem genIn_txn (m : InM) (h : GenIn m) (hk : m.kind = W64 3) :
    ChkOk m ∧ txnDepthOk (txW m) ∧
    (txnRefusal (txW m) = none →
      txnNestOk (txW m) ∧ (txn.txnReadonly (txW m) = true → txnModelIn (txW m))) ∧
    txnSizeOk (txW m) ∧ txn.txnSerializable (txW m) = false ∧
    tooManyOpsL m (topTxL m) (W64 128) = false := by
  obtain ⟨hc, htm⟩ := genIn_chk m h hk
  have hne : m.thn ++ m.els ≠ [] := by
    obtain ⟨⟨-, -, -, -, -, -, h3⟩, -⟩ := h
    exact (h3 hk).2.2.2.1
  refine ⟨hc, genIn_depth m h.1 hk, fun hr => ?_, genIn_size m h.1 hk, genIn_serializable m hc hne, htm⟩
  obtain ⟨n1, n2⟩ := genIn_noCut m hc
  obtain ⟨s1, s2⟩ := genIn_sib m hc htm hr
  exact ⟨⟨n1, n2, s1, s2⟩, fun _ => genIn_modelIn m hc⟩

end pure

end etcd_txnlin
end EtcdGrove
end Perennial

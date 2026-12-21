/- Lean-first (no Rocq counterpart).

# A generated transaction through the namespace wrapper meets what its call needs (etcd-grove#100, 2026-12-19)

`genIn_txn`'s facts (`GenWire.lean`) of the prefixed wire transaction `(txW m).pfx nsPfx` the wrapper sends:
its keys not empty (before prefixing), its nesting depth, its size (keys and ends at most `5 + 3` bytes), its
nested shape and model facts; and the wrapper builder's size premises (`If`'s `cmpSizeOk`, `Then`'s and
`Else`'s `OpT.pfxSizeOkL`) of the comparisons and operation trees `callTxn` builds.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsTxnRefine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.GenWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open mvcc etcd_txnlin client github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section pure
variable [GooseExts]

/-! ## Lists -/

theorem keysNeL_iff : ∀ l : List TxnOp, TxnOp.keysNeL l ↔ ∀ o ∈ l, o.keysNe
  | [] => by simp [TxnOp.keysNeL]
  | o :: l => by simp [TxnOp.keysNeL, keysNeL_iff l]

theorem pfxSizeOkL_iff (p : GoString) : ∀ l : List OpT, OpT.pfxSizeOkL p l ↔ ∀ t ∈ l, OpT.pfxSizeOk p t
  | [] => by simp [OpT.pfxSizeOkL]
  | t :: l => by simp [OpT.pfxSizeOkL, pfxSizeOkL_iff p l]

theorem mem_pfxL {p : GoString} {l : List TxnOp} {o : TxnOp} (h : o ∈ TxnOp.pfxL p l) :
    ∃ o' ∈ l, o = o'.pfx p := by
  rw [TxnOp.pfxL_eq_map, List.mem_map] at h
  obtain ⟨o', h1, h2⟩ := h
  exact ⟨o', h1, h2.symm⟩

/-! ## Keys -/

theorem cmpM_key (c : Cmp) : (cmpM c).key = c.Key' := by
  unfold cmpM
  repeat' split
  all_goals simp [compareM, cmpKeyM]

theorem wOne_keysNe (x : InM) (fr : Int) (op : TOp) (hg : opOkG op) (k3 : op.Kind' ≠ W64 3) :
    (wOne x fr op).keysNe := by
  rcases wOne_leaf x fr op hg k3 with ⟨k1, h⟩ | ⟨k2, h⟩ | ⟨k0, h⟩
  · rw [h, putWireOf_putOpts]
    have hne := wks_ne _ (hg.2.2.2.1 k1).1
    unfold txn.putTxnOp
    split
    · simpa [TxnOp.keysNe, txn.putOpOf] using hne
    · split <;> simpa [TxnOp.keysNe, txn.putOpOf] using hne
  · rw [h]
    have hne := wks_ne _ (hg.2.2.2.2 k2).1
    simp only [TxnOp.keysNe, delW]
    rw [(deleteWireOf_delOpts op.Key' op.End' hne).1]
    exact hne
  · rw [h]
    have hne := wks_ne _ (hg.2.2.1 k0).1
    simp only [TxnOp.keysNe]
    rw [rangeW_eq _ _ _ hne]
    simpa [txn.rangeOpOf] using hne

theorem genIn_keysNe (m : InM) (hx : ChkOk m) : (txW m).keysNe := by
  have h := wTop_all m hx TxnOp.keysNe
    (fun fr op hop k3 => wOne_keysNe m fr op (hx.ops op hop) k3)
    (fun cs ts es hcs ht he => by
      simp only [TxnOp.keysNe, keysNeL_iff]
      refine ⟨fun c hc => ?_, ht, he⟩
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      rw [cmpM_key]; exact hx.cmps c' (hcs c' hc'))
  rw [show txW m = _ from txnWireOf_txnOfIn m]
  refine ⟨fun c hc => ?_, (keysNeL_iff _).2 h.1, (keysNeL_iff _).2 h.2⟩
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  rw [cmpM_key]; exact hx.cmps c' (List.mem_append_left _ hc')

/-! ## Nodes, depth, bytes -/

mutual
theorem nodes_pfx (p : GoString) : ∀ op : TxnOp, (op.pfx p).nodes = op.nodes
  | .get _ => by simp [TxnOp.pfx, TxnOp.nodes]
  | .put _ _ _ => by simp [TxnOp.pfx, TxnOp.nodes]
  | .delete _ => by simp [TxnOp.pfx, TxnOp.nodes]
  | .putKeep _ _ => by simp [TxnOp.pfx, TxnOp.nodes]
  | .putIgnVal _ _ => by simp [TxnOp.pfx, TxnOp.nodes]
  | .txn cs ts es => by
    simp only [TxnOp.pfx, TxnOp.nodes, List.length_map, nodesL_pfx p ts, nodesL_pfx p es]
theorem nodesL_pfx (p : GoString) :
    ∀ ts : List TxnOp, ((TxnOp.pfxL p ts).map TxnOp.nodes).sum = (ts.map TxnOp.nodes).sum
  | [] => rfl
  | t :: ts => by simp only [TxnOp.pfxL, List.map_cons, List.sum_cons, nodes_pfx p t, nodesL_pfx p ts]
end

theorem txnNodes_pfx (p : GoString) (t : TxnModel) : (t.pfx p).nodes = t.nodes := by
  simp only [TxnModel.nodes, TxnModel.pfx, List.length_map, nodesL_pfx]

theorem cmpBytes_pfx (N : Nat) (c : CmpModel) (h : c.bytesLe N) : (c.pfx nsPfx).bytesLe (N + 3) := by
  obtain ⟨h1, h2, h3⟩ := h
  have := pfxEnd_ns_length c.rangeEnd
  refine ⟨?_, ?_, ?_⟩ <;> simp only [CmpModel.pfx, List.length_append, nsPfx_length] <;> omega

mutual
theorem bytes_pfx (N : Nat) : ∀ op : TxnOp, op.bytesLe N → (op.pfx nsPfx).bytesLe (N + 3)
  | .get o, h => by
    rw [TxnOp.bytesLe] at h
    have := pfxEnd_ns_length o.base.rangeEnd
    simp only [TxnOp.pfx, TxnOp.bytesLe, OpFull.pfx, List.length_append, nsPfx_length]
    omega
  | .delete o, h => by
    rw [TxnOp.bytesLe] at h
    have := pfxEnd_ns_length o.base.rangeEnd
    simp only [TxnOp.pfx, TxnOp.bytesLe, OpFull.pfx, List.length_append, nsPfx_length]
    omega
  | .put k v l, h => by
    rw [TxnOp.bytesLe] at h
    simp only [TxnOp.pfx, TxnOp.bytesLe, List.length_append, nsPfx_length]
    omega
  | .putKeep k v, h => by
    rw [TxnOp.bytesLe] at h
    simp only [TxnOp.pfx, TxnOp.bytesLe, List.length_append, nsPfx_length]
    omega
  | .putIgnVal k l, h => by
    rw [TxnOp.bytesLe] at h
    simp only [TxnOp.pfx, TxnOp.bytesLe, List.length_append, nsPfx_length]
    omega
  | .txn cs ts es, h => by
    rw [TxnOp.bytesLe_txn] at h
    simp only [TxnOp.pfx]
    rw [TxnOp.bytesLe_txn]
    refine ⟨fun c hc => ?_, bytesL_pfx N ts h.2.1, bytesL_pfx N es h.2.2⟩
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact cmpBytes_pfx N c' (h.1 c' hc')
theorem bytesL_pfx (N : Nat) : ∀ ts : List TxnOp, (∀ o ∈ ts, o.bytesLe N) →
    ∀ o ∈ TxnOp.pfxL nsPfx ts, o.bytesLe (N + 3)
  | [], _, o, ho => by simp [TxnOp.pfxL] at ho
  | t :: ts, h, o, ho => by
    simp only [TxnOp.pfxL, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact bytes_pfx N t (h t List.mem_cons_self)
    · exact bytesL_pfx N ts (fun o h' => h o (List.mem_cons_of_mem _ h')) o ho
end

theorem txnBytes_pfx (N : Nat) (t : TxnModel) (h : t.bytesLe N) : (t.pfx nsPfx).bytesLe (N + 3) := by
  obtain ⟨hc, ht, he⟩ := h
  refine ⟨fun c hc' => ?_, bytesL_pfx N _ ht, bytesL_pfx N _ he⟩
  obtain ⟨c', h1, rfl⟩ := List.mem_map.1 hc'
  exact cmpBytes_pfx N c' (hc c' h1)

/-! ## Nested shape and model facts -/

mutual
theorem noCut_pfx (p : GoString) : ∀ op : TxnOp, txn.OpNoCut op → txn.OpNoCut (op.pfx p)
  | .get _, h => h
  | .put _ _ _, h => h
  | .delete _, h => h
  | .putKeep _ _, h => h
  | .putIgnVal _ _, h => h
  | .txn _ ts es, h => ⟨noCutL_pfx p ts h.1, noCutL_pfx p es h.2⟩
theorem noCutL_pfx (p : GoString) : ∀ ops : List TxnOp, txn.OpsNoCut ops → txn.OpsNoCut (TxnOp.pfxL p ops)
  | [], h => h
  | op :: ops, h => ⟨noCut_pfx p op h.1, noCutL_pfx p ops h.2⟩
end

mutual
theorem putKeys_pfx (p : GoString) : ∀ op : TxnOp, opPutKeys (op.pfx p) = (opPutKeys op).map (p ++ ·)
  | .get _ => rfl
  | .put _ _ _ => rfl
  | .delete _ => rfl
  | .putKeep _ _ => rfl
  | .putIgnVal _ _ => rfl
  | .txn _ ts es => by
    simp only [TxnOp.pfx, opPutKeys, putKeysL_pfx p ts, putKeysL_pfx p es, List.map_append]
theorem putKeysL_pfx (p : GoString) :
    ∀ ops : List TxnOp, opsPutKeys (TxnOp.pfxL p ops) = (opsPutKeys ops).map (p ++ ·)
  | [] => rfl
  | op :: ops => by simp only [TxnOp.pfxL, opsPutKeys, putKeys_pfx p op, putKeysL_pfx p ops, List.map_append]
end

mutual
theorem delOps_pfx (p : GoString) : ∀ op : TxnOp, opDelOps (op.pfx p) = (opDelOps op).map (OpFull.pfx p)
  | .get _ => rfl
  | .put _ _ _ => rfl
  | .delete _ => rfl
  | .putKeep _ _ => rfl
  | .putIgnVal _ _ => rfl
  | .txn _ ts es => by
    simp only [TxnOp.pfx, opDelOps, delOpsL_pfx p ts, delOpsL_pfx p es, List.map_append]
theorem delOpsL_pfx (p : GoString) :
    ∀ ops : List TxnOp, opsDelOps (TxnOp.pfxL p ops) = (opsDelOps ops).map (OpFull.pfx p)
  | [] => rfl
  | op :: ops => by simp only [TxnOp.pfxL, opsDelOps, delOps_pfx p op, delOpsL_pfx p ops, List.map_append]
end

theorem sibOkT_pfx (p : GoString) (hp : PfxGood p) (u v : TxnOp) (h : sibOkT u v) :
    sibOkT (u.pfx p) (v.pfx p) := by
  cases u with
  | txn cs ts es =>
    simp only [sibOkT] at h
    simp only [TxnOp.pfx, sibOkT]
    intro k hk o ho
    have hk' : k ∈ opPutKeys ((TxnOp.txn cs ts es).pfx p) := by simpa [TxnOp.pfx] using hk
    rw [putKeys_pfx, List.mem_map] at hk'
    obtain ⟨k', hk', rfl⟩ := hk'
    rw [delOps_pfx, List.mem_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    simp only [OpFull.pfx]
    rw [inRange_pfx p hp]
    exact h k' hk' o' ho'
  | _ => simp [TxnOp.pfx, sibOkT]

mutual
theorem sibSafe_pfx (p : GoString) (hp : PfxGood p) : ∀ op : TxnOp, txnSibSafe op → txnSibSafe (op.pfx p)
  | .get _, h => h
  | .put _ _ _, h => h
  | .delete _, h => h
  | .putKeep _ _, h => h
  | .putIgnVal _ _, h => h
  | .txn _ ts es, h => ⟨sibSafeL_pfx p hp ts h.1, sibSafeL_pfx p hp es h.2⟩
theorem sibSafeL_pfx (p : GoString) (hp : PfxGood p) :
    ∀ ops : List TxnOp, txnSibSafeL ops → txnSibSafeL (TxnOp.pfxL p ops)
  | [], h => h
  | op :: ops, h => by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun v hv => ?_, sibSafe_pfx p hp op h2, sibSafeL_pfx p hp ops h3⟩
    obtain ⟨v', hv', rfl⟩ := mem_pfxL hv
    exact sibOkT_pfx p hp op v' (h1 v' hv')
end

theorem nestOk_pfx (p : GoString) (hp : PfxGood p) (t : TxnModel) (h : txnNestOk t) : txnNestOk (t.pfx p) :=
  ⟨noCutL_pfx p _ h.1, noCutL_pfx p _ h.2.1, sibSafeL_pfx p hp _ h.2.2.1, sibSafeL_pfx p hp _ h.2.2.2⟩

theorem modelIn_pfx (p : GoString) (t : TxnModel) (h : txnModelIn t) : txnModelIn (t.pfx p) := by
  intro o ho
  have ho' : TxnOp.get o ∈ TxnOp.pfxL p (t.thenOps ++ t.elseOps) := by
    rw [TxnOp.pfxL_eq_map, List.map_append, ← TxnOp.pfxL_eq_map, ← TxnOp.pfxL_eq_map]; exact ho
  obtain ⟨o', ho1, he⟩ := mem_pfxL ho'
  cases o' with
  | get g =>
    simp only [TxnOp.pfx, TxnOp.get.injEq] at he
    subst he
    exact h g ho1
  | _ => simp [TxnOp.pfx] at he

/-! ## The builder's size premises -/

theorem smallOp_ok (o : OpFull) (h : o.key.length + o.base.rangeEnd.length + o.val.length ≤ 1024) :
    opSizeOk (o.pfx nsPfx) := opSizeOk_ns_of_small o h

theorem opTL_leaf_small (x : InM) (fr : Int) (op : TOp) (hg : opOkG op) (k3 : op.Kind' ≠ W64 3) :
    OpT.pfxSizeOk nsPfx (opTL x fr op) := by
  by_cases k1 : op.Kind' = W64 1
  · rw [opTL_put x fr op k1]
    simp only [OpT.pfxSizeOk]
    apply smallOp_ok
    obtain ⟨hkey, hiv⟩ := hg.2.2.2.1 k1
    have hv := ignVal_len hiv
    have hkl := wks_len _ hkey
    unfold putOptsM
    by_cases h1 : op.Ign' &&& W64 1 = W64 0 <;> by_cases h2 : op.Ign' &&& W64 2 = W64 0 <;>
      simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;>
      simp [opPutModel, opFold, OpFull.putInit, withIgnoreValueM, withIgnoreLeaseM,
        OpFull.newOp, OpModel.zero] <;> omega
  by_cases k2 : op.Kind' = W64 2
  · rw [opTL_del x fr op k2]
    simp only [OpT.pfxSizeOk]
    apply smallOp_ok
    obtain ⟨hkey, he⟩ := hg.2.2.2.2 k2
    have hne := wks_ne _ hkey
    have hel := endOk_len _ he
    have hkl := wks_len _ hkey
    unfold delOptsM endOptsM
    by_cases h1 : op.End' = fromKeyS
    · rw [h1]
      simp [opDeleteModel, opFold, OpFull.deleteInit, withFromKeyM, hne, fromKeyS, OpFull.newOp,
        OpModel.zero]
      omega
    · by_cases h2 : op.End' = []
      · rw [h2]
        simp [opDeleteModel, opFold, OpFull.deleteInit, OpFull.newOp, OpModel.zero, fromKeyS]
        omega
      · simp [h1, h2, opDeleteModel, opFold, OpFull.deleteInit, withRangeM, OpFull.newOp, OpModel.zero]
        omega
  by_cases k0 : op.Kind' = W64 0
  · rw [opTL_get x fr op k0]
    simp only [OpT.pfxSizeOk]
    apply smallOp_ok
    obtain ⟨hkey, he, -⟩ := hg.2.2.1 k0
    have hne := wks_ne _ hkey
    obtain ⟨h1, h2, h3⟩ := getModel_size op.Key' op.End' op.Opt' hne
    have := endOk_len _ he
    rw [h1, h3, wks_len _ hkey]
    simp only [List.length_nil]
    omega
  exfalso
  obtain ⟨h0, h4, -⟩ := hg
  rcases (show sint.Z op.Kind' = 0 ∨ sint.Z op.Kind' = 1 ∨ sint.Z op.Kind' = 2 ∨ sint.Z op.Kind' = 3 by omega)
    with h | h | h | h
  · exact k0 (by word)
  · exact k1 (by word)
  · exact k2 (by word)
  · exact k3 (by word)

/-- **A property of every operation tree of a generated input, at every depth** (as `wOpsL_all`). -/
theorem opTL_all (x : InM) (_hx : ChkOk x) (Q : OpT → Prop)
    (hleaf : ∀ fr op, op ∈ allOpsL x → op.Kind' ≠ W64 3 → Q (opTL x fr op))
    (hnode : ∀ (o : OpFull) (cs : List Cmp) (ts es : List OpT), (∀ c ∈ cs, c ∈ allCmpsL x) →
      (∀ t ∈ ts, Q t) → (∀ t ∈ es, Q t) → Q (.txn o (cs.map cmpM) ts es)) :
    ∀ (n : Nat) (fr : Int), msr x fr true = n → ∀ ops : List TOp, (∀ o ∈ ops, o ∈ allOpsL x) →
      ∀ t ∈ ops.map (opTL x fr), Q t := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro fr hn ops hops w hw
  obtain ⟨op, hop, rfl⟩ := List.mem_map.1 hw
  by_cases k3 : op.Kind' = W64 3
  · have k1 : op.Kind' ≠ W64 1 := by rw [k3]; decide
    have k2 : op.Kind' ≠ W64 2 := by rw [k3]; decide
    have k0 : op.Kind' ≠ W64 0 := by rw [k3]; decide
    rw [opTL_txn x fr op k1 k2 k0]
    obtain ⟨t, ht⟩ : ∃ t, t = nodeTxL x fr (sint.Z op.Sub') := ⟨_, rfl⟩
    rw [← ht]
    have hsub := nodeTx_ops_sub x fr (sint.Z op.Sub')
    have hcs := nodeTx_cmps_sub x fr (sint.Z op.Sub')
    rw [← ht] at hsub hcs
    have hbr : ∀ l : List TOp, (l = t.thn ∨ l = t.els) → ∀ o ∈ l.map (opTL x t.idx), Q o := by
      intro l hl
      by_cases he : t.thn = [] ∧ t.els = []
      · rcases hl with rfl | rfl
        · rw [he.1]; intro o ho; cases ho
        · rw [he.2]; intro o ho; cases ho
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
    exact hnode _ _ _ _ hcs (hbr t.thn (Or.inl rfl)) (hbr t.els (Or.inr rfl))
  · exact hleaf fr op (hops op hop) k3

theorem cmpM_sizeOk (c : Cmp) (hc : cmpOkG c) : cmpSizeOk ((cmpM c).pfx nsPfx) := by
  obtain ⟨h1, h2, -⟩ := cmpM_bytes c hc
  have := pfxEnd_ns_length (cmpM c).rangeEnd
  unfold cmpSizeOk
  simp only [CmpModel.pfx, List.length_append, nsPfx_length]
  omega

/-- **What a generated transaction's call through the wrapper needs** (see the file header). -/
theorem genIn_txn_ns (m : InM) (h : GenIn m) (hk : m.kind = W64 3) :
    (txW m).keysNe ∧ txnDepthOk ((txW m).pfx nsPfx) ∧ txnSizeOk ((txW m).pfx nsPfx) ∧
    (txnRefusal (txW m) = none →
      txnNestOk ((txW m).pfx nsPfx) ∧
        (txn.txnReadonly ((txW m).pfx nsPfx) = true → txnModelIn ((txW m).pfx nsPfx))) ∧
    (∀ c ∈ m.cmps.map cmpM, cmpSizeOk (c.pfx nsPfx)) ∧
    OpT.pfxSizeOkL nsPfx (m.thn.map (opTL m (-1))) ∧ OpT.pfxSizeOkL nsPfx (m.els.map (opTL m (-1))) := by
  obtain ⟨hc, hdepth, hnest, hsz, -, -⟩ := genIn_txn m h hk
  have hcg : ∀ c ∈ allCmpsL m, cmpOkG c := by
    obtain ⟨⟨-, -, -, -, -, -, h3⟩, -⟩ := h
    exact fun c hcm => ((h3 hk).2.2.2.2.1 c hcm)
  have hnodes := genIn_nodes m h.1 hk
  have hbytes := txnBytes_pfx 5 (txW m) (genIn_bytes m h.1 hk)
  have hn' : ((txW m).pfx nsPfx).nodes ≤ 1408 := by rw [txnNodes_pfx]; exact hnodes
  have hQ := opTL_all m hc (OpT.pfxSizeOk nsPfx)
    (fun fr op hop k3 => opTL_leaf_small m fr op (hc.ops op hop) k3)
    (fun o cs ts es hcs ht he => by
      simp only [OpT.pfxSizeOk, pfxSizeOkL_iff]
      refine ⟨fun c hc' => ?_, ht, he⟩
      obtain ⟨c', h1, rfl⟩ := List.mem_map.1 hc'
      exact cmpM_sizeOk c' (hcg c' (hcs c' h1)))
  refine ⟨genIn_keysNe m hc, ?_, txnSizeOk_of_bounds hbytes hn' (by omega), fun hr => ?_, ?_, ?_, ?_⟩
  · have h2 := modelDepth_le_nodes ((txW m).pfx nsPfx)
    unfold txnDepthOk EtcdPb.pbRecursionLimit
    omega
  · obtain ⟨hn, hm⟩ := hnest hr
    refine ⟨nestOk_pfx nsPfx pfxGood_nsPfx _ hn, fun hro => modelIn_pfx nsPfx _ (hm ?_)⟩
    rwa [txnReadonly_pfx] at hro
  · intro c hc'
    obtain ⟨c', h1, rfl⟩ := List.mem_map.1 hc'
    exact cmpM_sizeOk c' (hcg c' (List.mem_append_left _ h1))
  · exact (pfxSizeOkL_iff _ _).2 (hQ _ _ rfl _ (fun o h' => top_ops_sub m o (List.mem_append_left _ h')))
  · exact (pfxSizeOkL_iff _ _).2 (hQ _ _ rfl _ (fun o h' => top_ops_sub m o (List.mem_append_right _ h')))

end pure

end etcd_dist
end EtcdGrove
end Perennial

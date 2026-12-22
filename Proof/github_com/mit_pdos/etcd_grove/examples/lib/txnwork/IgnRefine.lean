/-
Lean-first (no Rocq counterpart).

# txnwork: a transaction's key-not-found refusal, the server's against the model's (kvscw, #84, 2026-12-06)

The server refuses the transaction `callTxn` sends for a generated input `x` at the state `σ` with
`ErrKeyNotFound` (`txnRefusedAt`: a writing transaction whose taken branch has a flagged put of a key
missing at `σ`) exactly when the model's `ignOk` fails on `gstOf σ` (the model's `Fail 1`):
`txnRefusedAt_iff`. The pieces: a comparison's verdict (`cmpHolds` of `cmpM c` is `holds c` on the
entries, `holdsL_cmpM`), so both take the same branches at every depth, and a branch's flagged puts
(`PathsIgnOk` of the wire operations is `ignOk`'s loop, `ignOk_path`, by the nesting measure). A
transaction the model refuses so has a put or a nested transaction in its taken branch, so it is not
read-only. Heap-free; a defs module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.IvRefine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Refine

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

/-! ## Comparisons -/

/-- The entries of a sorted state are sorted. -/
theorem keysSorted_map (s : List EtcdKv) (hs : s.Pairwise etcdKvLess) : KeysSorted (s.map entOf) := by
  unfold KeysSorted
  rw [List.pairwise_map]
  exact hs

/-- A lookup in the entries of a sorted state is its key-value. -/
theorem lookupL_map (s : List EtcdKv) (hs : s.Pairwise etcdKvLess) (k : GoString) :
    lookupL (s.map entOf) k =
      match mvcc.findKey k s with | some e => ((entOf e).r', true) | none => (zVR, false) := by
  rw [lookupL_sorted k _ (keysSorted_map s hs), findE_map_entOf]
  cases mvcc.findKey k s <;> rfl

/-- A sign of an ordering, as `bytes.Compare`. -/
def ordSign (d : Ordering) : Int := cmpSign (decide (d = .lt)) (decide (d = .eq))

theorem int64Cmp_cmpW (a b : w64) : int64Cmp a b = ordSign (cmpW a b) := by
  unfold int64Cmp ordSign cmpW cmpZ
  by_cases h1 : sint.Z a < sint.Z b
  · have : a ≠ b := by intro h; subst h; omega
    simp [h1, this]
  · by_cases h2 : sint.Z b < sint.Z a
    · have : a ≠ b := by intro h; subst h; omega
      simp [h1, h2, this]
    · have : a = b := by
        have : sint.Z a = sint.Z b := by omega
        word
      subst this
      simp

theorem bytesCmp_cmpS (a b : GoString) : bytesCmp a b = ordSign (cmpS a b) := by
  unfold bytesCmp ordSign cmpS
  by_cases h1 : go.GoStringLt a b
  · have : a ≠ b := by intro h; subst h; exact go.goStringLt_irrefl _ h1
    simp [h1, this]
  · by_cases h2 : go.GoStringLt b a
    · have : a ≠ b := by intro h; subst h; exact go.goStringLt_irrefl _ h2
      simp [h1, h2, this]
    · have : a = b := go.goStringLt_eq_of_not_lt h1 h2
      subst this
      simp [go.goStringLt_irrefl]

/-- The model's operator on an ordering. -/
def holdsOrd (r : w64) (d : Ordering) : Bool :=
  if r = W64 1 then decide (d ≠ .eq)
  else if r = W64 2 then decide (d = .gt)
  else if r = W64 3 then decide (d = .lt)
  else decide (d = .eq)

theorem cmpOpL_holds (r : w64) (d : Ordering) : (cmpOpL r).holds (ordSign d) = holdsOrd r d := by
  unfold cmpOpL holdsOrd ordSign cmpSign
  by_cases h1 : r = W64 1
  · cases d <;> simp [h1, CmpOp.holds]
  by_cases h2 : r = W64 2
  · have h1' := h1; simp at h1'
    cases d <;> simp [h2, h1', CmpOp.holds]
  by_cases h3 : r = W64 3
  · have h1' := h1; have h2' := h2; simp at h1' h2'
    cases d <;> simp [h3, h1', h2', CmpOp.holds]
  · simp at h1 h2 h3
    cases d <;> simp [h1, h2, h3, CmpOp.holds]

/-- `holdsVR`'s verdict: the operator `Result` on the ordering its kind reads. -/
theorem holdsVRL_eq (r : VR) (c : Cmp) :
    holdsVRL r c = holdsOrd c.Result'
      (if c.Kind' = W64 0 then cmpS r.Val' c.Val'
       else if c.Kind' = W64 4 then cmpW (W64 0) c.Num'
       else if c.Kind' = W64 1 then cmpW r.Ver' c.Num'
       else if c.Kind' = W64 3 then cmpW r.Create' c.Num'
       else cmpW r.Mod' c.Num') := by
  unfold holdsVRL holdsOrd
  rfl

/-- A comparison's range does not change its test of one key-value. -/
theorem cmpKv_cmpM (c : Cmp) (v : EtcdKv) : cmpKv (cmpM c) v = cmpKv (cmpBaseM c) v := by
  unfold cmpM
  split <;> rfl

/-- A comparison's range does not change its target. -/
theorem cmpM_target (c : Cmp) : (cmpM c).target = (cmpBaseM c).target := by
  unfold cmpM
  split <;> rfl

/-- **A comparison's verdict on one key-value of lease `0` is the server's** (`holdsVR`'s `CLease`
reads `0`: `leaseZ`). -/
theorem holdsVRL_cmpKv (c : Cmp) (v : EtcdKv) (hl : v.lease = W64 0) :
    holdsVRL (entOf v).r' c = cmpKv (cmpM c) v := by
  rw [cmpKv_cmpM, holdsVRL_eq]
  by_cases k0 : c.Kind' = W64 0
  · simp [k0, cmpBaseM, compareM, cmpKeyM, cmpKv, entOf, kvOfE, bytesCmp_cmpS, cmpOpL_holds]
  have k0' := k0; simp at k0'
  by_cases k4 : c.Kind' = W64 4
  · simp [k4, cmpBaseM, compareM, cmpKeyM, cmpKv, hl, int64Cmp_cmpW, cmpOpL_holds]
  have k4' := k4; simp at k4'
  by_cases k1 : c.Kind' = W64 1
  · simp [k1, cmpBaseM, compareM, cmpKeyM, cmpKv, entOf, kvOfE, int64Cmp_cmpW, cmpOpL_holds]
  have k1' := k1; simp at k1'
  by_cases k3 : c.Kind' = W64 3
  · simp [k3, cmpBaseM, compareM, cmpKeyM, cmpKv, entOf, kvOfE, int64Cmp_cmpW, cmpOpL_holds]
  · have k3' := k3; simp at k3'
    simp [k0', k1', k3', k4', cmpBaseM, compareM, cmpKeyM, cmpKv, entOf, kvOfE, int64Cmp_cmpW,
      cmpOpL_holds]

/-- **A comparison's verdict on an empty range is the server's**: a value comparison fails, another
compares the zero key-value (lease `0`). -/
theorem holdsVRL_zero (c : Cmp) (k : GoString) :
    (!decide (c.Kind' = W64 0) && holdsVRL zVR c) =
      ((cmpM c).target != .value && cmpKv (cmpM c) (zeroKv k)) := by
  rw [cmpKv_cmpM, cmpM_target, holdsVRL_eq]
  by_cases k0 : c.Kind' = W64 0
  · simp [k0, cmpBaseM, compareM, cmpKeyM]
  have k0' := k0; simp at k0'
  by_cases k4 : c.Kind' = W64 4
  · simp [k4, cmpBaseM, compareM, cmpKeyM, cmpKv, zeroKv, int64Cmp_cmpW, cmpOpL_holds]
  have k4' := k4; simp at k4'
  by_cases k1 : c.Kind' = W64 1
  · simp [k1, cmpBaseM, compareM, cmpKeyM, cmpKv, zeroKv, zVR, int64Cmp_cmpW, cmpOpL_holds]
  have k1' := k1; simp at k1'
  by_cases k3 : c.Kind' = W64 3
  · simp [k3, cmpBaseM, compareM, cmpKeyM, cmpKv, zeroKv, zVR, int64Cmp_cmpW, cmpOpL_holds]
  · have k3' := k3; simp at k3'
    simp [k0', k1', k3', k4', cmpBaseM, compareM, cmpKeyM, cmpKv, zeroKv, zVR, int64Cmp_cmpW,
      cmpOpL_holds]

theorem all_congr_mem {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.all p = l.all q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.all_cons, List.all_cons, h a List.mem_cons_self,
      all_congr_mem l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- **A comparison's verdict on the entries is the server's** (`applyCompare`), on a store of lease-`0`
key-values (`leaseZ`). -/
theorem holdsL_cmpM (s : List EtcdKv) (hl : leaseZ s) (c : Cmp) :
    holdsL (s.map entOf) c = cmpHolds s (cmpM c) := by
  have hkey : (cmpM c).key = c.Key' := cmpM_key c
  have hend : (cmpM c).rangeEnd = c.End' := cmpM_end c
  have hfil : (s.map entOf).filter (fun e => inRangeL e.key' c.Key' c.End') =
      (s.filter (fun v => inRange c.Key' c.End' v.key)).map entOf := by
    rw [List.filter_map]
    congr 1
  unfold holdsL cmpHolds
  simp only
  rw [hkey, hend, hfil]
  by_cases hsel : s.filter (fun v => inRange c.Key' c.End' v.key) = []
  · rw [hsel, List.map_nil, if_pos rfl, if_pos rfl]
    exact holdsVRL_zero c c.Key'
  · have hm : (s.filter (fun v => inRange c.Key' c.End' v.key)).map entOf ≠ [] := by
      intro h; exact hsel (List.map_eq_nil_iff.1 h)
    rw [if_neg hm, if_neg hsel, List.all_map]
    exact all_congr_mem _ (fun v hv => holdsVRL_cmpKv c v (hl v (List.mem_filter.1 hv).1))

/-- **The comparisons' verdict on the entries is the server's.** -/
theorem holdsAllL_cmpM (s : List EtcdKv) (hl : leaseZ s) (cs : List Cmp) :
    holdsAllL (s.map entOf) cs = (cs.map cmpM).all (cmpHolds s) := by
  unfold holdsAllL
  rw [List.all_map]
  congr 1
  funext c
  exact holdsL_cmpM s hl c

/-! ## Flagged puts -/

/-- A wire put's path: a flagged put needs its key. -/
theorem pathIgnOk_put (s : List EtcdKv) (op : TOp) (hg : opOkG op) (k1 : op.Kind' = W64 1) (fr : Int)
    (x : InM) :
    txn.PathIgnOk s (wOne x fr op) ↔ (op.Ign' ≠ W64 0 → (mvcc.findKey op.Key' s).isSome) := by
  have hr := (hg.2.2.2.1 k1).2
  unfold wOne
  rw [if_pos k1, putWireOf_putOpts]
  unfold txn.putTxnOp txn.putOpOf
  rcases ign_cases op.Ign' ⟨hr.1, hr.2.1⟩ with h | h | h | h <;> rw [h] <;>
    simp (config := { decide := true }) [txn.PathIgnOk]

theorem wOne_txnW (x : InM) (fr : Int) (op : TOp) (k3 : op.Kind' = W64 3) :
    wOne x fr op = .txn ((nodeTxL x fr (sint.Z op.Sub')).cmps.map cmpM)
      (wOpsL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn)
      (wOpsL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els) := by
  unfold wOne
  rw [if_neg (by rw [k3]; decide), if_neg (by rw [k3]; decide), if_neg (by rw [k3]; decide)]

theorem pathsIgnOk_cons (s : List EtcdKv) (a : TxnOp) (l : List TxnOp) :
    txn.PathsIgnOk s (a :: l) ↔ txn.PathIgnOk s a ∧ txn.PathsIgnOk s l := by
  simp only [txn.PathsIgnOk]

theorem pathsIgnOk_nil (s : List EtcdKv) : txn.PathsIgnOk s [] := by
  simp only [txn.PathsIgnOk]

/-- **`ignOk` on the entries is the server's `PathsIgnOk` of the taken branch's wire operations**, at
every depth. -/
theorem ignOk_path (x : InM) (hx : ChkOk x) (s : List EtcdKv) (hs : s.Pairwise etcdKvLess)
    (hl : leaseZ s) :
    ∀ (n : Nat) (t : TxM), txMeasure x t = n → OpsIn x (t.thn ++ t.els) →
      (ignOkL x (s.map entOf) t = true ↔
        txn.PathsIgnOk s (wOpsL x t.idx (if holdsAllL (s.map entOf) t.cmps then t.thn else t.els))) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro t hn hops
  rw [ignOkL_unfold]
  generalize hb : (if holdsAllL (s.map entOf) t.cmps then t.thn else t.els) = br
  have hbr : ∀ op ∈ br, op ∈ t.thn ++ t.els := by
    intro op hop; rw [← hb] at hop
    split at hop
    · exact List.mem_append_left _ hop
    · exact List.mem_append_right _ hop
  have hsub : ∀ op ∈ br, op.Kind' = W64 3 →
      (ignOkL x (s.map entOf) (nodeTxL x t.idx (sint.Z op.Sub')) = true ↔
        txn.PathIgnOk s (wOne x t.idx op)) := by
    intro op hop k3
    have hne : t.thn ≠ [] ∨ t.els ≠ [] := ne_of_mem_app (hbr op hop)
    have hlt := txMeasure_lt x t (sint.Z op.Sub') hne
    rw [IH _ (hn ▸ hlt) _ rfl (fun o h => nodeTx_ops_sub x t.idx (sint.Z op.Sub') o h)]
    rw [wOne_txnW x t.idx op k3]
    simp only [txn.PathIgnOk]
    rw [← holdsAllL_cmpM s hl]
    cases holdsAllL (s.map entOf) (nodeTxL x t.idx (sint.Z op.Sub')).cmps <;> simp
  clear hb
  induction br with
  | nil => simp [wOpsL_nil, pathsIgnOk_nil]
  | cons op ops ih =>
    have hin : ∀ o ∈ op :: ops, o ∈ allOpsL x := fun o h => hops o (hbr o h)
    have ih' := ih (fun o h => hbr o (List.mem_cons_of_mem _ h))
      (fun o h hk => hsub o (List.mem_cons_of_mem _ h) hk)
    rw [wOpsL_cons x hx.ops t.idx op ops hin, pathsIgnOk_cons, List.all_cons, Bool.and_eq_true]
    refine and_congr ?_ ih'
    have hg := hx.ops op (hin op List.mem_cons_self)
    rcases kind4 op hg with k | k | k | k
    · simp [k, wOne, txn.PathIgnOk]
    · rw [pathIgnOk_put s op hg k t.idx x, lookupL_map s hs]
      cases hf : mvcc.findKey op.Key' s <;> simp [k]
    · simp [k, wOne, txn.PathIgnOk]
    · rw [← hsub op List.mem_cons_self k]
      simp [k]

/-! ## Read-only transactions -/

theorem pathsIgnOk_of_gets (s : List EtcdKv) :
    ∀ l : List TxnOp, l.all txn.opIsGet = true → txn.PathsIgnOk s l
  | [], _ => pathsIgnOk_nil s
  | a :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [pathsIgnOk_cons]
    refine ⟨?_, pathsIgnOk_of_gets s l h.2⟩
    cases a <;> simp_all [txn.opIsGet, txn.PathIgnOk]

/-- **The server refuses the transaction `callTxn` sends for a generated input with
`ErrKeyNotFound` exactly when the model's `ignOk` fails** (its `Fail 1`). -/
theorem txnRefusedAt_iff (x : InM) (hx : ChkOk x) (σ : KVState) (hl : leaseZ σ.kvs) :
    txnRefusedAt (txnWireOf (txnOfIn x)) σ ↔ ignOkL x (gstOf σ).kvs (topTxL x) = false := by
  have hs := σ.kvs_sorted
  have hok : txn.txnOk σ.kvs (txnWireOf (txnOfIn x)) = holdsAllL (gstOf σ).kvs x.cmps := by
    rw [txnWireOf_txnOfIn]
    unfold gstOf
    rw [holdsAllL_cmpM σ.kvs hl]
  have hbr : (txnWireOf (txnOfIn x)).branch (txn.txnOk σ.kvs (txnWireOf (txnOfIn x))) =
      wOpsL x (-1) (if holdsAllL (gstOf σ).kvs x.cmps then x.thn else x.els) := by
    rw [hok, txnWireOf_txnOfIn]
    unfold TxnModel.branch
    split <;> simp_all
  have hg : (gstOf σ).kvs = σ.kvs.map entOf := rfl
  have hpath : ignOkL x (σ.kvs.map entOf) (topTxL x) = true ↔
      txn.PathsIgnOk σ.kvs (wOpsL x (-1) (if holdsAllL (σ.kvs.map entOf) x.cmps then x.thn else x.els)) :=
    ignOk_path x hx σ.kvs hs hl _ (topTxL x) rfl
      (fun o h => by unfold allOpsL; exact List.mem_append_left _ h)
  unfold txnRefusedAt
  rw [hbr, hg]
  constructor
  · intro h
    cases hi : ignOkL x (σ.kvs.map entOf) (topTxL x)
    · rfl
    · exact absurd (hpath.1 hi) h.2
  · intro h
    have hn : ¬ txn.PathsIgnOk σ.kvs
        (wOpsL x (-1) (if holdsAllL (σ.kvs.map entOf) x.cmps then x.thn else x.els)) := by
      intro hp; rw [hpath.2 hp] at h; cases h
    refine ⟨?_, hn⟩
    cases hro : txn.txnReadonly (txnWireOf (txnOfIn x))
    · rfl
    · exfalso
      apply hn
      apply pathsIgnOk_of_gets
      unfold txn.txnReadonly at hro
      rw [txnWireOf_txnOfIn] at hro
      simp only at hro
      rw [List.all_eq_true] at hro ⊢
      intro o ho
      apply hro
      split at ho
      · exact List.mem_append_left _ ho
      · exact List.mem_append_right _ ho

end pure

end etcd_txnlin
end EtcdGrove
end Perennial

/-
**What etcd's run of a client's transaction says at the adapter's model, nested transactions included** (#102 item 14).
Lean-first (no Rocq counterpart). `ServerKVTxnDefs.lean` and `KMTxnDefs.lean` have the flat case.

* `txnServed t`: the transactions etcd answers as the client's model says. Every get is exact (`getExact`), and a
  nested transaction comes first in its list. etcd evaluates a nested transaction's comparisons on the state before the
  whole run, the model on the state the nested transaction meets; for a first operation these are the same
  (`opsStable_served`).
* `srvOps_wrote`, `commit_rev_wrote`: a run changed nothing exactly if its results say so, and makes a revision
  exactly if they say it wrote; at any depth.
* `runTxn_under`: the model's run on the state restricted to a prefix; at any depth.
* `km_run`: the run a client's update saw, as the model states it (its verdict, its results, the states before and
  after, its revision), whether it wrote or not.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KMTxnDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ## The transactions -/

mutual
/-- An operation etcd answers as the model says, if it is the first of its list. -/
def opServed : TxnOp → Prop
  | .get o => o.getExact
  | .txn _ ts es => opsServed ts ∧ opsServed es
  | _ => True

/-- Operations etcd answers as the model says: a nested transaction only first. -/
def opsServed : List TxnOp → Prop
  | [] => True
  | op :: ops => opServed op ∧ ∀ o ∈ ops, TxnOp.plain o ∧ ∀ g, o = .get g → g.getExact
end

/-- **A transaction etcd answers as the model says** (see the file header). -/
def txnServed (t : TxnModel) : Prop := opsServed t.thenOps ∧ opsServed t.elseOps

theorem opServed_plain {op : TxnOp} (hp : TxnOp.plain op) (hg : ∀ g, op = .get g → g.getExact) : opServed op := by
  cases op with
  | get o => exact hg o rfl
  | txn _ _ _ => exact hp.elim
  | _ => trivial

/-- Operations none of which is nested. -/
theorem opsServed_plain : ∀ {ops : List TxnOp}, (∀ o ∈ ops, TxnOp.plain o ∧ ∀ g, o = .get g → g.getExact) → opsServed ops
  | [], _ => trivial
  | op :: _, h => ⟨opServed_plain (h op List.mem_cons_self).1 (h op List.mem_cons_self).2,
      fun o ho => h o (List.mem_cons_of_mem _ ho)⟩

theorem txnServed_branch {t : TxnModel} (h : txnServed t) (ok : Bool) : opsServed (t.branch ok) := by
  cases ok
  · exact h.2
  · exact h.1

mutual
theorem opStable_served (s : List EtcdKv) (r : w64) : ∀ op : TxnOp, opServed op → txn.OpStable s r s op
  | .txn cs ts es, h => by
    simp only [txn.OpStable, _root_.true_and]
    split
    · exact opsStable_served s r ts h.1
    · exact opsStable_served s r es h.2
  | .get _, _ => by simp [txn.OpStable]
  | .put _ _ _, _ => by simp [txn.OpStable]
  | .delete _, _ => by simp [txn.OpStable]
  | .putKeep _ _, _ => by simp [txn.OpStable]
  | .putIgnVal _ _, _ => by simp [txn.OpStable]

/-- **etcd's nested verdicts are the model's.** -/
theorem opsStable_served (s : List EtcdKv) (r : w64) : ∀ ops : List TxnOp, opsServed ops → txn.OpsStable s r s ops
  | [], _ => by simp [txn.OpsStable]
  | op :: ops, h => by
    simp only [txn.OpsStable]
    refine ⟨opStable_served s r op h.1, txn.opsStable_flat _ _ _ _ fun o ho cs ts es e => ?_⟩
    subst e
    exact (h.2 _ ho).1
end

/-! ## Did the run write? -/

mutual
/-- An operation changed nothing exactly if its result says so, nested transactions included. -/
theorem srvOp_wrote (s₀ : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (op : TxnOp), (txn.srvOp s₀ r s op).1 = [] ↔ (txn.srvOp s₀ r s op).2.wrote = false
  | s, .get o => by simp [txn.srvOp, TxnOpResult.wrote]
  | s, .put k v l => by simp [txn.srvOp, TxnOpResult.wrote]
  | s, .putKeep k v => by simp [txn.srvOp, TxnOpResult.wrote]
  | s, .putIgnVal k l => by simp [txn.srvOp, TxnOpResult.wrote]
  | s, .delete o => by simp [txn.srvOp, TxnOpResult.wrote]
  | s, .txn cs ts es => by
    simp only [txn.srvOp]
    split
    · have h := srvOps_wrote s₀ r s ts
      rw [txnWrote, ← TxnOpResult.wroteL_eq] at h
      simpa only [TxnOpResult.wrote] using h
    · have h := srvOps_wrote s₀ r s es
      rw [txnWrote, ← TxnOpResult.wroteL_eq] at h
      simpa only [TxnOpResult.wrote] using h

theorem srvOps_wrote (s₀ : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), (txn.srvOps s₀ r s ops).1 = [] ↔ txnWrote (txn.srvOps s₀ r s ops).2 = false
  | s, [] => by simp [txn.srvOps, txnWrote]
  | s, op :: ops => by
    have h1 := srvOp_wrote s₀ r s op
    have h2 := srvOps_wrote s₀ r (mvcc.applyChanges r s (txn.srvOp s₀ r s op).1) ops
    rw [txn.srvOps_cons]
    simp only [List.append_eq_nil_iff, h1, h2, txnWrote, List.any_cons, Bool.or_eq_false_iff]
end

/-- **A committed transaction makes a revision exactly if its results say it wrote.** -/
theorem commit_rev_wrote (σ : KVState) (r : w64) (t : TxnModel) :
    (σ.commit (txn.srvRunTxn r σ.kvs t).2.1).rev =
      if txnWrote (txn.srvRunTxn r σ.kvs t).2.2 then σ.rev + 1 else σ.rev := by
  have h : (txn.srvRunTxn r σ.kvs t).2.1 = [] ↔ txnWrote (txn.srvRunTxn r σ.kvs t).2.2 = false :=
    srvOps_wrote σ.kvs r σ.kvs (t.branch (txn.txnOk σ.kvs t))
  by_cases hw : txnWrote (txn.srvRunTxn r σ.kvs t).2.2 = true
  · rw [if_pos hw]
    exact KVState.commit_rev σ _ (fun e => absurd hw (by rw [h.1 e]; exact Bool.false_ne_true))
  · rw [if_neg hw, h.2 (Bool.eq_false_iff.2 hw), KVState.commit_nil]

mutual
/-- A result that says nothing was written does not depend on the revision. -/
theorem applyTxnOp_notWrote (r r' : w64) : ∀ (s : List EtcdKv) (op : TxnOp),
    (applyTxnOp r s op).2.wrote = false → applyTxnOp r' s op = applyTxnOp r s op
  | s, .get o, _ => by simp only [applyTxnOp]
  | s, .delete o, _ => by simp only [applyTxnOp]
  | s, .put _ _ _, h => by simp [applyTxnOp, TxnOpResult.wrote] at h
  | s, .putKeep _ _, h => by simp [applyTxnOp, TxnOpResult.wrote] at h
  | s, .putIgnVal _ _, h => by simp [applyTxnOp, TxnOpResult.wrote] at h
  | s, .txn cs ts es, h => by
    simp only [applyTxnOp] at h ⊢
    cases hc : cs.all (cmpHolds s) <;> simp only [hc, TxnOpResult.wrote, TxnOpResult.wroteL_eq] at h ⊢
    · rw [runOps_notWrote r r' s es h]
    · rw [runOps_notWrote r r' s ts h]

theorem runOps_notWrote (r r' : w64) : ∀ (s : List EtcdKv) (ops : List TxnOp),
    txnWrote (runOps r s ops).2 = false → runOps r' s ops = runOps r s ops
  | s, [], _ => by simp only [runOps]
  | s, op :: ops, h => by
    simp only [runOps, txnWrote, List.any_cons, Bool.or_eq_false_iff] at h ⊢
    rw [applyTxnOp_notWrote r r' s op h.1, runOps_notWrote r r' _ ops h.2]
end

/-! ## Restricted to the prefix -/

mutual
theorem applyTxnOp_sorted' (r : w64) : ∀ (s : List EtcdKv) (op : TxnOp), s.Pairwise etcdKvLess →
    (applyTxnOp r s op).1.Pairwise etcdKvLess
  | s, .txn cs ts es, hs => by
    simp only [applyTxnOp]
    split
    · exact runOps_sorted' r s ts hs
    · exact runOps_sorted' r s es hs
  | s, .get o, hs => applyTxnOp_sorted r s hs _ trivial
  | s, .put _ _ _, hs => applyTxnOp_sorted r s hs _ trivial
  | s, .delete _, hs => applyTxnOp_sorted r s hs _ trivial
  | s, .putKeep _ _, hs => applyTxnOp_sorted r s hs _ trivial
  | s, .putIgnVal _ _, hs => applyTxnOp_sorted r s hs _ trivial

theorem runOps_sorted' (r : w64) : ∀ (s : List EtcdKv) (ops : List TxnOp), s.Pairwise etcdKvLess →
    (runOps r s ops).1.Pairwise etcdKvLess
  | s, [], hs => by simpa only [runOps] using hs
  | s, op :: ops, hs => by
    simp only [runOps]
    exact runOps_sorted' r _ ops (applyTxnOp_sorted' r s op hs)
end

mutual
theorem applyTxnOp_under (pfx : GoString) (r : w64) : ∀ (s : List EtcdKv) (op : TxnOp), s.Pairwise etcdKvLess →
    op.Under pfx →
    applyTxnOp r (txn.underPfx pfx s) op = (txn.underPfx pfx (applyTxnOp r s op).1, (applyTxnOp r s op).2)
  | s, .txn cs ts es, hs, hu => by
    simp only [TxnOp.Under] at hu
    simp only [applyTxnOp]
    rw [all_congr_mem _ _ _ (fun c hc => cmpHolds_underPfx pfx s c (hu.1 c hc))]
    cases cs.all (cmpHolds s)
    · simp only [runOps_under pfx r s es hs hu.2.2]
    · simp only [runOps_under pfx r s ts hs hu.2.1]
  | s, .get o, hs, hu => applyTxnOp_underPfx pfx r s hs _ trivial hu
  | s, .put _ _ _, hs, hu => applyTxnOp_underPfx pfx r s hs _ trivial hu
  | s, .delete _, hs, hu => applyTxnOp_underPfx pfx r s hs _ trivial hu
  | s, .putKeep _ _, hs, hu => applyTxnOp_underPfx pfx r s hs _ trivial hu
  | s, .putIgnVal _ _, hs, hu => applyTxnOp_underPfx pfx r s hs _ trivial hu

theorem runOps_under (pfx : GoString) (r : w64) : ∀ (s : List EtcdKv) (ops : List TxnOp), s.Pairwise etcdKvLess →
    TxnOp.UnderL pfx ops →
    runOps r (txn.underPfx pfx s) ops = (txn.underPfx pfx (runOps r s ops).1, (runOps r s ops).2)
  | s, [], _, _ => by simp only [runOps]
  | s, op :: ops, hs, hu => by
    simp only [TxnOp.UnderL] at hu
    simp only [runOps]
    rw [applyTxnOp_under pfx r s op hs hu.1]
    simp only
    rw [runOps_under pfx r _ ops (applyTxnOp_sorted' r s op hs) hu.2]
end

theorem underL_of_mem {pfx : GoString} : ∀ {ops : List TxnOp}, (∀ op ∈ ops, op.Under pfx) → TxnOp.UnderL pfx ops
  | [], _ => by simp [TxnOp.UnderL]
  | op :: _, h => by
    simp only [TxnOp.UnderL]
    exact ⟨h op List.mem_cons_self, underL_of_mem fun o ho => h o (List.mem_cons_of_mem _ ho)⟩

/-- `runTxn_underPfx` with nested transactions. -/
theorem runTxn_under (pfx : GoString) (r : w64) (s : List EtcdKv) (t : TxnModel) (hs : s.Pairwise etcdKvLess)
    (hu : t.Under pfx) :
    runTxn r (txn.underPfx pfx s) t =
      ((runTxn r s t).1, txn.underPfx pfx (runTxn r s t).2.1, (runTxn r s t).2.2) := by
  unfold runTxn
  simp only [all_congr_mem _ _ _ (fun c hc => cmpHolds_underPfx pfx s c (hu.1 c hc))]
  rw [runOps_under pfx r s _ hs]
  cases t.cmps.all (cmpHolds s)
  · exact underL_of_mem hu.2.2
  · exact underL_of_mem hu.2.1

/-! ## At the adapter's model -/

section km
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The run a client's update saw, at the adapter's model**: etcd ran the transaction `t` at the state `σ`, which
became `σ'`. At `σ'`'s revision, on `σ`'s state under `pfx`, the model's run has etcd's verdict and results; the
revision is reached and at least any `lo` below `σ`'s; and the states before and after are etcd's. -/
theorem km_run (γ : KMNames) (lo : w64) (pfx : GoString) (t : TxnModel) (σ σ' : KVState)
    (hv : txnServed t) (hu : t.Under pfx) (hok : kvLogOk σ) (h1 : 1 ≤ σ.rev) (h63 : kvRevFits σ.rev)
    (hlo : sint.Z lo ≤ (σ.rev : Int))
    (heq : σ' = σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf t)).2.1)
    (hok2 : kvLogOk σ') (r : w64) (hr : r = W64 (σ'.rev : Int)) (s : List EtcdKv)
    (hs : s = txn.underPfx pfx (mvcc.stateAfter σ.log)) :
    monoListLbOwn γ.ch σ.changes ∗ monoListLbOwn γ.ch σ'.changes ⊢
      ⌜(runTxn r s t).1 = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf t)).1 ∧
        (runTxn r s t).2.2 = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf t)).2.2 ∧
        σ'.rev = if txnWrote (runTxn r s t).2.2 then σ.rev + 1 else σ.rev⌝ ∗
      etcdReached (EM := etcdModelOfKV γ) r ∗
      ⌜(t.linearizable = true → sint.Z lo ≤ sint.Z r) ∧ 0 < sint.Z r ∧ sint.Z r < 2 ^ 63 - 1 ∧ EtcdStateWf pfx s⌝ ∗
      txnStates (EM := etcdModelOfKV γ) pfx r s (runTxn r s t).2.1 (txnWrote (runTxn r s t).2.2) := by
  replace h63 := h63.lt
  have hlen := (kvLogOk_log hok).2.2.2
  have hrc := kvLogOk_rev σ hok
  have hcw := commit_rev_wrote σ (W64 ((σ.rev + 1 : Nat) : Int)) (txnWireOf t)
  rw [← heq] at hcw
  rw [srvRunTxn_wire, kvLogOk_kvs σ hok] at heq hcw ⊢
  have hfl := txn.srvRunTxn_runTxn (W64 ((σ.rev + 1 : Nat) : Int)) (mvcc.stateAfter σ.log) t
    (opsStable_served _ _ _ (txnServed_branch hv _))
  have hnil : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) (mvcc.stateAfter σ.log) t).2.1 = [] ↔
      txnWrote (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) (mvcc.stateAfter σ.log) t).2.2 = false :=
    srvOps_wrote _ _ _ _
  have hU := fun r => runTxn_under pfx r (mvcc.stateAfter σ.log) t (mvcc.stateAfter_sorted σ.log) hu
  iintro ⟨#Hlb, #Hlb2⟩
  ihave ⟨#Hs1, %Hwf⟩ := km_etcdState_last γ σ pfx hok $$ Hlb
  cases hwr : txnWrote (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) (mvcc.stateAfter σ.log) t).2.2
  · -- nothing written: the state met is the state after
    have hrr : runTxn (W64 (σ.rev : Int)) (mvcc.stateAfter σ.log) t =
        runTxn (W64 ((σ.rev + 1 : Nat) : Int)) (mvcc.stateAfter σ.log) t := by
      have hw' : txnWrote (runTxn (W64 ((σ.rev + 1 : Nat) : Int)) (mvcc.stateAfter σ.log) t).2.2 = false := by
        rw [← hfl.2.2]; exact hwr
      unfold runTxn at hw' ⊢
      simp only at hw' ⊢
      rw [runOps_notWrote (W64 ((σ.rev + 1 : Nat) : Int)) (W64 (σ.rev : Int)) _ _ hw']
    simp only [hwr, Bool.false_eq_true, ↓reduceIte] at hcw
    rw [hcw] at hr
    subst hr hs
    have hz : sint.Z (W64 (σ.rev : Int)) = (σ.rev : Int) := by word
    ihave ⟨#Hreach, -⟩ := km_reached_of γ σ.changes σ.rev (by omega) (by omega) $$ Hlb
    rw [hU, hrr]
    simp only [← hfl.2.2, hwr, Bool.false_eq_true, ↓reduceIte]
    isplitl []
    · ipureintro; exact ⟨hfl.1.symm, trivial, hcw⟩
    iframe Hreach
    isplitl []
    · ipureintro; exact ⟨fun _ => by omega, by omega, by omega, Hwf⟩
    unfold txnStates
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [etcdModelOfKV_etcdState]
    iexact Hs1
  · -- written: a revision of its own
    simp only [hwr, ↓reduceIte] at hcw
    have hcs : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) (mvcc.stateAfter σ.log) t).2.1 ≠ [] := fun e => by
      rw [hnil.1 e] at hwr; cases hwr
    rw [hcw] at hr
    subst hr hs
    have hz : sint.Z (W64 ((σ.rev + 1 : Nat) : Int)) = (σ.rev : Int) + 1 := by word
    have hz1 : W64 ((σ.rev + 1 : Nat) : Int) - W64 1 = W64 (σ.rev : Int) := by push_cast; word
    have hlog2 : σ'.log = σ.log ++ [(txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) (mvcc.stateAfter σ.log) t).2.1] := by
      rw [heq]; simp only [KVState.commit, if_neg hcs]; rfl
    have e2 : mvcc.stateAfter σ'.log = (runTxn (W64 ((σ.rev + 1 : Nat) : Int)) (mvcc.stateAfter σ.log) t).2.1 := by
      rw [hlog2, mvcc.stateAfter_append, ← hfl.2.1, hlen]
    have hrc2 := kvLogOk_rev σ' hok2
    have Hs2e := km_etcdState_last (GF := GF) γ σ' pfx hok2
    rw [e2, hcw] at Hs2e
    ihave ⟨#Hs2, -⟩ := Hs2e $$ Hlb2
    ihave ⟨#Hreach, -⟩ := km_reached_of γ σ'.changes (σ.rev + 1) (by omega) (by omega) $$ Hlb2
    rw [hU]
    simp only [← hfl.2.2, hwr, ↓reduceIte]
    isplitl []
    · ipureintro; exact ⟨hfl.1.symm, trivial, hcw⟩
    iframe Hreach
    isplitl []
    · ipureintro; exact ⟨fun _ => by omega, by omega, by omega, Hwf⟩
    unfold txnStates
    simp only [↓reduceIte]
    rw [hz1, etcdModelOfKV_etcdState]
    isplitl
    · iexact Hs1
    · iexact Hs2

end km

end client
end EtcdGrove
end Perennial

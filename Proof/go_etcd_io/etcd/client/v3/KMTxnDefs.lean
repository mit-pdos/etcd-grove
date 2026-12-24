/- Lean-first (no Rocq counterpart).

# A transaction's reply at the adapter's model: the shared facts

Out of `KMTxn.lean`, which composes linked results, for the defs modules (2026-12-24): `kmTxnAt`, what a reply says of a
transaction at the model of the history a client saw (`km_txnAt_nowrite`, `km_txnAt_wrote`), and the pure facts of a run.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.ServerKVTxnDefs
public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ## Pure lemmas -/

/-- An operation the spec's write update covers, its `checkTxn` passing: no lease, no
`IgnoreLease`, no `IgnoreValue`. -/
def TxnOp.kmFree : TxnOp → Prop
  | .put _ _ l => l = W64 0
  | .putIgnVal _ _ => False
  | .putKeep _ _ => False
  | _ => True

/-- A transaction of `kmFree` operations (both branches). -/
def TxnModel.kmFree (t : TxnModel) : Prop := ∀ op ∈ t.thenOps ++ t.elseOps, TxnOp.kmFree op

theorem kmFree_leaseFree (t : TxnModel) (h : TxnModel.kmFree t) : TxnModel.leaseFree t := by
  intro op hop
  have := h op hop
  cases op <;> simp_all [TxnOp.kmFree, TxnOp.leaseFree]

theorem pathsIgnOk_wire (s : List EtcdKv) :
    ∀ ops : List TxnOp, (∀ op ∈ ops, TxnOp.plain op ∧ TxnOp.kmFree op) →
      txn.PathsIgnOk s (ops.map opWire)
  | [], _ => by simp [txn.PathsIgnOk]
  | op :: ops, h => by
    simp only [List.map_cons, txn.PathsIgnOk]
    refine ⟨?_, pathsIgnOk_wire s ops (fun o ho => h o (List.mem_cons_of_mem _ ho))⟩
    obtain ⟨hp, hf⟩ := h op List.mem_cons_self
    cases op with
    | get o => simp [opWire, txn.PathIgnOk]
    | delete o => simp [opWire, txn.PathIgnOk]
    | put k v l => simp [opWire, txn.PathIgnOk]
    | putKeep k v => exact hf.elim
    | putIgnVal k l => exact hf.elim
    | txn _ _ _ => exact hp.elim

/-- (unit T3) A covered path names no lease, so every lease check passes. -/
theorem pathsLeaseOk_wire (s : List EtcdKv) (L : List w64) :
    ∀ ops : List TxnOp, (∀ op ∈ ops, TxnOp.plain op ∧ TxnOp.kmFree op) →
      txn.PathsLeaseOk s L (ops.map opWire)
  | [], _ => by simp [txn.PathsLeaseOk]
  | op :: ops, h => by
    simp only [List.map_cons, txn.PathsLeaseOk]
    refine ⟨?_, pathsLeaseOk_wire s L ops (fun o ho => h o (List.mem_cons_of_mem _ ho))⟩
    obtain ⟨hp, hf⟩ := h op List.mem_cons_self
    cases op with
    | get o => simp [opWire, txn.PathLeaseOk]
    | delete o => simp [opWire, txn.PathLeaseOk]
    | put k v l => simp only [opWire, txn.PathLeaseOk]; exact Or.inl hf
    | putKeep k v => exact hf.elim
    | putIgnVal k l => exact hf.elim
    | txn _ _ _ => exact hp.elim

/-- **A covered writing transaction's step is the commit of its run.** -/
theorem kvOpStep_txn_km (σ : KVState) (t : TxnModel) (hp : TxnModel.plain t) (hf : TxnModel.kmFree t) :
    kvOpStep (.txn (txnWireOf t)) σ =
      σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf t)).2.1 := by
  simp only [kvOpStep]
  rw [if_pos]
  rw [txnWireOf_branch]
  exact ⟨pathsIgnOk_wire _ _ (fun op ho =>
    ⟨plain_branch t hp _ op ho, hf op (branch_mem t _ op ho)⟩),
    pathsLeaseOk_wire _ _ _ (fun op ho =>
    ⟨plain_branch t hp _ op ho, hf op (branch_mem t _ op ho)⟩)⟩

/-- A read-only transaction changes nothing. -/
theorem srvRunTxn_ro_nil (r : w64) (s : List EtcdKv) (t : TxnModel) (hp : TxnModel.plain t)
    (hro : (t.thenOps ++ t.elseOps).all TxnOp.isGet = true) : (txn.srvRunTxn r s t).2.1 = [] := by
  have hfl := srvRunTxn_runTxn_flat r s t (flat_branch t hp _)
  have hnil := srvOps_changes_nil s r s _ (plain_branch t hp (txn.txnOk s t))
  apply hnil.2
  show txnWrote (txn.srvRunTxn r s t).2.2 = false
  rw [hfl.2.2]
  unfold runTxn
  exact runOps_gets_noWrite _ _ _ (fun op ho => List.all_eq_true.1 hro op (branch_mem t _ op ho))

theorem prefix_longer {α : Type _} {a b : List α} (h : a <+: b ∨ b <+: a) :
    ∃ c, a <+: c ∧ b <+: c ∧ (c = a ∨ c = b) := by
  rcases h with h | h
  · exact ⟨b, h, List.prefix_refl _, Or.inr rfl⟩
  · exact ⟨a, List.prefix_refl _, h, Or.inl rfl⟩

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The spec's run is the old proof's**: at the log's length, on its last state, of the model's
transaction. -/
theorem srvRunTxn_km (σ : KVState) (t : TxnModel) (hp : TxnModel.plain t) (hok : kvLogOk σ) :
    txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf t) =
      txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t := by
  rw [kvLogOk_kvs σ hok, ← (kvLogOk_log hok).2.2.2, srvRunTxn_wire _ _ _]

/-! ## The reply at the adapter's model -/

/-- **What a successful reply says at the adapter's model** (persistent), for a transaction that ran at the revision `r`
on the state `s`: `txnCommitResultTok`'s facts but the revision's token. -/
def kmTxnAt (γ : KMNames) (pfx : GoString) (lo : w64) (t : TxnModel) (resp : Loc) (r : w64) (s : List EtcdKv) :
    IProp GF :=
  iprop(txnRespAt resp r (runTxn r s t).1 (t.branch (runTxn r s t).1) (runTxn r s t).2.2 ∗
    etcdReached (EM := etcdModelOfKV γ) r ∗
    ⌜(t.linearizable = true → sint.Z lo ≤ sint.Z r) ∧ 0 < sint.Z r ∧ sint.Z r < 2 ^ 63 - 1 ∧ EtcdStateWf pfx s⌝ ∗
    txnStates (EM := etcdModelOfKV γ) pfx r s (runTxn r s t).2.1 (txnWrote (runTxn r s t).2.2))

/-- **A transaction that changed nothing** (`kmTxnAt`): its revision the state's, the state the one it read. -/
theorem km_txnAt_nowrite (γ : KMNames) (lo : w64) (pfx : GoString) (t : TxnModel) (resp : Loc)
    (m : TxnRespM) (σ : KVState) (hp : TxnModel.plain t) (hu : t.Under pfx)
    (hg : ∀ o : OpFull, TxnOp.get o ∈ t.thenOps ++ t.elseOps → o.getExact)
    (hok : kvLogOk σ) (h1 : 1 ≤ σ.rev) (h63 : kvRevFits σ.rev)
    (hlin : t.linearizable = true → sint.Z lo ≤ (σ.rev : Int))
    (hcs : (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.1 = [])
    (hsucc : m.succeeded = (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).1)
    (hrel : opRespsRel false ((txnWireOf t).branch m.succeeded)
      (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.2 m.resps)
    (hrev : m.hdr.revision = W64 (σ.rev : Int)) :
    txnRespMsg (GF := GF) resp m ∗ monoListLbOwn γ.ch σ.changes ⊢
      ⌜txnWrote (runTxn (W64 (σ.rev : Int)) (txn.underPfx pfx (mvcc.stateAfter σ.log)) t).2.2 = false⌝ ∗
        kmTxnAt γ pfx lo t resp (W64 (σ.rev : Int)) (txn.underPfx pfx (mvcc.stateAfter σ.log)) := by
  replace h63 := h63.lt
  iintro ⟨#Hm, #Hlb⟩
  have hlen := (kvLogOk_log hok).2.2.2
  have hrc := kvLogOk_rev σ hok
  have hfl := srvRunTxn_runTxn_flat (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t
    (flat_branch t hp _)
  have hnil := srvOps_changes_nil (mvcc.stateAfter σ.log) (W64 (σ.log.length : Int))
    (mvcc.stateAfter σ.log) _ (plain_branch t hp (txn.txnOk (mvcc.stateAfter σ.log) t))
  have hwr : txnWrote (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.2 =
      false := hnil.1 hcs
  have hnr := srvOps_notWrote_noRev (mvcc.stateAfter σ.log) (W64 (σ.log.length : Int))
    (mvcc.stateAfter σ.log) _ (plain_branch t hp (txn.txnOk (mvcc.stateAfter σ.log) t)) hwr
  have hrr : runTxn (W64 (σ.rev : Int)) (mvcc.stateAfter σ.log) t =
      runTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t := by
    unfold runTxn
    simp only
    rw [runOps_noRev _ (W64 (σ.log.length : Int)) _ _ hnr]
  have hU := runTxn_underPfx pfx (W64 (σ.rev : Int)) (mvcc.stateAfter σ.log) t
    (mvcc.stateAfter_sorted σ.log) hp hu
  have hok' : m.succeeded = (runTxn (W64 (σ.rev : Int)) (mvcc.stateAfter σ.log) t).1 := by
    rw [hrr, hsucc, hfl.1]
  have hrs : (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.2 =
      (runTxn (W64 (σ.rev : Int)) (mvcc.stateAfter σ.log) t).2.2 := by
    rw [hrr, hfl.2.2]
  rw [hrs, txnWireOf_branch, hok'] at hrel
  rw [hrs] at hwr
  have hr : sint.Z (W64 (σ.rev : Int)) = (σ.rev : Int) := by word
  ihave ⟨#Hst, %Hwf⟩ := km_etcdState_last γ σ pfx hok $$ Hlb
  ihave ⟨#Hreach, -⟩ := km_reached_of γ σ.changes σ.rev (by omega) (by omega) $$ Hlb
  unfold kmTxnAt
  rw [hU]
  simp only [hwr]
  isplitl []
  · ipureintro; trivial
  isplitl []
  · iapply txnRespAt_of_msg false resp m _ _ _ _ hrev hok'
      (fun op ho => ⟨plain_branch t hp _ op ho, fun o he => by
        subst he; exact ⟨rfl, hg o (branch_mem t _ _ ho)⟩⟩) hrel $$ Hm
  isplitl []
  · iexact Hreach
  isplitl []
  · ipureintro
    exact ⟨fun h => by rw [hr]; exact hlin h, by rw [hr]; omega, by rw [hr]; omega, Hwf⟩
  unfold txnStates
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [etcdModelOfKV_etcdState]
  iexact Hst

/-- `km_txnAt_nowrite`, as the recipes' result: its revision the state's, the state the one it read. -/
theorem km_result_nowrite (γ : KMNames) (lo : w64) (pfx : GoString) (t : TxnModel) (resp : Loc)
    (m : TxnRespM) (σ : KVState) (hp : TxnModel.plain t) (hu : t.Under pfx)
    (hg : ∀ o : OpFull, TxnOp.get o ∈ t.thenOps ++ t.elseOps → o.getExact)
    (hok : kvLogOk σ) (h1 : 1 ≤ σ.rev) (h63 : kvRevFits σ.rev)
    (hlin : t.linearizable = true → sint.Z lo ≤ (σ.rev : Int))
    (hcs : (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.1 = [])
    (hsucc : m.succeeded = (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).1)
    (hrel : opRespsRel false ((txnWireOf t).branch m.succeeded)
      (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.2 m.resps)
    (hrev : m.hdr.revision = W64 (σ.rev : Int)) :
    txnRespMsg (GF := GF) resp m ∗ monoListLbOwn γ.ch σ.changes ⊢
      txnCommitResultTok (EM := etcdModelOfKV γ) pfx lo t resp GoInterface.nil := by
  iintro H
  ihave ⟨%hw, H⟩ := km_txnAt_nowrite γ lo pfx t resp m σ hp hu hg hok h1 h63 hlin hcs hsucc hrel hrev $$ H
  iunfold kmTxnAt at H
  icases H with ⟨H1, H2, H3, H4⟩
  unfold txnCommitResultTok
  iright
  isplitl []
  · ipureintro; rfl
  iexists _, _
  iframe H1 H2 H3 H4
  simp only [hw, Bool.false_eq_true, ↓reduceIte]
  itrivial

/-- **A transaction that wrote** (`kmTxnAt`): its revision the next, the state it read etcd's at the one
before, the state after it (`σ'`, the commit of its changes: `kvLogOk`, the spec's) etcd's at its
revision. -/
theorem km_txnAt_wrote (γ : KMNames) (lo : w64) (pfx : GoString) (t : TxnModel) (resp : Loc)
    (m : TxnRespM) (σ σ' : KVState) (hp : TxnModel.plain t) (hu : t.Under pfx)
    (hg : ∀ o : OpFull, TxnOp.get o ∈ t.thenOps ++ t.elseOps → o.getExact)
    (hok : kvLogOk σ) (h63 : kvRevFits σ.rev) (hlo : sint.Z lo ≤ (σ.rev : Int))
    (hcs : (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.1 ≠ [])
    (heq : σ' = σ.commit (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.1)
    (hok2 : kvLogOk σ')
    (hsucc : m.succeeded = (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).1)
    (hrel : opRespsRel false ((txnWireOf t).branch m.succeeded)
      (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.2 m.resps)
    (hrev : m.hdr.revision = W64 (σ.log.length : Int)) :
    txnRespMsg (GF := GF) resp m ∗ monoListLbOwn γ.ch σ.changes ∗ monoListLbOwn γ.ch σ'.changes ⊢
      ⌜txnWrote (runTxn (W64 (σ.log.length : Int)) (txn.underPfx pfx (mvcc.stateAfter σ.log)) t).2.2 = true⌝ ∗
        kmTxnAt γ pfx lo t resp (W64 (σ.log.length : Int)) (txn.underPfx pfx (mvcc.stateAfter σ.log)) := by
  replace h63 := h63.lt
  subst heq
  have hlen := (kvLogOk_log hok).2.2.2
  have hrc := kvLogOk_rev σ hok
  iintro ⟨#Hm, #Hlb, #Hlb2⟩
  have hfl := srvRunTxn_runTxn_flat (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t
    (flat_branch t hp _)
  have hnil := srvOps_changes_nil (mvcc.stateAfter σ.log) (W64 (σ.log.length : Int))
    (mvcc.stateAfter σ.log) _ (plain_branch t hp (txn.txnOk (mvcc.stateAfter σ.log) t))
  have hwr : txnWrote (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.2 =
      true := by
    cases h : txnWrote (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.2
    · exact absurd (hnil.2 h) hcs
    · rfl
  have hU := runTxn_underPfx pfx (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t
    (mvcc.stateAfter_sorted σ.log) hp hu
  have hok' : m.succeeded = (runTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).1 := by
    rw [hsucc, hfl.1]
  rw [hfl.2.2, txnWireOf_branch, hok'] at hrel
  rw [hfl.2.2] at hwr
  have hr : sint.Z (W64 (σ.log.length : Int)) = σ.log.length := by word
  have hr1 : W64 (σ.log.length : Int) - W64 1 = W64 (σ.rev : Int) := by
    rw [hlen]; push_cast; word
  -- the states before and after
  ihave ⟨#Hs1, %Hwf1⟩ := km_etcdState_last γ σ pfx hok $$ Hlb
  have hlog2 : (σ.commit (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.1).log =
      σ.log ++ [(txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.1] := by
    simp only [KVState.commit, if_neg hcs]; rfl
  have e2 : mvcc.stateAfter
      (σ.commit (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.1).log =
      (runTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.1 := by
    rw [hlog2, mvcc.stateAfter_append, ← hfl.2.1]
  have er : W64 (((σ.commit (txn.srvRunTxn (W64 (σ.log.length : Int))
      (mvcc.stateAfter σ.log) t).2.1).rev : Nat) : Int) = W64 (σ.log.length : Int) := by
    rw [KVState.commit_rev σ _ hcs, hlen]
  have Hs2e := km_etcdState_last (GF := GF) γ _ pfx hok2
  rw [e2, er] at Hs2e
  ihave ⟨#Hs2, -⟩ := Hs2e $$ Hlb2
  have hc2 : (σ.commit (txn.srvRunTxn (W64 (σ.log.length : Int))
      (mvcc.stateAfter σ.log) t).2.1).changes.length = σ.log.length := by
    simp only [KVState.commit, if_neg hcs, List.length_append, List.length_singleton]; omega
  ihave ⟨#Hreach, -⟩ := km_reached_of γ _ σ.log.length (by omega) (by omega) $$ Hlb2
  unfold kmTxnAt
  rw [hU]
  simp only [hwr]
  isplitl []
  · ipureintro; trivial
  isplitl []
  · iapply txnRespAt_of_msg false resp m _ _ _ _ hrev hok'
      (fun op ho => ⟨plain_branch t hp _ op ho, fun o he => by
        subst he; exact ⟨rfl, hg o (branch_mem t _ _ ho)⟩⟩) hrel $$ Hm
  isplitl []
  · iexact Hreach
  isplitl []
  · ipureintro
    exact ⟨fun _ => by rw [hr]; omega, by rw [hr]; omega, by rw [hr]; omega, Hwf1⟩
  unfold txnStates
  simp only [↓reduceIte]
  rw [hr1, etcdModelOfKV_etcdState]
  isplitl
  · iexact Hs1
  · iexact Hs2

/-- `km_txnAt_wrote`, as the recipes' result: its revision the next, the state it read etcd's at the one
before, the state after it (`σ'`, the commit of its changes: `kvLogOk`, the spec's) etcd's at its
revision, and the revision's token. -/
theorem km_result_wrote (γ : KMNames) (lo : w64) (pfx : GoString) (t : TxnModel) (resp : Loc)
    (m : TxnRespM) (σ σ' : KVState) (hp : TxnModel.plain t) (hu : t.Under pfx)
    (hg : ∀ o : OpFull, TxnOp.get o ∈ t.thenOps ++ t.elseOps → o.getExact)
    (hok : kvLogOk σ) (h63 : kvRevFits σ.rev) (hlo : sint.Z lo ≤ (σ.rev : Int))
    (hcs : (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.1 ≠ [])
    (heq : σ' = σ.commit (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.1)
    (hok2 : kvLogOk σ')
    (hsucc : m.succeeded = (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).1)
    (hrel : opRespsRel false ((txnWireOf t).branch m.succeeded)
      (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).2.2 m.resps)
    (hrev : m.hdr.revision = W64 (σ.log.length : Int)) :
    txnRespMsg (GF := GF) resp m ∗ monoListLbOwn γ.ch σ.changes ∗ monoListLbOwn γ.ch σ'.changes ∗
        (if σ'.rev = σ.rev + 1 then
          ghostMapElem (K := Nat) (V := Unit) γ.tok (σ.rev + 1) (DFrac.own 1) ()
         else iprop(True)) ⊢
      txnCommitResultTok (EM := etcdModelOfKV γ) pfx lo t resp GoInterface.nil := by
  iintro ⟨Hm, H1, H2, Htok⟩
  ihave ⟨%hw, H⟩ := km_txnAt_wrote γ lo pfx t resp m σ σ' hp hu hg hok h63 hlo hcs heq hok2 hsucc hrel hrev $$ [Hm H1 H2]
  · iframe Hm H1 H2
  iunfold kmTxnAt at H
  icases H with ⟨H1, H2, H3, H4⟩
  have hlen := (kvLogOk_log hok).2.2.2
  have h63 := h63.lt
  have hr : sint.Z (W64 (σ.log.length : Int)) = σ.log.length := by word
  subst heq
  rw [KVState.commit_rev σ _ hcs, if_pos rfl]
  unfold txnCommitResultTok
  iright
  isplitl []
  · ipureintro; rfl
  iexists _, _
  iframe H1 H2 H3 H4
  simp only [hw, ↓reduceIte]
  rw [etcdModelOfKV_etcdRevToken]
  unfold kmRevTok
  rw [show (sint.Z (W64 (σ.log.length : Int))).toNat = σ.rev + 1 by rw [hr]; omega]
  iexact Htok

/-- A successful writing reply witnesses both checks for the branch that actually ran.
The invariant update still covers failure, where the step can leave the log unchanged. -/
theorem kvOpStep_txn_success (σ : KVState) (t : TxnModel) (ok : Bool)
    (hw : txn.txnReadonly t = false)
    (hs : ok = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).1)
    (hnr : ¬ txnRefusedAt t σ) (hl : txn.PathsLeaseOk σ.kvs σ.leases.ids (t.branch ok)) :
    kvOpStep (.txn t) σ =
      σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1 := by
  rw [hs] at hl
  simp only [kvOpStep]
  split
  · rfl
  · rename_i h
    exact (h ⟨Classical.byContradiction (fun e => hnr ⟨hw, e⟩), hl⟩).elim

end proofs

end client
end EtcdGrove
end Perennial

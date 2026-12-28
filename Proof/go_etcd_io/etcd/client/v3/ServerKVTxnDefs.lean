/- Lean-first (no Rocq counterpart).

# A client's transaction, against the server's run of it: the shared facts

Out of `ServerKVTxn.lean` (whose header describes them) and `ServerKVPut.lean`, which compose linked results, for the defs modules (2026-12-24):
the wire's transaction is the model's, restricted to a prefix it is the client's run, it wrote iff its changes are not empty,
and the reply's message is the model's response.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.client.v3.InvTxnBuilder
public import Proof.go_etcd_io.etcd.client.v3.ServerKVGetDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section model
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
  mvcc txn

/-! ## The model: a write under a prefix commutes with the restriction to it -/

theorem find_underPfx (pfx k : GoString) (s : List EtcdKv) (h : pfx <+: k) :
    (underPfx pfx s).find? (fun v => decide (v.key = k)) =
      s.find? (fun v => decide (v.key = k)) := by
  unfold underPfx
  induction s with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : v.key = k
    · subst hv
      simp [List.filter_cons, h]
    · by_cases hp : pfx <+: v.key
      · simp [List.filter_cons, hp, hv, ih]
      · simp [List.filter_cons, hp, hv, ih]

theorem underPfx_putKv (pfx : GoString) (r : w64) (k v : GoString) (l : w64) (s : List EtcdKv)
    (hs : s.Pairwise etcdKvLess) (h : pfx <+: k) :
    underPfx pfx (putKv r k v l s) = putKv r k v l (underPfx pfx s) := by
  rw [putKv_eq, putKv_eq]
  unfold underPfx
  rw [filter_btInsert etcdKvLess_swo _ (pfx_respEquiv pfx) _ s hs]
  have hk : (putNv r k v l s).key = k := putNv_key r k v l s
  have hnv : putNv r k v l (s.filter fun v => decide (pfx <+: v.key)) = putNv r k v l s := by
    unfold putNv
    have := find_underPfx pfx k s h
    unfold underPfx at this
    rw [this]
  rw [hnv]
  simp [hk, h]

/-- A put-like operation (a put, a put keeping the lease or the value) under the prefix: the
model's run on the restriction is the restriction of its run. -/
theorem applyTxnOp_put_underPfx (pfx : GoString) (r : w64) (s : List EtcdKv)
    (hs : s.Pairwise etcdKvLess) (op : TxnOp) (hput : op.isGet = false)
    (hdel : ∀ o, op ≠ .delete o) (htxn : ∀ cs ts es, op ≠ .txn cs ts es) (hu : op.Under pfx) :
    applyTxnOp r (underPfx pfx s) op = (underPfx pfx (applyTxnOp r s op).1, (applyTxnOp r s op).2) := by
  cases op with
  | get o => simp [TxnOp.isGet] at hput
  | delete o => exact absurd rfl (hdel o)
  | txn cs ts es => exact absurd rfl (htxn cs ts es)
  | put k v l =>
    simp only [TxnOp.Under] at hu
    simp only [applyTxnOp]
    rw [underPfx_putKv pfx r k v l s hs hu]
  | putKeep k v =>
    simp only [TxnOp.Under] at hu
    simp only [applyTxnOp]
    rw [underPfx_putKv pfx r k v _ s hs hu, find_underPfx pfx k s hu]
  | putIgnVal k l =>
    simp only [TxnOp.Under] at hu
    simp only [applyTxnOp]
    rw [underPfx_putKv pfx r k _ _ s hs hu, find_underPfx pfx k s hu]

/-- A delete of a range under the prefix: the model's run on the restriction is the restriction
of its run. -/
theorem applyTxnOp_delete_underPfx (pfx : GoString) (r : w64) (s : List EtcdKv) (o : OpFull)
    (hu : KeyRangeUnder pfx o.key o.base.rangeEnd) :
    applyTxnOp r (underPfx pfx s) (.delete o) =
      (underPfx pfx (applyTxnOp r s (.delete o)).1, (applyTxnOp r s (.delete o)).2) := by
  simp only [applyTxnOp, v3rpc.rangeIn_underPfx pfx s o hu]
  unfold underPfx
  rw [filter_comm']

end model

/-! ## The wire's transaction -/

theorem deleteWire_key (o : OpFull) : (deleteWireOf o).key = o.key ∧
    (deleteWireOf o).base.rangeEnd = o.base.rangeEnd := by
  simp [deleteWireOf, txn.deleteOpOf, op_simps]

theorem rangeIn_rangeWire (s : List EtcdKv) (o : OpFull) : rangeIn s (rangeWireOf o) = rangeIn s o := by
  obtain ⟨h1, h2, -⟩ := wire_fields o
  simp only [rangeIn, h1, h2]

theorem rangeIn_deleteWire (s : List EtcdKv) (o : OpFull) : rangeIn s (deleteWireOf o) = rangeIn s o := by
  obtain ⟨h1, h2⟩ := deleteWire_key o
  simp only [rangeIn, h1, h2]

mutual
/-- The server's run of an operation's wire model is its run of the operation, at every depth
(`notes/txn-nested.md`, Q2 lifted 2026-12-06). -/
theorem srvOp_opWire (s0 : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (op : TxnOp), txn.srvOp s0 r s (opWire op) = txn.srvOp s0 r s op
  | s, .txn cs ts es => by
    have hw : opWire (.txn cs ts es) = .txn cs (ts.map opWire) (es.map opWire) := by
      rw [opWire]
      simp only [TxnOp.txn.injEq, true_and]
      exact ⟨List.attach_map_val, List.attach_map_val⟩
    rw [hw]
    simp only [txn.srvOp, srvOps_map_opWire s0 r s ts, srvOps_map_opWire s0 r s es]
  | s, .get o => by simp only [opWire, txn.srvOp, wire_rangeSel, rangeIn_rangeWire]
  | s, .delete o => by simp only [opWire, txn.srvOp, rangeIn_deleteWire]
  | s, .put k v l => by simp [opWire]
  | s, .putKeep k v => by simp [opWire]
  | s, .putIgnVal k l => by simp [opWire]

theorem srvOps_map_opWire (s0 : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), txn.srvOps s0 r s (ops.map opWire) = txn.srvOps s0 r s ops
  | s, [] => rfl
  | s, op :: ops => by
    simp only [List.map_cons, txn.srvOps_cons]
    rw [srvOp_opWire s0 r s op, srvOps_map_opWire s0 r _ ops]
end

theorem txnWireOf_branch (t : TxnModel) (ok : Bool) :
    (txnWireOf t).branch ok = (t.branch ok).map opWire := by
  cases ok <;> rfl

/-- **The server's run of the wire's transaction is its run of the model's**, at every depth
(until 2026-12-06 for plain transactions only: `notes/txn-nested.md`, Q2). -/
theorem srvRunTxn_wire (r : w64) (s : List EtcdKv) (t : TxnModel) :
    txn.srvRunTxn r s (txnWireOf t) = txn.srvRunTxn r s t := by
  unfold txn.srvRunTxn txn.txnOk
  rw [show (txnWireOf t).cmps = t.cmps from rfl, txnWireOf_branch, srvOps_map_opWire]

/-! ## Restricted to the prefix -/

theorem cmpHolds_underPfx (pfx : GoString) (s : List EtcdKv) (c : CmpModel)
    (h : KeyRangeUnder pfx c.key c.rangeEnd) : cmpHolds (txn.underPfx pfx s) c = cmpHolds s c := by
  have hf : (txn.underPfx pfx s).filter (fun v => inRange c.key c.rangeEnd v.key) =
      s.filter (fun v => inRange c.key c.rangeEnd v.key) := by
    unfold txn.underPfx
    rw [List.filter_filter]
    apply List.filter_congr
    intro v _
    by_cases hi : inRange c.key c.rangeEnd v.key = true
    · simp [hi, h v.key hi]
    · simp [hi]
  unfold cmpHolds
  simp only [hf]

theorem applyTxnOp_sorted (r : w64) (s : List EtcdKv) (hs : s.Pairwise etcdKvLess) (op : TxnOp)
    (hp : TxnOp.plain op) : (applyTxnOp r s op).1.Pairwise etcdKvLess := by
  cases op with
  | txn cs ts es => exact hp.elim
  | get o => exact hs
  | delete o => exact hs.filter _
  | put k v l => simp only [applyTxnOp]; unfold putKv; exact btInsert_sorted etcdKvLess_swo hs
  | putKeep k v => simp only [applyTxnOp]; unfold putKv; exact btInsert_sorted etcdKvLess_swo hs
  | putIgnVal k l => simp only [applyTxnOp]; unfold putKv; exact btInsert_sorted etcdKvLess_swo hs

theorem applyTxnOp_underPfx (pfx : GoString) (r : w64) (s : List EtcdKv)
    (hs : s.Pairwise etcdKvLess) (op : TxnOp) (hp : TxnOp.plain op) (hu : op.Under pfx) :
    applyTxnOp r (txn.underPfx pfx s) op =
      (txn.underPfx pfx (applyTxnOp r s op).1, (applyTxnOp r s op).2) := by
  cases op with
  | txn cs ts es => exact hp.elim
  | get o =>
    simp only [TxnOp.Under] at hu
    simp only [applyTxnOp, v3rpc.rangeSel_underPfx pfx s o hu, v3rpc.rangeIn_underPfx pfx s o hu]
  | delete o =>
    simp only [TxnOp.Under] at hu
    exact applyTxnOp_delete_underPfx pfx r s o hu
  | put k v l =>
    exact applyTxnOp_put_underPfx pfx r s hs _ rfl (fun _ h => TxnOp.noConfusion h)
      (fun _ _ _ h => TxnOp.noConfusion h) hu
  | putKeep k v =>
    exact applyTxnOp_put_underPfx pfx r s hs _ rfl (fun _ h => TxnOp.noConfusion h)
      (fun _ _ _ h => TxnOp.noConfusion h) hu
  | putIgnVal k l =>
    exact applyTxnOp_put_underPfx pfx r s hs _ rfl (fun _ h => TxnOp.noConfusion h)
      (fun _ _ _ h => TxnOp.noConfusion h) hu

theorem runOps_underPfx (pfx : GoString) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), s.Pairwise etcdKvLess →
      (∀ op ∈ ops, TxnOp.plain op ∧ op.Under pfx) →
      runOps r (txn.underPfx pfx s) ops = (txn.underPfx pfx (runOps r s ops).1, (runOps r s ops).2)
  | s, [], _, _ => rfl
  | s, op :: ops, hs, hp => by
    obtain ⟨h1, h2⟩ := hp op List.mem_cons_self
    have ih := runOps_underPfx pfx r (applyTxnOp r s op).1 ops (applyTxnOp_sorted r s hs op h1)
      (fun o ho => hp o (List.mem_cons_of_mem _ ho))
    simp only [runOps]
    rw [applyTxnOp_underPfx pfx r s hs op h1 h2]
    simp only
    rw [ih]

/-- **A transaction under the prefix, on etcd's state restricted to it**: the same verdict and
results, the state after it the restriction of the full state's (plain operations). -/
theorem runTxn_underPfx (pfx : GoString) (r : w64) (s : List EtcdKv) (t : TxnModel)
    (hs : s.Pairwise etcdKvLess) (hp : TxnModel.plain t) (hu : t.Under pfx) :
    runTxn r (txn.underPfx pfx s) t =
      ((runTxn r s t).1, txn.underPfx pfx (runTxn r s t).2.1, (runTxn r s t).2.2) := by
  have hc : t.cmps.all (cmpHolds (txn.underPfx pfx s)) = t.cmps.all (cmpHolds s) := by
    exact all_congr_mem _ _ _ (fun c hc => cmpHolds_underPfx pfx s c (hu.1 c hc))
  have hb : ∀ ok, ∀ op ∈ t.branch ok, TxnOp.plain op ∧ op.Under pfx := by
    intro ok op hop
    cases ok
    · exact ⟨hp.2 op hop, hu.2.2 op hop⟩
    · exact ⟨hp.1 op hop, hu.2.1 op hop⟩
  unfold runTxn
  simp only [hc]
  rw [runOps_underPfx pfx r s _ hs (hb _)]

/-! ## Wrote iff changed -/

theorem srvOps_changes_nil (s0 : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), (∀ op ∈ ops, TxnOp.plain op) →
      ((txn.srvOps s0 r s ops).1 = [] ↔ txnWrote (txn.srvOps s0 r s ops).2 = false)
  | s, [], _ => by simp [txn.srvOps, txnWrote]
  | s, op :: ops, hp => by
    have ih := srvOps_changes_nil s0 r (mvcc.applyChanges r s (txn.srvOp s0 r s op).1) ops
      (fun o ho => hp o (List.mem_cons_of_mem _ ho))
    rw [txn.srvOps_cons]
    simp only [List.append_eq_nil_iff, txnWrote, List.any_cons, Bool.or_eq_false_iff] at ih ⊢
    rw [ih]
    have h1 := hp op List.mem_cons_self
    have hop : (txn.srvOp s0 r s op).1 = [] ↔ (txn.srvOp s0 r s op).2.wrote = false := by
      cases op with
      | txn cs ts es => exact h1.elim
      | get o => simp [txn.srvOp, TxnOpResult.wrote]
      | delete o => simp [txn.srvOp, TxnOpResult.wrote]
      | put k v l => simp [txn.srvOp, TxnOpResult.wrote]
      | putKeep k v => simp [txn.srvOp, TxnOpResult.wrote]
      | putIgnVal k l => simp [txn.srvOp, TxnOpResult.wrote]
    rw [hop]

/-! ## Gets and deletes only: the revision does not matter -/

/-- A get or a delete (no revision of its own in the model's run). -/
def TxnOp.noRev : TxnOp → Prop
  | .get _ => True
  | .delete _ => True
  | _ => False

theorem runOps_noRev (r r' : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), (∀ op ∈ ops, TxnOp.noRev op) →
      runOps r s ops = runOps r' s ops
  | s, [], _ => rfl
  | s, op :: ops, h => by
    have h0 := h op List.mem_cons_self
    have ih := fun s' => runOps_noRev r r' s' ops (fun o ho => h o (List.mem_cons_of_mem _ ho))
    have ha : applyTxnOp r s op = applyTxnOp r' s op := by
      cases op with
      | get o => rfl
      | delete o => rfl
      | _ => exact h0.elim
    simp only [runOps]
    rw [ha, ih]

/-- A branch that did not write has no put (a put's result is a write). -/
theorem srvOps_notWrote_noRev (s0 : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), (∀ op ∈ ops, TxnOp.plain op) →
      txnWrote (txn.srvOps s0 r s ops).2 = false → ∀ op ∈ ops, TxnOp.noRev op
  | s, [], _, _ => by simp
  | s, op :: ops, hp, hw => by
    rw [txn.srvOps_cons] at hw
    simp only [txnWrote, List.any_cons, Bool.or_eq_false_iff] at hw
    obtain ⟨h0, h1⟩ := hw
    have ih := srvOps_notWrote_noRev s0 r _ ops (fun o ho => hp o (List.mem_cons_of_mem _ ho)) h1
    intro o ho
    rcases List.mem_cons.1 ho with rfl | ho
    · have := hp o List.mem_cons_self
      cases o with
      | get _ => trivial
      | delete _ => trivial
      | txn _ _ _ => exact this.elim
      | put _ _ _ => simp [txn.srvOp, TxnOpResult.wrote] at h0
      | putKeep _ _ => simp [txn.srvOp, TxnOpResult.wrote] at h0
      | putIgnVal _ _ => simp [txn.srvOp, TxnOpResult.wrote] at h0
    · exact ih o ho

/-! ## The transaction's log -/

theorem opIsGet_opWire (op : TxnOp) : txn.opIsGet (opWire op) = TxnOp.isGet op := by
  cases op <;> simp [opWire, txn.opIsGet, TxnOp.isGet]

theorem txnReadonly_wire (t : TxnModel) :
    txn.txnReadonly (txnWireOf t) = (t.thenOps ++ t.elseOps).all TxnOp.isGet := by
  unfold txn.txnReadonly txnWireOf
  simp only [← List.map_append, List.all_map]
  exact all_congr_mem _ _ _ (fun op _ => opIsGet_opWire op)

/-- The wire's transaction is served locally iff the model's is not linearizable (unit W-M3). -/
theorem opIsSerGet_opWire (op : TxnOp) : txn.opIsSerGet (opWire op) = !TxnOp.linearizable op := by
  cases op <;> simp [txn.opIsSerGet, opWire, TxnOp.linearizable, (wire_fields _).2.2.2.2.2.2.1]

theorem txnServedLocally_wire (t : TxnModel) :
    txn.txnServedLocally (txnWireOf t) = !t.linearizable := by
  unfold txn.txnServedLocally txn.txnSerializable txnWireOf TxnModel.linearizable
  simp only [← List.map_append, List.all_map, List.isEmpty_map, Bool.not_or]
  congr 1
  induction t.thenOps ++ t.elseOps with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.all_cons, List.any_cons, Function.comp, opIsSerGet_opWire, ih, Bool.not_or]

/-- A transaction that writes is linearizable (an operation not a get is). -/
theorem linearizable_of_write (t : TxnModel) (h : txn.txnReadonly (txnWireOf t) = false) :
    t.linearizable = true := by
  rw [txnReadonly_wire, List.all_eq_false] at h
  unfold TxnModel.linearizable
  obtain ⟨op, hop, hng⟩ := h
  rw [Bool.or_eq_true]
  exact Or.inr (List.any_eq_true.2 ⟨op, hop, by cases op <;> simp_all [TxnOp.isGet, TxnOp.linearizable]⟩)

section applied
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- **A transaction's log**: its run's changes committed at the log the entry met (nothing
committed if there are none). -/
theorem txn_applied_exact (tw : txn.TxnModelW) (t' : TxnModel) (hm : apply.HeaderModel) (rq' : apply.IRRModel)
    (x x' : apply.ApplyKV) (l : mvcc.Log) (skip : Bool)
    (hw : rq' = apply.withHeader (irrTxn tw) hm) (ht : rq'.txn = some t')
    (h : apply.applyStep rq' true x x' (.dispatched (.applied l false) skip)) :
    x'.log = mvcc.commitLog x.log
      (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t').2.1 := by
  have hk : apply.dispatchKind rq' = .txn := by
    rw [hw]
    simp [apply.dispatchKind, apply.withHeader, irrTxn, apply.irrEmpty]
  obtain ⟨-, hd, hl, -⟩ := h
  rw [hl]
  unfold apply.dispatchStep at hd
  rw [hk] at hd
  simp only [apply.preV3Kind, apply.storeKind, Bool.false_eq_true, ↓reduceIte,
    false_or] at hd
  have hb := v3rpc.chainStep_applied_false x.chain hd
  unfold apply.backendStep at hb
  rw [hk] at hb
  obtain ⟨t'', ht'', ⟨hb, -⟩ | ⟨hb, -⟩⟩ := hb
  · cases hb
  · rw [ht] at ht''
    cases ht''
    cases hb
    rfl

end applied

/-! ## The response -/

section resp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [EM : EtcdModel GF]

omit EM in
/-- **The reply's message of an operation answers it in the client's terms** (`txnOpRespAt`):
for a plain operation of the model whose wire operation the message answers (`opRespRel`); a get
with its ranges executed (`skip = false`) and `getExact` (the server answers it as the model
says). -/
theorem txnOpRespAt_of (skip : Bool) (p : Loc) (op : TxnOp) (res : TxnOpResult) (m : OpRespM)
    (hp : TxnOp.plain op) (hg : ∀ o, op = .get o → skip = false ∧ o.getExact)
    (hrel : opRespRel skip (opWire op) res m) :
    opRespMsg (GF := GF) p m ⊢ txnOpRespAt p op res := by
  cases op with
  | txn cs ts es => exact hp.elim
  | get o =>
    obtain ⟨hs, hx⟩ := hg o rfl
    cases res with
    | range sel n =>
      cases m with
      | range rev kvs more count =>
        simp only [opWire, opRespRel, hs, Bool.false_eq_true, ↓reduceIte] at hrel
        obtain ⟨hc, ⟨kvs', hok, hk⟩, -⟩ := hrel
        rw [wire_fastKeysOnly o hx] at hk
        have hk' : kvs = kvs' := by
          rw [hk]; conv => rhs; rw [← List.map_id kvs']
          congr 1
        subst hk'
        have hok' := wire_rangeKvsOk o hx _ _ hok
        iintro #H
        iunfold opRespMsg at H
        icases H with ⟨%Hpn, %w, %r, #Hu, #Hw, #Hr⟩
        iunfold txn.rangeResponseIs at Hr
        icases Hr with ⟨%Hrn, %h, %sl, %ps, #Hh, %Hhn, #Hrev, #Hsl, #Hps, #Hkvs, -, #Hcount⟩
        iunfold txnOpRespAt
        isplitl []
        · ipureintro; exact Hpn
        iexists _
        iframe Hu
        iexists w, r
        isplitl []
        · ipureintro; rfl
        iframe Hw
        isplitl []
        · ipureintro; exact Hrn
        iunfold rangeRespAt
        iexists sl, ps, kvs
        iframe Hsl Hps
        isplitl []
        · iapply kvPtrsAt_of_kvsIs $$ Hkvs
        isplitl []
        · ipureintro; exact hok'
        rw [← hc]
        iframe Hcount
        iexists h, rev
        iframe Hh Hrev
        ipureintro; exact Hhn
      | _ => simp [opWire, opRespRel] at hrel
    | _ => cases m <;> simp [opWire, opRespRel] at hrel
  | delete o =>
    cases res with
    | delete n =>
      cases m with
      | delete rev d prevs =>
        simp only [opWire, opRespRel] at hrel
        obtain ⟨hrel, -⟩ := hrel
        subst hrel
        iintro #H
        iunfold opRespMsg at H
        icases H with ⟨%Hpn, %w, %r, #Hu, #Hw, %Hrn, %h, %sl, %ps, #Hh, %Hhn, #Hrev, #Hd, -⟩
        iunfold txnOpRespAt
        isplitl []
        · ipureintro; exact Hpn
        iexists _
        iframe Hu
        iexists w, r
        isplitl []
        · ipureintro; rfl
        iframe Hw Hd
        ipureintro; exact Hrn
      | _ => simp [opWire, opRespRel] at hrel
    | _ => cases m <;> simp [opWire, opRespRel] at hrel
  | put k v l =>
    cases res with
    | put =>
      cases m with
      | put rev prev =>
        iintro #H
        iunfold opRespMsg at H
        icases H with ⟨%Hpn, %w, %r, #Hu, #Hw, #Hr⟩
        iunfold txn.putResponseIs at Hr
        icases Hr with ⟨%Hrn, -⟩
        iunfold txnOpRespAt
        isplitl []
        · ipureintro; exact Hpn
        iexists _
        iframe Hu
        iexists w, r
        isplitl []
        · ipureintro; rfl
        iframe Hw
        ipureintro; exact Hrn
      | _ => simp [opWire, opRespRel] at hrel
    | _ => cases m <;> simp [opWire, opRespRel] at hrel
  | putKeep k v =>
    cases res with
    | put =>
      cases m with
      | put rev prev =>
        iintro #H
        iunfold opRespMsg at H
        icases H with ⟨%Hpn, %w, %r, #Hu, #Hw, #Hr⟩
        iunfold txn.putResponseIs at Hr
        icases Hr with ⟨%Hrn, -⟩
        iunfold txnOpRespAt
        isplitl []
        · ipureintro; exact Hpn
        iexists _
        iframe Hu
        iexists w, r
        isplitl []
        · ipureintro; rfl
        iframe Hw
        ipureintro; exact Hrn
      | _ => simp [opWire, opRespRel] at hrel
    | _ => cases m <;> simp [opWire, opRespRel] at hrel
  | putIgnVal k l =>
    cases res with
    | put =>
      cases m with
      | put rev prev =>
        iintro #H
        iunfold opRespMsg at H
        icases H with ⟨%Hpn, %w, %r, #Hu, #Hw, #Hr⟩
        iunfold txn.putResponseIs at Hr
        icases Hr with ⟨%Hrn, -⟩
        iunfold txnOpRespAt
        isplitl []
        · ipureintro; exact Hpn
        iexists _
        iframe Hu
        iexists w, r
        isplitl []
        · ipureintro; rfl
        iframe Hw
        ipureintro; exact Hrn
      | _ => simp [opWire, opRespRel] at hrel
    | _ => cases m <;> simp [opWire, opRespRel] at hrel

omit EM in
/-- **The reply's messages of the operations answer them in the client's terms** (in order). -/
theorem txnOpRespsAt_of (skip : Bool) :
    ∀ (ps : List Loc) (ops : List TxnOp) (rs : List TxnOpResult) (ms : List OpRespM),
    (∀ op ∈ ops, TxnOp.plain op ∧ ∀ o, op = .get o → skip = false ∧ o.getExact) →
    opRespsRel skip (ops.map opWire) rs ms →
    opRespsMsg (GF := GF) ps ms ⊢ ⌜ps.length = ops.length ∧ rs.length = ops.length⌝ ∗
      □ ∀ (i : Nat) (p : Loc) (op : TxnOp) (res : TxnOpResult), ⌜ps[i]? = some p⌝ -∗
        ⌜ops[i]? = some op⌝ -∗ ⌜rs[i]? = some res⌝ -∗ txnOpRespAt p op res
  | ps, [], [], [], _, _ => by
    cases ps with
    | nil =>
      iintro -
      isplitl []
      · ipureintro; simp
      iintro !> %i %p %op %res %h1
      simp at h1
    | cons p ps =>
      simp only [opRespsMsg]
      iintro H
      iexfalso; iexact H
  | ps, op :: ops, res :: rs, m :: ms, hops, hrel => by
    simp only [List.map_cons, opRespsRel] at hrel
    obtain ⟨hr0, hr1⟩ := hrel
    have h0 := hops op List.mem_cons_self
    cases ps with
    | nil =>
      simp only [opRespsMsg]
      iintro H
      iexfalso; iexact H
    | cons p ps =>
      simp only [opRespsMsg]
      iintro ⟨#H0, #H1⟩
      ihave #Hh := txnOpRespAt_of skip p op res m h0.1 h0.2 hr0 $$ H0
      ihave ⟨%Hl, #Ht⟩ := txnOpRespsAt_of skip ps ops rs ms
        (fun o ho => hops o (List.mem_cons_of_mem _ ho)) hr1 $$ H1
      isplitl []
      · ipureintro; simp [Hl.1, Hl.2]
      iintro !> %i %p' %op' %res' %h1 %h2 %h3
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2 h3
        subst h1 h2 h3
        iexact Hh
      | succ i =>
        simp only [List.getElem?_cons_succ] at h1 h2 h3
        iapply Ht $$ %i %p' %op' %res' %h1 %h2 %h3
  | _, [], [], _ :: _, _, h | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h
  | _, _ :: _, _ :: _, [], _, h => by
    simp [opRespsRel] at h

omit EM in
/-- **The reply's message is the client's response** (`txnRespAt`): its header's revision, its
verdict, and the responses of the chosen branch's operations. -/
theorem txnRespAt_of_msg (skip : Bool) (resp : Loc) (m : TxnRespM) (r : w64) (ok : Bool)
    (ops : List TxnOp) (rs : List TxnOpResult) (h1 : m.hdr.revision = r) (h2 : m.succeeded = ok)
    (hops : ∀ op ∈ ops, TxnOp.plain op ∧ ∀ o, op = .get o → skip = false ∧ o.getExact)
    (hrel : opRespsRel skip (ops.map opWire) rs m.resps) :
    txnRespMsg (GF := GF) resp m ⊢ txnRespAt resp r ok ops rs := by
  iintro #H
  iunfold txnRespMsg at H
  icases H with ⟨%Hrn, %h, %sl, %ps, #Hh, #Hhf, #Hok, #Hsl, #Hps, #Hrs⟩
  iunfold hdrFull at Hhf
  icases Hhf with ⟨%Hhn, -, -, #Hrev, -, -⟩
  ihave ⟨%Hl, #Ht⟩ := txnOpRespsAt_of skip ps ops rs m.resps hops hrel $$ Hrs
  iunfold txnRespAt
  iexists h, sl, ps
  rw [← h1, ← h2]
  iframe Hh Hrev Hok Hsl Hps Ht
  isplitl []
  · ipureintro; exact Hhn
  ipureintro; exact ⟨Hl.1, Hl.2, Hrn⟩

end resp

theorem runOps_gets_noWrite (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), (∀ op ∈ ops, TxnOp.isGet op = true) →
      txnWrote (runOps r s ops).2 = false
  | s, [], _ => rfl
  | s, op :: ops, h => by
    have h0 := h op List.mem_cons_self
    have ih := runOps_gets_noWrite r (applyTxnOp r s op).1 ops
      (fun o ho => h o (List.mem_cons_of_mem _ ho))
    simp only [runOps, txnWrote, List.any_cons, Bool.or_eq_false_iff] at ih ⊢
    refine ⟨?_, ih⟩
    cases op <;> simp_all [TxnOp.isGet, applyTxnOp, TxnOpResult.wrote]

/-- Without nested transactions, the server's transaction is the client's (as in the txn
package's `Results.lean`, which no proof imports). -/
theorem srvRunTxn_runTxn_flat (r : w64) (s : List EtcdKv) (t : TxnModel)
    (h : txn.opsFlat (t.branch (txn.txnOk s t))) :
    (txn.srvRunTxn r s t).1 = (runTxn r s t).1 ∧
      mvcc.applyChanges r s (txn.srvRunTxn r s t).2.1 = (runTxn r s t).2.1 ∧
      (txn.srvRunTxn r s t).2.2 = (runTxn r s t).2.2 :=
  txn.srvRunTxn_runTxn r s t (txn.opsStable_flat s r s _ h)

theorem branch_mem (t : TxnModel) (ok : Bool) (op : TxnOp) (h : op ∈ t.branch ok) :
    op ∈ t.thenOps ++ t.elseOps := by
  cases ok
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ h

theorem plain_branch (t : TxnModel) (hp : TxnModel.plain t) (ok : Bool) :
    ∀ op ∈ t.branch ok, TxnOp.plain op := fun op h => by
  cases ok
  · exact hp.2 op h
  · exact hp.1 op h

theorem flat_branch (t : TxnModel) (hp : TxnModel.plain t) (ok : Bool) :
    txn.opsFlat (t.branch ok) := fun op h cs ts es he => by
  subst he; exact plain_branch t hp ok _ h

theorem txnModelIn_wire_of_gets (t : TxnModel)
    (hx : ∀ o : OpFull, TxnOp.get o ∈ t.thenOps ++ t.elseOps → o.base.rev = W64 0 ∧ o.getExact) : txnModelIn (txnWireOf t) := by
  intro o ho
  simp only [txnWireOf, ← List.map_append, List.mem_map] at ho
  obtain ⟨op, hop, he⟩ := ho
  cases op with
  | get o' =>
    simp only [opWire, TxnOp.get.injEq] at he
    subst he
    have hr := (hx o' hop).1
    rw [(wire_fields o').2.2.1]; exact hr
  | delete _ => simp [opWire] at he
  | txn _ _ _ => simp [opWire] at he
  | put _ _ _ => simp [opWire] at he
  | putKeep _ _ => simp [opWire] at he
  | putIgnVal _ _ => simp [opWire] at he

theorem txnModelIn_wire (t : TxnModel) (hx : t.exactGets) : txnModelIn (txnWireOf t) :=
  txnModelIn_wire_of_gets t hx.1

/-! ## Transactions in the KV model (2026-10-15, unit T2) -/

/-- An operation that names no lease (`0`) and keeps none (no `IgnoreLease`). -/
def TxnOp.leaseFree : TxnOp → Prop
  | .put _ _ l => l = W64 0
  | .putIgnVal _ l => l = some (W64 0)
  | .putKeep _ _ => False
  | _ => True

/-- **A transaction with no lease** (every operation of both branches `leaseFree`): with
`exactGets`, its wire's transaction is plain in the KV model (`txnPlain_wire`). -/
def TxnModel.leaseFree (t : TxnModel) : Prop := ∀ op ∈ t.thenOps ++ t.elseOps, TxnOp.leaseFree op

theorem opsPlain_wire (ops : List TxnOp)
    (h : ∀ op ∈ ops, TxnOp.plain op ∧ TxnOp.leaseFree op ∧ ∀ o, op = .get o → o.base.rev = W64 0) :
    txn.opsPlain (ops.map opWire) := by
  induction ops with
  | nil => simp [txn.opsPlain]
  | cons op ops ih =>
    simp only [List.map_cons, txn.opsPlain]
    refine ⟨?_, ih (fun op' h' => h op' (List.mem_cons_of_mem _ h'))⟩
    obtain ⟨hp, hl, hg⟩ := h op List.mem_cons_self
    cases op with
    | get o => simp only [opWire, txn.opPlain]; rw [(wire_fields o).2.2.1]; exact hg o rfl
    | delete o => simp [opWire, txn.opPlain]
    | txn _ _ _ => exact hp.elim
    | put k v l => simpa [opWire, txn.opPlain, TxnOp.leaseFree] using hl
    | putKeep k v => exact hl.elim
    | putIgnVal k l => simpa [opWire, txn.opPlain, TxnOp.leaseFree] using hl

/-- **A plain lease-free transaction with exact gets is plain in the KV model** on the wire. -/
theorem txnPlain_wire (t : TxnModel) (hp : TxnModel.plain t) (hx : t.exactGets)
    (hl : TxnModel.leaseFree t) : txn.txnPlain (txnWireOf t) := by
  have h : ∀ op ∈ t.thenOps ++ t.elseOps,
      TxnOp.plain op ∧ TxnOp.leaseFree op ∧ ∀ o, op = .get o → o.base.rev = W64 0 := by
    intro op hop
    refine ⟨?_, hl op hop, fun o he => (hx.1 o (he ▸ hop)).1⟩
    rcases List.mem_append.1 hop with h | h
    · exact hp.1 op h
    · exact hp.2 op h
  exact ⟨opsPlain_wire _ (fun op h' => h op (List.mem_append_left _ h')),
    opsPlain_wire _ (fun op h' => h op (List.mem_append_right _ h'))⟩

/-! ## The builder -/

theorem plain_append_ops (os : List OpFull) (ops : List TxnOp)
    (h : os.map txnOpOf = ops.map some) : ∀ op ∈ ops, TxnOp.plain op := by
  intro op hop
  have : some op ∈ os.map txnOpOf := by rw [h]; exact List.mem_map_of_mem hop
  obtain ⟨o, -, ho⟩ := List.mem_map.1 this
  exact txnOpOf_plain o op ho

section iface
variable [GooseExts] [GoGlobalContext]

/-- The builder's interface value (a `*txn` as a `Txn`). -/
abbrev txnIfaceOf (tp : Loc) : GoInterfaceOk :=
  interface.mk (go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty) #tp

end iface

end client
end EtcdGrove
end Perennial

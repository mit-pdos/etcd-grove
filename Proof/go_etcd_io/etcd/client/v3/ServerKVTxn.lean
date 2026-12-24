/-
**A real `*kv`'s transactions meet the recipes' transaction contract at the server's model** (the
vertical slice's unit V2b, 2026-10-14; `InvServerKV.lean`). Lean-first, no Rocq counterpart.

`isEtcdTxnKVTodo_of_kv`: `kv.Txn(context.TODO())` on a `*kv` over a connection to a gRPC server at
`addr` where etcd's `Txn` is registered returns a builder (`txnObjAt`, the `*txn`'s fields: the
abstract state `B` of `txnBuilderSpecX`) whose `If`, `Then`, `Else` are the client's (`txn.If`, ...)
and whose `Commit`, for an `exactGets` transaction under `pfx`, returns `txnCommitResultTok` in the
server's model (`v3rpc.etcdModelOfServer E`), the token iff it wrote, and its error a client error
(`txnCommitErrTodo`, with the premise `clientErrsIs`); for any `exactGets` transaction,
`txnAnyResult`.

* **The wire's transaction is the model's** (`srvRunTxn_wire`): the request `Commit` sends is
  `txnWireOf b.model` (gets and deletes as the wire carries them); the server's run of it is its
  run of the model's (same selections and counts).
* **The server's run is the client's** (`srvRunTxn_runTxn_flat`, the txn package's: no nested
  transaction, the builder's operations are plain), and **restricted to the prefix** it is the
  client model's run on etcd's state under the prefix (`runTxn_underPfx`: comparisons, gets,
  puts and deletes under the prefix commute with the restriction).
* **It wrote iff its changes are not empty** (`srvOps_changes_nil`): so the revision is the log's
  next and the token minted iff it wrote.
* **The response is the model's** (`txnRespAt_of_msg`): the reply's message answers the run
  (`opRespsRel`); for the gets of an `exactGets` transaction, `rangeKvsOk` of the `Op`'s (the
  server answers as the model says, `ServerKVGet.lean`'s `wire_answer` facts).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.ServerKVGet
public import Proof.go_etcd_io.etcd.client.v3.ServerKVPut
public import Proof.go_etcd_io.etcd.client.v3.ServerKVTxnDefs
public import Proof.go_etcd_io.etcd.client.v3.TxnPlain

@[expose] public section

set_option pp.fullNames true
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **What a transaction's reply gives the clients' model** (`txnReplied` with its update's floor,
unit W-M3: if the transaction is linearizable, the state its update fired at, the state of the
log read or met, is at least a certified log `lf` longer than `lo`; for a transaction of plain
operations under `pfx` that is `exactGets`): `txnCommitResultTok`, the token iff it wrote. -/
theorem txnCommitResultTok_of_reply (E : apply.AEnv GF) (γw γr : ReadNames) (c : w64)
    (F : mvcc.Log) (lo : w64) (pfx : GoString) (t : TxnModel) (cid mid : w64) (resp : Loc)
    (m : TxnRespM) (Q : KVState → IProp GF) (lf : mvcc.Log) (hp : TxnModel.plain t)
    (hu : t.Under pfx) (hx : t.exactGets) (hlo : sint.Z lo ≤ 0 ∨ sint.Z lo < lf.length)
    (hrb : receiptBound GF ≤ 2 ^ 62) (hNx : E.Nx = kvNxOff γr.raft γr.kv) :
    txnRespMsg resp m ∗ txnReplied E γw γr c F (txnWireOf t) Q cid mid m ∗
        □ (⌜t.linearizable = true⌝ -∗ ∀ σ, Q σ -∗ ⌜lf.length ≤ σ.rev + 1⌝) ⊢
      txnCommitResultTok (EM := v3rpc.etcdModelOfServer E γr false) pfx lo t resp GoInterface.nil := by
  iintro ⟨#Hm, Hrep, #Himp⟩
  unfold txnReplied
  have hser := txnServedLocally_wire t
  rw [txnReadonly_wire]
  cases hro : (t.thenOps ++ t.elseOps).all TxnOp.isGet with
  | true =>
    simp only [↓reduceIte]
    icases Hrep with ⟨%log, #Hcert, %Hk, %Hlog, -, #HQl⟩
    ihave %Hlok := srvLogCert_logOk E log hrb $$ Hcert
    ihave #Hkn := srvLogCert_kvNx E γr log hNx $$ Hcert
    obtain ⟨h2, h3, hFl, hrev, -, -, hok, hrel, -⟩ := Hlog
    rw [txn.logRes_latest log (txnWireOf t) fun _ o ho => by
      rw [txnModelIn_wire t hx o (by unfold TxnModel.branch at ho; split at ho <;> simp [ho])]
      decide] at hrel
    ihave %Hfl : ⌜t.linearizable = true → lf.length ≤ log.length⌝ $$ []
    · cases hlin : t.linearizable
      · ipureintro; intro h; cases h
      · ihave #Himp' := Himp $$ %rfl
        rw [hlin] at hser
        simp only [Bool.not_true] at hser
        simp only [hser, Bool.false_eq_true, ↓reduceIte]
        icases HQl with ⟨%ltq, -, #HQl⟩
        ihave %h := Himp' $$ %(kvStateOf log ltq) HQl
        ipureintro; intro _
        simp only [kvStateOf_rev, kvStateOf_kvs] at h
        omega
    iclear HQl
    have hall : ∀ op ∈ t.thenOps ++ t.elseOps, TxnOp.isGet op = true := fun op ho =>
      List.all_eq_true.1 hro op ho
    have hnr : ∀ ok, ∀ op ∈ t.branch ok, TxnOp.noRev op := by
      intro ok op hop
      have := hall op (branch_mem t ok op hop)
      cases op <;> simp_all [TxnOp.isGet, TxnOp.noRev]
    have hw := srvRunTxn_wire (W64 (log.length : Int)) (mvcc.stateAfter log) t
    have hfl := srvRunTxn_runTxn_flat (W64 (log.length : Int)) (mvcc.stateAfter log) t
      (flat_branch t hp _)
    have hrr : runTxn (W64 ((log.length : Int) - 1)) (mvcc.stateAfter log) t =
        runTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t := by
      unfold runTxn
      simp only
      rw [runOps_noRev _ (W64 (log.length : Int)) _ _ (hnr _)]
    have hU := runTxn_underPfx pfx (W64 ((log.length : Int) - 1)) (mvcc.stateAfter log) t
      (mvcc.stateAfter_sorted log) hp hu
    rw [hw] at hok hrel
    have hok' : m.succeeded = (runTxn (W64 ((log.length : Int) - 1)) (mvcc.stateAfter log) t).1 := by
      rw [hrr, hok, hfl.1]
    have hrs : (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.2 =
        (runTxn (W64 ((log.length : Int) - 1)) (mvcc.stateAfter log) t).2.2 := by
      rw [hrr, hfl.2.2]
    rw [hrs, txnWireOf_branch, hok'] at hrel
    have hnw : txnWrote (runTxn (W64 ((log.length : Int) - 1)) (mvcc.stateAfter log) t).2.2 =
        false := by
      unfold runTxn
      exact runOps_gets_noWrite _ _ _ (fun op ho => hall op (branch_mem t _ op ho))
    have hr : sint.Z (W64 ((log.length : Int) - 1)) = (log.length : Int) - 1 := by word
    ihave ⟨#Hst, %Hwf⟩ := v3rpc.etcdState_of_nx_last E γr false log pfx h2 h3 Hlok.1 Hlok.2.2 Hk $$ Hkn
    unfold txnCommitResultTok
    iright
    isplitl []
    · ipureintro; rfl
    iexists (W64 ((log.length : Int) - 1)), (txn.underPfx pfx (mvcc.stateAfter log))
    rw [hU]
    simp only [hnw, Bool.false_eq_true, ↓reduceIte]
    isplitl []
    · iapply txnRespAt_of_msg false resp m _ _ _ _ hrev hok'
        (fun op ho => ⟨plain_branch t hp _ op ho, fun o he => by
          subst he; exact ⟨rfl, (hx.1 o (branch_mem t _ _ ho)).2⟩⟩) hrel $$ Hm
    isplitl []
    · iapply v3rpc.etcdReached_of_nx E γr false log _ (by rw [hr]; omega) $$ Hkn
    isplitl []
    · ipureintro
      exact ⟨fun h => by have := Hfl h; rw [hr]; omega, by rw [hr]; omega, by rw [hr]; omega, Hwf⟩
    isplitl []
    · unfold txnStates
      simp only [hnw, Bool.false_eq_true, ↓reduceIte]
      iexact Hst
    itrivial
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hgx, hwx⟩ := hx
    obtain ⟨hng, -, -⟩ := hwx hro
    icases Hrep with ⟨%tw, %hm, %rq', %t', %x, %x', %l, %skip, %Hp, #Hcert, HMint, -, %Hk, ⟨%ltq, -, HQ⟩⟩
    ihave %Hlok := srvLogCert_logOk E x'.log hrb $$ Hcert
    ihave #Hkn := srvLogCert_kvNx E γr x'.log hNx $$ Hcert
    obtain ⟨Htw, Hw, Ht', Hz, Hst, hrev, -, -, HF, H2, H4, hok, hrel, -⟩ := Hp
    have hlin : t.linearizable = true :=
      linearizable_of_write t (by rw [txnReadonly_wire]; exact hro)
    ihave %Hfl := Himp $$ %hlin %(kvStateOf x.log ltq) HQ
    have ht' : t' = txnWireOf t := Hz
    subst ht'
    have hlog := txn_applied_exact tw (txnWireOf t) hm rq' x x' l skip Hw Ht' Hst
    have hw := srvRunTxn_wire (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t
    rw [hw] at hlog hok hrel hrev
    have hfl := srvRunTxn_runTxn_flat (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t (flat_branch t hp _)
    have hS := mvcc.stateAfter_sorted x.log
    have hFl : lf.length ≤ x.log.length := by simp only [kvStateOf_rev, kvStateOf_kvs] at Hfl; omega
    have hnil := srvOps_changes_nil (mvcc.stateAfter x.log) (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) _ (plain_branch t hp (txn.txnOk (mvcc.stateAfter x.log) t))
    by_cases hcs : (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t).2.1 = []
    · -- nothing written: the log as it was, the revision its last
      have hwr : txnWrote (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t).2.2 = false := hnil.1 hcs
      have hnr := srvOps_notWrote_noRev (mvcc.stateAfter x.log) (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) _ (plain_branch t hp (txn.txnOk (mvcc.stateAfter x.log) t)) hwr
      have hrr : runTxn (W64 ((x.log.length : Int) - 1)) (mvcc.stateAfter x.log) t = runTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t := by
        unfold runTxn
        simp only
        rw [runOps_noRev _ (W64 (x.log.length : Int)) _ _ hnr]
      have hU := runTxn_underPfx pfx (W64 ((x.log.length : Int) - 1)) (mvcc.stateAfter x.log) t hS hp hu
      have hok' : m.succeeded = (runTxn (W64 ((x.log.length : Int) - 1)) (mvcc.stateAfter x.log) t).1 := by
        rw [hrr, hok, hfl.1]
      have hrs : (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t).2.2 = (runTxn (W64 ((x.log.length : Int) - 1)) (mvcc.stateAfter x.log) t).2.2 := by
        rw [hrr, hfl.2.2]
      rw [hrs, txnWireOf_branch, hok'] at hrel
      rw [hrs] at hwr
      have hrev' : m.hdr.revision = W64 ((x.log.length : Int) - 1) := by
        rw [hrev, mvcc.writeRev, if_pos hcs]; congr 1; omega
      rw [hcs] at hlog
      simp only [mvcc.commitLog, ↓reduceIte] at hlog
      rw [hlog]
      have hr : sint.Z (W64 ((x.log.length : Int) - 1)) = (x.log.length : Int) - 1 := by word
      ihave ⟨#Hs1, %Hwf1⟩ := v3rpc.etcdState_of_nx_last E γr false x.log pfx H2 (by omega)
        (by rw [← hlog]; exact Hlok.1) (by rw [← hlog]; exact Hlok.2.2) (by rw [← hlog]; exact Hk)
        $$ Hkn
      unfold txnCommitResultTok
      iright
      isplitl []
      · ipureintro; rfl
      iexists (W64 ((x.log.length : Int) - 1)), (txn.underPfx pfx (mvcc.stateAfter x.log))
      rw [hU]
      simp only [hwr, Bool.false_eq_true, ↓reduceIte]
      isplitl []
      · iapply txnRespAt_of_msg skip resp m _ _ _ _ hrev' hok'
          (fun op ho => ⟨plain_branch t hp _ op ho, fun o he => by
            subst he; exact absurd (branch_mem t _ _ ho) (hng o)⟩) hrel $$ Hm
      isplitl []
      · iapply v3rpc.etcdReached_of_nx E γr false x.log _ (by rw [hr]; omega) $$ Hkn
      isplitl []
      · ipureintro
        exact ⟨fun _ => by rw [hr]; omega, by rw [hr]; omega, by rw [hr]; omega, Hwf1⟩
      isplitl []
      · unfold txnStates
        simp only [hwr, Bool.false_eq_true, ↓reduceIte]
        iexact Hs1
      itrivial
    · -- written: the log's next revision, with its token
      have hwr : txnWrote (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t).2.2 = true := by
        cases h : txnWrote (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t).2.2
        · exact absurd (hnil.2 h) hcs
        · rfl
      have hU := runTxn_underPfx pfx (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t hS hp hu
      have hok' : m.succeeded = (runTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t).1 := by rw [hok, hfl.1]
      have hrs : (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t).2.2 = (runTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t).2.2 := hfl.2.2
      rw [hrs, txnWireOf_branch, hok'] at hrel
      rw [hrs] at hwr
      have hrev' : m.hdr.revision = (W64 (x.log.length : Int)) := by
        rw [hrev, mvcc.writeRev, if_neg hcs]
      have hlog' : x'.log = x.log ++ [(txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t).2.1] := by
        rw [hlog, mvcc.commitLog, if_neg hcs]
      have hr : sint.Z (W64 (x.log.length : Int)) = x.log.length := by word
      have hr1 : sint.Z ((W64 (x.log.length : Int)) - W64 1) = (x.log.length : Int) - 1 := by word
      ihave #Hst1 := v3rpc.etcdState_of_nx E γr false x'.log ((W64 (x.log.length : Int)) - W64 1) pfx
        (by rw [hr1]; omega) (by rw [hr1, hlog']; simp; omega) Hlok.1 Hlok.2.1 Hlok.2.2 Hk $$ Hkn
      ihave #Hst2 := v3rpc.etcdState_of_nx E γr false x'.log (W64 (x.log.length : Int)) pfx
        (by rw [hr]; omega) (by rw [hr, hlog']; simp; omega) Hlok.1 Hlok.2.1 Hlok.2.2 Hk $$ Hkn
      icases Hst1 with ⟨#Hs1, %Hwf1⟩
      icases Hst2 with ⟨#Hs2, -⟩
      have e1 : mvcc.stateAt x'.log (sint.Z ((W64 (x.log.length : Int)) - W64 1)).toNat = (mvcc.stateAfter x.log) := by
        rw [hr1, hlog', show ((x.log.length : Int) - 1).toNat = x.log.length - 1 by omega,
          mvcc.stateAt_append_lt _ _ (by omega), mvcc.stateAt_last]
      have e2 : mvcc.stateAt x'.log (sint.Z (W64 (x.log.length : Int))).toNat = (runTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t).2.1 := by
        rw [hr, show ((x.log.length : Int)).toNat = x'.log.length - 1 by rw [hlog']; simp,
          mvcc.stateAt_last, hlog', mvcc.stateAfter_append, ← hfl.2.1]
      rw [e1] at Hwf1
      unfold txnCommitResultTok
      iright
      isplitl []
      · ipureintro; rfl
      iexists (W64 (x.log.length : Int)), (txn.underPfx pfx (mvcc.stateAfter x.log))
      rw [hU]
      simp only [hwr, ↓reduceIte]
      isplitl []
      · iapply txnRespAt_of_msg skip resp m _ _ _ _ hrev' hok'
          (fun op ho => ⟨plain_branch t hp _ op ho, fun o he => by
            subst he; exact absurd (branch_mem t _ _ ho) (hng o)⟩) hrel $$ Hm
      isplitl []
      · iapply v3rpc.etcdReached_of_nx E γr false x'.log _ (by rw [hr, hlog']; simp; omega) $$ Hkn
      isplitl []
      · ipureintro
        exact ⟨fun _ => by rw [hr]; omega, by rw [hr]; omega, by rw [hr]; omega, Hwf1⟩
      isplitl []
      · unfold txnStates
        simp only [↓reduceIte]
        isplitl
        · rw [← e1]; iexact Hs1
        · rw [← e2]; iexact Hs2
      iunfold revMinted at HMint
      icases HMint with (%He | ⟨%cs, %He, Htok⟩)
      · rw [hlog'] at He
        exact absurd (congrArg List.length He) (by simp)
      rw [v3rpc.etcdModelOfServer_etcdRevToken]
      iexact Htok

/-! ## The builder -/

/-- The builder's abstract state (`txnBuilderSpecX`'s `B`): the `*txn`'s fields at a quiet
context, its operations plain. -/
def txnB (tp : Loc) (addr : List GoString) (cd : context.ContextDesc (IProp GF)) (b : TxnBuild) :
    IProp GF :=
  iprop(txnObjAt tp addr todoCtxVal cd b ∗ ⌜TxnModel.plain b.model⌝)

theorem etcdReached_zero (E : apply.AEnv GF) (γr : ReadNames) :
    ⊢ etcdReached (EM := v3rpc.etcdModelOfServer E γr false) (W64 0) := by
  unfold etcdReached
  ileft
  ipureintro; exact Int.le_refl _

/-- **A writing transaction with a lease, its `Commit()`** (a premise, persistent; 2026-10-15, unit
T2: leases are outside the KV model until unit T3, so no server spec covers a writing transaction
with a lease). Unit W-M3: stated in the clients' model, as `kvLeasedPutTodo` (a writing
transaction is linearizable, and its floor, for a lease-free one its update's result at the state
of the log it met, has no counterpart without an update): `txnCommitResultTok` from
`etcdReached lo` under a prefix, with a client error; and, for the builder's commit with any
result, `txnAnyResult`. -/
def kvLeasedCommitTodo (E : apply.AEnv GF) (_γw γr : ReadNames) (_cid _mid : w64)
    (addr : List GoString) : IProp GF :=
  iprop(□ ∀ (tp : Loc) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (b : TxnBuild),
    ⌜TxnModel.plain b.model ∧ b.model.exactGets ∧ txn.txnReadonly (txnWireOf b.model) = false ∧
      ¬ TxnModel.leaseFree b.model⌝ -∗
    ((□ ∀ (lo : w64) (pfx : GoString), ⌜b.model.Under pfx⌝ -∗
      {{ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗ etcdReached (EM := v3rpc.etcdModelOfServer E γr false) lo }}
        (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (txnCommitResultTok (EM := v3rpc.etcdModelOfServer E γr false) pfx lo b.model resp err ∗
          (⌜err = GoInterface.nil⌝ ∨ ⌜err ≠ GoInterface.nil ∧ clientErr err⌝)) }}) ∗
     {{ levelTok 0 ∗ txnObjAt tp addr ci cd b }}
       (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
     {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (txnAnyResult resp err) }}))

instance kvLeasedCommitTodo_persistent (E : apply.AEnv GF) (γw γr : ReadNames) (cid mid : w64)
    (addr : List GoString) : Persistent (kvLeasedCommitTodo E γw γr cid mid addr) := by
  unfold kvLeasedCommitTodo; infer_instance

/-- **`Commit()` on a real builder, its call** (at a floor `F`, the committed index `0`; a read-only
or lease-free transaction): the reply's message with `txnReplied` at the update the call chose,
or a client error. 2026-10-15 (unit T2): with the caller's update `kvAnyAu` (etcd's `Txn` spec over
the whole state). Unit W-M3: the update's result is the floor of a certified log `lf` (`kvAnyAu`):
a writing transaction's at the write names, a linearizable read-only one's read update at the
read names, none for a serializable one (which is not linearizable). -/
theorem kv_txn_commit [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (tp : Loc) (addr : List GoString) (E : apply.AEnv GF)
    (γr : ReadNames) (cid mid : w64) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (b : TxnBuild) (F lf : mvcc.Log) (hp : TxnModel.plain b.model) (hx : b.model.exactGets)
    (hk : txn.txnReadonly (txnWireOf b.model) = true ∨ TxnModel.leaseFree b.model)
    (hsz : txnSizeOk b.model) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗
        kvRegs (srvsAt addr E γr cid mid) ∗
        srvApi.kvLogLb E.γs F ∗ nxOrNil E lf ∗ kvAnyAu E γr }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        (⌜err = GoInterface.nil⌝ ∗ ∃ (m : TxnRespM) (Q : KVState → IProp GF), txnRespMsg resp m ∗
            txnReplied E γr γr (W64 0) F (txnWireOf b.model) Q cid mid m ∗
            □ (⌜b.model.linearizable = true⌝ -∗ ∀ σ, Q σ -∗ ⌜lf.length ≤ σ.rev + 1⌝)) ∨
          ⌜err ≠ GoInterface.nil ∧ clientErr err⌝) }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hrpc, #HF, Hcl, #Hr⟩ HΦ
  ihave #Hw : kvAnyAu E γr $$ []
  · iexact Hr
  have hser := txnServedLocally_wire b.model
  imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #H0
  ihave #Hc0 : committedAtLeast γr (W64 0) $$ []
  · unfold committedAtLeast; ileft
    rw [show uint.nat (W64 0) = 0 from rfl]
    iexact H0
  -- the update: a writing transaction's, a linearizable read-only one's read update, or none
  ihave Hsel : iprop(|={⊤}=> ∃ Q : KVState → IProp GF,
      (⌜txn.txnReadonly (txnWireOf b.model) = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly (txnWireOf b.model) = true ∧
          txn.txnServedLocally (txnWireOf b.model) = false⌝ ∗ kvReadAu γr.kv Q) ∨
        (⌜txn.txnReadonly (txnWireOf b.model) = false ∧ txn.txnPlainK (txnWireOf b.model)⌝ ∗
          □ kvOpAu1 γr.kv (.txn (txnWireOf b.model)) Q)) ∗
      □ (⌜b.model.linearizable = true⌝ -∗ ∀ σ, Q σ -∗ ⌜lf.length ≤ σ.rev + 1⌝)) $$ [Hcl]
  · cases hro : txn.txnReadonly (txnWireOf b.model)
    · have hl : TxnModel.leaseFree b.model := by
        rcases hk with h | h
        · rw [hro] at h; cases h
        · exact h
      iunfold kvAnyAu at Hw
      imod Hw $$ %(KVOp.txn (txnWireOf b.model)) %lf Hcl with #Hau
      imodintro
      -- (2026-10-20, linkv-txn stage A) the update fired at most once, its result persistent
      iexists (fun σ => iprop(□ ⌜lf.length ≤ σ.rev + 1⌝))
      isplitl
      · iright; iright
        isplitr
        · ipureintro; exact ⟨rfl, txn.txnPlainK_of_plain _ (txnPlain_wire _ hp hx hl)⟩
        iintro !>
        iapply kvOpAu_one $$ Hau
      · iintro !> - %σ #H; iexact H
    · cases hs : txn.txnServedLocally (txnWireOf b.model)
      · iunfold kvAnyAu at Hr
        imod Hr $$ %(KVOp.range (opGetModel [] [])) %lf Hcl with #Hau
        imodintro
        iexists (fun σ => iprop(⌜lf.length ≤ σ.rev + 1⌝))
        isplitl
        · iright; ileft
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          iapply kvOpAu_range $$ Hau
        · iintro !> - %σ H; iexact H
      · imodintro
        iexists (fun _ => iprop(True))
        isplitl
        · ileft; ipureintro; exact ⟨rfl, rfl⟩
        · iintro !> %h
          rw [h] at hser; simp at hser; rw [hser] at hs; cases hs
  imod Hsel with ⟨%Q, #Hdq, #Himp⟩
  ihave #Hu : □ txnUpdAt γr γr (txnWireOf b.model) Q $$ []
  · icases Hdq with (%H | ⟨%H, #Ha⟩ | ⟨%H, #Ha⟩)
    · imodintro; iunfold txnUpdAt; ileft; ipureintro; exact H
    · imodintro; iunfold txnUpdAt; iright; ileft; iframe Ha; ipureintro; exact H
    · imodintro; iunfold txnUpdAt; iright; iright; iframe Ha; ipureintro; exact H
  ihave #Hus := txnUpd_srvsAt addr E γr cid mid (txnWireOf b.model) Q $$ Hu
  iapply wp_fupd
  iapply (v3.txn.wp_CommitM tp (srvsAt addr E γr cid mid) ci cd b (W64 0) F Q) $$ [Hlt Hobj]
  · rw [srvsAt_addr]
    iframe Hlt
    iframe
    iframe #
    isplitl []
    · ipureintro; exact txnWireDepthOk_of_plain _ hp
    isplitl []
    · iapply knownAt_srvsAt $$ []
      iframe #
    isplitl []; rotate_left
    · ipureintro; exact txnSizeOk_wireOf hsz
    iapply txnReqPre_box
    imodintro
    inext
    iexact Hus
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  imod txnCallOut_persist _ _ _ $$ Hout with Hout
  imodintro
  iapply HΦ
  iframe Hlt
  iunfold txnCallOutP at Hout
  icases Hout with (⟨%Herr, %m, Hm, Hq⟩ | ⟨%Herr, -⟩)
  · ihave Hq := txnAns_srvsAt addr E γr (W64 0) cid mid F _ Q m $$ Hq
    ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m, Q
    iframe
    iframe #
  · iright
    ipureintro; exact ⟨Herr.1, Herr.2.1⟩

/-- **A real `*kv` meets the recipes' transaction contract** (`isEtcdTxnKVTodo`) at the server's
model (see the file header). Premises: the registration of etcd's `Txn` at `addr`, the server's
read side (`isServerReadM`), that `errors.As` can take `*rpctypes.EtcdError` (`hAs`), and that the
client's errors are client errors as `errors.Is` sees them (`clientErrsIs`). -/
theorem isEtcdTxnKVTodo_of_kv [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (addr : List GoString) (s : Loc) (E : apply.AEnv GF) (au : Bool)
    (γr : ReadNames) (cid mid : w64) (pfx : GoString)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (hrb : receiptBound GF ≤ 2 ^ 62) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isServerReadM au s E γr ∗
        kvObjAt api addr ∗ kvRegs (srvsAt addr E γr cid mid) ∗
        clientErrsIs ∗ kvAnyAu E γr ∗ kvLeasedCommitTodo E γr γr cid mid addr ⊢
      isEtcdTxnKVTodo (EM := v3rpc.etcdModelOfServer E γr false) (kvIfaceOf api) pfx := by
  iintro ⟨#Pc, #Hsrd, #Hkv, #Hrpc, #Hcei, #Hnr, #Hlc⟩
  unfold isEtcdTxnKVTodo
  iintro !> %Φ !> - HΦ
  imod (todo_ctx (GF := GF) hAs) with ⟨%cd, #Hctx, #Hce⟩
  iapply (v3.kv.wp_Txn api addr todoCtxVal cd) $$ []
  · iframe #
  inext
  iintro %t ⟨%tp, %Ht, Hobj, -⟩
  subst Ht
  iapply HΦ $$ %(txnIfaceOf tp)
  iexists (txnB tp addr cd)
  -- the commit at a floor, for both `Commit` triples
  have hcommit : ∀ (b : TxnBuild) (lo : w64), b.model.Under pfx → b.model.exactGets →
      txnSizeOk b.model →
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isServerReadM au s E γr ∗
        kvRegs (srvsAt addr E γr cid mid) ∗
        kvAnyAu E γr ∗ kvLeasedCommitTodo E γr γr cid mid addr ⊢
      {{ levelTok 0 ∗ txnB tp addr cd b ∗ etcdReached (EM := v3rpc.etcdModelOfServer E γr false) lo }}
        (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
          txnCommitResultTok (EM := v3rpc.etcdModelOfServer E γr false) pfx lo b.model resp err ∗
          (⌜err = GoInterface.nil⌝ ∨ ⌜err ≠ GoInterface.nil ∧ clientErr err⌝) }} := by
    intro b lo hu hx hsz
    iintro ⟨#Pc, #Hsrd, #Hrpc, #Hnr, #Hlc⟩ !> %Φ ⟨Hlt, HB, #Hlo⟩ HΦ
    iunfold txnB at HB
    icases HB with ⟨Hobj, %hp⟩
    by_cases hk : txn.txnReadonly (txnWireOf b.model) = true ∨ TxnModel.leaseFree b.model
    rotate_left
    · -- a writing transaction with a lease: the premise
      have hk1 : txn.txnReadonly (txnWireOf b.model) = false := by
        cases h : txn.txnReadonly (txnWireOf b.model)
        · rfl
        · exact absurd (Or.inl h) hk
      have hk2 : ¬ TxnModel.leaseFree b.model := fun h => hk (Or.inr h)
      iunfold kvLeasedCommitTodo at Hlc
      ihave ⟨#Ht, -⟩ := Hlc $$ %tp %todoCtxVal %cd %b %(⟨hp, hx, hk1, hk2⟩)
      ihave #Ht' := Ht $$ %lo %pfx %hu
      iapply Ht' $$ [Hlt Hobj] HΦ
      iframe Hlt Hobj Hlo
    -- the floor (unit W-M3): a certified log longer than `lo`, the update's result at the state
    -- the transaction linearized at
    ihave #Hinvs := srvKVInvs_of_readM au s E γr $$ Hsrd
    ihave %HNx := srvKVInvs_nx E γr $$ Hinvs
    imod (nx_of_reached E γr lo) $$ [$Hinvs $Hlo] with ⟨%lf, Hcl, %Hll⟩
    ihave ⟨%F, #HF, -⟩ := floor0_of_readM au s E γr $$ Hsrd
    iapply (kv_txn_commit tp addr E γr cid mid todoCtxVal cd b F lf hp hx hk hsz) $$ [Hlt Hobj Hcl]
    · iframe
      iframe #
    inext
    iintro %resp %err ⟨Hlt, Hout⟩
    iapply HΦ
    iframe Hlt
    icases Hout with (⟨%Herr, %m, %Q, #Hm, Hq, #Himp⟩ | %Herr)
    · subst Herr
      isplitl
      · iapply txnCommitResultTok_of_reply E γr γr (W64 0) F lo pfx b.model cid mid resp m Q lf
          hp hu hx Hll hrb HNx $$ [$Hm $Hq $Himp]
      · ileft; ipureintro; rfl
    · isplitl []
      · unfold txnCommitResultTok; ileft; ipureintro; exact Herr.1
      · iright; ipureintro; exact Herr
  isplitl [Hobj]
  · unfold txnB
    iframe
    ipureintro
    exact ⟨fun _ h => by simp [TxnBuild.empty, TxnModel.empty] at h,
      fun _ h => by simp [TxnBuild.empty, TxnModel.empty] at h⟩
  isplitl []
  · unfold txnBuilderSpecX
    isplitl []
    · iintro !> %b %sl %ms %Φ' !> ⟨HB, Hc, %hf⟩ HΦ'
      iunfold txnB at HB
      icases HB with ⟨Hobj, %hp⟩
      iapply (v3.txn.wp_If tp addr todoCtxVal cd b sl ms) $$ [Hobj Hc]
      · iframe; iframe #; ipureintro; exact hf
      inext
      iintro Hobj
      iapply HΦ'
      unfold txnB
      iframe
      ipureintro; exact hp
    isplitl []
    · iintro !> %b %sl %os %ops %Φ' !> ⟨HB, Hos, %hf⟩ HΦ'
      iunfold txnB at HB
      icases HB with ⟨Hobj, %hp⟩
      iapply (v3.txn.wp_Then_plain tp addr todoCtxVal cd b sl os ops) $$ [Hobj Hos]
      · iframe; iframe #; ipureintro; exact hf
      inext
      iintro Hobj
      iapply HΦ'
      unfold txnB
      iframe
      ipureintro
      have h2 := plain_append_ops os ops hf.1
      exact ⟨fun op h => by
        rcases List.mem_append.1 h with h | h
        · exact hp.1 op h
        · exact h2 op h, hp.2⟩
    isplitl []
    · iintro !> %b %sl %os %ops %Φ' !> ⟨HB, Hos, %hf⟩ HΦ'
      iunfold txnB at HB
      icases HB with ⟨Hobj, %hp⟩
      iapply (v3.txn.wp_Else_plain tp addr todoCtxVal cd b sl os ops) $$ [Hobj Hos]
      · iframe; iframe #; ipureintro; exact hf
      inext
      iintro Hobj
      iapply HΦ'
      unfold txnB
      iframe
      ipureintro
      have h2 := plain_append_ops os ops hf.1
      exact ⟨hp.1, fun op h => by
        rcases List.mem_append.1 h with h | h
        · exact hp.2 op h
        · exact h2 op h⟩
    isplitl []
    · iintro !> %b %lo %Φ' !> ⟨Hlt, HB, #Hlo, %hux⟩ HΦ'
      iapply (hcommit b lo hux.1 hux.2.1 hux.2.2) $$ [$Pc $Hsrd $Hrpc $Hnr $Hlc] [Hlt HB]
      · iframe; iframe #
      inext
      iintro %resp %err ⟨Hlt, Hr, -⟩
      iapply HΦ'
      iframe Hlt
      iexact Hr
    · iintro !> %b %Φ' !> ⟨Hlt, HB, %hxs⟩ HΦ'
      obtain ⟨hx, hsz⟩ := hxs
      iunfold txnB at HB
      icases HB with ⟨Hobj, %hp⟩
      by_cases hk : txn.txnReadonly (txnWireOf b.model) = true ∨ TxnModel.leaseFree b.model
      rotate_left
      · -- a writing transaction with a lease: the premise
        have hk1 : txn.txnReadonly (txnWireOf b.model) = false := by
          cases h : txn.txnReadonly (txnWireOf b.model)
          · rfl
          · exact absurd (Or.inl h) hk
        have hk2 : ¬ TxnModel.leaseFree b.model := fun h => hk (Or.inr h)
        iunfold kvLeasedCommitTodo at Hlc
        ihave ⟨-, #Ht⟩ := Hlc $$ %tp %todoCtxVal %cd %b %(⟨hp, hx, hk1, hk2⟩)
        iapply Ht $$ [Hlt Hobj] HΦ'
        iframe Hlt Hobj
      ihave ⟨%F, #HF, -⟩ := floor0_of_readM au s E γr $$ Hsrd
      ihave Hcl : iprop(nxOrNil E ([] : mvcc.Log)) $$ []
      · iunfold nxOrNil; ileft; ipureintro; rfl
      iapply (kv_txn_commit tp addr E γr cid mid todoCtxVal cd b F [] hp hx hk hsz) $$ [Hlt Hobj Hcl]
      · iframe
        iframe #
      inext
      iintro %resp %err ⟨Hlt, Hout⟩
      iapply HΦ'
      iframe Hlt
      unfold txnAnyResult
      icases Hout with (⟨%Herr, %m, %Q, #Hm, -⟩ | %Herr)
      · iright
        isplitl []
        · ipureintro; exact Herr
        iunfold txnRespMsg at Hm
        icases Hm with ⟨%Hrn, %h, %sl, %ps, #Hh, -, #Hok, -⟩
        iexists h, m.succeeded
        iframe Hh Hok
      · ileft; ipureintro; exact Herr.1
  · unfold txnCommitErrTodo
    iintro !> %b %lo %Φ' !> ⟨Hlt, HB, #Hlo, %hux⟩ HΦ'
    iapply (hcommit b lo hux.1 hux.2.1 hux.2.2) $$ [$Pc $Hsrd $Hrpc $Hnr $Hlc] [Hlt HB]
    · iframe; iframe #
    inext
    iintro %resp %err ⟨Hlt, Hr, Herr⟩
    iapply HΦ'
    iframe Hlt
    iframe Hr
    icases Herr with (%He | %He)
    · ileft; ipureintro; exact He
    · iright
      iunfold clientErrsIs at Hcei
      iapply Hcei $$ %err %He.2

/-- **The clients' updates and the operations with a lease** (persistent; 2026-10-15, unit T2: it
replaces the merge M1's non-plain credit): any operation's update (`kvAnyAu`, which a client that
does not track etcd's abstract state has, `kvAnyAu_of_inv`; unit W-M3: with the floor of a
certified log, at the server's read names: since D44 one set, a started server's request path's
and read loop's being the same, `ρ.rd = γr`) and, until unit
T3, the
clients' triples of a put and of a writing transaction with a lease (`kvLeasedPutTodo`,
`kvLeasedCommitTodo`), which no server spec covers. -/
def kvWritesOk (api : Loc) (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (cid mid : w64) : IProp GF :=
  iprop(kvAnyAu E γr ∗ kvLeasedPutTodo api E γr ∗ kvLeasedCommitTodo E γr γr cid mid addr)

instance kvWritesOk_persistent (api : Loc) (addr : List GoString) (E : apply.AEnv GF)
    (γr : ReadNames) (cid mid : w64) : Persistent (kvWritesOk api addr E γr cid mid) := by
  unfold kvWritesOk; infer_instance

end proofs

end client
end EtcdGrove
end Perennial

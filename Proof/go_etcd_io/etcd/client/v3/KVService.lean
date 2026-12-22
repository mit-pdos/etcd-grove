/-
**etcd's KV service: the one spec of each method, as the server proves it and the client relies on
it** (D44, 2026-10-25; until then in `client/v3/Results.lean`). Lean-first (no Rocq counterpart).

**etcd's specs of the KV methods** (`etcdPutSpec`, `etcdRangeSpec`, `etcdDeleteSpec`,
`etcdTxnSpec`: predicate transformers over the messages' models, `GrpcSpec`, at a member's apply
environment, read names and ids): a caller asking the request `o` gets a reply message `m` with
`putReplied` (`putReplyOk`, persistent, and the token of the revision the put made, `revMinted`),
`rangeReplyOk` at the committed index `c` the caller knows of, `deleteReplied`, `txnReplied`. The
server's handlers meet them as grpc runs them (`Results.lean`'s `etcd_putMethodMd`, ...,
`etcd_kv_served`, `etcd_kv_started`), which registers them at the member's address
(`isGrpcRpc`).

**The members as the client sees them** (`SrvAt`: an address, an apply environment, read names,
ids) and their registrations (`kvRegsAt`). A call through a client of several members passes the
conjunction of their specs (`anySpec`, `isGrpcRpcs_anySpec`); the reply is that of the member
whose handler ran.

**The client's side at the members** (`isKV api ms`: the members' registrations; the terms the
members' lemmas of the `*kv`'s calls are stated in, `KVMembers.lean`: `kvPutSpec`, ..., `floorsAt`,
`knownAt`, `putUpd`, ..., `putAns`, ..., with the lemmas that a caller's side meets the members'
spec, `putSpec_of`, ...) and **the client's view** (the reply's fields as functions of the state
the update fired at, `putStOk`, ...; the last section: `isKv api γ dup`, the precondition of the
calls' specs, in registry form: at each endpoint, etcd's KV methods registered at the specs that
name no member, `etcdPutSpecV γ`, ...).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.TxnRefusal
public import Proof.go_etcd_io.etcd.client.v3.InvTxnBuilder
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcd
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVRefused
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLogOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.TxnRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RangeModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Write
public import Spec.google_golang_org.protobuf.proto.MarshalIRR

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

/-! ## Plain operations -/

/-- An operation that is not a nested transaction (what the client's builder makes: `txnOpOf`
never gives one). -/
def TxnOp.plain : TxnOp → Prop
  | .txn _ _ _ => False
  | _ => True

/-- A transaction of plain operations, in both branches. -/
def TxnModel.plain (t : TxnModel) : Prop :=
  (∀ op ∈ t.thenOps, TxnOp.plain op) ∧ ∀ op ∈ t.elseOps, TxnOp.plain op

theorem opWire_plain (op : TxnOp) (h : TxnOp.plain op) : TxnOp.plain (opWire op) := by
  cases op <;> simp_all [TxnOp.plain, opWire]

theorem txnOpOf_plain (o : OpFull) (op : TxnOp) (h : txnOpOf o = some op) : TxnOp.plain op := by
  unfold txnOpOf at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; trivial)
    | cases h

/-! ## The response's model -/

mutual
/-- **A response message of an operation answers it** (`skip`: ranges header-only): the
message `m` of the server's response of the operation `op` with result `res` (the txn package's
`responseOpIs`): a get's count and key-values (as the range model's: `rangeKvsOk`, the leases
zeroed by a fast keys-only read) and `More` as a top-level range's (`srvMore` of the selection;
false if count-only), or nothing if header-only; a put's previous key-value, if any, of the put's key;
a delete's count, and its previous key-values in its range; a nested transaction's verdict and its
branch's responses. The inner headers' revisions are unconstrained here, and so is which key-values of
the state a put or delete returns (the server's `responseOpIs` ties them to the state the operation ran
on, since 2026-12-06): the relation keeps only where their keys lie, which an outer `namespace` wrapper
needs to strip its prefix (`txnPrefix.Commit`; ledger 2026-12-19, #100 GAP 4). -/
def opRespRel (skip : Bool) : TxnOp → TxnOpResult → OpRespM → Prop
  | .get o, .range sel n, .range _ kvs more count =>
      if skip then kvs = [] ∧ more = false ∧ count = W64 0
      else count = W64 (n : Int) ∧
        (∃ kvs', rangeKvsOk o sel kvs' ∧ kvs = kvs'.map (txn.leaseZ (txn.fastKeysOnly o))) ∧
        (sint.Z o.base.limit < 2 ^ 63 - 1 → more = (!o.base.countOnly && txn.srvMore o sel))
  | .put k _ _, .put, .put _ prev => ∀ kv ∈ prev, kv.key = k
  | .putKeep k _, .put, .put _ prev => ∀ kv ∈ prev, kv.key = k
  | .putIgnVal k _, .put, .put _ prev => ∀ kv ∈ prev, kv.key = k
  | .delete o, .delete n, .delete _ d prevs =>
      d = W64 (n : Int) ∧ ∀ kv ∈ prevs, inRange o.key o.base.rangeEnd kv.key = true
  | .txn _ ts es, .txn ok rs, .txn _ ok' ms =>
      ok' = ok ∧ (if ok then opRespsRel skip ts rs ms else opRespsRel skip es rs ms)
  | _, _, _ => False

/-- `opRespRel` of each operation, in order. -/
def opRespsRel (skip : Bool) : List TxnOp → List TxnOpResult → List OpRespM → Prop
  | [], [], [] => True
  | op :: ops, res :: rs, m :: ms => opRespRel skip op res m ∧ opRespsRel skip ops rs ms
  | _, _, _ => False
end

/-! ## What a transaction's reply tells the client -/

/-- **A transaction within the txn package's model** (`v3rpc.txnInModel` of the model; a
premise): each of its gets reads the transaction's revision and is not a sort cut early by a limit
(`txn.cutEarly`, `issues/etcd-range-sort-none-limit.md`). Until D19c (2026-10-18) of a read-only
transaction only; a writing one's gets are its apply's premise (`txn.txnShape`), which the KV
invariant now keeps of every committed entry. -/
def txnModelIn (t : TxnModel) : Prop :=
  ∀ o : OpFull, TxnOp.get o ∈ t.thenOps ++ t.elseOps → o.base.rev = W64 0 ∧ ¬ txn.cutEarly o

/-- **A read-only transaction is flat** (`notes/txn-nested.md`, L9: every operation a get). -/
theorem txnReadonly_plain (t : TxnModel) (h : txn.txnReadonly t = true) : TxnModel.plain t := by
  unfold txn.txnReadonly at h
  rw [List.all_eq_true] at h
  constructor
  · intro op hop
    have := h op (List.mem_append_left _ hop)
    cases op <;> simp_all [TxnOp.plain, txn.opIsGet]
  · intro op hop
    have := h op (List.mem_append_right _ hop)
    cases op <;> simp_all [TxnOp.plain, txn.opIsGet]

theorem txnWireOf_plain (t : TxnModel) (h : TxnModel.plain t) : TxnModel.plain (txnWireOf t) := by
  refine ⟨?_, ?_⟩
  · intro op hm
    simp only [txnWireOf, List.mem_map] at hm
    obtain ⟨op0, h0, rfl⟩ := hm
    exact opWire_plain op0 (h.1 op0 h0)
  · intro op hm
    simp only [txnWireOf, List.mem_map] at hm
    obtain ⟨op0, h0, rfl⟩ := hm
    exact opWire_plain op0 (h.2 op0 h0)

/-- **A transaction of plain operations within the model has the nested shape** (L8). This is the
one place a writing transaction's caller still meets `txnModelIn`: the source of `OpsNoCut` for a
plain transaction. -/
theorem txnNestOk_of_plain (t : TxnModel) (hp : TxnModel.plain t) (hin : txnModelIn t) :
    txnNestOk t := by
  have hnc : ∀ ops : List TxnOp, (∀ op ∈ ops, TxnOp.plain op) →
      (∀ o : OpFull, TxnOp.get o ∈ ops → ¬ txn.cutEarly o) → txn.OpsNoCut ops := by
    intro ops hp hc
    induction ops with
    | nil => trivial
    | cons op ops ih =>
      refine ⟨?_, ih (fun op' h => hp op' (List.mem_cons_of_mem _ h))
        (fun o h => hc o (List.mem_cons_of_mem _ h))⟩
      cases op with
      | get o => exact hc o List.mem_cons_self
      | txn _ _ _ => exact (hp _ List.mem_cons_self).elim
      | _ => trivial
  have hss : ∀ ops : List TxnOp, (∀ op ∈ ops, TxnOp.plain op) → txnSibSafeL ops := by
    intro ops hp
    induction ops with
    | nil => trivial
    | cons op ops ih =>
      have h0 := hp op List.mem_cons_self
      refine ⟨fun v _ => ?_, ?_, ih (fun op' h => hp op' (List.mem_cons_of_mem _ h))⟩
      · cases op with
        | txn _ _ _ => exact h0.elim
        | _ => trivial
      · cases op with
        | txn _ _ _ => exact h0.elim
        | _ => trivial
  exact ⟨hnc _ hp.1 (fun o h => (hin o (List.mem_append_left _ h)).2),
    hnc _ hp.2 (fun o h => (hin o (List.mem_append_right _ h)).2), hss _ hp.1, hss _ hp.2⟩


/-- **A plain transaction is within protobuf's recursion limit** (`txnDepthOk`; kvscw T3, #84: the
view's `Txn` takes it; `TxnDepthLemmas.txnModelDepth_plain`'s bound, three levels). -/
theorem txnDepthOk_of_plain (t : TxnModel) (h : TxnModel.plain t) : txnDepthOk t := by
  have hops : ∀ os : List TxnOp, (∀ o ∈ os, TxnOp.plain o) → txnOpsDepth os ≤ 2 := fun os hp =>
    txnOpsDepth_le fun o ho => by
      have := hp o ho
      cases o <;> simp_all [TxnOp.plain, txnOpDepth]
  have h1 := hops _ h.1
  have h2 := hops _ h.2
  unfold txnDepthOk txnModelDepth EtcdPb.pbRecursionLimit
  split <;> omega

/-- **A plain transaction meets the client's `Commit` premise on nesting** (`txn.Commit.specM`'s; the
callers that build flat transactions): the wire's transaction of the nested shape, within protobuf's
recursion limit, within the model (`notes/txn-nested.md`, Q2 lifted 2026-12-06). -/
theorem txnNestPre_of_plain (t : TxnModel) (hp : TxnModel.plain t) (hin : txnModelIn (txnWireOf t)) :
    txnNestOk (txnWireOf t) ∧ txnDepthOk (txnWireOf t) ∧
      (txn.txnReadonly (txnWireOf t) = true → txnModelIn (txnWireOf t)) :=
  ⟨txnNestOk_of_plain _ (txnWireOf_plain _ hp) hin, txnDepthOk_of_plain _ (txnWireOf_plain _ hp),
    fun _ => hin⟩

/-- `txn.Commit.specM`'s premise gives `txn.Commit.spec`'s (the latter's shape gated on the handler's
check accepting the transaction, as the view's). -/
theorem txnCommitPre_of_nest (t : TxnModel)
    (h : txnNestOk t ∧ txnDepthOk t ∧ (txn.txnReadonly t = true → txnModelIn t)) :
    txnDepthOk t ∧
      (txnRefusal t = none → txnNestOk t ∧ (txn.txnReadonly t = true → txnModelIn t)) :=
  ⟨h.2.1, fun _ => ⟨h.1, h.2.2⟩⟩

/-- A plain transaction meets `txn.Commit.spec`'s premise on nesting. -/
theorem txnCommitPre_of_plain (t : TxnModel) (hp : TxnModel.plain t) (hin : txnModelIn (txnWireOf t)) :
    txnDepthOk (txnWireOf t) ∧ (txnRefusal (txnWireOf t) = none →
      txnNestOk (txnWireOf t) ∧ (txn.txnReadonly (txnWireOf t) = true → txnModelIn (txnWireOf t))) :=
  txnCommitPre_of_nest _ (txnNestPre_of_plain t hp hin)

end client

/-- **A reply's revision fits** (`notes/bounds-plan.md`, B4): the revision `r` a reply carries,
and the three after it, fit `int64` (`r + 3 < 2 ^ 63`), so a caller may compute `r + 1`, `r + 2`
and `r + 3` (a revision to watch from, a guard's `ModRevision + 1`, ...). The server keeps its
revisions far below this (they count its applied entries, bounded by the time receipts); the
client's replies hand it on (a put's or delete's at `σ.rev + 1`, a read's at `σ.rev`) under one
name instead of a restated literal. Use `kvRevFits.lt`, not the unfolded definition. -/
def kvRevFits (r : Nat) : Prop := r + 3 < 2 ^ 63

theorem kvRevFits.lt {r : Nat} (h : kvRevFits r) : r + 3 < 2 ^ 63 := h

theorem kvRevFits.of_lt {r : Nat} (h : r + 3 < 2 ^ 63) : kvRevFits r := h

theorem kvRevFits.mono {r s : Nat} (h : kvRevFits r) (hs : s ≤ r) : kvRevFits s := by
  unfold kvRevFits at *; omega

namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section reply
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

end reply

section replyHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The log `log` is the KV model of a prefix of the cluster's requested log** (persistent, timeless): what a
member's certified log (`srvLogCert`, its witness `E.Nx`) is in the cluster's names (`kvPastLog_of_nx`). As
`kvRevLbZ`: `kvSame` names agree on it (`kvPastLog_same`), so a client holds it at the view's names. -/
def kvPastLog (γk : KVNames) (log : mvcc.Log) : IProp GF :=
  iprop(∃ L₀ : List EntryModel, monoListLbOwn γk.rlog L₀ ∗ ⌜kvModel γk L₀ = log⌝)

instance kvPastLog_persistent (γk : KVNames) (log : mvcc.Log) :
    Persistent (kvPastLog (GF := GF) γk log) := by
  unfold kvPastLog; infer_instance

instance kvPastLog_timeless (γk : KVNames) (log : mvcc.Log) :
    Timeless (kvPastLog (GF := GF) γk log) := by
  unfold kvPastLog; infer_instance

/-- **`σ` is a state etcd's KV `γk` has been in, its leases aside** (persistent; #102 item 7, 2026-12-22): the state
of a log the cluster committed, at some lease table (a range's reply does not show the leases). What a serializable
range answers with. Clients use its law `kvPast_leM`: the KV's state now extends `σ`. -/
def kvPast (γk : KVNames) (σ : KVState) : IProp GF :=
  iprop(∃ (log : mvcc.Log) (lt : LeaseTable), kvPastLog γk log ∗ ⌜σ = kvStateOf log lt⌝)

instance kvPast_persistent (γk : KVNames) (σ : KVState) : Persistent (kvPast (GF := GF) γk σ) := by
  unfold kvPast; infer_instance

instance kvPast_timeless (γk : KVNames) (σ : KVState) : Timeless (kvPast (GF := GF) γk σ) := by
  unfold kvPast; infer_instance

/-- **A log the server certified to the client** (persistent; strict M1, 2026-11-06: in place of
mvcc's `idxCert ∗ certOk`): a floor of the server's committed log (`srvApi.kvLogLb`), the apply
chain's witness of it (`E.Nx`: the KV model of a committed raft prefix, at the server's
`kvNxOff`/`kvNxOn`; what makes its revisions reached in the clients' model), its receipt and its
well-formedness with room for three more revisions (`rangeReadOkM`'s and the writer's facts):
so it is small (`srvLogCert_logOk`). -/
def srvLogCert (E : apply.AEnv GF) (log : mvcc.Log) : IProp GF :=
  iprop(srvApi.kvLogLb E.γs log ∗ □ E.Nx log ∗ ⧖ (mvcc.logCh log) ∗
    ⌜mvcc.LogWf' log ∧ log.length + 3 ≤ 2 ^ 63⌝)

instance srvLogCert_persistent (E : apply.AEnv GF) (log : mvcc.Log) :
    Persistent (srvLogCert E log) := by
  unfold srvLogCert; infer_instance

end replyHF

section reply
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]


open Iris.ProofMode in
/-- **A certified log is a well-formed small log** (D48; strict M1: as the server's
`srvApi.logOk_of_receipt`, by `preceipt_lt`). -/
theorem srvLogCert_logOk (E : apply.AEnv GF) (log : mvcc.Log) (hrb : receiptBound GF ≤ 2 ^ 62) :
    srvLogCert E log ⊢ ⌜mvcc.LogWf' log ∧ log.length < 2 ^ 63 ∧ txn.LogSmall log⌝ := by
  iunfold srvLogCert
  iintro ⟨-, -, Hr, %Hp⟩
  ihave %Hm := preceipt_lt _ $$ Hr
  ipureintro
  refine ⟨Hp.1, by omega, ?_⟩
  unfold txn.LogSmall txn.logChanges; unfold mvcc.logCh at Hm; omega

end reply

section replyHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **What a successful `Txn` of `t` delivers to the client** with the reply's message `m`, for a
client that knows the committed index `c` and has the floor `F` (the vertical slice's unit V2).
A read-only `t`: the server's run of `t` at a certified log extending `F`, after the read index
unless serializable (`readLogOk`), the header's revision its last; the verdict and the chosen
branch's responses the run's (`opRespsRel`). A writing `t`: the apply thread's application of
the request the proposed data decode to (`rq'`, whose transaction `t'` is `t` unless a range end
is `[0]`), at `x.log` extending `F`, the header's revision the write's; the verdict and the
responses the run's (ranges header-only if `skip`); mvcc's certificate of the log after and the
token minted (`revMinted`, exclusive: a reply's `Φ` is delivered once), with the write's witness
(`appliedWit γw`, unit C2a, at the request path's read names); unit W-M3: the caller's
certificate of the log read or written (`certOk`: its revisions are reached in the clients'
model) and `Q` of the state of the log the write met (the transaction's update fired there, at
most once: not persistent since 2026-10-20, linkv-txn stage A) or `□ Q`,
for a linearizable read-only `t`, of the log read (its read update, deposited with the read index,
fired there; as `rangeReplyOk`'s); (2026-12-09) a writing `t` that committed named live leases only, at
the table `Q`'s state has (`PathsLeaseOk`, `v3rpc.txnAppliedAns`'s). -/
def txnReplied (E : apply.AEnv GF) (γw γr : ReadNames) (c : w64) (F : mvcc.Log) (t : TxnModel)
    (Q : KVState → IProp GF) (cid mid : w64) (m : TxnRespM) : IProp GF :=
  if txn.txnReadonly t then
    iprop(∃ log : mvcc.Log, srvLogCert E log ∗ ⌜mvcc.LogPutsLe etcdKeyMax log⌝ ∗
      ⌜2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63 ∧ F <+: log ∧
        m.hdr.revision = W64 ((log.length : Int) - 1) ∧ m.hdr.clusterId = cid ∧
        m.hdr.memberId = mid ∧
        m.succeeded = (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).1 ∧
        opRespsRel false (t.branch m.succeeded)
          (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.2 m.resps⌝ ∗
      (if txn.txnSerializable t then iprop(True) else readLogOk γr c log) ∗
      (if txn.txnSerializable t then iprop(True) else (∃ lt, ⌜γr.kv.lm = .none → lt = []⌝ ∗ □ Q (kvStateOf log lt))))
  else
    iprop(∃ (tw : txn.TxnModelW) (hm : apply.HeaderModel) (rq' : apply.IRRModel) (t' : TxnModel)
        (x x' : apply.ApplyKV) (l : mvcc.Log) (skip : Bool),
      ⌜tw.toModel = t ∧ rq' = apply.withHeader (irrTxn tw) hm ∧ rq'.txn = some t' ∧
        t' = t ∧
        apply.applyStep rq' true x x' (.dispatched (.applied l false) skip) ∧
        m.hdr.revision = W64 (mvcc.writeRev x.log
          (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t').2.1 : Int) ∧
        m.hdr.clusterId = cid ∧ m.hdr.memberId = mid ∧
        F <+: x.log ∧ 2 ≤ x.log.length ∧ x.log.length + 4 ≤ 2 ^ 63 ∧
        m.succeeded = (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t').1 ∧
        opRespsRel skip (t'.branch m.succeeded)
          (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t').2.2 m.resps ∧
        -- (linkv-txn stage B1, 2026-10-20) the ranges run
        skip = false⌝ ∗
      srvLogCert E x'.log ∗ revMinted E x.log x'.log ∗ appliedWit γw x'.log ∗ ⌜mvcc.LogPutsLe etcdKeyMax x'.log⌝ ∗
        (∃ lt : LeaseTable, ⌜(γw.kv.lm = .none → lt = []) ∧
            (l ≠ x.log → txn.PathsLeaseOk (mvcc.stateAfter x.log) lt.ids
              (t'.branch (txn.txnOk (mvcc.stateAfter x.log) t')))⌝ ∗ Q (kvStateOf x.log lt)))

/-- **The revision a writing transaction's reply reached** (U1 of `notes/k8s-compactor-plan.md`,
2026-11-04, the user's approval; as `etcdPutSpec`'s `kvRevLb`): for a writing `t`, the KV has
reached the reply's revision (persistent: what a later `Compact` takes); for a read-only one,
nothing. -/
def txnRevLb (γk : KVNames) (t : TxnModel) (m : TxnRespM) : IProp GF :=
  if txn.txnReadonly t then iprop(True) else kvRevLb γk m.hdr.revision

instance txnRevLb_persistent (γk : KVNames) (t : TxnModel) (m : TxnRespM) :
    Persistent (txnRevLb (GF := GF) γk t m) := by
  unfold txnRevLb; split <;> infer_instance

end replyHF

section reply
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]


theorem txnRevLb_same (γk γk' : KVNames) (h : kvSame γk γk') (t : TxnModel) (m : TxnRespM) :
    txnRevLb (GF := GF) γk t m ⊢ txnRevLb γk' t m := by
  unfold txnRevLb; split
  · exact .rfl
  · exact kvRevLb_same γk γk' h m.hdr.revision

end reply

section replyHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of the KV service's `Txn`** (the vertical slice's unit V2; a predicate
transformer, as `etcdPutSpec`): a caller asking a transaction `t`, if read-only within the txn
package's model (`txnModelIn`: gets at the transaction's revision, no sort cut early by a limit),
who knows the committed index `c` and has the floor `F`, gets a reply message `m` with
`txnReplied`. A writing transaction (2026-10-15, unit T2) is plain in the KV model (`txn.txnPlain`:
its gets at revision `0`, its puts with no lease and no `IgnoreLease`) and of the nested shape
(`txnNestOk`; until 2026-12-06 every transaction was flat, `TxnModel.plain`, and within the model:
`notes/txn-nested.md`, Q2 lifted), or (the `Serve_dist`-cone change 1 (a), 2026-12-07)
at the member's revocable lease mode plain but for its puts' leases and keeping no key's lease (the auth-on
log's `txnPlainL`; with auth off too since #90 step 2, ledger 2026-12-08: `txnPermit_of_falseI`), with the
caller's update over the whole state `kvOpAu1 (.txn t) Q` (fired at most once, since
2026-10-20, linkv-txn stage A; persistent `kvOpAu` until then), whose `Q` of the state it
linearized at the reply carries (unit W-M3: in `txnReplied`, at the state of the log the write
met); a read-only one takes none (`Q` trivial) or, linearizable (unit W-M3), a read update
(`kvReadAu`, at the read names, as `etcdRangeSpec`'s), whose `□ Q` at the state of the log read
the reply carries. -/
def etcdTxnSpecW (E : apply.AEnv GF) (γw γr : ReadNames) (cid mid : w64) :
    TxnModel → (TxnRespM → IProp GF) → IProp GF :=
  fun (t : TxnModel) (Φ : TxnRespM → IProp GF) =>
    iprop(⌜txn.txnReadonly t = true → txnModelIn t⌝ ∗ ∃ Q : KVState → IProp GF,
      (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu γr.kv Q) ∨
        (⌜txn.txnReadonly t = false ∧
            (txn.txnPlainK t ∨ (γw.kv.lm = .revocable ∧ txn.txnLeased t ∧ txn.txnNoKeep t)) ∧ txnNestOk t⌝ ∗
          kvOpAu1 γw.kv (.txn t) Q)) ∗
      ∃ (c : w64) (F : mvcc.Log), committedAtLeast γr c ∗
      srvApi.kvLogLb E.γs F ∗
      ∀ m : TxnRespM, txnReplied E γw γr c F t Q cid mid m -∗ txnRevLb γw.kv t m -∗ Φ m)

end replyHF

section reply
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]


/-- **`etcdTxnSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec is
`etcdTxnSpecW`, over the models alone, what a service table holds; this is its form at the message
types). -/
def etcdTxnSpec (E : apply.AEnv GF) (γw γr : ReadNames) (cid mid : w64) :
    GrpcSpec (GF := GF) pbTxnRequest pbTxnResponse :=
  etcdTxnSpecW E γw γr cid mid

/-- **`etcdTxnSpec` within the cluster's workload `wl`** (FIT (A) step 2, #81): a writing transaction's writes
within `wl` (`KVOp.inWO`), what the server's handler at `wl` asks (`v3rpc.srvKVAns … wl …`). At `none`,
`etcdTxnSpec` (`etcdTxnSpecWl_none`). -/
def etcdTxnSpecWl (E : apply.AEnv GF) (γw γr : ReadNames) (wl : Option KVWl) (cid mid : w64) :
    GrpcSpec (GF := GF) pbTxnRequest pbTxnResponse :=
  fun t Φ => iprop(⌜txn.txnReadonly t = false → KVOp.inWO wl (.txn t)⌝ ∗ etcdTxnSpec E γw γr cid mid t Φ)

theorem etcdTxnSpecWl_none (E : apply.AEnv GF) (γw γr : ReadNames) (cid mid : w64) t Φ :
    etcdTxnSpec (GF := GF) E γw γr cid mid t Φ ⊢ etcdTxnSpecWl E γw γr none cid mid t Φ := by
  iintro H; unfold etcdTxnSpecWl; iframe H; ipureintro; exact fun _ => KVOp.inWO_none _

end reply

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **What a successful `Put` of `o` tells the client** about the reply's message `m` (persistent;
see the file header): since 2026-10-14 (unit C2a) with the witness that the log after is applied
through an index of the committed log at the read names `γr` (`appliedWit`: a linearizable read
at that index reads a log extending it, `client_get_after_put`); unit W-M3: the caller's
certificate of the log after (`certOk`: the put's revision is reached in the clients' model). -/
def putReplyOk (E : apply.AEnv GF) (γr : ReadNames) (F : mvcc.Log) (o : OpFull) (cid mid : w64)
    (m : PutRespM) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (x x' : apply.ApplyKV) (l : mvcc.Log) (skip : Bool),
    ⌜apply.applyStep (apply.withHeader (irrPut o) hm) true x x'
        (.dispatched (.applied l false) skip) ∧
      m.hdr.revision = W64 (x.log.length : Int) ∧ m.hdr.clusterId = cid ∧ m.hdr.memberId = mid ∧
      m.prev = (if o.base.prevKV then mvcc.findKey o.key (mvcc.stateAfter x.log) else none) ∧
      F <+: x.log ∧ 2 ≤ x.log.length ∧ x.log.length + 4 ≤ 2 ^ 63⌝ ∗
    srvLogCert E x'.log ∗ appliedWit γr x'.log ∗
    ⌜mvcc.LogPutsLe etcdKeyMax x'.log⌝)

instance putReplyOk_persistent (E : apply.AEnv GF) (γr : ReadNames) (F : mvcc.Log) (o : OpFull)
    (cid mid : w64) (m : PutRespM) : Persistent (putReplyOk E γr F o cid mid m) := by
  unfold putReplyOk; infer_instance

/-- **What a successful `Get` of `o` tells the client** about the reply's message `m`
(persistent; see the file header); 2026-10-14 (unit T1): a linearizable get's result `□ Q` at the
log read (its update, deposited with the read index, fired there; 2026-10-15, unit T2: at the
whole state of the log read, `kvStateOf`); a serializable one's log one of the cluster's
past (`kvPastLog`; #102 item 7, 2026-12-22); the log read extends the caller's floor `F` (the
vertical slice's unit V2); unit W-M3: the caller's certificate of the log read (`certOk`). -/
def rangeReplyOk (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log) (o : OpFull)
    (cid mid : w64) (Q : KVState → IProp GF) (m : RangeRespM) : IProp GF :=
  iprop(∃ log : mvcc.Log, srvLogCert E log ∗ ⌜mvcc.LogPutsLe etcdKeyMax log⌝ ∗
    ⌜2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63 ∧
      m.hdr.revision = W64 ((log.length : Int) - 1) ∧ m.hdr.clusterId = cid ∧
      m.hdr.memberId = mid ∧ sint.Z o.base.rev ≤ sint.Z m.hdr.revision ∧
      m.count = txn.srvCount o
        (mvcc.stateAt log (sint.nat (mvcc.rangeRev m.hdr.revision o.base.rev))) true ∧
      txn.srvRangeOk o (mvcc.stateAt log (sint.nat (mvcc.rangeRev m.hdr.revision o.base.rev)))
        m.kvs m.more ∧ F <+: log⌝ ∗
    (if o.base.serializable then kvPastLog γr.kv log else readLogOk γr c log) ∗
    (if o.base.serializable then iprop(True) else (∃ lt, ⌜γr.kv.lm = .none → lt = []⌝ ∗ □ Q (kvStateOf log lt))))

instance rangeReplyOk_persistent (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (o : OpFull) (cid mid : w64) (Q : KVState → IProp GF) (m : RangeRespM) :
    Persistent (rangeReplyOk E γr c F o cid mid Q m) := by
  unfold rangeReplyOk; split <;> infer_instance

/-- **What a successful `Put` of `o` delivers to the client** with the reply's message `m`
(the merge of the generic gRPC specification with the slice's unit V1, 2026-10-14): `putReplyOk`'s
knowledge (with its witness at the read names `γr`, unit C2a) and the token of the revision the
put made (`revMinted`, exclusive: a reply's `Φ` is delivered once, so the generic spec carries
it); unit W-M3: `□ Q` of the state of the log the put met (the put's
update fired there: the state it linearized at). -/
def putReplied (E : apply.AEnv GF) (γr : ReadNames) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (cid mid : w64) (m : PutRespM) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (x x' : apply.ApplyKV) (l : mvcc.Log) (skip : Bool),
    ⌜apply.applyStep (apply.withHeader (irrPut o) hm) true x x'
        (.dispatched (.applied l false) skip) ∧
      m.hdr.revision = W64 (x.log.length : Int) ∧ m.hdr.clusterId = cid ∧ m.hdr.memberId = mid ∧
      m.prev = (if o.base.prevKV then mvcc.findKey o.key (mvcc.stateAfter x.log) else none) ∧
      F <+: x.log ∧ 2 ≤ x.log.length ∧ x.log.length + 4 ≤ 2 ^ 63⌝ ∗
    srvLogCert E x'.log ∗ revMinted E x.log x'.log ∗ appliedWit γr x'.log ∗ ⌜mvcc.LogPutsLe etcdKeyMax x'.log⌝ ∗
    (∃ lt, ⌜(γr.kv.lm = .none → lt = []) ∧ ¬ (kvStateOf x.log lt).leaseMissing o.leaseID⌝ ∗ Q (kvStateOf x.log lt)))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]


open Iris.ProofMode in
/-- A delivered put's result, weakened (2026-10-19, D21 M6). -/
theorem putReplied_mono (E : apply.AEnv GF) (γr : ReadNames) (F : mvcc.Log) (o : OpFull)
    (Q Q' : KVState → IProp GF) (cid mid : w64) (m : PutRespM) (h : ∀ σ, Q σ ⊢ Q' σ) :
    putReplied E γr F o Q cid mid m ⊢ putReplied E γr F o Q' cid mid m := by
  iintro H
  unfold putReplied
  icases H with ⟨%hm, %x, %x', %l, %skip, %Hp, #Hc, Htok, #Hw, %Hk, ⟨%lt, %Hlt, HQ⟩⟩
  iexists hm, x, x', l, skip
  iframe Hc Htok Hw
  isplitr
  · ipureintro; exact Hp
  isplitr
  · ipureintro; exact Hk
  iexists lt
  isplitr
  · ipureintro; exact Hlt
  iapply h $$ HQ

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of the KV service's `Put`** (a predicate transformer; see the file header): a
caller asking the put `o` gets a reply message `m` with `putReplied` (`putReplyOk`, with its
witness at the read names `γr` (2026-10-14, unit C2a), and the revision's token), at a log
extending the caller's floor `F` (the vertical slice's unit V2); since 2026-10-15 (unit T2) a put
with no lease (any other flags) with the caller's persistent update over the whole state
`kvOpAu (.put o) Q`, whose `□ Q` of the state it linearized at the reply carries. -/
def etcdPutSpecW (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    OpFull → (PutRespM → IProp GF) → IProp GF :=
  fun (o : OpFull) (Φ : PutRespM → IProp GF) =>
    iprop(∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
      ∃ Q : KVState → IProp GF, ⌜o.leaseID = W64 0⌝ ∗ kvOpAu1 γr.kv (.put o) Q ∗
          ∀ m : PutRespM, putReplied E γr F o Q cid mid m -∗ kvRevLb γr.kv m.hdr.revision -∗
            Φ m)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]


/-- **`etcdPutSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec is
`etcdPutSpecW`, over the models alone, what a service table holds; this is its form at the message
types). -/
def etcdPutSpec (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcSpec (GF := GF) pbPutRequest pbPutResponse :=
  etcdPutSpecW E γr cid mid

/-- **`etcdPutSpec` within the cluster's workload `wl`** (FIT (A) step 2, #81): the put within `wl`
(`KVOp.inWO`), what the server's handler at `wl` asks. At `none`, `etcdPutSpec` (`etcdPutSpecWl_none`). -/
def etcdPutSpecWl (E : apply.AEnv GF) (γr : ReadNames) (wl : Option KVWl) (cid mid : w64) :
    GrpcSpec (GF := GF) pbPutRequest pbPutResponse :=
  fun o Φ => iprop(⌜KVOp.inWO wl (.put o)⌝ ∗ etcdPutSpec E γr cid mid o Φ)

theorem etcdPutSpecWl_none (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) o Φ :
    etcdPutSpec (GF := GF) E γr cid mid o Φ ⊢ etcdPutSpecWl E γr none cid mid o Φ := by
  iintro H; unfold etcdPutSpecWl; iframe H; ipureintro; exact KVOp.inWO_none _

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of the KV service's `Range`**: a caller that knows the committed index `c`
(`committedAtLeast γr c`; `0` is free) asking the range `o` gets a reply message `m` with
`rangeReplyOk` at `c`; since 2026-10-14 (unit T1) with the caller's persistent read update
(`kvReadAu`, over the whole state since 2026-10-15, unit T2: a linearizable range), or none (`Q`
trivial). -/
def etcdRangeSpecW (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    OpFull → (RangeRespM → IProp GF) → IProp GF :=
  fun (o : OpFull) (Φ : RangeRespM → IProp GF) =>
    iprop(∃ (c : w64) (F : mvcc.Log) (Q : KVState → IProp GF), committedAtLeast γr c ∗
      srvApi.kvLogLb E.γs F ∗
      (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜o.base.serializable = false⌝ ∗ kvReadAu γr.kv Q)) ∗
      ∀ m : RangeRespM, rangeReplyOk E γr c F o cid mid Q m -∗ Φ m)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]


/-- **`etcdRangeSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec is
`etcdRangeSpecW`, over the models alone, what a service table holds; this is its form at the message
types). -/
def etcdRangeSpec (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcSpec (GF := GF) pbRangeRequest pbRangeResponse :=
  etcdRangeSpecW E γr cid mid

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A failed `Range`'s reply facts** (persistent; k8s etcd3 7c-2 part 2, S6, 2026-11-06): what
the caller learns when `Range` fails with mvcc's future-revision or compacted error, `P` the
condition (`rangeFutureAt`, `rangeCompactedAt`): `rangeReplyOk`'s facts of the log read without a
reply, a certified log `log` extending the floor `F`, the compaction revision `crev` read with it,
at most the log's last revision (GAP-1 D2, 2026-11-30, as `rangeErrAt`) (its permit `E.Cp crev`; R8, 2026-11-08, the second `lean` merge: over mvcc's API as
`rangeReplyOk`, in place of `lean`'s `idxCert`/`certOk`/`crevLb`), read after the read index unless
serializable, the read's `□ Q` there. -/
def rangeErrReply (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (P : mvcc.Log → Int → Prop) : IProp GF :=
  iprop(∃ (log : mvcc.Log) (crev : Int), srvApi.kvLogLb E.γs log ∗ □ E.Nx log ∗
    ⧖ (mvcc.logCh log) ∗ □ E.Cp crev ∗
    ⌜mvcc.LogWf' log ∧ 2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63 ∧ F <+: log ∧ -1 ≤ crev ∧
      crev ≤ (log.length : Int) - 1 ∧ P log crev⌝ ∗
    (if o.base.serializable then iprop(True) else readLogOk γr c log) ∗
    (if o.base.serializable then iprop(True) else (∃ lt, ⌜γr.kv.lm = .none → lt = []⌝ ∗ □ Q (kvStateOf log lt))))

instance rangeErrReply_persistent (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (o : OpFull) (Q : KVState → IProp GF) (P : mvcc.Log → Int → Prop) :
    Persistent (rangeErrReply E γr c F o Q P) := by
  unfold rangeErrReply; split <;> infer_instance

/-- **A range's future-revision error at the view** (GAP-1): with the read's update `Q` trivial or the
request linearizable (what `rangeUpdKV` gives), the update fired at a state below the revision asked
(serializable: `Q = True`, at the log read). (k8s's `rangeErrReply_future` is its linearizable case.) -/
theorem rangeErrReply_futureV (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (o : OpFull) (Q : KVState → IProp GF)
    (hq : Q = (fun _ => iprop(True)) ∨ o.base.serializable = false) :
    rangeErrReply E γr c F o Q (rangeFutureAt o) ⊢
      ∃ σ : KVState, □ Q σ ∗ ⌜(σ.rev : Int) < sint.Z o.base.rev⌝ := by
  iintro #H
  iunfold rangeErrReply at H
  icases H with ⟨%l, %crev, -, -, -, -, %Hl, -, #HQ⟩
  obtain ⟨-, hlen, hlen', -, -, -, hfut⟩ := Hl
  unfold rangeFutureAt at hfut
  have h2 : sint.Z (W64 ((l.length : Int) - 1)) = (l.length : Int) - 1 := by word
  cases hs : o.base.serializable
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    icases HQ with ⟨%ltq, -, #HQ⟩
    iexists kvStateOf l ltq
    iframe HQ
    ipureintro
    rw [kvStateOf_rev]
    omega
  · have hQ : Q = fun _ => iprop(True) := hq.resolve_right (by simp [hs])
    subst hQ
    iexists kvStateOf l []
    isplitr
    · imodintro; itrivial
    ipureintro
    rw [kvStateOf_rev]
    omega

/-- mvcc's two read errors have different descriptions. -/
theorem compactedDesc_ne_futureRevDesc :
    go_etcd_io.etcd.cache.v3.compactedDesc ≠ go_etcd_io.etcd.cache.v3.futureRevDesc := by
  decide

/-- **A compacted read at a log's state** (GAP-1, compacted half, form C1): the compacted condition at
the log `l` and a compaction revision `crev` at most its last revision (D2), at the state of `l`: `crev`
at most the state's revision, the revision asked at most it, and the revision read below `crev`. -/
theorem rangeCompactedAt_kvState (o : OpFull) (l : mvcc.Log) (crev : Int) (lt : LeaseTable)
    (hlen : 2 ≤ l.length) (hlen' : l.length + 3 ≤ 2 ^ 63) (hc : crev ≤ (l.length : Int) - 1)
    (h : rangeCompactedAt o l crev) :
    crev ≤ ((kvStateOf l lt).rev : Int) ∧ sint.Z o.base.rev ≤ ((kvStateOf l lt).rev : Int) ∧
      sint.Z (mvcc.rangeRev (W64 ((kvStateOf l lt).rev : Int)) o.base.rev) < crev := by
  unfold rangeCompactedAt at h
  have h2 : sint.Z (W64 ((l.length : Int) - 1)) = (l.length : Int) - 1 := by word
  have hr : (((kvStateOf l lt).rev : Nat) : Int) = (l.length : Int) - 1 := by
    rw [kvStateOf_rev]; omega
  rw [hr]
  exact ⟨hc, by omega, h.2⟩

/-- **A range's compacted error at the view** (GAP-1, compacted half, form C1): with the read's update
`Q` trivial or the request linearizable (what `rangeUpdKV` gives), the update fired at a state whose
revision is at least the compaction revision `crev` read and the revision asked, the revision read
below `crev` (serializable: `Q = True`, at the log read). With `crev` at most the state's revision this
excludes a request at revision `0` or below (`rangeRev` then reads at the state's revision). -/
theorem rangeErrReply_compactedV (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (o : OpFull) (Q : KVState → IProp GF)
    (hq : Q = (fun _ => iprop(True)) ∨ o.base.serializable = false) :
    rangeErrReply E γr c F o Q (rangeCompactedAt o) ⊢
      ∃ (σ : KVState) (crev : Int), □ Q σ ∗
        ⌜crev ≤ (σ.rev : Int) ∧ sint.Z o.base.rev ≤ (σ.rev : Int) ∧
          sint.Z (mvcc.rangeRev (W64 (σ.rev : Int)) o.base.rev) < crev⌝ := by
  iintro #H
  iunfold rangeErrReply at H
  icases H with ⟨%l, %crev, -, -, -, -, %Hl, -, #HQ⟩
  obtain ⟨-, hlen, hlen', -, -, hc, hcmp⟩ := Hl
  cases hs : o.base.serializable
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    icases HQ with ⟨%ltq, -, #HQ⟩
    iexists kvStateOf l ltq, crev
    iframe HQ
    ipureintro
    exact rangeCompactedAt_kvState o l crev ltq hlen hlen' hc hcmp
  · have hQ : Q = fun _ => iprop(True) := hq.resolve_right (by simp [hs])
    subst hQ
    iexists kvStateOf l [], crev
    isplitr
    · imodintro; itrivial
    ipureintro
    exact rangeCompactedAt_kvState o l crev [] hlen hlen' hc hcmp

/-- **etcd's `Range` with the caller's error outcome** (the metadata form; k8s 7e-1, registration
(A), 2026-11-10): `etcdRangeSpec`'s, and the error outcome at every description when the request's
check refuses it (`v3rpc.rangeCheck`), at the future revision's and the compacted one's descriptions
from the read's facts at the error (`rangeErrReply`), and (#101 item 6, 2026-12-22) at every other description but the KV
refusals' (`kvRefusalDescs`), no information. `KVServiceOn.etcdRangeSpecM false`'s, without
its auth parts (`etcdRangeSpecE_M`, `etcdRangeSpecM_E`), which are trivial with auth off. -/
def etcdRangeSpecEW (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcMd → OpFull → (RangeRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _md (o : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (c : w64) (F : mvcc.Log) (Q : KVState → IProp GF), committedAtLeast γr c ∗
      srvApi.kvLogLb E.γs F ∗
      (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜o.base.serializable = false⌝ ∗ kvReadAu γr.kv Q)) ∗
      (⌜v3rpc.rangeCheck o ≠ none⌝ -∗ □ ∀ d, Ψe d) ∗
      (□ ∀ d, ⌜d ≠ go_etcd_io.etcd.cache.v3.futureRevDesc⌝ → ⌜d ≠ go_etcd_io.etcd.cache.v3.compactedDesc⌝ →
        ⌜d ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ → Ψe d) ∗
      ((rangeErrReply E γr c F o Q (rangeFutureAt o) -∗ Ψe go_etcd_io.etcd.cache.v3.futureRevDesc) ∧
        (rangeErrReply E γr c F o Q (rangeCompactedAt o) -∗
          Ψe go_etcd_io.etcd.cache.v3.compactedDesc)) ∗
      ∀ m : RangeRespM, rangeReplyOk E γr c F o cid mid Q m -∗ Φ m)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]


/-- **`etcdRangeSpecEW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec is
`etcdRangeSpecEW`, over the models alone, what a service table holds; this is its form at the
message types). -/
def etcdRangeSpecE (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbRangeRequest pbRangeResponse :=
  etcdRangeSpecEW E γr cid mid

/-- `etcdRangeSpec`'s caller, giving the error outcome at every description, meets
`etcdRangeSpecE`. -/
theorem etcdRangeSpec_E (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    ∀ md o Φ Ψe, GrpcSpec.md (etcdRangeSpec (GF := GF) E γr cid mid) md o Φ Ψe ⊢
      |==> etcdRangeSpecE E γr cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold GrpcSpec.md etcdRangeSpec etcdRangeSpecW etcdRangeSpecE etcdRangeSpecEW
  iintro ⟨⟨%c, %F, %Q, #Hc, #HF, Hq, Hk⟩, #HΨe⟩
  imodintro
  iexists c, F, Q
  iframe Hc HF Hq Hk
  isplitr
  · iintro -; iexact HΨe
  isplitr
  · iintro !> %d - - -; iapply HΨe
  isplit
  · iintro -; iapply HΨe
  · iintro -; iapply HΨe

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's `Put` with the caller's error outcome** (the metadata form; kvscw P4, #84, T2 in process,
as `etcdRangeSpecEW`): `etcdPutSpecW`'s, the error outcome at every description but the KV refusals'
(`kvRefusalDescs`), at key-not-found's only with the update fired at a state where the put is refused
(`putRefusedAt`), the reply and that refusal alternatives (`∧`). `KVServiceOn.etcdPutSpecMW false`'s
without its auth parts (`etcdPutSpecE_M`). -/
def etcdPutSpecEW (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcMd → OpFull → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _md (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, ⌜d ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ → Ψe d) ∗
      ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
      ∃ Q : KVState → IProp GF, ⌜o.leaseID = W64 0⌝ ∗ kvOpAu1 γr.kv (.put o) Q ∗
        ((∀ m : PutRespM, putReplied E γr F o Q cid mid m -∗ kvRevLb γr.kv m.hdr.revision -∗
            Φ m) ∧
         ((∃ σ : KVState, Q σ ∗ ⌜putRefusedAt o σ⌝) -∗
          Ψe go_etcd_io.etcd.cache.v3.keyNotFoundDesc)))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`etcdPutSpecEW` at the messages' models**. -/
def etcdPutSpecE (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbPutRequest pbPutResponse :=
  etcdPutSpecEW E γr cid mid

/-- `etcdPutSpec`'s caller, giving the error outcome at every description, meets `etcdPutSpecE`. -/
theorem etcdPutSpec_E (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    ∀ md o Φ Ψe, GrpcSpec.md (etcdPutSpec (GF := GF) E γr cid mid) md o Φ Ψe ⊢
      |==> etcdPutSpecE E γr cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold GrpcSpec.md etcdPutSpec etcdPutSpecW etcdPutSpecE etcdPutSpecEW
  iintro ⟨⟨%F, #HF, %Q, %Hl, Hau, Hk⟩, #HΨe⟩
  imodintro
  isplitr
  · iintro !> %d -; iapply HΨe
  iexists F
  iframe HF
  iexists Q
  iframe Hau
  isplitr
  · ipureintro; exact Hl
  isplit
  · iexact Hk
  · iintro -; iapply HΨe

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's `Txn` with the caller's error outcome** (the metadata form; kvscw T3 in process, #84, as
`etcdPutSpecEW`): a transaction the handler's check refuses (`txnRefusal`) at its error's description,
with no update; otherwise `etcdTxnSpecW`'s, a writing one of the nested shape (`txnNestOk`), the error
outcome at every description but the KV refusals' (`kvRefusalDescs`), at key-not-found's only with the
update fired at a state where the transaction is refused (`txnRefusedAt`), the reply and that refusal
alternatives (`∧`). `KVServiceOn.etcdTxnSpecMW false`'s without its auth parts (`etcdTxnSpecE_M`). -/
def etcdTxnSpecEW (E : apply.AEnv GF) (γw γr : ReadNames) (cid mid : w64) :
    GrpcMd → TxnModel → (TxnRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _md (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    match txnRefusal t with
    | some e => iprop((□ ∀ d, ⌜d ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ → Ψe d) ∗ Ψe e.desc)
    | none =>
    iprop((□ ∀ d, ⌜d ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ → Ψe d) ∗
      ⌜txn.txnReadonly t = true → txnModelIn t⌝ ∗
      ∃ Q : KVState → IProp GF,
      (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu γr.kv Q) ∨
        (⌜txn.txnReadonly t = false ∧
            (txn.txnPlainK t ∨ (γw.kv.lm = .revocable ∧ txn.txnLeased t ∧ txn.txnNoKeep t)) ∧ txnNestOk t⌝ ∗
          kvOpAu1 γw.kv (.txn t) Q)) ∗
      ∃ (c : w64) (F : mvcc.Log), committedAtLeast γr c ∗
      srvApi.kvLogLb E.γs F ∗
      ((∀ m : TxnRespM, txnReplied E γw γr c F t Q cid mid m -∗ txnRevLb γw.kv t m -∗ Φ m) ∧
       ((∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt t σ⌝) -∗
        Ψe go_etcd_io.etcd.cache.v3.keyNotFoundDesc)))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`etcdTxnSpecEW` at the messages' models**. -/
def etcdTxnSpecE (E : apply.AEnv GF) (γw γr : ReadNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbTxnRequest pbTxnResponse :=
  etcdTxnSpecEW E γw γr cid mid

/-- `etcdTxnSpec`'s caller, giving the error outcome at every description, meets `etcdTxnSpecE`. -/
theorem etcdTxnSpec_E (E : apply.AEnv GF) (γw γr : ReadNames) (cid mid : w64) :
    ∀ md t Φ Ψe, GrpcSpec.md (etcdTxnSpec (GF := GF) E γw γr cid mid) md t Φ Ψe ⊢
      |==> etcdTxnSpecE E γw γr cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  unfold GrpcSpec.md etcdTxnSpec etcdTxnSpecW etcdTxnSpecE etcdTxnSpecEW
  cases hr : txnRefusal t with
  | some e =>
    simp only
    iintro ⟨-, #HΨe⟩
    imodintro
    isplitr
    · iintro !> %d -; iapply HΨe
    iapply HΨe
  | none =>
  simp only
  iintro ⟨⟨%Hpl, %Q, Hd, %c, %F, #Hc, #HF, Hk⟩, #HΨe⟩
  imodintro
  isplitr
  · iintro !> %d -; iapply HΨe
  isplitr
  · ipureintro; exact Hpl
  iexists Q
  isplitl [Hd]
  · iexact Hd
  iexists c, F
  iframe Hc HF
  isplit
  · iexact Hk
  · iintro -; iapply HΨe


/-- **etcd's `Put` with the caller's error outcome, within the cluster's workload `wl`** (persistent
registration's spec; the union of kvscw's error outcome, #84, and FIT (A) step 2's bound, #81, decided by
coordinator-E, #84 7457786392): `etcdPutSpecE`'s, the put within `wl` (`KVOp.inWO`, where `etcdPutSpecWl`
has it). What a server whose handlers run at `wl` registers. At `none`, `etcdPutSpecE`
(`etcdPutSpecEWl_none`, `etcdPutSpecEWl_E`). -/
def etcdPutSpecEWl (E : apply.AEnv GF) (γr : ReadNames) (wl : Option KVWl) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbPutRequest pbPutResponse :=
  fun md o Φ Ψe => iprop(⌜KVOp.inWO wl (.put o)⌝ ∗ etcdPutSpecE E γr cid mid md o Φ Ψe)

/-- `etcdPutSpecE`'s caller meets `etcdPutSpecEWl` at `none`. -/
theorem etcdPutSpecEWl_none (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    ∀ md o Φ Ψe, etcdPutSpecE (GF := GF) E γr cid mid md o Φ Ψe ⊢
      |==> etcdPutSpecEWl E γr none cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdPutSpecEWl
  iintro H; imodintro; iframe H; ipureintro; exact KVOp.inWO_none _

/-- `etcdPutSpecEWl`'s caller meets `etcdPutSpecE`, at any `wl`. -/
theorem etcdPutSpecEWl_E (E : apply.AEnv GF) (γr : ReadNames) (wl : Option KVWl) (cid mid : w64) :
    ∀ md o Φ Ψe, etcdPutSpecEWl (GF := GF) E γr wl cid mid md o Φ Ψe ⊢
      |==> etcdPutSpecE E γr cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdPutSpecEWl
  iintro ⟨-, H⟩; imodintro; iexact H

/-- `etcdPutSpecWl`'s caller, giving the error outcome at every description, meets `etcdPutSpecEWl`. -/
theorem etcdPutSpecWl_EWl (E : apply.AEnv GF) (γr : ReadNames) (wl : Option KVWl) (cid mid : w64) :
    ∀ md o Φ Ψe, GrpcSpec.md (etcdPutSpecWl (GF := GF) E γr wl cid mid) md o Φ Ψe ⊢
      |==> etcdPutSpecEWl E γr wl cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold GrpcSpec.md etcdPutSpecWl etcdPutSpecEWl
  iintro ⟨⟨%Hw, H⟩, #HΨe⟩
  imod (etcdPutSpec_E E γr cid mid md o Φ Ψe) $$ [H] with H
  · unfold GrpcSpec.md; iframe H; iexact HΨe
  imodintro; iframe H; ipureintro; exact Hw

/-- **etcd's `Txn` with the caller's error outcome, within the cluster's workload `wl`** (the union of
kvscw's error outcome, #84, and FIT (A) step 2's bound, #81, decided by coordinator-E, #84 7457786392):
`etcdTxnSpecE`'s, a writing transaction's writes within `wl` (where `etcdTxnSpecWl` has it). What a server
whose handlers run at `wl` registers. At `none`, `etcdTxnSpecE` (`etcdTxnSpecEWl_none`,
`etcdTxnSpecEWl_E`). -/
def etcdTxnSpecEWl (E : apply.AEnv GF) (γw γr : ReadNames) (wl : Option KVWl) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbTxnRequest pbTxnResponse :=
  fun md t Φ Ψe => iprop(⌜txn.txnReadonly t = false → KVOp.inWO wl (.txn t)⌝ ∗
    etcdTxnSpecE E γw γr cid mid md t Φ Ψe)

/-- `etcdTxnSpecE`'s caller meets `etcdTxnSpecEWl` at `none`. -/
theorem etcdTxnSpecEWl_none (E : apply.AEnv GF) (γw γr : ReadNames) (cid mid : w64) :
    ∀ md t Φ Ψe, etcdTxnSpecE (GF := GF) E γw γr cid mid md t Φ Ψe ⊢
      |==> etcdTxnSpecEWl E γw γr none cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  unfold etcdTxnSpecEWl
  iintro H; imodintro; iframe H; ipureintro; exact fun _ => KVOp.inWO_none _

/-- `etcdTxnSpecEWl`'s caller meets `etcdTxnSpecE`, at any `wl`. -/
theorem etcdTxnSpecEWl_E (E : apply.AEnv GF) (γw γr : ReadNames) (wl : Option KVWl) (cid mid : w64) :
    ∀ md t Φ Ψe, etcdTxnSpecEWl (GF := GF) E γw γr wl cid mid md t Φ Ψe ⊢
      |==> etcdTxnSpecE E γw γr cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  unfold etcdTxnSpecEWl
  iintro ⟨-, H⟩; imodintro; iexact H

/-- `etcdTxnSpecWl`'s caller, giving the error outcome at every description, meets `etcdTxnSpecEWl`. -/
theorem etcdTxnSpecWl_EWl (E : apply.AEnv GF) (γw γr : ReadNames) (wl : Option KVWl) (cid mid : w64) :
    ∀ md t Φ Ψe, GrpcSpec.md (etcdTxnSpecWl (GF := GF) E γw γr wl cid mid) md t Φ Ψe ⊢
      |==> etcdTxnSpecEWl E γw γr wl cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  unfold GrpcSpec.md etcdTxnSpecWl etcdTxnSpecEWl
  iintro ⟨⟨%Hw, H⟩, #HΨe⟩
  imod (etcdTxnSpec_E E γw γr cid mid md t Φ Ψe) $$ [H] with H
  · unfold GrpcSpec.md; iframe H; iexact HΨe
  imodintro; iframe H; ipureintro; exact Hw

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **What a successful `DeleteRange` of `o` tells the client** about the reply's message `m`
(persistent): the apply thread's application of the delete `op'` the proposed data decode to
(`o` itself unless a range end is empty, `deleteRange_end_to_end`'s `deleteAppliedOk`), at the log
the entry met, the reply's header revision the delete's write revision, its ids the cluster's and
member's, `Deleted` the number of keys in the range, `PrevKvs` their key-values if asked;
mvcc's certificate of the log after. -/
def deleteReplyOk (E : apply.AEnv GF) (γr : ReadNames) (F : mvcc.Log) (o : OpFull) (cid mid : w64)
    (m : DelRespM) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel) (op' : OpFull) (x x' : apply.ApplyKV)
      (l : mvcc.Log) (skip : Bool),
    ⌜rq' = apply.withHeader (irrDeleteRange o) hm ∧ rq'.deleteRange = some op' ∧
      op' = o ∧
      apply.applyStep rq' true x x' (.dispatched (.applied l false) skip) ∧
      m.hdr.revision =
        W64 ((mvcc.writeRev x.log (txn.delChanges (mvcc.stateAfter x.log) op') : Nat) : Int) ∧
      m.hdr.clusterId = cid ∧ m.hdr.memberId = mid ∧
      m.deleted = W64 ((rangeIn (mvcc.stateAfter x.log) op').length : Int) ∧
      m.prevs = (if op'.base.prevKV then rangeIn (mvcc.stateAfter x.log) op' else []) ∧
      F <+: x.log ∧ 2 ≤ x.log.length ∧ x.log.length + 4 ≤ 2 ^ 63⌝ ∗
    srvLogCert E x'.log ∗ appliedWit γr x'.log ∗
    ⌜mvcc.LogPutsLe etcdKeyMax x'.log⌝)

instance deleteReplyOk_persistent (E : apply.AEnv GF) (γr : ReadNames) (F : mvcc.Log) (o : OpFull)
    (cid mid : w64) (m : DelRespM) : Persistent (deleteReplyOk E γr F o cid mid m) := by
  unfold deleteReplyOk; infer_instance

/-- **What a successful `DeleteRange` of `o` delivers to the client** (as `putReplied`):
`deleteReplyOk`'s knowledge and the revision's token (`revMinted`; none minted if nothing was
deleted). -/
def deleteReplied (E : apply.AEnv GF) (γr : ReadNames) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (cid mid : w64) (m : DelRespM) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel) (op' : OpFull) (x x' : apply.ApplyKV)
      (l : mvcc.Log) (skip : Bool),
    ⌜rq' = apply.withHeader (irrDeleteRange o) hm ∧ rq'.deleteRange = some op' ∧
      op' = o ∧
      apply.applyStep rq' true x x' (.dispatched (.applied l false) skip) ∧
      m.hdr.revision =
        W64 ((mvcc.writeRev x.log (txn.delChanges (mvcc.stateAfter x.log) op') : Nat) : Int) ∧
      m.hdr.clusterId = cid ∧ m.hdr.memberId = mid ∧
      m.deleted = W64 ((rangeIn (mvcc.stateAfter x.log) op').length : Int) ∧
      m.prevs = (if op'.base.prevKV then rangeIn (mvcc.stateAfter x.log) op' else []) ∧
      F <+: x.log ∧ 2 ≤ x.log.length ∧ x.log.length + 4 ≤ 2 ^ 63⌝ ∗
    srvLogCert E x'.log ∗ revMinted E x.log x'.log ∗ appliedWit γr x'.log ∗ ⌜mvcc.LogPutsLe etcdKeyMax x'.log⌝ ∗
    (∃ lt, ⌜γr.kv.lm = .none → lt = []⌝ ∗ Q (kvStateOf x.log lt)))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]


open Iris.ProofMode in
/-- A delivered delete's result, weakened (2026-10-20, linkv-txn stage A). -/
theorem deleteReplied_mono (E : apply.AEnv GF) (γr : ReadNames) (F : mvcc.Log) (o : OpFull)
    (Q Q' : KVState → IProp GF) (cid mid : w64) (m : DelRespM) (h : ∀ σ, Q σ ⊢ Q' σ) :
    deleteReplied E γr F o Q cid mid m ⊢ deleteReplied E γr F o Q' cid mid m := by
  iintro H
  unfold deleteReplied
  icases H with ⟨%hm, %rq', %op', %x, %x', %l, %skip, %Hp, #Hc, Htok, #Hw, %Hk, ⟨%lt, %Hlt, HQ⟩⟩
  iexists hm, rq', op', x, x', l, skip
  iframe Hc Htok Hw
  isplitr
  · ipureintro; exact Hp
  isplitr
  · ipureintro; exact Hk
  iexists lt
  isplitr
  · ipureintro; exact Hlt
  iapply h $$ HQ

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of the KV service's `DeleteRange`**: a caller asking the delete `o` gets a
reply message `m` with `deleteReplied` (`deleteReplyOk` and the revision's token); since
2026-10-15 (unit T2) a delete whose range end is not `[0]` (the wire keeps it), with the caller's
update over the whole state, fired at most once since 2026-10-20 (linkv-txn stage A, as `Put`
since D21 M6) `kvOpAu1 (.deleteRange o) Q`, whose `Q` of the state it linearized at the reply
carries. -/
def etcdDeleteSpecW (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    OpFull → (DelRespM → IProp GF) → IProp GF :=
  fun (o : OpFull) (Φ : DelRespM → IProp GF) =>
    iprop(∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
      ∃ Q : KVState → IProp GF, kvOpAu1 γr.kv (.deleteRange o) Q ∗
      ∀ m : DelRespM, deleteReplied E γr F o Q cid mid m -∗ Φ m)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]


/-- **`etcdDeleteSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec is
`etcdDeleteSpecW`, over the models alone, what a service table holds; this is its form at the
message types). -/
def etcdDeleteSpec (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcSpec (GF := GF) pbDeleteRangeRequest pbDeleteRangeResponse :=
  etcdDeleteSpecW E γr cid mid

/-- **`etcdDeleteSpec` within the cluster's workload `wl`** (FIT (A), #81 7457510385): the delete within `wl`
(`KVOp.inWO`: the keys it removes), what the server's handler at `wl` asks. At `none`, `etcdDeleteSpec`
(`etcdDeleteSpecWl_none`). -/
def etcdDeleteSpecWl (E : apply.AEnv GF) (γr : ReadNames) (wl : Option KVWl) (cid mid : w64) :
    GrpcSpec (GF := GF) pbDeleteRangeRequest pbDeleteRangeResponse :=
  fun o Φ => iprop(⌜KVOp.inWO wl (.deleteRange o)⌝ ∗ etcdDeleteSpec E γr cid mid o Φ)

theorem etcdDeleteSpecWl_none (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) o Φ :
    etcdDeleteSpec (GF := GF) E γr cid mid o Φ ⊢ etcdDeleteSpecWl E γr none cid mid o Φ := by
  iintro H; unfold etcdDeleteSpecWl; iframe H; ipureintro; exact KVOp.inWO_none _

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of the KV service's `Compact`** (the client's `kv.Compact`, 2026-11-01): a caller
asking a compaction at a revision past `0` (M2's scope) at least the cluster's retention behind
one the KV has reached (`kvRevLbZ`, C3's server stage, 2026-11-02), not
physical (M2's scope), gets a reply message with the
member's header. A compaction is not a state change of the clients' KV (M2's A4): no update. -/
def etcdCompactSpecW (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    CompactReqM → (CompactRespM → IProp GF) → IProp GF :=
  fun (o : CompactReqM) (Φ : CompactRespM → IProp GF) =>
    iprop(⌜1 ≤ sint.Z o.revision ∧ o.physical = false⌝ ∗
      kvRevLbZ γr.kv (sint.Z o.revision + γr.kv.cret) ∗
      ∀ m : CompactRespM, ⌜m.hdr.clusterId = cid ∧ m.hdr.memberId = mid⌝ -∗ Φ m)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]


/-- **`etcdCompactSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec
is `etcdCompactSpecW`, over the models alone, what a service table holds; this is its form at the
message types). -/
def etcdCompactSpec (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    GrpcSpec (GF := GF) pbCompactionRequest pbCompactionResponse :=
  etcdCompactSpecW E γr cid mid

end defs

/-! ## The members -/


/-- **A member as its client sees it**: its client address and what etcd's specs it registers
there are at (`etcd_kv_started`'s): its apply environment, read names, cluster and member ids. -/
structure SrvAt (GF : BundledGFunctors) [GooseExts] where
  addr : GoString
  E : apply.AEnv GF
  γr : ReadNames
  cid : w64
  mid : w64

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The conjunction of the members' specs** (see the section header). -/
def anySpec {Req Rep : ProtoMsg GF} {α : Type _} (ms : List α) (S : α → GrpcSpec Req Rep) :
    GrpcSpec Req Rep :=
  fun m Φ => iprop([∧list] x ∈ ms, S x m Φ)

/-- Each member registering its own spec registers, at every member's address, the conjunction. -/
theorem isGrpcRpcs_anySpec {Req Rep : ProtoMsg GF} {α : Type _} (ms : List α) (addr : α → GoString)
    (name : GoString) (S : α → GrpcSpec Req Rep) :
    ([∗list] x ∈ ms, isGrpcRpc (addr x) name (S x)) ⊢
      isGrpcRpcs (ms.map addr) name (anySpec ms S) := by
  refine .trans ?_ (isGrpcRpcs_of_all (ms.map addr) name (anySpec ms S))
  rw [BigSepL.bigSepL_map]
  refine BigSepL.bigSepL_mono fun {k x} hk => ?_
  have hx : x ∈ ms := List.mem_of_getElem? hk
  exact isGrpcRpc_mono (addr x) name (S x) (anySpec ms S) fun m Φ => by
    unfold anySpec; exact BigAndL.bigAndL_mem (Φ := fun y => S y m Φ) hx

/-- **Proving the conjunction**: each member's conjunct from its persistent facts `C x` and its
share `R x` of the caller's resources (`∧`: the same resources serve every conjunct). -/
theorem anySpec_intro {Req Rep : ProtoMsg GF} {α : Type _} (ms : List α) (S : α → GrpcSpec Req Rep)
    (m : Req.M) (Φ : Rep.M → IProp GF) (C R : α → IProp GF) [∀ x, Persistent (C x)]
    (h : ∀ x, x ∈ ms → C x ∗ R x ⊢ S x m Φ) :
    ([∗list] x ∈ ms, C x) ∗ ([∧list] x ∈ ms, R x) ⊢ anySpec ms S m Φ := by
  unfold anySpec
  refine BigAndL.bigAndL_intro fun k x hk => ?_
  have hx : x ∈ ms := List.mem_of_getElem? hk
  iintro ⟨#HC, HR⟩
  iapply (h x hx)
  isplitl []
  · iapply (BigSepL.bigSepL_mem (Φ := C) hx) $$ HC
  · iapply (BigAndL.bigAndL_mem (Φ := R) hx) $$ HR

/-- **A conjunct per member from shared resources** `R` and each member's persistent facts
`C x` (`∧`: `R` serves every conjunct). -/
theorem bigAndL_of_sep {α : Type _} (ms : List α) (R : IProp GF) (C Φ : α → IProp GF)
    [∀ x, Persistent (C x)] (h : ∀ x, x ∈ ms → R ∗ C x ⊢ Φ x) :
    R ∗ ([∗list] x ∈ ms, C x) ⊢ [∧list] x ∈ ms, Φ x := by
  refine BigAndL.bigAndL_intro fun k x hk => ?_
  have hx : x ∈ ms := List.mem_of_getElem? hk
  iintro ⟨HR, #HC⟩
  iapply (h x hx)
  iframe HR
  iapply (BigSepL.bigSepL_mem (Φ := C) hx) $$ HC

/-- **One server at each of the addresses `addr`** (see the section header). -/
def srvsAt (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    List (SrvAt GF) :=
  addr.map fun a => ⟨a, E, γr, cid, mid⟩

theorem srvsAt_addr (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    (srvsAt addr E γr cid mid).map SrvAt.addr = addr := by
  unfold srvsAt
  induction addr with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons]; rw [ih]

theorem srvsAt_mem {addr : List GoString} {E : apply.AEnv GF} {γr : ReadNames} {cid mid : w64}
    {x : SrvAt GF} (h : x ∈ srvsAt addr E γr cid mid) : ∃ a ∈ addr, x = ⟨a, E, γr, cid, mid⟩ := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  exact ⟨a, ha, rfl⟩

/-- A persistent fact of the server, at each of its members. -/
theorem srvsAt_sep (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64)
    (P : IProp GF) (Φ : SrvAt GF → IProp GF)
    (h : ∀ a, a ∈ addr → P ⊢ Φ ⟨a, E, γr, cid, mid⟩) :
    □ P ⊢ [∗list] x ∈ srvsAt addr E γr cid mid, Φ x := by
  refine BigSepL.bigSepL_intro fun k x hk => ?_
  obtain ⟨a, ha, rfl⟩ := srvsAt_mem (List.mem_of_getElem? hk)
  exact intuitionistically_elim.trans (h a ha)

/-- A persistent update of the server, at each of its members, persistent. -/
theorem srvsAt_box (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64)
    (P : IProp GF) (Φ : SrvAt GF → IProp GF) (h : ∀ a, a ∈ addr → P ⊢ Φ ⟨a, E, γr, cid, mid⟩) :
    □ P ⊢ □ [∧list] x ∈ srvsAt addr E γr cid mid, Φ x := by
  refine intuitionistically_mono (BigAndL.bigAndL_intro fun k x hk => ?_)
  obtain ⟨a, ha, rfl⟩ := srvsAt_mem (List.mem_of_getElem? hk)
  exact h a ha

/-- The registrations of one spec at a list of addresses, at each address. -/
theorem isGrpcRpcs_mem {Req Rep : ProtoMsg GF} :
    ∀ (addrs : List GoString) (name : GoString) (S : GrpcSpec Req Rep) (a : GoString),
      a ∈ addrs → isGrpcRpcs addrs name S ⊢ isGrpcRpc a name S
  | [], _, _, _, h => absurd h List.not_mem_nil
  | [b], name, S, a, h => by
    rw [List.mem_singleton.1 h]
  | b :: c :: rest, name, S, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · unfold isGrpcRpcs; iintro ⟨H, -⟩; iexact H
    · unfold isGrpcRpcs
      iintro ⟨-, H⟩
      iapply (isGrpcRpcs_mem (c :: rest) name S a h) $$ H

/-- The server's registration at its addresses, each member's. -/
theorem srvsAt_rpcs {Req Rep : ProtoMsg GF} (addr : List GoString) (E : apply.AEnv GF)
    (γr : ReadNames) (cid mid : w64) (name : GoString) (S : SrvAt GF → GrpcSpec Req Rep)
    (S0 : GrpcSpec Req Rep) (hS : ∀ a, S ⟨a, E, γr, cid, mid⟩ = S0) :
    □ isGrpcRpcs addr name S0 ⊢
      [∗list] x ∈ srvsAt addr E γr cid mid, isGrpcRpc x.addr name (S x) :=
  srvsAt_sep addr E γr cid mid _ (fun x => isGrpcRpc x.addr name (S x)) fun a ha => by
    rw [hS a]; exact isGrpcRpcs_mem addr name S0 a ha

end defs

section members
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A write through the `*kv` `api` sent at most once** (persistent; D29): no endpoint refuses a
write (`kvWriteNR`: refusal-free members, or the KV methods' entries flagged, `isGrpcRpcsNR`, #92; any
retry bound). -/
def writeOnce (api : Loc) (addrs : List GoString) : IProp GF :=
  kvWriteNR addrs

instance writeOnce_persistent (api : Loc) (addrs : List GoString) :
    Persistent (writeOnce (GF := GF) api addrs) := by
  unfold writeOnce; infer_instance

/-- **`New`'s client `cl` sends a write at most once** (persistent; D29): no endpoint refuses a write
(`kvWriteNR`, #92; any retry bound). -/
def clientWriteOnce (cl : Loc) (addrs : List GoString) : IProp GF :=
  kvWriteNR addrs

instance clientWriteOnce_persistent (cl : Loc) (addrs : List GoString) :
    Persistent (clientWriteOnce (GF := GF) cl addrs) := by
  unfold clientWriteOnce; infer_instance

/-- **A transaction through the `*txn` `tp` sent at most once** (D29): no endpoint refuses a write
(`kvWriteNR`, #92). -/
def txnWriteOnce (tp : Loc) (addrs : List GoString) : IProp GF :=
  kvWriteNR addrs

instance txnWriteOnce_persistent (tp : Loc) (addrs : List GoString) :
    Persistent (txnWriteOnce (GF := GF) tp addrs) := by
  unfold txnWriteOnce; infer_instance

/-- **etcd's KV registrations at a member** (persistent): etcd's `Put`, `Range`, `DeleteRange`,
`Txn` and (the client's `kv.Compact`, 2026-11-01) `Compact` at its address, at its apply
environment, read names and ids (`etcd_kv_started`'s); `Range` in the metadata form with the caller's
error outcome (`etcdRangeSpecE`; k8s 7e-1, 2026-11-10), whose plain view is `kvRegs_range`'s. -/
def kvRegsAt (x : SrvAt GF) : IProp GF :=
  iprop(isGrpcRpcMd x.addr go!"/etcdserverpb.KV/Put" (etcdPutSpecE x.E x.γr x.cid x.mid) ∗
    isGrpcRpcMd x.addr go!"/etcdserverpb.KV/Range" (etcdRangeSpecE x.E x.γr x.cid x.mid) ∗
    isGrpcRpc x.addr go!"/etcdserverpb.KV/DeleteRange"
      (etcdDeleteSpec x.E x.γr x.cid x.mid) ∗
    isGrpcRpcMd x.addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecE x.E x.γr x.γr x.cid x.mid) ∗
    isGrpcRpc x.addr go!"/etcdserverpb.KV/Compact" (etcdCompactSpec x.E x.γr x.cid x.mid))

instance kvRegsAt_persistent (x : SrvAt GF) : Persistent (kvRegsAt x) := by
  unfold kvRegsAt; infer_instance

/-- **`kvRegsAt` within the cluster's workload `wl`** (persistent; FIT (A) step 2, #81): `Put`, `DeleteRange`
(#81 7457510385) and `Txn` registered at their specs within `wl` (`etcdPutSpecEWl`, `etcdDeleteSpecWl`,
`etcdTxnSpecEWl`, `Put`'s and `Txn`'s with the error outcome: what a server whose handlers run at `wl`
registers); the other methods as in `kvRegsAt`, which is the form at `none` (`kvRegsAtW_none`). -/
def kvRegsAtW (wl : Option KVWl) (x : SrvAt GF) : IProp GF :=
  iprop(isGrpcRpcMd x.addr go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl x.E x.γr wl x.cid x.mid) ∗
    isGrpcRpcMd x.addr go!"/etcdserverpb.KV/Range" (etcdRangeSpecE x.E x.γr x.cid x.mid) ∗
    isGrpcRpc x.addr go!"/etcdserverpb.KV/DeleteRange"
      (etcdDeleteSpecWl x.E x.γr wl x.cid x.mid) ∗
    isGrpcRpcMd x.addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl x.E x.γr x.γr wl x.cid x.mid) ∗
    isGrpcRpc x.addr go!"/etcdserverpb.KV/Compact" (etcdCompactSpec x.E x.γr x.cid x.mid))

instance kvRegsAtW_persistent (wl : Option KVWl) (x : SrvAt GF) : Persistent (kvRegsAtW wl x) := by
  unfold kvRegsAtW; infer_instance

/-- The registrations at `none` are `kvRegsAt`'s. -/
theorem kvRegsAtW_none (x : SrvAt GF) : kvRegsAtW none x ⊢ kvRegsAt x := by
  iintro #H
  iunfold kvRegsAtW at H
  icases H with ⟨#H1, #H2, #H3, #H4, #H5⟩
  unfold kvRegsAt
  iframe #
  isplitl []
  · iapply (isGrpcRpcMd_mono_upd _ _ _ _ (etcdPutSpecEWl_none x.E x.γr x.cid x.mid)) $$ H1
  isplitl []
  · iapply (isGrpcRpc_mono _ _ _ _ (etcdDeleteSpecWl_none x.E x.γr x.cid x.mid)) $$ H3
  iapply (isGrpcRpcMd_mono_upd _ _ _ _ (etcdTxnSpecEWl_none x.E x.γr x.γr x.cid x.mid)) $$ H4

/-- **The members' unrestricted registrations are ones within any `wl`**. -/
theorem kvRegsAt_W (wl : Option KVWl) (x : SrvAt GF) : kvRegsAt x ⊢ kvRegsAtW wl x := by
  iintro #H
  iunfold kvRegsAt at H
  icases H with ⟨#H1, #H2, #H3, #H4, #H5⟩
  unfold kvRegsAtW
  iframe #
  isplitl []
  · iapply (isGrpcRpcMd_mono_upd _ _ _ _ (etcdPutSpecEWl_E x.E x.γr wl x.cid x.mid)) $$ H1
  isplitl []
  · iapply (isGrpcRpc_mono _ _ _ _ (fun o Φ => by unfold etcdDeleteSpecWl; iintro ⟨-, H⟩; iexact H)) $$ H3
  iapply (isGrpcRpcMd_mono_upd _ _ _ _ (etcdTxnSpecEWl_E x.E x.γr x.γr wl x.cid x.mid)) $$ H4

/-! ## A `*kv` of the members: the client's side of etcd's KV service (D44, 2026-10-25)

**`isKV api ms`** (persistent) is what the client's KV calls take: its `*kv` over a connection to
the members' endpoints (`kvObjAt`) and, at each member, etcd's four KV specs registered at its
address (`kvRegsAt`: `etcd_kv_started`'s). The specs of `kv.Put`, `kv.Get`, `kv.Delete`, `kv.Do`
(and `txn.Commit`, with `kvRegs`) are stated with etcd's specs, not with a spec the caller picks:
a call through a client of `ms` passes the conjunction of the members' specs (`kvPutSpec`, ...:
`anySpec`), whose conjuncts the caller proves from its side in the members' terms (`floorsAt`,
`knownAt`, `putUpd`, `rangeUpd`, `delUpd`, `txnUpd`; `putSpec_of`, ...), and the reply is some
member's (`putAns`, `rangeAns`, `delAns`, `txnAns`). The server proves the same four specs
(`etcd_kv_served`). -/

/-- **etcd's KV registrations at the members `ms`** (persistent). -/
def kvRegs (ms : List (SrvAt GF)) : IProp GF :=
  iprop([∗list] x ∈ ms, kvRegsAt x)

instance kvRegs_persistent (ms : List (SrvAt GF)) : Persistent (kvRegs ms) := by
  unfold kvRegs; infer_instance

/-- **A `*kv` of the members `ms`** (persistent; see the section header). -/
def isKV (api : Loc) (ms : List (SrvAt GF)) : IProp GF :=
  iprop(kvObjAt api (ms.map SrvAt.addr) ∗ kvRegs ms)

instance isKV_persistent (api : Loc) (ms : List (SrvAt GF)) : Persistent (isKV api ms) := by
  unfold isKV; infer_instance

/-- The registrations of `Put` at the members. -/
theorem kvRegs_put (ms : List (SrvAt GF)) :
    ([∗list] x ∈ ms, kvRegsAt x) ⊢ [∗list] x ∈ ms,
      isGrpcRpc x.addr go!"/etcdserverpb.KV/Put" (etcdPutSpec x.E x.γr x.cid x.mid) :=
  BigSepL.bigSepL_mono fun {_ x} _ => by
    iintro #H; iunfold kvRegsAt at H; icases H with ⟨#H1, -, -, -, -⟩
    iapply (isGrpcRpc_md _ _ _).2
    iapply (isGrpcRpcMd_mono_upd _ _ _ _ (etcdPutSpec_E x.E x.γr x.cid x.mid)) $$ H1

/-- The registrations of `Put` at the members, with the caller's error outcome. -/
theorem kvRegs_putE (ms : List (SrvAt GF)) :
    ([∗list] x ∈ ms, kvRegsAt x) ⊢ [∗list] x ∈ ms,
      isGrpcRpcMd x.addr go!"/etcdserverpb.KV/Put" (etcdPutSpecE x.E x.γr x.cid x.mid) :=
  BigSepL.bigSepL_mono fun _ => by
    iintro #H; iunfold kvRegsAt at H; icases H with ⟨#H1, -, -, -, -⟩; iexact H1

/-- The registrations of `Range` at the members. -/
theorem kvRegs_range (ms : List (SrvAt GF)) :
    ([∗list] x ∈ ms, kvRegsAt x) ⊢ [∗list] x ∈ ms,
      isGrpcRpc x.addr go!"/etcdserverpb.KV/Range" (etcdRangeSpec x.E x.γr x.cid x.mid) :=
  BigSepL.bigSepL_mono fun {_ x} _ => by
    iintro #H; iunfold kvRegsAt at H; icases H with ⟨-, #H1, -, -, -⟩
    iapply (isGrpcRpc_md _ _ _).2
    iapply (isGrpcRpcMd_mono_upd _ _ _ _ (etcdRangeSpec_E x.E x.γr x.cid x.mid)) $$ H1

/-- The registrations of `Range` at the members, with the caller's error outcome. -/
theorem kvRegs_rangeE (ms : List (SrvAt GF)) :
    ([∗list] x ∈ ms, kvRegsAt x) ⊢ [∗list] x ∈ ms,
      isGrpcRpcMd x.addr go!"/etcdserverpb.KV/Range" (etcdRangeSpecE x.E x.γr x.cid x.mid) :=
  BigSepL.bigSepL_mono fun _ => by
    iintro #H; iunfold kvRegsAt at H; icases H with ⟨-, #H1, -, -, -⟩; iexact H1

/-- The registrations of `DeleteRange` at the members. -/
theorem kvRegs_del (ms : List (SrvAt GF)) :
    ([∗list] x ∈ ms, kvRegsAt x) ⊢ [∗list] x ∈ ms,
      isGrpcRpc x.addr go!"/etcdserverpb.KV/DeleteRange"
        (etcdDeleteSpec x.E x.γr x.cid x.mid) :=
  BigSepL.bigSepL_mono fun _ => by
    iintro #H; iunfold kvRegsAt at H; icases H with ⟨-, -, #H1, -, -⟩; iexact H1

/-- The registrations of `Txn` at the members. -/
theorem kvRegs_txn (ms : List (SrvAt GF)) :
    ([∗list] x ∈ ms, kvRegsAt x) ⊢ [∗list] x ∈ ms,
      isGrpcRpc x.addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpec x.E x.γr x.γr x.cid x.mid) :=
  BigSepL.bigSepL_mono fun {_ x} _ => by
    iintro #H; iunfold kvRegsAt at H; icases H with ⟨-, -, -, #H1, -⟩
    iapply (isGrpcRpc_md _ _ _).2
    iapply (isGrpcRpcMd_mono_upd _ _ _ _ (etcdTxnSpec_E x.E x.γr x.γr x.cid x.mid)) $$ H1

/-- The registrations of `Txn` at the members, with the caller's error outcome. -/
theorem kvRegs_txnE (ms : List (SrvAt GF)) :
    ([∗list] x ∈ ms, kvRegsAt x) ⊢ [∗list] x ∈ ms,
      isGrpcRpcMd x.addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecE x.E x.γr x.γr x.cid x.mid) :=
  BigSepL.bigSepL_mono fun _ => by
    iintro #H; iunfold kvRegsAt at H; icases H with ⟨-, -, -, #H1, -⟩; iexact H1

/-- The registrations of `Compact` at the members. -/
theorem kvRegs_compact (ms : List (SrvAt GF)) :
    ([∗list] x ∈ ms, kvRegsAt x) ⊢ [∗list] x ∈ ms,
      isGrpcRpc x.addr go!"/etcdserverpb.KV/Compact" (etcdCompactSpec x.E x.γr x.cid x.mid) :=
  BigSepL.bigSepL_mono fun _ => by
    iintro #H; iunfold kvRegsAt at H; icases H with ⟨-, -, -, -, #H1⟩; iexact H1

/-- One member's registrations are its server's at its one address. -/
theorem kvRegs_one (a : GoString) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    kvRegsAt (⟨a, E, γr, cid, mid⟩ : SrvAt GF) ⊢ kvRegs (srvsAt [a] E γr cid mid) := by
  unfold kvRegs srvsAt
  exact (BigSepL.bigSepL_singleton (PROP := IProp GF) (Φ := fun _ x => kvRegsAt x)).2

/-- **`kvRegs` within the cluster's workload `wl`** (persistent; FIT (A) step 2, #81): `kvRegsAtW` at each
member. -/
def kvRegsW (wl : Option KVWl) (ms : List (SrvAt GF)) : IProp GF :=
  iprop([∗list] x ∈ ms, kvRegsAtW wl x)

instance kvRegsW_persistent (wl : Option KVWl) (ms : List (SrvAt GF)) : Persistent (kvRegsW wl ms) := by
  unfold kvRegsW; infer_instance

theorem kvRegsW_one (wl : Option KVWl) (a : GoString) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) :
    kvRegsAtW wl (⟨a, E, γr, cid, mid⟩ : SrvAt GF) ⊢ kvRegsW wl (srvsAt [a] E γr cid mid) := by
  unfold kvRegsW srvsAt
  exact (BigSepL.bigSepL_singleton (PROP := IProp GF) (Φ := fun _ x => kvRegsAtW wl x)).2

/-- At `none`, `kvRegsW` is `kvRegs`. -/
theorem kvRegsW_none (ms : List (SrvAt GF)) : kvRegsW none ms ⊢ kvRegs ms := by
  unfold kvRegsW kvRegs
  iintro #H
  iapply BigSepL.bigSepL_mono ?_ $$ H
  intro _ x _
  exact kvRegsAtW_none x

/-- **etcd's `Put` at a connection to the members `ms`**: the members' specs' conjunction. -/
def kvPutSpec (ms : List (SrvAt GF)) : GrpcSpec (GF := GF) pbPutRequest pbPutResponse :=
  anySpec ms fun x => etcdPutSpec x.E x.γr x.cid x.mid

/-- **etcd's `Range` at a connection to the members `ms`**. -/
def kvRangeSpec (ms : List (SrvAt GF)) : GrpcSpec (GF := GF) pbRangeRequest pbRangeResponse :=
  anySpec ms fun x => etcdRangeSpec x.E x.γr x.cid x.mid

/-- **etcd's `DeleteRange` at a connection to the members `ms`**. -/
def kvDeleteSpec (ms : List (SrvAt GF)) :
    GrpcSpec (GF := GF) pbDeleteRangeRequest pbDeleteRangeResponse :=
  anySpec ms fun x => etcdDeleteSpec x.E x.γr x.cid x.mid

/-- **etcd's `Txn` at a connection to the members `ms`**. -/
def kvTxnSpec (ms : List (SrvAt GF)) : GrpcSpec (GF := GF) pbTxnRequest pbTxnResponse :=
  anySpec ms fun x => etcdTxnSpec x.E x.γr x.γr x.cid x.mid

/-- **etcd's `Compact` at a connection to the members `ms`**. -/
def kvCompactSpec (ms : List (SrvAt GF)) :
    GrpcSpec (GF := GF) pbCompactionRequest pbCompactionResponse :=
  anySpec ms fun x => etcdCompactSpec x.E x.γr x.cid x.mid

/-- The members' registrations of `Compact` register the conjunction at their addresses. -/
theorem kvRegs_rpcCompact (ms : List (SrvAt GF)) :
    kvRegs ms ⊢
      isGrpcRpcs (ms.map SrvAt.addr) go!"/etcdserverpb.KV/Compact" (kvCompactSpec ms) :=
  (kvRegs_compact ms).trans (isGrpcRpcs_anySpec ms SrvAt.addr _ _)

/-- The members' registrations of `Put` register the conjunction at their addresses. -/
theorem kvRegs_rpcPut (ms : List (SrvAt GF)) :
    kvRegs ms ⊢ isGrpcRpcs (ms.map SrvAt.addr) go!"/etcdserverpb.KV/Put" (kvPutSpec ms) :=
  (kvRegs_put ms).trans (isGrpcRpcs_anySpec ms SrvAt.addr _ _)

/-- The members' registrations of `Range` register the conjunction at their addresses. -/
theorem kvRegs_rpcRange (ms : List (SrvAt GF)) :
    kvRegs ms ⊢ isGrpcRpcs (ms.map SrvAt.addr) go!"/etcdserverpb.KV/Range" (kvRangeSpec ms) :=
  (kvRegs_range ms).trans (isGrpcRpcs_anySpec ms SrvAt.addr _ _)

/-- The members' registrations of `DeleteRange` register the conjunction at their addresses. -/
theorem kvRegs_rpcDelete (ms : List (SrvAt GF)) :
    kvRegs ms ⊢
      isGrpcRpcs (ms.map SrvAt.addr) go!"/etcdserverpb.KV/DeleteRange" (kvDeleteSpec ms) :=
  (kvRegs_del ms).trans (isGrpcRpcs_anySpec ms SrvAt.addr _ _)

/-- The members' registrations of `Txn` register the conjunction at their addresses. -/
theorem kvRegs_rpcTxn (ms : List (SrvAt GF)) :
    kvRegs ms ⊢ isGrpcRpcs (ms.map SrvAt.addr) go!"/etcdserverpb.KV/Txn" (kvTxnSpec ms) :=
  (kvRegs_txn ms).trans (isGrpcRpcs_anySpec ms SrvAt.addr _ _)

/-- **etcd's `Txn` at a connection to the members `ms`, within the workload `wl`** (FIT (A) step 2, #81):
the members' bounded specs' conjunction. -/
def kvTxnSpecWl (ms : List (SrvAt GF)) (wl : Option KVWl) : GrpcSpec (GF := GF) pbTxnRequest pbTxnResponse :=
  anySpec ms fun x => etcdTxnSpecWl x.E x.γr x.γr wl x.cid x.mid

/-- The members' registrations within `wl` register `Txn` at the bounded conjunction. -/
theorem kvRegsW_rpcTxn (wl : Option KVWl) (ms : List (SrvAt GF)) :
    kvRegsW wl ms ⊢ isGrpcRpcs (ms.map SrvAt.addr) go!"/etcdserverpb.KV/Txn" (kvTxnSpecWl ms wl) := by
  refine .trans ?_ (isGrpcRpcs_anySpec ms SrvAt.addr _ _)
  unfold kvRegsW
  exact BigSepL.bigSepL_mono fun _ => by
    iintro #H; iunfold kvRegsAtW at H; icases H with ⟨-, -, -, #H1, -⟩
    iapply (isGrpcRpc_md _ _ _).2
    iapply (isGrpcRpcMd_mono_upd _ _ _ _ (etcdTxnSpecWl_EWl _ _ _ _ _ _)) $$ H1

/-- **The caller's floor at the members** (persistent): each member's certificate of the log
`F` (`[]` is free, `monoListLbOwn_nil`). -/
def floorsAt (ms : List (SrvAt GF)) (F : mvcc.Log) : IProp GF :=
  iprop([∗list] x ∈ ms, srvApi.kvLogLb x.E.γs F)

instance floorsAt_persistent (ms : List (SrvAt GF)) (F : mvcc.Log) :
    Persistent (floorsAt ms F) := by
  unfold floorsAt; infer_instance

/-- **What a reader knows of the members** (persistent): at each, the committed index at least
`c` (`0` is free) and the certificate of the floor `F`. -/
def knownAt (ms : List (SrvAt GF)) (c : w64) (F : mvcc.Log) : IProp GF :=
  iprop([∗list] x ∈ ms, committedAtLeast x.γr c ∗ srvApi.kvLogLb x.E.γs F)

instance knownAt_persistent (ms : List (SrvAt GF)) (c : w64) (F : mvcc.Log) :
    Persistent (knownAt ms c F) := by
  unfold knownAt; infer_instance

/-- **A put's update at the members**: the caller's update of the put `o` over the whole state at
each member's names (`[∧ list]`: only the member the attempt reaches fires its own). -/
def putUpd (ms : List (SrvAt GF)) (o : OpFull) (Q : KVState → IProp GF) : IProp GF :=
  iprop([∧list] x ∈ ms, kvOpAu1 x.γr.kv (.put o) Q)

/-- **A delete's update at the members** (as `putUpd`). -/
def delUpd (ms : List (SrvAt GF)) (o : OpFull) (Q : KVState → IProp GF) : IProp GF :=
  iprop([∧list] x ∈ ms, kvOpAu1 x.γr.kv (.deleteRange o) Q)

/-- **A range's update at the members**: none (`Q` trivial) or, linearizable, a read update at
each member's names (persistent in a call's precondition: a read may be answered by any member,
and again). -/
def rangeUpd (ms : List (SrvAt GF)) (o : OpFull) (Q : KVState → IProp GF) : IProp GF :=
  iprop([∧list] x ∈ ms, ⌜Q = fun _ => iprop(True)⌝ ∨
    (⌜o.base.serializable = false⌝ ∗ kvReadAu x.γr.kv Q))

/-- **A transaction's update at a member**, at its write names `γw` and read names `γr`: none
(read-only), a read update (read-only, linearizable) or a write's update (writing). -/
def txnUpdAt (γw γr : ReadNames) (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
    (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu γr.kv Q) ∨
    (⌜txn.txnReadonly t = false ∧ txn.txnPlainK t⌝ ∗ kvOpAu1 γw.kv (.txn t) Q))

/-- **A transaction's update at the members** (`txnUpdAt` at each member's names). -/
def txnUpd (ms : List (SrvAt GF)) (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop([∧list] x ∈ ms, txnUpdAt x.γr x.γr t Q)

/-- **A put's answer**: some member's `putReplied`. -/
def putAns (ms : List (SrvAt GF)) (F : mvcc.Log) (o : OpFull) (Q : KVState → IProp GF)
    (m : PutRespM) : IProp GF :=
  iprop(∃ x : SrvAt GF, ⌜x ∈ ms⌝ ∗ putReplied x.E x.γr F o Q x.cid x.mid m ∗
    kvRevLb x.γr.kv m.hdr.revision)

/-- **A range's answer**: some member's `rangeReplyOk`. -/
def rangeAns (ms : List (SrvAt GF)) (c : w64) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (m : RangeRespM) : IProp GF :=
  iprop(∃ x : SrvAt GF, ⌜x ∈ ms⌝ ∗ rangeReplyOk x.E x.γr c F o x.cid x.mid Q m)

instance rangeAns_persistent (ms : List (SrvAt GF)) (c : w64) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (m : RangeRespM) : Persistent (rangeAns ms c F o Q m) := by
  unfold rangeAns; infer_instance

/-- **A delete's answer**: some member's `deleteReplied`. -/
def delAns (ms : List (SrvAt GF)) (F : mvcc.Log) (o : OpFull) (Q : KVState → IProp GF)
    (m : DelRespM) : IProp GF :=
  iprop(∃ x : SrvAt GF, ⌜x ∈ ms⌝ ∗ deleteReplied x.E x.γr F o Q x.cid x.mid m)

/-- **A transaction's answer**: some member's `txnReplied`. -/
def txnAns (ms : List (SrvAt GF)) (c : w64) (F : mvcc.Log) (t : TxnModel)
    (Q : KVState → IProp GF) (m : TxnRespM) : IProp GF :=
  iprop(∃ x : SrvAt GF, ⌜x ∈ ms⌝ ∗ txnReplied x.E x.γr x.γr c F t Q x.cid x.mid m ∗
    txnRevLb x.γr.kv t m)

/-- **A put's request meets the members' spec**, with the answer `putAns`: a put with no lease,
from the floor and the update at the members. -/
theorem putSpec_of (ms : List (SrvAt GF)) (F : mvcc.Log) (o : OpFull) (Q : KVState → IProp GF)
    (hl : o.leaseID = W64 0) :
    floorsAt ms F ∗ putUpd ms o Q ⊢ kvPutSpec ms o (putAns ms F o Q) := by
  unfold floorsAt putUpd kvPutSpec
  exact anySpec_intro _ _ _ _ (fun x : SrvAt GF => srvApi.kvLogLb x.E.γs F)
    (fun x : SrvAt GF => kvOpAu1 x.γr.kv (.put o) Q) (fun x hx => by
      iintro ⟨#HFx, Haux⟩
      unfold etcdPutSpec etcdPutSpecW
      iexists F
      iframe HFx
      iexists Q
      isplitr
      · ipureintro; exact hl
      iframe Haux
      iintro %m Hm #Hr
      unfold putAns
      iexists x
      iframe Hm Hr
      ipureintro; exact hx)

/-- **A range's request meets the members' spec**, with the answer `rangeAns`. -/
theorem rangeSpec_of (ms : List (SrvAt GF)) (c : w64) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) :
    knownAt ms c F ∗ rangeUpd ms o Q ⊢ kvRangeSpec ms o (rangeAns ms c F o Q) := by
  unfold knownAt rangeUpd kvRangeSpec
  exact anySpec_intro _ _ _ _
    (fun x : SrvAt GF => iprop(committedAtLeast x.γr c ∗ srvApi.kvLogLb x.E.γs F))
    (fun x : SrvAt GF => iprop(⌜Q = fun _ => iprop(True)⌝ ∨
      (⌜o.base.serializable = false⌝ ∗ kvReadAu x.γr.kv Q)))
    (fun x hx => by
      iintro ⟨⟨#Hcx, #HFx⟩, Hdqx⟩
      unfold etcdRangeSpec etcdRangeSpecW
      iexists c, F, Q
      iframe Hcx HFx Hdqx
      iintro %m Hm
      unfold rangeAns
      iexists x
      iframe Hm
      ipureintro; exact hx)

/-! ### `Range` with the caller's error outcome (k8s 7e-1, 2026-11-10)

The members' `Range` registrations in the metadata form (`kvRegs_rangeE`, `etcdRangeSpecE`): a read's
failure with mvcc's future-revision or compacted error tells its caller the read's facts at the
error at some member (`rangeErrReply`), for a request the server's check accepts
(`v3rpc.rangeCheck`). -/

/-- **The conjunction of the members' metadata-indexed specs** (`anySpec`'s). -/
def anySpecMd {Req Rep : ProtoMsg GF} {α : Type _} (ms : List α) (S : α → GrpcSpecMd Req Rep) :
    GrpcSpecMd Req Rep :=
  fun md m Φ Ψe => iprop([∧list] x ∈ ms, S x md m Φ Ψe)

/-- Each member registering its own metadata-indexed spec registers, at every member's address,
the conjunction (`isGrpcRpcs_anySpec`'s). -/
theorem isGrpcRpcsMd_anySpecMd {Req Rep : ProtoMsg GF} {α : Type _} (ms : List α)
    (addr : α → GoString) (name : GoString) (S : α → GrpcSpecMd Req Rep) :
    ([∗list] x ∈ ms, isGrpcRpcMd (addr x) name (S x)) ⊢
      isGrpcRpcsMd (ms.map addr) name (anySpecMd ms S) := by
  have hall : ∀ (xs : List GoString), ([∗list] a ∈ xs, isGrpcRpcMd a name (anySpecMd ms S)) ⊢
      isGrpcRpcsMd xs name (anySpecMd ms S) := by
    intro xs
    induction xs with
    | nil => iintro -; unfold isGrpcRpcsMd; itrivial
    | cons a rest ih =>
      cases rest with
      | nil =>
        unfold isGrpcRpcsMd
        iintro H
        iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)
          (Φ := fun _ a => isGrpcRpcMd a name (anySpecMd ms S))).1 $$ H
      | cons b bs =>
        unfold isGrpcRpcsMd
        iintro H
        ihave ⟨H1, H2⟩ := BigSepL.bigSepL_cons.1 $$ H
        iframe H1
        iapply ih $$ H2
  refine .trans ?_ (hall (ms.map addr))
  rw [BigSepL.bigSepL_map]
  refine BigSepL.bigSepL_mono fun {k x} hk => ?_
  have hx : x ∈ ms := List.mem_of_getElem? hk
  exact isGrpcRpcMd_mono (addr x) name (S x) (anySpecMd ms S) fun md m Φ Ψe => by
    unfold anySpecMd; exact BigAndL.bigAndL_mem (Φ := fun y => S y md m Φ Ψe) hx

/-- **etcd's `Range` with the error outcome at a connection to the members `ms`**. -/
def kvRangeSpecE (ms : List (SrvAt GF)) : GrpcSpecMd (GF := GF) pbRangeRequest pbRangeResponse :=
  anySpecMd ms fun x => etcdRangeSpecE x.E x.γr x.cid x.mid

/-- The members' registrations of `Range`, with the error outcome, register the conjunction. -/
theorem kvRegs_rpcRangeE (ms : List (SrvAt GF)) :
    kvRegs ms ⊢ isGrpcRpcsMd (ms.map SrvAt.addr) go!"/etcdserverpb.KV/Range" (kvRangeSpecE ms) :=
  (kvRegs_rangeE ms).trans (isGrpcRpcsMd_anySpecMd ms SrvAt.addr _ _)

/-- **A range's error outcome at the description `d`** (persistent): for a request the server's
check accepts, mvcc's future-revision description tells the read's facts at the error at some
member (`rangeErrReply` with `rangeFutureAt`), the compacted description likewise
(`rangeCompactedAt`). -/
def rangeErrΨ (ms : List (SrvAt GF)) (c : w64) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (d : GoString) : IProp GF :=
  iprop(⌜v3rpc.rangeCheck o = none⌝ →
    ((⌜d = go_etcd_io.etcd.cache.v3.futureRevDesc⌝ →
        ∃ x : SrvAt GF, ⌜x ∈ ms⌝ ∗ rangeErrReply x.E x.γr c F o Q (rangeFutureAt o)) ∧
      (⌜d = go_etcd_io.etcd.cache.v3.compactedDesc⌝ →
        ∃ x : SrvAt GF, ⌜x ∈ ms⌝ ∗ rangeErrReply x.E x.γr c F o Q (rangeCompactedAt o))))

instance rangeErrΨ_persistent (ms : List (SrvAt GF)) (c : w64) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (d : GoString) : Persistent (rangeErrΨ ms c F o Q d) := by
  unfold rangeErrΨ; infer_instance

/-- **What a failed range tells its caller** (persistent; k8s 7e-1, the Draft's §2.3): an error on
a client whose endpoints refuse no range (`noRefusalFor`: the
`Range` entries flagged, `isGrpcRpcsNR`, #92) has the error outcome at its description
(`rangeErrΨ`), or (incomingof Part B, approved by the user 2026-11-17 via etcd-grove-03) is the
context's error, which `ContextError` returns as it is (of a context error's shape, `ctxErrShape`: no
`EtcdError` and no `Is` method, so `errors.Is` against an `EtcdError` is false of it). -/
def rangeErrOut (ms : List (SrvAt GF)) (c : w64) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ → noRefusalFor go!"/etcdserverpb.KV/Range" (ms.map SrvAt.addr) -∗
    ((∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗ rangeErrΨ ms c F o Q d) ∨
      ⌜∃ e : GoInterfaceOk, err = GoInterface.ok e ∧ go_etcd_io.etcd.cache.v3.ctxErrShape e⌝))

/-- The interceptor's outcome at `rangeErrΨ`, on members refusing no range (`noRefusalFor`), is
`rangeErrΨ` at the error's description (a description that is no handler's is neither of `rangeErrΨ`'s). -/
theorem rangeErrΨ_of_ifc (ms : List (SrvAt GF)) (c : w64) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (err : GoInterface) :
    noRefusalFor go!"/etcdserverpb.KV/Range" (ms.map SrvAt.addr) ⊢
    ifcErrOut go!"/etcdserverpb.KV/Range" (ms.map SrvAt.addr) (rangeErrΨ ms c F o Q) err -∗
      ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗ rangeErrΨ ms c F o Q d := by
  unfold ifcErrOut
  iintro #Hnr ⟨%d, #Hd, H⟩
  iexists d
  iframe Hd
  by_cases hm : d ∈ handlerDescs
  · iapply H
    · ipureintro; exact kvMethod_range
    · iexact Hnr
    · ipureintro; exact hm
  · unfold rangeErrΨ
    iintro %_
    isplit
    · iintro %hd; exfalso; apply hm; rw [hd]; simp [handlerDescs]
    · iintro %hd; exfalso; apply hm; rw [hd]; simp [handlerDescs]

/-- **A range's request meets the members' spec with the error outcome** (`rangeSpec_of`'s), with
the answer `rangeAns` and the outcome `rangeErrΨ`. -/
theorem rangeSpecE_of (ms : List (SrvAt GF)) (c : w64) (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (md : GrpcMd) :
    knownAt ms c F ∗ rangeUpd ms o Q ⊢
      kvRangeSpecE ms md o (rangeAns ms c F o Q) (rangeErrΨ ms c F o Q) := by
  have hfc : go_etcd_io.etcd.cache.v3.futureRevDesc ≠ go_etcd_io.etcd.cache.v3.compactedDesc := by
    unfold go_etcd_io.etcd.cache.v3.futureRevDesc go_etcd_io.etcd.cache.v3.compactedDesc; decide
  unfold knownAt rangeUpd kvRangeSpecE anySpecMd
  refine BigAndL.bigAndL_intro fun k x hk => ?_
  have hx : x ∈ ms := List.mem_of_getElem? hk
  iintro ⟨#HC, HR⟩
  ihave #Hcx := (BigSepL.bigSepL_mem
    (Φ := fun x : SrvAt GF => iprop(committedAtLeast x.γr c ∗ srvApi.kvLogLb x.E.γs F)) hx) $$ HC
  icases Hcx with ⟨#Hc, #HF⟩
  ihave Hdq := (BigAndL.bigAndL_mem (Φ := fun x : SrvAt GF => iprop(⌜Q = fun _ => iprop(True)⌝ ∨
    (⌜o.base.serializable = false⌝ ∗ kvReadAu x.γr.kv Q))) hx) $$ HR
  unfold etcdRangeSpecE etcdRangeSpecEW
  iexists c, F, Q
  iframe Hc HF Hdq
  isplitr
  · iintro %hck !> %d
    unfold rangeErrΨ
    iintro %h0
    exact absurd h0 hck
  isplitr
  · iintro !> %d %h1 %h2 -
    unfold rangeErrΨ
    iintro -
    isplit
    · iintro %hd; exact absurd hd h1
    · iintro %hd; exact absurd hd h2
  isplitr
  · isplit
    · iintro #He
      unfold rangeErrΨ
      iintro %_
      isplit
      · iintro %_; iexists x; iframe He; ipureintro; exact hx
      · iintro %hd; exact absurd hd hfc
    · iintro #He
      unfold rangeErrΨ
      iintro %_
      isplit
      · iintro %hd; exact absurd hd.symm hfc
      · iintro %_; iexists x; iframe He; ipureintro; exact hx
  iintro %m Hm
  unfold rangeAns
  iexists x
  iframe Hm
  ipureintro; exact hx

/-- **A delete's request meets the members' spec**, with the answer `delAns`. -/
theorem deleteSpec_of (ms : List (SrvAt GF)) (F : mvcc.Log) (o : OpFull) (Q : KVState → IProp GF) :
    floorsAt ms F ∗ delUpd ms o Q ⊢ kvDeleteSpec ms o (delAns ms F o Q) := by
  unfold floorsAt delUpd kvDeleteSpec
  exact anySpec_intro _ _ _ _ (fun x : SrvAt GF => srvApi.kvLogLb x.E.γs F)
    (fun x : SrvAt GF => kvOpAu1 x.γr.kv (.deleteRange o) Q) (fun x hx => by
      iintro ⟨#HFx, Haux⟩
      unfold etcdDeleteSpec etcdDeleteSpecW
      iexists F
      iframe HFx
      iexists Q
      iframe Haux
      iintro %m Hm
      unfold delAns
      iexists x
      iframe Hm
      ipureintro; exact hx)

/-- **A transaction's request meets the members' spec**, with the answer `txnAns`: a
transaction of the nested shape (`txnNestOk`), if read-only within the txn package's model (until
2026-12-06 of plain operations: `notes/txn-nested.md`, Q2 lifted). -/
theorem txnSpec_of (ms : List (SrvAt GF)) (c : w64) (F : mvcc.Log) (t : TxnModel)
    (Q : KVState → IProp GF) (hn : txnNestOk t) (hin : txn.txnReadonly t = true → txnModelIn t) :
    knownAt ms c F ∗ txnUpd ms t Q ⊢ kvTxnSpec ms t (txnAns ms c F t Q) := by
  unfold knownAt txnUpd kvTxnSpec
  exact anySpec_intro _ _ _ _
    (fun x : SrvAt GF => iprop(committedAtLeast x.γr c ∗ srvApi.kvLogLb x.E.γs F))
    (fun x : SrvAt GF => txnUpdAt x.γr x.γr t Q)
    (fun x hx => by
      iintro ⟨⟨#Hcx, #HFx⟩, Hu⟩
      unfold etcdTxnSpec etcdTxnSpecW
      isplitl []
      · ipureintro; exact hin
      iexists Q
      iunfold txnUpdAt at Hu
      isplitl [Hu]
      · icases Hu with (%H | ⟨%H, #Ha⟩ | ⟨%H, Ha⟩)
        · ileft; ipureintro; exact H
        · iright; ileft; isplitr
          · ipureintro; exact H
          iexact Ha
        · iright; iright; isplitr
          · ipureintro; exact ⟨H.1, Or.inl H.2, hn⟩
          iexact Ha
      iexists c, F
      iframe Hcx HFx
      iintro %m Hm #Hrv
      unfold txnAns
      iexists x
      iframe Hm Hrv
      ipureintro; exact hx)

/-- `txnSpec_of` within the workload `wl`: a writing transaction's writes within it. -/
theorem txnSpecW_of (ms : List (SrvAt GF)) (wl : Option KVWl) (c : w64) (F : mvcc.Log) (t : TxnModel)
    (Q : KVState → IProp GF) (hn : txnNestOk t) (hin : txn.txnReadonly t = true → txnModelIn t)
    (hw : txn.txnReadonly t = false → KVOp.inWO wl (.txn t)) :
    knownAt ms c F ∗ txnUpd ms t Q ⊢ kvTxnSpecWl ms wl t (txnAns ms c F t Q) := by
  refine (txnSpec_of ms c F t Q hn hin).trans ?_
  unfold kvTxnSpec kvTxnSpecWl anySpec
  refine BigAndL.bigAndL_mono fun _ x _ => ?_
  show etcdTxnSpec x.E x.γr x.γr x.cid x.mid t _ ⊢ etcdTxnSpecWl x.E x.γr x.γr wl x.cid x.mid t _
  unfold etcdTxnSpecWl
  iintro H
  isplitl []
  · ipureintro; exact hw
  iexact H

/-! ### One server over its endpoints (`srvsAt`)

The single-server results' case (`client_*_end_to_end`, `ServerKV*.lean`): every address of `addr`
one member, at one environment, read names and ids. -/

theorem isKV_srvsAt (api : Loc) (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (cid mid : w64) :
    kvObjAt api addr ∗ kvRegs (srvsAt addr E γr cid mid) ⊢ isKV api (srvsAt addr E γr cid mid) := by
  unfold isKV; rw [srvsAt_addr]

theorem floorsAt_srvsAt (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (cid mid : w64) (F : mvcc.Log) :
    srvApi.kvLogLb E.γs F ⊢ floorsAt (srvsAt addr E γr cid mid) F := by
  iintro #H
  unfold floorsAt
  iapply (srvsAt_sep addr E γr cid mid (srvApi.kvLogLb E.γs F)
    (fun x : SrvAt GF => srvApi.kvLogLb x.E.γs F) (fun _ _ => .rfl)) $$ H

theorem knownAt_srvsAt (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (c cid mid : w64) (F : mvcc.Log) :
    committedAtLeast γr c ∗ srvApi.kvLogLb E.γs F ⊢ knownAt (srvsAt addr E γr cid mid) c F := by
  iintro #H
  unfold knownAt
  iapply (srvsAt_sep addr E γr cid mid iprop(committedAtLeast γr c ∗ srvApi.kvLogLb E.γs F)
    (fun x : SrvAt GF => iprop(committedAtLeast x.γr c ∗ srvApi.kvLogLb x.E.γs F))
    (fun _ _ => .rfl)) $$ H

theorem putUpd_srvsAt (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (cid mid : w64) (o : OpFull) (Q : KVState → IProp GF) :
    □ kvOpAu1 γr.kv (.put o) Q ⊢ □ putUpd (srvsAt addr E γr cid mid) o Q := by
  unfold putUpd
  exact srvsAt_box addr E γr cid mid _ (fun x : SrvAt GF => kvOpAu1 x.γr.kv (.put o) Q)
    (fun _ _ => .rfl)

theorem delUpd_srvsAt (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (cid mid : w64) (o : OpFull) (Q : KVState → IProp GF) :
    □ kvOpAu1 γr.kv (.deleteRange o) Q ⊢ □ delUpd (srvsAt addr E γr cid mid) o Q := by
  unfold delUpd
  exact srvsAt_box addr E γr cid mid _ (fun x : SrvAt GF => kvOpAu1 x.γr.kv (.deleteRange o) Q)
    (fun _ _ => .rfl)

theorem rangeUpd_srvsAt (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (cid mid : w64) (o : OpFull) (Q : KVState → IProp GF) :
    □ (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜o.base.serializable = false⌝ ∗ kvReadAu γr.kv Q)) ⊢
      □ rangeUpd (srvsAt addr E γr cid mid) o Q := by
  unfold rangeUpd
  exact srvsAt_box addr E γr cid mid _ (fun x : SrvAt GF => iprop(⌜Q = fun _ => iprop(True)⌝ ∨
    (⌜o.base.serializable = false⌝ ∗ kvReadAu x.γr.kv Q))) (fun _ _ => .rfl)

theorem txnUpd_srvsAt (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (cid mid : w64) (t : TxnModel) (Q : KVState → IProp GF) :
    □ txnUpdAt γr γr t Q ⊢ □ txnUpd (srvsAt addr E γr cid mid) t Q := by
  unfold txnUpd
  exact srvsAt_box addr E γr cid mid _ (fun x : SrvAt GF => txnUpdAt x.γr x.γr t Q)
    (fun _ _ => .rfl)

theorem putAns_srvsAt (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (cid mid : w64) (F : mvcc.Log) (o : OpFull) (Q : KVState → IProp GF) (m : PutRespM) :
    putAns (srvsAt addr E γr cid mid) F o Q m ⊢
      putReplied E γr F o Q cid mid m ∗ kvRevLb γr.kv m.hdr.revision := by
  unfold putAns
  iintro ⟨%x, %hx, H⟩
  obtain ⟨a, -, rfl⟩ := srvsAt_mem hx
  iexact H

theorem rangeAns_srvsAt (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (c cid mid : w64) (F : mvcc.Log) (o : OpFull) (Q : KVState → IProp GF) (m : RangeRespM) :
    rangeAns (srvsAt addr E γr cid mid) c F o Q m ⊢ rangeReplyOk E γr c F o cid mid Q m := by
  unfold rangeAns
  iintro ⟨%x, %hx, H⟩
  obtain ⟨a, -, rfl⟩ := srvsAt_mem hx
  iexact H

theorem delAns_srvsAt (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (cid mid : w64) (F : mvcc.Log) (o : OpFull) (Q : KVState → IProp GF) (m : DelRespM) :
    delAns (srvsAt addr E γr cid mid) F o Q m ⊢ deleteReplied E γr F o Q cid mid m := by
  unfold delAns
  iintro ⟨%x, %hx, H⟩
  obtain ⟨a, -, rfl⟩ := srvsAt_mem hx
  iexact H

theorem txnAns_srvsAt (addr : List GoString) (E : apply.AEnv GF) (γr : ReadNames)
    (c cid mid : w64) (F : mvcc.Log) (t : TxnModel) (Q : KVState → IProp GF) (m : TxnRespM) :
    txnAns (srvsAt addr E γr cid mid) c F t Q m ⊢ txnReplied E γr γr c F t Q cid mid m := by
  unfold txnAns
  iintro ⟨%x, %hx, H, -⟩
  obtain ⟨a, -, rfl⟩ := srvsAt_mem hx
  iexact H

/-- A `*kv`'s precondition, strengthened by persistent facts `C`. -/
theorem kvReqPre_wand (api : Loc) (addr : List GoString) (C P P' : IProp GF) [Persistent C]
    (h : C ∗ P ⊢ P') : C ∗ kvReqPre api addr P ⊢ kvReqPre api addr P' := by
  iintro ⟨#HC, HP⟩
  unfold kvReqPre
  icases HP with (#HP | ⟨#Hnr, HP⟩)
  · ileft
    imodintro
    inext
    iapply h
    iframe HC HP
  · iright
    isplitl []
    · iexact Hnr
    inext
    iapply h
    iframe HC HP

/-- A `*txn`'s precondition, strengthened by persistent facts `C`. -/
theorem txnReqPre_wand (tp : Loc) (addr : List GoString) (C P P' : IProp GF) [Persistent C]
    (h : C ∗ P ⊢ P') : C ∗ txnReqPre tp addr P ⊢ txnReqPre tp addr P' := by
  iintro ⟨#HC, HP⟩
  unfold txnReqPre
  icases HP with (#HP | ⟨#Hnr, HP⟩)
  · ileft
    imodintro
    inext
    iapply h
    iframe HC HP
  · iright
    isplitl []
    · iexact Hnr
    inext
    iapply h
    iframe HC HP

end members

/-! ## A write's log after it (D48)

The apply thread's log after a member applied a put, a delete or a writing transaction: the
log it met with the write's changes committed (as `ServerKVPut.lean`'s `put_applied_exact`,
..., without the server's assumptions). The state after the write (`kvOpStep`) is the state of
that log, so a write's reply gives that it is a well-formed small log's, too. -/

section applied
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- An applied outcome without the quota's `ErrNoSpace` passes through every layer of a chain:
it is the backend's (`v3rpc.chainStep_applied_false`). -/
theorem kvs_chainStep_applied_false : ∀ (c : apply.Chain) {rq : apply.IRRModel} {log l : mvcc.Log},
    apply.chainStep apply.backendStep c rq log (.applied l false) →
      apply.backendStep rq log (.applied l false)
  | .backend, _, _, _, h => h
  | .corrupt c, _, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · cases h
    · exact kvs_chainStep_applied_false c h
  | .capped c, _, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · cases h
    · split at h
      · rcases h with h | h
        · cases h
        · exact kvs_chainStep_applied_false c h
      · exact kvs_chainStep_applied_false c h
  | .auth _ c, _, _, _, h => by
    simp only [apply.chainStep] at h
    split at h
    · rcases h with ⟨-, h⟩ | h
      · cases h
      · exact kvs_chainStep_applied_false c h
    · exact kvs_chainStep_applied_false c h
  | .quota c, _, _, _, h => by
    simp only [apply.chainStep] at h
    exact kvs_chainStep_applied_false c h

/-- **A put's log**: the put's change at the log's next revision. -/
theorem kvs_put_applied_log (o : OpFull) (hm : apply.HeaderModel) (x x' : apply.ApplyKV)
    (l : mvcc.Log) (skip : Bool)
    (h : apply.applyStep (apply.withHeader (irrPut o) hm) true x x'
      (.dispatched (.applied l false) skip)) :
    x'.log = x.log ++ [[txn.putChangeOf o (mvcc.findKey o.key (mvcc.stateAfter x.log))]] := by
  have hk : apply.dispatchKind (apply.withHeader (irrPut o) hm) = .put := by
    simp [apply.dispatchKind, apply.withHeader, irrPut, apply.irrEmpty]
  obtain ⟨-, hd, hl, -⟩ := h
  rw [hl]
  unfold apply.dispatchStep at hd
  rw [hk] at hd
  simp only [apply.preV3Kind, apply.storeKind, Bool.false_eq_true, ↓reduceIte,
    false_or] at hd
  have hb := kvs_chainStep_applied_false x.chain hd
  unfold apply.backendStep at hb
  rw [hk] at hb
  obtain ⟨op, hop, hb | hb | hb⟩ := hb
  · cases hb.2
  · cases hb.2.2
  · simp [apply.withHeader, irrPut, apply.irrEmpty] at hop
    subst hop
    cases hb.2
    rfl

/-- **An applied put found the key it needs** (`backendStep`'s applied arm: a flagged put applies only when the
key is found). -/
theorem kvs_put_applied_found (o : OpFull) (hm : apply.HeaderModel) (x x' : apply.ApplyKV)
    (l : mvcc.Log) (skip : Bool)
    (h : apply.applyStep (apply.withHeader (irrPut o) hm) true x x'
      (.dispatched (.applied l false) skip)) :
    txn.needsPrev o = true → (mvcc.findKey o.key (mvcc.stateAfter x.log)).isSome := by
  have hk : apply.dispatchKind (apply.withHeader (irrPut o) hm) = .put := by
    simp [apply.dispatchKind, apply.withHeader, irrPut, apply.irrEmpty]
  obtain ⟨-, hd, -, -⟩ := h
  unfold apply.dispatchStep at hd
  rw [hk] at hd
  simp only [apply.preV3Kind, apply.storeKind, Bool.false_eq_true, ↓reduceIte,
    false_or] at hd
  have hb := kvs_chainStep_applied_false x.chain hd
  unfold apply.backendStep at hb
  rw [hk] at hb
  obtain ⟨op, hop, hb | hb | hb⟩ := hb
  · cases hb.2
  · cases hb.2.2
  · simp [apply.withHeader, irrPut, apply.irrEmpty] at hop
    subst hop
    exact hb.1

/-- **A delete's log**: the delete `op'` of the decoded request committed. -/
theorem kvs_delete_applied_log (op op' : OpFull) (hm : apply.HeaderModel) (rq' : apply.IRRModel)
    (x x' : apply.ApplyKV) (l : mvcc.Log) (skip : Bool)
    (hw : rq' = apply.withHeader (irrDeleteRange op) hm)
    (hop : rq'.deleteRange = some op')
    (h : apply.applyStep rq' true x x' (.dispatched (.applied l false) skip)) :
    x'.log = mvcc.commitLog x.log (txn.delChanges (mvcc.stateAfter x.log) op') := by
  have hk : apply.dispatchKind rq' = .deleteRange := by
    rw [hw]
    simp [apply.dispatchKind, apply.withHeader, irrDeleteRange, apply.irrEmpty]
  obtain ⟨-, hd, hl, -⟩ := h
  rw [hl]
  unfold apply.dispatchStep at hd
  rw [hk] at hd
  simp only [apply.preV3Kind, apply.storeKind, Bool.false_eq_true, ↓reduceIte,
    false_or] at hd
  have hb := kvs_chainStep_applied_false x.chain hd
  unfold apply.backendStep at hb
  rw [hk] at hb
  obtain ⟨op'', hop', hb⟩ := hb
  rw [hop] at hop'
  cases hop'
  cases hb
  rfl

/-- **A transaction's log**: its run's changes committed. -/
theorem kvs_txn_applied_log (tw : txn.TxnModelW) (t' : TxnModel) (hm : apply.HeaderModel) (rq' : apply.IRRModel)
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
  have hb := kvs_chainStep_applied_false x.chain hd
  unfold apply.backendStep at hb
  rw [hk] at hb
  obtain ⟨t'', ht'', ⟨hb, -⟩ | ⟨hb, -⟩⟩ := hb
  · cases hb
  · rw [ht] at ht''
    cases ht''
    cases hb
    rfl

/-- **An applied transaction's taken branch finds the keys its flagged puts need** (`backendStep`'s
applied arm: `PathsIgnOk`). -/
theorem kvs_txn_applied_paths (tw : txn.TxnModelW) (t' : TxnModel) (hm : apply.HeaderModel)
    (rq' : apply.IRRModel) (x x' : apply.ApplyKV) (l : mvcc.Log) (skip : Bool)
    (hw : rq' = apply.withHeader (irrTxn tw) hm) (ht : rq'.txn = some t')
    (h : apply.applyStep rq' true x x' (.dispatched (.applied l false) skip)) :
    txn.PathsIgnOk (mvcc.stateAfter x.log) (t'.branch (txn.txnOk (mvcc.stateAfter x.log) t')) := by
  have hk : apply.dispatchKind rq' = .txn := by
    rw [hw]
    simp [apply.dispatchKind, apply.withHeader, irrTxn, apply.irrEmpty]
  obtain ⟨-, hd, -, -⟩ := h
  unfold apply.dispatchStep at hd
  rw [hk] at hd
  simp only [apply.preV3Kind, apply.storeKind, Bool.false_eq_true, ↓reduceIte,
    false_or] at hd
  have hb := kvs_chainStep_applied_false x.chain hd
  unfold apply.backendStep at hb
  rw [hk] at hb
  obtain ⟨t'', ht'', ⟨hb, -⟩ | ⟨-, -, hp⟩⟩ := hb
  · cases hb
  · rw [ht] at ht''
    cases ht''
    exact hp

mutual
/-- An operation whose run changes nothing names no lease (every put is a change, `srvOp`), so its path's
leases are live at any table. -/
theorem pathLeaseOk_of_noChange (s0 : List EtcdKv) (L : List w64) (r : w64) :
    ∀ (s : List EtcdKv) (op : TxnOp), (txn.srvOp s0 r s op).1 = [] → txn.PathLeaseOk s0 L op
  | _, .get _, _ => trivial
  | _, .put _ _ _, h => by simp [txn.srvOp] at h
  | _, .putIgnVal _ _, h => by simp [txn.srvOp] at h
  | _, .putKeep _ _, _ => trivial
  | _, .delete _, _ => trivial
  | s, .txn cs ts es, h => by
    simp only [txn.PathLeaseOk]
    simp only [txn.srvOp] at h
    split
    · rename_i hc; rw [hc] at h; exact pathsLeaseOk_of_noChange s0 L r s ts h
    · rename_i hc; rw [hc] at h; exact pathsLeaseOk_of_noChange s0 L r s es h

/-- `pathLeaseOk_of_noChange` along a path. -/
theorem pathsLeaseOk_of_noChange (s0 : List EtcdKv) (L : List w64) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), (txn.srvOps s0 r s ops).1 = [] → txn.PathsLeaseOk s0 L ops
  | _, [], _ => trivial
  | s, op :: ops, h => by
    rw [txn.srvOps_cons] at h
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
    exact ⟨pathLeaseOk_of_noChange s0 L r s op h1, pathsLeaseOk_of_noChange s0 L r _ ops h2⟩
end

/-- **A writing transaction applied names live leases only on its taken path** (the lease half of
`kvOpStep (.txn t)`'s guard): from the apply's liveness of a transaction that committed (`l ≠ x.log`,
`txnAppliedOk`'s), and, when the run changed nothing, from its taken path having no put. -/
theorem kvs_txn_applied_leases (tw : txn.TxnModelW) (t' : TxnModel) (hm : apply.HeaderModel)
    (rq' : apply.IRRModel) (x x' : apply.ApplyKV) (l : mvcc.Log) (skip : Bool) (L : List w64)
    (hw : rq' = apply.withHeader (irrTxn tw) hm) (ht : rq'.txn = some t')
    (h : apply.applyStep rq' true x x' (.dispatched (.applied l false) skip))
    (hl : l ≠ x.log → txn.PathsLeaseOk (mvcc.stateAfter x.log) L
      (t'.branch (txn.txnOk (mvcc.stateAfter x.log) t'))) :
    txn.PathsLeaseOk (mvcc.stateAfter x.log) L (t'.branch (txn.txnOk (mvcc.stateAfter x.log) t')) := by
  have hlog := kvs_txn_applied_log tw t' hm rq' x x' l skip hw ht h
  have hlx : x'.log = l := by rw [h.2.2.1]; rfl
  by_cases h0 : (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t').2.1 = []
  · exact pathsLeaseOk_of_noChange _ L _ _ _ h0
  · apply hl
    intro he
    rw [hlx, he] at hlog
    unfold mvcc.commitLog at hlog
    rw [if_neg h0] at hlog
    have := congrArg List.length hlog
    simp at this

/-- **The state after a write is its log's**: the log after `l` with the changes `cs`
committed, a certified log `C` extending it (`l` not empty). -/
theorem kvLogOk_commit {l C : mvcc.Log} (cs : List mvcc.Change) (hp : mvcc.commitLog l cs <+: C)
    (hne : l ≠ [])
    (hc : mvcc.LogWf' C ∧ C.length < 2 ^ 63 ∧ txn.LogSmall C ∧ mvcc.LogPutsLe etcdKeyMax C)
    {lt : LeaseTable} :
    kvLogOk ((kvStateOf l lt).commit cs) := by
  rw [← kvStateOf_commitLog l cs hne]
  refine kvLogOk_of_prefix hp hc.1 hc.2.2.1 hc.2.1 ?_ hc.2.2.2
  unfold mvcc.commitLog; split
  · exact hne
  · simp

end applied

/-! ## The client's terms: one KV `γ` (D44, 2026-10-25)

The specs of the `*kv`'s calls (`kv.Put`, `kv.Get`, `kv.Delete`, `kv.Do`, `kv.Compact`, and
`txn.Commit` with the builder's `txnKvIs`) take the caller's update at the KV `γ` and give the
reply's fields as functions of the state `σ` the update fired at (`putStOk`, `rangeStOk`,
`delStOk`, `txnStOk`), and (D48) that `σ` is a well-formed small log's (`kvLogOk`). Unless `dup`,
a write is delivered at most once, so its atomic update may be fired at most once; if `dup` (the
client's retry interceptor may resend it), it must be persistent: the specs take a write's atomic
update under `□?dup`. What the `*kv` is (`isKv`, in registry form) is the last section's. -/

section abstract
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **What a call starts from at a member** (persistent): its committed index at least `0` and the
floor `[]` (both free, `srvStart_alloc`). -/
def srvStart (x : SrvAt GF) : IProp GF :=
  iprop(committedAtLeast x.γr (W64 0) ∗ srvApi.kvLogLb x.E.γs [])

instance srvStart_persistent (x : SrvAt GF) : Persistent (srvStart x) := by
  unfold srvStart; infer_instance

/-- The members' floors. -/
theorem srvStart_idx (ms : List (SrvAt GF)) :
    ([∗list] x ∈ ms, srvStart x) ⊢ [∗list] x ∈ ms, srvApi.kvLogLb x.E.γs [] :=
  BigSepL.bigSepL_mono fun _ => by
    iintro #H; iunfold srvStart at H; icases H with ⟨-, #H1⟩; iexact H1

/-- The members' committed indices and floors. -/
theorem srvStart_both (ms : List (SrvAt GF)) :
    ([∗list] x ∈ ms, srvStart x) ⊢
      [∗list] x ∈ ms, committedAtLeast x.γr (W64 0) ∗ srvApi.kvLogLb x.E.γs [] :=
  BigSepL.bigSepL_mono fun _ => by
    iintro #H; iunfold srvStart at H; iexact H

/-- A log's state's next revision is its length. -/
theorem kvStateOf_rev_succ (l : mvcc.Log) {lt : LeaseTable} (h : 2 ≤ l.length) :
    (kvStateOf l lt).rev + 1 = l.length := by
  rw [kvStateOf_rev]; omega

/-- **A write's revision is its state's after the changes** (`writeRev`, `KVState.commit`). -/
theorem kvStateOf_commit_rev (l : mvcc.Log) (cs : List mvcc.Change) {lt : LeaseTable}
    (h : 2 ≤ l.length) :
    ((kvStateOf l lt).commit cs).rev = mvcc.writeRev l cs := by
  unfold mvcc.writeRev
  by_cases hc : cs = []
  · simp only [hc, KVState.commit_nil, ↓reduceIte, kvStateOf_rev]
  · rw [KVState.commit_rev _ _ hc, kvStateOf_rev]; simp only [hc, ↓reduceIte]; omega

/-- An update reads only the KV state's name. -/
theorem kvOpAu1_names (γk γk' : KVNames) (hst : γk.st = γk'.st)
    (op : KVOp) (Q : KVState → IProp GF) : kvOpAu1 (GF := GF) γk op Q = kvOpAu1 γk' op Q := by
  unfold kvOpAu1 kvAu1 etcdKV; rw [hst]

/-- A read update reads only the KV state's name. -/
theorem kvReadAu_names (γk γk' : KVNames) (hst : γk.st = γk'.st) (Q : KVState → IProp GF) :
    kvReadAu (GF := GF) γk Q = kvReadAu γk' Q := by
  unfold kvReadAu kvAu etcdKV; rw [hst]

/-- **A write's update, by the client's kind** (`rf`: refusal-free): persistent, or (a write sent
at most once, D29) fired at most once. -/
def writeUpd (rf : Bool) (P : IProp GF) : IProp GF :=
  iprop(□ P ∨ (⌜rf = true⌝ ∗ P))

/-- **A client sends a write at most once, unless `dup`** (persistent; stage B′, 2026-11-28):
`dup`, or no endpoint of `addrs` refuses a write (`kvWriteNR`). -/
def kvDupNR (dup : Bool) (addrs : List GoString) : IProp GF :=
  iprop(⌜dup = true⌝ ∨ kvWriteNR addrs)

instance kvDupNR_persistent (dup : Bool) (addrs : List GoString) :
    Persistent (kvDupNR (GF := GF) dup addrs) := by
  unfold kvDupNR; infer_instance

/-- A client that sends a write once (`kvDupNR false`) has its writes refused by no endpoint. -/
theorem kvDupNR_noRefusal (addrs : List GoString) (method : GoString)
    (hm : method = go!"/etcdserverpb.KV/Put" ∨ method = go!"/etcdserverpb.KV/DeleteRange" ∨
      method = go!"/etcdserverpb.KV/Txn") :
    kvDupNR (GF := GF) false addrs ⊢ noRefusalFor method addrs := by
  unfold kvDupNR
  iintro (%hd | #Hw)
  · simp at hd
  · iapply (kvWriteNR_for addrs method hm) $$ Hw

/-- Key-not-found's description is a handler's (T1). -/
theorem keyNotFoundDesc_mem_handlerDescs :
    go_etcd_io.etcd.cache.v3.keyNotFoundDesc ∈ handlerDescs := by
  unfold handlerDescs; simp

/-- Duplicate-key's and too-many-operations' descriptions are handlers' (T1). -/
theorem dupKeyDesc_mem_handlerDescs :
    go_etcd_io.etcd.cache.v3.dupKeyDesc ∈ handlerDescs := by
  unfold handlerDescs; simp

theorem tooManyOpsDesc_mem_handlerDescs :
    go_etcd_io.etcd.cache.v3.tooManyOpsDesc ∈ handlerDescs := by
  unfold handlerDescs; simp

/-- A persistent update serves any client. -/
theorem writeUpd_box (rf : Bool) (P : IProp GF) : (□ P : IProp GF) ⊢ writeUpd rf P := by
  unfold writeUpd; iintro #H; ileft; iexact H

/-- **A range's update at `γ`**: none (`Q` trivial) or, linearizable, a read update. -/
def rangeUpdK (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜Q = fun _ => iprop(True)⌝ ∨ (⌜o.base.serializable = false⌝ ∗ kvReadAu γ Q))

instance rangeUpdK_persistent (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) :
    Persistent (rangeUpdK γ o Q) := by
  unfold rangeUpdK; infer_instance

/-- **A transaction's update at `γ`**: none (read-only), a read update (read-only, linearizable)
or a write's update (writing). -/
def txnUpdK (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
    (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu γ Q) ∨
    (⌜txn.txnReadonly t = false ∧ txn.txnPlainK t⌝ ∗ kvOpAu1 γ (.txn t) Q))

/-- **What a put's reply says** (`m`): the state `σ` the update fired at (`Q σ`), the reply's
revision `σ`'s next, its previous key-value the key's record in `σ`'s current store if asked;
(D48) `σ` and the state after the put well-formed small logs' (`kvLogOk`); (kvscw, #84) the put not
refused at `σ` (`putRefusedAt`). -/
def putStOk (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) (m : PutRespM) : IProp GF :=
  iprop(∃ σ : KVState, Q σ ∗ ⌜m.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧
    m.prev = (if o.base.prevKV then (σ.store.lookup o.key).map (KVRec.toKv o.key) else none) ∧
    kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧ kvLogOk (kvOpStep (.put o) σ) ∧ ¬ putRefusedAt o σ⌝ ∗
    kvRevLb γ m.hdr.revision)

/-- **What a range's reply says**: a state `σ` (the one the read update fired at, `□ Q σ`, if
linearizable, else one the KV has been in, `kvPast`) at whose current revision the reply's header is, of whose store at the revision the
range reads (`readRev`: the one asked, at most the current, or the current) the reply's key-values
are the selection (`srvRangeOk`: the server's selection, sorted and limited as asked) and the
reply's count the count. -/
def rangeStOk (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) (m : RangeRespM) : IProp GF :=
  iprop(∃ σ : KVState, (if o.base.serializable then iprop(kvPast γ σ) else iprop(□ Q σ)) ∗
    ⌜sint.Z o.base.rev ≤ (σ.rev : Int) ∧
      txn.srvRangeOk o (σ.at (σ.readRev o.base.rev)).kvs m.kvs m.more ∧
      m.count = txn.srvCount o (σ.at (σ.readRev o.base.rev)).kvs true ∧
      m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev ∧ kvLogOk σ⌝)

/-- **What a delete's reply says**: the state `σ` the update fired at (`Q σ`), the reply's count
the keys of the range, its previous key-values theirs if asked, its revision the state's after
the delete (`kvOpStep`); (D48) `σ` and the state after the delete well-formed small logs'
(`kvLogOk`). -/
def delStOk (o : OpFull) (Q : KVState → IProp GF) (m : DelRespM) : IProp GF :=
  iprop(∃ σ : KVState, Q σ ∗ ⌜m.deleted = W64 ((rangeIn σ.kvs o).length : Int) ∧
    m.prevs = (if o.base.prevKV then rangeIn σ.kvs o else []) ∧
    m.hdr.revision = W64 ((kvOpStep (.deleteRange o) σ).rev : Int) ∧ kvRevFits (σ.rev + 1) ∧
    kvLogOk σ ∧ kvLogOk (kvOpStep (.deleteRange o) σ)⌝)

/-- **What a transaction's reply says**: the state `σ` the update fired at (`Q σ` if writing;
`□ Q σ` if read-only and linearizable), the reply's verdict and its branch's responses the run's
at `σ` (`srvRunTxn`, `opRespsRel`), its revision `σ`'s (read-only) or the state's after the
transaction's changes (writing); (D48) `σ` a well-formed small log's (`kvLogOk`), and so the
state after a writing transaction's changes; (kvscw, #84) the transaction not refused at `σ`
(`txnRefusedAt`) nor by the handler's check (`txnRefusal`); (2026-12-09) a writing one's taken path naming
live leases of `σ`'s table only (`PathsLeaseOk`: with `PathsIgnOk`, `kvOpStep (.txn t)`'s guard). -/
def txnStOk (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) (m : TxnRespM) : IProp GF :=
  iprop(∃ σ : KVState,
    (if txn.txnReadonly t then
      (if txn.txnSerializable t then iprop(True) else iprop(□ Q σ)) else Q σ) ∗
    ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).1 ∧
      opRespsRel false (t.branch m.succeeded)
        (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.2 m.resps ∧
      m.hdr.revision = W64 ((if txn.txnReadonly t then σ.rev else
        (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1).rev : Nat) : Int) ∧
      kvRevFits σ.rev ∧ kvLogOk σ ∧
      (txn.txnReadonly t = false → kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1)) ∧
      ¬ txnRefusedAt t σ ∧
      (txn.txnReadonly t = false → txn.PathsLeaseOk σ.kvs σ.leases.ids (t.branch m.succeeded)) ∧
      txnRefusal t = none⌝ ∗
    -- (U1, 2026-11-04) a writing transaction's reply's revision reached, at the client's names
    txnRevLb γ t m)

/-! ### The specs' atomic updates, in the proofs' terms -/

/-- An update under `□?dup` (persistent if the client's writes may be delivered more than once)
is a write's update by the client's kind. -/
theorem writeUpd_of_if (dup : Bool) (P P' : IProp GF) (h : P ⊢ P') :
    (□?dup P : IProp GF) ⊢ writeUpd (!dup) P' := by
  cases dup
  · show P ⊢ _
    unfold writeUpd
    iintro H
    iright
    isplitl []
    · ipureintro; rfl
    iapply h; iexact H
  · show (□ P : IProp GF) ⊢ _
    unfold writeUpd
    iintro #H
    ileft
    imodintro
    iapply h; iexact H

/-- A write's atomic update, as the specs state it, is `kvOpAu1`'s. -/
theorem writeAu_upd (dup : Bool) (γ : KVNames) (op : KVOp) (Q : KVState → IProp GF) :
    iprop(□?dup (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ (kvOpStep op σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>)) ⊢
      writeUpd (!dup) (kvOpAu1 γ op Q) :=
  writeUpd_of_if dup _ _ (by
    unfold kvOpAu1 kvAu1
    iintro H
    iexact H)

/-- A range's update, as the specs state it, is `rangeUpdK`'s. -/
theorem readAu_upd (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) :
    iprop(□ (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜o.base.serializable = false⌝ ∗
      AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>))) ⊢ □ rangeUpdK γ o Q := by
  unfold rangeUpdK kvReadAu kvAu
  iintro #H
  imodintro
  icases H with (%h | ⟨%h, #Ha⟩)
  · ileft; ipureintro; exact h
  · iright
    isplitr
    · ipureintro; exact h
    imodintro
    iexact Ha

/-- A transaction's update, as the spec states it, is `txnUpdK`'s. -/
theorem txnAu_upd (dup : Bool) (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) :
    iprop(□?dup (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
      (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗
        □ AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∨
      (⌜txn.txnReadonly t = false ∧ txn.txnPlainK t⌝ ∗
        AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ (kvOpStep (.txn t) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>))) ⊢
      writeUpd (!dup) (txnUpdK γ t Q) :=
  writeUpd_of_if dup _ _ (by
    unfold txnUpdK kvReadAu kvAu kvOpAu1 kvAu1
    iintro (%H | ⟨%H, #Ha⟩ | ⟨%H, Ha⟩)
    · ileft; ipureintro; exact H
    · iright; ileft
      isplitr
      · ipureintro; exact H
      iexact Ha
    · iright; iright
      isplitr
      · ipureintro; exact H
      iexact Ha)

/-- `txn.Commit.spec`'s update (kvscw, #84): none for a transaction the handler's check refuses
(`txnRefusal`), else `txnAu_upd`'s. -/
theorem txnAu_updR (dup : Bool) (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) :
    iprop(⌜txnRefusal t ≠ none⌝ ∨ □?dup (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
      (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗
        □ AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∨
      (⌜txn.txnReadonly t = false ∧ txn.txnPlainK t⌝ ∗
        AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ (kvOpStep (.txn t) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>))) ⊢
      writeUpd (!dup) (iprop(⌜txnRefusal t ≠ none⌝ ∨ txnUpdK γ t Q)) := by
  iintro (%Hr | Hu)
  · iapply writeUpd_box
    imodintro
    ileft
    ipureintro; exact Hr
  · ihave Hu := txnAu_upd dup γ t Q $$ Hu
    unfold writeUpd
    icases Hu with (#Hu | ⟨%Hd, Hu⟩)
    · ileft
      imodintro
      iright
      iexact Hu
    · iright
      isplitr
      · ipureintro; exact Hd
      iright
      iexact Hu


/-- A write's update, by the client's kind, is a `*kv`'s precondition at the endpoints `addrs`. -/
theorem kvReqPre_of_upd (api : Loc) (addrs : List GoString) (dup : Bool) (P P' : IProp GF)
    (h : P ⊢ P') : kvDupNR dup addrs ∗ writeUpd (!dup) P ⊢ kvReqPre api addrs P' := by
  unfold writeUpd kvReqPre kvDupNR
  iintro ⟨#Hn, (#HP | ⟨%Hr, HP⟩)⟩
  · ileft; imodintro; inext; iapply h; iexact HP
  · iright
    isplitl []
    · icases Hn with (%Hd | #Hn)
      · subst Hd; simp at Hr
      · iexact Hn
    inext; iapply h; iexact HP

/-- A write's update, by the client's kind, is a `*txn`'s precondition at the endpoints `addrs`. -/
theorem txnReqPre_of_upd (tp : Loc) (addrs : List GoString) (dup : Bool) (P P' : IProp GF)
    (h : P ⊢ P') : kvDupNR dup addrs ∗ writeUpd (!dup) P ⊢ txnReqPre tp addrs P' := by
  unfold writeUpd txnReqPre kvDupNR
  iintro ⟨#Hn, (#HP | ⟨%Hr, HP⟩)⟩
  · ileft; imodintro; inext; iapply h; iexact HP
  · iright
    isplitl []
    · icases Hn with (%Hd | #Hn)
      · subst Hd; simp at Hr
      · iexact Hn
    inext; iapply h; iexact HP

/-! ### From the members' replies to `γ`'s -/

/-- The state of a write's log, the certified log after it extending it, is well formed. -/
theorem kvLogOk_of_step {rq : apply.IRRModel} {v3 : Bool} {x x' : apply.ApplyKV} {out : apply.ApplyOut}
    (h : apply.applyStep rq v3 x x' out) (hl : 2 ≤ x.log.length)
    (hc : mvcc.LogWf' x'.log ∧ x'.log.length < 2 ^ 63 ∧ txn.LogSmall x'.log ∧
      mvcc.LogPutsLe etcdKeyMax x'.log) {lt : LeaseTable} :
    kvLogOk (kvStateOf x.log lt) :=
  kvLogOk_of_prefix (applyStep_prefix rq v3 x x' out h) hc.1 hc.2.2.1 hc.2.1
    (by intro he; rw [he] at hl; simp at hl) hc.2.2.2

/-- The same cluster's KV names agree on its past logs. -/
theorem kvPastLog_same (γk γk' : KVNames) (h : kvSame γk γk') (log : mvcc.Log) :
    kvPastLog (GF := GF) γk log ⊢ kvPastLog γk' log := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := h
  unfold kvPastLog kvModel kvFold
  rw [h2, h3, h4, h5]

/-- **The state of a range's reply**: linearizable, the one its update fired at; serializable, one of the cluster's
past. -/
theorem rangeReplyOk_state (γr : ReadNames) (γk : KVNames) (hk : kvSame γr.kv γk) (c : w64) (ser : Bool)
    (log : mvcc.Log) (Q : KVState → IProp GF) :
    (if ser then kvPastLog γr.kv log else readLogOk γr c log) ∗
      (if ser then iprop(True) else (∃ lt, ⌜γr.kv.lm = .none → lt = []⌝ ∗ □ Q (kvStateOf log lt))) ⊢
    ∃ lt : LeaseTable, if ser then kvPast γk (kvStateOf log lt) else iprop(□ Q (kvStateOf log lt)) := by
  cases ser
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨-, %lt, -, #HQ⟩
    iexists lt; iexact HQ
  · simp only [↓reduceIte]
    iintro ⟨#H, -⟩
    iexists []
    unfold kvPast
    iexists log, []
    isplitl []
    · iapply (kvPastLog_same γr.kv γk hk log) $$ H
    ipureintro; rfl

/-- Some member's range reply says what `rangeStOk` says. -/
theorem rangeAns_st (hrb : receiptBound GF ≤ 2 ^ 62) (ms : List (SrvAt GF)) (γ : KVNames)
    (hn : ∀ x ∈ ms, kvSame x.γr.kv γ) (c : w64)
    (F : mvcc.Log) (o : OpFull)
    (Q : KVState → IProp GF) (m : RangeRespM) :
    rangeAns ms c F o Q m ⊢ rangeStOk γ o Q m := by
  unfold rangeAns rangeStOk
  iintro ⟨%x, %hx, H⟩
  iunfold rangeReplyOk at H
  icases H with ⟨%l, #Hc, %Hk, %Hl, HQ⟩
  ihave ⟨%lt, HQ⟩ := rangeReplyOk_state x.γr γ (hn x hx) c o.base.serializable l Q $$ HQ
  ihave %Hlk := srvLogCert_logOk _ _ hrb $$ Hc
  obtain ⟨hlen, hlen', hrev, -, -, hle, hcount, hsel, -⟩ := Hl
  have h2 : sint.Z (W64 ((l.length : Int) - 1)) = (l.length : Int) - 1 := by word
  have hle' : sint.Z o.base.rev ≤ (l.length : Int) - 1 := by rw [hrev, h2] at hle; exact hle
  have hn : sint.nat (W64 ((l.length : Int) - 1)) = l.length - 1 := by unfold sint.nat; word
  -- the revision read: the one asked, or the header's (the log's last)
  have hRR : (kvStateOf l lt).readRev o.base.rev =
      sint.nat (mvcc.rangeRev m.hdr.revision o.base.rev) := by
    unfold KVState.readRev mvcc.rangeRev
    rw [kvStateOf_rev, hrev]
    by_cases h0 : sint.Z o.base.rev ≤ 0
    · simp only [h0, ↓reduceIte]; rw [hn]
    · simp only [h0, ↓reduceIte]
  have hRle : sint.nat (mvcc.rangeRev m.hdr.revision o.base.rev) ≤ l.length - 1 := by
    unfold mvcc.rangeRev; rw [hrev]
    by_cases h0 : sint.Z o.base.rev ≤ 0
    · simp only [h0, ↓reduceIte]; exact hn ▸ Nat.le_refl _
    · simp only [h0, ↓reduceIte]
      show (sint.Z o.base.rev).toNat ≤ l.length - 1
      omega
  iexists kvStateOf l lt
  iframe HQ
  ipureintro
  rw [hRR, kvStateOf_at_kvs l _ hRle]
  refine ⟨?_, hsel, hcount, ?_, ?_, kvLogOk_of l Hlk.1 Hlk.2.2 Hlk.2.1
    (by intro he; rw [he] at hlen; simp at hlen) Hk⟩
  · rw [kvStateOf_rev]; omega
  · rw [hrev, kvStateOf_rev]
    congr 1
    omega
  · unfold kvRevFits; rw [kvStateOf_rev]; omega

/-- Some member's delete reply says what `delStOk` says (a range end not `[0]`). -/
theorem delAns_st (hrb : receiptBound GF ≤ 2 ^ 62) (ms : List (SrvAt GF)) (F : mvcc.Log)
    (o : OpFull) (Q : KVState → IProp GF)
    (m : DelRespM) : delAns ms F o Q m ⊢ delStOk o Q m := by
  unfold delAns delStOk
  iintro ⟨%x, -, H⟩
  iunfold deleteReplied at H
  icases H with ⟨%hm, %rq', %op', %y, %y', %l, %skip, %Hp, #Hc, -, -, %Hk, ⟨%lt, -, HQ⟩⟩
  ihave %Hl0 := srvLogCert_logOk _ _ hrb $$ Hc
  have Hl := And.intro Hl0.1 (And.intro Hl0.2.1 (And.intro Hl0.2.2 Hk))
  obtain ⟨hw, hop', Hz, hst, hrev, -, -, hdel, hprevs, -, hlen, hb⟩ := Hp
  have hlog := kvs_delete_applied_log _ _ hm rq' y y' l skip hw hop' hst
  have hop : op' = o := Hz
  subst hop
  have hne : y.log ≠ [] := by intro he; rw [he] at hlen; simp at hlen
  have hs := kvStateOf_kvs y.log (lt := lt)
  iexists kvStateOf y.log lt
  iframe HQ
  ipureintro
  refine ⟨by rw [hs]; exact hdel, by rw [hs]; exact hprevs, ?_, ?_, kvLogOk_of_step hst hlen Hl,
    ?_⟩
  · rw [hrev]
    simp only [kvOpStep]
    rw [hs, kvStateOf_commit_rev _ _ hlen]
  · unfold kvRevFits; rw [kvStateOf_rev]; omega
  · -- (D48) the state after the delete: the log after it
    simp only [kvOpStep]
    rw [hs]
    refine kvLogOk_commit _ ?_ hne Hl
    rw [hlog]; try exact List.prefix_refl _

/-! ### The calls' outcomes, weakened -/

theorem putCallOut_mono (Q Q' : PutRespM → IProp GF) (resp : Loc) (err : GoInterface)
    (h : ∀ m, Q m ⊢ Q' m) : putCallOut Q resp err ⊢ putCallOut Q' resp err := by
  unfold putCallOut
  iintro (⟨%He, %m, Hm, Hq⟩ | ⟨%He, #Hs, #Hc⟩)
  · ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hm
    iapply (h m) $$ Hq
  · iright; iframe #; ipureintro; exact He

theorem rangeCallOut_mono (Q Q' : RangeRespM → IProp GF) (resp : Loc) (err : GoInterface)
    (h : ∀ m, Q m ⊢ Q' m) : rangeCallOut Q resp err ⊢ rangeCallOut Q' resp err := by
  unfold rangeCallOut
  iintro (⟨%He, %m, Hm, Hq⟩ | ⟨%He, #Hs, #Hc⟩)
  · ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hm
    iapply (h m) $$ Hq
  · iright; iframe #; ipureintro; exact He

theorem deleteCallOut_mono (Q Q' : DelRespM → IProp GF) (resp : Loc) (err : GoInterface)
    (h : ∀ m, Q m ⊢ Q' m) : deleteCallOut Q resp err ⊢ deleteCallOut Q' resp err := by
  unfold deleteCallOut
  iintro (⟨%He, %m, Hm, Hq⟩ | ⟨%He, #Hs, #Hc⟩)
  · ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hm
    iapply (h m) $$ Hq
  · iright; iframe #; ipureintro; exact He

theorem txnCallOut_mono (Q Q' : TxnRespM → IProp GF) (resp : Loc) (err : GoInterface)
    (h : ∀ m, Q m ⊢ Q' m) : txnCallOut Q resp err ⊢ txnCallOut Q' resp err := by
  unfold txnCallOut
  iintro (⟨%He, %m, Hm, Hq⟩ | ⟨%He, #Hs, #Hc⟩)
  · ileft
    isplitl []
    · ipureintro; exact He
    iexists m
    iframe Hm
    iapply (h m) $$ Hq
  · iright; iframe #; ipureintro; exact He

/-! ### The specs' outcomes, in the proofs' terms -/

theorem putCallOut_st (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) (resp : Loc)
    (err : GoInterface) :
    putCallOut (putStOk γ o Q) resp err ⊢
      (⌜err = GoInterface.nil⌝ ∗ ∃ (m : PutRespM) (σ : KVState), client.putRespMsgK resp m ∗ Q σ ∗
        ⌜m.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧
          m.prev = (if o.base.prevKV then (σ.store.lookup o.key).map (KVRec.toKv o.key) else none) ∧
          kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧ kvLogOk (kvOpStep (.put o) σ) ∧ ¬ putRefusedAt o σ⌝ ∗
        kvRevLb γ m.hdr.revision) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err) := by
  unfold putCallOut putStOk kvErr
  iintro (⟨%He, %m, Hm, %σ, HQ, %Hs, #Hrv⟩ | ⟨%He, #Hs, #Hc⟩)
  · ileft
    isplitl []
    · ipureintro; exact He
    iexists m, σ
    iframe Hm HQ Hrv
    ipureintro; exact Hs
  · iright
    isplitl []
    · ipureintro; exact ⟨He.1, He.2.2⟩
    iframe #
    ipureintro; exact He.2.1

theorem rangeCallOut_st (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) (resp : Loc) (err : GoInterface) :
    rangeCallOutP (rangeStOk γ o Q) resp err ⊢
      (⌜err = GoInterface.nil⌝ ∗ ∃ (m : RangeRespM) (σ : KVState), rangeRespMsg resp m ∗
        (if o.base.serializable then iprop(kvPast γ σ) else iprop(□ Q σ)) ∗
        ⌜sint.Z o.base.rev ≤ (σ.rev : Int) ∧
          txn.srvRangeOk o (σ.at (σ.readRev o.base.rev)).kvs m.kvs m.more ∧
          m.count = txn.srvCount o (σ.at (σ.readRev o.base.rev)).kvs true ∧
          m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev ∧ kvLogOk σ⌝) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err) := by
  unfold rangeCallOutP rangeStOk kvErr
  iintro (⟨%He, %m, Hm, %σ, HQ, %Hs⟩ | ⟨%He, #Hs, #Hc⟩)
  · ileft
    isplitl []
    · ipureintro; exact He
    iexists m, σ
    iframe Hm HQ
    ipureintro; exact Hs
  · iright
    isplitl []
    · ipureintro; exact ⟨He.1, He.2.2⟩
    iframe #
    ipureintro; exact He.2.1

theorem deleteCallOut_st (o : OpFull) (Q : KVState → IProp GF) (resp : Loc) (err : GoInterface) :
    deleteCallOut (delStOk o Q) resp err ⊢
      (⌜err = GoInterface.nil⌝ ∗ ∃ (m : DelRespM) (σ : KVState), client.delRespMsgK resp m ∗ Q σ ∗
        ⌜m.deleted = W64 ((rangeIn σ.kvs o).length : Int) ∧
          m.prevs = (if o.base.prevKV then rangeIn σ.kvs o else []) ∧
          m.hdr.revision = W64 ((kvOpStep (.deleteRange o) σ).rev : Int) ∧ kvRevFits (σ.rev + 1) ∧
          kvLogOk σ ∧ kvLogOk (kvOpStep (.deleteRange o) σ)⌝) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err) := by
  unfold deleteCallOut delStOk kvErr
  iintro (⟨%He, %m, Hm, %σ, HQ, %Hs⟩ | ⟨%He, #Hs, #Hc⟩)
  · ileft
    isplitl []
    · ipureintro; exact He
    iexists m, σ
    iframe Hm HQ
    ipureintro; exact Hs
  · iright
    isplitl []
    · ipureintro; exact ⟨He.1, He.2.2⟩
    iframe #
    ipureintro; exact He.2.1

theorem txnCallOut_st (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) (resp : Loc)
    (err : GoInterface) :
    txnCallOut (txnStOk γ t Q) resp err ⊢
      (⌜err = GoInterface.nil⌝ ∗ ∃ (m : TxnRespM) (σ : KVState), client.txnRespMsgK resp m ∗
        (if txn.txnReadonly t then
          (if txn.txnSerializable t then iprop(True) else iprop(□ Q σ)) else Q σ) ∗
        ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).1 ∧
          opRespsRel false (t.branch m.succeeded) (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.2 m.resps ∧
          m.hdr.revision = W64 ((if txn.txnReadonly t then σ.rev else
            (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1).rev : Nat) : Int) ∧
          kvRevFits σ.rev ∧ kvLogOk σ ∧
          (txn.txnReadonly t = false → kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1)) ∧
          ¬ txnRefusedAt t σ ∧
          (txn.txnReadonly t = false → txn.PathsLeaseOk σ.kvs σ.leases.ids (t.branch m.succeeded)) ∧
          txnRefusal t = none⌝ ∗
        txnRevLb γ t m) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err) := by
  unfold txnCallOut txnStOk kvErr
  iintro (⟨%He, %m, Hm, %σ, HQ, %Hs, #Hrv⟩ | ⟨%He, #Hs, #Hc⟩)
  · ileft
    isplitl []
    · ipureintro; exact He
    iexists m, σ
    iframe Hm HQ Hrv
    ipureintro; exact Hs
  · iright
    isplitl []
    · ipureintro; exact ⟨He.1, He.2.2⟩
    iframe #
    ipureintro; exact He.2.1

/-- **The `OpResponse` fields other than the op's own are nil** (`kv.Do` returns `OpResponse{get:
...}`, `OpResponse{put: ...}`, `OpResponse{del: ...}`, or `OpResponse{}` on an error; #100 GAP 3: what
`namespace.kvPrefix.Do`'s dispatch on `r.Get() != nil`, `r.Put() != nil`, ... needs). -/
def doOthersNil (o : OpFull) (r : go_etcd_io.etcd.client.v3.OpResponse) : Prop :=
  r.txn' = null ∧ (o.t = W64 1 ∨ r.get' = null) ∧ (o.t = W64 2 ∨ r.put' = null) ∧
    ((o.t ≠ W64 1 ∧ o.t ≠ W64 2) ∨ r.del' = null)

/-- **What `kv.Do` returns** for the `Op` `o`: a range's answer in the `get` field (an invalid
sort option is a client error, `rpctypes.ErrInvalidSortOption`), a put's in the `put` field, a
delete's in the `del` field (`rangeCallOut`, `putCallOut`, `deleteCallOut`, after
`ContextError`: a client error), the other fields nil (`doOthersNil`). -/
def doOut (o : OpFull) (Qp : PutRespM → IProp GF) (Qr : RangeRespM → IProp GF)
    (Qd : DelRespM → IProp GF) (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface) :
    IProp GF :=
  iprop(⌜doOthersNil o r⌝ ∗
    (if o.t = W64 1 then rangeCallOut Qr r.get' err
    else if o.t = W64 2 then putCallOut Qp r.put' err
    else deleteCallOut Qd r.del' err))

/-- `doOut` of a range: its `get` field's answer. -/
theorem doOut_get {o : OpFull} {Qp : PutRespM → IProp GF} {Qr : RangeRespM → IProp GF}
    {Qd : DelRespM → IProp GF} {r : go_etcd_io.etcd.client.v3.OpResponse} {err : GoInterface}
    (h : o.t = W64 1) : doOut o Qp Qr Qd r err ⊢ rangeCallOut Qr r.get' err := by
  unfold doOut; simp only [h, ↓reduceIte]
  iintro ⟨-, H⟩; iexact H

/-- `doOut` of a put: its `put` field's answer. -/
theorem doOut_put {o : OpFull} {Qp : PutRespM → IProp GF} {Qr : RangeRespM → IProp GF}
    {Qd : DelRespM → IProp GF} {r : go_etcd_io.etcd.client.v3.OpResponse} {err : GoInterface}
    (h : o.t = W64 2) : doOut o Qp Qr Qd r err ⊢ putCallOut Qp r.put' err := by
  unfold doOut; simp only [h, show (W64 2 = W64 1) = False by decide, ↓reduceIte]
  iintro ⟨-, H⟩; iexact H

/-- `doOut` of a delete: its `del` field's answer. -/
theorem doOut_del {o : OpFull} {Qp : PutRespM → IProp GF} {Qr : RangeRespM → IProp GF}
    {Qd : DelRespM → IProp GF} {r : go_etcd_io.etcd.client.v3.OpResponse} {err : GoInterface}
    (h : o.t = W64 3) : doOut o Qp Qr Qd r err ⊢ deleteCallOut Qd r.del' err := by
  unfold doOut; simp only [h, show (W64 3 = W64 1) = False by decide,
    show (W64 3 = W64 2) = False by decide, ↓reduceIte]
  iintro ⟨-, H⟩; iexact H

theorem doOut_mono (o : OpFull) (Qp Qp' : PutRespM → IProp GF) (Qr Qr' : RangeRespM → IProp GF)
    (Qd Qd' : DelRespM → IProp GF) (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface)
    (hr : o.t = W64 1 → ∀ m, Qr m ⊢ Qr' m) (hp : o.t = W64 2 → ∀ m, Qp m ⊢ Qp' m)
    (hd : o.t ≠ W64 1 → o.t ≠ W64 2 → ∀ m, Qd m ⊢ Qd' m) :
    doOut o Qp Qr Qd r err ⊢ doOut o Qp' Qr' Qd' r err := by
  unfold doOut
  apply sep_mono_right
  by_cases h1 : o.t = W64 1
  · simp only [h1, ↓reduceIte]
    exact rangeCallOut_mono _ _ _ _ (hr h1)
  · by_cases h2 : o.t = W64 2
    · simp only [h1, h2, ↓reduceIte]
      exact putCallOut_mono _ _ _ _ (hp h2)
    · simp only [h1, h2, ↓reduceIte]
      exact deleteCallOut_mono _ _ _ _ (hd h1 h2)

/-- **A builder's connection may be any of its `*kv`'s** (its `kv` field's, `txnKvIs`). -/
theorem txnObjAt_conn (tp api : Loc) (addr addr' : List GoString) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (b : TxnBuild) :
    txnObjAt tp addr ci cd b ∗ txnKvIs tp api ∗ kvObjAt api addr' ⊢ txnObjAt tp addr' ci cd b := by
  iintro ⟨Hobj, #Hkv, #Hk'⟩
  iunfold txnObjAt at Hobj
  icases Hobj with ⟨%Htp, %api0, %cosl, %csl, %ssl, %fsl, %cps, %sps, %fps, %iw, #Hkvf, -, Hrest⟩
  iunfold txnKvIs at Hkv
  icombine Hkvf Hkv gives %Heq
  subst Heq
  unfold txnObjAt
  isplitl []
  · ipureintro; exact Htp
  iexists api0, cosl, csl, ssl, fsl, cps, sps, fps, iw
  iframe Hkvf Hk' Hrest

/-- **A builder's `*kv` and its connection** (the auth plan's E3zc: what a metadata-indexed call's
precondition speaks of, `txn.Commit.wp_proofGeneric`). -/
theorem txnObjAt_kv (tp : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (b : TxnBuild) :
    txnObjAt tp addr ci cd b ⊢ ∃ api conn, txnKvIs tp api ∗ kvObjAtC api conn addr ∗
      txnObjAt tp addr ci cd b := by
  iintro Hobj
  iunfold txnObjAt at Hobj
  icases Hobj with ⟨%Htp, %api0, %cosl, %csl, %ssl, %fsl, %cps, %sps, %fps, %iw, #Hkvf, #Hk, Hrest⟩
  icases (kvObjAt_conn api0 addr).1 $$ Hk with ⟨%conn, #Hkc⟩
  iexists api0, conn
  isplitr
  · unfold txnKvIs; iexact Hkvf
  iframe Hkc
  unfold txnObjAt
  isplitl []
  · ipureintro; exact Htp
  iexists api0, cosl, csl, ssl, fsl, cps, sps, fps, iw
  iframe Hkvf Hrest
  iapply (kvObjAt_conn api0 addr).2
  iexists conn
  iexact Hkc

end abstract

section start_alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **A call's start at every member**: the committed index at least `0` and the floor `[]`, both
free. -/
theorem srvStart_alloc (ms : List (SrvAt GF)) :
    ⊢ |==> [∗list] x ∈ ms, srvStart (GF := GF) x := by
  induction ms with
  | nil => iintro; imodintro; iapply BigSepL.bigSepL_nil.2; itrivial
  | cons x ms ih =>
    iintro
    imod monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) x.E.γs.slog with #HF0
    imod monoNatLbOwn_0 (GF := GF) x.γr.committed with #Hc0
    imod ih with #Hr
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe Hr
    iunfold srvStart
    iunfold srvApi.kvLogLb
    iframe HF0
    iunfold committedAtLeast; ileft
    iExactEq Hc0; rfl

end start_alloc


/-! ## The client's view: one KV in registry form (stage A of the single client spec, 2026-11-27)

**`isKv api γ dup`** (persistent) is what the specs of the `*kv`'s calls take: the `*kv` `api`
over a connection to the endpoints `addrs` (`kvObjAt`), at each endpoint etcd's KV methods
registered at the specs that name no member (`kvRegsV`: `etcdPutSpecV γ`, ...: the caller's update
at `γ`, the reply's fields as the client's reply facts, `putStOkV`, ...; `Compact` on a compacting
cluster), and, unless `dup`, no endpoint refusing a write (`kvDupNR`, `kvWriteNR`, D29: a write is
delivered at most once): at every
endpoint, flagged entries for `Put`, `DeleteRange` and `Txn` (`isGrpcRpcsNR`; stage B′, 2026-11-28: what an
auth-off member's table gives across machines). It names no member and no heap but the client's own, so a remote member can supply
it: a registration is a fact of the service table at the address (`isGrpcRpcMd`).

A member serving etcd's auth-off specs at its own names (`kvRegsAt`) registers the view's
(`kvRegsV_of_regsAt`: `isGrpcRpcMd_mono_upd` at `etcdPutSpecV_E`, `etcdTxnSpecV_E`, ...: the floor `[]` and the
committed index `0` are free, `srvStart_free`, the update at `γ` is the member's at names of the
same KV, `kvSame`, and the member's reply says what the client's reply facts say, `putAns_stV`,
..., with the store's receipts bounded, `receiptBound GF ≤ 2 ^ 62`). The specs' proofs are the
generic ones (`kv.Do.wp_proofGeneric`, ...) at the view specs. -/

section viewHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS
open go_etcd_io.etcd.cache.v3 (kvRefusalDescs keyNotFoundDesc)

/-- `putStOk` over the global ghost state, the put not refused at `σ` (T2; `putAns_stV`, `putStOkV_K`). -/
def putStOkV (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) (m : PutRespM) : IProp GF :=
  iprop(∃ σ : KVState, Q σ ∗ ⌜m.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧
    m.prev = (if o.base.prevKV then (σ.store.lookup o.key).map (KVRec.toKv o.key) else none) ∧
    kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧ kvLogOk (kvOpStep (.put o) σ) ∧ ¬ putRefusedAt o σ⌝ ∗
    kvRevLb γ m.hdr.revision)

/-- `rangeStOk` over the global ghost state (`rangeStOk_V`, `rangeStOkV_K`). -/
def rangeStOkV (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) (m : RangeRespM) : IProp GF :=
  iprop(∃ σ : KVState, (if o.base.serializable then iprop(kvPast γ σ) else iprop(□ Q σ)) ∗
    ⌜sint.Z o.base.rev ≤ (σ.rev : Int) ∧
      txn.srvRangeOk o (σ.at (σ.readRev o.base.rev)).kvs m.kvs m.more ∧
      m.count = txn.srvCount o (σ.at (σ.readRev o.base.rev)).kvs true ∧
      m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev ∧ kvLogOk σ⌝)

/-- `delStOk` over the global ghost state (`delStOk_V`, `delStOkV_K`). -/
def delStOkV (o : OpFull) (Q : KVState → IProp GF) (m : DelRespM) : IProp GF :=
  iprop(∃ σ : KVState, Q σ ∗ ⌜m.deleted = W64 ((rangeIn σ.kvs o).length : Int) ∧
    m.prevs = (if o.base.prevKV then rangeIn σ.kvs o else []) ∧
    m.hdr.revision = W64 ((kvOpStep (.deleteRange o) σ).rev : Int) ∧ kvRevFits (σ.rev + 1) ∧
    kvLogOk σ ∧ kvLogOk (kvOpStep (.deleteRange o) σ)⌝)

/-- `txnStOk` over the global ghost state, the transaction not refused at `σ` and its leases live (T3; `txnAns_stV`,
`txnStOkV_K`). -/
def txnStOkV (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) (m : TxnRespM) : IProp GF :=
  iprop(∃ σ : KVState,
    (if txn.txnReadonly t then
      (if txn.txnSerializable t then iprop(True) else iprop(□ Q σ)) else Q σ) ∗
    ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).1 ∧
      opRespsRel false (t.branch m.succeeded)
        (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.2 m.resps ∧
      m.hdr.revision = W64 ((if txn.txnReadonly t then σ.rev else
        (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1).rev : Nat) : Int) ∧
      kvRevFits σ.rev ∧ kvLogOk σ ∧
      (txn.txnReadonly t = false → kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1)) ∧
      ¬ txnRefusedAt t σ ∧
      (txn.txnReadonly t = false → txn.PathsLeaseOk σ.kvs σ.leases.ids (t.branch m.succeeded))⌝ ∗
    txnRevLb γ t m)

/-- `rangeUpdK` over the global ghost state (`rangeUpdK_V`). -/
def rangeUpdKV (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜Q = fun _ => iprop(True)⌝ ∨ (⌜o.base.serializable = false⌝ ∗ kvReadAu γ Q))

instance rangeUpdKV_persistent (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) :
    Persistent (rangeUpdKV γ o Q) := by
  unfold rangeUpdKV; infer_instance

/-- `txnUpdK` over the global ghost state (`txnUpdK_V`, `txnUpdKV_K`). -/
def txnUpdKV (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
    (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu γ Q) ∨
    (⌜txn.txnReadonly t = false ∧ txn.txnPlainK t⌝ ∗ kvOpAu1 γ (.txn t) Q))

/-- **etcd's `Put` at the view** (the KV names `γk`; any metadata): a caller asking a put with no
lease, with its update at `γk` fired at most once (`kvOpAu1`), gets a reply `m` with `putStOkV`;
(T2, kvscw #84) the error outcome at every description but the KV refusals' (`kvRefusalDescs`), at
key-not-found's only with the update fired at a state where the put is refused (`putRefusedAt`), the
reply and that refusal alternatives (`∧`). -/
def etcdPutSpecV (γk : KVNames) :
    GrpcMd → OpFull → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) =>
  iprop((□ ∀ d, ⌜d ∉ kvRefusalDescs⌝ → Ψe d) ∗ ∃ Q : KVState → IProp GF, ⌜o.leaseID = W64 0⌝ ∗
    kvOpAu1 γk (.put o) Q ∗
    ((∀ m : PutRespM, putStOkV γk o Q m -∗ Φ m) ∧
     ((∃ σ : KVState, Q σ ∗ ⌜putRefusedAt o σ⌝) -∗ Ψe keyNotFoundDesc)))

/-- **etcd's `Range` at the view**: a caller with a read update at `γk` or none (`rangeUpdKV`)
gets a reply `m` with `rangeStOkV`. The error outcome (GAP-1, future half, `notes/axiom-review/k8s-rangeerr-packet.md`,
reviewed in `notes/axiom-review/k8s-rangeerr-review.md`, 2026-11-28): at every description when the request's
check refuses it (`v3rpc.rangeCheck`, as `etcdRangeSpecEW`). Otherwise the read excludes the three KV
refusal descriptions (`kvRefusalDescs`) and constrains two mvcc errors. It allows the future revision
description (`futureRevDesc`) only with the read's update fired at a state below the
revision asked; at the compacted one's (`compactedDesc`; compacted half, form C1, review §"Compacted half",
2026-11-30) only with the update fired at a state `σ` and a compaction revision `crev ≤ σ.rev` with the
revision asked at most `σ.rev` and the revision read (`rangeRev`) below `crev`. A request at revision `0` or
below reads at `W64 σ.rev`, so the arm excludes it only when the fired state's revision is below `2^63` (e.g.
when `Q` carries `kvRoom σ`, as a linearized read's update can); `W64 σ.rev` wraps for `σ.rev ≥ 2^63`, where
the premise holds with `crev = 0` for every request (review `notes/axiom-review/k8s-rangeerr-packet.md` §7.9,
finding F1: the arm then claims less, never more). The two error arms are alternatives (`∧`): one call
answers one error. (With a serializable request `rangeUpdKV` forces `Q = True`: the arms then say only that
some state is below the revision asked, or the compacted premise for some `σ`, nothing linearized: by F1 the
compacted arm then says nothing.)

The Go behind the arm (etcd fork at `etc/goose.py`'s pin `18ab647b0`): `server/storage/mvcc/kvstore_txn.go:73-77`
(`rangeKeys`) returns `ErrFutureRev` iff `ro.Rev > curRev`, `curRev` the read transaction's `currentRev`
(`kvstore_txn.go:47-63`); it is the only producer of the description on `KV/Range` (the others answer
`HashKV`, `Compact`, `Txn`'s `checkRange`, the corruption checker, the client's watch). `v3rpc/key.go:48-56`,
`v3rpc/util.go:46` map it to `rpctypes.ErrGRPCFutureRev` (`api/v3rpc/rpctypes/error.go:33`, `codes.OutOfRange`:
the client's `isSafeRetryImmutableRPC`, `client/v3/retry.go:54-73`, does not retry it). A linearizable read
(`EtcdServer.Range`, `server/etcdserver/v3_server.go:139-145`) first waits for a read index confirmed by the
leader after the request arrived, and for the member to apply up to it (`read/read.go:74-137`), so `curRev` is
the cluster's revision at a point of the request's window. The compacted arm: `rangeKeys`
(`kvstore_txn.go:78-83`) sets `rev = curRev` for `ro.Rev <= 0` and answers `ErrCompacted` iff
`rev < tr.s.compactMainRev`, after the future check (so `ro.Rev ≤ curRev`); `compactMainRev ≤ curRev` during the
read, since `store.Read` holds `s.mu` shared until `End` (`kvstore_txn.go:47-63,161-164`) and `Compact` sets
`compactMainRev` under `s.mu.Lock` only after `updateCompactRev` refused `rev > currentRev` (`kvstore.go:204-211,
272-281`); `restore` raises `currentRev` to `compactMainRev` (`kvstore.go:367-385`). It is the only producer of
`ErrCompacted` on `KV/Range` (`v3rpc/util.go:45`, `rpctypes.ErrGRPCCompacted`, `codes.OutOfRange`, not retried).
The proofs `etcdRangeSpecV_E` and `etcdRangeSpecV_M` use `rangeErrReply_futureV` and
`rangeErrReply_compactedV`. The bound on `crev` follows from mvcc's reachable states
(`txn.reach_crev`, through `rangeErrAt` and `rangeErrReply`). The distributed server uses
`etcdRangeSpecV_M` in `etcd_rangeRunNRV` (`KvNRRangeLinked.lean`), which supplies the Range
entry of `Serve_dist.kvNRim_law_of` (`ServeKvNRLinked.lean`). -/
def etcdRangeSpecV (γk : KVNames) :
    GrpcMd → OpFull → (RangeRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ (o : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((⌜v3rpc.rangeCheck o ≠ none⌝ -∗ □ ∀ d, Ψe d) ∗
      (□ ∀ d, ⌜d ≠ go_etcd_io.etcd.cache.v3.futureRevDesc⌝ →
        ⌜d ≠ go_etcd_io.etcd.cache.v3.compactedDesc⌝ → ⌜d ∉ kvRefusalDescs⌝ → Ψe d) ∗
      ∃ Q : KVState → IProp GF, rangeUpdKV γk o Q ∗
        (((∃ σ : KVState, □ Q σ ∗ ⌜(σ.rev : Int) < sint.Z o.base.rev⌝) -∗
            Ψe go_etcd_io.etcd.cache.v3.futureRevDesc) ∧
          ((∃ (σ : KVState) (crev : Int), □ Q σ ∗
              ⌜crev ≤ (σ.rev : Int) ∧ sint.Z o.base.rev ≤ (σ.rev : Int) ∧
                sint.Z (mvcc.rangeRev (W64 (σ.rev : Int)) o.base.rev) < crev⌝) -∗
            Ψe go_etcd_io.etcd.cache.v3.compactedDesc)) ∗
        ∀ m : RangeRespM, rangeStOkV γk o Q m -∗ Φ m)

theorem etcdRangeSpecV_mono (γk : KVNames) (md : GrpcMd) (o : OpFull) (Φ Φ' : RangeRespM → IProp GF)
    (Ψe : GoString → IProp GF) :
    ⊢ (∀ m, Φ m -∗ Φ' m) -∗ etcdRangeSpecV γk md o Φ Ψe -∗ etcdRangeSpecV γk md o Φ' Ψe := by
  unfold etcdRangeSpecV
  iintro Hw ⟨H1, H2, %Q, H3, H4, H5⟩
  iframe H1 H2
  iexists Q
  iframe H3 H4
  iintro %m Hm
  iapply Hw
  iapply H5 $$ Hm

/-- **etcd's `Range` at the view, of a member with the floor `fl`** (#102 item 9, 2026-12-22): `etcdRangeSpecV`'s,
where a caller that knows `fl n` (the member has served a KV log of `n` entries, in this run of its process or an
earlier one) also learns that the reply's revision is at least that log's, `n - 1`. It matters for a serializable
read, whose state is otherwise any the member's store has held: nothing else bounds its age. -/
def etcdRangeSpecVF (γk : KVNames) (fl : Nat → IProp GF) :
    GrpcMd → OpFull → (RangeRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ n : Nat, (⌜n = 0⌝ ∨ fl n) ∗
      etcdRangeSpecV γk md o (fun m => iprop(⌜(n : Int) ≤ sint.Z m.hdr.revision + 1⌝ -∗ Φ m)) Ψe)

theorem etcdRangeSpecV_VF (γk : KVNames) (fl : Nat → IProp GF) :
    ∀ md o Φ Ψe, etcdRangeSpecV (GF := GF) γk md o Φ Ψe ⊢ etcdRangeSpecVF γk fl md o Φ Ψe := by
  intro md o Φ Ψe
  iintro H
  unfold etcdRangeSpecVF
  iexists 0
  isplitr
  · ileft; ipureintro; rfl
  iapply (etcdRangeSpecV_mono γk md o Φ _ Ψe) $$ [] H
  iintro %m H -; iexact H

/-- **etcd's `DeleteRange` at the view**: a caller asking a delete, with its update at `γk` fired at most once, gets a reply `m` with `delStOkV`; the error outcome at
every description. -/
def etcdDeleteSpecV (γk : KVNames) :
    GrpcMd → OpFull → (DelRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ (o : OpFull) (Φ : DelRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : KVState → IProp GF,
      kvOpAu1 γk (.deleteRange o) Q ∗ ∀ m : DelRespM, delStOkV o Q m -∗ Φ m)

/-- **etcd's `Txn` at the view** (T3, kvscw #84): a transaction the handler's check refuses
(`txnRefusal`) is answered at its error's description, with no update; otherwise a caller asking a
transaction of the nested shape (`txnNestOk`) within protobuf's recursion limit (`txnDepthOk`), a
read-only one within the txn package's model, with its update at `γk` (`txnUpdKV`), gets a reply `m`
with `txnStOkV`; the error outcome at every description but the KV refusals' (`kvRefusalDescs`), at
key-not-found's only with the update fired at a state where the transaction is refused
(`txnRefusedAt`), the reply and that refusal alternatives (`∧`). -/
def etcdTxnSpecV (γk : KVNames) :
    GrpcMd → TxnModel → (TxnRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) =>
  match txnRefusal t with
  | some e => iprop((□ ∀ d, ⌜d ∉ kvRefusalDescs⌝ → Ψe d) ∗ Ψe e.desc)
  | none =>
    iprop((□ ∀ d, ⌜d ∉ kvRefusalDescs⌝ → Ψe d) ∗
      ⌜txnNestOk t ∧ txnDepthOk t ∧ (txn.txnReadonly t = true → txnModelIn t)⌝ ∗
      ∃ Q : KVState → IProp GF, txnUpdKV γk t Q ∗
        ((∀ m : TxnRespM, txnStOkV γk t Q m -∗ Φ m) ∧
         ((∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt t σ⌝) -∗ Ψe keyNotFoundDesc)))

/-- **etcd's `Compact` at the view**: a caller asking a compaction, not physical, at a revision
past `0` at least the cluster's retention behind one the KV has reached, on a compacting cluster,
gets a reply; the error outcome at every description. -/
def etcdCompactSpecV (γk : KVNames) :
    GrpcMd → CompactReqM → (CompactRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ (o : CompactReqM) (Φ : CompactRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ⌜1 ≤ sint.Z o.revision ∧ o.physical = false⌝ ∗
      kvRevLbZ γk (sint.Z o.revision + γk.cret) ∗ ∀ m : CompactRespM, Φ m)

/-- **`etcdPutSpecV` within the cluster's workload `wl`** (FIT (A) step 2, #81): the put within `wl`. At
`none`, `etcdPutSpecV` (`etcdPutSpecVW_none`). -/
def etcdPutSpecVW (γk : KVNames) (wl : Option KVWl) :
    GrpcMd → OpFull → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(⌜KVOp.inWO wl (.put o)⌝ ∗ etcdPutSpecV γk md o Φ Ψe)

theorem etcdPutSpecVW_none (γk : KVNames) md o Φ Ψe :
    etcdPutSpecV (GF := GF) γk md o Φ Ψe ⊢ etcdPutSpecVW γk none md o Φ Ψe := by
  iintro H; unfold etcdPutSpecVW; iframe H; ipureintro; exact KVOp.inWO_none _

/-- **`etcdDeleteSpecV` within the cluster's workload `wl`** (FIT (A), #81 7457510385): the delete within
`wl`. At `none`, `etcdDeleteSpecV` (`etcdDeleteSpecVW_none`). -/
def etcdDeleteSpecVW (γk : KVNames) (wl : Option KVWl) :
    GrpcMd → OpFull → (DelRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : DelRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(⌜KVOp.inWO wl (.deleteRange o)⌝ ∗ etcdDeleteSpecV γk md o Φ Ψe)

theorem etcdDeleteSpecVW_none (γk : KVNames) md o Φ Ψe :
    etcdDeleteSpecV (GF := GF) γk md o Φ Ψe ⊢ etcdDeleteSpecVW γk none md o Φ Ψe := by
  iintro H; unfold etcdDeleteSpecVW; iframe H; ipureintro; exact KVOp.inWO_none _

/-- **`etcdTxnSpecV` within the cluster's workload `wl`** (FIT (A) step 2, #81): a writing transaction's
writes within `wl`. At `none`, `etcdTxnSpecV` (`etcdTxnSpecVW_none`). -/
def etcdTxnSpecVW (γk : KVNames) (wl : Option KVWl) :
    GrpcMd → TxnModel → (TxnRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(⌜txn.txnReadonly t = false → KVOp.inWO wl (.txn t)⌝ ∗ etcdTxnSpecV γk md t Φ Ψe)

theorem etcdTxnSpecVW_none (γk : KVNames) md t Φ Ψe :
    etcdTxnSpecV (GF := GF) γk md t Φ Ψe ⊢ etcdTxnSpecVW γk none md t Φ Ψe := by
  iintro H; unfold etcdTxnSpecVW; iframe H; ipureintro; exact fun _ => KVOp.inWO_none _

end viewHF

section viewEq
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem rangeStOk_V (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) (m : RangeRespM) :
    rangeStOk γ o Q m ⊢ rangeStOkV γ o Q m := .rfl

theorem delStOk_V (o : OpFull) (Q : KVState → IProp GF) (m : DelRespM) :
    delStOk o Q m ⊢ delStOkV o Q m := .rfl

theorem txnUpdKV_K (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) :
    txnUpdKV γ t Q ⊢ txnUpdK γ t Q := .rfl

theorem putStOkV_K (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) (m : PutRespM) :
    putStOkV γ o Q m ⊢ putStOk γ o Q m := by
  unfold putStOkV putStOk
  iintro ⟨%σ, HQ, %Hp, #Hr⟩
  iexists σ
  iframe HQ Hr
  ipureintro
  exact Hp

/-- Some member's put reply says what `putStOkV` says (until 2026-12-06 also `putAns_st`), and the put not refused at the
state it fired at (an applied put found the key it needs, `kvs_put_applied_found`). -/
theorem putAns_stV (hrb : receiptBound GF ≤ 2 ^ 62) (ms : List (SrvAt GF)) (γ : KVNames)
    (hn : ∀ x ∈ ms, kvSame x.γr.kv γ) (F : mvcc.Log)
    (o : OpFull) (Q : KVState → IProp GF)
    (m : PutRespM) : putAns ms F o Q m ⊢ putStOkV γ o Q m := by
  unfold putAns putStOkV
  iintro ⟨%x, %hx, H, #Hrv⟩
  ihave #Hrv' := kvRevLb_same x.γr.kv γ (hn x hx) m.hdr.revision $$ Hrv
  iframe Hrv'
  iunfold putReplied at H
  icases H with ⟨%hm, %y, %y', %l, %skip, %Hp, #Hc, -, -, %Hk, ⟨%lt, -, HQ⟩⟩
  ihave %Hl0 := srvLogCert_logOk _ _ hrb $$ Hc
  have Hl := And.intro Hl0.1 (And.intro Hl0.2.1 (And.intro Hl0.2.2 Hk))
  obtain ⟨hst, hrev, -, -, hprev, -, hlen, hb⟩ := Hp
  have hfound := kvs_put_applied_found o hm y y' l skip hst
  have hne : y.log ≠ [] := by intro he; rw [he] at hlen; simp at hlen
  iexists kvStateOf y.log lt
  iframe HQ
  ipureintro
  refine ⟨?_, ?_, ?_, kvLogOk_of_step hst hlen Hl, ?_, ?_⟩
  · rw [hrev, kvStateOf_rev_succ _ hlen]
  · rw [hprev, ← findKey_kvs, ← kvStateOf_kvs]; rfl
  · unfold kvRevFits; rw [kvStateOf_rev]; omega
  · -- (D48) the state after the put: the log after it
    have hlog := kvs_put_applied_log o hm y y' l skip hst
    simp only [kvOpStep]
    split
    · exact kvLogOk_of_step hst hlen Hl
    split
    · exact kvLogOk_of_step hst hlen Hl
    · rw [kvStateOf_kvs]
      refine kvLogOk_commit _ ?_ hne Hl
      rw [hlog, mvcc.commitLog, if_neg (List.cons_ne_nil _ _)]
      exact List.prefix_refl _
  · rintro ⟨h1, h2⟩
    have h3 := hfound h1
    rw [kvStateOf_kvs, Option.isNone_iff_eq_none] at h2
    rw [h2] at h3
    simp at h3

theorem rangeStOkV_K (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) (m : RangeRespM) :
    rangeStOkV γ o Q m ⊢ rangeStOk γ o Q m := .rfl

theorem delStOkV_K (o : OpFull) (Q : KVState → IProp GF) (m : DelRespM) :
    delStOkV o Q m ⊢ delStOk o Q m := .rfl

theorem txnStOkV_K (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) (m : TxnRespM)
    (hr : txnRefusal t = none) :
    txnStOkV γ t Q m ⊢ txnStOk γ t Q m := by
  unfold txnStOkV txnStOk
  iintro ⟨%σ, HQ, %Hp, #Hr⟩
  iexists σ
  iframe HQ Hr
  ipureintro
  exact ⟨Hp.1, Hp.2.1, Hp.2.2.1, Hp.2.2.2.1, Hp.2.2.2.2.1, Hp.2.2.2.2.2.1, Hp.2.2.2.2.2.2.1,
    Hp.2.2.2.2.2.2.2, hr⟩

/-- Some member's transaction reply says what `txnStOkV` says (until 2026-12-06 also `txnAns_st`), and the transaction not
refused at the state it fired at (an applied transaction's taken branch found the keys its flagged puts
need, `kvs_txn_applied_paths`; a read-only one is never refused). -/
theorem txnAns_stV (hrb : receiptBound GF ≤ 2 ^ 62) (ms : List (SrvAt GF)) (γ : KVNames)
    (hn : ∀ x ∈ ms, kvSame x.γr.kv γ) (c : w64)
    (F : mvcc.Log) (t : TxnModel)
    (Q : KVState → IProp GF) (m : TxnRespM) :
    txnAns ms c F t Q m ⊢ txnStOkV γ t Q m := by
  unfold txnAns txnStOkV
  iintro ⟨%x, %hx, H, #Hrv⟩
  ihave #Hrv' := txnRevLb_same x.γr.kv γ (hn x hx) t m $$ Hrv
  unfold txnReplied
  cases hro : txn.txnReadonly t
  · -- writing
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases H with ⟨%tw, %hm, %rq', %t', %y, %y', %l, %skip, %Hp, #Hc, -, -, %Hk, ⟨%lt, %Hlt, HQ⟩⟩
    ihave %Hl0 := srvLogCert_logOk _ _ hrb $$ Hc
    have Hl := And.intro Hl0.1 (And.intro Hl0.2.1 (And.intro Hl0.2.2 Hk))
    obtain ⟨htw, hw, ht', Hz, hst, hrev, -, -, -, hlen, hb4, hok, hrel, hsk⟩ := Hp
    have hlog := kvs_txn_applied_log _ _ hm rq' y y' l skip hw ht' hst
    have hpaths := kvs_txn_applied_paths _ _ hm rq' y y' l skip hw ht' hst
    have hleases := kvs_txn_applied_leases _ _ hm rq' y y' l skip lt.ids hw ht' hst Hlt.2
    have ht : t' = t := Hz
    subst ht hsk
    have hne : y.log ≠ [] := by intro he; rw [he] at hlen; simp at hlen
    have hr : ((kvStateOf y.log lt).rev + 1 : Nat) = y.log.length := kvStateOf_rev_succ _ hlen
    have hs := kvStateOf_kvs y.log (lt := lt)
    iexists kvStateOf y.log lt
    iframe HQ Hrv'
    ipureintro
    rw [hr, hs]
    refine ⟨hok, hrel, ?_, ?_, kvLogOk_of_step hst hlen Hl, fun _ => ?_, ?_, fun _ => ?_⟩
    · rw [hrev, ← hs, kvStateOf_commit_rev _ _ hlen]
    · unfold kvRevFits; rw [kvStateOf_rev]; omega
    · -- (D48) the state after the transaction: the log after it
      refine kvLogOk_commit _ ?_ hne Hl
      rw [hlog]; try exact List.prefix_refl _
    · rintro ⟨-, h⟩
      rw [hs] at h
      exact h hpaths
    · -- (2026-12-09) the taken path's leases live at the table `lt`
      rw [hok]
      exact hleases
  · -- read-only
    simp only [↓reduceIte]
    icases H with ⟨%log, #Hc, %Hk, %Hp, -, HQ⟩
    ihave ⟨%lt, HQ⟩ : iprop(∃ lt : LeaseTable,
        if txn.txnSerializable t then iprop(True) else □ Q (kvStateOf log lt)) $$ [HQ]
    · cases hser : txn.txnSerializable t
      · simp only [hser, Bool.false_eq_true, ↓reduceIte]
        icases HQ with ⟨%lt, -, #HQ⟩; iexists lt; iexact HQ
      · iexists []; simp only [↓reduceIte]; itrivial
    ihave %Hl := srvLogCert_logOk _ _ hrb $$ Hc
    obtain ⟨hlen, hb3, -, hrev, -, -, hok, hrel⟩ := Hp
    have hr : ((kvStateOf log lt).rev + 1 : Nat) = log.length := kvStateOf_rev_succ _ hlen
    have hs := kvStateOf_kvs log (lt := lt)
    iexists kvStateOf log lt
    iframe HQ Hrv'
    ipureintro
    rw [hr, hs]
    refine ⟨hok, hrel, ?_, ?_, kvLogOk_of log Hl.1 Hl.2.2 Hl.2.1
      (by intro he; rw [he] at hlen; simp at hlen) Hk, fun h => (by cases h), ?_,
      fun h => (by cases h)⟩
    · rw [hrev, kvStateOf_rev]
      congr 1
      omega
    · unfold kvRevFits; rw [kvStateOf_rev]; omega
    · rintro ⟨h, -⟩
      rw [hro] at h
      cases h

theorem rangeUpdK_V (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) :
    rangeUpdK γ o Q ⊢ rangeUpdKV γ o Q := .rfl

theorem txnUpdK_V (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) :
    txnUpdK γ t Q ⊢ txnUpdKV γ t Q := .rfl

end viewEq

section view
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **etcd's KV methods at the endpoint `a`, at the view** (persistent): `Put`, `Range`,
`DeleteRange` and `Txn` registered at the specs at the KV `γ` (`etcdPutSpecV γ`, ...), and on a
compacting cluster (`γ.cmp`) `Compact`. -/
def kvRegsV (a : GoString) (γ : KVNames) : IProp GF :=
  iprop(isGrpcRpcMd (Req := pbPutRequest) (Rep := pbPutResponse) a go!"/etcdserverpb.KV/Put"
      (etcdPutSpecV γ) ∗
    isGrpcRpcMd (Req := pbRangeRequest) (Rep := pbRangeResponse) a go!"/etcdserverpb.KV/Range"
      (etcdRangeSpecV γ) ∗
    isGrpcRpcMd (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse) a
      go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecV γ) ∗
    isGrpcRpcMd (Req := pbTxnRequest) (Rep := pbTxnResponse) a go!"/etcdserverpb.KV/Txn"
      (etcdTxnSpecV γ) ∗
    isGrpcRpcMd (Req := pbCompactionRequest) (Rep := pbCompactionResponse) a
      go!"/etcdserverpb.KV/Compact" (etcdCompactSpecV γ))

instance kvRegsV_persistent (a : GoString) (γ : KVNames) : Persistent (kvRegsV (GF := GF) a γ) := by
  have := isGrpcRpcMd_persistent (Req := pbPutRequest (GF := GF)) (Rep := pbPutResponse (GF := GF)) a
    go!"/etcdserverpb.KV/Put" (etcdPutSpecV (GF := GF) γ)
  have := isGrpcRpcMd_persistent (Req := pbRangeRequest (GF := GF)) (Rep := pbRangeResponse (GF := GF)) a
    go!"/etcdserverpb.KV/Range" (etcdRangeSpecV (GF := GF) γ)
  have := isGrpcRpcMd_persistent (Req := pbDeleteRangeRequest (GF := GF)) (Rep := pbDeleteRangeResponse (GF := GF)) a
    go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecV (GF := GF) γ)
  have := isGrpcRpcMd_persistent (Req := pbTxnRequest (GF := GF)) (Rep := pbTxnResponse (GF := GF)) a
    go!"/etcdserverpb.KV/Txn" (etcdTxnSpecV (GF := GF) γ)
  have := isGrpcRpcMd_persistent (Req := pbCompactionRequest (GF := GF)) (Rep := pbCompactionResponse (GF := GF)) a
    go!"/etcdserverpb.KV/Compact" (etcdCompactSpecV (GF := GF) γ)
  unfold kvRegsV; infer_instance

/-- **The `*kv` `api` is a client of etcd's KV `γ`** (persistent; see the section header). -/
def isKv (api : Loc) (γ : KVNames) (dup : Bool) : IProp GF :=
  iprop(∃ addrs : List GoString, kvObjAt api addrs ∗ ([∗list] a ∈ addrs, kvRegsV a γ) ∗
    kvDupNR dup addrs)

instance isKv_persistent (api : Loc) (γ : KVNames) (dup : Bool) :
    Persistent (isKv (GF := GF) api γ dup) := by
  unfold isKv; infer_instance

/-- **`kvRegsV` within the cluster's workload `wl`** (persistent; FIT (A) step 2, #81): `Put`, `DeleteRange`
(#81 7457510385) and `Txn` at their view specs within `wl` (`etcdPutSpecVW`, `etcdDeleteSpecVW`,
`etcdTxnSpecVW`). At `none`, `kvRegsV` (`kvRegsVW_none`). (Its
`Compact` at any compaction mode, as `kvRegsV`'s since the `cmp` removal's Stage B.) -/
def kvRegsVW (a : GoString) (γ : KVNames) (wl : Option KVWl) : IProp GF :=
  iprop(isGrpcRpcMd (Req := pbPutRequest) (Rep := pbPutResponse) a go!"/etcdserverpb.KV/Put"
      (etcdPutSpecVW γ wl) ∗
    isGrpcRpcMd (Req := pbRangeRequest) (Rep := pbRangeResponse) a go!"/etcdserverpb.KV/Range"
      (etcdRangeSpecV γ) ∗
    isGrpcRpcMd (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse) a
      go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecVW γ wl) ∗
    isGrpcRpcMd (Req := pbTxnRequest) (Rep := pbTxnResponse) a go!"/etcdserverpb.KV/Txn"
      (etcdTxnSpecVW γ wl) ∗
    isGrpcRpcMd (Req := pbCompactionRequest) (Rep := pbCompactionResponse) a
      go!"/etcdserverpb.KV/Compact" (etcdCompactSpecV γ))

instance kvRegsVW_persistent (a : GoString) (γ : KVNames) (wl : Option KVWl) :
    Persistent (kvRegsVW (GF := GF) a γ wl) := by
  have := isGrpcRpcMd_persistent (Req := pbPutRequest (GF := GF)) (Rep := pbPutResponse (GF := GF)) a
    go!"/etcdserverpb.KV/Put" (etcdPutSpecVW (GF := GF) γ wl)
  have := isGrpcRpcMd_persistent (Req := pbRangeRequest (GF := GF)) (Rep := pbRangeResponse (GF := GF)) a
    go!"/etcdserverpb.KV/Range" (etcdRangeSpecV (GF := GF) γ)
  have := isGrpcRpcMd_persistent (Req := pbDeleteRangeRequest (GF := GF)) (Rep := pbDeleteRangeResponse (GF := GF)) a
    go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecVW (GF := GF) γ wl)
  have := isGrpcRpcMd_persistent (Req := pbTxnRequest (GF := GF)) (Rep := pbTxnResponse (GF := GF)) a
    go!"/etcdserverpb.KV/Txn" (etcdTxnSpecVW (GF := GF) γ wl)
  have := isGrpcRpcMd_persistent (Req := pbCompactionRequest (GF := GF)) (Rep := pbCompactionResponse (GF := GF)) a
    go!"/etcdserverpb.KV/Compact" (etcdCompactSpecV (GF := GF) γ)
  unfold kvRegsVW; infer_instance

theorem kvRegsVW_none (a : GoString) (γ : KVNames) : kvRegsVW (GF := GF) a γ none ⊢ kvRegsV a γ := by
  iintro #H
  iunfold kvRegsVW at H
  icases H with ⟨#H1, #H2, #H3, #H4, #H5⟩
  unfold kvRegsV
  iframe #
  isplitl []
  · iapply (isGrpcRpcMd_mono (Req := pbPutRequest) (Rep := pbPutResponse) _ _ _ _ (etcdPutSpecVW_none γ)) $$ H1
  isplitl []
  · iapply (isGrpcRpcMd_mono (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse) _ _ _ _
      (etcdDeleteSpecVW_none γ)) $$ H3
  iapply (isGrpcRpcMd_mono (Req := pbTxnRequest) (Rep := pbTxnResponse) _ _ _ _ (etcdTxnSpecVW_none γ)) $$ H4

/-- **`isKv` within the cluster's workload `wl`** (persistent; FIT (A) step 2, #81): the endpoints'
registrations within `wl` (`kvRegsVW`). At `none`, `isKv` (`isKvW_none`). -/
def isKvW (api : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool) : IProp GF :=
  iprop(∃ addrs : List GoString, kvObjAt api addrs ∗ ([∗list] a ∈ addrs, kvRegsVW a γ wl) ∗
    kvDupNR dup addrs)

instance isKvW_persistent (api : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    Persistent (isKvW (GF := GF) api γ wl dup) := by
  unfold isKvW; infer_instance

/-- **A client of the members' unrestricted registrations is one within any `wl`** (a handler serving every
request serves those within `wl`): what lets `isKv`'s holders call the bounded client specs (at `none`). -/
theorem isKv_W (api : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    isKv (GF := GF) api γ dup ⊢ isKvW api γ wl dup := by
  iintro #H
  iunfold isKv at H
  icases H with ⟨%addrs, #Ho, #Hr, #Hd⟩
  unfold isKvW
  iexists addrs
  iframe #
  iapply BigSepL.bigSepL_mono ?_ $$ Hr
  intro _ a _
  iintro #H
  iunfold kvRegsV at H
  icases H with ⟨#H1, #H2, #H3, #H4, #H5⟩
  unfold kvRegsVW
  iframe #
  isplitl []
  · have hp : ∀ md o Φ Ψe, etcdPutSpecVW (GF := GF) γ wl md o Φ Ψe ⊢ etcdPutSpecV γ md o Φ Ψe := by
      intro md o Φ Ψe; unfold etcdPutSpecVW; iintro ⟨-, H⟩; iexact H
    iapply (isGrpcRpcMd_mono (Req := pbPutRequest) (Rep := pbPutResponse) _ _ _ _ hp) $$ H1
  isplitl []
  · have hd : ∀ md o Φ Ψe, etcdDeleteSpecVW (GF := GF) γ wl md o Φ Ψe ⊢ etcdDeleteSpecV γ md o Φ Ψe := by
      intro md o Φ Ψe; unfold etcdDeleteSpecVW; iintro ⟨-, H⟩; iexact H
    iapply (isGrpcRpcMd_mono (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse) _ _ _ _ hd) $$ H3
  have ht : ∀ md t Φ Ψe, etcdTxnSpecVW (GF := GF) γ wl md t Φ Ψe ⊢ etcdTxnSpecV γ md t Φ Ψe := by
    intro md t Φ Ψe; unfold etcdTxnSpecVW; iintro ⟨-, H⟩; iexact H
  iapply (isGrpcRpcMd_mono (Req := pbTxnRequest) (Rep := pbTxnResponse) _ _ _ _ ht) $$ H4

/-- At `none`, `isKvW` is `isKv`. -/
theorem isKvW_none (api : Loc) (γ : KVNames) (dup : Bool) : isKvW (GF := GF) api γ none dup ⊢ isKv api γ dup := by
  iintro #H
  iunfold isKvW at H
  icases H with ⟨%addrs, #Ho, #Hr, #Hd⟩
  unfold isKv
  iexists addrs
  iframe #
  iapply BigSepL.bigSepL_mono ?_ $$ Hr
  intro _ a _
  exact kvRegsVW_none a γ

/-- A registration at each endpoint is one at the endpoints. -/
theorem isGrpcRpcsMd_of_each {Req Rep : ProtoMsg GF} (name : GoString) (S : GrpcSpecMd Req Rep)
    (P : GoString → IProp GF) (h : ∀ a, P a ⊢ isGrpcRpcMd a name S) :
    ∀ addrs : List GoString, ([∗list] a ∈ addrs, P a) ⊢ isGrpcRpcsMd addrs name S
  | [] => by iintro -; unfold isGrpcRpcsMd; itrivial
  | [a] => by
    iintro H
    iapply (h a)
    iapply (BigSepL.bigSepL_singleton (PROP := IProp GF) (Φ := fun _ a => P a)).1 $$ H
  | a :: b :: rest => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ha, Hr⟩
    unfold isGrpcRpcsMd
    isplitl [Ha]
    · iapply (h a) $$ Ha
    · iapply (isGrpcRpcsMd_of_each name S P h (b :: rest)) $$ Hr

theorem kvRegsV_rpcPut (addrs : List GoString) (γ : KVNames) :
    ([∗list] a ∈ addrs, kvRegsV (GF := GF) a γ) ⊢
      isGrpcRpcsMd (Req := pbPutRequest) (Rep := pbPutResponse) addrs go!"/etcdserverpb.KV/Put"
        (etcdPutSpecV γ) :=
  isGrpcRpcsMd_of_each _ _ _ (fun a => by unfold kvRegsV; iintro ⟨H, -, -, -, -⟩; iexact H) addrs

theorem kvRegsV_rpcRange (addrs : List GoString) (γ : KVNames) :
    ([∗list] a ∈ addrs, kvRegsV (GF := GF) a γ) ⊢
      isGrpcRpcsMd (Req := pbRangeRequest) (Rep := pbRangeResponse) addrs
        go!"/etcdserverpb.KV/Range" (etcdRangeSpecV γ) :=
  isGrpcRpcsMd_of_each _ _ _ (fun a => by unfold kvRegsV; iintro ⟨-, H, -, -, -⟩; iexact H) addrs

theorem kvRegsV_rpcDelete (addrs : List GoString) (γ : KVNames) :
    ([∗list] a ∈ addrs, kvRegsV (GF := GF) a γ) ⊢
      isGrpcRpcsMd (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse) addrs
        go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecV γ) :=
  isGrpcRpcsMd_of_each _ _ _ (fun a => by unfold kvRegsV; iintro ⟨-, -, H, -, -⟩; iexact H) addrs

theorem kvRegsV_rpcTxn (addrs : List GoString) (γ : KVNames) :
    ([∗list] a ∈ addrs, kvRegsV (GF := GF) a γ) ⊢
      isGrpcRpcsMd (Req := pbTxnRequest) (Rep := pbTxnResponse) addrs go!"/etcdserverpb.KV/Txn"
        (etcdTxnSpecV γ) :=
  isGrpcRpcsMd_of_each _ _ _ (fun a => by unfold kvRegsV; iintro ⟨-, -, -, H, -⟩; iexact H) addrs

theorem kvRegsV_rpcCompact (addrs : List GoString) (γ : KVNames) :
    ([∗list] a ∈ addrs, kvRegsV (GF := GF) a γ) ⊢
      isGrpcRpcsMd (Req := pbCompactionRequest) (Rep := pbCompactionResponse) addrs
        go!"/etcdserverpb.KV/Compact" (etcdCompactSpecV γ) :=
  isGrpcRpcsMd_of_each _ _ _ (fun a => by unfold kvRegsV; iintro ⟨-, -, -, -, H⟩; iexact H) addrs

/-- The `*kv`'s object. -/
theorem isKv_kvObjAt (api : Loc) (γ : KVNames) (dup : Bool) :
    isKv (GF := GF) api γ dup ⊢ ∃ addrs : List GoString, kvObjAt api addrs := by
  unfold isKv
  iintro ⟨%addrs, #Ho, -⟩
  iexists addrs
  iexact Ho

/-! ### The callers' preconditions at the view specs -/

/-- **A put's error outcome at the view** (kvscw, #84; what `kv.Do.wp_proof` asks of the view's `Put`
at the error's description `d`): not a transaction's refusal (duplicate-key's, too-many-operations':
T2's view answers a put only at a description outside `kvRefusalDescs` or at key-not-found's; kvscw,
2026-12-06), and at key-not-found's, the update fired at a state where the put is refused
(`putRefusedAt`, T2's arm). -/
def putErrV (o : OpFull) (Q : KVState → IProp GF) (d : GoString) : IProp GF :=
  iprop(⌜d ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ d ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
    (⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗ ∃ σ : KVState, Q σ ∗ ⌜putRefusedAt o σ⌝))

/-- **A transaction's error outcome at the view** (kvscw, #84; what `txn.Commit.wp_proof` asks of the
view's `Txn` at the error's description `d`): at key-not-found's, the update fired at a state where
the transaction is refused (`txnRefusedAt`, T3's arm); at duplicate-key's or too-many-operations',
the handler's check refused it with that description (`txnRefusal`, T3's refused case). -/
def txnErrV (t : TxnModel) (Q : KVState → IProp GF) (d : GoString) : IProp GF :=
  iprop((⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
      ∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt t σ⌝) ∧
    ⌜d = go_etcd_io.etcd.cache.v3.dupKeyDesc ∨ d = go_etcd_io.etcd.cache.v3.tooManyOpsDesc →
      ∃ e : v3rpc.CheckErr, txnRefusal t = some e ∧ e.desc = d⌝)

/-- A put's update at `γ` is the view's `Put` precondition at every attempt, with the error outcome
`putErrV` (kvscw, #84). -/
theorem putPre_V (conn : Loc) (om : GrpcMd) (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF)
    (hl : o.leaseID = W64 0) :
    kvOpAu1 γ (.put o) Q ⊢ attemptPre (Req := pbPutRequest) (Rep := pbPutResponse) conn om
      (etcdPutSpecV γ) o (putStOk γ o Q) (putErrV o Q) := by
  iintro Hau
  unfold attemptPre etcdPutSpecV
  iintro %md -
  isplitr
  · imodintro; iintro %d %hd
    unfold putErrV
    isplitr
    · ipureintro
      constructor <;> intro he <;> subst he <;> apply hd <;>
        simp [go_etcd_io.etcd.cache.v3.kvRefusalDescs]
    iintro %he
    subst he
    exfalso; apply hd
    unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs; simp
  iexists Q
  isplitr
  · ipureintro; exact hl
  isplitl [Hau]
  · iexact Hau
  isplit
  · iintro %m Hm
    iapply (putStOkV_K γ o Q m) $$ Hm
  · iintro H
    unfold putErrV
    isplitr
    · ipureintro
      unfold go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc
        go_etcd_io.etcd.cache.v3.tooManyOpsDesc
      decide
    iintro -
    iexact H

/-- A delete's update at `γ` is the view's `DeleteRange` precondition at every attempt. -/
theorem delPre_V (conn : Loc) (om : GrpcMd) (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) :
    kvOpAu1 γ (.deleteRange o) Q ⊢
      attemptPre (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse) conn om
        (etcdDeleteSpecV γ) o (delStOk o Q) := by
  iintro Hau
  unfold attemptPre etcdDeleteSpecV
  iintro %md -
  isplitr
  · imodintro; iintro %_; itrivial
  iexists Q
  isplitl [Hau]
  · iexact Hau
  iintro %m Hm
  iapply (delStOkV_K o Q m) $$ Hm

/-- A range's update at `γ` is the view's `Range` precondition at every attempt. -/
theorem rangePre_V (conn : Loc) (om : GrpcMd) (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF) :
    rangeUpdK γ o Q ⊢ attemptPre (Req := pbRangeRequest) (Rep := pbRangeResponse) conn om
      (etcdRangeSpecV γ) o (rangeStOk γ o Q) := by
  iintro Hu
  unfold attemptPre etcdRangeSpecV
  iintro %md -
  isplitr
  · iintro -; imodintro; iintro %_; itrivial
  isplitr
  · imodintro; iintro %_ - - -; itrivial
  iexists Q
  isplitl [Hu]
  · iapply (rangeUpdK_V γ o Q) $$ Hu
  isplitr
  · isplit
    · iintro -; itrivial
    · iintro -; itrivial
  iintro %m Hm
  iapply (rangeStOkV_K γ o Q m) $$ Hm

/-- A transaction's update at `γ`, or none for a transaction the handler's check refuses, is the
view's `Txn` precondition at every attempt, with the error outcome `txnErrV` (kvscw, #84); the reply
facts then say the check did not refuse it (`txnStOk`). An accepted transaction is of the nested
shape, within protobuf's recursion limit, if read-only within the model (the view's premise; until
2026-12-06 plain: `notes/txn-nested.md`, Q2 lifted). -/
theorem txnPre_V (conn : Loc) (om : GrpcMd) (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF)
    (hok : txnRefusal t = none →
      txnNestOk t ∧ txnDepthOk t ∧ (txn.txnReadonly t = true → txnModelIn t)) :
    iprop(⌜txnRefusal t ≠ none⌝ ∨ txnUpdK γ t Q) ⊢
      attemptPre (Req := pbTxnRequest) (Rep := pbTxnResponse) conn om
        (etcdTxnSpecV γ) t (txnStOk γ t Q) (txnErrV t Q) := by
  iintro Hu
  unfold attemptPre etcdTxnSpecV
  iintro %md -
  have hbox : ⊢ (□ ∀ d, ⌜d ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝ → txnErrV (GF := GF) t Q d : IProp GF) := by
    iintro !> %d %hd
    unfold txnErrV
    isplit
    · iintro %he
      subst he
      exfalso; apply hd
      unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs; simp
    · ipureintro
      rintro (he | he) <;> (subst he; exfalso; apply hd; unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs; simp)
  cases hr : txnRefusal t with
  | some e =>
    simp only
    isplitr
    · iapply hbox
    unfold txnErrV
    isplit
    · iintro %he
      exact absurd he (txnRefusal_desc_ne hr)
    · ipureintro
      intro _
      exact ⟨e, hr, rfl⟩
  | none =>
  simp only
  isplitr
  · iapply hbox
  isplitr
  · ipureintro; exact hok hr
  icases Hu with (%Hn | Hu)
  · exact absurd rfl Hn
  iexists Q
  isplitl [Hu]
  · iapply (txnUpdK_V γ t Q) $$ Hu
  isplit
  · iintro %m Hm
    iapply (txnStOkV_K γ t Q m hr) $$ Hm
  · iintro H
    unfold txnErrV
    isplit
    · iintro -
      iexact H
    · ipureintro
      rintro (he | he)
      · exfalso
        revert he
        unfold go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc
        decide
      · exfalso
        revert he
        unfold go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc
        decide

/-! ### Within the cluster's workload `wl` (FIT (A) step 2, #81: `isKvW`'s registrations) -/

theorem kvRegsVW_rpcPut (addrs : List GoString) (γ : KVNames) (wl : Option KVWl) :
    ([∗list] a ∈ addrs, kvRegsVW (GF := GF) a γ wl) ⊢
      isGrpcRpcsMd (Req := pbPutRequest) (Rep := pbPutResponse) addrs go!"/etcdserverpb.KV/Put"
        (etcdPutSpecVW γ wl) :=
  isGrpcRpcsMd_of_each _ _ _ (fun a => by unfold kvRegsVW; iintro ⟨H, -, -, -, -⟩; iexact H) addrs

theorem kvRegsVW_rpcRange (addrs : List GoString) (γ : KVNames) (wl : Option KVWl) :
    ([∗list] a ∈ addrs, kvRegsVW (GF := GF) a γ wl) ⊢
      isGrpcRpcsMd (Req := pbRangeRequest) (Rep := pbRangeResponse) addrs
        go!"/etcdserverpb.KV/Range" (etcdRangeSpecV γ) :=
  isGrpcRpcsMd_of_each _ _ _ (fun a => by unfold kvRegsVW; iintro ⟨-, H, -, -, -⟩; iexact H) addrs

theorem kvRegsVW_rpcDelete (addrs : List GoString) (γ : KVNames) (wl : Option KVWl) :
    ([∗list] a ∈ addrs, kvRegsVW (GF := GF) a γ wl) ⊢
      isGrpcRpcsMd (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse) addrs
        go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecVW γ wl) :=
  isGrpcRpcsMd_of_each _ _ _ (fun a => by unfold kvRegsVW; iintro ⟨-, -, H, -, -⟩; iexact H) addrs

theorem kvRegsVW_rpcTxn (addrs : List GoString) (γ : KVNames) (wl : Option KVWl) :
    ([∗list] a ∈ addrs, kvRegsVW (GF := GF) a γ wl) ⊢
      isGrpcRpcsMd (Req := pbTxnRequest) (Rep := pbTxnResponse) addrs go!"/etcdserverpb.KV/Txn"
        (etcdTxnSpecVW γ wl) :=
  isGrpcRpcsMd_of_each _ _ _ (fun a => by unfold kvRegsVW; iintro ⟨-, -, -, H, -⟩; iexact H) addrs

/-- A put's update at `γ`, within `wl`, is the bounded view's `Put` precondition at every attempt. -/
theorem putPre_VW (conn : Loc) (om : GrpcMd) (γ : KVNames) (wl : Option KVWl) (o : OpFull)
    (Q : KVState → IProp GF) (hl : o.leaseID = W64 0) (hw : KVOp.inWO wl (.put o)) :
    kvOpAu1 γ (.put o) Q ⊢ attemptPre (Req := pbPutRequest) (Rep := pbPutResponse) conn om
      (etcdPutSpecVW γ wl) o (putStOk γ o Q) (putErrV o Q) := by
  iintro Hau
  ihave H := putPre_V conn om γ o Q hl $$ Hau
  unfold attemptPre etcdPutSpecVW
  iintro %md Hc
  isplitr
  · ipureintro; exact hw
  ispecialize H $$ %md Hc
  iexact H

/-- A delete's update at `γ`, within `wl`, is the bounded view's `DeleteRange` precondition at every attempt
(#81 7457510385). -/
theorem delPre_VW (conn : Loc) (om : GrpcMd) (γ : KVNames) (wl : Option KVWl) (o : OpFull)
    (Q : KVState → IProp GF) (hw : KVOp.inWO wl (.deleteRange o)) :
    kvOpAu1 γ (.deleteRange o) Q ⊢ attemptPre (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse) conn om
      (etcdDeleteSpecVW γ wl) o (delStOk o Q) := by
  iintro Hau
  ihave H := delPre_V conn om γ o Q $$ Hau
  unfold attemptPre etcdDeleteSpecVW
  iintro %md Hc
  isplitr
  · ipureintro; exact hw
  ispecialize H $$ %md Hc
  iexact H

/-- A transaction's update at `γ`, its writes within `wl`, is the bounded view's `Txn` precondition at
every attempt. -/
theorem txnPre_VW (conn : Loc) (om : GrpcMd) (γ : KVNames) (wl : Option KVWl) (t : TxnModel)
    (Q : KVState → IProp GF)
    (hok : txnRefusal t = none →
      txnNestOk t ∧ txnDepthOk t ∧ (txn.txnReadonly t = true → txnModelIn t))
    (hw : txn.txnReadonly t = false → KVOp.inWO wl (.txn t)) :
    iprop(⌜txnRefusal t ≠ none⌝ ∨ txnUpdK γ t Q) ⊢ attemptPre (Req := pbTxnRequest) (Rep := pbTxnResponse) conn om
      (etcdTxnSpecVW γ wl) t (txnStOk γ t Q) (txnErrV t Q) := by
  iintro Hu
  ihave H := txnPre_V conn om γ t Q hok $$ Hu
  unfold attemptPre etcdTxnSpecVW
  iintro %md Hc
  isplitr
  · ipureintro; exact hw
  ispecialize H $$ %md Hc
  iexact H

end view

section viewMembers
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **A member's names, as the members' lemmas take them** (its address unused). -/
def srvV (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) : SrvAt GF := ⟨go!"", E, γr, cid, mid⟩

theorem srvV_same {γr : ReadNames} {γk : KVNames} (hk : kvSame γr.kv γk) (E : apply.AEnv GF)
    (cid mid : w64) : ∀ x ∈ [srvV E γr cid mid], kvSame x.γr.kv γk := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact hk

/-- **A call's start at a member is free**: the committed index at least `0` and the floor `[]`
(`srvStart_alloc`). -/
theorem srvStart_free (E : apply.AEnv GF) (γr : ReadNames) :
    ⊢ |==> (committedAtLeast (GF := GF) γr (W64 0) ∗ srvApi.kvLogLb E.γs []) :=
  (srvStart_alloc (GF := GF) [srvV E γr 0 0]).trans
    (BIUpdate.mono (BigSepL.bigSepL_singleton (Φ := fun _ (x : SrvAt GF) => srvStart x)).1)

/-- **The view's `Put` meets a member's auth-off spec with the caller's error outcome** (after an
update): at names of the same KV (`kvSame`), with the store's receipts bounded; the refusal arm
passed on at the same update (T2). -/
theorem etcdPutSpecV_E (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) (γk : KVNames)
    (hk : kvSame γr.kv γk) (hrb : receiptBound GF ≤ 2 ^ 62) :
    ∀ md o Φ Ψe, etcdPutSpecV (GF := GF) γk md o Φ Ψe ⊢
      |==> etcdPutSpecE E γr cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdPutSpecV etcdPutSpecE etcdPutSpecEW
  iintro ⟨#HΨe, %Q, %Hl, Hau, Hk⟩
  imod (srvStart_free (GF := GF) E γr) with ⟨-, #HF⟩
  imodintro
  isplitr
  · iexact HΨe
  iexists []
  isplitr
  · iexact HF
  iexists Q
  isplitr
  · ipureintro; exact Hl
  isplitl [Hau]
  · rw [kvOpAu1_names γr.kv γk hk.1]; iexact Hau
  isplit
  · iintro %m Hm Hr
    icases Hk with ⟨Hk, -⟩
    iapply Hk
    iapply (putAns_stV hrb [srvV E γr cid mid] γk (srvV_same hk E cid mid) [] o Q m)
    iunfold putAns
    iexists srvV E γr cid mid
    simp only [srvV]
    isplitr
    · ipureintro; exact List.mem_singleton_self _
    isplitl [Hm]
    · iexact Hm
    iexact Hr
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

/-- **The view's `Range` meets a member's auth-off spec with the caller's error outcome** (after an
update): at names of the same KV, with the store's receipts bounded. -/
theorem etcdRangeSpecV_E (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) (γk : KVNames)
    (hk : kvSame γr.kv γk) (hrb : receiptBound GF ≤ 2 ^ 62) :
    ∀ md o Φ Ψe, etcdRangeSpecV (GF := GF) γk md o Φ Ψe ⊢
      |==> etcdRangeSpecE E γr cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdRangeSpecV etcdRangeSpecE etcdRangeSpecEW
  iintro ⟨HΨc, #HΨo, %Q, #Hq, Hf, Hk⟩
  ihave %hq : ⌜Q = (fun _ => iprop(True)) ∨ o.base.serializable = false⌝ $$ [Hq]
  · iunfold rangeUpdKV at Hq
    icases Hq with (%h | ⟨%h, -⟩)
    · ipureintro; exact Or.inl h
    · ipureintro; exact Or.inr h
  imod (srvStart_free (GF := GF) E γr) with ⟨#Hc, #HF⟩
  imodintro
  iexists (W64 0), [], Q
  isplitr
  · iexact Hc
  isplitr
  · iexact HF
  isplitr
  · iunfold rangeUpdKV at Hq
    icases Hq with (%h | ⟨%h, #Ha⟩)
    · ileft; ipureintro; exact h
    · iright
      isplitr
      · ipureintro; exact h
      rw [kvReadAu_names γr.kv γk hk.1]; iexact Ha
  isplitl [HΨc]
  · iexact HΨc
  isplitr
  · iintro !> %d %h1 %h2 %h3; iapply HΨo $$ %d %h1 %h2 %h3
  isplitl [Hf]
  · isplit
    · iintro #Hr
      icases Hf with ⟨Hf, -⟩
      iapply Hf
      iapply (rangeErrReply_futureV E γr (W64 0) [] o Q hq) $$ Hr
    · iintro #Hr
      icases Hf with ⟨-, Hf⟩
      iapply Hf
      iapply (rangeErrReply_compactedV E γr (W64 0) [] o Q hq) $$ Hr
  iintro %m #Hm
  iapply Hk
  iapply (rangeStOk_V γk o Q m)
  iapply (rangeAns_st hrb [srvV E γr cid mid] γk (srvV_same hk E cid mid) (W64 0) [] o Q m)
  iunfold rangeAns
  iexists srvV E γr cid mid
  simp only [srvV]
  isplitr
  · ipureintro; exact List.mem_singleton_self _
  iexact Hm

/-- **The view's `DeleteRange` meets a member's auth-off spec** (after an update). -/
theorem etcdDeleteSpecV_plain (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) (γk : KVNames)
    (hk : kvSame γr.kv γk) (hrb : receiptBound GF ≤ 2 ^ 62) :
    ∀ md o Φ Ψe, etcdDeleteSpecV (GF := GF) γk md o Φ Ψe ⊢
      |==> GrpcSpec.md (etcdDeleteSpec E γr cid mid) md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdDeleteSpecV GrpcSpec.md etcdDeleteSpec etcdDeleteSpecW
  iintro ⟨#HΨe, %Q, Hau, Hk⟩
  imod (srvStart_free (GF := GF) E γr) with ⟨-, #HF⟩
  imodintro
  isplitl [Hau Hk]
  · iexists []
    isplitr
    · iexact HF
    iexists Q
    isplitl [Hau]
    · rw [kvOpAu1_names γr.kv γk hk.1]; iexact Hau
    iintro %m Hm
    iapply Hk
    iapply (delStOk_V o Q m)
    iapply (delAns_st hrb [srvV E γr cid mid] [] o Q m)
    iunfold delAns
    iexists srvV E γr cid mid
    simp only [srvV]
    isplitr
    · ipureintro; exact List.mem_singleton_self _
    iexact Hm
  · iexact HΨe

/-- **The view's `Txn` meets a member's auth-off spec with the caller's error outcome** (after an
update): its write and read names one (`γr`, as an auth-off server's), of the same KV; the refused case
and the refusal arm passed on at the same update (T3). -/
theorem etcdTxnSpecV_E (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) (γk : KVNames)
    (hk : kvSame γr.kv γk) (hrb : receiptBound GF ≤ 2 ^ 62) :
    ∀ md t Φ Ψe, etcdTxnSpecV (GF := GF) γk md t Φ Ψe ⊢
      |==> etcdTxnSpecE E γr γr cid mid md t Φ Ψe := by
  intro md t Φ Ψe
  unfold etcdTxnSpecV etcdTxnSpecE etcdTxnSpecEW
  cases txnRefusal t with
  | some e =>
    simp only
    iintro ⟨#HΨe, He⟩
    imodintro
    iframe HΨe He
  | none =>
  simp only
  iintro ⟨#HΨe, %Hpl, %Q, Hd, Hk⟩
  ihave Hd := txnUpdKV_K γk t Q $$ Hd
  imod (srvStart_free (GF := GF) E γr) with ⟨#Hc, #HF⟩
  imodintro
  isplitr
  · iexact HΨe
  isplitr
  · ipureintro; exact Hpl.2.2
  iexists Q
  isplitl [Hd]
  · iunfold txnUpdK at Hd
    icases Hd with (%H | ⟨%H, #Ha⟩ | ⟨%H, Ha⟩)
    · ileft; ipureintro; exact H
    · iright; ileft
      isplitr
      · ipureintro; exact H
      rw [kvReadAu_names γr.kv γk hk.1]; iexact Ha
    · iright; iright
      isplitr
      · ipureintro; exact ⟨H.1, Or.inl H.2, Hpl.1⟩
      rw [kvOpAu1_names γr.kv γk hk.1]; iexact Ha
  iexists (W64 0), []
  isplitr
  · iexact Hc
  isplitr
  · iexact HF
  isplit
  · iintro %m Hm Hr
    icases Hk with ⟨Hk, -⟩
    iapply Hk
    iapply (txnAns_stV hrb [srvV E γr cid mid] γk (srvV_same hk E cid mid) (W64 0) [] t Q m)
    iunfold txnAns
    iexists srvV E γr cid mid
    simp only [srvV]
    isplitr
    · ipureintro; exact List.mem_singleton_self _
    isplitl [Hm]
    · iexact Hm
    iexact Hr
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

/-- **The view's `Compact` meets a member's spec**: at names of the same KV (the compaction mode and
retention, the revisions reached). -/
theorem etcdCompactSpecV_plain (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) (γk : KVNames)
    (hk : kvSame γr.kv γk) :
    ∀ md o Φ Ψe, etcdCompactSpecV (GF := GF) γk md o Φ Ψe ⊢
      |==> GrpcSpec.md (etcdCompactSpec E γr cid mid) md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdCompactSpecV GrpcSpec.md etcdCompactSpec etcdCompactSpecW
  iintro ⟨#HΨe, %Ho, #Hr, Hk⟩
  imodintro
  isplitl [Hk]
  · isplitr
    · ipureintro; exact Ho
    isplitr [Hk]
    · rw [hk.2.2.2.2.2]
      iapply (kvRevLbZ_same γk γr.kv (kvSame_symm hk))
      iexact Hr
    iintro %m -
    iapply Hk
  · iexact HΨe

/-- **A member's registrations are the view's at its address**, at names of the same KV, with the
store's receipts bounded. -/
theorem kvRegsV_of_regsAt (x : SrvAt GF) (γk : KVNames) (hk : kvSame x.γr.kv γk)
    (hrb : receiptBound GF ≤ 2 ^ 62) : kvRegsAt x ⊢ kvRegsV x.addr γk := by
  unfold kvRegsAt kvRegsV
  iintro ⟨#Hp, #Hr, #Hd, #Ht, #Hc⟩
  isplitr
  · iapply (isGrpcRpcMd_mono_upd (Req := pbPutRequest) (Rep := pbPutResponse) _ _ _ _ (etcdPutSpecV_E x.E x.γr x.cid x.mid γk hk hrb))
    iexact Hp
  isplitr
  · iapply (isGrpcRpcMd_mono_upd (Req := pbRangeRequest) (Rep := pbRangeResponse) _ _ _ _ (etcdRangeSpecV_E x.E x.γr x.cid x.mid γk hk hrb))
    iexact Hr
  isplitr
  · iapply (isGrpcRpcMd_mono_upd (Req := pbDeleteRangeRequest) (Rep := pbDeleteRangeResponse) _ _ _ _ (etcdDeleteSpecV_plain x.E x.γr x.cid x.mid γk hk hrb))
    iapply (isGrpcRpc_md _ _ _).1; iexact Hd
  isplitr
  · iapply (isGrpcRpcMd_mono_upd (Req := pbTxnRequest) (Rep := pbTxnResponse) _ _ _ _ (etcdTxnSpecV_E x.E x.γr x.cid x.mid γk hk hrb))
    iexact Ht
  iapply (isGrpcRpcMd_mono_upd (Req := pbCompactionRequest) (Rep := pbCompactionResponse) _ _ _ _ (etcdCompactSpecV_plain x.E x.γr x.cid x.mid γk hk))
  iapply (isGrpcRpc_md _ _ _).1; iexact Hc

/-- The members' registrations are the view's at their addresses. -/
theorem kvRegsV_of_members (γk : KVNames) (hrb : receiptBound GF ≤ 2 ^ 62) :
    ∀ (ms : List (SrvAt GF)), (∀ x ∈ ms, kvSame x.γr.kv γk) →
      ([∗list] x ∈ ms, kvRegsAt x) ⊢ [∗list] a ∈ ms.map SrvAt.addr, kvRegsV a γk
  | [], _ => by
    simp only [List.map_nil]
    iintro -; iapply BigSepL.bigSepL_nil.2; itrivial
  | x :: ms, hn => by
    simp only [List.map_cons]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hx, Hr⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hx]
    · iapply (kvRegsV_of_regsAt x γk (hn x (List.mem_cons_self ..)) hrb) $$ Hx
    · iapply (kvRegsV_of_members γk hrb ms (fun y hy => hn y (List.mem_cons_of_mem _ hy))) $$ Hr

/-- **A `*kv` of members serving etcd's auth-off specs is a client of their KV**: its object over
the members' addresses and their registrations (`kvRegs`), each member at names of the KV `γ`'s,
no endpoint refusing a write unless `dup` (`kvDupNR`, #92: refusal-free members or flagged entries), the
store's receipts bounded. -/
theorem isKv_of_members (api : Loc) (γ : KVNames) (dup : Bool) (ms : List (SrvAt GF))
    (hn : ∀ x ∈ ms, kvSame x.γr.kv γ) (hrb : receiptBound GF ≤ 2 ^ 62) :
    kvObjAt api (ms.map SrvAt.addr) ∗ kvRegs ms ∗ kvDupNR dup (ms.map SrvAt.addr) ⊢ isKv api γ dup := by
  iintro ⟨#Ho, #Hr, #Hd⟩
  unfold isKv
  iexists ms.map SrvAt.addr
  isplitr
  · iexact Ho
  isplitr
  · iunfold kvRegs at Hr
    iapply (kvRegsV_of_members γ hrb ms hn) $$ Hr
  iexact Hd

end viewMembers

end client
end EtcdGrove
end Perennial

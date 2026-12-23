/- Extract the cache response tags from the member's transaction result. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardTxnLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnRegisteredLinked
public import Proof.go_etcd_io.etcd.client.v3.KVService

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb client

private theorem cachePair_of_rel (skip : Bool) (op : txn.TxnOpW) (r : TxnOpResult) (m : OpRespM)
    (hn : ∀ o, TxnOp.get o ≠ op.toOp) (hr : opRespRel skip op.toOp r m) :
    txnCachePair op m := by
  cases op with
  | get o => exact (hn o rfl).elim
  | put o =>
    simp only [txn.TxnOpW.toOp, txn.putTxnOp] at hr
    split at hr
    · cases r <;> cases m <;> simp_all only [opRespRel, txnCachePair]
    split at hr <;> cases r <;> cases m <;> simp_all only [opRespRel, txnCachePair]
  | _ => cases r <;> cases m <;> simp_all only [txn.TxnOpW.toOp, opRespRel, txnCachePair]

private theorem cachePairs_of_rel (skip : Bool) :
    ∀ (ops : List txn.TxnOpW) (rs : List TxnOpResult) (ms : List OpRespM),
    (∀ o, TxnOp.get o ∉ txn.TxnOpW.toOps ops) →
    opRespsRel skip (txn.TxnOpW.toOps ops) rs ms → List.Forall₂ txnCachePair ops ms
  | [], [], [], _, _ => .nil
  | op :: ops, r :: rs, m :: ms, hn, hr => by
    simp only [txn.TxnOpW.toOps, List.mem_cons, not_or] at hn
    simp only [txn.TxnOpW.toOps, opRespsRel] at hr
    exact .cons (cachePair_of_rel skip op r m (fun o => (hn o).1) hr.1)
      (cachePairs_of_rel skip ops rs ms (fun o => (hn o).2) hr.2)
  | [], [], _ :: _, _, hr | [], _ :: _, _, _, hr
  | _ :: _, [], _, _, hr | _ :: _, _ :: _, [], _, hr => by
    simp only [txn.TxnOpW.toOps, opRespsRel] at hr

/-- The member relates the selected branch to the ordered reply list.
The proxy observes only the outermost constructor of each result. -/
theorem txnCacheAligned_of_opRespsRel (t : TxnReqC) (m : TxnRespM)
    (hn : noRangeCopies (txnReqToM t)) {skip : Bool} {rs : List TxnOpResult}
    (hr : opRespsRel skip ((txnReqToM t).branch m.succeeded) rs m.resps) :
    txnCacheAligned (txnWire t).thenOps (txnWire t).elseOps m := by
  rw [← txnWire_toModel] at hn hr
  unfold txnCacheAligned
  unfold TxnModel.branch at hr
  split <;> rename_i h
  · rw [ite_eq_left h] at hr
    exact cachePairs_of_rel skip _ rs _ (fun o => (hn o).1) hr
  · rw [ite_eq_right h] at hr
    exact cachePairs_of_rel skip _ rs _ (fun o => (hn o).2) hr

/-- Both local reads and replicated writes give the same tag guarantee. -/
theorem txnCacheAligned_of_txnReplied [GooseExts] [GooseInterp] {GF : BundledGFunctors}
    [GooseGlobalGS HasLC.hasLC GF] (E : apply.AEnv GF) (γw γr : ReadNames)
    (c : w64) (F : mvcc.Log) (t : TxnReqC) (Q : KVState → IProp GF)
    (cid mid : w64) (m : TxnRespM) (hn : noRangeCopies (txnReqToM t)) :
    txnReplied E γw γr c F (txnReqToM t) Q cid mid m ⊢
      ⌜txnCacheAligned (txnWire t).thenOps (txnWire t).elseOps m⌝ := by
  unfold txnReplied
  cases txn.txnReadonly (txnReqToM t) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨%tw, %hm, %rq, %t', %x, %y, %l, %skip, %h, -⟩
    obtain ⟨-, -, -, ht, -, -, -, -, -, -, -, -, hr, -⟩ := h
    rw [ht] at hr
    ipureintro; exact txnCacheAligned_of_opRespsRel t m hn hr
  iintro ⟨%log, -, -, %h, -⟩
  obtain ⟨-, -, -, -, -, -, -, hr⟩ := h
  ipureintro; exact txnCacheAligned_of_opRespsRel t m hn hr

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

/-- A member precondition for the ordinary reply also delivers the
response tags. The error continuation remains unchanged. -/
def txnMemberAligned (back : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse) : Prop :=
  ∀ (md : GrpcMd) (t : TxnReqC) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF),
    noRangeCopies (txnReqToM t) →
      back md (txnReqToM t) Φ Ψe ⊢ back md (txnReqToM t) (txnForwardAnswer t Φ) Ψe

theorem txnMemberAligned_V (γ : KVNames) :
    txnMemberAligned (GF := GF) (etcdTxnSpecV γ) := by
  intro md t Φ Ψe hn
  unfold etcdTxnSpecV
  cases txnRefusal (txnReqToM t) with
  | some _ => exact .rfl
  | none =>
    simp only
    iintro ⟨#He, Hpre, %Q, Hu, Hk⟩
    iframe He Hpre
    iexists Q
    iframe Hu
    isplit
    · icases Hk with ⟨Hk, -⟩
      iintro %m Hm
      unfold txnForwardAnswer
      iapply persistent_and_sep_mp
      isplit
      · iunfold txnStOkV at Hm
        icases Hm with ⟨%σ, -, %h, -⟩
        ipureintro; exact txnCacheAligned_of_opRespsRel t m hn h.2.1
      iapply Hk $$ %m Hm
    icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem txnMemberAligned_E (E : apply.AEnv GF) (γw γr : ReadNames) (cid mid : w64) :
    txnMemberAligned (etcdTxnSpecE E γw γr cid mid) := by
  intro md t Φ Ψe hn
  unfold etcdTxnSpecE etcdTxnSpecEW
  cases txnRefusal (txnReqToM t) with
  | some _ => exact .rfl
  | none =>
    simp only
    iintro ⟨#He, Hpre, %Q, Hu, %c, %F, #Hc, #HF, Hk⟩
    iframe He Hpre
    iexists Q
    iframe Hu
    iexists c, F
    iframe Hc HF
    isplit
    · icases Hk with ⟨Hk, -⟩
      iintro %m Hm Hlb
      unfold txnForwardAnswer
      iapply persistent_and_sep_mp
      isplit
      · iapply txnCacheAligned_of_txnReplied E γw γr c F t Q cid mid m hn $$ Hm
      iapply Hk $$ %m Hm Hlb
    icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem txnMemberAligned_VW (γ : KVNames) (wl : Option KVWl) :
    txnMemberAligned (GF := GF) (etcdTxnSpecVW γ wl) := by
  intro md t Φ Ψe hn
  unfold etcdTxnSpecVW
  exact sep_mono .rfl (txnMemberAligned_V γ md t Φ Ψe hn)

theorem txnMemberAligned_EWl (E : apply.AEnv GF) (γw γr : ReadNames) (wl : Option KVWl)
    (cid mid : w64) : txnMemberAligned (etcdTxnSpecEWl E γw γr wl cid mid) := by
  intro md t Φ Ψe hn
  unfold etcdTxnSpecEWl
  exact sep_mono .rfl (txnMemberAligned_E E γw γr cid mid md t Φ Ψe hn)

/-- Lift the ordinary attempt contract through both the retryable and
nonretryable forms of the concrete client's precondition. -/
theorem txnForwardAnswer_pre (api conn : Loc) (addr : List GoString) (om : GrpcMd)
    (back : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse) (hb : txnMemberAligned back)
    (t : TxnReqC) (Φ : TxnRespM → IProp GF) (hn : noRangeCopies (txnReqToM t)) :
    kvReqPre api addr (attemptPre conn om back (txnReqToM t) Φ) ⊢
    kvReqPre api addr (attemptPre conn om back (txnReqToM t) (txnForwardAnswer t Φ)) := by
  have h : attemptPre conn om back (txnReqToM t) Φ ⊢
      attemptPre conn om back (txnReqToM t) (txnForwardAnswer t Φ) := by
    unfold attemptPre
    iintro H %md Hmd
    iapply hb md t Φ _ hn
    iapply H $$ %md Hmd
  unfold kvReqPre
  iintro (#H | ⟨#Hnr, H⟩)
  · ileft; imodintro; inext; iapply h $$ H
  iright
  iframe Hnr
  inext; iapply h $$ H

end Perennial.EtcdGrove.grpcproxy

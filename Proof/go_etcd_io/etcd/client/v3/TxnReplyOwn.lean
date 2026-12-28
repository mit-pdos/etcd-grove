/-
**The reply of a client's `Commit()`, owned, in the client's terms** (#102 item 14). Lean-first (no Rocq counterpart).

`txnRespOwn_of_msg`: the message a client decodes (`txnRespMsgK`, `txn.Commit.specO`'s) answers its transaction as
`txnRespOwn` says, nested transactions included: a top-level get's reply is the caller's to write, whole. The transaction
is one etcd answers as the model says (`opsServed`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnServed
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxnOwn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

theorem opWire_txn (cs : List CmpModel) (ts es : List TxnOp) :
    opWire (.txn cs ts es) = .txn cs (ts.map opWire) (es.map opWire) := by
  rw [opWire]
  simp only [TxnOp.txn.injEq, _root_.true_and]
  exact ⟨List.attach_map_val, List.attach_map_val⟩

/-- An exact get's message holds the model's records, none with its lease cleared. -/
theorem opRespRel_get {o : OpFull} (hx : o.getExact) {sel : List EtcdKv} {n : Nat} {rev : w64} {kvs : List EtcdKv}
    {more : Bool} {count : w64}
    (hrel : opRespRel false (opWire (.get o)) (.range sel n) (.range rev kvs more count)) :
    count = W64 (n : Int) ∧ rangeKvsOk o sel kvs := by
  simp only [opWire, opRespRel, Bool.false_eq_true, ↓reduceIte] at hrel
  obtain ⟨hc, ⟨kvs', hok, hk⟩, -⟩ := hrel
  rw [wire_fastKeysOnly o hx] at hk
  have hk' : kvs = kvs' := by
    rw [hk]; conv => rhs; rw [← List.map_id kvs']
    congr 1
  subst hk'
  exact ⟨hc, wire_rangeKvsOk o hx _ _ hok⟩

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- Key-values whose fields are owned, as the records a caller may write. -/
theorem kvsIsO_cached : ∀ (ps : List Loc) (kvs : List EtcdKv), kvsIsO (GF := GF) ps kvs ⊢
    ∃ cs : List CachedKv, ⌜cs.map CachedKv.p = ps ∧ cs.map CachedKv.kv = kvs⌝ ∗ [∗list] c ∈ cs, cachedKvOwn c (DFrac.own 1)
  | [], [] => by
    iintro -
    iexists []
    isplitl []
    · ipureintro; exact ⟨rfl, rfl⟩
    · iempintro
  | [], _ :: _ => by
    unfold kvsIsO
    iintro H
    ihave %h := BigSepL2.bigSepL2_length $$ H
    cases h
  | _ :: _, [] => by
    unfold kvsIsO
    iintro H
    ihave %h := BigSepL2.bigSepL2_length $$ H
    cases h
  | p :: ps, v :: kvs => by
    have ih := kvsIsO_cached ps kvs
    unfold kvsIsO at ih ⊢
    iintro H
    icases (BigSepL2.bigSepL2_cons).1 $$ H with ⟨Hv, H⟩
    icases ih $$ H with ⟨%cs, %hcs, Hcs⟩
    iunfold kvIsO at Hv
    icases Hv with ⟨%ks, %vs, H1, H2, -, H3, H4, H5, H6, H7, H8, %hn⟩
    iexists (⟨p, ks, vs, v⟩ :: cs)
    isplitl []
    · ipureintro; simp [hcs.1, hcs.2]
    iapply (BigSepL.bigSepL_cons).2
    iframe Hcs
    unfold cachedKvOwn
    iframe H1 H2 H3 H4 H5 H6 H7 H8
    ipureintro; exact hn

mutual
/-- **A read-only message answers its operation in the client's terms**, nested transactions included. -/
theorem txnOpRespN_of (p : Loc) : ∀ (op : TxnOp) (res : TxnOpResult) (m : OpRespM), opServed op →
    opRespRel false (opWire op) res m → opRespMsg (GF := GF) p m ⊢ txnOpRespN p op res
  | .txn cs ts es, res, m, hs, hrel => by
    rw [opWire_txn] at hrel
    cases res with
    | txn ok rs =>
      cases m with
      | txn rev ok' ms =>
        simp only [opRespRel] at hrel
        obtain ⟨rfl, hrel⟩ := hrel
        iintro #H
        iunfold opRespMsg at H
        icases H with ⟨%Hpn, %w, %r, %h, %sl, %ps, #Hu, #Hw, %Hrn, -, -, -, #Hs, #Hr, #Hsl, #Hms⟩
        unfold txnOpRespN
        isplitl []
        · ipureintro; exact Hpn
        iexists w, r, sl, ps
        iframe Hu Hw Hs Hr Hsl
        isplitl []
        · ipureintro; exact Hrn
        cases ok'
        · simp only [Bool.false_eq_true, ↓reduceIte] at hrel ⊢
          iapply txnOpsRespN_of ps es rs ms hs.2 hrel $$ Hms
        · simp only [↓reduceIte] at hrel ⊢
          iapply txnOpsRespN_of ps ts rs ms hs.1 hrel $$ Hms
      | _ => simp [opRespRel] at hrel
    | _ => cases m <;> simp [opRespRel] at hrel
  | .get o, res, m, hs, hrel => by
    unfold txnOpRespN
    exact txnOpRespAt_of false p _ res m trivial (fun g e => by cases e; exact ⟨rfl, hs⟩) hrel
  | .put _ _ _, res, m, _, hrel => by
    unfold txnOpRespN
    exact txnOpRespAt_of false p _ res m trivial (fun g e => by cases e) hrel
  | .delete _, res, m, _, hrel => by
    unfold txnOpRespN
    exact txnOpRespAt_of false p _ res m trivial (fun g e => by cases e) hrel
  | .putKeep _ _, res, m, _, hrel => by
    unfold txnOpRespN
    exact txnOpRespAt_of false p _ res m trivial (fun g e => by cases e) hrel
  | .putIgnVal _ _, res, m, _, hrel => by
    unfold txnOpRespN
    exact txnOpRespAt_of false p _ res m trivial (fun g e => by cases e) hrel

theorem txnOpsRespN_of : ∀ (ps : List Loc) (ops : List TxnOp) (rs : List TxnOpResult) (ms : List OpRespM),
    opsServed ops → opRespsRel false (ops.map opWire) rs ms → opRespsMsg (GF := GF) ps ms ⊢ txnOpsRespN ps ops rs
  | [], [], [], [], _, _ => by unfold opRespsMsg txnOpsRespN; exact .rfl
  | _ :: _, [], [], [], _, _ => by simp only [opRespsMsg]; iintro H; iexfalso; iexact H
  | [], _ :: _, _ :: _, _ :: _, _, _ => by simp only [opRespsMsg]; iintro H; iexfalso; iexact H
  | p :: ps, op :: ops, r :: rs, m :: ms, hs, hrel => by
    simp only [List.map_cons, opRespsRel] at hrel
    unfold opRespsMsg txnOpsRespN
    exact sep_mono (txnOpRespN_of p op r m hs.1 hrel.1) (txnOpsRespN_of ps ops rs ms (opsServed_plain hs.2) hrel.2)
  | _, [], _ :: _, _, _, h | _, [], [], _ :: _, _, h | _, _ :: _, [], _, _, h | _, _ :: _, _ :: _, [], _, h => by
    simp [opRespsRel] at h
end

/-- **An owned message answers its top-level operation in the client's terms.** -/
theorem txnOpRespOwn_of (p : Loc) (op : TxnOp) (res : TxnOpResult) (m : OpRespM) (hs : opServed op)
    (hrel : opRespRel false (opWire op) res m) : opRespMsgK (GF := GF) p m ⊢ |==> txnOpRespOwn p op res := by
  have hput : ∀ (rev : w64) (prev : Option EtcdKv), opRespMsgK (GF := GF) p (.put rev prev) ⊢
      ⌜p ≠ null⌝ ∗ ∃ (w pr h : Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty) #w ∗
      structFieldRef etcdserverpb.ResponseOp_ResponsePut go!"ResponsePut" w ↦□ pr ∗ ⌜pr ≠ null⌝ ∗
      structFieldRef etcdserverpb.PutResponse go!"Header" pr ↦ h := by
    intro rev prev
    unfold opRespMsgK
    iintro ⟨%Hpn, %w, %r, %h, %pk, #Hu, #Hw, %Hrn, Hh, -⟩
    isplitl []
    · ipureintro; exact Hpn
    iexists w, r, h
    iframe Hu Hw Hh
    ipureintro; exact Hrn
  cases op with
  | get o =>
    cases res with
    | range sel n =>
      cases m with
      | range rev kvs more count =>
        obtain ⟨hc, hok⟩ := opRespRel_get hs hrel
        subst hc
        unfold opRespMsgK txnOpRespOwn rangeRespOwn rangeBodyOwn
        iintro ⟨%Hpn, %w, %r, %h, %sl, %ps, #Hu, #Hw, %Hrn, Hh, -, -, Hk, Hsl, Hcap, Hkvs, Hm, Hc⟩
        icases kvsIsO_cached ps kvs $$ Hkvs with ⟨%cs, %hcs, Hcs⟩
        obtain ⟨rfl, rfl⟩ := hcs
        imodintro
        isplitl []
        · ipureintro; exact Hpn
        iexists w, r
        iframe Hu Hw
        isplitl []
        · ipureintro; exact Hrn
        iexists h
        iframe Hh
        iexists sl, cs, more
        iframe Hk Hsl Hcap Hcs Hm Hc
        ipureintro; exact hok
      | _ => simp [opWire, opRespRel] at hrel
    | _ => cases m <;> simp [opWire, opRespRel] at hrel
  | txn cs ts es =>
    rw [opWire_txn] at hrel
    cases res with
    | txn ok rs =>
      cases m with
      | txn rev ok' ms =>
        simp only [opRespRel] at hrel
        obtain ⟨rfl, hrel⟩ := hrel
        unfold opRespMsgK txnOpRespOwn
        iintro ⟨%Hpn, %w, %r, %h, %sl, %ps, #Hu, #Hw, %Hrn, Hh, -, -, #Hs, #Hr, #Hsl, Hms⟩
        imod opRespsMsgK_persist ps ms $$ Hms with #Hms
        imodintro
        isplitl []
        · ipureintro; exact Hpn
        iexists w, r, h, sl, ps
        iframe Hu Hw Hh Hs Hr Hsl
        isplitl []
        · ipureintro; exact Hrn
        cases ok'
        · simp only [Bool.false_eq_true, ↓reduceIte] at hrel ⊢
          iapply txnOpsRespN_of ps es rs ms hs.2 hrel $$ Hms
        · simp only [↓reduceIte] at hrel ⊢
          iapply txnOpsRespN_of ps ts rs ms hs.1 hrel $$ Hms
      | _ => simp [opRespRel] at hrel
    | _ => cases m <;> simp [opRespRel] at hrel
  | delete o =>
    cases res with
    | delete n =>
      cases m with
      | delete rev d prevs =>
        simp only [opWire, opRespRel] at hrel
        obtain ⟨rfl, -⟩ := hrel
        unfold opRespMsgK txnOpRespOwn
        iintro ⟨%Hpn, %w, %r, #Hu, #Hw, %Hrn, %h, %sl, %ps, Hh, -, -, #Hd, -⟩
        imodintro
        isplitl []
        · ipureintro; exact Hpn
        iexists w, r, h
        iframe Hu Hw Hh Hd
        ipureintro; exact Hrn
      | _ => simp [opWire, opRespRel] at hrel
    | _ => cases m <;> simp [opWire, opRespRel] at hrel
  | put k v l =>
    cases res with
    | put =>
      cases m with
      | put rev prev => unfold txnOpRespOwn; exact (hput rev prev).trans bupd_intro
      | _ => simp [opWire, opRespRel] at hrel
    | _ => cases m <;> simp [opWire, opRespRel] at hrel
  | putKeep k v =>
    cases res with
    | put =>
      cases m with
      | put rev prev => unfold txnOpRespOwn; exact (hput rev prev).trans bupd_intro
      | _ => simp [opWire, opRespRel] at hrel
    | _ => cases m <;> simp [opWire, opRespRel] at hrel
  | putIgnVal k l =>
    cases res with
    | put =>
      cases m with
      | put rev prev => unfold txnOpRespOwn; exact (hput rev prev).trans bupd_intro
      | _ => simp [opWire, opRespRel] at hrel
    | _ => cases m <;> simp [opWire, opRespRel] at hrel

theorem txnOpsRespOwn_of : ∀ (ps : List Loc) (ops : List TxnOp) (rs : List TxnOpResult) (ms : List OpRespM),
    opsServed ops → opRespsRel false (ops.map opWire) rs ms → opRespsMsgK (GF := GF) ps ms ⊢ |==> txnOpsRespOwn ps ops rs
  | [], [], [], [], _, _ => by unfold opRespsMsgK txnOpsRespOwn; exact bupd_intro
  | _ :: _, [], [], [], _, _ => by simp only [opRespsMsgK]; iintro H; iexfalso; iexact H
  | [], _ :: _, _ :: _, _ :: _, _, _ => by simp only [opRespsMsgK]; iintro H; iexfalso; iexact H
  | p :: ps, op :: ops, r :: rs, m :: ms, hs, hrel => by
    simp only [List.map_cons, opRespsRel] at hrel
    unfold opRespsMsgK txnOpsRespOwn
    iintro ⟨H1, H2⟩
    imod txnOpRespOwn_of p op r m hs.1 hrel.1 $$ H1 with H1
    imod txnOpsRespOwn_of ps ops rs ms (opsServed_plain hs.2) hrel.2 $$ H2 with H2
    imodintro
    iframe H1 H2
  | _, [], _ :: _, _, _, h | _, [], [], _ :: _, _, h | _, _ :: _, [], _, _, h | _, _ :: _, _ :: _, [], _, h => by
    simp [opRespsRel] at h

/-- **The decoded reply is the client's owned response** (`txnRespOwn`). -/
theorem txnRespOwn_of_msg (resp : Loc) (m : TxnRespM) (ops : List TxnOp) (rs : List TxnOpResult) (hs : opsServed ops)
    (hrel : opRespsRel false (ops.map opWire) rs m.resps) :
    txnRespMsgK (GF := GF) resp m ⊢ |==> txnRespOwn resp m.hdr m.succeeded ops rs := by
  unfold txnRespMsgK txnRespOwn
  iintro ⟨-, %h, %sl, %ps, #Hh, #Hhf, Hok, #Hsl, #Hps, Hrs⟩
  imod txnOpsRespOwn_of ps ops rs m.resps hs hrel $$ Hrs with Hrs
  imodintro
  iexists h, sl, ps
  iframe Hh Hhf Hok Hsl Hps Hrs

end wps

end client
end EtcdGrove
end Perennial

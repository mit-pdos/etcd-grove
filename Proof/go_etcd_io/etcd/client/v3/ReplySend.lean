/-
**The KV and lease handlers' replies, tied to the instances' frozen messages** (#81 S6R, 2026-12-05; plan
`grpc/s12p/S6R-PLAN.md` §2.4): proof-internal lemmas, no trust. What the producers of the frozen reply sends need
beyond the server's answers (D12r/D12kv): the read-only key-values agree (`txn.kvIs_agree`, `txn.kvsIs_agree`), so a
reply's frozen key-values (`kvRoC`, the runtime cells) hold the shared view's model; a frozen `ResponseOp` (or nested
`TxnResponse`) and the old field-wise view of the same cells agree on the model and give the old model's content
facts (`respOpRoC_tie`, `txnRespRoC_tie`, `respOpsRoC_tie`: every header present, every `ResponseOp` with a member);
and a server's reply answering a transaction within protobuf's recursion limit (`apply.txnDepthOk`) is within it too
(`txnRespDepth_le_of_depthOk`: the reply is at most one level deeper than the request, and the server's request depth
`TxnModel.msgDepth` is the client's `txnModelDepth`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnRespCodec
public import Proof.go_etcd_io.etcd.client.v3.TxnDepthLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrDepth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.TxnReplyRt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb client

/-! ## A transaction's depth, as the server and the client count it (heap-free) -/

mutual
/-- The client's nesting of an operation (`txnOpDepth`) is the server's (`TxnOp.msgDepth`). -/
theorem txnOpDepth_eq_msgDepth : ∀ op : TxnOp, txnOpDepth op = op.msgDepth
  | .txn cs ts es => by
    rw [txnOpDepth, TxnOp.msgDepth, txnOpsDepth_eq_depthMax ts, txnOpsDepth_eq_depthMax es]
    by_cases h : cs = [] <;> simp [h, List.isEmpty_iff]
  | .get _ => by simp only [txnOpDepth, TxnOp.msgDepth]
  | .put .. => by simp only [txnOpDepth, TxnOp.msgDepth]
  | .delete _ => by simp only [txnOpDepth, TxnOp.msgDepth]
  | .putKeep .. => by simp only [txnOpDepth, TxnOp.msgDepth]
  | .putIgnVal .. => by simp only [txnOpDepth, TxnOp.msgDepth]
/-- The operations' deepest nesting, as both count it. -/
theorem txnOpsDepth_eq_depthMax : ∀ os : List TxnOp, txnOpsDepth os = apply.depthMax (os.map TxnOp.msgDepth)
  | [] => by simp only [txnOpsDepth, List.map_nil, apply.depthMax, List.foldr_nil]
  | o :: os => by
    have h := txnOpsDepth_eq_depthMax os
    simp only [apply.depthMax] at h
    simp only [txnOpsDepth, List.map_cons, apply.depthMax, List.foldr_cons, txnOpDepth_eq_msgDepth o, h]
end

/-- **The client's nesting of a transaction is the server's** (`txnModelDepth t = t.msgDepth`). -/
theorem txnModelDepth_eq_msgDepth (t : TxnModel) : txnModelDepth t = t.msgDepth := by
  unfold txnModelDepth TxnModel.msgDepth
  rw [txnOpsDepth_eq_depthMax, txnOpsDepth_eq_depthMax]
  by_cases h : t.cmps = [] <;> simp [h, List.isEmpty_iff]

/-- **A server's reply answering a transaction within protobuf's recursion limit is within it** (on its content:
`txnRespToM c`'s responses answer the taken branch, `opRespsRel`; the request's `apply.txnDepthOk`, the handler's
check). -/
theorem txnRespDepth_le_of_depthOk {skip : Bool} (t : TxnModel) (hd : apply.txnDepthOk t) (ok : Bool)
    (rs : List TxnOpResult) (c : TxnRespC) (h : opRespsRel skip (t.branch ok) rs (txnRespToM c).resps) :
    txnRespDepth c ≤ pbRecursionLimit := by
  have h1 := txnRespDepth_le_model c
  have h2 := txnRespMDepth_le_of_rel _ ok rs _ h
  have h3 := txnModelDepth_eq_msgDepth t
  unfold apply.txnDepthOk apply.protoRecursionLimit at hd
  unfold pbRecursionLimit; omega

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode

/-! ## The read-only key-values agree -/

/-- **Two read-only views of one `*mvccpb.KeyValue` hold the same key-value.** -/
theorem txn.kvIs_agree (p : Loc) (a b : EtcdKv) : txn.kvIs (GF := GF) p a ⊢ txn.kvIs p b -∗ ⌜a = b⌝ := by
  unfold txn.kvIs
  iintro ⟨%ks, %vs, #K, #KS, #C, #M, #V, #VF, #VS, #L, -⟩
    ⟨%ks', %vs', #K', #KS', #C', #M', #V', #VF', #VS', #L', -⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ K K'
  subst e1
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ KS KS'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ C C'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ M M'
  ihave %e5 := typedPointsto_agree_wand _ _ _ _ _ $$ V V'
  ihave %e6 := typedPointsto_agree_wand _ _ _ _ _ $$ VF VF'
  subst e6
  ihave %e7 := ownSlice_agree _ _ _ _ _ $$ VS VS'
  ihave %e8 := typedPointsto_agree_wand _ _ _ _ _ $$ L L'
  ipureintro
  cases a; cases b
  simp_all

/-- The first key-value of a read-only list, and the rest. -/
theorem txn.kvsIs_cons (p : Loc) (ps : List Loc) (x : EtcdKv) (a : List EtcdKv) :
    txn.kvsIs (GF := GF) (p :: ps) (x :: a) ⊢ txn.kvIs p x ∗ txn.kvsIs ps a := by
  unfold txn.kvsIs
  iintro ⟨%Hl, #H⟩
  isplitr
  · ihave H0 := H $$ %0 %p %x %(by simp) %(by simp)
    iexact H0
  isplitr
  · ipureintro; simpa using Hl
  imodintro
  iintro %i %q %v %Hq %Hv
  ihave H1 := H $$ %(i + 1) %q %v %(by simpa using Hq) %(by simpa using Hv)
  iexact H1

/-- **Two read-only views of the same `*mvccpb.KeyValue`s hold the same key-values.** -/
theorem txn.kvsIs_agree : ∀ (ps : List Loc) (a b : List EtcdKv),
    txn.kvsIs (GF := GF) ps a ⊢ txn.kvsIs ps b -∗ ⌜a = b⌝
  | [], a, b => by
    unfold txn.kvsIs
    iintro ⟨%H1, -⟩ ⟨%H2, -⟩
    ipureintro
    have h1 : a = [] := List.eq_nil_of_length_eq_zero (by simpa using H1.symm)
    have h2 : b = [] := List.eq_nil_of_length_eq_zero (by simpa using H2.symm)
    rw [h1, h2]
  | _ :: _, [], _ => by
    unfold txn.kvsIs
    iintro ⟨%H, -⟩ -
    simp at H
  | _ :: _, _ :: _, [] => by
    unfold txn.kvsIs
    iintro - ⟨%H, -⟩
    simp at H
  | p :: ps, x :: a, y :: b => by
    iintro Ha Hb
    ihave ⟨#Hx, #Ha⟩ := txn.kvsIs_cons p ps x a $$ Ha
    ihave ⟨#Hy, #Hb⟩ := txn.kvsIs_cons p ps y b $$ Hb
    ihave %e1 := txn.kvIs_agree p x y $$ Hx Hy
    ihave %e2 := txn.kvsIs_agree ps a b $$ Ha Hb
    ipureintro; rw [e1, e2]

/-- **Frozen `KeyValue`s and a read-only view of the same cells**: the frozen contents' models are the view's. -/
theorem kvsRoC_kvsIs_agree (ps : List Loc) (cs : List KvC) (kvs : List EtcdKv) :
    ([∗list] p;k ∈ ps;cs, kvRoC (GF := GF) p k) ⊢ txn.kvsIs ps kvs -∗ ⌜cs.map kvOfC = kvs⌝ := by
  iintro #Hc #Hk
  ihave #Hc' := kvsRoC_kvsIs ps cs $$ Hc
  iapply (txn.kvsIs_agree ps (cs.map kvOfC) kvs) $$ Hc' Hk

/-! ## The old field-wise views agree -/

/-- Two read-only views of a put's reply agree. -/
theorem txn.putResponseIs_agree (q : Loc) (rev1 rev2 : w64) (p1 p2 : Option EtcdKv) :
    txn.putResponseIs (GF := GF) q rev1 p1 ⊢ txn.putResponseIs q rev2 p2 -∗ ⌜rev1 = rev2 ∧ p1 = p2⌝ := by
  unfold txn.putResponseIs
  cases p1 <;> cases p2
  · iintro ⟨-, %h, %pk, #HH, -, #HR, -⟩ ⟨-, %h', %pk', #HH', -, #HR', -⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e1
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
    ipureintro; exact ⟨e2, rfl⟩
  · iintro ⟨-, %h, %pk, -, -, -, #HP, %H1⟩ ⟨-, %h', %pk', -, -, -, #HP', %H2, -⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    exact absurd (e ▸ H1) H2
  · iintro ⟨-, %h, %pk, -, -, -, #HP, %H1, -⟩ ⟨-, %h', %pk', -, -, -, #HP', %H2⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    exact absurd (e ▸ H2) H1
  · iintro ⟨-, %h, %pk, #HH, -, #HR, #HP, -, #Hk⟩ ⟨-, %h', %pk', #HH', -, #HR', #HP', -, #Hk'⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e1
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
    ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e3
    ihave %e4 := txn.kvIs_agree _ _ _ $$ Hk Hk'
    ipureintro; exact ⟨e2, by rw [e4]⟩

/-- Two read-only views of a range's reply agree. -/
theorem txn.rangeResponseIs_agree (q : Loc) (rev1 rev2 : w64) (k1 k2 : List EtcdKv) (m1 m2 : Bool)
    (c1 c2 : w64) :
    txn.rangeResponseIs (GF := GF) q rev1 k1 m1 c1 ⊢ txn.rangeResponseIs q rev2 k2 m2 c2 -∗
      ⌜rev1 = rev2 ∧ k1 = k2 ∧ m1 = m2 ∧ c1 = c2⌝ := by
  unfold txn.rangeResponseIs
  iintro ⟨-, %h, %sl, %ps, #HH, -, #HR, #HS, #HL, #HK, #HM, #HC⟩
    ⟨-, %h', %sl', %ps', #HH', -, #HR', #HS', #HL', #HK', #HM', #HC'⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS'
  subst e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HL HL'
  subst e4
  ihave %e5 := txn.kvsIs_agree _ _ _ $$ HK HK'
  ihave %e6 := typedPointsto_agree_wand _ _ _ _ _ $$ HM HM'
  ihave %e7 := typedPointsto_agree_wand _ _ _ _ _ $$ HC HC'
  ipureintro; exact ⟨e2, e5, e6, e7⟩

/-- A present header: a frozen-or-nil header at the field's value, which a view says is not nil. -/
theorem optHdr_isSome_of (f ph h : Loc) (o : Option HdrC) :
    f ↦□ ph ⊢ optHdr (GF := GF) ph o -∗ f ↦□ h -∗ ⌜h ≠ null⌝ -∗ ⌜o.isSome = true⌝ := by
  cases o with
  | some _ => iintro - - - -; ipureintro; rfl
  | none =>
    simp only [optHdr]
    iintro #H1 %Hn #H2 %Hh
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H2
    exact absurd (e ▸ Hn) Hh

/-! ## A frozen `ResponseOp` and the old view of the same cells -/

/-- The oneof's member type of an old model's response. -/
def opRespTy : OpRespM → go.GoType
  | .range .. => respOpTyR
  | .put .. => respOpTyP
  | .delete .. => respOpTyD
  | .txn .. => respOpTyT

/-- The old view's oneof: its member's type. -/
theorem opRespMsg_resp (p : Loc) (m : OpRespM) :
    opRespMsg (GF := GF) p m ⊢ ∃ w : Loc, structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
      (interface.mkOk (opRespTy m) #w : GoInterface) := by
  cases m with
  | range _ _ _ _ =>
    simp only [opRespMsg, opRespTy]
    iintro ⟨-, %w, %r, #H, -⟩
    iexists w; iexact H
  | put _ _ =>
    simp only [opRespMsg, opRespTy]
    iintro ⟨-, %w, %r, #H, -⟩
    iexists w; iexact H
  | delete _ _ _ =>
    simp only [opRespMsg, opRespTy]
    iintro ⟨-, %w, %r, #H, -⟩
    iexists w; iexact H
  | txn _ _ _ =>
    simp only [opRespMsg, opRespTy]
    iintro ⟨-, %w, %r, %h, %sl, %ps, #H, -⟩
    iexists w; iexact H

mutual
/-- **A frozen `ResponseOp` and the old view of it agree** (by structural recursion): the frozen content's model
is the view's, and the content has a member whose header is present (`respOpOkM`). -/
theorem respOpRoC_tie (p : Loc) : ∀ (c : RespOpC) (m : OpRespM),
    respOpRoC (GF := GF) p c ⊢ opRespMsg p m -∗ ⌜respOpToM c = m ∧ respOpOkM c⌝
  | ⟨none, uf⟩, m => by
    iintro Hc Hm
    ihave ⟨%w', #Hf'⟩ := opRespMsg_resp p m $$ Hm
    simp only [respOpRoC, respOpURo]
    icases Hc with ⟨-, ⟨%iv, #Hf, %Hiv⟩, -, -⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Hf Hf'
    subst Hiv
    cases e
  | ⟨some (.range r), uf⟩, m => by
    iintro Hc Hm
    ihave ⟨%w', #Hf'⟩ := opRespMsg_resp p m $$ Hm
    simp only [respOpRoC, respOpURo]
    icases Hc with ⟨%Hn, ⟨%iv, #Hf, %w, %q, %Hw, #Hq, #Hr⟩, -, -⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Hf Hf'
    rw [Hw.1] at e
    obtain ⟨ht, hw⟩ := mkOk_inj (sem := sem) e
    subst hw
    cases m with
    | range rev kvs more count =>
      simp only [opRespMsg]
      icases Hm with ⟨-, %w2, %r2, #Hf2, #Hq2, #Hres⟩
      ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ Hf Hf2
      rw [Hw.1] at e2
      obtain ⟨-, hw2⟩ := mkOk_inj (sem := sem) e2
      subst hw2
      ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ Hq Hq2
      subst e3
      ihave #Hr' := Hr
      iunfold rangeRespRoC at Hr'
      iunfold rangeRespSubs at Hr'
      icases Hr' with ⟨-, ⟨%ph, %ss, %ps, #H1, -, -, -, -, #Hh, -⟩, -, -⟩
      ihave #Hres2 := Hres
      iunfold txn.rangeResponseIs at Hres2
      icases Hres2 with ⟨-, %h, %sl, %ps', #HH, %Hhn, -⟩
      ihave %hs := optHdr_isSome_of _ ph h r.header $$ H1 Hh HH %Hhn
      ihave #Hv := rangeRespRoC_is q r hs $$ Hr
      ihave %a := txn.rangeResponseIs_agree _ _ _ _ _ _ _ _ _ $$ Hv Hres
      obtain ⟨a1, a2, a3, a4⟩ := a
      ipureintro
      simp only [respOpToM, respOpOkM, a1, a2, a3, a4]
      exact ⟨trivial, hs⟩
    | put _ _ => simp only [opRespTy, respOpTy_RP] at ht
    | delete _ _ _ => simp only [opRespTy, respOpTy_RD] at ht
    | txn _ _ _ => simp only [opRespTy, respOpTy_RT] at ht
  | ⟨some (.put r), uf⟩, m => by
    iintro Hc Hm
    ihave ⟨%w', #Hf'⟩ := opRespMsg_resp p m $$ Hm
    simp only [respOpRoC, respOpURo]
    icases Hc with ⟨%Hn, ⟨%iv, #Hf, %w, %q, %Hw, #Hq, #Hr⟩, -, -⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Hf Hf'
    rw [Hw.1] at e
    obtain ⟨ht, hw⟩ := mkOk_inj (sem := sem) e
    subst hw
    cases m with
    | put rev prev =>
      simp only [opRespMsg]
      icases Hm with ⟨-, %w2, %r2, #Hf2, #Hq2, #Hres⟩
      ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ Hf Hf2
      rw [Hw.1] at e2
      obtain ⟨-, hw2⟩ := mkOk_inj (sem := sem) e2
      subst hw2
      ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ Hq Hq2
      subst e3
      ihave #Hr' := Hr
      iunfold putRespRoC at Hr'
      iunfold putRespSubs at Hr'
      icases Hr' with ⟨-, ⟨%ph, %pk, #H1, -, #Hh, -⟩, -, -⟩
      ihave #Hres2 := Hres
      iunfold txn.putResponseIs at Hres2
      icases Hres2 with ⟨-, %h, %pk', #HH, %Hhn, -⟩
      ihave %hs := optHdr_isSome_of _ ph h r.header $$ H1 Hh HH %Hhn
      ihave #Hv := putRespRoC_is q r hs $$ Hr
      ihave %a := txn.putResponseIs_agree _ _ _ _ _ $$ Hv Hres
      obtain ⟨a1, a2⟩ := a
      ipureintro
      simp only [respOpToM, respOpOkM, a1, a2]
      exact ⟨trivial, hs⟩
    | range _ _ _ _ => simp only [opRespTy, respOpTy_PR] at ht
    | delete _ _ _ => simp only [opRespTy, respOpTy_PD] at ht
    | txn _ _ _ => simp only [opRespTy, respOpTy_PT] at ht
  | ⟨some (.delRange r), uf⟩, m => by
    iintro Hc Hm
    ihave ⟨%w', #Hf'⟩ := opRespMsg_resp p m $$ Hm
    simp only [respOpRoC, respOpURo]
    icases Hc with ⟨%Hn, ⟨%iv, #Hf, %w, %q, %Hw, #Hq, #Hr⟩, -, -⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Hf Hf'
    rw [Hw.1] at e
    obtain ⟨ht, hw⟩ := mkOk_inj (sem := sem) e
    subst hw
    cases m with
    | delete rev n prevs =>
      simp only [opRespMsg]
      icases Hm with ⟨-, %w2, %r2, #Hf2, #Hq2, -, %h, %sl, %ps, #HH, %Hhn, #HR, #HD, #HS, #HL, #HK⟩
      ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ Hf Hf2
      rw [Hw.1] at e2
      obtain ⟨-, hw2⟩ := mkOk_inj (sem := sem) e2
      subst hw2
      ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ Hq Hq2
      subst e3
      ihave #Hr' := Hr
      iunfold delRangeRespRoC at Hr'
      iunfold delRangeRespSubs at Hr'
      icases Hr' with ⟨-, ⟨%ph, %ss, %ps0, #H1, -, -, -, #Hh, -⟩, -, -⟩
      ihave %hs := optHdr_isSome_of _ ph h r.header $$ H1 Hh HH %Hhn
      ihave #Hv := delRangeRespRoC_is q r hs $$ Hr
      icases Hv with ⟨-, %h', %sl', %ps', #HH', -, #HR', #HD', #HS', #HL', #HK'⟩
      ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
      subst e1
      ihave %a1 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
      ihave %a2 := typedPointsto_agree_wand _ _ _ _ _ $$ HD HD'
      ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS'
      subst e4
      ihave %e5 := ownSlice_agree _ _ _ _ _ $$ HL HL'
      subst e5
      ihave %a3 := txn.kvsIs_agree _ _ _ $$ HK HK'
      ipureintro
      simp only [respOpToM, respOpOkM, a1, a2, a3]
      exact ⟨trivial, hs⟩
    | range _ _ _ _ => simp only [opRespTy, respOpTy_DR] at ht
    | put _ _ => simp only [opRespTy, respOpTy_DP] at ht
    | txn _ _ _ => simp only [opRespTy, respOpTy_DT] at ht
  | ⟨some (.txn t), uf⟩, m => by
    iintro Hc Hm
    ihave ⟨%w', #Hf'⟩ := opRespMsg_resp p m $$ Hm
    simp only [respOpRoC, respOpURo]
    icases Hc with ⟨%Hn, ⟨%iv, #Hf, %w, %q, %Hw, #Hq, #Hr⟩, -, -⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Hf Hf'
    rw [Hw.1] at e
    obtain ⟨ht, hw⟩ := mkOk_inj (sem := sem) e
    subst hw
    cases m with
    | txn rev ok resps =>
      simp only [opRespMsg]
      icases Hm with ⟨-, %w2, %r2, %h, %sl, %ps, #Hf2, #Hq2, %Hrn, #HH, %Hhn, #HR, #HS, #HL, #HP, #Hms⟩
      ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ Hf Hf2
      rw [Hw.1] at e2
      obtain ⟨-, hw2⟩ := mkOk_inj (sem := sem) e2
      subst hw2
      ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ Hq Hq2
      subst e3
      ihave #Hin : txnRespInner q rev ok resps $$ []
      · iunfold txnRespInner
        isplitr
        · ipureintro; exact Hrn
        iexists h, sl, ps
        iframe HH HR HS HL HP Hms
        ipureintro; exact Hhn
      ihave %a := txnRespRoC_tie q t rev ok resps $$ Hr Hin
      obtain ⟨a1, a2, a3, a4⟩ := a
      ipureintro
      simp only [respOpToM, respOpOkM, a1, a2, a3]
      exact ⟨trivial, a4⟩
    | range _ _ _ _ => simp only [opRespTy, respOpTy_TR] at ht
    | put _ _ => simp only [opRespTy, respOpTy_TP] at ht
    | delete _ _ _ => simp only [opRespTy, respOpTy_TD] at ht
/-- **A frozen nested `TxnResponse` and the old view of it agree.** -/
theorem txnRespRoC_tie (q : Loc) : ∀ (t : TxnRespC) (rev : w64) (ok : Bool) (resps : List OpRespM),
    txnRespRoC (GF := GF) q t ⊢ txnRespInner q rev ok resps -∗
      ⌜(txnRespToM t).hdr.revision = rev ∧ (txnRespToM t).succeeded = ok ∧ (txnRespToM t).resps = resps ∧
        txnRespOkM t⌝
  | .mk h s rs uf, rev, ok, resps => by
    simp only [txnRespRoC, txnRespToM, txnRespOkM]
    unfold txnRespInner
    iintro ⟨-, ⟨%ph, %s3, %ps3, #A1, #A2, #A3, #A4, #A5, #A6⟩, -, -⟩
      ⟨-, %h2, %sl, %ps, #B1, %Hh2, #B2, #B3, #B4, #B5, #B6⟩
    ihave %hs := optHdr_isSome_of _ ph h2 h $$ A1 A2 B1 %Hh2
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ A1 B1
    subst e1
    ihave #R := optHdr_rev ph h hs $$ A2
    icases R with ⟨-, #Hrev⟩
    ihave %a1 := typedPointsto_agree_wand _ _ _ _ _ $$ Hrev B2
    ihave %a2 := typedPointsto_agree_wand _ _ _ _ _ $$ A3 B3
    ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ A4 B4
    subst e3
    ihave %e4 := ownSlice_agree _ _ _ _ _ $$ A5 B5
    subst e4
    ihave %a3 := respOpsRoC_tie ps3 rs resps $$ A6 B6
    ipureintro
    exact ⟨a1, a2, a3.1, hs, a3.2⟩
/-- **Frozen `ResponseOp`s and the old views of them agree, in order.** -/
theorem respOpsRoC_tie : ∀ (ps : List Loc) (cs : List RespOpC) (ms : List OpRespM),
    respOpsRoC (GF := GF) ps cs ⊢ opRespsMsg ps ms -∗ ⌜respOpsToM cs = ms ∧ respOpsOkM cs⌝
  | [], [], [] => by
    simp only [respOpsRoC, opRespsMsg, respOpsToM, respOpsOkM]
    iintro - -; ipureintro; simp
  | [], [], _ :: _ => by
    simp only [opRespsMsg]
    iintro - %h; exact h.elim
  | [], _ :: _, _ => by
    simp only [respOpsRoC]
    iintro %h -; exact h.elim
  | _ :: _, [], _ => by
    simp only [respOpsRoC]
    iintro %h -; exact h.elim
  | _ :: _, _ :: _, [] => by
    simp only [opRespsMsg]
    iintro - %h; exact h.elim
  | q :: qs, c :: cs, m :: ms => by
    simp only [respOpsRoC, opRespsMsg, respOpsToM, respOpsOkM]
    iintro ⟨#A, #B⟩ ⟨#C, #D⟩
    ihave %a1 := respOpRoC_tie q c m $$ A C
    ihave %a2 := respOpsRoC_tie qs cs ms $$ B D
    ipureintro
    exact ⟨by rw [a1.1, a2.1], a1.2, a2.2⟩
end

/-! ## The handlers' routes to the registered frozen sends (#81 S6R) -/

/-- A key-value's model of its frozen content is itself. -/
theorem kvOfC_kvCOf (kv : EtcdKv) : kvOfC (mvcc.kvCOf kv) = kv := rfl

theorem map_kvOfC_kvCOf (l : List EtcdKv) : (l.map mvcc.kvCOf).map kvOfC = l := by
  simp [List.map_map, Function.comp_def, kvOfC_kvCOf]

theorem optMap_kvOfC_kvCOf (o : Option EtcdKv) : (o.map mvcc.kvCOf).map kvOfC = o := by
  cases o <;> rfl

/-- **A header's five fields read-only, its hidden cells in protobuf's invariant with no unknown fields**: the
header frozen. -/
theorem hdrRoC_of_ro (h : Loc) (hn : h ≠ null) (cid mid rv t ld : w64) :
    structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" h ↦□ cid ⊢
      structFieldRef etcdserverpb.ResponseHeader go!"MemberId" h ↦□ mid -∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rv -∗
      structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" h ↦□ t -∗
      structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" h ↦□ ld -∗
      pbMsg (GF := GF) etcdserverpb.ResponseHeader h [] -∗ hdrRoC h ⟨cid, mid, rv, t, ld, []⟩ := by
  iintro #H1 #H2 #H3 #H4 #H5 #Hp
  unfold hdrRoC hdrCells hdrFields
  isplitr
  · ipureintro; exact hn
  iframe H1 H2 H3 H4 H5 Hp
  ipureintro; exact ufWire_nil _

/-- **The Put handler's route to the registered `send`**: the server's reply (the shared view `txn.putResponseIs`,
its runtime cells `txn.putRespRt`, D12kv) with the header's four ids read-only (the handler's filled header). -/
theorem putRespSend_of_server (resp h : Loc) (rev : w64) (prev : Option EtcdKv) (cid mid t ld : w64) :
    txn.putResponseIs (GF := GF) resp rev prev ⊢ txn.putRespRt resp prev -∗
      structFieldRef etcdserverpb.PutResponse go!"Header" resp ↦□ h -∗
      structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" h ↦□ cid -∗
      structFieldRef etcdserverpb.ResponseHeader go!"MemberId" h ↦□ mid -∗
      structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" h ↦□ t -∗
      structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" h ↦□ ld -∗
      putRespSend resp ⟨⟨cid, mid, rev, t, ld⟩, prev⟩ := by
  iintro #Hv #Hrt #HH #H1 #H2 #H4 #H5
  iunfold txn.putResponseIs at Hv
  icases Hv with ⟨%Hn, %h2, %pk2, #HH2, %Hhn, #HR, -⟩
  iunfold txn.putRespRt at Hrt
  icases Hrt with ⟨#Hpb, %h3, %pk, #HH3, #Hpbh, #HP, #Hok⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH2
  subst h2
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH3
  subst h3
  ihave #Hhr := hdrRoC_of_ro h Hhn cid mid rev t ld $$ H1 H2 HR H4 H5 Hpbh
  unfold putRespSend
  iexists (⟨some ⟨cid, mid, rev, t, ld, []⟩, prev.map mvcc.kvCOf, []⟩ : PutRespC)
  isplitl
  · unfold putRespRoC putRespSubs
    isplitr
    · ipureintro; exact Hn
    isplitl
    · iexists h, pk
      iframe HH HP Hok
      simp only [optHdr]
      iexact Hhr
    iframe Hpb
    ipureintro; exact ufWire_nil _
  · ipureintro
    exact ⟨by simp only [putRespToM, optMap_kvOfC_kvCOf]; rfl, rfl⟩

/-- **The DeleteRange handler's route to the registered `send`** (as `putRespSend_of_server`). -/
theorem delRespSend_of_server (resp h : Loc) (rev : w64) (n : Nat) (prevs : List EtcdKv) (cid mid t ld : w64) :
    txn.deleteRangeResponseIs (GF := GF) resp rev n prevs ⊢ txn.delRangeRespRt resp prevs -∗
      structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" resp ↦□ h -∗
      structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" h ↦□ cid -∗
      structFieldRef etcdserverpb.ResponseHeader go!"MemberId" h ↦□ mid -∗
      structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" h ↦□ t -∗
      structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" h ↦□ ld -∗
      delRespSend resp ⟨⟨cid, mid, rev, t, ld⟩, W64 (n : Int), prevs⟩ := by
  iintro #Hv #Hrt #HH #H1 #H2 #H4 #H5
  iunfold txn.deleteRangeResponseIs at Hv
  icases Hv with ⟨%Hn, %h2, %sl2, %ps2, #HH2, %Hhn, #HR, #HD, -⟩
  iunfold txn.delRangeRespRt at Hrt
  icases Hrt with ⟨#Hpb, %h3, %sl, %ps, #HH3, #Hpbh, #HS, #HL, #Hok⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH2
  subst h2
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH3
  subst h3
  ihave #Hhr := hdrRoC_of_ro h Hhn cid mid rev t ld $$ H1 H2 HR H4 H5 Hpbh
  unfold delRespSend
  iexists (⟨some ⟨cid, mid, rev, t, ld, []⟩, W64 (n : Int), prevs.map mvcc.kvCOf, []⟩ : DelRangeRespC)
  isplitl
  · unfold delRangeRespRoC delRangeRespSubs
    isplitr
    · ipureintro; exact Hn
    isplitl
    · iexists h, sl, ps
      iframe HH HD HS HL Hok
      simp only [optHdr]
      iexact Hhr
    iframe Hpb
    ipureintro; exact ufWire_nil _
  · ipureintro
    exact ⟨by simp only [delRespToM, map_kvOfC_kvCOf]; rfl, rfl⟩

/-- **The Range handler's route to the registered `send`**: the server's reply (the shared view
`txn.rangeResponseIs`, its runtime cells `txn.rangeRespRt`, D12kv: the frozen key-values hold the view's, by
`kvsRoC_kvsIs_agree`) with the header's four ids read-only. -/
theorem rangeRespSend_of_server (resp h : Loc) (rev : w64) (kvs : List EtcdKv) (more : Bool) (count : w64)
    (cid mid t ld : w64) :
    txn.rangeResponseIs (GF := GF) resp rev kvs more count ⊢ txn.rangeRespRt resp -∗
      structFieldRef etcdserverpb.RangeResponse go!"Header" resp ↦□ h -∗
      structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" h ↦□ cid -∗
      structFieldRef etcdserverpb.ResponseHeader go!"MemberId" h ↦□ mid -∗
      structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" h ↦□ t -∗
      structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" h ↦□ ld -∗
      rangeRespSend resp ⟨⟨cid, mid, rev, t, ld⟩, kvs, more, count⟩ := by
  iintro #Hv #Hrt #HH #H1 #H2 #H4 #H5
  iunfold txn.rangeResponseIs at Hv
  icases Hv with ⟨%Hn, %h2, %sl2, %ps2, #HH2, %Hhn, #HR, #HS2, #HL2, #HK, #HM, #HC⟩
  iunfold txn.rangeRespRt at Hrt
  icases Hrt with ⟨#Hpb, %h3, %sl, %ps, %cs, #HH3, #Hpbh, #HS, #HL, #Hok, -⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH2
  subst h2
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH3
  subst h3
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS2
  subst sl2
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ HL HL2
  subst ps2
  ihave %Hcs := kvsRoC_kvsIs_agree ps cs kvs $$ Hok HK
  ihave #Hhr := hdrRoC_of_ro h Hhn cid mid rev t ld $$ H1 H2 HR H4 H5 Hpbh
  unfold rangeRespSend
  iexists (⟨some ⟨cid, mid, rev, t, ld, []⟩, cs, more, count, []⟩ : RangeRespC)
  isplitl
  · unfold rangeRespRoC rangeRespSubs
    isplitr
    · ipureintro; exact Hn
    isplitl
    · iexists h, sl, ps
      iframe HH HS HL HM HC Hok
      simp only [optHdr]
      iexact Hhr
    iframe Hpb
    ipureintro; exact ufWire_nil _
  · ipureintro
    exact ⟨by simp only [rangeRespToM, Hcs]; rfl, rfl⟩

/-- **The Compact handler's route to the registered `send`**: the reply's header field read-only, the header's
five fields read-only, both levels' hidden cells in protobuf's invariant with no unknown fields (`compactOutIs`'s). -/
theorem compactRespSend_of_cells (resp h : Loc) (cid mid rv t ld : w64) (hn : resp ≠ null) (hh : h ≠ null) :
    structFieldRef etcdserverpb.CompactionResponse go!"Header" resp ↦□ h ⊢
      structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" h ↦□ cid -∗
      structFieldRef etcdserverpb.ResponseHeader go!"MemberId" h ↦□ mid -∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rv -∗
      structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" h ↦□ t -∗
      structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" h ↦□ ld -∗
      pbMsg (GF := GF) etcdserverpb.ResponseHeader h [] -∗ pbMsg etcdserverpb.CompactionResponse resp [] -∗
      compactRespSend resp ⟨⟨cid, mid, rv, t, ld⟩⟩ := by
  iintro #HH #H1 #H2 #H3 #H4 #H5 #Hpbh #Hpb
  ihave #Hhr := hdrRoC_of_ro h hh cid mid rv t ld $$ H1 H2 H3 H4 H5 Hpbh
  unfold compactRespSend
  iexists (⟨some ⟨cid, mid, rv, t, ld, []⟩, []⟩ : CompactRespC)
  isplitl
  · unfold compactRespRoC compactRespSubs
    isplitr
    · ipureintro; exact hn
    isplitl
    · iexists h
      iframe HH
      simp only [optHdr]
      iexact Hhr
    iframe Hpb
    ipureintro; exact ufWire_nil _
  · ipureintro; exact ⟨rfl, rfl⟩

end lemmas

end EtcdGrove
end Perennial

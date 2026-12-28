/-
**A decoded `*pb.TxnResponse` is its caller's to keep or to freeze** (K-a2, 2026-12-28): `txnRespDecC_recvOwn`, the
receive side of the registered reply model `pbTxnResponse` (`InvKVConn.lean`) from the decoder's own object
(`EtcdPb.txnRespDecC`: every cell owned). The caller keeps what `client.txnRespMsgK` names (a nested get's reply
whole, the key-values' `Key` fields, the nested headers' pointers, the outer `Succeeded`) or freezes the message
whole, once, after the receipt. By structural recursion over the content, a lemma per member; the fields neither
alternative owns are made read-only before the choice.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnRespCodec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## Key-values -/

/-- **A decoded `KeyValue`, every field kept, or frozen whole** (`kvDecSt_keep` keeps the `Key` field only). -/
theorem kvDecSt_keepO (p : Loc) (k : KvC) (hu : ufWire kvSchema k.uf) :
    kvDecSt (GF := GF) p k ⊢ |={⊤}=> (client.kvIsO p (kvOfC k) ∧ (|={⊤}=> kvRoC p k)) := by
  unfold kvDecSt
  iintro ⟨%v, Hl, Hk, Hv, %Hvs, HUs, -, Hkc⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ks, a2, a3, a4, vs, a6, us, sc⟩
  obtain ⟨h2, h3, h4, h6, -⟩ := Hvs
  simp only at h2 h3 h4 h6 ⊢
  subst h2 h3 h4 h6
  iStructNamed Hl
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imodintro
  isplit
  · unfold client.kvIsO kvOfC
    iexists ks, vs
    iframe Key Hk Hkc CreateRevision ModRevision Version Value Hv Lease
    ipureintro; exact Hl0
  · imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #H1
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CreateRevision with #H2
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ModRevision with #H3
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Version with #H4
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Value with #H5
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Lease with #H6
    imod pbMsg_alloc mvccpb.KeyValue p st sc us k.uf ⊤
      (by show ufWire (pbSchemaOf mvccpb.KeyValue.ty) k.uf
          rw [pbSchemaOf_keyValue]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    unfold kvRoC kvCells kvFields
    isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists ks, vs
      iframe H1 H2 H3 H4 H5 H6 Hk Hv
    iframe Hpb
    ipureintro; exact hu

/-- Each decoded `KeyValue` of a list, kept (as `K` says) or frozen: one choice for the list. -/
theorem kvsDecSt_choice (K : Loc → EtcdKv → IProp GF)
    (hK : ∀ p k, ufWire kvSchema k.uf → kvDecSt (GF := GF) p k ⊢ |={⊤}=> (K p (kvOfC k) ∧ (|={⊤}=> kvRoC p k))) :
    ∀ (ps : List Loc) (ks : List KvC), (∀ k ∈ ks, ufWire kvSchema k.uf) →
    ([∗list] p;k ∈ ps;ks, kvDecSt (GF := GF) p k) ⊢
      |={⊤}=> (([∗list] p;v ∈ ps;ks.map kvOfC, K p v) ∧ (|={⊤}=> [∗list] p;k ∈ ps;ks, kvRoC p k))
  | [], [], _ => by
    iintro -
    imodintro
    isplit
    · rw [List.map_nil]; iapply BigSepL2.bigSepL2_nil.2; itrivial
    · imodintro; iapply BigSepL2.bigSepL2_nil.2; itrivial
  | p :: ps, k :: ks, hu => by
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨A, B⟩
    imod (hK p k (hu k (List.mem_cons_self ..))) $$ A with A
    imod (kvsDecSt_choice K hK ps ks (fun x hx => hu x (List.mem_cons_of_mem _ hx))) $$ B with B
    imodintro
    isplit
    · rw [List.map_cons]
      iapply BigSepL2.bigSepL2_cons.2
      isplitl [A]
      · iapply (and_elim_l (PROP := IProp GF)) $$ A
      · iapply (and_elim_l (PROP := IProp GF)) $$ B
    · imod (and_elim_r (PROP := IProp GF)) $$ A with A
      imod (and_elim_r (PROP := IProp GF)) $$ B with B
      imodintro
      iapply BigSepL2.bigSepL2_cons.2
      iframe A B
  | [], _ :: _, _ => by iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H; cases h
  | _ :: _, [], _ => by iintro H; ihave %h := BigSepL2.bigSepL2_nil_inv_right $$ H; cases h

/-! ## The leaf members -/

/-- **A decoded nested get's reply, kept whole or frozen.** -/
theorem rangeRespDecSt_choice (q : Loc) (r : RangeRespC) (hu : rangeRespUfValid r) (hs : r.header.isSome = true) :
    rangeRespDecSt (GF := GF) q r ⊢ |={⊤}=> (
      (⌜q ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
        structFieldRef etcdserverpb.RangeResponse go!"Header" q ↦ h ∗ ⌜h ≠ null⌝ ∗
        structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ (optHdrM r.header).revision ∗
        structFieldRef etcdserverpb.RangeResponse go!"Kvs" q ↦ sl ∗ sl ↦* ps ∗
        ownSliceCap Loc sl (DFrac.own 1) ∗ client.kvsIsO ps (r.kvs.map kvOfC) ∗
        structFieldRef etcdserverpb.RangeResponse go!"More" q ↦ r.more ∗
        structFieldRef etcdserverpb.RangeResponse go!"Count" q ↦ r.count) ∧
      (|={⊤}=> rangeRespRoC q r)) := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold rangeRespDecSt
  iintro ⟨%v, Hl, Hh, %Hd, ⟨%ps, Hps, Hcap, Hks⟩, HUs, -⟩
  imod (optHdrDec_freeze v.Header' r.header hu1 ⊤) $$ Hh with #Hh
  imod (kvsDecSt_choice client.kvIsO kvDecSt_keepO ps r.kvs hu2) $$ Hks with Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph, ss, mo, co, us, sc⟩
  obtain ⟨h1, h2⟩ := Hd
  simp only at h1 h2 ⊢
  subst h1 h2
  iStructNamed Hl
  ihave #R := optHdr_rev ph r.header hs $$ Hh
  icases R with ⟨%Hph, #Hrev⟩
  imodintro
  isplit
  · isplitr
    · ipureintro; exact Hl0
    iexists ph, ss, ps
    iframe Header Hrev Kvs Hps Hcap More Count
    isplitr
    · ipureintro; exact Hph
    unfold client.kvsIsO
    iapply (and_elim_l (PROP := IProp GF)) $$ Hks
  · imod (and_elim_r (PROP := IProp GF)) $$ Hks with #Hks
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Kvs with #F2
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ More with #F3
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Count with #F4
    imod ownSlice_persist _ _ _ $$ Hps with #Hps
    imod pbMsg_alloc etcdserverpb.RangeResponse q st sc us r.uf ⊤
      (by show ufWire (pbSchemaOf etcdserverpb.RangeResponse.ty) r.uf
          rw [pbSchemaOf_rangeResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    unfold rangeRespRoC rangeRespSubs
    isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists ph, ss, ps
      iframe F1 F2 F3 F4 Hps Hh Hks
    iframe Hpb
    ipureintro; exact hu0

/-- **A decoded nested put's reply, its header pointer and its previous key-value's `Key` kept, or frozen.** -/
theorem putRespDecSt_choice (q : Loc) (r : PutRespC) (hu : putRespUfValid r) (hs : r.header.isSome = true) :
    putRespDecSt (GF := GF) q r ⊢ |={⊤}=> (
      (⌜q ≠ null⌝ ∗ ∃ (h pk : Loc),
        structFieldRef etcdserverpb.PutResponse go!"Header" q ↦ h ∗ ⌜h ≠ null⌝ ∗
        structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ (optHdrM r.header).revision ∗
        structFieldRef etcdserverpb.PutResponse go!"PrevKv" q ↦□ pk ∗
        match r.prevKv.map kvOfC with
        | none => iprop(⌜pk = null⌝)
        | some v => iprop(⌜pk ≠ null⌝ ∗ client.kvIsK pk v)) ∧
      (|={⊤}=> putRespRoC q r)) := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold putRespDecSt
  iintro ⟨%v, Hl, Hh, Hk, HUs, -⟩
  imod (optHdrDec_freeze v.Header' r.header hu1 ⊤) $$ Hh with #Hh
  imod (optKvDec_keep v.PrevKv' r.prevKv hu2) $$ Hk with Hk
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph, pk, us, sc⟩
  simp only
  iStructNamed Hl
  ihave #R := optHdr_rev ph r.header hs $$ Hh
  icases R with ⟨%Hph, #Hrev⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #F2
  imodintro
  isplit
  · isplitr
    · ipureintro; exact Hl0
    iexists ph, pk
    iframe Header Hrev F2
    isplitr
    · ipureintro; exact Hph
    iapply (and_elim_l (PROP := IProp GF)) $$ Hk
  · imod (and_elim_r (PROP := IProp GF)) $$ Hk with #Hk
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
    imod pbMsg_alloc etcdserverpb.PutResponse q st sc us r.uf ⊤
      (by show ufWire (pbSchemaOf etcdserverpb.PutResponse.ty) r.uf
          rw [pbSchemaOf_putResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    unfold putRespRoC putRespSubs
    isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists ph, pk
      iframe F1 F2 Hh Hk
    iframe Hpb
    ipureintro; exact hu0

/-- **A decoded nested delete's reply, its header pointer and its previous key-values' `Key`s kept, or frozen.** -/
theorem delRangeRespDecSt_choice (q : Loc) (r : DelRangeRespC) (hu : delRangeRespUfValid r)
    (hs : r.header.isSome = true) :
    delRangeRespDecSt (GF := GF) q r ⊢ |={⊤}=> (
      (⌜q ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
        structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" q ↦ h ∗ ⌜h ≠ null⌝ ∗
        structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ (optHdrM r.header).revision ∗
        structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" q ↦□ r.deleted ∗
        structFieldRef etcdserverpb.DeleteRangeResponse go!"PrevKvs" q ↦□ sl ∗ sl ↦*□ ps ∗
        client.kvsIsK ps (r.prevKvs.map kvOfC)) ∧
      (|={⊤}=> delRangeRespRoC q r)) := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold delRangeRespDecSt
  iintro ⟨%v, Hl, Hh, %Hd, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  imod (optHdrDec_freeze v.Header' r.header hu1 ⊤) $$ Hh with #Hh
  imod (kvsDecSt_choice client.kvIsK kvDecSt_keep ps r.prevKvs hu2) $$ Hks with Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph, dl, ss, us, sc⟩
  simp only at Hd ⊢
  subst Hd
  iStructNamed Hl
  ihave #R := optHdr_rev ph r.header hs $$ Hh
  icases R with ⟨%Hph, #Hrev⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Deleted with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKvs with #F3
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imodintro
  isplit
  · isplitr
    · ipureintro; exact Hl0
    iexists ph, ss, ps
    iframe Header Hrev F2 F3 Hps
    isplitr
    · ipureintro; exact Hph
    unfold client.kvsIsK
    iapply (and_elim_l (PROP := IProp GF)) $$ Hks
  · imod (and_elim_r (PROP := IProp GF)) $$ Hks with #Hks
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
    imod pbMsg_alloc etcdserverpb.DeleteRangeResponse q st sc us r.uf ⊤
      (by show ufWire (pbSchemaOf etcdserverpb.DeleteRangeResponse.ty) r.uf
          rw [pbSchemaOf_delRangeResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    unfold delRangeRespRoC delRangeRespSubs
    isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists ph, ss, ps
      iframe F1 F2 F3 Hps Hh Hks
    iframe Hpb
    ipureintro; exact hu0

/-! ## The nested types, together -/

/-- **A decoded `ResponseOp`'s own cells, read-only** (both alternatives have them so). -/
theorem respOpDec_shell (p : Loc) (v : etcdserverpb.ResponseOp) (uf : List w8) (hu : ufWire respOpSchema uf) :
    (p ↦ v ∗ v.unknownFields' ↦* uf : IProp GF) ⊢ |={⊤}=> (⌜p ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□ v.Response' ∗ pbMsg etcdserverpb.ResponseOp p uf) := by
  iintro ⟨Hl, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, rq, us, sc⟩
  simp only
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Response with #H1
  imod pbMsg_alloc etcdserverpb.ResponseOp p st sc us uf ⊤
    (by show ufWire (pbSchemaOf etcdserverpb.ResponseOp.ty) uf
        rw [pbSchemaOf_respOp]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  iframe H1 Hpb
  ipureintro; exact Hl0

theorem txnRespToM_eq (t : TxnRespC) :
    txnRespToM t = ⟨optHdrM t.header, t.succeeded, respOpsToM t.responses⟩ := by
  rcases t with ⟨h, s, rs, uf⟩; rfl

theorem txnRespOkM_iff (t : TxnRespC) : txnRespOkM t ↔ t.header.isSome = true ∧ respOpsOkM t.responses := by
  rcases t with ⟨h, s, rs, uf⟩; exact Iff.rfl

/-- **A frozen `TxnResponse` from its frozen parts.** -/
theorem txnRespRoC_intro (l : Loc) (t : TxnRespC) (ph : Loc) (sl : GoSlice) (ps : List Loc) (hl : l ≠ null)
    (hu : ufWire txnRespSchema t.uf) :
    structFieldRef etcdserverpb.TxnResponse go!"Header" l ↦□ ph ∗ optHdr (GF := GF) ph t.header ∗
      structFieldRef etcdserverpb.TxnResponse go!"Succeeded" l ↦□ t.succeeded ∗
      structFieldRef etcdserverpb.TxnResponse go!"Responses" l ↦□ sl ∗ sl ↦*□ ps ∗ respOpsRoC ps t.responses ∗
      pbMsg etcdserverpb.TxnResponse l t.uf ⊢ txnRespRoC l t := by
  rcases t with ⟨h, s, rs, uf⟩
  simp only [txnRespRoC, TxnRespC.header, TxnRespC.succeeded, TxnRespC.responses, TxnRespC.uf]
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7⟩
  isplitr
  · ipureintro; exact hl
  isplitr
  · iexists ph, sl, ps
    iframe H1 H2 H3 H4 H5 H6
  iframe H7
  ipureintro; exact hu

mutual
/-- **A decoded operation's response, kept (`client.opRespMsgK`) or frozen.** -/
theorem respOpDecSt_choice (p : Loc) : ∀ c : RespOpC, respOpUfOk c → respOpOkM c →
    respOpDecSt (GF := GF) p c ⊢ |={⊤}=> (client.opRespMsgK p (respOpToM c) ∧ (|={⊤}=> respOpRoC p c))
  | ⟨none, _⟩, _, hk => by simp only [respOpOkM] at hk
  | ⟨some (.range r), uf⟩, hu, hk => by
    have hu' := (respOpUfOk_iff ⟨some (.range r), uf⟩).1 hu
    simp only [respOpDecSt, respOpUDec, respOpToM, respOpRoC, respOpURo, client.opRespMsgK]
    iintro ⟨%v, Hl, ⟨%w, %q, %hw, HW, HQ⟩, HUs, -⟩
    imod (respOpDec_shell p v uf hu'.1) $$ [$Hl $HUs] with ⟨%Hp, #H1, #Hpb⟩
    rw [hw.1]
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (rangeRespDecSt_choice q r ((respOpUUfOk_range r).1 hu'.2) hk) $$ HQ with HQ
    imodintro
    isplit
    · icases (and_elim_l (PROP := IProp GF)) $$ HQ with ⟨%Hq, %h, %sl, %ps, HQ⟩
      isplitr
      · ipureintro; exact Hp
      iexists w, q, h, sl, ps
      isplitr
      · iexact H1
      isplitr
      · iexact HW
      isplitr
      · ipureintro; exact Hq
      iexact HQ
    · imod (and_elim_r (PROP := IProp GF)) $$ HQ with #HQ
      imodintro
      isplitr
      · ipureintro; exact Hp
      isplitr
      · iexists _
        isplitr
        · iexact H1
        iexists w, q; iframe HW HQ; ipureintro; exact ⟨rfl, hw.2⟩
      iframe Hpb
      ipureintro; exact hu'.1
  | ⟨some (.put r), uf⟩, hu, hk => by
    have hu' := (respOpUfOk_iff ⟨some (.put r), uf⟩).1 hu
    simp only [respOpDecSt, respOpUDec, respOpToM, respOpRoC, respOpURo, client.opRespMsgK]
    iintro ⟨%v, Hl, ⟨%w, %q, %hw, HW, HQ⟩, HUs, -⟩
    imod (respOpDec_shell p v uf hu'.1) $$ [$Hl $HUs] with ⟨%Hp, #H1, #Hpb⟩
    rw [hw.1]
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (putRespDecSt_choice q r ((respOpUUfOk_put r).1 hu'.2) hk) $$ HQ with HQ
    imodintro
    isplit
    · icases (and_elim_l (PROP := IProp GF)) $$ HQ with ⟨%Hq, %h, %pk, HQ⟩
      isplitr
      · ipureintro; exact Hp
      iexists w, q, h, pk
      isplitr
      · iexact H1
      isplitr
      · iexact HW
      isplitr
      · ipureintro; exact Hq
      iexact HQ
    · imod (and_elim_r (PROP := IProp GF)) $$ HQ with #HQ
      imodintro
      isplitr
      · ipureintro; exact Hp
      isplitr
      · iexists _
        isplitr
        · iexact H1
        iexists w, q; iframe HW HQ; ipureintro; exact ⟨rfl, hw.2⟩
      iframe Hpb
      ipureintro; exact hu'.1
  | ⟨some (.delRange r), uf⟩, hu, hk => by
    have hu' := (respOpUfOk_iff ⟨some (.delRange r), uf⟩).1 hu
    simp only [respOpDecSt, respOpUDec, respOpToM, respOpRoC, respOpURo, client.opRespMsgK]
    iintro ⟨%v, Hl, ⟨%w, %q, %hw, HW, HQ⟩, HUs, -⟩
    imod (respOpDec_shell p v uf hu'.1) $$ [$Hl $HUs] with ⟨%Hp, #H1, #Hpb⟩
    rw [hw.1]
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (delRangeRespDecSt_choice q r ((respOpUUfOk_delRange r).1 hu'.2) hk) $$ HQ with HQ
    imodintro
    isplit
    · icases (and_elim_l (PROP := IProp GF)) $$ HQ with ⟨%Hq, HQ⟩
      isplitr
      · ipureintro; exact Hp
      iexists w, q
      isplitr
      · iexact H1
      isplitr
      · iexact HW
      isplitr
      · ipureintro; exact Hq
      iexact HQ
    · imod (and_elim_r (PROP := IProp GF)) $$ HQ with #HQ
      imodintro
      isplitr
      · ipureintro; exact Hp
      isplitr
      · iexists _
        isplitr
        · iexact H1
        iexists w, q; iframe HW HQ; ipureintro; exact ⟨rfl, hw.2⟩
      iframe Hpb
      ipureintro; exact hu'.1
  | ⟨some (.txn t), uf⟩, hu, hk => by
    have hu' := (respOpUfOk_iff ⟨some (.txn t), uf⟩).1 hu
    have hut := (respOpUUfOk_txn t).1 hu'.2
    simp only [respOpDecSt, respOpUDec, respOpToM, respOpRoC, respOpURo, client.opRespMsgK]
    iintro ⟨%v, Hl, ⟨%w, %q, %hw, HW, HQ⟩, HUs, -⟩
    imod (respOpDec_shell p v uf hu'.1) $$ [$Hl $HUs] with ⟨%Hp, #H1, #Hpb⟩
    rw [hw.1]
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (txnRespDecSt_parts q t hut hk) $$ HQ with ⟨%ph, %sl, %ps, %Hq, HH, #Hh, HS, #HR, #Hsl, #Hpq, Hrs⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HS with #HS
    imodintro
    rw [txnRespToM_eq t]
    isplit
    · ihave #R := optHdr_rev ph t.header ((txnRespOkM_iff t).1 hk).1 $$ Hh
      icases R with ⟨%Hph, #Hrev⟩
      isplitr
      · ipureintro; exact Hp
      iexists w, q, ph, sl, ps
      iframe H1 HW HH Hrev HS HR Hsl
      isplitr
      · ipureintro; exact Hq
      isplitr
      · ipureintro; exact Hph
      iapply (and_elim_l (PROP := IProp GF)) $$ Hrs
    · imod (and_elim_r (PROP := IProp GF)) $$ Hrs with #Hrs
      imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HH with #HH
      imodintro
      isplitr
      · ipureintro; exact Hp
      isplitr
      · iexists _
        isplitr
        · iexact H1
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; exact ⟨rfl, hw.2⟩
        iapply (txnRespRoC_intro q t ph sl ps Hq ((txnRespUfOk_iff t).1 hut).1)
        iframe HH Hh HS HR Hsl Hrs Hpq
      iframe Hpb
      ipureintro; exact hu'.1
/-- **A decoded transaction reply, its header pointer and `Succeeded` still owned**, its responses kept or frozen: a
nested reply and the outer one keep different fields of these. -/
theorem txnRespDecSt_parts (l : Loc) : ∀ t : TxnRespC, txnRespUfOk t → txnRespOkM t →
    txnRespDecSt (GF := GF) l t ⊢ |={⊤}=> ∃ (ph : Loc) (sl : GoSlice) (ps : List Loc), ⌜l ≠ null⌝ ∗
      structFieldRef etcdserverpb.TxnResponse go!"Header" l ↦ ph ∗ optHdr ph t.header ∗
      structFieldRef etcdserverpb.TxnResponse go!"Succeeded" l ↦ t.succeeded ∗
      structFieldRef etcdserverpb.TxnResponse go!"Responses" l ↦□ sl ∗ sl ↦*□ ps ∗
      pbMsg etcdserverpb.TxnResponse l t.uf ∗
      (client.opRespsMsgK ps (respOpsToM t.responses) ∧ (|={⊤}=> respOpsRoC ps t.responses))
  | .mk h s rs uf, hu, hk => by
    have hu' := (txnRespUfOk_iff (.mk h s rs uf)).1 hu
    have hk' := (txnRespOkM_iff (.mk h s rs uf)).1 hk
    simp only [txnRespDecSt, TxnRespC.header, TxnRespC.succeeded, TxnRespC.responses, TxnRespC.uf]
    iintro ⟨%v, Hl, Hh, %Hs, ⟨%ps3, HS3, -, H3s⟩, HUs, -⟩
    imod (optHdrDec_freeze v.Header' h hu'.2.1 ⊤) $$ Hh with #Hh
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, ph, sb, sl3, us, sc⟩
    simp only at Hs ⊢
    subst Hs
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Responses with #F3
    imod ownSlice_persist _ _ _ $$ HS3 with #HS3
    imod (respOpsDecSt_choice ps3 rs hu'.2.2 hk'.2) $$ H3s with H3s
    imod pbMsg_alloc etcdserverpb.TxnResponse l st sc us uf ⊤
      (by show ufWire (pbSchemaOf etcdserverpb.TxnResponse.ty) uf
          rw [pbSchemaOf_txnResp]; exact ufWire_nilSchema hu'.1) $$ [state sizeCache unknownFields HUs]
      with #Hpb
    · iframe
    imodintro
    iexists ph, sl3, ps3
    iframe Header Hh Succeeded F3 HS3 Hpb H3s
    ipureintro; exact Hl0
/-- Each decoded response, kept or frozen: one choice for the list. -/
theorem respOpsDecSt_choice : ∀ (ps : List Loc) (cs : List RespOpC), (∀ c ∈ cs, respOpUfOk c) → respOpsOkM cs →
    respOpsDecSt (GF := GF) ps cs ⊢ |={⊤}=> (client.opRespsMsgK ps (respOpsToM cs) ∧ (|={⊤}=> respOpsRoC ps cs))
  | [], [], _, _ => by
    simp only [respOpsDecSt, respOpsRoC, respOpsToM, client.opRespsMsgK]
    iintro -
    imodintro
    isplit
    · itrivial
    · imodintro; itrivial
  | q :: qs, c :: cs, hu, hk => by
    simp only [respOpsOkM] at hk
    simp only [respOpsDecSt, respOpsRoC, respOpsToM, client.opRespsMsgK]
    iintro ⟨A, B⟩
    imod (respOpDecSt_choice q c (respOpsUfOk_cons hu).1 hk.1) $$ A with A
    imod (respOpsDecSt_choice qs cs (respOpsUfOk_cons hu).2 hk.2) $$ B with B
    imodintro
    isplit
    · isplitl [A]
      · iapply (and_elim_l (PROP := IProp GF)) $$ A
      · iapply (and_elim_l (PROP := IProp GF)) $$ B
    · imod (and_elim_r (PROP := IProp GF)) $$ A with A
      imod (and_elim_r (PROP := IProp GF)) $$ B with B
      imodintro
      iframe A B
  | [], _ :: _, _, _ => by simp only [respOpsDecSt]; iintro %h; exact h.elim
  | _ :: _, [], _, _ => by simp only [respOpsDecSt]; iintro %h; exact h.elim
end

/-! ## The registered model -/

/-- **A decoded `TxnResponse` is the caller's copy of the registered model** (`pbTxnResponse`'s `recvOwn`): kept as
`client.txnRespMsgK` says, or frozen whole, for sending on. -/
theorem txnRespDecC_recvOwn (l : Loc) (t : TxnRespC) (hk : txnRespOkM t) (hd : txnRespDepth t ≤ pbRecursionLimit) :
    txnRespDecC (GF := GF) l t ⊢ |={⊤}=> (⌜l ≠ null⌝ ∗
      (client.txnRespMsgK l (txnRespToM t) ∧ (|={⊤}=> txnRespSend l (txnRespToM t)))) := by
  unfold txnRespDecC
  iintro ⟨H, %hu⟩
  imod (txnRespDecSt_parts l t hu hk) $$ H with ⟨%ph, %sl, %ps, %Hl, HH, #Hh, HS, #HR, #Hsl, #Hpb, Hrs⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HH with #HH
  imodintro
  isplitr
  · ipureintro; exact Hl
  isplit
  · rw [txnRespToM_eq t]
    unfold client.txnRespMsgK
    isplitr
    · ipureintro; exact Hl
    iexists ph, sl, ps
    iframe HH HS HR Hsl
    isplitr
    · iapply (optHdr_hdrFull ph t.header ((txnRespOkM_iff t).1 hk).1)
      iexact Hh
    iapply (and_elim_l (PROP := IProp GF)) $$ Hrs
  · imod (and_elim_r (PROP := IProp GF)) $$ Hrs with #Hrs
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HS with #HS
    imodintro
    unfold txnRespSend
    iexists t
    isplitr
    · iapply (txnRespRoC_intro l t ph sl ps Hl ((txnRespUfOk_iff t).1 hu).1)
      iframe HH Hh HS HR Hsl Hrs Hpb
    · ipureintro; exact ⟨rfl, hk, hd⟩

/-- **The registered `pbTxnResponse`'s sends marshal** (`SendMarshalsW`, at the identity projection): a sender's
content is within the recursion limit (`txnRespSend`), which `Marshal` does not check. -/
theorem pbTxnResponse_sendMarshals :
    (pbTxnResponse (GF := GF)).SendMarshalsW (fun m => m) txnRespRepEnc pbTxnRespC pbTxnRespO txnRespToM := by
  intro l m
  change txnRespSend l m ⊢ _
  unfold txnRespSend
  iintro ⟨%t, #Ht, %Hm⟩
  obtain ⟨rfl, hok, hd⟩ := Hm
  ihave %Hu := txnRespRoC_valid l t $$ Ht
  iexists PbHold.frozen, t
  simp only [pbHeld, pbTxnRespC_roC]
  isplitr
  · ipureintro
    exact ⟨rfl, hd, ⟨t, rfl, ⟨hd, Hu, hok⟩, rfl⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
  isplitr
  · iexact Ht
  · iintro -
    simp only [pbTxnResponse]
    unfold txnRespSend
    iexists t
    isplitr
    · iexact Ht
    · ipureintro; exact ⟨rfl, hok, hd⟩

/-- **The registered `pbTxnResponse` is protobuf's codec at `pbTxnRespC`** (no hypothesis: its `send` is the frozen
object, and the caller's `recvOwn` comes of the decoder's own, `txnRespDecC_recvOwn`). -/
theorem pbTxnResponse_codecAt :
    (pbTxnResponse (GF := GF)).CodecAtE txnRespRepEnc pbTxnRespC pbTxnRespO txnRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨t, rfl, ⟨hm, hu, -⟩, rfl⟩
    exact ⟨t, rfl, hm, (pbTxnRespC_ufValid t).2 hu, rfl⟩
  · -- the sender's message: frozen, comes back; its content marshals
    exact ProtoMsg.sendMarshalsW_send pbTxnResponse_sendMarshals
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.TxnResponse)) ⊢ txnRespAny l
    unfold txnRespAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message
    intro l t _ huniq henc
    obtain ⟨t', ht', ⟨hm', hu', hok'⟩, heq⟩ := henc
    have htt : t' = t := huniq t' hm' ((pbTxnRespC_ufValid t').2 hu') heq.symm
    subst htt
    exact txnRespDecC_recvOwn l t' hok' hm'

end defs

end EtcdGrove
end Perennial

/- A decoded transaction reply can be consumed by a client or frozen for
   forwarding. This choice covers all nested replies and is made once.
   Only the outermost reply needs the sender's recursion bound. -/
module

public import Proof.go_etcd_io.etcd.client.v3.Forward.InnerReply
public import Proof.go_etcd_io.etcd.client.v3.Forward.WrapReply
public import Proof.go_etcd_io.etcd.client.v3.Forward.ReplyDepth

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.Forward
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb go_etcd_io.etcd.api.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

private def opChoice (p : Loc) (m : OpRespM) : IProp GF :=
  iprop(client.opRespMsgK p m ∧ (|={⊤}=> ∃ c : RespOpC, respOpRoC p c ∗
    ⌜respOpToM c = m ∧ respOpOkM c⌝))

-- Nested headers stay writable while a client processes a transaction.
-- The outer header is read-only even for a client that modifies its keys;
-- the outer Succeeded is the client's, a nested one read-only.
private def txnChoice (top : Bool) (l : Loc) (m : TxnRespM) : IProp GF :=
  iprop((if top then client.txnRespMsgK l m else txnRespMsgKH l m) ∧ (|={⊤}=> ∃ t : TxnRespC, txnRespRoC l t ∗
    ⌜txnRespToM t = m ∧ txnRespOkM t⌝))

private theorem listChoice : ∀ (ms : List OpRespM) (ps : List Loc),
    ([∗list] m;p ∈ ms;ps, opChoice (GF := GF) p m) ⊢
      client.opRespsMsgK ps ms ∧ (|={⊤}=> ∃ cs : List RespOpC,
        respOpsRoC ps cs ∗ ⌜respOpsToM cs = ms ∧ respOpsOkM cs⌝)
  | [], [] => by
    iintro -
    isplit
    · simp only [client.opRespsMsgK]; itrivial
    imodintro
    iexists []
    simp only [respOpsRoC, respOpsToM, respOpsOkM]
    isplitr
    · itrivial
    ipureintro; exact ⟨trivial, trivial⟩
  | m :: ms, p :: ps => by
    iintro ⟨H, Hs⟩
    ihave Hs := listChoice ms ps $$ Hs
    iunfold opChoice at H
    isplit
    · simp only [client.opRespsMsgK]
      isplitl [H]
      · iapply (and_elim_l (PROP := IProp GF)) $$ H
      iapply (and_elim_l (PROP := IProp GF)) $$ Hs
    imod (and_elim_r (PROP := IProp GF)) $$ H with ⟨%c, Hc, %hc⟩
    imod (and_elim_r (PROP := IProp GF)) $$ Hs with ⟨%cs, Hcs, %hcs⟩
    imodintro
    iexists (c :: cs)
    simp only [respOpsRoC, respOpsToM, respOpsOkM]
    iframe Hc Hcs
    ipureintro; exact ⟨by rw [hc.1, hcs.1], hc.2, hcs.2⟩
  | [], _ :: _ => by iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | _ :: _, [] => by iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl

variable [go_etcd_io.etcd.client.v3.Assumptions]

private def RespStore (rs : List OpRespM) (bt : VTree) : Prop :=
  ∀ Φ : val → IProp GF,
    (∀ (xs : List Loc) (sl : GoSlice), ⌜xs.length < 2 ^ 63 ∧ (xs = [] → sl = slice.nil)⌝ -∗
      ([∗list] a;x ∈ rs;xs, opChoice x a) -∗ sl ↦* xs -∗ ownSliceCap Loc sl (DFrac.own 1) -∗ Φ #sl) ⊢
      treeWp bt Φ

/-- **A transaction response's fields, stored.** -/
private theorem treeWp_txnChoice (top : Bool) (hdr : HdrM) (ok : Bool) (rs : List OpRespM) (rsT : VTree)
    (hR : RespStore (GF := GF) rs rsT) (Φ : val → IProp GF) :
    (∀ x : etcdserverpb.TxnResponse, (∀ p : Loc, p ↦ x ={⊤}=∗ txnChoice top p ⟨hdr, ok, rs⟩) -∗ Φ #x) ⊢
      treeWp (txnRespStrct hdr ok rsT) Φ := by
  iintro H
  simp only [txnRespStrct, treeWp, treeWpL]
  iapply treeWp_frozenHdr
  iintro %h #Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  isplitr
  · ipureintro; exact isPanic_intoVal _
  iapply (hR _)
  iintro %xs %sl %Hs Hrs Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iapply H
  iintro %p Hp
  ihave %Hnn := typedPointsto_not_null $$ Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨Hms, HH, HS, HR, Hu, Hsc, -⟩
  imod pbMsg_alloc_nil etcdserverpb.TxnResponse p _ _ ⊤ $$ [Hms Hsc Hu] with #Hpb
  · iframe Hms Hsc Hu
  imod (typedPointsto_dfractional (GF := GF) _ sl).dfractional_persist _ $$ HR with #HR
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  ihave Hrs := listChoice rs xs $$ Hrs
  imod (show (structFieldRef etcdserverpb.TxnResponse go!"Header" p ↦ h : IProp GF) ⊢
      |={⊤}=> structFieldRef etcdserverpb.TxnResponse go!"Header" p ↦{if top then DFrac.discard else DFrac.own 1} h from by
      cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · iintro H; imodintro; iexact H
      iintro H
      imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ H with #H
      imodintro; iexact H) $$ HH with HH
  imod (show (structFieldRef etcdserverpb.TxnResponse go!"Succeeded" p ↦ ok : IProp GF) ⊢
      |={⊤}=> structFieldRef etcdserverpb.TxnResponse go!"Succeeded" p ↦{if top then DFrac.own 1 else DFrac.discard} ok from by
      cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · iintro H
        imod (typedPointsto_dfractional (GF := GF) _ ok).dfractional_persist _ $$ H with #H
        imodintro; iexact H
      iintro H; imodintro; iexact H) $$ HS with HS
  imodintro
  unfold txnChoice
  isplit
  · ihave Hhf := optHdr_hdrFull h (some (wireHdr hdr)) rfl $$ []
    · simp only [optHdr]; iexact Hh
    ihave Hrs := (and_elim_l (PROP := IProp GF)) $$ Hrs
    cases top <;> simp only [Bool.false_eq_true, ↓reduceIte, txnRespMsgKH, client.txnRespMsgK] <;>
      isplitr
    · ipureintro; exact Hnn
    · iexists h, sl, xs; iframe HH HS HR Hsl Hrs; iExactEq Hhf; rfl
    · ipureintro; exact Hnn
    · iexists h, sl, xs; iframe HH HS HR Hsl Hrs; iExactEq Hhf; rfl
  imod (and_elim_r (PROP := IProp GF)) $$ Hrs with ⟨%cs, Hcs, %hc⟩
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imod (typedPointsto_dfractional (GF := GF) _ ok).dfractional_persist _ $$ HS with #HS
  imodintro
  iexists (TxnRespC.mk (some (wireHdr hdr)) ok cs [])
  isplitl [Hcs]
  · simp only [txnRespRoC, optHdr]
    isplitr
    · ipureintro; exact Hnn
    isplitl [Hcs]
    · iexists h, sl, xs
      iframe HH Hh HS HR Hsl Hcs
    iframe Hpb
    ipureintro; exact ufWire_nil _
  ipureintro
  simp only [txnRespToM, txnRespOkM, hc.1]
  exact ⟨rfl, rfl, hc.2⟩

-- Each nested reply keeps both alternatives until its parent chooses.
mutual
/-- **An operation's response, stored**, a nested transaction's recursively. -/
private theorem treeWp_opChoice : ∀ (m : OpRespM) (Φ : val → IProp GF),
    (∀ p : Loc, opChoice p m -∗ Φ #p) ⊢ treeWp (respOpTree m) Φ
  | .range rev kvs more count, Φ => by
    iintro H
    simp only [respOpTree]
    iapply (treeWp_wrapResponseRangeFrozen _ (fun r => iprop(rangeRespMsgKF r ⟨revHdr rev, kvs, more, count⟩ ∧ (|={⊤}=> rangeRespSend r ⟨revHdr rev, kvs, more, count⟩)))
      (fun Ψ => treeWp_rangeRespPChoice _ Ψ))
    iintro %p %w %r %Hnn %Hwn #Hpb #HR #HW Hr
    iapply H
    unfold opChoice
    isplit
    · ihave Hr := (and_elim_l (PROP := IProp GF)) $$ Hr
      simp only [client.opRespMsgK]
      icases rangeRespMsgKF_rev r rev kvs more count $$ Hr with
        ⟨%Hrn, %h, %sl, %ps, HH, %Hhn, #Hrev, HK, Hsl, Hcap, Hkvs, HM, HC⟩
      isplitr
      · ipureintro; exact Hnn
      iexists w, r, h, sl, ps
      iframe HR HW HH Hrev HK Hsl Hcap Hkvs HM HC
      isplitr
      · ipureintro; exact Hrn
      ipureintro; exact Hhn
    imod (and_elim_r (PROP := IProp GF)) $$ Hr with Hc
    iunfold rangeRespSend at Hc
    icases Hc with ⟨%c, #Hc, %hc⟩
    imodintro
    iexists (⟨some (.range c), []⟩ : RespOpC)
    isplitr
    · simp only [respOpRoC]
      isplitr
      · ipureintro; exact Hnn
      isplitr
      · iexists _
        iframe HR
        simp only [respOpURo]
        iexists w, r
        iframe HW Hc
        ipureintro; exact ⟨rfl, Hwn⟩
      iframe Hpb
      ipureintro; exact ufWire_nil _
    ipureintro
    refine ⟨?_, hc.2⟩
    exact congrArg (fun m : RangeRespM => OpRespM.range m.hdr.revision m.kvs m.more m.count) hc.1
  | .put rev prev, Φ => by
    iintro H
    simp only [respOpTree]
    iapply (treeWp_wrapResponsePutFrozen _ (fun r => iprop(putRespMsgKH r ⟨revHdr rev, prev⟩ ∧ (|={⊤}=> putRespSend r ⟨revHdr rev, prev⟩)))
      (fun Ψ => treeWp_putRespPChoice _ Ψ))
    iintro %p %w %r %Hnn %Hwn #Hpb #HR #HW Hr
    iapply H
    unfold opChoice
    isplit
    · ihave Hr := (and_elim_l (PROP := IProp GF)) $$ Hr
      simp only [client.opRespMsgK]
      icases putRespMsgK_rev r rev prev $$ Hr with ⟨%Hrn, %h, %pk, HH, %Hhn, #Hrev, #HP, Hpk⟩
      isplitr
      · ipureintro; exact Hnn
      iexists w, r, h, pk
      iframe HR HW HH Hrev HP Hpk
      isplitr
      · ipureintro; exact Hrn
      ipureintro; exact Hhn
    imod (and_elim_r (PROP := IProp GF)) $$ Hr with Hc
    iunfold putRespSend at Hc
    icases Hc with ⟨%c, #Hc, %hc⟩
    imodintro
    iexists (⟨some (.put c), []⟩ : RespOpC)
    isplitr
    · simp only [respOpRoC]
      isplitr
      · ipureintro; exact Hnn
      isplitr
      · iexists _
        iframe HR
        simp only [respOpURo]
        iexists w, r
        iframe HW Hc
        ipureintro; exact ⟨rfl, Hwn⟩
      iframe Hpb
      ipureintro; exact ufWire_nil _
    ipureintro
    refine ⟨?_, hc.2⟩
    exact congrArg (fun m : PutRespM => OpRespM.put m.hdr.revision m.prev) hc.1
  | .delete rev n prevs, Φ => by
    iintro H
    simp only [respOpTree]
    iapply (treeWp_wrapResponseDeleteRangeFrozen _ (fun r => iprop(delRespMsgKH r ⟨revHdr rev, n, prevs⟩ ∧ (|={⊤}=> delRespSend r ⟨revHdr rev, n, prevs⟩)))
      (fun Ψ => treeWp_delRespPChoice _ Ψ))
    iintro %p %w %r %Hnn %Hwn #Hpb #HR #HW Hr
    iapply H
    unfold opChoice
    isplit
    · ihave Hr := (and_elim_l (PROP := IProp GF)) $$ Hr
      simp only [client.opRespMsgK]
      icases delRespMsgK_rev r rev n prevs $$ Hr with ⟨%Hrn, %h, %sl, %ps, HH, %Hhn, #Hrev, #HD, #HP, #Hsl, Hkvs⟩
      isplitr
      · ipureintro; exact Hnn
      iexists w, r
      iframe HR HW
      isplitr
      · ipureintro; exact Hrn
      iexists h, sl, ps
      iframe HH Hrev HD HP Hsl Hkvs
      ipureintro; exact Hhn
    imod (and_elim_r (PROP := IProp GF)) $$ Hr with Hc
    iunfold delRespSend at Hc
    icases Hc with ⟨%c, #Hc, %hc⟩
    imodintro
    iexists (⟨some (.delRange c), []⟩ : RespOpC)
    isplitr
    · simp only [respOpRoC]
      isplitr
      · ipureintro; exact Hnn
      isplitr
      · iexists _
        iframe HR
        simp only [respOpURo]
        iexists w, r
        iframe HW Hc
        ipureintro; exact ⟨rfl, Hwn⟩
      iframe Hpb
      ipureintro; exact ufWire_nil _
    ipureintro
    refine ⟨?_, hc.2⟩
    exact congrArg (fun m : DelRespM => OpRespM.delete m.hdr.revision m.deleted m.prevs) hc.1
  | .txn rev ok resps, Φ => by
    iintro H
    simp only [respOpTree]
    iapply (treeWp_wrapResponseTxnFrozen _ (fun r => txnChoice false r ⟨revHdr rev, ok, resps⟩)
      (fun Ψ => by
        iintro HΨ
        iapply (treeWp_ptr_fupd (V := etcdserverpb.TxnResponse))
        iapply (treeWp_txnChoice false (revHdr rev) ok resps _
          (fun Φ' => treeWp_sliceL (respOpsTree resps) resps (fun a x => opChoice x a)
            (respOpsTree_length resps) (fun Ψ' => treeWpL_choices resps [] Ψ') Φ'))
        iintro %x Hx
        iexists x
        isplitr
        · ipureintro; rfl
        iintro %q Hq
        imod Hx $$ Hq with HQ
        imodintro
        iapply HΨ $$ HQ))
    iintro %p %w %r %Hnn %Hwn #Hpb #HR #HW Hr
    iapply H
    iunfold txnChoice at Hr
    isimp only [Bool.false_eq_true, ↓reduceIte] at Hr
    unfold opChoice
    isplit
    · ihave Hr := (and_elim_l (PROP := IProp GF)) $$ Hr
      simp only [client.opRespMsgK]
      icases txnRespMsgK_rev r rev ok resps $$ Hr with ⟨%Hrn, %h, %sl, %ps, HH, %Hhn, #Hrev, #HS, #HRs, #Hsl, Hrs⟩
      isplitr
      · ipureintro; exact Hnn
      iexists w, r, h, sl, ps
      iframe HR HW HH Hrev HS HRs Hsl Hrs
      isplitr
      · ipureintro; exact Hrn
      ipureintro; exact Hhn
    imod (and_elim_r (PROP := IProp GF)) $$ Hr with Hc
    icases Hc with ⟨%c, #Hc, %hc⟩
    imodintro
    iexists (⟨some (.txn c), []⟩ : RespOpC)
    isplitr
    · simp only [respOpRoC]
      isplitr
      · ipureintro; exact Hnn
      isplitr
      · iexists _
        iframe HR
        simp only [respOpURo]
        iexists w, r
        iframe HW Hc
        ipureintro; exact ⟨rfl, Hwn⟩
      iframe Hpb
      ipureintro; exact ufWire_nil _
    ipureintro
    refine ⟨?_, hc.2⟩
    exact congrArg (fun m : TxnRespM => OpRespM.txn m.hdr.revision m.succeeded m.resps) hc.1

/-- **Responses, stored, in order.** -/
private theorem treeWpL_choices : ∀ (ms : List OpRespM) (acc : List val) (Ψ : List val → IProp GF),
    (∀ xs : List Loc, ([∗list] a;x ∈ ms;xs, opChoice x a) -∗ Ψ (acc ++ xs.map fun x => #x)) ⊢
      treeWpL (respOpsTree ms) acc Ψ
  | [], acc, Ψ => by
    simp only [respOpsTree, treeWpL]
    iintro H
    ihave H := H $$ %([] : List Loc)
    simp only [List.map_nil, List.append_nil]
    iapply H
    iempintro
  | m :: ms, acc, Ψ => by
    simp only [respOpsTree, treeWpL]
    iintro HΨ
    iapply (treeWp_opChoice m)
    iintro %x Hx
    isplitr
    · ipureintro; exact isPanic_intoVal x
    iapply (treeWpL_choices ms (acc ++ [(#x)]) Ψ)
    iintro %xs Hxs
    ihave H := HΨ $$ %(x :: xs) [Hx Hxs]
    · iframe
    simp only [List.map_cons, List.append_assoc, List.singleton_append]
    iexact H
end


def proxyTxnResponseT : ProtoMsgT GF :=
  { pbTxnResponse with
    recvOwn := fun l m => iprop(client.txnRespMsgK l m ∧ (|={⊤}=> txnRespSend l m)) }

/-- The sender's model bounds the nesting of the new graph even though
its header values below the root are represented only by revisions. -/
theorem proxyTxnResponseT_repSat : (proxyTxnResponseT (GF := GF)).RepSat := by
  obtain ⟨hb, ho, hn, -⟩ := pbTxnResponseLocalT_repSat (GF := GF)
  refine ⟨hb, ho, hn, ?_⟩
  intro ls l (m : TxnRespM)
  simp only [proxyTxnResponseT, pbTxnResponse]
  iintro ⟨#Hs, ⟨%x0, Hl⟩⟩
  ihave #Hsent := Hs
  iunfold txnRespSend at Hsent
  icases Hsent with ⟨%t, -, %ht⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.TxnResponse)
    (ty := etcdserverpb.TxnResponse.ty) l x0)
  simp only [txnRespTree]
  iapply (treeWp_txnChoice true m.hdr m.succeeded m.resps _
    (fun Φ' => treeWp_sliceL (respOpsTree m.resps) m.resps (fun a x => opChoice x a)
      (respOpsTree_length m.resps) (fun Ψ' => treeWpL_choices m.resps [] Ψ') Φ'))
  iintro %x Hx
  iexists x
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  imod Hx $$ Hl with HQ
  iunfold txnChoice at HQ
  isimp only [↓reduceIte] at HQ
  imodintro
  iframe Hs
  isplitr
  · ipureintro; exact Hnn
  isplit
  · iapply (and_elim_l (PROP := IProp GF)) $$ HQ
  imod (and_elim_r (PROP := IProp GF)) $$ HQ with ⟨%u, Hu, %hu⟩
  imodintro
  unfold txnRespSend
  iexists u
  iframe Hu
  ipureintro
  refine ⟨hu.1, hu.2, ?_⟩
  rw [replyDepth u t hu.2 ht.2.1 (hu.1.trans ht.1.symm)]
  exact ht.2.2


end Perennial.EtcdGrove.Forward

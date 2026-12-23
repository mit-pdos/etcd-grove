/- Nested transaction replies support the client's ordinary ownership and
   the proxy's option to forward a frozen reply. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.DeleteReplyLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

private theorem frozenHdr_full (p : Loc) (h : HdrM) :
    hdrRoC (GF := GF) p (wireHdr h) ⊢ hdrFull p h :=
  optHdr_hdrFull p (some (wireHdr h)) rfl

variable [go_etcd_io.etcd.client.v3.Assumptions]

theorem treeWp_putRespPChoice (m : PutRespM) (Φ : val → IProp GF) :
    (∀ r : Loc, (client.putRespMsgK r m ∧ (|={⊤}=> putRespSend r m)) -∗ Φ #r) ⊢
      treeWp (.ptr etcdserverpb.PutResponse.ty (putRespTree m)) Φ := by
  iintro H
  iapply (treeWp_ptr_fupd (V := etcdserverpb.PutResponse))
  simp only [putRespTree, treeWp, treeWpL]
  iapply treeWp_frozenHdr
  iintro %h #Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  iapply treeWp_wirePrev
  iintro %pk Hpk
  isplitr
  · ipureintro; exact isPanic_intoVal pk
  try simp only [isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %l Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨Hst, HH, HP, Hu, Hsc, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imod (typedPointsto_dfractional (GF := GF) _ pk).dfractional_persist _ $$ HP with #HP
  imodintro
  iapply H
  isplit
  · unfold client.putRespMsgK
    isplitr
    · ipureintro; exact Hnn
    iexists h, pk
    iframe HH HP
    isplitr
    · iapply frozenHdr_full; iexact Hh
    ihave Hold := (and_elim_l (PROP := IProp GF)) $$ Hpk
    iExactEq Hold; cases m.prev <;> rfl
  · imod (and_elim_r (PROP := IProp GF)) $$ Hpk with #Hpk
    imod pbMsg_alloc_nil etcdserverpb.PutResponse l _ _ ⊤ $$ [Hst Hsc Hu] with #Hpb
    · iframe Hst Hsc Hu
    imodintro
    unfold putRespSend
    iexists (⟨some (wireHdr m.hdr), m.prev.map wireKv, []⟩ : PutRespC)
    isplitr
    · unfold putRespRoC putRespSubs
      isplitr
      · ipureintro; exact Hnn
      isplitr
      · iexists h, pk
        iframe HH HP Hpk
        simp only [optHdr]
        iexact Hh
      iframe Hpb
      ipureintro; exact ufWire.nil
    ipureintro
    refine ⟨?_, rfl⟩
    cases m with
    | mk hdr prev => cases prev <;> rfl

theorem treeWp_rangeRespPChoice (m : RangeRespM) (Φ : val → IProp GF) :
    (∀ r : Loc, (rangeRespMsgKF r m ∧ (|={⊤}=> rangeRespSend r m)) -∗ Φ #r) ⊢
      treeWp (.ptr etcdserverpb.RangeResponse.ty (rangeRespTree m)) Φ := by
  iintro H
  iapply (treeWp_ptr_fupd (V := etcdserverpb.RangeResponse))
  simp only [rangeRespTree, treeWp, treeWpL]
  iapply treeWp_frozenHdr
  iintro %h #Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  iapply (treeWp_sliceMap (V := Loc) kvTree
    (fun v p => iprop(client.kvIsK (GF := GF) p v ∧ (|={⊤}=> kvRoC p (wireKv v))))
    treeWp_wireKv)
  iintro %ps %sl %Hps Hkvs Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
  simp only [isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  isplitr; · ipureintro; trivial
  isplitr; · ipureintro; trivial
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %l Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨HMS, HH, HK, HM, HC, HU, HSC, -⟩
  imod pbMsg_alloc_nil etcdserverpb.RangeResponse l _ _ ⊤ $$ [HMS HSC HU] with #Hpb
  · iframe HMS HSC HU
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imod (typedPointsto_dfractional (GF := GF) _ sl).dfractional_persist _ $$ HK with #HK
  imod (typedPointsto_dfractional (GF := GF) _ m.more).dfractional_persist _ $$ HM with #HM
  imod (typedPointsto_dfractional (GF := GF) _ m.count).dfractional_persist _ $$ HC with #HC
  ihave Hkvs := wireKvs_choice m.kvs ps $$ Hkvs
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imodintro
  iapply H
  isplit
  · unfold rangeRespMsgKF
    isplitr
    · ipureintro; exact Hnn
    iexists h, sl, ps
    iframe HH HK Hsl HM HC
    isplitr
    · iapply frozenHdr_full; iexact Hh
    iapply (and_elim_l (PROP := IProp GF)) $$ Hkvs
  · imod (and_elim_r (PROP := IProp GF)) $$ Hkvs with #Hkvs
    imodintro
    unfold rangeRespSend
    iexists (⟨some (wireHdr m.hdr), m.kvs.map wireKv, m.more, m.count, []⟩ : RangeRespC)
    isplitr
    · unfold rangeRespRoC rangeRespSubs
      isplitr
      · ipureintro; exact Hnn
      isplitr
      · iexists h, sl, ps
        iframe HH HK Hsl HM HC Hkvs
        simp only [optHdr]
        iexact Hh
      iframe Hpb
      ipureintro; exact ufWire_nil _
    · ipureintro
      exact ⟨by simp only [rangeRespToM, wireKvs_model]; rfl, rfl⟩

/-- Leasing may replace this Header. Persist it only when the caller
chooses to forward the response. -/
theorem treeWp_delRespPChoice (m : DelRespM) (Φ : val → IProp GF) :
    (∀ r : Loc, (delRespMsgKH r m ∧ (|={⊤}=> delRespSend r m)) -∗ Φ #r) ⊢
      treeWp (.ptr etcdserverpb.DeleteRangeResponse.ty (delRespTree m)) Φ := by
  iintro H
  iapply (treeWp_ptr_fupd (V := etcdserverpb.DeleteRangeResponse))
  simp only [delRespTree, treeWp, treeWpL]
  iapply treeWp_frozenHdr
  iintro %h #Hh
  isplitr
  · ipureintro; exact isPanic_intoVal h
  isplitr
  · ipureintro; exact isPanic_intoVal _
  iapply (treeWp_sliceMap (V := Loc) kvTree
    (fun v p => iprop(client.kvIsK (GF := GF) p v ∧ (|={⊤}=> kvRoC p (wireKv v))))
    treeWp_wireKv)
  iintro %ps %sl %Hps Hkvs Hsl -
  isplitr
  · ipureintro; exact isPanic_intoVal sl
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %l Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨Hst, HH, HD, HP, Hu, Hsc, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ m.deleted).dfractional_persist _ $$ HD with #HD
  imod (typedPointsto_dfractional (GF := GF) _ sl).dfractional_persist _ $$ HP with #HP
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  ihave Hkvs := wireKvs_choice m.prevs ps $$ Hkvs
  imodintro
  iapply H
  isplit
  · unfold delRespMsgKH
    isplitr
    · ipureintro; exact Hnn
    iexists h, sl, ps
    iframe HH HD HP Hsl
    isplitr
    · iapply frozenHdr_full; iexact Hh
    iapply (and_elim_l (PROP := IProp GF)) $$ Hkvs
  imod (and_elim_r (PROP := IProp GF)) $$ Hkvs with #Hkvs
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imod pbMsg_alloc_nil etcdserverpb.DeleteRangeResponse l _ _ ⊤ $$ [Hst Hsc Hu] with #Hpb
  · iframe Hst Hsc Hu
  imodintro
  unfold delRespSend
  iexists (⟨some (wireHdr m.hdr), m.deleted, m.prevs.map wireKv, []⟩ : DelRangeRespC)
  isplitr
  · unfold delRangeRespRoC delRangeRespSubs
    isplitr
    · ipureintro; exact Hnn
    isplitr
    · iexists h, sl, ps
      iframe HH HD HP Hsl Hkvs
      simp only [optHdr]
      iexact Hh
    iframe Hpb
    ipureintro; exact ufWire_nil _
  ipureintro
  exact ⟨by simp only [delRespToM, wireKvs_model]; rfl, rfl⟩


end Perennial.EtcdGrove.grpcproxy

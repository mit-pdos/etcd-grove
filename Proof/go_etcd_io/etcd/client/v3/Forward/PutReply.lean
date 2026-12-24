/- A decoded Put reply either lends its previous key to the client or
   freezes it with the reply for forwarding. -/
module

public import Proof.go_etcd_io.etcd.client.v3.Forward.CompactReply

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.Forward
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

def wireKv (v : EtcdKv) : KvC :=
  ⟨v.key, v.createRev, v.modRev, v.version, v.value, v.lease, []⟩

/-- The ordinary client may mutate the Key field. The proxy can instead
persist it and install the protobuf invariant for the hidden fields. -/
theorem treeWp_wireKv (v : EtcdKv) (Φ : val → IProp GF) :
    (∀ p : Loc, (client.kvIsK p v ∧ (|={⊤}=> kvRoC p (wireKv v))) -∗ Φ #p) ⊢
      treeWp (kvTree v) Φ := by
  iintro H
  unfold kvTree
  iapply (treeWp_ptr_fupd (V := mvccpb.KeyValue))
  simp only [treeWp, treeWpL]
  iapply treeWp_bytes
  iintro %ksl %Hks Hks Hcap
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %vsl %Hvs Hvs -
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  ihave %Hnn := typedPointsto_not_null $$ Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨Hst, HK, HC, HM, HV, HVa, HL, Hu, Hsc, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ v.createRev).dfractional_persist _ $$ HC with #HC
  imod (typedPointsto_dfractional (GF := GF) _ v.modRev).dfractional_persist _ $$ HM with #HM
  imod (typedPointsto_dfractional (GF := GF) _ v.version).dfractional_persist _ $$ HV with #HV
  imod (typedPointsto_dfractional (GF := GF) _ vsl).dfractional_persist _ $$ HVa with #HVa
  imod (typedPointsto_dfractional (GF := GF) _ v.lease).dfractional_persist _ $$ HL with #HL
  imod ownSlice_persist _ _ _ $$ Hks with #Hks
  imod ownSlice_persist _ _ _ $$ Hvs with #Hvs
  imodintro
  iapply H
  isplit
  · unfold client.kvIsK
    iexists ksl, vsl
    iframe HK Hks Hcap HC HM HV HVa Hvs HL
    ipureintro; exact Hnn
  imod (typedPointsto_dfractional (GF := GF) _ ksl).dfractional_persist _ $$ HK with #HK
  imod pbMsg_alloc mvccpb.KeyValue p _ _ slice.nil [] ⊤ ufWire.nil $$ [$Hst $Hsc $Hu] with #Hpb
  · iapply (ownSlice_nil (V := w8) (DFrac.own 1))
  imodintro
  unfold kvRoC kvCells kvFields wireKv
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists ksl, vsl
    iframe HK HC HM HV HVa HL Hks Hvs
  iframe Hpb
  ipureintro; exact ufWire.nil

/-- `treeWp_wireKv` for a transaction's inner get reply: the ordinary client
owns every field (`client.kvIsO`). The proxy can instead persist them and install the protobuf invariant for the hidden fields. -/
theorem treeWp_wireKvO (v : EtcdKv) (Φ : val → IProp GF) :
    (∀ p : Loc, (client.kvIsO p v ∧ (|={⊤}=> kvRoC p (wireKv v))) -∗ Φ #p) ⊢
      treeWp (kvTree v) Φ := by
  iintro H
  unfold kvTree
  iapply (treeWp_ptr_fupd (V := mvccpb.KeyValue))
  simp only [treeWp, treeWpL]
  iapply treeWp_bytes
  iintro %ksl %Hks Hks Hcap
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %vsl %Hvs Hvs -
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  ihave %Hnn := typedPointsto_not_null $$ Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨Hst, HK, HC, HM, HV, HVa, HL, Hu, Hsc, -⟩
  imod ownSlice_persist _ _ _ $$ Hks with #Hks
  imod ownSlice_persist _ _ _ $$ Hvs with #Hvs
  imodintro
  iapply H
  isplit
  · unfold client.kvIsO
    iexists ksl, vsl
    iframe HK Hks Hcap HC HM HV HVa Hvs HL
    ipureintro; exact Hnn
  imod (typedPointsto_dfractional (GF := GF) _ v.createRev).dfractional_persist _ $$ HC with #HC
  imod (typedPointsto_dfractional (GF := GF) _ v.modRev).dfractional_persist _ $$ HM with #HM
  imod (typedPointsto_dfractional (GF := GF) _ v.version).dfractional_persist _ $$ HV with #HV
  imod (typedPointsto_dfractional (GF := GF) _ vsl).dfractional_persist _ $$ HVa with #HVa
  imod (typedPointsto_dfractional (GF := GF) _ v.lease).dfractional_persist _ $$ HL with #HL
  imod (typedPointsto_dfractional (GF := GF) _ ksl).dfractional_persist _ $$ HK with #HK
  imod pbMsg_alloc mvccpb.KeyValue p _ _ slice.nil [] ⊤ ufWire.nil $$ [$Hst $Hsc $Hu] with #Hpb
  · iapply (ownSlice_nil (V := w8) (DFrac.own 1))
  imodintro
  unfold kvRoC kvCells kvFields wireKv
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists ksl, vsl
    iframe HK HC HM HV HVa HL Hks Hvs
  iframe Hpb
  ipureintro; exact ufWire.nil

theorem treeWp_wirePrev (prev : Option EtcdKv) (Φ : val → IProp GF) :
    (∀ p : Loc, ((match prev with
      | none => iprop(⌜p = null⌝)
      | some v => iprop(⌜p ≠ null⌝ ∗ client.kvIsK (GF := GF) p v)) ∧
      (|={⊤}=> optKv p (prev.map wireKv))) -∗ Φ #p) ⊢ treeWp (prevKvTree prev) Φ := by
  iintro H
  cases prev with
  | none =>
    simp only [prevKvTree, treeWp, Option.map, optKv]
    iapply H $$ %null
    isplit
    · ipureintro; rfl
    · imodintro; ipureintro; rfl
  | some v =>
    simp only [prevKvTree, Option.map, optKv]
    iapply treeWp_wireKv
    iintro %p Hp
    iapply H $$ %p
    isplit
    · ihave Hk := (and_elim_l (PROP := IProp GF)) $$ Hp
      iunfold client.kvIsK at Hk
      icases Hk with ⟨%ks, %vs, HK, #H1, Hcap, #H2, #H3, #H4, #H5, #H6, #H7, %hn⟩
      isplitr
      · ipureintro; exact hn
      unfold client.kvIsK
      iexists ks, vs
      iframe HK H1 Hcap H2 H3 H4 H5 H6 H7
      ipureintro; exact hn
    · iapply (and_elim_r (PROP := IProp GF)) $$ Hp

/-- The application chooses between the ordinary client reply and the
resource for sending the same reply onward. -/
def proxyPutResponseT : ProtoMsgT GF :=
  { pbPutResponse with
    recvOwn := fun l m => iprop(client.putRespMsgK l m ∧ (|={⊤}=> putRespSend l m)) }

theorem proxyPutResponseT_repSat : (proxyPutResponseT (GF := GF)).RepSat := by
  obtain ⟨hb, ho, hn, -⟩ := pbPutResponseLocalT_repSat (GF := GF)
  refine ⟨hb, ho, hn, ?_⟩
  intro ls l m
  simp only [proxyPutResponseT, pbPutResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.PutResponse)
    (ty := etcdserverpb.PutResponse.ty) l x0)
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
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨Hst, HH, HP, Hu, Hsc, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imod (typedPointsto_dfractional (GF := GF) _ pk).dfractional_persist _ $$ HP with #HP
  imodintro
  iframe Hs
  isplitr
  · ipureintro; exact Hnn
  isplit
  · unfold client.putRespMsgK
    isplitr
    · ipureintro; exact Hnn
    iexists h, pk
    iframe HH HP
    isplitr
    · ihave Hfull := optHdr_hdrFull h (some (wireHdr m.hdr)) rfl $$ [Hh]
      · simp only [optHdr]; iexact Hh
      iExactEq Hfull; rfl
    ihave Hold := (and_elim_l (PROP := IProp GF)) $$ Hpk
    iExactEq Hold; cases m.prev <;> rfl
  · imod (and_elim_r (PROP := IProp GF)) $$ Hpk with #Hpk
    imod pbMsg_alloc etcdserverpb.PutResponse l _ _ slice.nil [] ⊤ ufWire.nil $$ [$Hst $Hsc $Hu]
      with #Hpb
    · iapply (ownSlice_nil (V := w8) (DFrac.own 1))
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


end Perennial.EtcdGrove.Forward

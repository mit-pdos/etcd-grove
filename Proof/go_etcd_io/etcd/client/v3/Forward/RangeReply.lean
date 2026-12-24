/- A decoded Range response can retain its mutable key and slice fields or
   freeze them for forwarding. -/
module

public import Proof.go_etcd_io.etcd.client.v3.Forward.PutReply
public import Proof.go_etcd_io.etcd.client.v3.RespCodecBase

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.Forward

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3
open EtcdPb (kvRoC rangeRespRoC rangeRespSubs optHdr RangeRespC)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

omit [go_etcd_io.etcd.client.v3.Assumptions] in
/-- The choice applies to the entire list, preserving the order of its pointers. -/
theorem wireKvs_choiceOf (K : Loc → EtcdKv → IProp GF) : ∀ (vs : List EtcdKv) (ps : List Loc),
    ([∗list] v;p ∈ vs;ps, K p v ∧ (|={⊤}=> kvRoC p (wireKv v))) ⊢
      ([∗list] p;v ∈ ps;vs, K p v) ∧ (|={⊤}=> [∗list] p;k ∈ ps;vs.map wireKv, kvRoC p k)
  | [], [] => by
    iintro -
    isplit
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
    · imodintro; simp only [List.map_nil]; iapply BigSepL2.bigSepL2_nil.2; itrivial
  | v :: vs, p :: ps => by
    iintro ⟨H, Hs⟩
    ihave Hs := wireKvs_choiceOf K vs ps $$ Hs
    isplit
    · iapply BigSepL2.bigSepL2_cons.2
      isplitl [H]
      · iapply (and_elim_l (PROP := IProp GF)) $$ H
      · iapply (and_elim_l (PROP := IProp GF)) $$ Hs
    · imod (and_elim_r (PROP := IProp GF)) $$ H with #H
      imod (and_elim_r (PROP := IProp GF)) $$ Hs with #Hs
      imodintro
      simp only [List.map_cons]
      iapply BigSepL2.bigSepL2_cons.2
      isplitr
      · iexact H
      · iexact Hs
  | [], _ :: _ => by iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | _ :: _, [] => by iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl

omit [go_etcd_io.etcd.client.v3.Assumptions] in
theorem wireKvs_choice (vs : List EtcdKv) (ps : List Loc) :
    ([∗list] v;p ∈ vs;ps, client.kvIsK (GF := GF) p v ∧ (|={⊤}=> kvRoC p (wireKv v))) ⊢
      client.kvsIsK ps vs ∧ (|={⊤}=> [∗list] p;k ∈ ps;vs.map wireKv, kvRoC p k) :=
  wireKvs_choiceOf client.kvIsK vs ps

omit [go_etcd_io.etcd.client.v3.Assumptions] in
theorem wireKvs_choiceO (vs : List EtcdKv) (ps : List Loc) :
    ([∗list] v;p ∈ vs;ps, client.kvIsO (GF := GF) p v ∧ (|={⊤}=> kvRoC p (wireKv v))) ⊢
      client.kvsIsO ps vs ∧ (|={⊤}=> [∗list] p;k ∈ ps;vs.map wireKv, kvRoC p k) :=
  wireKvs_choiceOf client.kvIsO vs ps

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] in
theorem wireKvs_model (vs : List EtcdKv) : (vs.map wireKv).map kvOfC = vs := by
  rw [List.map_map]
  exact List.map_id vs

def proxyRangeResponseT : ProtoMsgT GF :=
  { pbRangeResponse with
    recvOwn := fun l m => iprop(rangeRespKvsOwn l m ∧ (|={⊤}=> rangeRespSend l m)) }

theorem proxyRangeResponseT_repSat :
    (proxyRangeResponseT (GF := GF)).RepSat := by
  obtain ⟨hb, ho, hn, -⟩ := pbRangeResponseLocalT_repSat (GF := GF)
  refine ⟨hb, ho, hn, ?_⟩
  intro ls l m
  simp only [proxyRangeResponseT, pbRangeResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.RangeResponse)
    (ty := etcdserverpb.RangeResponse.ty) l x0)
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
  iframe Hl
  iintro Hl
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
  imodintro
  iframe Hs
  isplitr
  · unfold rangeRespRecv
    isplitr
    · ipureintro; exact Hnn
    iexists h
    iframe HH HM HC
    ihave Hfull := optHdr_hdrFull h (some (wireHdr m.hdr)) rfl $$ []
    · simp only [optHdr]; iexact Hh
    iExactEq Hfull; rfl
  isplit
  · unfold rangeRespKvsOwn
    iexists sl, ps
    iframe HK Hsl
    iapply (and_elim_l (PROP := IProp GF)) $$ Hkvs
  · imod (and_elim_r (PROP := IProp GF)) $$ Hkvs with #Hkvs
    imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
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

end Perennial.EtcdGrove.Forward

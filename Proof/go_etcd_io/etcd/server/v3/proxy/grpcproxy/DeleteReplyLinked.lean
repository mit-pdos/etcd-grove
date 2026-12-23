/- A received DeleteRangeResponse can supply the client's previous key-values
or be frozen for forwarding. The registered response model is unchanged. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.RangeReplyLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

def proxyDeleteRangeResponseT : ProtoMsgT GF :=
  { pbDeleteRangeResponse with
    recvOwn := fun l m => iprop(client.delRespMsgK l m ∧ (|={⊤}=> delRespSend l m)) }

theorem proxyDeleteRangeResponseT_repSat :
    (proxyDeleteRangeResponseT (GF := GF)).RepSat := by
  obtain ⟨hb, ho, hn, -⟩ := pbDeleteRangeResponseT_repSat (GF := GF)
  refine ⟨hb, ho, hn, ?_⟩
  intro ls l m
  simp only [proxyDeleteRangeResponseT, pbDeleteRangeResponse]
  iintro ⟨Hs, ⟨%x0, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.DeleteRangeResponse)
    (ty := etcdserverpb.DeleteRangeResponse.ty) l x0)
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
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨Hst, HH, HD, HP, Hu, Hsc, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ h).dfractional_persist _ $$ HH with #HH
  imod (typedPointsto_dfractional (GF := GF) _ m.deleted).dfractional_persist _ $$ HD with #HD
  imod (typedPointsto_dfractional (GF := GF) _ sl).dfractional_persist _ $$ HP with #HP
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  ihave Hkvs := wireKvs_choice m.prevs ps $$ Hkvs
  imodintro
  iframe Hs
  isplitr
  · ipureintro; exact Hnn
  isplit
  · unfold client.delRespMsgK
    isplitr
    · ipureintro; exact Hnn
    iexists h, sl, ps
    iframe HH HD HP Hsl
    isplitr
    · ihave Hfull := optHdr_hdrFull h (some (wireHdr m.hdr)) rfl $$ []
      · simp only [optHdr]; iexact Hh
      iExactEq Hfull; rfl
    iapply (and_elim_l (PROP := IProp GF)) $$ Hkvs
  imod (and_elim_r (PROP := IProp GF)) $$ Hkvs with #Hkvs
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

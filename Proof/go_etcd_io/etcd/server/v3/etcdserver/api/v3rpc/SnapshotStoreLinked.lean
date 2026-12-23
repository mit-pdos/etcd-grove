/- The client and server send fresh snapshot messages. The receiving end
stores a copy, including a fresh response header if one was sent. Prove both the store and codec contracts
without registering a new stream model. -/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotCodecLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

abbrev pbSnapshotRequestT : StreamMsgT GF where
  ty := etcdserverpb.SnapshotRequest.ty
  M := SnapshotReqC
  cnt := .ofInjective (fun c => Pos.Countable.encode c.uf)
    (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all)
  tree := snapshotReqTree
  send l c := iprop(snapshotReqOwnC l c ∗ ⌜c.uf = []⌝)
  wireLen := snapshotReqSize
  recv := snapshotReqOwnC
  own := snapshotReqAny

def snapshotRequestEnc (c : SnapshotReqC) (bs : List w8) : Prop :=
  c.uf = [] ∧ bs = snapshotReqEnc c

theorem pbSnapshotRequestT_codecAt :
    (pbSnapshotRequestT (GF := GF)).toStreamMsg.CodecAtE snapshotRequestEnc pbSnapshotReqC pbSnapshotReqO id := by
  refine ⟨rfl, ?_, ?_, fun _ => .rfl, ?_⟩
  · rintro c bs ⟨hu, rfl⟩
    refine ⟨c, rfl, trivial, (pbSnapshotReqC_ufValid c).2 ?_, rfl⟩
    rw [hu]; exact ufWire_nil _
  · intro l c
    simp only [pbSnapshotRequestT]
    iintro ⟨H, %he⟩
    iexists PbHold.own, c
    isplitr
    · ipureintro; exact ⟨rfl, fun _ => ⟨he, rfl⟩, fun _ => Nat.le_refl _⟩
    simp only [pbHeld, pbSnapshotReqO]
    isplitl [H]
    · iexact H
    iintro H; iframe %he; iexact H
  · intro l c _ _ _
    change snapshotReqOwnC l c ⊢ |={⊤}=> snapshotReqOwnC l c
    iintro H
    imodintro
    iexact H

theorem pbSnapshotRequestT_codecOkE [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
    [models_lab.pbcodec.Assumptions] :
    (pbSnapshotRequestT (GF := GF)).toStreamMsg.CodecOkE snapshotRequestEnc :=
  StreamMsg.codecOkE_of pbSnapshotReqC_codecOk_linked pbSnapshotReqC_ownedOk_linked
    pbSnapshotRequestT_codecAt

theorem snapshotRequestLiteral (l : Loc) :
    l ↦ (zero_val etcdserverpb.SnapshotRequest) ⊢ (pbSnapshotRequestT (GF := GF)).send l ⟨[]⟩ := by
  change l ↦ (zero_val etcdserverpb.SnapshotRequest) ⊢
    iprop(snapshotReqOwnC l ⟨[]⟩ ∗ ⌜([] : List w8) = []⌝)
  iintro Hl
  isplitl [Hl]
  · iapply snapshotReqOwnC_intro l (zero_val etcdserverpb.SnapshotRequest) (DFrac.own 1) [] (ufWire_nil _)
    iframe Hl
    iapply ownSlice_nil
  ipureintro; rfl

theorem pbSnapshotRequestT_reqSat [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] : (pbSnapshotRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.SnapshotRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.SnapshotRequest etcdserverpb.SnapshotRequest.ty),
      fun _ => .rfl⟩, ?_, ?_⟩
  · intro m
    simp only [snapshotReqOwnC, snapshotReqOwnAt]
    iintro ⟨⟨%sc, %v, Hl, -, -⟩, -⟩
    ihave %hne := typedPointsto_not_null $$ Hl
    exact absurd rfl hne
  · intro ls l m
    simp only [snapshotReqAny]
    iintro ⟨⟨Hs, %he⟩, -, %v, Hl⟩
    rcases m with ⟨uf⟩
    change uf = [] at he
    subst uf
    iapply (storeInto_wp_typed (V := etcdserverpb.SnapshotRequest)
      (ty := etcdserverpb.SnapshotRequest.ty) l v)
    simp only [snapshotReqTree, treeWp, treeWpL]
    try simp [litBody, strctKes, kesσ]
    repeat (isplitr; · ipureintro; trivial)
    wp_auto
    iexists (zero_val etcdserverpb.SnapshotRequest)
    isplitr
    · ipureintro; rfl
    iframe Hl
    iintro H
    isplitl [Hs]
    · iframe Hs
    iapply snapshotReqOwnC_intro l (zero_val etcdserverpb.SnapshotRequest) (DFrac.own 1) [] (ufWire_nil _)
    iframe H
    iapply ownSlice_nil

/-- The response tree omits unknown fields at both levels. The sender
constructs fresh literals, so the decoder can retain its full content model. -/
abbrev pbSnapshotResponseT : StreamMsgT GF :=
  { pbSnapshotResponseS with
    send := fun l c => iprop(snapshotRespSend l c ∗
      ⌜c.uf = [] ∧ ∀ h, c.header = some h → h.uf = []⌝) }

theorem pbSnapshotResponseT_send (l : Loc) (cid mid term leader left : w64) (bs ver : List w8) :
    let c : SnapshotRespC := ⟨some ⟨cid, mid, W64 0, term, leader, []⟩, left, bs, ver, []⟩
    snapshotRespSend (GF := GF) l c ⊢ (pbSnapshotResponseT (GF := GF)).send l c := by
  intro c
  simp only
  iintro #Hs
  iframe Hs
  ipureintro
  exact ⟨rfl, fun h he => by cases he; rfl⟩

section store
variable [etcdserverpb.Assumptions]

private theorem treeWp_snapshotHeader (o : Option HdrC) (hu : ∀ h, o = some h → h.uf = [])
    (Φ : val → IProp GF) :
    (∀ p : Loc, optHdr p o -∗ Φ #p) ⊢ treeWp (optHdrTree o) Φ := by
  iintro H
  cases o with
  | none =>
    simp only [optHdrTree, treeWp]
    iapply H
    simp only [optHdr]
    ipureintro; trivial
  | some h =>
    obtain ⟨cid, mid, rev, term, leader, uf⟩ := h
    have hempty : uf = [] := hu _ rfl
    subst uf
    simp only [optHdrTree, EtcdPb.hdrTree]
    iapply (treeWp_ptr_fupd (V := etcdserverpb.ResponseHeader))
    simp only [treeWp, treeWpL, isPanic_intoVal]
    simp [litBody, strctKes, kesσ, envσ]
    repeat (isplitr; · ipureintro; trivial)
    wp_auto
    iexists _
    isplitr
    · ipureintro; rfl
    iintro %p Hp
    imod hdrRoC_intro p _ rfl ⊤ $$ Hp with #Hh
    imodintro
    iapply H
    simp only [optHdr]
    isimp only [hdrOfStruct] at Hh
    iexact Hh

theorem pbSnapshotResponseT_repSat : (pbSnapshotResponseT (GF := GF)).RepSat := by
  refine ⟨⟨etcdserverpb.SnapshotResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.SnapshotResponse etcdserverpb.SnapshotResponse.ty),
      fun _ => .rfl⟩, ?_, ?_⟩
  · intro m
    simp only [snapshotRespSend, snapshotRespRoC]
    iintro ⟨⟨⟨%hn, -⟩, -⟩, -⟩
    exact absurd rfl hn
  intro ls l m
  simp only [snapshotRespAny]
  iintro ⟨⟨#Hs, %hu⟩, %v, Hl⟩
  obtain ⟨oh, rem, blob, ver, uf⟩ := m
  obtain ⟨rfl, hhu⟩ := hu
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.SnapshotResponse)
    (ty := etcdserverpb.SnapshotResponse.ty) l v)
  simp only [snapshotRespTree, treeWp, treeWpL]
  iapply treeWp_snapshotHeader oh hhu
  iintro %ph Hh
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  iapply treeWp_bytes
  iintro %sl - Hb -
  repeat (isplitr; · ipureintro; exact isPanic_intoVal _)
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %he := snapshotRespSend_enc ls _ $$ Hs
  imodintro
  isplitr
  · iframe Hs
    ipureintro; exact hhu
  unfold snapshotRespRecv
  isplitl
  · iapply snapshotRespOwnC_intro l ⟨zeroValDef, ph, rem, sl, ver, slice.nil, 0⟩ oh
      (DFrac.own 1) (DFrac.own 1) blob [] (ufWire_nil _)
    iframe Hl Hh Hb
    iapply (ownSlice_nil (V := w8) (DFrac.own 1))
  ipureintro; exact he.1

end store

/-- Strengthening the sender preserves the protobuf codec and the existing
receive predicate, including the wire size and UTF-8 checks. -/
theorem pbSnapshotResponseT_codecAt :
    (pbSnapshotResponseT (GF := GF)).toStreamMsg.CodecAtE
      snapshotRepEnc pbSnapshotRespC pbSnapshotRespO id := by
  obtain ⟨ht, he, hs, ho, hr⟩ := pbSnapshotResponseS_codecAt (GF := GF)
  refine ⟨ht, he, ?_, ho, hr⟩
  intro l c
  iintro ⟨Hs, %hu⟩
  icases hs l c $$ Hs with ⟨%k, %x, %hx, Hx, Hback⟩
  iexists k, x
  iframe Hx
  isplitr
  · ipureintro; exact hx
  iintro Hx
  isplitl
  · iapply Hback $$ Hx
  ipureintro; exact hu

theorem pbSnapshotResponseT_codecOkE [etcdserverpb.Assumptions] [mvccpb.Assumptions]
    [models_lab.pbcodec.Assumptions] :
    (pbSnapshotResponseT (GF := GF)).toStreamMsg.CodecOkE snapshotRepEnc :=
  StreamMsg.codecOkE_of pbSnapshotRespC_codecOk_linked pbSnapshotRespC_ownedOk_linked
    pbSnapshotResponseT_codecAt

end Perennial.EtcdGrove
end

/- Store laws for Maintenance.Status. Decoding materializes both optional
messages and the full repeated error list, even when the caller ignores them. -/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplySize

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : etcdserverpb.Assumptions]

theorem pbStatusRequestT_reqSat : (pbStatusRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.StatusRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.StatusRequest etcdserverpb.StatusRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.StatusRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.StatusRequest etcdserverpb.StatusRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbStatusRequestT, pbStatusRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbStatusRequestT, pbStatusRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, -, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.StatusRequest)
    (ty := etcdserverpb.StatusRequest.ty) l (zero_val etcdserverpb.StatusRequest))
  simp only [statusReqTree, treeWp, treeWpL]
  simp [litBody, strctKes, kesσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  isplitl [Hp]
  · iexists req
    iframe Hp
    ipureintro; simp [Hu]
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨Hst, HU, HC, -⟩
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod pbMsg_alloc etcdserverpb.StatusRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  iunfold statusReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold statusReqCells
  iunfold statusReqFields
  isplitr
  · itrivial
  iframe Hpb
  ipureintro; exact ufWire_nil _

omit package_sem in
theorem pbStatusRequestT_wireLen_lt (m : StatusReqC) (hu : m.uf = []) :
    (pbStatusRequestT (GF := GF)).wireLen m < grpcMsgMax := by
  change statusReqSize m < grpcMsgMax
  simp only [statusReqSize, hu, List.length_nil]
  decide

omit package_sem in
theorem pbStatusRequestT_wireLen_ok :
    ∃ m, (pbStatusRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[]⟩, pbStatusRequestT_wireLen_lt _ rfl⟩

private theorem treeWp_statusHeader (h : Option HdrC) (Φ : val → IProp GF) :
    (∀ p : Loc, statusMemberAt p h -∗ Φ #p) ⊢ treeWp (optHdrTree h) Φ := by
  iintro H
  cases h with
  | none =>
    simp only [optHdrTree, treeWp]
    iapply H
    simp only [statusMemberAt]; ipureintro; trivial
  | some h =>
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
    ihave %Hnn := typedPointsto_not_null $$ Hp
    icases typedPointsto_split _ _ _ $$ Hp with Hp
    simp only [TypedPointsto.typedPointstoDef]
    icases Hp with ⟨-, -, Hid, -, -, -, -, -, -⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hid with #Hid
    imodintro
    iapply H
    simp only [statusMemberAt]
    iframe Hid
    ipureintro; exact Hnn

private theorem treeWp_statusDowngrade (h : Option DowngradeInfoC) (Φ : val → IProp GF) :
    (∀ p : Loc, Φ #p) ⊢ treeWp (optDowngradeInfoTree h) Φ := by
  iintro H
  cases h with
  | none =>
    simp only [optDowngradeInfoTree, treeWp]
    iapply H
  | some h =>
    simp only [optDowngradeInfoTree, EtcdPb.downgradeInfoTree]
    iapply (treeWp_ptr_fupd (V := etcdserverpb.DowngradeInfo))
    simp only [treeWp, treeWpL, isPanic_intoVal]
    simp [litBody, strctKes, kesσ, envσ]
    repeat (isplitr; · ipureintro; trivial)
    wp_auto
    iexists _
    isplitr
    · ipureintro; rfl
    iintro %p -
    imodintro
    iapply H

set_option maxHeartbeats 2400000 in
theorem pbStatusResponseT_repSat : (pbStatusResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.StatusResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.StatusResponse etcdserverpb.StatusResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.StatusResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.StatusResponse etcdserverpb.StatusResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show statusRespRoC (GF := GF) null m ⊢ False
    unfold statusRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : StatusRespC)
  simp only [pbStatusResponseT, pbStatusResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.StatusResponse)
    (ty := etcdserverpb.StatusResponse.ty) l v)
  simp only [statusRespTree, treeWp, treeWpL, isPanic_intoVal]
  iapply treeWp_statusHeader
  iintro %h #Hid
  repeat (isplitr; · ipureintro; simp)
  iapply treeWp_bytes
  iintro %sl - - -
  repeat (isplitr; · ipureintro; simp)
  iapply treeWp_statusDowngrade
  iintro %di
  isplitr
  · ipureintro; exact isPanic_intoVal di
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
  icases Hl with ⟨-, Hh, -, -, Hlead, -, -, -, -, -, Hlearn, -, -, -, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hh with #Hh
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hlead with #Hlead
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hlearn with #Hlearn
  imodintro
  iframe Hs
  iunfold maintStatusRecv
  isplitr
  · ipureintro; exact Hnn
  iexists h
  iframe Hh Hid Hlead Hlearn

end etcd_dist
end EtcdGrove
end Perennial

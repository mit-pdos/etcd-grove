/- Store laws for the Maintenance RPC models. The request store establishes
the complete frozen protobuf from the caller's literal. The response store
decodes an optional header and lists of alarm members even when the caller
only uses the alarm codes. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsg
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplySize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : etcdserverpb.Assumptions]

theorem pbDefragmentRequestT_reqSat : (pbDefragmentRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.DefragmentRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.DefragmentRequest etcdserverpb.DefragmentRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.DefragmentRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.DefragmentRequest etcdserverpb.DefragmentRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbDefragmentRequestT, pbDefragmentRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbDefragmentRequestT, pbDefragmentRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, -, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.DefragmentRequest)
    (ty := etcdserverpb.DefragmentRequest.ty) l (zero_val etcdserverpb.DefragmentRequest))
  simp only [defragReqTree, treeWp, treeWpL]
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
  imod pbMsg_alloc etcdserverpb.DefragmentRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  iunfold defragReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold defragReqCells
  iunfold defragReqFields
  isplitr
  · itrivial
  iframe Hpb
  ipureintro; exact ufWire_nil _

omit package_sem in
theorem pbDefragmentRequestT_wireLen_lt (m : DefragReqC) (hu : m.uf = []) :
    (pbDefragmentRequestT (GF := GF)).wireLen m < grpcMsgMax := by
  change defragReqSize m < grpcMsgMax
  simp only [defragReqSize, hu, List.length_nil]
  decide

omit package_sem in
theorem pbDefragmentRequestT_wireLen_ok :
    ∃ m, (pbDefragmentRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[]⟩, pbDefragmentRequestT_wireLen_lt _ rfl⟩

theorem pbHashKVRequestT_reqSat : (pbHashKVRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.HashKVRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.HashKVRequest etcdserverpb.HashKVRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.HashKVRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.HashKVRequest etcdserverpb.HashKVRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbHashKVRequestT, pbHashKVRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbHashKVRequestT, pbHashKVRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, -, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.HashKVRequest)
    (ty := etcdserverpb.HashKVRequest.ty) l (zero_val etcdserverpb.HashKVRequest))
  simp only [hashKVReqTree, treeWp, treeWpL, isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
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
  icases Hl with ⟨Hst, HR, HU, HC, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod pbMsg_alloc etcdserverpb.HashKVRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  iunfold hashKVReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold hashKVReqCells
  iunfold hashKVReqFields
  isplitr
  · iframe HR
  iframe Hpb
  ipureintro; exact ufWire_nil _

omit package_sem in
theorem pbHashKVRequestT_wireLen_lt (m : HashKVReqC) (hu : m.uf = []) :
    (pbHashKVRequestT (GF := GF)).wireLen m < grpcMsgMax := by
  change hashKVReqSize m < grpcMsgMax
  simp only [hashKVReqSize, hu, List.length_nil]
  refine Nat.lt_of_le_of_lt ?_ (show 11 < grpcMsgMax by decide)
  have := varSize_le m.revision
  omega

omit package_sem in
theorem pbHashKVRequestT_wireLen_ok :
    ∃ m, (pbHashKVRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨W64 0, []⟩, pbHashKVRequestT_wireLen_lt _ rfl⟩

theorem pbAlarmRequestT_reqSat : (pbAlarmRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.AlarmRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AlarmRequest etcdserverpb.AlarmRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AlarmRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AlarmRequest etcdserverpb.AlarmRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbAlarmRequestT, pbAlarmRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbAlarmRequestT, pbAlarmRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, %Hw, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AlarmRequest)
    (ty := etcdserverpb.AlarmRequest.ty) l (zero_val etcdserverpb.AlarmRequest))
  simp only [alarmReqTree, treeWp, treeWpL, isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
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
  icases Hl with ⟨Hst, HX, HI, HA, HU, HC, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HX with #HX
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HI with #HI
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HA with #HA
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod pbMsg_alloc etcdserverpb.AlarmRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  isplitl
  rotate_left
  · ipureintro; exact Hw
  iunfold alarmReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold alarmReqCells
  iunfold alarmReqFields
  isplitr
  · iframe HX HI HA
  iframe Hpb
  ipureintro; exact ufWire_nil _

omit package_sem in
theorem pbAlarmRequestT_wireLen_lt (m : AlarmReqC) (hu : m.uf = []) :
    (pbAlarmRequestT (GF := GF)).wireLen m < grpcMsgMax := by
  change alarmReqSize m < grpcMsgMax
  simp only [alarmReqSize, hu, List.length_nil]
  refine Nat.lt_of_le_of_lt ?_ (show 33 < grpcMsgMax by decide)
  have := varSize_le (W64 (sint.Z m.action))
  have := varSize_le m.memberID
  have := varSize_le (W64 (sint.Z m.alarm))
  omega

omit package_sem in
theorem pbAlarmRequestT_wireLen_ok :
    ∃ m, (pbAlarmRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨W32 0, W64 0, W32 0, []⟩, pbAlarmRequestT_wireLen_lt _ rfl⟩


/-- Every header tree materializes a pointer. None of the three methods
inspects the header, including HashKV, which reads HashRevision. -/
theorem treeWp_maintHeader (h : Option HdrC) (Φ : val → IProp GF) :
    (∀ p : Loc, Φ #p) ⊢ treeWp (optHdrTree h) Φ := by
  iintro H
  cases h with
  | none =>
    simp only [optHdrTree, treeWp]
    iapply H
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
    iintro %p -
    imodintro
    iapply H

private theorem treeWp_maintMember (a : AlarmMemC) (Φ : val → IProp GF) :
    (∀ p : Loc, p.[etcdserverpb.AlarmMember, go!"MemberID"] ↦□ a.memberID ∗
      p.[etcdserverpb.AlarmMember, go!"Alarm"] ↦□ a.alarm -∗ Φ #p) ⊢
      treeWp (.ptr etcdserverpb.AlarmMember.ty (alarmMemTree a)) Φ := by
  iintro H
  unfold alarmMemTree
  iapply (treeWp_ptr_fupd (V := etcdserverpb.AlarmMember))
  simp only [treeWp, treeWpL, isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %p Hp
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨-, HM, HA, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ a.memberID).dfractional_persist _ $$ HM with #HM
  imod (typedPointsto_dfractional (GF := GF) _ a.alarm).dfractional_persist _ $$ HA with #HA
  imodintro
  iapply H
  iframe HM HA

theorem pbDefragmentResponseT_repSat : (pbDefragmentResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.DefragmentResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.DefragmentResponse etcdserverpb.DefragmentResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.DefragmentResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.DefragmentResponse etcdserverpb.DefragmentResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show defragRespRoC (GF := GF) null m ⊢ False
    unfold defragRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : DefragRespC)
  simp only [pbDefragmentResponseT, pbDefragmentResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.DefragmentResponse)
    (ty := etcdserverpb.DefragmentResponse.ty) l v)
  simp only [defragRespTree, treeWp, treeWpL]
  iapply treeWp_maintHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  imodintro
  iframe Hs
  ipureintro; exact Hnn

theorem pbHashKVResponseT_repSat : (pbHashKVResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.HashKVResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.HashKVResponse etcdserverpb.HashKVResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.HashKVResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.HashKVResponse etcdserverpb.HashKVResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show hashKVRespRoC (GF := GF) null m ⊢ False
    unfold hashKVRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : HashKVRespC)
  simp only [pbHashKVResponseT, pbHashKVResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.HashKVResponse)
    (ty := etcdserverpb.HashKVResponse.ty) l v)
  simp only [hashKVRespTree, treeWp, treeWpL]
  iapply treeWp_maintHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  simp only [isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, -, HX, HC, HR, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HX with #HX
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HC with #HC
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
  imodintro
  iunfold maintHashRecv
  iframe Hs HX HC HR
  ipureintro; exact Hnn

theorem pbAlarmResponseT_repSat : (pbAlarmResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.AlarmResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AlarmResponse etcdserverpb.AlarmResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.AlarmResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.AlarmResponse etcdserverpb.AlarmResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show alarmRespRoC (GF := GF) null m ⊢ False
    unfold alarmRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : AlarmRespC)
  simp only [pbAlarmResponseT, pbAlarmResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.AlarmResponse)
    (ty := etcdserverpb.AlarmResponse.ty) l v)
  simp only [alarmRespTree, treeWp, treeWpL]
  iapply treeWp_maintHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  iapply (treeWp_sliceMap (V := Loc) (fun a => .ptr etcdserverpb.AlarmMember.ty (alarmMemTree a))
    (fun a p => iprop(p.[etcdserverpb.AlarmMember, go!"MemberID"] ↦□ a.memberID ∗
      p.[etcdserverpb.AlarmMember, go!"Alarm"] ↦□ a.alarm))
    (fun a Φ => treeWp_maintMember a Φ))
  iintro %ps %sl - Hmem Hsl -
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
  icases Hl with ⟨-, -, HA, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HA with #HA
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imodintro
  iframe Hs
  iunfold maintAlarmRecv
  isplitr
  · ipureintro; exact Hnn
  iexists sl, ps
  iframe HA Hsl Hmem

/-! ## MoveLeader (#101 item 10): the request as HashKV's, the response as Defragment's -/

theorem pbMoveLeaderRequestT_reqSat : (pbMoveLeaderRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.MoveLeaderRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.MoveLeaderRequest etcdserverpb.MoveLeaderRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.MoveLeaderRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.MoveLeaderRequest etcdserverpb.MoveLeaderRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbMoveLeaderRequestT, pbMoveLeaderRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbMoveLeaderRequestT, pbMoveLeaderRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, -, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.MoveLeaderRequest)
    (ty := etcdserverpb.MoveLeaderRequest.ty) l (zero_val etcdserverpb.MoveLeaderRequest))
  simp only [moveLeaderReqTree, treeWp, treeWpL, isPanic_intoVal]
  simp [litBody, strctKes, kesσ, envσ]
  repeat (isplitr; · ipureintro; trivial)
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
  icases Hl with ⟨Hst, HR, HU, HC, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HR with #HR
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod pbMsg_alloc etcdserverpb.MoveLeaderRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  iunfold moveLeaderReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold moveLeaderReqCells
  iunfold moveLeaderReqFields
  isplitr
  · iframe HR
  iframe Hpb
  ipureintro; exact ufWire_nil _

omit package_sem in
theorem pbMoveLeaderRequestT_wireLen_lt (m : MoveLeaderReqC) (hu : m.uf = []) :
    (pbMoveLeaderRequestT (GF := GF)).wireLen m < grpcMsgMax := by
  change moveLeaderReqSize m < grpcMsgMax
  simp only [moveLeaderReqSize, hu, List.length_nil]
  refine Nat.lt_of_le_of_lt ?_ (show 11 < grpcMsgMax by decide)
  have := varSize_le m.targetID
  omega

omit package_sem in
theorem pbMoveLeaderRequestT_wireLen_ok :
    ∃ m, (pbMoveLeaderRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨W64 0, []⟩, pbMoveLeaderRequestT_wireLen_lt _ rfl⟩

theorem pbMoveLeaderResponseT_repSat : (pbMoveLeaderResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.MoveLeaderResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.MoveLeaderResponse etcdserverpb.MoveLeaderResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.MoveLeaderResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.MoveLeaderResponse etcdserverpb.MoveLeaderResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show moveLeaderRespRoC (GF := GF) null m ⊢ False
    unfold moveLeaderRespRoC
    iintro ⟨%H, -⟩
    exact absurd rfl H
  intro ls l (m : MoveLeaderRespC)
  simp only [pbMoveLeaderResponseT, pbMoveLeaderResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.MoveLeaderResponse)
    (ty := etcdserverpb.MoveLeaderResponse.ty) l v)
  simp only [moveLeaderRespTree, treeWp, treeWpL]
  iapply treeWp_maintHeader
  iintro %h
  isplitr
  · ipureintro; exact isPanic_intoVal h
  simp [litBody, strctKes, kesσ, envσ]
  wp_auto
  iexists _
  isplitr
  · ipureintro; rfl
  iframe Hl
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  imodintro
  iframe Hs
  ipureintro; exact Hnn

/-! ## Status (#101 items 4/10): an empty request; the response decodes both optional
messages and the full repeated error list, even when the caller ignores them, and its receive
model keeps the header's member ID, the leader and the learner flag -/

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
    (∀ p : Loc, statusDowngradeAt p h -∗ Φ #p) ⊢ treeWp (optDowngradeInfoTree h) Φ := by
  iintro H
  cases h with
  | none =>
    simp only [optDowngradeInfoTree, treeWp]
    iapply H
    simp only [statusDowngradeAt]; ipureintro; trivial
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
    iintro %p Hp
    ihave %Hnn := typedPointsto_not_null $$ Hp
    icases typedPointsto_split _ _ _ $$ Hp with Hp
    simp only [TypedPointsto.typedPointstoDef]
    icases Hp with ⟨-, Hen, -, -, -, -⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hen with #Hen
    imodintro
    iapply H
    simp only [statusDowngradeAt]
    iframe Hen
    ipureintro; exact Hnn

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
  iintro %di #Hdg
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
  icases Hl with ⟨-, Hh, -, -, Hlead, -, -, -, -, -, Hlearn, -, -, Hdi, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hh with #Hh
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hlead with #Hlead
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hlearn with #Hlearn
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hdi with #Hdi
  imodintro
  iframe Hs
  iunfold maintStatusRecv
  isplitr
  · ipureintro; exact Hnn
  iexists h, di
  iframe Hh Hid Hlead Hlearn Hdi Hdg

/-! ## Maintenance registrations (#98, 7859090166 and 7859126737)

Each equality fixes the model for a generated Go message type. The store
laws above and the witnesses in RegistryInterp check these choices. -/

axiom pbDefragmentRequestT_reg :
    grpcReqModelOf GF etcdserverpb.DefragmentRequest.ty = some (pbDefragmentRequestT (GF := GF))

/-- `pbDefragmentRequestT` may be used (registered). -/
theorem pbDefragmentRequestT_ok : grpcReqOk (pbDefragmentRequestT (GF := GF)) := .of_reg rfl pbDefragmentRequestT_reg

axiom pbHashKVRequestT_reg :
    grpcReqModelOf GF etcdserverpb.HashKVRequest.ty = some (pbHashKVRequestT (GF := GF))

/-- `pbHashKVRequestT` may be used (registered). -/
theorem pbHashKVRequestT_ok : grpcReqOk (pbHashKVRequestT (GF := GF)) := .of_reg rfl pbHashKVRequestT_reg

/-- **`AlarmRequest`'s registration**.
**Its bound** (landing B1 of #91): the received content's size below `grpcMsgMax` is its sender's, which `Invoke` asks of
every request, so it covers messages sent by verified senders only; another client's uncompressed message has a content
under `2 ^ 33`. -/
axiom pbAlarmRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AlarmRequest.ty = some (pbAlarmRequestT (GF := GF))

/-- `pbAlarmRequestT` may be used (registered). -/
theorem pbAlarmRequestT_ok : grpcReqOk (pbAlarmRequestT (GF := GF)) := .of_reg rfl pbAlarmRequestT_reg

axiom pbDefragmentResponseT_reg :
    grpcRepModelOf GF etcdserverpb.DefragmentResponse.ty = some (pbDefragmentResponseT (GF := GF))

/-- `pbDefragmentResponseT` may be used (registered). -/
theorem pbDefragmentResponseT_ok : grpcRepOk (pbDefragmentResponseT (GF := GF)) := .of_reg rfl pbDefragmentResponseT_reg

axiom pbHashKVResponseT_reg :
    grpcRepModelOf GF etcdserverpb.HashKVResponse.ty = some (pbHashKVResponseT (GF := GF))

/-- `pbHashKVResponseT` may be used (registered). -/
theorem pbHashKVResponseT_ok : grpcRepOk (pbHashKVResponseT (GF := GF)) := .of_reg rfl pbHashKVResponseT_reg

axiom pbAlarmResponseT_reg :
    grpcRepModelOf GF etcdserverpb.AlarmResponse.ty = some (pbAlarmResponseT (GF := GF))

/-- `pbAlarmResponseT` may be used (registered). -/
theorem pbAlarmResponseT_ok : grpcRepOk (pbAlarmResponseT (GF := GF)) := .of_reg rfl pbAlarmResponseT_reg

/-! MoveLeader's registrations (#101 item 10), in the same form. -/

axiom pbMoveLeaderRequestT_reg :
    grpcReqModelOf GF etcdserverpb.MoveLeaderRequest.ty = some (pbMoveLeaderRequestT (GF := GF))

/-- `pbMoveLeaderRequestT` may be used (registered). -/
theorem pbMoveLeaderRequestT_ok : grpcReqOk (pbMoveLeaderRequestT (GF := GF)) := .of_reg rfl pbMoveLeaderRequestT_reg

axiom pbMoveLeaderResponseT_reg :
    grpcRepModelOf GF etcdserverpb.MoveLeaderResponse.ty = some (pbMoveLeaderResponseT (GF := GF))

/-- `pbMoveLeaderResponseT` may be used (registered). -/
theorem pbMoveLeaderResponseT_ok : grpcRepOk (pbMoveLeaderResponseT (GF := GF)) := .of_reg rfl pbMoveLeaderResponseT_reg

/-! Status's registrations (#101 items 4/10), in the same form. -/

axiom pbStatusRequestT_reg :
    grpcReqModelOf GF etcdserverpb.StatusRequest.ty = some (pbStatusRequestT (GF := GF))

/-- `pbStatusRequestT` may be used (registered). -/
theorem pbStatusRequestT_ok : grpcReqOk (pbStatusRequestT (GF := GF)) := .of_reg rfl pbStatusRequestT_reg

axiom pbStatusResponseT_reg :
    grpcRepModelOf GF etcdserverpb.StatusResponse.ty = some (pbStatusResponseT (GF := GF))

/-- `pbStatusResponseT` may be used (registered). -/
theorem pbStatusResponseT_ok : grpcRepOk (pbStatusResponseT (GF := GF)) := .of_reg rfl pbStatusResponseT_reg

end etcd_dist
end EtcdGrove
end Perennial

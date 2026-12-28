/- Heap models, store laws and registrations of Maintenance.Downgrade's messages (#102 item 10), in the
form of `MaintMsg.lean` and `MaintMsgSat.lean`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsgSat
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net EtcdPb go_etcd_io.etcd.api.v3

instance DowngradeReqC.msgCountable : Pos.Countable DowngradeReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.action, r.version, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance DowngradeRespC.msgCountable : Pos.Countable DowngradeRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.version, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

section wire
variable [GooseExts] [GoGlobalContext]

abbrev downgradeReqWire : ProtoWire :=
  ⟨etcdserverpb.DowngradeRequest.ty, DowngradeReqC, downgradeReqTree, inferInstance, none⟩

abbrev downgradeRespWire : ProtoWire :=
  ⟨etcdserverpb.DowngradeResponse.ty, DowngradeRespC, downgradeRespTree, inferInstance, none⟩

end wire

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*pb.DowngradeRequest`** on the wire: the caller's literal, given up whole (the hidden fields included), its
action and version, no unknown fields. The handler's copy is frozen, both kinds of fields (`downgradeReqRoC`). -/
def pbDowngradeRequest : ProtoMsg GF where
  ty := etcdserverpb.DowngradeRequest.ty
  M := DowngradeReqC
  tree := downgradeReqTree
  send p m := iprop(∃ v : etcdserverpb.DowngradeRequest, p ↦ v ∗
    ⌜m = ⟨v.Action', v.Version', []⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := downgradeReqSize
  recv := downgradeReqRoC
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.DowngradeRequest))
  own p := iprop(∃ v : etcdserverpb.DowngradeRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbDowngradeRequestT : ProtoMsgT GF := { pbDowngradeRequest with }

@[simp] theorem pbDowngradeRequest_wire :
    (pbDowngradeRequest (GF := GF)).wire = downgradeReqWire := rfl

/-- **The decoded `*pb.DowngradeResponse` `p`**, read-only: the cluster version it reports. -/
def downgradeRespRd (p : Loc) (m : DowngradeRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ p.[etcdserverpb.DowngradeResponse, go!"Version"] ↦□ m.version)

instance downgradeRespRd_persistent (p : Loc) (m : DowngradeRespC) :
    Persistent (downgradeRespRd (GF := GF) p m) := by
  unfold downgradeRespRd; infer_instance

/-- **A `*pb.DowngradeResponse`** on the wire. The sender's is frozen (`downgradeRespRoC`: its `Header` and the
header's fields, its `Version`, read-only, both levels' hidden cells in protobuf's invariant) with no unknown
fields, as `pbAuthenticateResponse`'s: a handler cannot write a reply it has returned while gRPC marshals it. The
client reads `downgradeRespRd`. -/
def pbDowngradeResponse : ProtoMsg GF where
  ty := etcdserverpb.DowngradeResponse.ty
  M := DowngradeRespC
  tree := downgradeRespTree
  send p m := iprop(downgradeRespRoC p m ∗ ⌜m.uf = []⌝)
  recv := downgradeRespRd
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.DowngradeResponse))
  own p := iprop(∃ v : etcdserverpb.DowngradeResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbDowngradeResponseT : ProtoMsgT GF := { pbDowngradeResponse with }

@[simp] theorem pbDowngradeResponse_wire :
    (pbDowngradeResponse (GF := GF)).wire = downgradeRespWire := rfl

end defs

section sat
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : etcdserverpb.Assumptions]

theorem pbDowngradeRequestT_reqSat : (pbDowngradeRequestT (GF := GF)).ReqSat := by
  refine ⟨⟨etcdserverpb.DowngradeRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.DowngradeRequest etcdserverpb.DowngradeRequest.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.DowngradeRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.DowngradeRequest etcdserverpb.DowngradeRequest.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    simp only [pbDowngradeRequestT, pbDowngradeRequest]
    iintro ⟨%req, Hp, -⟩
    ihave %H := typedPointsto_not_null $$ Hp
    exact absurd rfl H
  intro ls l m
  simp only [pbDowngradeRequestT, pbDowngradeRequest]
  iintro ⟨⟨%req, Hp, %Hm⟩, -, Hl⟩
  obtain ⟨rfl, Hu⟩ := Hm
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.DowngradeRequest)
    (ty := etcdserverpb.DowngradeRequest.ty) l (zero_val etcdserverpb.DowngradeRequest))
  simp only [downgradeReqTree, treeWp, treeWpL, isPanic_intoVal]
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
  icases Hl with ⟨Hst, HA, HV, HU, HC, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HA with #HA
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HV with #HV
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod pbMsg_alloc etcdserverpb.DowngradeRequest l _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [Hst HC HU Hnil] with #Hpb
  · iframe; iexact Hnil
  imodintro
  isplitl
  rotate_left
  · itrivial
  iunfold downgradeReqRoC
  isplitr
  · ipureintro; exact Hnn
  iunfold downgradeReqCells
  iunfold downgradeReqFields
  isplitr
  · iframe HA HV
  iframe Hpb
  ipureintro; exact ufWire_nil _

omit package_sem in
theorem pbDowngradeRequestT_wireLen_ok :
    ∃ m, (pbDowngradeRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨W32 0, [], []⟩, by change downgradeReqSize ⟨W32 0, [], []⟩ < grpcMsgMax; decide⟩

theorem pbDowngradeResponseT_repSat : (pbDowngradeResponseT (GF := GF)).RepSat := by
  apply ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
  refine ⟨⟨etcdserverpb.DowngradeResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.DowngradeResponse etcdserverpb.DowngradeResponse.ty),
      fun l => .rfl⟩,
    ⟨etcdserverpb.DowngradeResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped etcdserverpb.DowngradeResponse etcdserverpb.DowngradeResponse.ty),
      fun l => .rfl⟩,
    ?_, ?_⟩
  · intro m
    show iprop(downgradeRespRoC (GF := GF) null m ∗ ⌜m.uf = []⌝) ⊢ False
    unfold downgradeRespRoC
    iintro ⟨⟨%H, -⟩, -⟩
    exact absurd rfl H
  intro ls l (m : DowngradeRespC)
  simp only [pbDowngradeResponseT, pbDowngradeResponse]
  iintro ⟨Hs, ⟨%v, Hl⟩⟩
  iapply wp_fupd
  iapply (storeInto_wp_typed (V := etcdserverpb.DowngradeResponse)
    (ty := etcdserverpb.DowngradeResponse.ty) l v)
  simp only [downgradeRespTree, treeWp, treeWpL, isPanic_intoVal]
  iapply treeWp_maintHeader
  iintro %h
  repeat (isplitr; · ipureintro; simp)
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
  icases Hl with ⟨-, -, HV, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HV with #HV
  imodintro
  iframe Hs
  iunfold downgradeRespRd
  iframe HV
  ipureintro; exact Hnn

/-! ## Registrations (#102 item 10), in the form of `MaintMsgSat.lean`'s. Approved by coordinator-E (#102 7967014205). -/

axiom pbDowngradeRequestT_reg :
    grpcReqModelOf GF etcdserverpb.DowngradeRequest.ty = some (pbDowngradeRequestT (GF := GF))

/-- `pbDowngradeRequestT` may be used (registered). -/
theorem pbDowngradeRequestT_ok : grpcReqOk (pbDowngradeRequestT (GF := GF)) := .of_reg rfl pbDowngradeRequestT_reg

axiom pbDowngradeResponseT_reg :
    grpcRepModelOf GF etcdserverpb.DowngradeResponse.ty = some (pbDowngradeResponseT (GF := GF))

/-- `pbDowngradeResponseT` may be used (registered). -/
theorem pbDowngradeResponseT_ok : grpcRepOk (pbDowngradeResponseT (GF := GF)) := .of_reg rfl pbDowngradeResponseT_reg

end sat

end etcd_dist
end EtcdGrove
end Perennial

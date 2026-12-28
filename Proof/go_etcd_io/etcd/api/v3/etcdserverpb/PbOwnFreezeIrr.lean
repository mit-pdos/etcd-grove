/-
**A server's requests frozen from their struct** (2026-12-23, #91; as `PbOwnFreezeReq.lean`): the sub-messages of
an `InternalRaftRequest` the server's methods build or write before they propose them
(`EtcdServer.{LeaseGrant, Compact, UserAdd, UserChangePassword, Authenticate, publishV3, updateClusterVersionV3, ...}`): from the struct's
points-to and its slices at some fraction to the codec's frozen message, which `proto.MarshalIRR` takes. A literal's
unknown fields are nil (`_lit`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequestSubO
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReq
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeTxn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

namespace EtcdPb

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem leaseGrantReq_freeze (l : Loc) (v : etcdserverpb.LeaseGrantRequest) (du : DFrac) (uf : List w8)
    (hu : ufWire leaseGrantReqSchema uf) (E : CoPset) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢ |={E}=> leaseGrantReqRoC (GF := GF) l ⟨v.TTL', v.ID', uf⟩ :=
  (leaseGrantReqOwnC_intro l v du uf hu).trans (leaseGrantReqOwnC_freeze l _ E)

theorem compactReq_freeze (l : Loc) (v : etcdserverpb.CompactionRequest) (du : DFrac) (uf : List w8)
    (hu : ufWire compactReqSchema uf) (E : CoPset) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢ |={E}=> compactReqRoC (GF := GF) l ⟨v.Revision', v.Physical', uf⟩ :=
  (compactReqOwnC_intro l v du uf hu).trans (compactReqOwnC_freeze l _ E)

theorem authUserAddReq_freeze (l : Loc) (v : etcdserverpb.AuthUserAddRequest) (oo : Option UserAddOptsC)
    (du : DFrac) (uf : List w8) (hu : ufWire authUserAddReqSchema uf) (E : CoPset) :
    l ↦ v ∗ optUao v.Options' oo ∗ v.unknownFields' ↦*{du} uf ⊢
      |={E}=> authUserAddReqRoC (GF := GF) l ⟨v.Name', v.Password', oo, v.HashedPassword', uf⟩ :=
  (authUserAddReqOwnC_intro l v oo du uf hu).trans (authUserAddReqOwnC_freeze l _ E)

theorem leaseRevokeReq_freeze_lit (l : Loc) (v : etcdserverpb.LeaseRevokeRequest)
    (E : CoPset) :
    l ↦ v ∗ ⌜v.unknownFields' = slice.nil⌝ ⊢ |={E}=> leaseRevokeReqRoC (GF := GF) l ⟨v.ID', []⟩ := by
  iintro ⟨Hl, %hn⟩
  iapply leaseRevokeReqDecSt_freezeRo l _ (ufWire_nil _) E
  unfold leaseRevokeReqDecSt
  iexists v
  iframe Hl
  rw [hn]
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem leasePrimaryReq_freeze_lit (l : Loc) (v : etcdserverpb.LeasePrimaryRequest)
    (E : CoPset) :
    l ↦ v ∗ ⌜v.unknownFields' = slice.nil⌝ ⊢ |={E}=> leasePrimaryReqRoC (GF := GF) l ⟨v.MemberId', []⟩ := by
  iintro ⟨Hl, %hn⟩
  iapply leasePrimaryReqDecSt_freezeRo l _ (ufWire_nil _) E
  unfold leasePrimaryReqDecSt
  iexists v
  iframe Hl
  rw [hn]
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem internalAuthReq_freeze_lit (l : Loc) (v : etcdserverpb.InternalAuthenticateRequest)
    (E : CoPset) :
    l ↦ v ∗ ⌜v.unknownFields' = slice.nil⌝ ⊢ |={E}=> internalAuthReqRoC (GF := GF) l ⟨v.Name', v.Password', v.SimpleToken', []⟩ := by
  iintro ⟨Hl, %hn⟩
  iapply internalAuthReqDecSt_freezeRo l _ (ufWire_nil _) E
  unfold internalAuthReqDecSt
  iexists v
  iframe Hl
  rw [hn]
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem authUserChangePasswordReq_freeze (l : Loc) (v : etcdserverpb.AuthUserChangePasswordRequest)
    (du : DFrac) (uf : List w8) (hu : ufWire authUserChangePasswordReqSchema uf) (E : CoPset) :
    l ↦ v ∗ v.unknownFields' ↦*{du} uf ⊢
      |={E}=> authUserChangePasswordReqRoC (GF := GF) l ⟨v.Name', v.Password', v.HashedPassword', uf⟩ := by
  unfold authUserChangePasswordReqRoC authUserChangePasswordReqCells authUserChangePasswordReqFields
  iintro ⟨Hl, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Name with #HName
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Password with #HPassword
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HashedPassword with #HHashedPassword
  imod pbMsg_alloc_frac etcdserverpb.AuthUserChangePasswordRequest l _ _ _ uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.AuthUserChangePasswordRequest.ty) uf
        rw [pbSchemaOf_authUserChangePasswordReq]; exact ufWire_nilSchema hu)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe HName HPassword HHashedPassword
  isplitr
  · iexact Hpb
  ipureintro; exact hu

theorem attrs_freeze_lit (l : Loc) (v : membershippb.Attributes) (d : DFrac) (urls : List (List w8))
    (E : CoPset) :
    l ↦ v ∗ ⌜v.unknownFields' = slice.nil⌝ ∗ v.ClientUrls' ↦*{d} urls ⊢ |={E}=> attrsRoC (GF := GF) l ⟨v.Name', urls, []⟩ := by
  unfold attrsRoC attrsCells attrsFields
  iintro ⟨Hl, %hn, HB1⟩
  ihave HUs := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hn]
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Name with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ClientUrls with #H3
  imod ownSlice_persist _ _ _ $$ HB1 with #HB1
  imod pbMsg_alloc_frac membershippb.Attributes l _ _ _ [] _ E (ufWire_nil _)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
    iexact HUs
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists v.ClientUrls'
    iframe H2 H3 HB1
  isplitr
  · iexact Hpb
  ipureintro; exact ufWire_nil _

theorem clusterMemberAttrSetReq_freeze_lit (l : Loc) (v : membershippb.ClusterMemberAttrSetRequest) (a : AttrsC)
    (E : CoPset) :
    l ↦ v ∗ ⌜v.unknownFields' = slice.nil⌝ ∗ attrsRoC v.MemberAttributes' a ⊢
      |={E}=> clusterMemberAttrSetReqRoC (GF := GF) l ⟨v.Member_ID', some a, []⟩ := by
  unfold clusterMemberAttrSetReqRoC clusterMemberAttrSetReqSubs
  iintro ⟨Hl, %hn, #Hh⟩
  ihave HUs := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hn]
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Member_ID with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MemberAttributes with #H2
  imod pbMsg_alloc_frac membershippb.ClusterMemberAttrSetRequest l _ _ _ [] _ E (ufWire_nil _)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
    iexact HUs
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists v.MemberAttributes'
    simp only [optAttributes]
    iframe H1 H2 Hh
  isplitr
  · iexact Hpb
  ipureintro; exact ufWire_nil _

theorem clusterVersionSetReq_freeze_lit (l : Loc) (v : membershippb.ClusterVersionSetRequest) (E : CoPset) :
    l ↦ v ∗ ⌜v.unknownFields' = slice.nil⌝ ⊢ |={E}=> clusterVersionSetReqRoC (GF := GF) l ⟨v.Ver', []⟩ := by
  unfold clusterVersionSetReqRoC clusterVersionSetReqCells clusterVersionSetReqFields
  iintro ⟨Hl, %hn⟩
  ihave HUs := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hn]
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ver with #H1
  imod pbMsg_alloc_frac membershippb.ClusterVersionSetRequest l _ _ _ [] _ E (ufWire_nil _)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
    iexact HUs
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact H1
  isplitr
  · iexact Hpb
  ipureintro; exact ufWire_nil _

end freeze
end EtcdPb
end EtcdGrove
end Perennial

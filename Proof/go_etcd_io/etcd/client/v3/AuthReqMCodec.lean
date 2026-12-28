/-
**Auth's admin and query requests are protobuf's codec** (K-a2, 2026-12-28): the bridges of the eleven models
(`InvAuthAdmin.lean`, `InvAuthQuery.lean`) to the generated instances.
-/
module

public import Proof.google_golang_org.grpc.CodecAtOf
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReqM
public import Proof.go_etcd_io.etcd.client.v3.InvAuthQuery

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`pbAuthDisableRequest` is protobuf's codec at the generated instance.** -/
theorem pbAuthDisableRequest_codecAt :
    (pbAuthDisableRequest (GF := GF)).CodecAtE authDisableReqEncM pbAuthDisableReqC pbAuthDisableReqO (fun c => c) := by
  show (pbAuthDisableRequest (GF := GF)).CodecAtE (wireEncRel (fun c : AuthDisableReqC => c)
    (fun c => ufWire authDisableReqSchema c.uf ∧ c.uf = [] ∧ authDisableReqSize c < grpcMsgMax)
    (pbEncC (pbAuthDisableReqC (GF := GF)))) pbAuthDisableReqC pbAuthDisableReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨trivial, (pbAuthDisableReqC_ufValid c).2 h.1⟩
  · intro l (m : AuthDisableReqC)
    show iprop(authDisableReqOwnC l m ∗ ⌜m.uf = [] ∧ authDisableReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : AuthDisableReqC, authDisableReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ authDisableReqSize c ≤ authDisableReqSize m⌝ ∗
      (authDisableReqOwnC l c -∗ (authDisableReqOwnC l m ∗ ⌜m.uf = [] ∧ authDisableReqSize m < grpcMsgMax⌝)))
    iintro ⟨Hc, %Hv⟩
    iexists m
    isplitl [Hc]
    · iexact Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨by rw [Hv.1]; exact ufWire_nil _, Hv.1, Hv.2⟩, Nat.le_refl _⟩
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact Hv
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthDisableRequest)) ⊢ authDisableReqAny l
    unfold authDisableReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : AuthDisableReqC) h
    show authDisableReqOwnC (GF := GF) l c ⊢ |={⊤}=> (authDisableReqRoC l c ∗ ⌜authDisableReqSize c < grpcMsgMax⌝) ∗ iprop(True)
    iintro H
    imod authDisableReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · isplitr
      · iexact Hr
      · ipureintro; exact h.2.2
    · itrivial

/-- **`pbAuthUserDeleteRequest` is protobuf's codec at the generated instance.** -/
theorem pbAuthUserDeleteRequest_codecAt :
    (pbAuthUserDeleteRequest (GF := GF)).CodecAtE authUserDeleteReqEncM pbAuthUserDeleteReqC pbAuthUserDeleteReqO (fun c => c) := by
  show (pbAuthUserDeleteRequest (GF := GF)).CodecAtE (wireEncRel (fun c : AuthUserDeleteReqC => c)
    (fun c => models_lab.pbcodec.utf8Valid c.name = true ∧ ufWire authUserDeleteReqSchema c.uf ∧ c.uf = [] ∧ authUserDeleteReqSize c < grpcMsgMax)
    (pbEncC (pbAuthUserDeleteReqC (GF := GF)))) pbAuthUserDeleteReqC pbAuthUserDeleteReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨h.1, (pbAuthUserDeleteReqC_ufValid c).2 h.2.1⟩
  · intro l (m : AuthUserDeleteReqC)
    show iprop(authUserDeleteReqOwnC l m ∗ ⌜m.uf = [] ∧ authUserDeleteReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : AuthUserDeleteReqC, authUserDeleteReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ authUserDeleteReqSize c ≤ authUserDeleteReqSize m⌝ ∗
      (authUserDeleteReqOwnC l c -∗ (authUserDeleteReqOwnC l m ∗ ⌜m.uf = [] ∧ authUserDeleteReqSize m < grpcMsgMax⌝)))
    iintro ⟨Hc, %Hv⟩
    iexists m
    isplitl [Hc]
    · iexact Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨hm, by rw [Hv.1]; exact ufWire_nil _, Hv.1, Hv.2⟩, Nat.le_refl _⟩
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact Hv
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthUserDeleteRequest)) ⊢ authUserDeleteReqAny l
    unfold authUserDeleteReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : AuthUserDeleteReqC) h
    show authUserDeleteReqOwnC (GF := GF) l c ⊢ |={⊤}=> (authUserDeleteReqRoC l c ∗ ⌜authUserDeleteReqSize c < grpcMsgMax⌝) ∗ iprop(True)
    iintro H
    imod authUserDeleteReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · isplitr
      · iexact Hr
      · ipureintro; exact h.2.2.2
    · itrivial

/-- **`pbAuthUserChangePasswordRequest` is protobuf's codec at the generated instance.** -/
theorem pbAuthUserChangePasswordRequest_codecAt :
    (pbAuthUserChangePasswordRequest (GF := GF)).CodecAtE authUserChangePasswordReqEncM pbAuthUserChangePasswordReqC pbAuthUserChangePasswordReqO (fun c => c) := by
  show (pbAuthUserChangePasswordRequest (GF := GF)).CodecAtE (wireEncRel (fun c : AuthUserChangePasswordReqC => c)
    (fun c => authUserChangePasswordReqStrOk c ∧ ufWire authUserChangePasswordReqSchema c.uf ∧ c.uf = [] ∧ authUserChangePasswordReqSize c < grpcMsgMax)
    (pbEncC (pbAuthUserChangePasswordReqC (GF := GF)))) pbAuthUserChangePasswordReqC pbAuthUserChangePasswordReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨h.1, (pbAuthUserChangePasswordReqC_ufValid c).2 h.2.1⟩
  · intro l (m : AuthUserChangePasswordReqC)
    show iprop(authUserChangePasswordReqOwnC l m ∗ ⌜m.uf = [] ∧ authUserChangePasswordReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : AuthUserChangePasswordReqC, authUserChangePasswordReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ authUserChangePasswordReqSize c ≤ authUserChangePasswordReqSize m⌝ ∗
      (authUserChangePasswordReqOwnC l c -∗ (authUserChangePasswordReqOwnC l m ∗ ⌜m.uf = [] ∧ authUserChangePasswordReqSize m < grpcMsgMax⌝)))
    iintro ⟨Hc, %Hv⟩
    iexists m
    isplitl [Hc]
    · iexact Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨hm, by rw [Hv.1]; exact ufWire_nil _, Hv.1, Hv.2⟩, Nat.le_refl _⟩
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact Hv
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthUserChangePasswordRequest)) ⊢ authUserChangePasswordReqAny l
    unfold authUserChangePasswordReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : AuthUserChangePasswordReqC) h
    show authUserChangePasswordReqOwnC (GF := GF) l c ⊢ |={⊤}=> ⌜l ≠ null⌝ ∗ (authUserChangePasswordReqOwnC l c ∗ ⌜authUserChangePasswordReqSize c < grpcMsgMax⌝)
    iintro H
    ihave %Hnn : ⌜l ≠ null⌝ $$ [H]
    · ihave Ha := authUserChangePasswordReqOwnC_any l c $$ H
      unfold authUserChangePasswordReqAny
      icases Ha with ⟨%v, Hp⟩
      ihave %H := typedPointsto_not_null $$ Hp
      ipureintro; exact H
    imodintro
    isplitr
    · ipureintro; exact Hnn
    isplitl [H]
    · iexact H
    · ipureintro; exact h.2.2.2

/-- **`pbAuthUserRevokeRoleRequest` is protobuf's codec at the generated instance.** -/
theorem pbAuthUserRevokeRoleRequest_codecAt :
    (pbAuthUserRevokeRoleRequest (GF := GF)).CodecAtE authUserRevokeRoleReqEncM pbAuthUserRevokeRoleReqC pbAuthUserRevokeRoleReqO (fun c => c) := by
  show (pbAuthUserRevokeRoleRequest (GF := GF)).CodecAtE (wireEncRel (fun c : AuthUserRevokeRoleReqC => c)
    (fun c => authUserRevokeRoleReqStrOk c ∧ ufWire authUserRevokeRoleReqSchema c.uf ∧ c.uf = [] ∧ authUserRevokeRoleReqSize c < grpcMsgMax)
    (pbEncC (pbAuthUserRevokeRoleReqC (GF := GF)))) pbAuthUserRevokeRoleReqC pbAuthUserRevokeRoleReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨h.1, (pbAuthUserRevokeRoleReqC_ufValid c).2 h.2.1⟩
  · intro l (m : AuthUserRevokeRoleReqC)
    show iprop(authUserRevokeRoleReqOwnC l m ∗ ⌜m.uf = [] ∧ authUserRevokeRoleReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : AuthUserRevokeRoleReqC, authUserRevokeRoleReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ authUserRevokeRoleReqSize c ≤ authUserRevokeRoleReqSize m⌝ ∗
      (authUserRevokeRoleReqOwnC l c -∗ (authUserRevokeRoleReqOwnC l m ∗ ⌜m.uf = [] ∧ authUserRevokeRoleReqSize m < grpcMsgMax⌝)))
    iintro ⟨Hc, %Hv⟩
    iexists m
    isplitl [Hc]
    · iexact Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨hm, by rw [Hv.1]; exact ufWire_nil _, Hv.1, Hv.2⟩, Nat.le_refl _⟩
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact Hv
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthUserRevokeRoleRequest)) ⊢ authUserRevokeRoleReqAny l
    unfold authUserRevokeRoleReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : AuthUserRevokeRoleReqC) h
    show authUserRevokeRoleReqOwnC (GF := GF) l c ⊢ |={⊤}=> (authUserRevokeRoleReqRoC l c ∗ ⌜authUserRevokeRoleReqSize c < grpcMsgMax⌝) ∗ iprop(True)
    iintro H
    imod authUserRevokeRoleReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · isplitr
      · iexact Hr
      · ipureintro; exact h.2.2.2
    · itrivial

/-- **`pbAuthRoleRevokePermissionRequest` is protobuf's codec at the generated instance.** -/
theorem pbAuthRoleRevokePermissionRequest_codecAt :
    (pbAuthRoleRevokePermissionRequest (GF := GF)).CodecAtE authRoleRevokePermissionReqEncM pbAuthRoleRevokePermissionReqC pbAuthRoleRevokePermissionReqO (fun c => c) := by
  show (pbAuthRoleRevokePermissionRequest (GF := GF)).CodecAtE (wireEncRel (fun c : AuthRoleRevokePermissionReqC => c)
    (fun c => models_lab.pbcodec.utf8Valid c.role = true ∧ ufWire authRoleRevokePermissionReqSchema c.uf ∧ c.uf = [] ∧ authRoleRevokePermissionReqSize c < grpcMsgMax)
    (pbEncC (pbAuthRoleRevokePermissionReqC (GF := GF)))) pbAuthRoleRevokePermissionReqC pbAuthRoleRevokePermissionReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨h.1, (pbAuthRoleRevokePermissionReqC_ufValid c).2 h.2.1⟩
  · intro l (m : AuthRoleRevokePermissionReqC)
    show iprop(authRoleRevokePermissionReqOwnC l m ∗ ⌜m.uf = [] ∧ authRoleRevokePermissionReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : AuthRoleRevokePermissionReqC, authRoleRevokePermissionReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ authRoleRevokePermissionReqSize c ≤ authRoleRevokePermissionReqSize m⌝ ∗
      (authRoleRevokePermissionReqOwnC l c -∗ (authRoleRevokePermissionReqOwnC l m ∗ ⌜m.uf = [] ∧ authRoleRevokePermissionReqSize m < grpcMsgMax⌝)))
    iintro ⟨Hc, %Hv⟩
    iexists m
    isplitl [Hc]
    · iexact Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨hm, by rw [Hv.1]; exact ufWire_nil _, Hv.1, Hv.2⟩, Nat.le_refl _⟩
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact Hv
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionRequest)) ⊢ authRoleRevokePermissionReqAny l
    unfold authRoleRevokePermissionReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : AuthRoleRevokePermissionReqC) h
    show authRoleRevokePermissionReqOwnC (GF := GF) l c ⊢ |={⊤}=> (authRoleRevokePermissionReqRoC l c ∗ ⌜authRoleRevokePermissionReqSize c < grpcMsgMax⌝) ∗ iprop(True)
    iintro H
    imod authRoleRevokePermissionReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · isplitr
      · iexact Hr
      · ipureintro; exact h.2.2.2
    · itrivial

/-- **`pbAuthRoleDeleteRequest` is protobuf's codec at the generated instance.** -/
theorem pbAuthRoleDeleteRequest_codecAt :
    (pbAuthRoleDeleteRequest (GF := GF)).CodecAtE authRoleDeleteReqEncM pbAuthRoleDeleteReqC pbAuthRoleDeleteReqO (fun c => c) := by
  show (pbAuthRoleDeleteRequest (GF := GF)).CodecAtE (wireEncRel (fun c : AuthRoleDeleteReqC => c)
    (fun c => models_lab.pbcodec.utf8Valid c.role = true ∧ ufWire authRoleDeleteReqSchema c.uf ∧ c.uf = [] ∧ authRoleDeleteReqSize c < grpcMsgMax)
    (pbEncC (pbAuthRoleDeleteReqC (GF := GF)))) pbAuthRoleDeleteReqC pbAuthRoleDeleteReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨h.1, (pbAuthRoleDeleteReqC_ufValid c).2 h.2.1⟩
  · intro l (m : AuthRoleDeleteReqC)
    show iprop(authRoleDeleteReqOwnC l m ∗ ⌜m.uf = [] ∧ authRoleDeleteReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : AuthRoleDeleteReqC, authRoleDeleteReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ authRoleDeleteReqSize c ≤ authRoleDeleteReqSize m⌝ ∗
      (authRoleDeleteReqOwnC l c -∗ (authRoleDeleteReqOwnC l m ∗ ⌜m.uf = [] ∧ authRoleDeleteReqSize m < grpcMsgMax⌝)))
    iintro ⟨Hc, %Hv⟩
    iexists m
    isplitl [Hc]
    · iexact Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨hm, by rw [Hv.1]; exact ufWire_nil _, Hv.1, Hv.2⟩, Nat.le_refl _⟩
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact Hv
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthRoleDeleteRequest)) ⊢ authRoleDeleteReqAny l
    unfold authRoleDeleteReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : AuthRoleDeleteReqC) h
    show authRoleDeleteReqOwnC (GF := GF) l c ⊢ |={⊤}=> (authRoleDeleteReqRoC l c ∗ ⌜authRoleDeleteReqSize c < grpcMsgMax⌝) ∗ iprop(True)
    iintro H
    imod authRoleDeleteReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · isplitr
      · iexact Hr
      · ipureintro; exact h.2.2.2
    · itrivial

/-- **`pbAuthUserGetRequest` is protobuf's codec at the generated instance.** -/
theorem pbAuthUserGetRequest_codecAt :
    (pbAuthUserGetRequest (GF := GF)).CodecAtE authUserGetReqEncM pbAuthUserGetReqC pbAuthUserGetReqO (fun c => c) := by
  show (pbAuthUserGetRequest (GF := GF)).CodecAtE (wireEncRel (fun c : AuthUserGetReqC => c)
    (fun c => models_lab.pbcodec.utf8Valid c.name = true ∧ ufWire authUserGetReqSchema c.uf ∧ c.uf = [] ∧ authUserGetReqSize c < grpcMsgMax)
    (pbEncC (pbAuthUserGetReqC (GF := GF)))) pbAuthUserGetReqC pbAuthUserGetReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨h.1, (pbAuthUserGetReqC_ufValid c).2 h.2.1⟩
  · intro l (m : AuthUserGetReqC)
    show iprop(authUserGetReqOwnC l m ∗ ⌜m.uf = [] ∧ authUserGetReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : AuthUserGetReqC, authUserGetReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ authUserGetReqSize c ≤ authUserGetReqSize m⌝ ∗
      (authUserGetReqOwnC l c -∗ (authUserGetReqOwnC l m ∗ ⌜m.uf = [] ∧ authUserGetReqSize m < grpcMsgMax⌝)))
    iintro ⟨Hc, %Hv⟩
    iexists m
    isplitl [Hc]
    · iexact Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨hm, by rw [Hv.1]; exact ufWire_nil _, Hv.1, Hv.2⟩, Nat.le_refl _⟩
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact Hv
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthUserGetRequest)) ⊢ authUserGetReqAny l
    unfold authUserGetReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : AuthUserGetReqC) h
    show authUserGetReqOwnC (GF := GF) l c ⊢ |={⊤}=> (authUserGetReqRoC l c ∗ ⌜authUserGetReqSize c < grpcMsgMax⌝) ∗ iprop(True)
    iintro H
    imod authUserGetReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · isplitr
      · iexact Hr
      · ipureintro; exact h.2.2.2
    · itrivial

/-- **`pbAuthUserListRequest` is protobuf's codec at the generated instance.** -/
theorem pbAuthUserListRequest_codecAt :
    (pbAuthUserListRequest (GF := GF)).CodecAtE authUserListReqEncM pbAuthUserListReqC pbAuthUserListReqO (fun c => c) := by
  show (pbAuthUserListRequest (GF := GF)).CodecAtE (wireEncRel (fun c : AuthUserListReqC => c)
    (fun c => ufWire authUserListReqSchema c.uf ∧ c.uf = [] ∧ authUserListReqSize c < grpcMsgMax)
    (pbEncC (pbAuthUserListReqC (GF := GF)))) pbAuthUserListReqC pbAuthUserListReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨trivial, (pbAuthUserListReqC_ufValid c).2 h.1⟩
  · intro l (m : AuthUserListReqC)
    show iprop(authUserListReqOwnC l m ∗ ⌜m.uf = [] ∧ authUserListReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : AuthUserListReqC, authUserListReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ authUserListReqSize c ≤ authUserListReqSize m⌝ ∗
      (authUserListReqOwnC l c -∗ (authUserListReqOwnC l m ∗ ⌜m.uf = [] ∧ authUserListReqSize m < grpcMsgMax⌝)))
    iintro ⟨Hc, %Hv⟩
    iexists m
    isplitl [Hc]
    · iexact Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨by rw [Hv.1]; exact ufWire_nil _, Hv.1, Hv.2⟩, Nat.le_refl _⟩
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact Hv
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthUserListRequest)) ⊢ authUserListReqAny l
    unfold authUserListReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : AuthUserListReqC) h
    show authUserListReqOwnC (GF := GF) l c ⊢ |={⊤}=> (authUserListReqRoC l c ∗ ⌜authUserListReqSize c < grpcMsgMax⌝) ∗ iprop(True)
    iintro H
    imod authUserListReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · isplitr
      · iexact Hr
      · ipureintro; exact h.2.2
    · itrivial

/-- **`pbAuthRoleGetRequest` is protobuf's codec at the generated instance.** -/
theorem pbAuthRoleGetRequest_codecAt :
    (pbAuthRoleGetRequest (GF := GF)).CodecAtE authRoleGetReqEncM pbAuthRoleGetReqC pbAuthRoleGetReqO (fun c => c) := by
  show (pbAuthRoleGetRequest (GF := GF)).CodecAtE (wireEncRel (fun c : AuthRoleGetReqC => c)
    (fun c => models_lab.pbcodec.utf8Valid c.role = true ∧ ufWire authRoleGetReqSchema c.uf ∧ c.uf = [] ∧ authRoleGetReqSize c < grpcMsgMax)
    (pbEncC (pbAuthRoleGetReqC (GF := GF)))) pbAuthRoleGetReqC pbAuthRoleGetReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨h.1, (pbAuthRoleGetReqC_ufValid c).2 h.2.1⟩
  · intro l (m : AuthRoleGetReqC)
    show iprop(authRoleGetReqOwnC l m ∗ ⌜m.uf = [] ∧ authRoleGetReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : AuthRoleGetReqC, authRoleGetReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ authRoleGetReqSize c ≤ authRoleGetReqSize m⌝ ∗
      (authRoleGetReqOwnC l c -∗ (authRoleGetReqOwnC l m ∗ ⌜m.uf = [] ∧ authRoleGetReqSize m < grpcMsgMax⌝)))
    iintro ⟨Hc, %Hv⟩
    iexists m
    isplitl [Hc]
    · iexact Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨hm, by rw [Hv.1]; exact ufWire_nil _, Hv.1, Hv.2⟩, Nat.le_refl _⟩
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact Hv
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthRoleGetRequest)) ⊢ authRoleGetReqAny l
    unfold authRoleGetReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : AuthRoleGetReqC) h
    show authRoleGetReqOwnC (GF := GF) l c ⊢ |={⊤}=> (authRoleGetReqRoC l c ∗ ⌜authRoleGetReqSize c < grpcMsgMax⌝) ∗ iprop(True)
    iintro H
    imod authRoleGetReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · isplitr
      · iexact Hr
      · ipureintro; exact h.2.2.2
    · itrivial

/-- **`pbAuthRoleListRequest` is protobuf's codec at the generated instance.** -/
theorem pbAuthRoleListRequest_codecAt :
    (pbAuthRoleListRequest (GF := GF)).CodecAtE authRoleListReqEncM pbAuthRoleListReqC pbAuthRoleListReqO (fun c => c) := by
  show (pbAuthRoleListRequest (GF := GF)).CodecAtE (wireEncRel (fun c : AuthRoleListReqC => c)
    (fun c => ufWire authRoleListReqSchema c.uf ∧ c.uf = [] ∧ authRoleListReqSize c < grpcMsgMax)
    (pbEncC (pbAuthRoleListReqC (GF := GF)))) pbAuthRoleListReqC pbAuthRoleListReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨trivial, (pbAuthRoleListReqC_ufValid c).2 h.1⟩
  · intro l (m : AuthRoleListReqC)
    show iprop(authRoleListReqOwnC l m ∗ ⌜m.uf = [] ∧ authRoleListReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : AuthRoleListReqC, authRoleListReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ authRoleListReqSize c ≤ authRoleListReqSize m⌝ ∗
      (authRoleListReqOwnC l c -∗ (authRoleListReqOwnC l m ∗ ⌜m.uf = [] ∧ authRoleListReqSize m < grpcMsgMax⌝)))
    iintro ⟨Hc, %Hv⟩
    iexists m
    isplitl [Hc]
    · iexact Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨by rw [Hv.1]; exact ufWire_nil _, Hv.1, Hv.2⟩, Nat.le_refl _⟩
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact Hv
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthRoleListRequest)) ⊢ authRoleListReqAny l
    unfold authRoleListReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : AuthRoleListReqC) h
    show authRoleListReqOwnC (GF := GF) l c ⊢ |={⊤}=> (authRoleListReqRoC l c ∗ ⌜authRoleListReqSize c < grpcMsgMax⌝) ∗ iprop(True)
    iintro H
    imod authRoleListReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · isplitr
      · iexact Hr
      · ipureintro; exact h.2.2
    · itrivial

/-- **`pbAuthStatusRequest` is protobuf's codec at the generated instance.** -/
theorem pbAuthStatusRequest_codecAt :
    (pbAuthStatusRequest (GF := GF)).CodecAtE authStatusReqEncM pbAuthStatusReqC pbAuthStatusReqO (fun c => c) := by
  show (pbAuthStatusRequest (GF := GF)).CodecAtE (wireEncRel (fun c : AuthStatusReqC => c)
    (fun c => ufWire authStatusReqSchema c.uf ∧ c.uf = [] ∧ authStatusReqSize c < grpcMsgMax)
    (pbEncC (pbAuthStatusReqC (GF := GF)))) pbAuthStatusReqC pbAuthStatusReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨trivial, (pbAuthStatusReqC_ufValid c).2 h.1⟩
  · intro l (m : AuthStatusReqC)
    show iprop(authStatusReqOwnC l m ∗ ⌜m.uf = [] ∧ authStatusReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : AuthStatusReqC, authStatusReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ authStatusReqSize c ≤ authStatusReqSize m⌝ ∗
      (authStatusReqOwnC l c -∗ (authStatusReqOwnC l m ∗ ⌜m.uf = [] ∧ authStatusReqSize m < grpcMsgMax⌝)))
    iintro ⟨Hc, %Hv⟩
    iexists m
    isplitl [Hc]
    · iexact Hc
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨by rw [Hv.1]; exact ufWire_nil _, Hv.1, Hv.2⟩, Nat.le_refl _⟩
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact Hv
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthStatusRequest)) ⊢ authStatusReqAny l
    unfold authStatusReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : AuthStatusReqC) h
    show authStatusReqOwnC (GF := GF) l c ⊢ |={⊤}=> (authStatusReqRoC l c ∗ ⌜authStatusReqSize c < grpcMsgMax⌝) ∗ iprop(True)
    iintro H
    imod authStatusReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · isplitr
      · iexact Hr
      · ipureintro; exact h.2.2
    · itrivial

end defs

end EtcdGrove
end Perennial

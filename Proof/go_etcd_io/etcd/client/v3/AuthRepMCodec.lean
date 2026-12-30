/-
**Auth's admin and query replies are protobuf's codec** (K-a2, 2026-12-28): the bridges (`CodecAtE`) of the eleven models
whose value is the reply's wire content (`InvAuthAdmin.lean`, `InvAuthQuery.lean`): sent frozen, decoded into fresh memory,
of which the client reads what the model's `recv` says.
-/
module

public import Proof.google_golang_org.grpc.CodecFrozen
public import Proof.go_etcd_io.etcd.client.v3.InvAuthAdmin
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

open Iris.ProofMode in
/-- **`pbAuthDisableResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthDisableResponse_codecAt :
    (pbAuthDisableResponse (GF := GF)).CodecAtE authDisableRepEncM pbAuthDisableRespC pbAuthDisableRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthDisableResponse (GF := GF)) (I := pbAuthDisableRespC) (O := pbAuthDisableRespO) (toM := fun c => c)
    (fun _ => True) (fun c : AuthDisableRespC => authDisableRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthDisableRespC_ufValid c).2 h, trivial⟩, fun h => (pbAuthDisableRespC_ufValid c).1 h.2.1⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : AuthDisableRespC)
    show authDisableRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : AuthDisableRespC, authDisableRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthDisableResponse)) ⊢ authDisableRespAny l
    unfold authDisableRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthDisableRespC) _ _
    show authDisableRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(⌜l ≠ null⌝) ∗ iprop(True)
    unfold authDisableRespOwnC authDisableRespOwnP
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨-, %Hl0⟩
    imodintro
    isplitl
    · ipureintro; exact Hl0
    · itrivial

open Iris.ProofMode in
/-- **`pbAuthUserDeleteResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthUserDeleteResponse_codecAt :
    (pbAuthUserDeleteResponse (GF := GF)).CodecAtE authUserDeleteRepEncM pbAuthUserDeleteRespC pbAuthUserDeleteRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthUserDeleteResponse (GF := GF)) (I := pbAuthUserDeleteRespC) (O := pbAuthUserDeleteRespO) (toM := fun c => c)
    (fun _ => True) (fun c : AuthUserDeleteRespC => authUserDeleteRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthUserDeleteRespC_ufValid c).2 h, trivial⟩, fun h => (pbAuthUserDeleteRespC_ufValid c).1 h.2.1⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : AuthUserDeleteRespC)
    show authUserDeleteRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : AuthUserDeleteRespC, authUserDeleteRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthUserDeleteResponse)) ⊢ authUserDeleteRespAny l
    unfold authUserDeleteRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthUserDeleteRespC) _ _
    show authUserDeleteRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(⌜l ≠ null⌝) ∗ iprop(True)
    unfold authUserDeleteRespOwnC authUserDeleteRespOwnP
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨-, %Hl0⟩
    imodintro
    isplitl
    · ipureintro; exact Hl0
    · itrivial

open Iris.ProofMode in
/-- **`pbAuthUserChangePasswordResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthUserChangePasswordResponse_codecAt :
    (pbAuthUserChangePasswordResponse (GF := GF)).CodecAtE authUserChangePasswordRepEncM pbAuthUserChangePasswordRespC pbAuthUserChangePasswordRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthUserChangePasswordResponse (GF := GF)) (I := pbAuthUserChangePasswordRespC) (O := pbAuthUserChangePasswordRespO) (toM := fun c => c)
    (fun _ => True) (fun c : AuthUserChangePasswordRespC => authUserChangePasswordRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthUserChangePasswordRespC_ufValid c).2 h, trivial⟩, fun h => (pbAuthUserChangePasswordRespC_ufValid c).1 h.2.1⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : AuthUserChangePasswordRespC)
    show authUserChangePasswordRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : AuthUserChangePasswordRespC, authUserChangePasswordRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthUserChangePasswordResponse)) ⊢ authUserChangePasswordRespAny l
    unfold authUserChangePasswordRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthUserChangePasswordRespC) _ _
    show authUserChangePasswordRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(⌜l ≠ null⌝) ∗ iprop(True)
    unfold authUserChangePasswordRespOwnC authUserChangePasswordRespOwnP
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨-, %Hl0⟩
    imodintro
    isplitl
    · ipureintro; exact Hl0
    · itrivial

open Iris.ProofMode in
/-- **`pbAuthUserRevokeRoleResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthUserRevokeRoleResponse_codecAt :
    (pbAuthUserRevokeRoleResponse (GF := GF)).CodecAtE authUserRevokeRoleRepEncM pbAuthUserRevokeRoleRespC pbAuthUserRevokeRoleRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthUserRevokeRoleResponse (GF := GF)) (I := pbAuthUserRevokeRoleRespC) (O := pbAuthUserRevokeRoleRespO) (toM := fun c => c)
    (fun _ => True) (fun c : AuthUserRevokeRoleRespC => authUserRevokeRoleRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthUserRevokeRoleRespC_ufValid c).2 h, trivial⟩, fun h => (pbAuthUserRevokeRoleRespC_ufValid c).1 h.2.1⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : AuthUserRevokeRoleRespC)
    show authUserRevokeRoleRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : AuthUserRevokeRoleRespC, authUserRevokeRoleRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthUserRevokeRoleResponse)) ⊢ authUserRevokeRoleRespAny l
    unfold authUserRevokeRoleRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthUserRevokeRoleRespC) _ _
    show authUserRevokeRoleRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(⌜l ≠ null⌝) ∗ iprop(True)
    unfold authUserRevokeRoleRespOwnC authUserRevokeRoleRespOwnP
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨-, %Hl0⟩
    imodintro
    isplitl
    · ipureintro; exact Hl0
    · itrivial

open Iris.ProofMode in
/-- **`pbAuthRoleRevokePermissionResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthRoleRevokePermissionResponse_codecAt :
    (pbAuthRoleRevokePermissionResponse (GF := GF)).CodecAtE authRoleRevokePermissionRepEncM pbAuthRoleRevokePermissionRespC pbAuthRoleRevokePermissionRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthRoleRevokePermissionResponse (GF := GF)) (I := pbAuthRoleRevokePermissionRespC) (O := pbAuthRoleRevokePermissionRespO) (toM := fun c => c)
    (fun _ => True) (fun c : AuthRoleRevokePermissionRespC => authRoleRevokePermissionRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthRoleRevokePermissionRespC_ufValid c).2 h, trivial⟩, fun h => (pbAuthRoleRevokePermissionRespC_ufValid c).1 h.2.1⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : AuthRoleRevokePermissionRespC)
    show authRoleRevokePermissionRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : AuthRoleRevokePermissionRespC, authRoleRevokePermissionRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionResponse)) ⊢ authRoleRevokePermissionRespAny l
    unfold authRoleRevokePermissionRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthRoleRevokePermissionRespC) _ _
    show authRoleRevokePermissionRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(⌜l ≠ null⌝) ∗ iprop(True)
    unfold authRoleRevokePermissionRespOwnC authRoleRevokePermissionRespOwnP
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨-, %Hl0⟩
    imodintro
    isplitl
    · ipureintro; exact Hl0
    · itrivial

open Iris.ProofMode in
/-- **`pbAuthRoleDeleteResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthRoleDeleteResponse_codecAt :
    (pbAuthRoleDeleteResponse (GF := GF)).CodecAtE authRoleDeleteRepEncM pbAuthRoleDeleteRespC pbAuthRoleDeleteRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthRoleDeleteResponse (GF := GF)) (I := pbAuthRoleDeleteRespC) (O := pbAuthRoleDeleteRespO) (toM := fun c => c)
    (fun _ => True) (fun c : AuthRoleDeleteRespC => authRoleDeleteRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthRoleDeleteRespC_ufValid c).2 h, trivial⟩, fun h => (pbAuthRoleDeleteRespC_ufValid c).1 h.2.1⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : AuthRoleDeleteRespC)
    show authRoleDeleteRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : AuthRoleDeleteRespC, authRoleDeleteRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthRoleDeleteResponse)) ⊢ authRoleDeleteRespAny l
    unfold authRoleDeleteRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthRoleDeleteRespC) _ _
    show authRoleDeleteRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(⌜l ≠ null⌝) ∗ iprop(True)
    unfold authRoleDeleteRespOwnC authRoleDeleteRespOwnP
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨-, %Hl0⟩
    imodintro
    isplitl
    · ipureintro; exact Hl0
    · itrivial

open Iris.ProofMode in
/-- **`pbAuthUserGetResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthUserGetResponse_codecAt :
    (pbAuthUserGetResponse (GF := GF)).CodecAtE authUserGetRepEncM pbAuthUserGetRespC pbAuthUserGetRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthUserGetResponse (GF := GF)) (I := pbAuthUserGetRespC) (O := pbAuthUserGetRespO) (toM := fun c => c)
    (fun _ => True) (fun c : AuthUserGetRespC => (∀ s ∈ c.roles, models_lab.pbcodec.utf8Valid s = true) ∧ authUserGetRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨h.1, (pbAuthUserGetRespC_ufValid c).2 h.2, trivial⟩, fun h => ⟨h.1, (pbAuthUserGetRespC_ufValid c).1 h.2.1⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : AuthUserGetRespC)
    show authUserGetRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : AuthUserGetRespC, authUserGetRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthUserGetResponse)) ⊢ authUserGetRespAny l
    unfold authUserGetRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthUserGetRespC) _ _
    show authUserGetRespOwnC (GF := GF) l c ⊢ |={⊤}=> authUserGetRespRd l c ∗ iprop(True)
    unfold authUserGetRespOwnC authUserGetRespOwnP authUserGetRespRd
    iintro ⟨%sc, %ph, %rs, %v, Hl, %Hv, -, ⟨%d, Hs⟩, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, ph', rs', us, sc'⟩
    simp only at Hv
    obtain ⟨-, h2, -, -⟩ := Hv
    subst h2
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Roles with #F1
    imod ownSlice_persist _ _ _ $$ Hs with #Hs
    imodintro
    isplitl
    · isplitr
      · ipureintro; exact Hl0
      iexists rs'
      iframe F1 Hs
    · itrivial

open Iris.ProofMode in
/-- **`pbAuthUserListResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthUserListResponse_codecAt :
    (pbAuthUserListResponse (GF := GF)).CodecAtE authUserListRepEncM pbAuthUserListRespC pbAuthUserListRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthUserListResponse (GF := GF)) (I := pbAuthUserListRespC) (O := pbAuthUserListRespO) (toM := fun c => c)
    (fun _ => True) (fun c : AuthUserListRespC => (∀ s ∈ c.users, models_lab.pbcodec.utf8Valid s = true) ∧ authUserListRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨h.1, (pbAuthUserListRespC_ufValid c).2 h.2, trivial⟩, fun h => ⟨h.1, (pbAuthUserListRespC_ufValid c).1 h.2.1⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : AuthUserListRespC)
    show authUserListRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : AuthUserListRespC, authUserListRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthUserListResponse)) ⊢ authUserListRespAny l
    unfold authUserListRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthUserListRespC) _ _
    show authUserListRespOwnC (GF := GF) l c ⊢ |={⊤}=> authUserListRespRd l c ∗ iprop(True)
    unfold authUserListRespOwnC authUserListRespOwnP authUserListRespRd
    iintro ⟨%sc, %ph, %rs, %v, Hl, %Hv, -, ⟨%d, Hs⟩, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, ph', rs', us, sc'⟩
    simp only at Hv
    obtain ⟨-, h2, -, -⟩ := Hv
    subst h2
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Users with #F1
    imod ownSlice_persist _ _ _ $$ Hs with #Hs
    imodintro
    isplitl
    · isplitr
      · ipureintro; exact Hl0
      iexists rs'
      iframe F1 Hs
    · itrivial

open Iris.ProofMode in
theorem authRoleGetElem (p : Loc) (k : PermC) : permRoC (GF := GF) p k ⊢ authRolePermRd p k := by
      unfold permRoC permCells permFields authRolePermRd
      iintro ⟨-, ⟨%ks, %es, ⟨#H1, #H2, #H3⟩, #H4, #H5⟩, -⟩
      iexists ks, es
      iframe H1 H2 H3 H4 H5

open Iris.ProofMode in
/-- **`pbAuthRoleGetResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthRoleGetResponse_codecAt :
    (pbAuthRoleGetResponse (GF := GF)).CodecAtE authRoleGetRepEncM pbAuthRoleGetRespC pbAuthRoleGetRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthRoleGetResponse (GF := GF)) (I := pbAuthRoleGetRespC) (O := pbAuthRoleGetRespO) (toM := fun c => c)
    (fun _ => True) (fun c : AuthRoleGetRespC => authRoleGetRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthRoleGetRespC_ufValid c).2 h, trivial⟩, fun h => (pbAuthRoleGetRespC_ufValid c).1 h.2.1⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : AuthRoleGetRespC)
    show authRoleGetRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : AuthRoleGetRespC, authRoleGetRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthRoleGetResponse)) ⊢ authRoleGetRespAny l
    unfold authRoleGetRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthRoleGetRespC) _ _
    show authRoleGetRespOwnC (GF := GF) l c ⊢ |={⊤}=> authRoleGetRespRd l c ∗ iprop(True)
    unfold authRoleGetRespOwnC authRoleGetRespOwnP authRoleGetRespRd
    iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, %Hv, -, ⟨%ds, Hs⟩, #Hks, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, ph', ss', us, sc'⟩
    simp only at Hv
    obtain ⟨-, h2, -, -⟩ := Hv
    subst h2
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Perm with #F1
    imod ownSlice_persist _ _ _ $$ Hs with #Hs
    imodintro
    isplitl
    · isplitr
      · ipureintro; exact Hl0
      iexists ss', ps
      iframe F1 Hs
      iapply (BigSepL2.bigSepL2_flip).1
      iapply (BigSepL2.bigSepL2_mono (fun {_ p k} _ _ => authRoleGetElem p k)) $$ Hks
    · itrivial

open Iris.ProofMode in
/-- **`pbAuthRoleListResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthRoleListResponse_codecAt :
    (pbAuthRoleListResponse (GF := GF)).CodecAtE authRoleListRepEncM pbAuthRoleListRespC pbAuthRoleListRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthRoleListResponse (GF := GF)) (I := pbAuthRoleListRespC) (O := pbAuthRoleListRespO) (toM := fun c => c)
    (fun _ => True) (fun c : AuthRoleListRespC => (∀ s ∈ c.roles, models_lab.pbcodec.utf8Valid s = true) ∧ authRoleListRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨h.1, (pbAuthRoleListRespC_ufValid c).2 h.2, trivial⟩, fun h => ⟨h.1, (pbAuthRoleListRespC_ufValid c).1 h.2.1⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : AuthRoleListRespC)
    show authRoleListRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : AuthRoleListRespC, authRoleListRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthRoleListResponse)) ⊢ authRoleListRespAny l
    unfold authRoleListRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthRoleListRespC) _ _
    show authRoleListRespOwnC (GF := GF) l c ⊢ |={⊤}=> authRoleListRespRd l c ∗ iprop(True)
    unfold authRoleListRespOwnC authRoleListRespOwnP authRoleListRespRd
    iintro ⟨%sc, %ph, %rs, %v, Hl, %Hv, -, ⟨%d, Hs⟩, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, ph', rs', us, sc'⟩
    simp only at Hv
    obtain ⟨-, h2, -, -⟩ := Hv
    subst h2
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Roles with #F1
    imod ownSlice_persist _ _ _ $$ Hs with #Hs
    imodintro
    isplitl
    · isplitr
      · ipureintro; exact Hl0
      iexists rs'
      iframe F1 Hs
    · itrivial

open Iris.ProofMode in
/-- **`pbAuthStatusResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthStatusResponse_codecAt :
    (pbAuthStatusResponse (GF := GF)).CodecAtE authStatusRepEncM pbAuthStatusRespC pbAuthStatusRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthStatusResponse (GF := GF)) (I := pbAuthStatusRespC) (O := pbAuthStatusRespO) (toM := fun c => c)
    (fun _ => True) (fun c : AuthStatusRespC => authStatusRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthStatusRespC_ufValid c).2 h, trivial⟩, fun h => (pbAuthStatusRespC_ufValid c).1 h.2.1⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : AuthStatusRespC)
    show authStatusRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : AuthStatusRespC, authStatusRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthStatusResponse)) ⊢ authStatusRespAny l
    unfold authStatusRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthStatusRespC) _ _
    show authStatusRespOwnC (GF := GF) l c ⊢ |={⊤}=> authStatusRespRd l c ∗ iprop(True)
    unfold authStatusRespOwnC authStatusRespOwnP authStatusRespRd
    iintro ⟨%sc, %ph, %v, Hl, %Hv, -, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, ph', x, y, us, sc'⟩
    simp only at Hv
    obtain ⟨-, h1, h2, -, -⟩ := Hv
    subst h1 h2
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Enabled with #F1
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthRevision with #F2
    imodintro
    isplitl
    · isplitr
      · ipureintro; exact Hl0
      iframe F1 F2
    · itrivial

end defs

end EtcdGrove
end Perennial

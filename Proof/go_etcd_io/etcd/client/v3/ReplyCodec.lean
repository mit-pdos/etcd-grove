/-
**The replies of `SetUp`'s Auth calls, of `Authenticate`, `Compact` and the Lease calls are protobuf's codec** (K-a2,
2026-12-28): the bridges (`CodecAtE`) of the registered models themselves (`InvAuthConn.lean`, `AuthenticateMsg.lean`,
`InvKVConn.lean`, `InvLease.lean`, `InvLeaseRead.lean`): sent frozen, decoded into fresh memory.
-/
module

public import Proof.google_golang_org.grpc.CodecFrozen
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze
public import Proof.go_etcd_io.etcd.client.v3.KVRespCodec
public import Proof.go_etcd_io.etcd.client.v3.LeaseRespCodec
public import Proof.go_etcd_io.etcd.client.v3.LeaseLeasesRespCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthRespCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthenticateMsg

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
/-- **`pbAuthUserAddResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthUserAddResponse_codecAt :
    (pbAuthUserAddResponse (GF := GF)).CodecAtE authUserAddRepEncM pbAuthUserAddRespC pbAuthUserAddRespO (fun _ => ()) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthUserAddResponse (GF := GF)) (I := pbAuthUserAddRespC) (O := pbAuthUserAddRespO) (toM := (fun _ => ()))
    (fun c : AuthUserAddRespC => c.uf = []) (fun c : AuthUserAddRespC => authUserAddRespUfValid c ∧ c.uf = []) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthUserAddRespC_ufValid c).2 h.1, h.2⟩, fun h => ⟨(pbAuthUserAddRespC_ufValid c).1 h.2.1, h.2.2⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l m
    show iprop(∃ c : AuthUserAddRespC, authUserAddRespRoC (GF := GF) l c ∗ ⌜c.uf = []⌝) ⊣⊢ iprop(∃ c : AuthUserAddRespC, authUserAddRespRoC l c ∗ ⌜() = m ∧ c.uf = []⌝)
    constructor
    · iintro ⟨%c, H, %Hm⟩
      iexists c
      iframe H
      ipureintro; exact ⟨rfl, Hm⟩
    · iintro ⟨%c, H, %Hm⟩
      iexists c
      iframe H
      ipureintro; exact Hm.2
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthUserAddResponse)) ⊢ authUserAddRespAny l
    unfold authUserAddRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthUserAddRespC) hu hs
    show authUserAddRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(True) ∗ iprop(True)
    iintro -
    imodintro
    isplitl <;> itrivial

open Iris.ProofMode in
/-- **`pbAuthUserGrantRoleResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthUserGrantRoleResponse_codecAt :
    (pbAuthUserGrantRoleResponse (GF := GF)).CodecAtE authUserGrantRoleRepEncM pbAuthUserGrantRoleRespC pbAuthUserGrantRoleRespO (fun _ => ()) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthUserGrantRoleResponse (GF := GF)) (I := pbAuthUserGrantRoleRespC) (O := pbAuthUserGrantRoleRespO) (toM := (fun _ => ()))
    (fun c : AuthUserGrantRoleRespC => c.uf = []) (fun c : AuthUserGrantRoleRespC => authUserGrantRoleRespUfValid c ∧ c.uf = []) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthUserGrantRoleRespC_ufValid c).2 h.1, h.2⟩, fun h => ⟨(pbAuthUserGrantRoleRespC_ufValid c).1 h.2.1, h.2.2⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l m
    show iprop(∃ c : AuthUserGrantRoleRespC, authUserGrantRoleRespRoC (GF := GF) l c ∗ ⌜c.uf = []⌝) ⊣⊢ iprop(∃ c : AuthUserGrantRoleRespC, authUserGrantRoleRespRoC l c ∗ ⌜() = m ∧ c.uf = []⌝)
    constructor
    · iintro ⟨%c, H, %Hm⟩
      iexists c
      iframe H
      ipureintro; exact ⟨rfl, Hm⟩
    · iintro ⟨%c, H, %Hm⟩
      iexists c
      iframe H
      ipureintro; exact Hm.2
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthUserGrantRoleResponse)) ⊢ authUserGrantRoleRespAny l
    unfold authUserGrantRoleRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthUserGrantRoleRespC) hu hs
    show authUserGrantRoleRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(True) ∗ iprop(True)
    iintro -
    imodintro
    isplitl <;> itrivial

open Iris.ProofMode in
/-- **`pbAuthRoleAddResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthRoleAddResponse_codecAt :
    (pbAuthRoleAddResponse (GF := GF)).CodecAtE authRoleAddRepEncM pbAuthRoleAddRespC pbAuthRoleAddRespO (fun _ => ()) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthRoleAddResponse (GF := GF)) (I := pbAuthRoleAddRespC) (O := pbAuthRoleAddRespO) (toM := (fun _ => ()))
    (fun c : AuthRoleAddRespC => c.uf = []) (fun c : AuthRoleAddRespC => authRoleAddRespUfValid c ∧ c.uf = []) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthRoleAddRespC_ufValid c).2 h.1, h.2⟩, fun h => ⟨(pbAuthRoleAddRespC_ufValid c).1 h.2.1, h.2.2⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l m
    show iprop(∃ c : AuthRoleAddRespC, authRoleAddRespRoC (GF := GF) l c ∗ ⌜c.uf = []⌝) ⊣⊢ iprop(∃ c : AuthRoleAddRespC, authRoleAddRespRoC l c ∗ ⌜() = m ∧ c.uf = []⌝)
    constructor
    · iintro ⟨%c, H, %Hm⟩
      iexists c
      iframe H
      ipureintro; exact ⟨rfl, Hm⟩
    · iintro ⟨%c, H, %Hm⟩
      iexists c
      iframe H
      ipureintro; exact Hm.2
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthRoleAddResponse)) ⊢ authRoleAddRespAny l
    unfold authRoleAddRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthRoleAddRespC) hu hs
    show authRoleAddRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(True) ∗ iprop(True)
    iintro -
    imodintro
    isplitl <;> itrivial

open Iris.ProofMode in
/-- **`pbAuthRoleGrantPermissionResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthRoleGrantPermissionResponse_codecAt :
    (pbAuthRoleGrantPermissionResponse (GF := GF)).CodecAtE authRoleGrantPermissionRepEncM pbAuthRoleGrantPermissionRespC pbAuthRoleGrantPermissionRespO (fun _ => ()) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthRoleGrantPermissionResponse (GF := GF)) (I := pbAuthRoleGrantPermissionRespC) (O := pbAuthRoleGrantPermissionRespO) (toM := (fun _ => ()))
    (fun c : AuthRoleGrantPermissionRespC => c.uf = []) (fun c : AuthRoleGrantPermissionRespC => authRoleGrantPermissionRespUfValid c ∧ c.uf = []) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthRoleGrantPermissionRespC_ufValid c).2 h.1, h.2⟩, fun h => ⟨(pbAuthRoleGrantPermissionRespC_ufValid c).1 h.2.1, h.2.2⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l m
    show iprop(∃ c : AuthRoleGrantPermissionRespC, authRoleGrantPermissionRespRoC (GF := GF) l c ∗ ⌜c.uf = []⌝) ⊣⊢ iprop(∃ c : AuthRoleGrantPermissionRespC, authRoleGrantPermissionRespRoC l c ∗ ⌜() = m ∧ c.uf = []⌝)
    constructor
    · iintro ⟨%c, H, %Hm⟩
      iexists c
      iframe H
      ipureintro; exact ⟨rfl, Hm⟩
    · iintro ⟨%c, H, %Hm⟩
      iexists c
      iframe H
      ipureintro; exact Hm.2
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionResponse)) ⊢ authRoleGrantPermissionRespAny l
    unfold authRoleGrantPermissionRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthRoleGrantPermissionRespC) hu hs
    show authRoleGrantPermissionRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(True) ∗ iprop(True)
    iintro -
    imodintro
    isplitl <;> itrivial

open Iris.ProofMode in
/-- **`pbAuthEnableResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthEnableResponse_codecAt :
    (pbAuthEnableResponse (GF := GF)).CodecAtE authEnableRepEncM pbAuthEnableRespC pbAuthEnableRespO (fun _ => ()) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthEnableResponse (GF := GF)) (I := pbAuthEnableRespC) (O := pbAuthEnableRespO) (toM := (fun _ => ()))
    (fun c : AuthEnableRespC => c.uf = []) (fun c : AuthEnableRespC => authEnableRespUfValid c ∧ c.uf = []) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAuthEnableRespC_ufValid c).2 h.1, h.2⟩, fun h => ⟨(pbAuthEnableRespC_ufValid c).1 h.2.1, h.2.2⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l m
    show iprop(∃ c : AuthEnableRespC, authEnableRespRoC (GF := GF) l c ∗ ⌜c.uf = []⌝) ⊣⊢ iprop(∃ c : AuthEnableRespC, authEnableRespRoC l c ∗ ⌜() = m ∧ c.uf = []⌝)
    constructor
    · iintro ⟨%c, H, %Hm⟩
      iexists c
      iframe H
      ipureintro; exact ⟨rfl, Hm⟩
    · iintro ⟨%c, H, %Hm⟩
      iexists c
      iframe H
      ipureintro; exact Hm.2
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthEnableResponse)) ⊢ authEnableRespAny l
    unfold authEnableRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthEnableRespC) hu hs
    show authEnableRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(True) ∗ iprop(True)
    iintro -
    imodintro
    isplitl <;> itrivial

open Iris.ProofMode in
/-- **`pbAuthenticateResponse` is protobuf's codec at the generated instance.** -/
theorem pbAuthenticateResponse_codecAt :
    (pbAuthenticateResponse (GF := GF)).CodecAtE authenticateRepEnc pbAuthenticateRespC pbAuthenticateRespO (fun c => c.token) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAuthenticateResponse (GF := GF)) (I := pbAuthenticateRespC) (O := pbAuthenticateRespO) (toM := (fun c => c.token))
    (fun c : AuthenticateRespC => c.uf = []) (fun c : AuthenticateRespC => models_lab.pbcodec.utf8Valid c.token = true ∧ authenticateRespUfValid c ∧ c.uf = []) rfl
    (fun c => ⟨fun h => ⟨(pbAuthenticateRespC_marshals c).2 h.1, (pbAuthenticateRespC_ufValid c).2 h.2.1, h.2.2⟩,
      fun h => ⟨(pbAuthenticateRespC_marshals c).1 h.1, (pbAuthenticateRespC_ufValid c).1 h.2.1, h.2.2⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l m
    exact .rfl
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AuthenticateResponse)) ⊢ authenticateRespAny l
    unfold authenticateRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AuthenticateRespC) hu hs
    show authenticateRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(⌜l ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthenticateResponse go!"Token" l ↦□ c.token) ∗ iprop(True)
    have hf : authenticateRespOwnC (GF := GF) l c ⊢ |={⊤}=> authenticateRespRoC l c := authenticateRespOwnC_freeze l c ⊤
    iintro H
    imod hf $$ H with #Hr
    imodintro
    isplitl
    · iunfold authenticateRespRoC at Hr
      iunfold authenticateRespSubs at Hr
      icases Hr with ⟨%Hnn, ⟨%ph, -, #HT, -⟩, -, -⟩
      isplitr
      · ipureintro; exact Hnn
      · iexact HT
    · itrivial

open Iris.ProofMode in
/-- **`pbCompactionResponse` is protobuf's codec at the generated instance.** -/
theorem pbCompactionResponse_codecAt :
    (pbCompactionResponse (GF := GF)).CodecAtE compactRespRepEnc pbCompactRespC pbCompactRespO compactRespToM := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbCompactionResponse (GF := GF)) (I := pbCompactRespC) (O := pbCompactRespO) (toM := compactRespToM)
    (fun c : CompactRespC => c.header.isSome = true) (fun c : CompactRespC => compactRespUfValid c ∧ c.header.isSome = true) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbCompactRespC_ufValid c).2 h.1, h.2⟩, fun h => ⟨(pbCompactRespC_ufValid c).1 h.2.1, h.2.2⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l m
    exact .rfl
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.CompactionResponse)) ⊢ compactRespAny l
    unfold compactRespAny
    iintro H; iexists _; iexact H
  · intro l (c : CompactRespC) hu hs
    show compactRespOwnC (GF := GF) l c ⊢ |={⊤}=> compactRespSend l (compactRespToM c) ∗ iprop(True)
    have hf : compactRespOwnC (GF := GF) l c ⊢ |={⊤}=> compactRespRoC l c := compactRespOwnC_freeze l c ⊤
    iintro H
    imod hf $$ H with #Hr
    imodintro
    isplitl
    · unfold compactRespSend
      iexists c
      isplitr
      · iexact Hr
      · ipureintro; exact ⟨rfl, hs⟩
    · itrivial

open Iris.ProofMode in
/-- **`pbLeaseGrantResponse` is protobuf's codec at the generated instance.** -/
theorem pbLeaseGrantResponse_codecAt :
    (pbLeaseGrantResponse (GF := GF)).CodecAtE leaseGrantRespRepEnc pbLeaseGrantRespC pbLeaseGrantRespO leaseGrantRespToM := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbLeaseGrantResponse (GF := GF)) (I := pbLeaseGrantRespC) (O := pbLeaseGrantRespO) (toM := leaseGrantRespToM)
    (fun c : LeaseGrantRespC => c.header.isSome = true) (fun c : LeaseGrantRespC => models_lab.pbcodec.utf8Valid c.error = true ∧ leaseGrantRespUfValid c ∧ c.header.isSome = true) rfl
    (fun c => ⟨fun h => ⟨(pbLeaseGrantRespC_marshals c).2 h.1, (pbLeaseGrantRespC_ufValid c).2 h.2.1, h.2.2⟩,
      fun h => ⟨(pbLeaseGrantRespC_marshals c).1 h.1, (pbLeaseGrantRespC_ufValid c).1 h.2.1, h.2.2⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l m
    exact .rfl
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.LeaseGrantResponse)) ⊢ leaseGrantRespAny l
    unfold leaseGrantRespAny
    iintro H; iexists _; iexact H
  · intro l (c : LeaseGrantRespC) hu hs
    show leaseGrantRespOwnC (GF := GF) l c ⊢ |={⊤}=> leaseGrantRespMsg l (leaseGrantRespToM c) ∗ iprop(True)
    have hf : leaseGrantRespOwnC (GF := GF) l c ⊢ |={⊤}=> leaseGrantRespRoC l c := leaseGrantRespOwnC_freeze l c ⊤
    iintro H
    imod hf $$ H with #Hr
    imodintro
    isplitl
    · iapply leaseGrantRespMsgU_msg
      unfold leaseGrantRespMsgU
      rw [pbLeaseGrantRespC_roC]
      iexists c
      isplitr
      · iexact Hr
      · ipureintro; exact ⟨rfl, hs⟩
    · itrivial

open Iris.ProofMode in
/-- **`pbLeaseRevokeResponse` is protobuf's codec at the generated instance.** -/
theorem pbLeaseRevokeResponse_codecAt :
    (pbLeaseRevokeResponse (GF := GF)).CodecAtE leaseRevokeRespRepEnc pbLeaseRevokeRespC pbLeaseRevokeRespO leaseRevokeRespToM := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbLeaseRevokeResponse (GF := GF)) (I := pbLeaseRevokeRespC) (O := pbLeaseRevokeRespO) (toM := leaseRevokeRespToM)
    (fun c : LeaseRevokeRespC => c.header.isSome = true) (fun c : LeaseRevokeRespC => leaseRevokeRespUfValid c ∧ c.header.isSome = true) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbLeaseRevokeRespC_ufValid c).2 h.1, h.2⟩, fun h => ⟨(pbLeaseRevokeRespC_ufValid c).1 h.2.1, h.2.2⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l m
    exact .rfl
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.LeaseRevokeResponse)) ⊢ leaseRevokeRespAny l
    unfold leaseRevokeRespAny
    iintro H; iexists _; iexact H
  · intro l (c : LeaseRevokeRespC) hu hs
    show leaseRevokeRespOwnC (GF := GF) l c ⊢ |={⊤}=> leaseRevokeRespMsg l (leaseRevokeRespToM c) ∗ iprop(True)
    have hf : leaseRevokeRespOwnC (GF := GF) l c ⊢ |={⊤}=> leaseRevokeRespRoC l c := leaseRevokeRespOwnC_freeze l c ⊤
    iintro H
    imod hf $$ H with #Hr
    imodintro
    isplitl
    · iapply leaseRevokeRespMsgU_msg
      unfold leaseRevokeRespMsgU
      rw [pbLeaseRevokeRespC_roC]
      iexists c
      isplitr
      · iexact Hr
      · ipureintro; exact ⟨rfl, hs⟩
    · itrivial

open Iris.ProofMode in
/-- **`pbLeaseTimeToLiveResponse` is protobuf's codec at the generated instance.** -/
theorem pbLeaseTimeToLiveResponse_codecAt :
    (pbLeaseTimeToLiveResponse (GF := GF)).CodecAtE leaseTTLRespRepEnc pbLeaseTTLRespC pbLeaseTTLRespO leaseTTLRespToM := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbLeaseTimeToLiveResponse (GF := GF)) (I := pbLeaseTTLRespC) (O := pbLeaseTTLRespO) (toM := leaseTTLRespToM)
    (fun c : LeaseTTLRespC => c.header.isSome = true) (fun c : LeaseTTLRespC => leaseTTLRespUfValid c ∧ c.header.isSome = true) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbLeaseTTLRespC_ufValid c).2 h.1, h.2⟩, fun h => ⟨(pbLeaseTTLRespC_ufValid c).1 h.2.1, h.2.2⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l m
    exact .rfl
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.LeaseTimeToLiveResponse)) ⊢ leaseTTLRespAny l
    unfold leaseTTLRespAny
    iintro H; iexists _; iexact H
  · intro l (c : LeaseTTLRespC) hu hs
    show leaseTTLRespOwnC (GF := GF) l c ⊢ |={⊤}=> leaseTTLRespMsg l (leaseTTLRespToM c) ∗ iprop(True)
    have hf : leaseTTLRespOwnC (GF := GF) l c ⊢ |={⊤}=> leaseTTLRespRoC l c := leaseTTLRespOwnC_freeze l c ⊤
    iintro H
    imod hf $$ H with #Hr
    imodintro
    isplitl
    · iapply leaseTTLRespMsgU_msg
      unfold leaseTTLRespMsgU
      rw [pbLeaseTTLRespC_roC]
      iexists c
      isplitr
      · iexact Hr
      · ipureintro; exact ⟨rfl, hs⟩
    · itrivial

open Iris.ProofMode in
/-- **`pbLeaseLeasesResponse` is protobuf's codec at the generated instance.** -/
theorem pbLeaseLeasesResponse_codecAt :
    (pbLeaseLeasesResponse (GF := GF)).CodecAtE leaseLeasesRespRepEnc pbLeaseLeasesRespC pbLeaseLeasesRespO leaseLeasesRespToM := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbLeaseLeasesResponse (GF := GF)) (I := pbLeaseLeasesRespC) (O := pbLeaseLeasesRespO) (toM := leaseLeasesRespToM)
    (fun c : LeaseLeasesRespC => c.header.isSome = true) (fun c : LeaseLeasesRespC => leaseLeasesRespUfValid c ∧ c.header.isSome = true) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbLeaseLeasesRespC_ufValid c).2 h.1, h.2⟩, fun h => ⟨(pbLeaseLeasesRespC_ufValid c).1 h.2.1, h.2.2⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l m
    exact .rfl
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.LeaseLeasesResponse)) ⊢ leaseLeasesRespAny l
    unfold leaseLeasesRespAny
    iintro H; iexists _; iexact H
  · intro l (c : LeaseLeasesRespC) hu hs
    show leaseLeasesRespOwnC (GF := GF) l c ⊢ |={⊤}=> leaseLeasesRespMsg l (leaseLeasesRespToM c) ∗ iprop(True)
    have hf : leaseLeasesRespOwnC (GF := GF) l c ⊢ |={⊤}=> leaseLeasesRespRoC l c := leaseLeasesRespOwnC_freeze l c ⊤
    iintro H
    imod hf $$ H with #Hr
    imodintro
    isplitl
    · iapply leaseLeasesRespMsgU_msg
      unfold leaseLeasesRespMsgU
      rw [pbLeaseLeasesRespC_roC]
      iexists c
      isplitr
      · iexact Hr
      · ipureintro; exact ⟨rfl, hs⟩
    · itrivial

end defs

end EtcdGrove
end Perennial

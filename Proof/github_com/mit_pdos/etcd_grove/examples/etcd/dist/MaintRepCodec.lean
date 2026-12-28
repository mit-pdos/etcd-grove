/-
**Maintenance's Defragment, HashKV, Alarm, MoveLeader and Status replies are protobuf's codec** (K-a2, 2026-12-28): the bridges
(`CodecAtE`) of the models of `MaintMsg.lean` and `InvStatusMsg.lean`, sent frozen, decoded into fresh memory.
-/
module

public import Proof.google_golang_org.grpc.CodecFrozen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsg
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **`pbDefragmentResponse` is protobuf's codec at the generated instance.** -/
theorem pbDefragmentResponse_codecAt :
    (pbDefragmentResponse (GF := GF)).CodecAtE defragRepEncM pbDefragRespC pbDefragRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbDefragmentResponse (GF := GF)) (I := pbDefragRespC) (O := pbDefragRespO) (toM := fun c => c)
    (fun _ => True) (fun c : DefragRespC => defragRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbDefragRespC_ufValid c).2 h, trivial⟩, fun h => (pbDefragRespC_ufValid c).1 h.2.1⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : DefragRespC)
    show defragRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : DefragRespC, defragRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.DefragmentResponse)) ⊢ defragRespAny l
    unfold defragRespAny
    iintro H; iexists _; iexact H
  · intro l (c : DefragRespC) _ _
    show defragRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(⌜l ≠ null⌝) ∗ iprop(True)
    unfold defragRespOwnC defragRespOwnP
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨-, %Hl0⟩
    imodintro
    isplitl
    · ipureintro; exact Hl0
    · itrivial

open Iris.ProofMode in
/-- **`pbHashKVResponse` is protobuf's codec at the generated instance.** -/
theorem pbHashKVResponse_codecAt :
    (pbHashKVResponse (GF := GF)).CodecAtE hashKVRepEncM pbHashKVRespC pbHashKVRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbHashKVResponse (GF := GF)) (I := pbHashKVRespC) (O := pbHashKVRespO) (toM := fun c => c)
    (fun _ => True) (fun c : HashKVRespC => hashKVRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbHashKVRespC_ufValid c).2 h, trivial⟩, fun h => (pbHashKVRespC_ufValid c).1 h.2.1⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : HashKVRespC)
    show hashKVRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : HashKVRespC, hashKVRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.HashKVResponse)) ⊢ hashKVRespAny l
    unfold hashKVRespAny
    iintro H; iexists _; iexact H
  · intro l (c : HashKVRespC) _ _
    show hashKVRespOwnC (GF := GF) l c ⊢ |={⊤}=> maintHashRecv l c ∗ iprop(True)
    unfold hashKVRespOwnC hashKVRespOwnP maintHashRecv
    iintro ⟨%sc, %ph, %v, Hl, %Hv, -, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, ph', x, y, z, us, sc'⟩
    simp only at Hv
    obtain ⟨-, h1, h2, h3, -, -⟩ := Hv
    subst h1 h2 h3
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hash with #F1
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CompactRevision with #F2
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HashRevision with #F3
    imodintro
    isplitl
    · isplitr
      · ipureintro; exact Hl0
      iframe F1 F2 F3
    · itrivial

open Iris.ProofMode in
theorem alarmElem (p : Loc) (k : AlarmMemC) : alarmMemRoC (GF := GF) p k ⊢ 
    iprop(p.[etcdserverpb.AlarmMember, go!"MemberID"] ↦□ k.memberID ∗ p.[etcdserverpb.AlarmMember, go!"Alarm"] ↦□ k.alarm) := by
      unfold alarmMemRoC alarmMemCells alarmMemFields
      iintro ⟨-, ⟨#H1, #H2⟩, -⟩
      iframe H1 H2

open Iris.ProofMode in
/-- **`pbAlarmResponse` is protobuf's codec at the generated instance.** -/
theorem pbAlarmResponse_codecAt :
    (pbAlarmResponse (GF := GF)).CodecAtE alarmRepEncM pbAlarmRespC pbAlarmRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbAlarmResponse (GF := GF)) (I := pbAlarmRespC) (O := pbAlarmRespO) (toM := fun c => c)
    (fun _ => True) (fun c : AlarmRespC => alarmRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbAlarmRespC_ufValid c).2 h, trivial⟩, fun h => (pbAlarmRespC_ufValid c).1 h.2.1⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : AlarmRespC)
    show alarmRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : AlarmRespC, alarmRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.AlarmResponse)) ⊢ alarmRespAny l
    unfold alarmRespAny
    iintro H; iexists _; iexact H
  · intro l (c : AlarmRespC) _ _
    show alarmRespOwnC (GF := GF) l c ⊢ |={⊤}=> maintAlarmRecv l c ∗ iprop(True)
    unfold alarmRespOwnC alarmRespOwnP maintAlarmRecv
    iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, %Hv, -, ⟨%ds, Hs⟩, #Hks, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases v with ⟨st, ph', ss', us, sc'⟩
    simp only at Hv
    obtain ⟨-, h2, -, -⟩ := Hv
    subst h2
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Alarms with #F1
    imod ownSlice_persist _ _ _ $$ Hs with #Hs
    imodintro
    isplitl
    · isplitr
      · ipureintro; exact Hl0
      iexists ss', ps
      iframe F1 Hs
      iapply (BigSepL2.bigSepL2_flip).1
      iapply (BigSepL2.bigSepL2_mono (fun {_ p k} _ _ => alarmElem p k)) $$ Hks
    · itrivial

open Iris.ProofMode in
/-- **`pbMoveLeaderResponse` is protobuf's codec at the generated instance.** -/
theorem pbMoveLeaderResponse_codecAt :
    (pbMoveLeaderResponse (GF := GF)).CodecAtE moveLeaderRepEncM pbMoveLeaderRespC pbMoveLeaderRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbMoveLeaderResponse (GF := GF)) (I := pbMoveLeaderRespC) (O := pbMoveLeaderRespO) (toM := fun c => c)
    (fun _ => True) (fun c : MoveLeaderRespC => moveLeaderRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨trivial, (pbMoveLeaderRespC_ufValid c).2 h, trivial⟩, fun h => (pbMoveLeaderRespC_ufValid c).1 h.2.1⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : MoveLeaderRespC)
    show moveLeaderRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : MoveLeaderRespC, moveLeaderRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.MoveLeaderResponse)) ⊢ moveLeaderRespAny l
    unfold moveLeaderRespAny
    iintro H; iexists _; iexact H
  · intro l (c : MoveLeaderRespC) _ _
    show moveLeaderRespOwnC (GF := GF) l c ⊢ |={⊤}=> iprop(⌜l ≠ null⌝) ∗ iprop(True)
    unfold moveLeaderRespOwnC moveLeaderRespOwnP
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨-, %Hl0⟩
    imodintro
    isplitl
    · ipureintro; exact Hl0
    · itrivial

open Iris.ProofMode in
theorem statusMemberAt_of (p : Loc) (h : Option HdrC) : optHdr (GF := GF) p h ⊢ statusMemberAt p h := by
  cases h with
  | none => simp only [optHdr, statusMemberAt]; exact .rfl
  | some h =>
    simp only [optHdr, statusMemberAt]
    unfold hdrRoC hdrCells hdrFields
    iintro ⟨%Hp, ⟨-, #H, -⟩, -⟩
    iframe H
    ipureintro; exact Hp

open Iris.ProofMode in
theorem statusDowngradeAt_of (p : Loc) (d : Option DowngradeInfoC) :
    optDowngradeInfo (GF := GF) p d ⊢ statusDowngradeAt p d := by
  cases d with
  | none => simp only [optDowngradeInfo, statusDowngradeAt]; exact .rfl
  | some d =>
    simp only [optDowngradeInfo, statusDowngradeAt]
    unfold downgradeInfoRoC downgradeInfoCells downgradeInfoFields
    iintro ⟨%Hp, ⟨#H, -⟩, -⟩
    iframe H
    ipureintro; exact Hp

open Iris.ProofMode in
/-- **`pbStatusResponse` is protobuf's codec at the generated instance.** -/
theorem pbStatusResponse_codecAt :
    (pbStatusResponse (GF := GF)).CodecAtE statusRepEncM pbStatusRespC pbStatusRespO (fun c => c) := by
  refine ProtoMsg.codecAtE_of_frozen (T := pbStatusResponse (GF := GF)) (I := pbStatusRespC) (O := pbStatusRespO) (toM := fun c => c)
    (fun _ => True) (fun c : StatusRespC => statusRespStrValid c ∧ statusRespUfValid c) rfl
    (fun c => ⟨fun h => ⟨(pbStatusRespC_marshals c).2 h.1, (pbStatusRespC_ufValid c).2 h.2, trivial⟩,
      fun h => ⟨(pbStatusRespC_marshals c).1 h.1, (pbStatusRespC_ufValid c).1 h.2.1⟩⟩) ?_
    (fun _ => Nat.le_refl _) ?_ (fun _ => .rfl) ?_
  · intro l (m : StatusRespC)
    show statusRespRoC (GF := GF) l m ⊣⊢ iprop(∃ c : StatusRespC, statusRespRoC l c ∗ ⌜c = m ∧ True⌝)
    constructor
    · iintro H
      iexists m
      iframe H
      ipureintro; exact ⟨rfl, trivial⟩
    · iintro ⟨%c, H, %Hm⟩
      obtain ⟨rfl, -⟩ := Hm
      iexact H
  · intro l
    show iprop(l ↦ (zero_val etcdserverpb.StatusResponse)) ⊢ statusRespAny l
    unfold statusRespAny
    iintro H; iexists _; iexact H
  · intro l (c : StatusRespC) _ _
    show statusRespOwnC (GF := GF) l c ⊢ |={⊤}=> maintStatusRecv l c ∗ iprop(True)
    unfold statusRespOwnC statusRespOwnP maintStatusRecv
    iintro ⟨%sc, %ph, %pd, %v, Hl, %Hv, #Hh, #Hd, -, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hpd, -, hvals, -⟩ := Hv
    rcases v with ⟨st, S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, us, S⟩
    simp only [statusRespVals] at hph hpd hvals
    obtain ⟨-, -, e4, -, -, -, -, e10, -, -⟩ := hvals
    subst hph hpd e4 e10
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Leader with #F2
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ IsLearner with #F3
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ DowngradeInfo with #F4
    imodintro
    isplitl
    · isplitr
      · ipureintro; exact Hl0
      iexists S1, S13
      iframe F1 F2 F3 F4
      isplitr
      · iapply statusMemberAt_of $$ Hh
      · iapply statusDowngradeAt_of $$ Hd
    · itrivial

end defs

end etcd_dist
end EtcdGrove
end Perennial

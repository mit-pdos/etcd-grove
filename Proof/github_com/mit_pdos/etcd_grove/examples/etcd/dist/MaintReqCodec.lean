/-
**Maintenance's requests are protobuf's codec** (K-a2, 2026-12-28): the bridges of the five models (`MaintMsg.lean`,
`InvStatusMsg.lean`) to the generated instances, and a client's literal as a sender's message.
-/
module

public import Proof.google_golang_org.grpc.CodecAtOf
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReqM
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsgSat

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

namespace etcd_dist

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A client's struct literal is a sender's `DefragmentRequest`.** -/
theorem pbDefragmentRequest_send_intro (inp : Loc) (req : etcdserverpb.DefragmentRequest) (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ (pbDefragmentRequest (GF := GF)).send inp ⟨[]⟩ := by
  simp only [pbDefragmentRequest]
  iintro Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  isplitl
  · iapply (defragReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, pbDefragmentRequestT_wireLen_lt (GF := GF) _ rfl⟩

/-- **A sender's `DefragmentRequest` is an owned struct.** -/
theorem pbDefragmentRequest_send_own (l : Loc) (m : DefragReqC) :
    (pbDefragmentRequest (GF := GF)).send l m ⊢ ∃ v : etcdserverpb.DefragmentRequest, l ↦ v := by
  simp only [pbDefragmentRequest]
  exact sep_elim_left.trans (defragReqOwnC_any l m)

/-- **`pbDefragmentRequest` is protobuf's codec at the generated instance.** -/
theorem pbDefragmentRequest_codecAt :
    (pbDefragmentRequest (GF := GF)).CodecAtE defragReqEncM pbDefragReqC pbDefragReqO (fun c => c) := by
  show (pbDefragmentRequest (GF := GF)).CodecAtE (wireEncRel (fun c : DefragReqC => c)
    (fun c => ufWire defragReqSchema c.uf ∧ c.uf = [] ∧ defragReqSize c < grpcMsgMax)
    (pbEncC (pbDefragReqC (GF := GF)))) pbDefragReqC pbDefragReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨trivial, (pbDefragReqC_ufValid c).2 h.1⟩
  · intro l (m : DefragReqC)
    show iprop(defragReqOwnC l m ∗ ⌜m.uf = [] ∧ defragReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : DefragReqC, defragReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ defragReqSize c ≤ defragReqSize m⌝ ∗
      (defragReqOwnC l c -∗ (defragReqOwnC l m ∗ ⌜m.uf = [] ∧ defragReqSize m < grpcMsgMax⌝)))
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
    show iprop(l ↦ (zero_val etcdserverpb.DefragmentRequest)) ⊢ defragReqAny l
    unfold defragReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : DefragReqC) h
    show defragReqOwnC (GF := GF) l c ⊢ |={⊤}=> defragReqRoC l c ∗ iprop(True)
    iintro H
    imod defragReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · iexact Hr
    · itrivial

/-- **A client's struct literal is a sender's `HashKVRequest`.** -/
theorem pbHashKVRequest_send_intro (inp : Loc) (req : etcdserverpb.HashKVRequest) (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ (pbHashKVRequest (GF := GF)).send inp ⟨req.Revision', []⟩ := by
  simp only [pbHashKVRequest]
  iintro Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  isplitl
  · iapply (hashKVReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, pbHashKVRequestT_wireLen_lt (GF := GF) _ rfl⟩

/-- **A sender's `HashKVRequest` is an owned struct.** -/
theorem pbHashKVRequest_send_own (l : Loc) (m : HashKVReqC) :
    (pbHashKVRequest (GF := GF)).send l m ⊢ ∃ v : etcdserverpb.HashKVRequest, l ↦ v := by
  simp only [pbHashKVRequest]
  exact sep_elim_left.trans (hashKVReqOwnC_any l m)

/-- **`pbHashKVRequest` is protobuf's codec at the generated instance.** -/
theorem pbHashKVRequest_codecAt :
    (pbHashKVRequest (GF := GF)).CodecAtE hashKVReqEncM pbHashKVReqC pbHashKVReqO (fun c => c) := by
  show (pbHashKVRequest (GF := GF)).CodecAtE (wireEncRel (fun c : HashKVReqC => c)
    (fun c => ufWire hashKVReqSchema c.uf ∧ c.uf = [] ∧ hashKVReqSize c < grpcMsgMax)
    (pbEncC (pbHashKVReqC (GF := GF)))) pbHashKVReqC pbHashKVReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨trivial, (pbHashKVReqC_ufValid c).2 h.1⟩
  · intro l (m : HashKVReqC)
    show iprop(hashKVReqOwnC l m ∗ ⌜m.uf = [] ∧ hashKVReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : HashKVReqC, hashKVReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ hashKVReqSize c ≤ hashKVReqSize m⌝ ∗
      (hashKVReqOwnC l c -∗ (hashKVReqOwnC l m ∗ ⌜m.uf = [] ∧ hashKVReqSize m < grpcMsgMax⌝)))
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
    show iprop(l ↦ (zero_val etcdserverpb.HashKVRequest)) ⊢ hashKVReqAny l
    unfold hashKVReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : HashKVReqC) h
    show hashKVReqOwnC (GF := GF) l c ⊢ |={⊤}=> hashKVReqRoC l c ∗ iprop(True)
    iintro H
    imod hashKVReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · iexact Hr
    · itrivial

/-- **A client's struct literal is a sender's `AlarmRequest`.** -/
theorem pbAlarmRequest_send_intro (inp : Loc) (req : etcdserverpb.AlarmRequest) (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ (pbAlarmRequest (GF := GF)).send inp ⟨req.Action', req.MemberID', req.Alarm', []⟩ := by
  simp only [pbAlarmRequest]
  iintro Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  isplitl
  · iapply (alarmReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, pbAlarmRequestT_wireLen_lt (GF := GF) _ rfl⟩

/-- **A sender's `AlarmRequest` is an owned struct.** -/
theorem pbAlarmRequest_send_own (l : Loc) (m : AlarmReqC) :
    (pbAlarmRequest (GF := GF)).send l m ⊢ ∃ v : etcdserverpb.AlarmRequest, l ↦ v := by
  simp only [pbAlarmRequest]
  exact sep_elim_left.trans (alarmReqOwnC_any l m)

/-- **`pbAlarmRequest` is protobuf's codec at the generated instance.** -/
theorem pbAlarmRequest_codecAt :
    (pbAlarmRequest (GF := GF)).CodecAtE alarmReqEncM pbAlarmReqC pbAlarmReqO (fun c => c) := by
  show (pbAlarmRequest (GF := GF)).CodecAtE (wireEncRel (fun c : AlarmReqC => c)
    (fun c => ufWire alarmReqSchema c.uf ∧ c.uf = [] ∧ alarmReqSize c < grpcMsgMax)
    (pbEncC (pbAlarmReqC (GF := GF)))) pbAlarmReqC pbAlarmReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨trivial, (pbAlarmReqC_ufValid c).2 h.1⟩
  · intro l (m : AlarmReqC)
    show iprop(alarmReqOwnC l m ∗ ⌜m.uf = [] ∧ alarmReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : AlarmReqC, alarmReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ alarmReqSize c ≤ alarmReqSize m⌝ ∗
      (alarmReqOwnC l c -∗ (alarmReqOwnC l m ∗ ⌜m.uf = [] ∧ alarmReqSize m < grpcMsgMax⌝)))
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
    show iprop(l ↦ (zero_val etcdserverpb.AlarmRequest)) ⊢ alarmReqAny l
    unfold alarmReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : AlarmReqC) h
    show alarmReqOwnC (GF := GF) l c ⊢ |={⊤}=> (alarmReqRoC l c ∗ ⌜alarmReqSize c < grpcMsgMax⌝) ∗ iprop(True)
    iintro H
    imod alarmReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · isplitr
      · iexact Hr
      · ipureintro; exact h.2.2
    · itrivial

/-- **A client's struct literal is a sender's `MoveLeaderRequest`.** -/
theorem pbMoveLeaderRequest_send_intro (inp : Loc) (req : etcdserverpb.MoveLeaderRequest) (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ (pbMoveLeaderRequest (GF := GF)).send inp ⟨req.TargetID', []⟩ := by
  simp only [pbMoveLeaderRequest]
  iintro Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  isplitl
  · iapply (moveLeaderReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, pbMoveLeaderRequestT_wireLen_lt (GF := GF) _ rfl⟩

/-- **A sender's `MoveLeaderRequest` is an owned struct.** -/
theorem pbMoveLeaderRequest_send_own (l : Loc) (m : MoveLeaderReqC) :
    (pbMoveLeaderRequest (GF := GF)).send l m ⊢ ∃ v : etcdserverpb.MoveLeaderRequest, l ↦ v := by
  simp only [pbMoveLeaderRequest]
  exact sep_elim_left.trans (moveLeaderReqOwnC_any l m)

/-- **`pbMoveLeaderRequest` is protobuf's codec at the generated instance.** -/
theorem pbMoveLeaderRequest_codecAt :
    (pbMoveLeaderRequest (GF := GF)).CodecAtE moveLeaderReqEncM pbMoveLeaderReqC pbMoveLeaderReqO (fun c => c) := by
  show (pbMoveLeaderRequest (GF := GF)).CodecAtE (wireEncRel (fun c : MoveLeaderReqC => c)
    (fun c => ufWire moveLeaderReqSchema c.uf ∧ c.uf = [] ∧ moveLeaderReqSize c < grpcMsgMax)
    (pbEncC (pbMoveLeaderReqC (GF := GF)))) pbMoveLeaderReqC pbMoveLeaderReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨trivial, (pbMoveLeaderReqC_ufValid c).2 h.1⟩
  · intro l (m : MoveLeaderReqC)
    show iprop(moveLeaderReqOwnC l m ∗ ⌜m.uf = [] ∧ moveLeaderReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : MoveLeaderReqC, moveLeaderReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ moveLeaderReqSize c ≤ moveLeaderReqSize m⌝ ∗
      (moveLeaderReqOwnC l c -∗ (moveLeaderReqOwnC l m ∗ ⌜m.uf = [] ∧ moveLeaderReqSize m < grpcMsgMax⌝)))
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
    show iprop(l ↦ (zero_val etcdserverpb.MoveLeaderRequest)) ⊢ moveLeaderReqAny l
    unfold moveLeaderReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : MoveLeaderReqC) h
    show moveLeaderReqOwnC (GF := GF) l c ⊢ |={⊤}=> moveLeaderReqRoC l c ∗ iprop(True)
    iintro H
    imod moveLeaderReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · iexact Hr
    · itrivial

/-- **A client's struct literal is a sender's `StatusRequest`.** -/
theorem pbStatusRequest_send_intro (inp : Loc) (req : etcdserverpb.StatusRequest) (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ (pbStatusRequest (GF := GF)).send inp ⟨[]⟩ := by
  simp only [pbStatusRequest]
  iintro Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  isplitl
  · iapply (statusReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨trivial, pbStatusRequestT_wireLen_lt (GF := GF) _ rfl⟩

/-- **A sender's `StatusRequest` is an owned struct.** -/
theorem pbStatusRequest_send_own (l : Loc) (m : StatusReqC) :
    (pbStatusRequest (GF := GF)).send l m ⊢ ∃ v : etcdserverpb.StatusRequest, l ↦ v := by
  simp only [pbStatusRequest]
  exact sep_elim_left.trans (statusReqOwnC_any l m)

/-- **`pbStatusRequest` is protobuf's codec at the generated instance.** -/
theorem pbStatusRequest_codecAt :
    (pbStatusRequest (GF := GF)).CodecAtE statusReqEncM pbStatusReqC pbStatusReqO (fun c => c) := by
  show (pbStatusRequest (GF := GF)).CodecAtE (wireEncRel (fun c : StatusReqC => c)
    (fun c => ufWire statusReqSchema c.uf ∧ c.uf = [] ∧ statusReqSize c < grpcMsgMax)
    (pbEncC (pbStatusReqC (GF := GF)))) pbStatusReqC pbStatusReqO (fun c => c)
  refine ProtoMsg.codecAtE_of rfl ?_ ?_ ?_ ?_ ?_
  · intro c h
    exact ⟨trivial, (pbStatusReqC_ufValid c).2 h.1⟩
  · intro l (m : StatusReqC)
    show iprop(statusReqOwnC l m ∗ ⌜m.uf = [] ∧ statusReqSize m < grpcMsgMax⌝) ⊢ iprop(∃ c : StatusReqC, statusReqOwnC l c ∗
      ⌜c = m ∧ _ ∧ statusReqSize c ≤ statusReqSize m⌝ ∗
      (statusReqOwnC l c -∗ (statusReqOwnC l m ∗ ⌜m.uf = [] ∧ statusReqSize m < grpcMsgMax⌝)))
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
    show iprop(l ↦ (zero_val etcdserverpb.StatusRequest)) ⊢ statusReqAny l
    unfold statusReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l (c : StatusReqC) h
    show statusReqOwnC (GF := GF) l c ⊢ |={⊤}=> statusReqRoC l c ∗ iprop(True)
    iintro H
    imod statusReqOwnC_freeze l c ⊤ $$ H with #Hr
    imodintro
    isplitr
    · iexact Hr
    · itrivial

end defs

end etcd_dist
end EtcdGrove
end Perennial

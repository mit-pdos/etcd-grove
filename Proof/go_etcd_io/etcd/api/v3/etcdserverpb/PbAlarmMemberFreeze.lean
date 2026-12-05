/-
**A literal `*AlarmMember` frozen, and its encoding's length** (alarm-noax, 2026-12-05): the alarm store's
`Activate` builds `&pb.AlarmMember{MemberID: uint64(id), Alarm: at}` and marshals it as a bbolt key
(`schema.alarmBackend.MustPutAlarm`); its proof freezes the literal (`alarmMemLit_roC`, as
`alarmMemDecSt_freeze` a decoded one: the visible fields persisted, the hidden fields' invariant
allocated, `pbMsg_alloc_frac`), reads its fields back (`alarmMemRoC_fields`), and needs the key not empty
for an alarm type other than `NONE` (`alarmMemEnc_pos`: the `Alarm` field is encoded when it is not `0`)
and short (`alarmMemEnc_le`: without unknown fields, at most two tagged varints).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMember
public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

/-- **The encoding of an alarm member of a type other than `NONE` is not empty.** -/
theorem alarmMemEnc_pos (c : AlarmMemC) (h : c.alarm ≠ 0) : 0 < (alarmMemEnc c).length := by
  rw [alarmMemEnc_length]
  unfold alarmMemSize varSize
  have h' : W64 (sint.Z c.alarm) ≠ 0 := fun h0 => h ((alarmMem_sext_eq_zero c.alarm).1 h0)
  rw [if_neg h']
  omega

/-- A varint field's size is at most 11 bytes. -/
theorem alarmMem_varSize_le (x : w64) : varSize x ≤ 11 := by
  unfold varSize
  split
  · omega
  · have := alarmMem_varintSize_lt_two_pow_64 (uint.nat x) (by word)
    omega

/-- **The encoding of an alarm member without unknown fields is at most 22 bytes.** -/
theorem alarmMemEnc_le (c : AlarmMemC) (hu : c.uf = []) : (alarmMemEnc c).length ≤ 22 := by
  rw [alarmMemEnc_length]
  unfold alarmMemSize
  rw [hu]
  have h1 := alarmMem_varSize_le c.memberID
  have h2 := alarmMem_varSize_le (W64 (sint.Z c.alarm))
  simp only [List.length_nil]
  omega

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **A frozen `AlarmMember`'s visible fields** (read-only), and its pointer not nil. -/
theorem alarmMemRoC_fields (l : Loc) (c : AlarmMemC) :
    alarmMemRoC (GF := GF) l c ⊢
      ⌜l ≠ null⌝ ∗ l.[etcdserverpb.AlarmMember, go!"MemberID"] ↦□ c.memberID ∗
        l.[etcdserverpb.AlarmMember, go!"Alarm"] ↦□ c.alarm := by
  unfold alarmMemRoC alarmMemCells alarmMemFields
  iintro ⟨%Hl, ⟨#H1, #H2⟩, -, -⟩
  isplitr
  · ipureintro; exact Hl
  iframe H1 H2

open Iris.ProofMode in
/-- **A literal `AlarmMember` (no unknown fields), frozen** at its fields' content (any mask). -/
theorem alarmMemLit_roC (l : Loc) (v : etcdserverpb.AlarmMember) (E : CoPset) :
    (l ↦ v ∗ ⌜v.unknownFields' = slice.nil⌝ : IProp GF) ⊢
      |={E}=> alarmMemRoC l ⟨v.MemberID', v.Alarm', []⟩ := by
  unfold alarmMemRoC alarmMemCells alarmMemFields
  iintro ⟨Hl, %Hu⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, a2, us, sc⟩
  simp only at Hu ⊢
  subst Hu
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MemberID with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Alarm with #F2
  ihave Hus := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  imod pbMsg_alloc_frac etcdserverpb.AlarmMember l st sc slice.nil [] (DFrac.own 1) E
    (ufWire_nil _) $$ [state sizeCache unknownFields Hus] with #Hpb
  · iframe state sizeCache unknownFields Hus
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe F1 F2
  iframe Hpb
  ipureintro; exact ufWire_nil _

end freeze

end EtcdPb

end EtcdGrove
end Perennial

/-
**`PbCodecOk` at `walpb.Record`'s registered instance** (#37 S3c-generic, 2026-12-03): the contract
the generic `proto` specs take (`PbCodecOk.lean`; until #37 S5 the axiom `pbRegistryOk` claimed it of every
registered type), proved at `pbRecordC` from its
generated methods' proved specs (`Record__PbModel*.lean`), without the axiom: the check that the
contract's shape is one a type's methods can meet. The size-cache witness is `recFresh` (the
record's flag set to its size, `PbRecord.lean`): its cached `PbModelSize(true)` reads the cache (its
append reads none: a `walpb.Record` has no message field); the decoded record's size bound is
`recDecodeC_size` (`PbRecordDecSize.lean`); the round trip `recDecodeC_enc`. Closed over the linked
method proofs in `PbRecordCodecOkLinked.lean`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecordDecSize
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelSize
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelAppend
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelIsInit
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelIsNil
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelClone

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`walpb.Record`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbRecordC_codecOk
    (wp_Size : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelAppend.spec
      (GF := GF) (hG := hG))
    (wp_IsInit : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelIsInit.spec
      (GF := GF) (hG := hG))
    (wp_IsNil : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelIsNil.spec
      (GF := GF) (hG := hG))
    (wp_Unmarshal : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelUnmarshal.spec
      (GF := GF) (hG := hG))
    (wp_Clone : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelClone.spec
      (GF := GF) (hG := hG)) :
    PbCodecOk (pbRecordC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbRecordC_ty, pbRecordC_roC, pbRecordC_blank, pbRecordC_size]
  refine ⟨by go_type_set, by go_type_set, recFresh,
    ⟨fun l c => recFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : RecC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true)
  · intro l (c : RecC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    wp_apply (wp_Append l c b bs true) $$ [$Hro $Hb $Hcap] as %b' ⟨Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the record fresh
  · intro l (c : RecC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn (Or.inl rfl)
    · iintro %h
      iapply Hfr
      ipureintro; first | exact ⟨rfl, h⟩ | exact h
  -- PbModelIsInit()
  · intro l (c : RecC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : RecC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    wp_apply (wp_Unmarshal l _ b dq bs) $$ [$Hl $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    -- the round trip: an encoding with valid unknown fields decodes back to its content
    have hrt : ∀ c₀ : RecC, ufWire recSchema c₀.uf → bs = recEnc c₀ → recDecodeC bs = some c₀ := by
      intro c₀ hu he
      subst he
      refine recDecodeC_enc c₀ hu ?_
      intro d hd
      have := recData_le_size c₀ d hd
      rw [recEnc_length] at hbl
      omega
    cases hc : recDecodeC bs with
    | none =>
      simp only
      icases Hr with ⟨%e, %Herr, -⟩
      isplitr
      · ipureintro
        rintro ⟨c₀, -, hu, he⟩
        rw [hrt c₀ ((pbRecordC_ufValid (GF := GF) c₀).1 hu) he] at hc
        cases hc
      · iintro %h
        exfalso
        rw [Herr] at h
        simp [interface.mkOk] at h
    | some c =>
      simp only
      icases Hr with ⟨%Herr, Hm⟩
      isplitr
      · ipureintro; intro _; exact Herr
      iintro %_
      iexists c
      isplitl [Hm]
      · simp only [pbRecordC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show recDecode bs = some c.model
        unfold recDecode; rw [recDecodeRaw_eq, hc]; rfl
      · have := recDecodeC_size hc
        exact Nat.le_trans this (by omega)
      · exact (pbRecordC_ufValid (GF := GF) c).2 (recDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ ((pbRecordC_ufValid (GF := GF) c₀).1 hu) he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : RecC)
    wp_start_folded as #Hro
    ihave %Hu := recRoC_uf l c $$ Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold recRoC at Hro
      iunfold recPtsCC at Hro
      icases Hro with ⟨%pt, %pc, %ds, %Hl, -⟩
      ipureintro; exact Hl
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbRecordC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbRecordC_ufValid (GF := GF) c).2 Hu, fun _ => rfl⟩

end proof

end EtcdGrove
end Perennial

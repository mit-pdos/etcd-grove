/-
**`PbCodecOk` at `raftpb.Entry`'s registered instance** (#37 S3d, 2026-12-03): the contract
the generic `proto` specs take (`PbCodecOk.lean`; until #37 S5 the axiom `pbRegistryOk` claimed it of every
registered type), proved at `pbEntryC` from its
generated methods' proved specs (`raftpb/Entry__PbModel*.lean`), as `walpb.Record`'s
(`wal/walpb/PbRecordCodecOk.lean`). The size-cache witness is `entFresh` (the flag of `pbMsg`'s invariant
set to the entry's size, left by the uncached `PbModelSize`; until 2026-12-03 `True`, which the
strengthened `PbFreshOk`, a cached `PbModelSize` exact, no longer admits); the decoded entry's size bound is `entDecodeC_size` (at most twice the
bytes: an enum's re-encoding); the round trip `entDecodeC_enc` (`PbEntryDecSize.lean`). Closed over the
linked method proofs in `PbEntryCodecOkLinked.lean`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.raft.v3.PbEntryDecSize
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelAppend
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelIsInit
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelIsNil
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelUnmarshal
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelClone

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raftpb.Entry`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbEntryC_codecOk
    (wp_Size : raftpb.Entry.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : raftpb.Entry.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : raftpb.Entry.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : raftpb.Entry.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : raftpb.Entry.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : raftpb.Entry.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbEntryC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbEntryC_ty, pbEntryC_roC, pbEntryC_blank, pbEntryC_size]
  refine ⟨by go_type_set, by go_type_set, entFresh,
    ⟨fun l c => entFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : EntryC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true)
  · intro l (c : EntryC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    wp_apply (wp_Append l c b bs true) $$ [$Hro $Hb $Hcap] as %b' ⟨Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the entry fresh
  · intro l (c : EntryC)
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
  · intro l (c : EntryC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : EntryC)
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
    have hrt : ∀ c₀ : EntryC, ufWire entrySchema c₀.uf → bs = entryEncC c₀ →
        entDecodeC bs = some c₀ := by
      intro c₀ hu he
      subst he
      refine entDecodeC_enc c₀ hu ?_
      intro d hd
      have := entData_le_enc c₀ d hd
      omega
    have huv : ∀ c₀ : EntryC, (pbEntryC (GF := GF)).data.ufValid c₀ ↔ ufWire entrySchema c₀.uf := by
      intro c₀
      show (∀ q ∈ [(entrySchema, c₀.uf)], ufWire q.1 q.2) ↔ _
      simp
    cases hc : entDecodeC bs with
    | none =>
      simp only
      icases Hr with %Herr
      isplitr
      · ipureintro
        rintro ⟨c₀, -, hu, he⟩
        rw [hrt c₀ ((huv c₀).1 hu) he] at hc
        cases hc
      · iintro %h
        exact absurd h Herr
    | some c =>
      simp only
      icases Hr with ⟨%Herr, Hm⟩
      isplitr
      · ipureintro; intro _; exact Herr
      iintro %_
      iexists c
      isplitl [Hm]
      · simp only [pbEntryC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show entDecode bs = some c.model
        rw [entDecode_eq, hc]; rfl
      · exact entDecodeC_size hc
      · exact (huv c).2 (entDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ ((huv c₀).1 hu) he] at hc
        cases hc; rfl
  -- PbModelClone()
  · have huv' : ∀ c₀ : EntryC, (pbEntryC (GF := GF)).data.ufValid c₀ ↔ ufWire entrySchema c₀.uf := by
      intro c₀
      show (∀ q ∈ [(entrySchema, c₀.uf)], ufWire q.1 q.2) ↔ _
      simp
    intro l (c : EntryC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire entrySchema c.uf⌝ $$ [Hro]
    · iunfold entRoC at Hro
      icases Hro with ⟨%pt, %pi, %pty, %ds, %Hl, -, -, -, -, -, -, -, -, Hpb⟩
      ihave %Hu := pbMsg_uf_entry l c.uf $$ Hpb
      ipureintro; exact ⟨Hl, Hu⟩
    obtain ⟨Hnn, Hu⟩ := Hnn
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbEntryC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (huv' c).2 Hu, fun _ => rfl⟩

end proof

end EtcdGrove
end Perennial

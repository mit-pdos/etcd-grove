/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.Decisions_DecidedSlot`** (#37 S4 QuePaxa, 2026-12-04, DecideRequest's files renamed, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbQpDecSlotC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbQpDecSlotO`, each from the methods' proved specs
(`Decisions_DecidedSlot__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`qpDecSlotFresh` (`pbMsg`'s flag set to the size); the round trip `qpDecSlotDecodeC_enc`, the decoded size
bound `qpDecSlotDecodeC_size` (`PbDecisions_DecidedSlotWire.lean`). Closed over the methods' proofs in
`PbDecisions_DecidedSlotCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbQpDecSlotC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.Spec.raxos.replica.src.Decisions_DecidedSlot__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.Decisions_DecidedSlot__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.Decisions_DecidedSlot__PbModelIsInit
public import QuePaxa.Spec.raxos.replica.src.Decisions_DecidedSlot__PbModelIsNil
public import QuePaxa.Spec.raxos.replica.src.Decisions_DecidedSlot__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.Decisions_DecidedSlot__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.Decisions_DecidedSlot__PbModelReset

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]

/-- The round trip at the bytes `Unmarshal` reads: an encoding with valid unknown fields, of bytes below
`2^63`, decodes back to its content. -/
theorem qpDecSlotDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : QpDecSlotC)
    (hu : ufWire qpDecSlotSchema c₀.uf) (hm : (∀ s ∈ c₀.ids, models_lab.pbcodec.utf8Valid s = true))
    (he : bs = qpDecSlotEnc c₀) : qpDecSlotDecodeC bs = some c₀ := by
  subst he
  have hl := qpDecSlotEnc_length c₀
  exact qpDecSlotDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raxos.replica.src.Decisions_DecidedSlot`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbQpDecSlotC_codecOk
    (wp_Size : QpxDecisions_DecidedSlot.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : QpxDecisions_DecidedSlot.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecisions_DecidedSlot.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxDecisions_DecidedSlot.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxDecisions_DecidedSlot.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : QpxDecisions_DecidedSlot.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbQpDecSlotC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbQpDecSlotC_ty, pbQpDecSlotC_roC, pbQpDecSlotC_blank, pbQpDecSlotC_size]
  refine ⟨by go_type_set, by go_type_set, qpDecSlotFresh,
    ⟨fun l c => qpDecSlotFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpDecSlotC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : QpDecSlotC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold qpDecSlotRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold qpDecSlotCells at Hc
    icases Hc with ⟨%s1, #Hf, #HS1⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard s1 us c b bs true Hl hm)
      $$ [$Hf $HS1 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpDecSlotC)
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
  · intro l (c : QpDecSlotC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : QpDecSlotC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : qpDecSlotAny (GF := GF) l $$ [Hl]
    · unfold qpDecSlotAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpDecSlotC, (∀ s ∈ c₀.ids, models_lab.pbcodec.utf8Valid s = true) →
        (pbQpDecSlotC (GF := GF)).data.ufValid c₀ → bs = qpDecSlotEnc c₀ →
        qpDecSlotDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpDecSlotDecodeC_of_enc bs hbl c₀ ((pbQpDecSlotC_ufValid c₀).1 hu) hm he
    cases hc : qpDecSlotDecodeC bs with
    | none =>
      simp only
      icases Hr with ⟨⟨%e, %Herr, -⟩, -⟩
      isplitr
      · ipureintro
        rintro ⟨c₀, hm, hu, he⟩
        rw [hrt c₀ hm hu he] at hc
        cases hc
      · iintro %h
        subst Herr
        simp [interface.mkOk] at h
    | some c =>
      simp only
      icases Hr with ⟨%Herr, Hm⟩
      isplitr
      · ipureintro; intro _; exact Herr
      iintro %_
      iexists c
      isplitl [Hm]
      · simp only [pbQpDecSlotC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show qpDecSlotDecodeC bs = some c
        exact hc
      · have := qpDecSlotDecodeC_size hc
        show qpDecSlotSize c ≤ 2 * bs.length
        omega
      · exact (pbQpDecSlotC_ufValid c).2 (qpDecSlotDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : QpDecSlotC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire qpDecSlotSchema c.uf⌝ $$ [Hro]
    · iunfold qpDecSlotRoC at Hro
      icases Hro with ⟨%Hl, -, -, %Hu⟩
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
    · simp only [pbQpDecSlotC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbQpDecSlotC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbQpDecSlotO_ownC : (pbQpDecSlotO (GF := GF)).ownC = qpDecSlotOwnC := rfl
@[simp] theorem pbQpDecSlotO_ownCFresh (l : Loc) (c : QpDecSlotC) :
    (pbQpDecSlotO (GF := GF)).ownCFresh l c = qpDecSlotOwnAt l c (cacheStore (qpDecSlotSize c)) := rfl
@[simp] theorem pbQpDecSlotO_anyC : (pbQpDecSlotO (GF := GF)).anyC = qpDecSlotAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.Decisions_DecidedSlot`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbQpDecSlotC_ownedOk
    (wp_SizeOwned : QpxDecisions_DecidedSlot.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxDecisions_DecidedSlot.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecisions_DecidedSlot.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxDecisions_DecidedSlot.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxDecisions_DecidedSlot.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : QpxDecisions_DecidedSlot.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbQpDecSlotC (GF := GF)) pbQpDecSlotO := by
  unfold PbOwnedOk
  simp only [pbQpDecSlotC_ty, pbQpDecSlotC_blank, pbQpDecSlotC_size, pbQpDecSlotC_decC, pbQpDecSlotO_ownC,
    pbQpDecSlotO_ownCFresh, pbQpDecSlotO_anyC, pbEncC_pbQpDecSlotC]
  dsimp only [pbQpDecSlotO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : QpDecSlotC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val raxos.replica.src.Decisions_DecidedSlot) : IProp GF) ⊢ qpDecSlotAny l
    iintro H; unfold qpDecSlotAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : QpDecSlotC); exact qpDecSlotOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : QpDecSlotC); exact qpDecSlotOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : QpDecSlotC)
    show qpDecSlotOwnC (GF := GF) l c ⊢ ⌜(pbQpDecSlotC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := qpDecSlotOwnC_uf l c $$ H
    ipureintro; exact (pbQpDecSlotC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : QpDecSlotC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecSlotOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : QpDecSlotC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_SizeOwned l c _ true (fun _ => rfl)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : QpDecSlotC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold qpDecSlotOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold qpDecSlotOwnV at Hv
    icases Hv with ⟨⟨%d1, HS1⟩, ⟨%du, HUs⟩, %Hvals⟩
    obtain ⟨hX1, hX3, Huf⟩ := Hvals
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases sv with ⟨st, S, us, X1, IDS, X3⟩
    simp only at Hsc hX1 hX3
    subst Hsc hX1 hX3
    iStructNamed Hl
    ihave Hf : qpDecSlotFields (GF := GF) l (DFrac.own 1) IDS c $$ [Index Ids Proposer]
    · unfold qpDecSlotFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d1 du IDS us c b bs true Hl0 hm)
      $$ [$Hf $HS1 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HS1, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbQpDecSlotC]
    iframe Hb' Hcap' Hkp
    iunfold qpDecSlotFields at Hf
    icases Hf with ⟨Index, Ids, Proposer⟩
    unfold qpDecSlotOwnAt qpDecSlotOwnV
    iexists (raxos.replica.src.Decisions_DecidedSlot.mk st (cacheStore (qpDecSlotSize c)) us c.index IDS c.proposer)
    isplitl [state Index Ids Proposer HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HS1]
      · iexists d1; iexact HS1
      isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : QpDecSlotC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : QpDecSlotC)
    wp_start_folded as Hown
    wp_apply (wp_IsNil l)
    iapply HΦ
    iframe Hown
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b) into an owned message in any state
  · intro b bs dq l
    wp_start_folded as ⟨Hany, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpDecSlotC, (∀ s ∈ c₀.ids, models_lab.pbcodec.utf8Valid s = true) →
        (pbQpDecSlotC (GF := GF)).data.ufValid c₀ → bs = qpDecSlotEnc c₀ →
        qpDecSlotDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpDecSlotDecodeC_of_enc bs hbl c₀ ((pbQpDecSlotC_ufValid c₀).1 hu) hm he
    cases hc : qpDecSlotDecodeC bs with
    | none =>
      simp only
      icases Hr with ⟨⟨%e, %Herr, -⟩, Hany⟩
      isplitr
      · ipureintro
        rintro ⟨c₀, hm, hu, he⟩
        rw [hrt c₀ hm hu he] at hc
        cases hc
      isplitr
      · iintro %h
        subst Herr
        simp [interface.mkOk] at h
      · iintro %_
        iexact Hany
    | some c =>
      simp only
      icases Hr with ⟨%Herr, Hm⟩
      isplitr
      · ipureintro; intro _; exact Herr
      isplitl [Hm]
      · iintro %_
        iexists c
        isplitl [Hm]
        · simp only [pbQpDecSlotC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qpDecSlotDecodeC bs = some c
          exact hc
        · have := qpDecSlotDecodeC_size hc
          show qpDecSlotSize c ≤ 2 * bs.length
          omega
        · exact (pbQpDecSlotC_ufValid c).2 (qpDecSlotDecodeC_valid hc).1
        · intro c₀ hm hu he
          rw [hrt c₀ hm hu he] at hc
          cases hc; rfl
      · iintro %h; exact absurd Herr h
  -- PbModelReset() of an owned message in any state
  · intro l
    wp_start_folded as Hany
    wp_apply (wp_Reset l) $$ [$Hany]
    iapply HΦ
    try iframe

end proof

end EtcdGrove
end Perennial

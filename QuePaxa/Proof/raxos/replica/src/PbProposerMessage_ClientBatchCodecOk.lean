/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.ProposerMessage_ClientBatch`** (#37 S4 QuePaxa, 2026-12-04, Decisions' files renamed (from etcdserverpb.LeaseLeasesResponse's), by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for a nested type. The size-cache witness is `qpPmBatchFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `qpPmBatchDecodeC_enc`, the decoded size bound `qpPmBatchDecodeC_size`
(`PbProposerMessage_ClientBatchWire.lean`). Closed in `PbProposerMessage_ClientBatchCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelIsInit
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelIsNil
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelReset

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

theorem qpPmBatchDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : QpPmBatchC)
    (hu : qpPmBatchUfValid c₀) (hm : (models_lab.pbcodec.utf8Valid c₀.id = true ∧ ∀ k ∈ c₀.msgs, models_lab.pbcodec.utf8Valid k.name = true))
    (he : bs = qpPmBatchEnc c₀) : qpPmBatchDecodeC bs = some c₀ := by
  subst he
  have hl := qpPmBatchEnc_length c₀
  exact qpPmBatchDecodeC_enc c₀ hu hm.2 hm.1 (by omega)

theorem qpPmBatchFresh_sub (l : Loc) (c : QpPmBatchC) (ss : GoSlice) (ps : List Loc) :
    (l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Messages"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗ qpPmBatchFresh l c -∗
      qpPmBatchSubFresh ps c := by
  unfold qpPmBatchFresh
  iintro #HP #HS ⟨-, %ss', %ps', #HP', #HS', #Hsf⟩
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem qpPmBatchOwnP_valid (l : Loc) (c : QpPmBatchC) (sc : w32) (ss : GoSlice)
    (ps : List Loc) :
    qpPmBatchOwnP (GF := GF) l c sc ss ps ⊢ ⌜qpPmBatchUfValid c⌝ := by
  unfold qpPmBatchOwnP
  iintro ⟨%v, -, %Hv, -, Hks, -⟩
  ihave %H2 := qpPmSinglesRoC_valid ps c.msgs $$ Hks
  ipureintro; exact ⟨Hv.2.2.2.2, H2⟩

variable [package_sem : raxos.replica.src.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raxos.replica.src.ProposerMessage_ClientBatch`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbQpPmBatchC_codecOk
    (wp_Size : QpxProposerMessage_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : QpxProposerMessage_ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxProposerMessage_ClientBatch.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxProposerMessage_ClientBatch.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxProposerMessage_ClientBatch.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : QpxProposerMessage_ClientBatch.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbQpPmBatchC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbQpPmBatchC_ty, pbQpPmBatchC_roC, pbQpPmBatchC_blank, pbQpPmBatchC_size]
  refine ⟨by go_type_set, by go_type_set, qpPmBatchFresh,
    ⟨fun l c => qpPmBatchFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpPmBatchC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then qpPmBatchFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : QpPmBatchC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmBatchRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpPmBatchSubs at Hsubs
    icases Hsubs with ⟨%ss, %ps, #HSe, #HId, #HP, #HS, #Hks⟩
    ihave #Hsf := qpPmBatchFresh_sub l c ss ps $$ HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ss ps us c b bs true Hl hm hbs)
      $$ [$Hat $HSe $HId $HP $HS $Hks $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpPmBatchC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn
    · iintro %h
      iapply Hfr
      ipureintro; first | exact ⟨rfl, h⟩ | exact h
  -- PbModelIsInit()
  · intro l (c : QpPmBatchC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : QpPmBatchC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : qpPmBatchAny (GF := GF) l $$ [Hl]
    · unfold qpPmBatchAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpPmBatchC, (models_lab.pbcodec.utf8Valid c₀.id = true ∧ ∀ k ∈ c₀.msgs, models_lab.pbcodec.utf8Valid k.name = true) →
        (pbQpPmBatchC (GF := GF)).data.ufValid c₀ → bs = qpPmBatchEnc c₀ →
        qpPmBatchDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpPmBatchDecodeC_of_enc bs hbl c₀ ((pbQpPmBatchC_ufValid c₀).1 hu) hm he
    cases hc : qpPmBatchDecodeC bs with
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
      · simp only [pbQpPmBatchC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show qpPmBatchDecodeC bs = some c
        exact hc
      · have := qpPmBatchDecodeC_size hc
        show qpPmBatchSize c ≤ 2 * bs.length
        omega
      · exact (pbQpPmBatchC_ufValid c).2 (qpPmBatchDecodeC_valid hc)
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : QpPmBatchC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold qpPmBatchRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := qpPmBatchRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbQpPmBatchC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbQpPmBatchC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbQpPmBatchO_ownC : (pbQpPmBatchO (GF := GF)).ownC = qpPmBatchOwnC := rfl
@[simp] theorem pbQpPmBatchO_ownCFresh : (pbQpPmBatchO (GF := GF)).ownCFresh = qpPmBatchOwnFresh := rfl
@[simp] theorem pbQpPmBatchO_anyC : (pbQpPmBatchO (GF := GF)).anyC = qpPmBatchAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.ProposerMessage_ClientBatch`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbQpPmBatchC_ownedOk
    (wp_SizeOwned : QpxProposerMessage_ClientBatch.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxProposerMessage_ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxProposerMessage_ClientBatch.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxProposerMessage_ClientBatch.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxProposerMessage_ClientBatch.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : QpxProposerMessage_ClientBatch.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbQpPmBatchC (GF := GF)) pbQpPmBatchO := by
  unfold PbOwnedOk
  simp only [pbQpPmBatchC_ty, pbQpPmBatchC_blank, pbQpPmBatchC_size, pbQpPmBatchC_decC, pbQpPmBatchO_ownC,
    pbQpPmBatchO_ownCFresh, pbQpPmBatchO_anyC, pbEncC_pbQpPmBatchC]
  try dsimp only [pbQpPmBatchO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : QpPmBatchC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val raxos.replica.src.ProposerMessage_ClientBatch) : IProp GF) ⊢ qpPmBatchAny l
    iintro H; unfold qpPmBatchAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : QpPmBatchC)
    unfold qpPmBatchOwnC qpPmBatchOwnP qpPmBatchAny
    iintro ⟨%sc, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : QpPmBatchC)
    unfold qpPmBatchOwnFresh qpPmBatchOwnC
    iintro ⟨%ss, %ps, H, -⟩
    iexists _, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : QpPmBatchC)
    show qpPmBatchOwnC (GF := GF) l c ⊢ ⌜(pbQpPmBatchC (GF := GF)).data.ufValid c⌝
    unfold qpPmBatchOwnC
    iintro ⟨%sc, %ss, %ps, H⟩
    ihave %Hu := qpPmBatchOwnP_valid l c sc ss ps $$ H
    ipureintro; exact (pbQpPmBatchC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : QpPmBatchC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmBatchOwnC at Hown
    icases Hown with ⟨%sc, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpPmBatchOwnFresh
    iexists ss, ps
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : QpPmBatchC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmBatchOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpPmBatchOwnFresh
    iexists ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : QpPmBatchC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmBatchOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    iunfold qpPmBatchOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX3, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, S, us, X1, SS, X3⟩
    simp only at hX1 hX3 hss hsc
    subst X1 X3 SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ss ps us c b bs true Hl0 hm hbs)
      $$ [$Hat $Sender $Id $Messages $HS $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Sender, Id, Messages, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbQpPmBatchC]
    iframe Hb' Hcap' Hkp
    unfold qpPmBatchOwnFresh qpPmBatchOwnP
    iexists ss, ps
    iframe Hsf
    iexists (raxos.replica.src.ProposerMessage_ClientBatch.mk st (cacheStore (qpPmBatchSize c)) us c.sender ss c.id)
    isplitl [state Sender Messages Id HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
    iframe Hks
    isplitl [HS]
    · iexists ds; iexact HS
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : QpPmBatchC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : QpPmBatchC)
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
    have hrt : ∀ c₀ : QpPmBatchC, (models_lab.pbcodec.utf8Valid c₀.id = true ∧ ∀ k ∈ c₀.msgs, models_lab.pbcodec.utf8Valid k.name = true) →
        (pbQpPmBatchC (GF := GF)).data.ufValid c₀ → bs = qpPmBatchEnc c₀ →
        qpPmBatchDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpPmBatchDecodeC_of_enc bs hbl c₀ ((pbQpPmBatchC_ufValid c₀).1 hu) hm he
    cases hc : qpPmBatchDecodeC bs with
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
        · simp only [pbQpPmBatchC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qpPmBatchDecodeC bs = some c
          exact hc
        · have := qpPmBatchDecodeC_size hc
          show qpPmBatchSize c ≤ 2 * bs.length
          omega
        · exact (pbQpPmBatchC_ufValid c).2 (qpPmBatchDecodeC_valid hc)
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

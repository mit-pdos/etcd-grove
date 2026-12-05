/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.ProposerMessage_Proposal`** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx4, `DecideResponse`'s files with `RecorderResponse.Proposal`'s scalars and strings before the elements, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for a nested type. The size-cache witness is `qpPmPropFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `qpPmPropDecodeC_enc`, the decoded size bound `qpPmPropDecodeC_size`
(`PbProposerMessage_ProposalWire.lean`). Closed in `PbProposerMessage_ProposalCodecOkLinked.lean`. Not registered (`pbModelOf`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelIsInit
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelIsNil
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelReset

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

theorem qpPmPropDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : QpPmPropC)
    (hu : qpPmPropUfValid c₀) (hm : qpPmPropMarshals c₀)
    (he : bs = qpPmPropEnc c₀) : qpPmPropDecodeC bs = some c₀ := by
  subst he
  have hl := qpPmPropEnc_length c₀
  exact qpPmPropDecodeC_enc c₀ hu hm (by omega)

theorem qpPmPropFresh_sub (l : Loc) (c : QpPmPropC) (ss : GoSlice) (ps : List Loc) :
    (l.[raxos.replica.src.ProposerMessage_Proposal, go!"ClientBatches"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗ qpPmPropFresh l c -∗
      qpPmPropSubFresh ps c := by
  unfold qpPmPropFresh
  iintro #HP #HS ⟨-, %ss', %ps', #HP', #HS', #Hsf⟩
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem qpPmPropOwnP_valid (l : Loc) (c : QpPmPropC) (sc : w32) (ss : GoSlice)
    (ps : List Loc) :
    qpPmPropOwnP (GF := GF) l c sc ss ps ⊢ ⌜qpPmPropUfValid c⌝ := by
  unfold qpPmPropOwnP
  iintro ⟨%v, -, %Hv, -, -, -, Hks, -⟩
  ihave %H2 := qpPmBatchesRoC_valid ps c.batches $$ Hks
  ipureintro; exact ⟨Hv.2.2, H2⟩

variable [package_sem : raxos.replica.src.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raxos.replica.src.ProposerMessage_Proposal`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbQpPmPropC_codecOk
    (wp_Size : QpxProposerMessage_Proposal.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : QpxProposerMessage_Proposal.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxProposerMessage_Proposal.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxProposerMessage_Proposal.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxProposerMessage_Proposal.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : QpxProposerMessage_Proposal.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbQpPmPropC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbQpPmPropC_ty, pbQpPmPropC_roC, pbQpPmPropC_blank, pbQpPmPropC_size]
  refine ⟨by go_type_set, by go_type_set, qpPmPropFresh,
    ⟨fun l c => qpPmPropFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpPmPropC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then qpPmPropFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : QpPmPropC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmPropRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpPmPropSubs at Hsubs
    icases Hsubs with ⟨%s1, %ss, %ps, #Hf, #HB1, #HP, #HS, #Hks⟩
    ihave #Hsf := qpPmPropFresh_sub l c ss ps $$ HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 ss ps us c b bs true Hl hm hbs)
      $$ [$Hat $Hf $HB1 $HP $HS $Hks $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpPmPropC)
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
  · intro l (c : QpPmPropC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : QpPmPropC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : qpPmPropAny (GF := GF) l $$ [Hl]
    · unfold qpPmPropAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpPmPropC, qpPmPropMarshals c₀ →
        (pbQpPmPropC (GF := GF)).data.ufValid c₀ → bs = qpPmPropEnc c₀ →
        qpPmPropDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpPmPropDecodeC_of_enc bs hbl c₀ ((pbQpPmPropC_ufValid c₀).1 hu) hm he
    cases hc : qpPmPropDecodeC bs with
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
      · simp only [pbQpPmPropC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show qpPmPropDecodeC bs = some c
        exact hc
      · have := qpPmPropDecodeC_size hc
        show qpPmPropSize c ≤ 2 * bs.length
        omega
      · exact (pbQpPmPropC_ufValid c).2 (qpPmPropDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : QpPmPropC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold qpPmPropRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := qpPmPropRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbQpPmPropC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbQpPmPropC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbQpPmPropO_ownC : (pbQpPmPropO (GF := GF)).ownC = qpPmPropOwnC := rfl
@[simp] theorem pbQpPmPropO_ownCFresh : (pbQpPmPropO (GF := GF)).ownCFresh = qpPmPropOwnFresh := rfl
@[simp] theorem pbQpPmPropO_anyC : (pbQpPmPropO (GF := GF)).anyC = qpPmPropAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.ProposerMessage_Proposal`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbQpPmPropC_ownedOk
    (wp_SizeOwned : QpxProposerMessage_Proposal.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxProposerMessage_Proposal.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxProposerMessage_Proposal.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxProposerMessage_Proposal.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxProposerMessage_Proposal.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : QpxProposerMessage_Proposal.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbQpPmPropC (GF := GF)) pbQpPmPropO := by
  unfold PbOwnedOk
  simp only [pbQpPmPropC_ty, pbQpPmPropC_blank, pbQpPmPropC_size, pbQpPmPropC_decC, pbQpPmPropO_ownC,
    pbQpPmPropO_ownCFresh, pbQpPmPropO_anyC, pbEncC_pbQpPmPropC]
  try dsimp only [pbQpPmPropO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : QpPmPropC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val raxos.replica.src.ProposerMessage_Proposal) : IProp GF) ⊢ qpPmPropAny l
    iintro H; unfold qpPmPropAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : QpPmPropC)
    unfold qpPmPropOwnC qpPmPropOwnP qpPmPropAny
    iintro ⟨%sc, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : QpPmPropC)
    unfold qpPmPropOwnFresh qpPmPropOwnC
    iintro ⟨%ss, %ps, H, -⟩
    iexists _, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : QpPmPropC)
    show qpPmPropOwnC (GF := GF) l c ⊢ ⌜(pbQpPmPropC (GF := GF)).data.ufValid c⌝
    unfold qpPmPropOwnC
    iintro ⟨%sc, %ss, %ps, H⟩
    ihave %Hu := qpPmPropOwnP_valid l c sc ss ps $$ H
    ipureintro; exact (pbQpPmPropC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : QpPmPropC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmPropOwnC at Hown
    icases Hown with ⟨%sc, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpPmPropOwnFresh
    iexists ss, ps
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : QpPmPropC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmPropOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpPmPropOwnFresh
    iexists ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : QpPmPropC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmPropOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    iunfold qpPmPropOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, %Hvs, ⟨%d1, HB1⟩, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hss, hsc, Huf⟩ := Hv
    obtain ⟨hX1, hX2, hX3⟩ := Hvs
    rcases sv with ⟨st, S, us, X1, X2, X3, IDS, SS⟩
    simp only at hss hsc hX1 hX2 hX3
    subst SS S X1 X2 X3
    iStructNamed Hl
    ihave Hf : qpPmPropFields (GF := GF) l (DFrac.own 1) IDS c $$ [Priority ProposerId ThreadId Ids]
    · unfold qpPmPropFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d1 ds du IDS ss ps us c b bs true Hl0 hm hbs)
      $$ [$Hat $Hf $HB1 $ClientBatches $HS $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Hf, HB1, ClientBatches, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iunfold qpPmPropFields at Hf
    icases Hf with ⟨Priority, ProposerId, ThreadId, Ids⟩
    iapply HΦ
    rw [pbEncC_pbQpPmPropC]
    iframe Hb' Hcap' Hkp
    unfold qpPmPropOwnFresh qpPmPropOwnP
    iexists ss, ps
    iframe Hsf
    iexists (raxos.replica.src.ProposerMessage_Proposal.mk st (cacheStore (qpPmPropSize c)) us c.priority
      c.proposerId c.threadId IDS ss)
    isplitl [state Priority ProposerId ThreadId Ids ClientBatches HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitl [HB1]
    · iexists d1; iexact HB1
    iframe Hks
    isplitl [HS]
    · iexists ds; iexact HS
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : QpPmPropC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : QpPmPropC)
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
    have hrt : ∀ c₀ : QpPmPropC, qpPmPropMarshals c₀ →
        (pbQpPmPropC (GF := GF)).data.ufValid c₀ → bs = qpPmPropEnc c₀ →
        qpPmPropDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpPmPropDecodeC_of_enc bs hbl c₀ ((pbQpPmPropC_ufValid c₀).1 hu) hm he
    cases hc : qpPmPropDecodeC bs with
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
        · simp only [pbQpPmPropC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qpPmPropDecodeC bs = some c
          exact hc
        · have := qpPmPropDecodeC_size hc
          show qpPmPropSize c ≤ 2 * bs.length
          omega
        · exact (pbQpPmPropC_ufValid c).2 (qpPmPropDecodeC_valid hc).1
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

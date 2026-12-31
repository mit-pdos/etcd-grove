/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.DecideResponse_ClientBatch`** (#37 S4 QuePaxa, 2026-12-04, Decisions' files renamed (from etcdserverpb.LeaseLeasesResponse's), by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for a nested type. The size-cache witness is `qpDrBatchFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `qpDrBatchDecodeC_enc`, the decoded size bound `qpDrBatchDecodeC_size`
(`PbDecideResponse_ClientBatchWire.lean`). Closed in `PbDecideResponse_ClientBatchCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch__PbModelIsInit
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch__PbModelIsNil
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch__PbModelReset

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

theorem qpDrBatchDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : QpDrBatchC)
    (hu : qpDrBatchUfValid c₀) (hm : (models_lab.pbcodec.utf8Valid c₀.id = true ∧ ∀ k ∈ c₀.msgs, models_lab.pbcodec.utf8Valid k.name = true))
    (he : bs = qpDrBatchEnc c₀) : qpDrBatchDecodeC bs = some c₀ := by
  subst he
  have hl := qpDrBatchEnc_length c₀
  exact qpDrBatchDecodeC_enc c₀ hu hm.2 hm.1 (by omega)

theorem qpDrBatchFresh_sub (l : Loc) (c : QpDrBatchC) (ss : GoSlice) (ps : List Loc) :
    (l.[raxos.replica.src.DecideResponse_ClientBatch, go!"Messages"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗ qpDrBatchFresh l c -∗
      qpDrBatchSubFresh ps c := by
  unfold qpDrBatchFresh
  iintro #HP #HS ⟨-, %ss', %ps', #HP', #HS', #Hsf⟩
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem qpDrBatchOwnP_valid (l : Loc) (c : QpDrBatchC) (sc : w32) (ss : GoSlice)
    (ps : List Loc) :
    qpDrBatchOwnP (GF := GF) l c sc ss ps ⊢ ⌜qpDrBatchUfValid c⌝ := by
  unfold qpDrBatchOwnP
  iintro ⟨%v, -, %Hv, -, Hks, -⟩
  ihave %H2 := qpDrSinglesRoC_valid ps c.msgs $$ Hks
  ipureintro; exact ⟨Hv.2.2.2.2, H2⟩

variable [package_sem : raxos.replica.src.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raxos.replica.src.DecideResponse_ClientBatch`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbQpDrBatchC_codecOk
    (wp_Size : QpxDecideResponse_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : QpxDecideResponse_ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecideResponse_ClientBatch.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxDecideResponse_ClientBatch.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxDecideResponse_ClientBatch.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : QpxDecideResponse_ClientBatch.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbQpDrBatchC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbQpDrBatchC_ty, pbQpDrBatchC_roC, pbQpDrBatchC_blank, pbQpDrBatchC_size]
  refine ⟨by go_type_set, by go_type_set, qpDrBatchFresh,
    ⟨fun l c => qpDrBatchFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpDrBatchC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then qpDrBatchFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : QpDrBatchC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDrBatchRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpDrBatchSubs at Hsubs
    icases Hsubs with ⟨%ss, %ps, #HSe, #HId, #HP, #HS, #Hks⟩
    ihave #Hsf := qpDrBatchFresh_sub l c ss ps $$ HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ss ps us c b bs true Hl hm hbs)
      $$ [$Hat $HSe $HId $HP $HS $Hks $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpDrBatchC)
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
  · intro l (c : QpDrBatchC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : QpDrBatchC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : qpDrBatchAny (GF := GF) l $$ [Hl]
    · unfold qpDrBatchAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpDrBatchC, (models_lab.pbcodec.utf8Valid c₀.id = true ∧ ∀ k ∈ c₀.msgs, models_lab.pbcodec.utf8Valid k.name = true) →
        (pbQpDrBatchC (GF := GF)).data.ufValid c₀ → bs = qpDrBatchEnc c₀ →
        qpDrBatchDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpDrBatchDecodeC_of_enc bs hbl c₀ ((pbQpDrBatchC_ufValid c₀).1 hu) hm he
    cases hc : qpDrBatchDecodeC bs with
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
      · simp only [pbQpDrBatchC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show qpDrBatchDecodeC bs = some c
        exact hc
      · have := qpDrBatchDecodeC_size hc
        show qpDrBatchSize c ≤ 2 * bs.length
        omega
      · exact (pbQpDrBatchC_ufValid c).2 (qpDrBatchDecodeC_valid hc)
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : QpDrBatchC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold qpDrBatchRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := qpDrBatchRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbQpDrBatchC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbQpDrBatchC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbQpDrBatchO_ownC : (pbQpDrBatchO (GF := GF)).ownC = qpDrBatchOwnC := rfl
@[simp] theorem pbQpDrBatchO_ownCFresh : (pbQpDrBatchO (GF := GF)).ownCFresh = qpDrBatchOwnFresh := rfl
@[simp] theorem pbQpDrBatchO_anyC : (pbQpDrBatchO (GF := GF)).anyC = qpDrBatchAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.DecideResponse_ClientBatch`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbQpDrBatchC_ownedOk
    (wp_SizeOwned : QpxDecideResponse_ClientBatch.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxDecideResponse_ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecideResponse_ClientBatch.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxDecideResponse_ClientBatch.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxDecideResponse_ClientBatch.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : QpxDecideResponse_ClientBatch.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbQpDrBatchC (GF := GF)) pbQpDrBatchO := by
  unfold PbOwnedOk
  simp only [pbQpDrBatchC_ty, pbQpDrBatchC_blank, pbQpDrBatchC_size, pbQpDrBatchC_decC, pbQpDrBatchO_ownC,
    pbQpDrBatchO_ownCFresh, pbQpDrBatchO_anyC, pbEncC_pbQpDrBatchC]
  try dsimp only [pbQpDrBatchO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : QpDrBatchC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val raxos.replica.src.DecideResponse_ClientBatch) : IProp GF) ⊢ qpDrBatchAny l
    iintro H; unfold qpDrBatchAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : QpDrBatchC)
    unfold qpDrBatchOwnC qpDrBatchOwnP qpDrBatchAny
    iintro ⟨%sc, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : QpDrBatchC)
    unfold qpDrBatchOwnFresh qpDrBatchOwnC
    iintro ⟨%ss, %ps, H, -⟩
    iexists _, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : QpDrBatchC)
    show qpDrBatchOwnC (GF := GF) l c ⊢ ⌜(pbQpDrBatchC (GF := GF)).data.ufValid c⌝
    unfold qpDrBatchOwnC
    iintro ⟨%sc, %ss, %ps, H⟩
    ihave %Hu := qpDrBatchOwnP_valid l c sc ss ps $$ H
    ipureintro; exact (pbQpDrBatchC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : QpDrBatchC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDrBatchOwnC at Hown
    icases Hown with ⟨%sc, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpDrBatchOwnFresh
    iexists ss, ps
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : QpDrBatchC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDrBatchOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpDrBatchOwnFresh
    iexists ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : QpDrBatchC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDrBatchOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    iunfold qpDrBatchOwnP at Hown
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
    rw [pbEncC_pbQpDrBatchC]
    iframe Hb' Hcap' Hkp
    unfold qpDrBatchOwnFresh qpDrBatchOwnP
    iexists ss, ps
    iframe Hsf
    iexists (raxos.replica.src.DecideResponse_ClientBatch.mk st (cacheStore (qpDrBatchSize c)) us c.sender ss c.id)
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
  · intro l (c : QpDrBatchC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : QpDrBatchC)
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
    have hrt : ∀ c₀ : QpDrBatchC, (models_lab.pbcodec.utf8Valid c₀.id = true ∧ ∀ k ∈ c₀.msgs, models_lab.pbcodec.utf8Valid k.name = true) →
        (pbQpDrBatchC (GF := GF)).data.ufValid c₀ → bs = qpDrBatchEnc c₀ →
        qpDrBatchDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpDrBatchDecodeC_of_enc bs hbl c₀ ((pbQpDrBatchC_ufValid c₀).1 hu) hm he
    cases hc : qpDrBatchDecodeC bs with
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
        · simp only [pbQpDrBatchC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qpDrBatchDecodeC bs = some c
          exact hc
        · have := qpDrBatchDecodeC_size hc
          show qpDrBatchSize c ≤ 2 * bs.length
          omega
        · exact (pbQpDrBatchC_ufValid c).2 (qpDrBatchDecodeC_valid hc)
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

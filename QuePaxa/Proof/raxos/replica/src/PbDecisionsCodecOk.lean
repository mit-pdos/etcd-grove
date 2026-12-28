/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.Decisions`** (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesResponse's files renamed, by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for a nested type. The size-cache witness is `qpDecsFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `qpDecsDecodeC_enc`, the decoded size bound `qpDecsDecodeC_size`
(`PbDecisionsWire.lean`). Closed in `PbDecisionsCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.Spec.raxos.replica.src.Decisions__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.Decisions__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.Decisions__PbModelIsInit
public import QuePaxa.Spec.raxos.replica.src.Decisions__PbModelIsNil
public import QuePaxa.Spec.raxos.replica.src.Decisions__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.Decisions__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.Decisions__PbModelReset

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

theorem qpDecsDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : QpDecsC)
    (hu : qpDecsUfValid c₀) (hm : (∀ k ∈ c₀.slots, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true))
    (he : bs = qpDecsEnc c₀) : qpDecsDecodeC bs = some c₀ := by
  subst he
  have hl := qpDecsEnc_length c₀
  exact qpDecsDecodeC_enc c₀ hu hm (by omega)

theorem qpDecsFresh_sub (l : Loc) (c : QpDecsC) (ss : GoSlice) (ps : List Loc) :
    (l.[raxos.replica.src.Decisions, go!"DecidedSlots"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗ qpDecsFresh l c -∗
      qpDecsSubFresh ps c := by
  unfold qpDecsFresh
  iintro #HP #HS ⟨-, %ss', %ps', #HP', #HS', #Hsf⟩
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem qpDecsOwnP_valid (l : Loc) (c : QpDecsC) (sc : w32) (ss : GoSlice)
    (ps : List Loc) :
    qpDecsOwnP (GF := GF) l c sc ss ps ⊢ ⌜qpDecsUfValid c⌝ := by
  unfold qpDecsOwnP
  iintro ⟨%v, -, %Hv, -, Hks, -⟩
  ihave %H2 := qpDecSlotsRoC_valid ps c.slots $$ Hks
  ipureintro; exact ⟨Hv.2.2, H2⟩

variable [package_sem : raxos.replica.src.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raxos.replica.src.Decisions`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbQpDecsC_codecOk
    (wp_Size : QpxDecisions.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : QpxDecisions.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecisions.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxDecisions.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxDecisions.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : QpxDecisions.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbQpDecsC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbQpDecsC_ty, pbQpDecsC_roC, pbQpDecsC_blank, pbQpDecsC_size]
  refine ⟨by go_type_set, by go_type_set, qpDecsFresh,
    ⟨fun l c => qpDecsFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpDecsC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then qpDecsFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : QpDecsC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecsRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpDecsSubs at Hsubs
    icases Hsubs with ⟨%ss, %ps, #HP, #HS, #Hks⟩
    ihave #Hsf := qpDecsFresh_sub l c ss ps $$ HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ss ps us c b bs true Hl hm hbs)
      $$ [$Hat $HP $HS $Hks $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpDecsC)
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
  · intro l (c : QpDecsC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : QpDecsC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : qpDecsAny (GF := GF) l $$ [Hl]
    · unfold qpDecsAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpDecsC, (∀ k ∈ c₀.slots, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true) →
        (pbQpDecsC (GF := GF)).data.ufValid c₀ → bs = qpDecsEnc c₀ →
        qpDecsDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpDecsDecodeC_of_enc bs hbl c₀ ((pbQpDecsC_ufValid c₀).1 hu) hm he
    cases hc : qpDecsDecodeC bs with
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
      · simp only [pbQpDecsC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show qpDecsDecodeC bs = some c
        exact hc
      · have := qpDecsDecodeC_size hc
        show qpDecsSize c ≤ 2 * bs.length
        omega
      · exact (pbQpDecsC_ufValid c).2 (qpDecsDecodeC_valid hc)
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : QpDecsC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold qpDecsRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := qpDecsRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbQpDecsC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbQpDecsC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbQpDecsO_ownC : (pbQpDecsO (GF := GF)).ownC = qpDecsOwnC := rfl
@[simp] theorem pbQpDecsO_ownCFresh : (pbQpDecsO (GF := GF)).ownCFresh = qpDecsOwnFresh := rfl
@[simp] theorem pbQpDecsO_anyC : (pbQpDecsO (GF := GF)).anyC = qpDecsAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.Decisions`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbQpDecsC_ownedOk
    (wp_SizeOwned : QpxDecisions.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxDecisions.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecisions.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxDecisions.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxDecisions.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : QpxDecisions.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbQpDecsC (GF := GF)) pbQpDecsO := by
  unfold PbOwnedOk
  simp only [pbQpDecsC_ty, pbQpDecsC_blank, pbQpDecsC_size, pbQpDecsC_decC, pbQpDecsO_ownC,
    pbQpDecsO_ownCFresh, pbQpDecsO_anyC, pbEncC_pbQpDecsC]
  try dsimp only [pbQpDecsO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : QpDecsC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val raxos.replica.src.Decisions) : IProp GF) ⊢ qpDecsAny l
    iintro H; unfold qpDecsAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : QpDecsC)
    unfold qpDecsOwnC qpDecsOwnP qpDecsAny
    iintro ⟨%sc, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : QpDecsC)
    unfold qpDecsOwnFresh qpDecsOwnC
    iintro ⟨%ss, %ps, H, -⟩
    iexists _, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : QpDecsC)
    show qpDecsOwnC (GF := GF) l c ⊢ ⌜(pbQpDecsC (GF := GF)).data.ufValid c⌝
    unfold qpDecsOwnC
    iintro ⟨%sc, %ss, %ps, H⟩
    ihave %Hu := qpDecsOwnP_valid l c sc ss ps $$ H
    ipureintro; exact (pbQpDecsC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : QpDecsC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecsOwnC at Hown
    icases Hown with ⟨%sc, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpDecsOwnFresh
    iexists ss, ps
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : QpDecsC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecsOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpDecsOwnFresh
    iexists ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : QpDecsC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecsOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    iunfold qpDecsOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, S, us, SS⟩
    simp only at hss hsc
    subst SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ss ps us c b bs true Hl0 hm hbs)
      $$ [$Hat $DecidedSlots $HS $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨DecidedSlots, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbQpDecsC]
    iframe Hb' Hcap' Hkp
    unfold qpDecsOwnFresh qpDecsOwnP
    iexists ss, ps
    iframe Hsf
    iexists (raxos.replica.src.Decisions.mk st (cacheStore (qpDecsSize c)) us ss)
    isplitl [state DecidedSlots HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    iframe Hks
    isplitl [HS]
    · iexists ds; iexact HS
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : QpDecsC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : QpDecsC)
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
    have hrt : ∀ c₀ : QpDecsC, (∀ k ∈ c₀.slots, ∀ s ∈ k.ids, models_lab.pbcodec.utf8Valid s = true) →
        (pbQpDecsC (GF := GF)).data.ufValid c₀ → bs = qpDecsEnc c₀ →
        qpDecsDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpDecsDecodeC_of_enc bs hbl c₀ ((pbQpDecsC_ufValid c₀).1 hu) hm he
    cases hc : qpDecsDecodeC bs with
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
        · simp only [pbQpDecsC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qpDecsDecodeC bs = some c
          exact hc
        · have := qpDecsDecodeC_size hc
          show qpDecsSize c ≤ 2 * bs.length
          omega
        · exact (pbQpDecsC_ufValid c).2 (qpDecsDecodeC_valid hc)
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

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.Decisions`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), and only a content that marshals. -/
theorem pbQpDecsC_exactOk
    (wp_Size : QpxDecisions.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : QpxDecisions.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxDecisions.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbQpDecsC (GF := GF)) pbQpDecsO
      (fun c => (pbQpDecsC (GF := GF)).data.marshals ((pbQpDecsC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbQpDecsC_ty, pbQpDecsC_roC, pbQpDecsO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : QpDecsC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : QpDecsC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecsOwnC at Hown
    icases Hown with ⟨%sc, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold qpDecsOwnC
    iexists sc', ss, ps
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : QpDecsC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecsRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpDecsSubs at Hsubs
    icases Hsubs with ⟨%ss, %ps, #HP, #HS, #Hks⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ss ps us c b bs true Hl)
      $$ [$Hat $HP $HS $Hks $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbQpDecsC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbQpDecsC_marshals c).2 hq
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : QpDecsC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecsOwnC at Hown
    icases Hown with ⟨%sc, %ss, %ps, Hown⟩
    iunfold qpDecsOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, S, us, SS⟩
    simp only at hss hsc
    subst SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ss ps us c b bs true Hl0)
      $$ [$Hat $DecidedSlots $HS $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨DecidedSlots, HS, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold qpDecsOwnC qpDecsOwnP
      iexists _, ss, ps
      iexists (raxos.replica.src.Decisions.mk st _ us ss)
      isplitl [state DecidedSlots HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      iframe Hks
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbQpDecsC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbQpDecsC_marshals c).2 hq

end proof

end EtcdGrove
end Perennial

/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.RangeStreamResponse`** (#101 item 7, by the S4.1 recipe, 2026-12-21):
as `CompactionResponse`'s (`PbCompactionResponseCodecOk.lean`), its sub-message a `RangeResponse`. The size-cache witness is `rangeStreamRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `rangeStreamRespDecodeC_enc`, the decoded size bound `rangeStreamRespDecodeC_size`
(`PbRangeStreamResponseWire.lean`). Closed in `PbRangeStreamResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Proof.google_golang_org.protobuf.proto.PbExactSeqOk
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelReset

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem rangeStreamRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : RangeStreamRespC)
    (hu : rangeStreamRespUfValid c₀) (he : bs = rangeStreamRespEnc c₀) : rangeStreamRespDecodeC bs = some c₀ := by
  subst he
  have hl := rangeStreamRespEnc_length c₀
  exact rangeStreamRespDecodeC_enc c₀ hu (by omega)

theorem rangeStreamRespFresh_sub (l : Loc) (c : RangeStreamRespC) (ph : Loc) :
    (l.[etcdserverpb.RangeStreamResponse, go!"RangeResponse"] ↦□ ph : IProp GF) -∗ rangeStreamRespFresh l c -∗
      rangeStreamRespSubFresh ph c := by
  unfold rangeStreamRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem rangeStreamRespOwnP_valid (l : Loc) (c : RangeStreamRespC) (sc : w32) (ph : Loc) :
    rangeStreamRespOwnP (GF := GF) l c sc ph ⊢ ⌜rangeStreamRespUfValid c⌝ := by
  unfold rangeStreamRespOwnP
  iintro ⟨%v, -, %Hv, Hh, -⟩
  ihave %H1 : ⌜∀ r, c.resp = some r → rangeRespUfValid r⌝ $$ [Hh]
  · cases hr : c.resp with
    | none => ipureintro; intro r e; cases e
    | some r =>
      simp only [optRangeResp]
      ihave %H := rangeRespRoC_valid _ r $$ Hh
      ipureintro; intro r' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2, H1⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.RangeStreamResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbRangeStreamRespC_codecOk
    (wp_Size : RangeStreamResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : RangeStreamResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : RangeStreamResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : RangeStreamResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : RangeStreamResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : RangeStreamResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbRangeStreamRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbRangeStreamRespC_ty, pbRangeStreamRespC_roC, pbRangeStreamRespC_blank, pbRangeStreamRespC_size]
  refine ⟨by go_type_set, by go_type_set, rangeStreamRespFresh,
    ⟨fun l c => rangeStreamRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : RangeStreamRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then rangeStreamRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : RangeStreamRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold rangeStreamRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold rangeStreamRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #Hh⟩
    ihave #Hsf := rangeStreamRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl hbs)
      $$ [$Hat $HH $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : RangeStreamRespC)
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
      ipureintro; first | rfl | exact fun _ => trivial | trivial
  -- PbModelIsInit()
  · intro l (c : RangeStreamRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : RangeStreamRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : rangeStreamRespAny (GF := GF) l $$ [Hl]
    · unfold rangeStreamRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : RangeStreamRespC, (pbRangeStreamRespC (GF := GF)).data.ufValid c₀ → bs = rangeStreamRespEnc c₀ →
        rangeStreamRespDecodeC bs = some c₀ := fun c₀ hu he =>
      rangeStreamRespDecodeC_of_enc bs hbl c₀ ((pbRangeStreamRespC_ufValid c₀).1 hu) he
    cases hc : rangeStreamRespDecodeC bs with
    | none =>
      simp only
      icases Hr with ⟨⟨%e, %Herr, -⟩, -⟩
      isplitr
      · ipureintro
        rintro ⟨c₀, -, hu, he⟩
        rw [hrt c₀ hu he] at hc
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
      · simp only [pbRangeStreamRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show rangeStreamRespDecodeC bs = some c
        exact hc
      · have := rangeStreamRespDecodeC_size hc
        show rangeStreamRespSize c ≤ 2 * bs.length
        omega
      · exact (pbRangeStreamRespC_ufValid c).2 (rangeStreamRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : RangeStreamRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold rangeStreamRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := rangeStreamRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbRangeStreamRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbRangeStreamRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbRangeStreamRespO_ownC : (pbRangeStreamRespO (GF := GF)).ownC = rangeStreamRespOwnC := rfl
@[simp] theorem pbRangeStreamRespO_ownCFresh : (pbRangeStreamRespO (GF := GF)).ownCFresh = rangeStreamRespOwnFresh := rfl
@[simp] theorem pbRangeStreamRespO_anyC : (pbRangeStreamRespO (GF := GF)).anyC = rangeStreamRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.RangeStreamResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbRangeStreamRespC_ownedOk
    (wp_SizeOwned : RangeStreamResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : RangeStreamResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : RangeStreamResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : RangeStreamResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : RangeStreamResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : RangeStreamResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbRangeStreamRespC (GF := GF)) pbRangeStreamRespO := by
  unfold PbOwnedOk
  simp only [pbRangeStreamRespC_ty, pbRangeStreamRespC_blank, pbRangeStreamRespC_size, pbRangeStreamRespC_decC, pbRangeStreamRespO_ownC,
    pbRangeStreamRespO_ownCFresh, pbRangeStreamRespO_anyC, pbEncC_pbRangeStreamRespC]
  try dsimp only [pbRangeStreamRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : RangeStreamRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.RangeStreamResponse) : IProp GF) ⊢ rangeStreamRespAny l
    iintro H; unfold rangeStreamRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : RangeStreamRespC)
    unfold rangeStreamRespOwnC rangeStreamRespOwnP rangeStreamRespAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : RangeStreamRespC)
    unfold rangeStreamRespOwnFresh rangeStreamRespOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : RangeStreamRespC)
    show rangeStreamRespOwnC (GF := GF) l c ⊢ ⌜(pbRangeStreamRespC (GF := GF)).data.ufValid c⌝
    unfold rangeStreamRespOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := rangeStreamRespOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbRangeStreamRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : RangeStreamRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold rangeStreamRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold rangeStreamRespOwnFresh
    iexists ph
    iframe Hown
    iexact Hsf
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : RangeStreamRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold rangeStreamRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; intro _; first | rfl | trivial)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold rangeStreamRespOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : RangeStreamRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold rangeStreamRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold rangeStreamRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, us, S⟩
    simp only at hph hsc
    subst PH S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0 hbs)
      $$ [$Hat $RangeResponse $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨RangeResponse, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbRangeStreamRespC]
    iframe Hb' Hcap' Hkp
    unfold rangeStreamRespOwnFresh rangeStreamRespOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.RangeStreamResponse.mk st ph us (cacheStore (rangeStreamRespSize c)))
    isplitl [state RangeResponse HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    iframe Hh
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : RangeStreamRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : RangeStreamRespC)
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
    have hrt : ∀ c₀ : RangeStreamRespC, (pbRangeStreamRespC (GF := GF)).data.ufValid c₀ → bs = rangeStreamRespEnc c₀ →
        rangeStreamRespDecodeC bs = some c₀ := fun c₀ hu he =>
      rangeStreamRespDecodeC_of_enc bs hbl c₀ ((pbRangeStreamRespC_ufValid c₀).1 hu) he
    cases hc : rangeStreamRespDecodeC bs with
    | none =>
      simp only
      icases Hr with ⟨⟨%e, %Herr, -⟩, Hany⟩
      isplitr
      · ipureintro
        rintro ⟨c₀, -, hu, he⟩
        rw [hrt c₀ hu he] at hc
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
        · simp only [pbRangeStreamRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show rangeStreamRespDecodeC bs = some c
          exact hc
        · have := rangeStreamRespDecodeC_size hc
          show rangeStreamRespSize c ≤ 2 * bs.length
          omega
        · exact (pbRangeStreamRespC_ufValid c).2 (rangeStreamRespDecodeC_valid hc)
        · intro c₀ _ hu he
          rw [hrt c₀ hu he] at hc
          cases hc; rfl
      · iintro %h; exact absurd Herr h
  -- PbModelReset() of an owned message in any state
  · intro l
    wp_start_folded as Hany
    wp_apply (wp_Reset l) $$ [$Hany]
    iapply HΦ
    try iframe

/-- An owned `*RangeStreamResponse` as its uncached `PbModelSize` leaves it, at every size: the cache `cacheStore` of the size
when it fits an `int`, its sub-messages' witnesses guarded (`rangeStreamRespSubFresh`). -/
def rangeStreamRespOwnSized (l : Loc) (c : RangeStreamRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc), rangeStreamRespOwnP l c sc ph ∗
    ⌜rangeStreamRespSize c < 2 ^ 63 → sc = cacheStore (rangeStreamRespSize c)⌝ ∗ rangeStreamRespSubFresh ph c)

/-- A held `*RangeStreamResponse` as `PbModelSize(false)` leaves it (`PbExactSeqOk`'s state). -/
def rangeStreamRespSized : PbHold → Loc → RangeStreamRespC → IProp GF
  | .own, l, c => rangeStreamRespOwnSized l c
  | .frozen, l, c => iprop(rangeStreamRespRoC l c ∗ rangeStreamRespFresh l c)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.RangeStreamResponse`'s generated marshal writes the content's encoding at every size**
(`PbExactSeqOk`). -/
theorem pbRangeStreamRespC_exactSeqOk
    (wp_Size : RangeStreamResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : RangeStreamResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : RangeStreamResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactSeqOk (pbRangeStreamRespC (GF := GF)) pbRangeStreamRespO (fun _ => True) := by
  refine ⟨rangeStreamRespSized, ?_, ?_, ?_, ?_⟩ <;> rintro (_ | _) l (c : RangeStreamRespC) <;>
    simp only [pbHeld, rangeStreamRespSized, pbRangeStreamRespC_ty, pbRangeStreamRespC_roC, pbRangeStreamRespO_ownC,
      pbEncC_pbRangeStreamRespC]
  -- it is the message
  · unfold rangeStreamRespOwnSized rangeStreamRespOwnC
    iintro ⟨%sc, %ph, H, -⟩
    iexists sc, ph; iexact H
  · iintro ⟨H, -⟩; iexact H
  -- PbModelSize(false), owned
  · wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold rangeStreamRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold rangeStreamRespOwnSized
    iexists sc', ph
    iframe Hown Hsf
    ipureintro; exact fun h => (Hn h).2
  -- PbModelSize(false), frozen
  · wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n ⟨-, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    iframe Hro
    iapply Hfr
    ipureintro; first | rfl | trivial
  -- PbModelSize(true), owned
  · wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold rangeStreamRespOwnSized at Hown
    icases Hown with ⟨%sc, %ph, Hown, %Hsc, #Hsf⟩
    wp_apply (wp_SizeOwned l c sc ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; exact Hsc)
    iapply HΦ
    unfold rangeStreamRespOwnSized
    iexists sc', ph
    iframe Hown Hsf
    ipureintro; exact fun h => (Hn h).2
  -- PbModelSize(true), frozen
  · wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then rangeStreamRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n -
    iapply HΦ
    iframe Hro Hfr
  -- PbModelAppend(b, true), owned
  · intro b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold rangeStreamRespOwnSized at Hown
    icases Hown with ⟨%sc, %ph, Hown, -, #Hsf⟩
    iunfold rangeStreamRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, us, S⟩
    simp only at hph hsc
    subst PH S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0)
      $$ [$Hat $RangeResponse $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨RangeResponse, HU, HUs, Hr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hr]
    · unfold rangeStreamRespOwnC rangeStreamRespOwnP
      iexists sc, ph
      iexists (etcdserverpb.RangeStreamResponse.mk st ph us sc)
      isplitl [state RangeResponse HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      iframe Hh
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb, Hcap⟩ := Hr $$ %He
    iframe
    try (ipureintro; trivial)
  -- PbModelAppend(b, true), frozen
  · intro b bs
    wp_start_folded as ⟨⟨#Hro, #Hfr⟩, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave #Hro' := Hro
    iunfold rangeStreamRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold rangeStreamRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #Hh⟩
    ihave #Hsf := rangeStreamRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl)
      $$ [$Hat $HH $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, Hr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe Hro'
    iintro %He
    ihave ⟨Hb, Hcap⟩ := Hr $$ %He
    iframe
    try (ipureintro; trivial)

end proof

end EtcdGrove
end Perennial

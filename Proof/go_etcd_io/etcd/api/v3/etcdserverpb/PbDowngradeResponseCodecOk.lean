/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DowngradeResponse`** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), as `CompactionResponse`'s, with the first proto3 string: a message **marshals**
iff its `Version` is valid UTF-8 (`pbDowngradeRespC_marshals`), which the append contracts and the round trip
take. The size-cache witness is `downgradeRespFresh` (the level's flag and its sub-message's witness); the
owned message holds a frozen sub-message (s4-design amendment 1); the round trip `downgradeRespDecodeC_enc`,
the decoded size bound `downgradeRespDecodeC_size` (`PbDowngradeResponseWire.lean`). Closed in `PbDowngradeResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelReset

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

theorem downgradeRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : DowngradeRespC)
    (hu : downgradeRespUfValid c₀) (hm : models_lab.pbcodec.utf8Valid c₀.version = true)
    (he : bs = downgradeRespEnc c₀) : downgradeRespDecodeC bs = some c₀ := by
  subst he
  have hl := downgradeRespEnc_length c₀
  exact downgradeRespDecodeC_enc c₀ hu hm (by omega)

theorem downgradeRespFresh_sub (l : Loc) (c : DowngradeRespC) (ph : Loc) :
    (l.[etcdserverpb.DowngradeResponse, go!"Header"] ↦□ ph : IProp GF) -∗ downgradeRespFresh l c -∗
      downgradeRespSubFresh ph c := by
  unfold downgradeRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem downgradeRespOwnP_valid (l : Loc) (c : DowngradeRespC) (sc : w32) (ph : Loc) :
    downgradeRespOwnP (GF := GF) l c sc ph ⊢ ⌜downgradeRespUfValid c⌝ := by
  unfold downgradeRespOwnP
  iintro ⟨%v, -, %Hv, Hh, -⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2, H1⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.DowngradeResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbDowngradeRespC_codecOk
    (wp_Size : DowngradeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : DowngradeResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : DowngradeResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : DowngradeResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : DowngradeResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : DowngradeResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbDowngradeRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbDowngradeRespC_ty, pbDowngradeRespC_roC, pbDowngradeRespC_blank, pbDowngradeRespC_size]
  refine ⟨by go_type_set, by go_type_set, downgradeRespFresh,
    ⟨fun l c => downgradeRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : DowngradeRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then downgradeRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : DowngradeRespC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold downgradeRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold downgradeRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #HE, #Hh⟩
    ihave #Hsf := downgradeRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl hm hbs)
      $$ [$Hat $HH $HE $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : DowngradeRespC)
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
  · intro l (c : DowngradeRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : DowngradeRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : downgradeRespAny (GF := GF) l $$ [Hl]
    · unfold downgradeRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : DowngradeRespC, models_lab.pbcodec.utf8Valid c₀.version = true →
        (pbDowngradeRespC (GF := GF)).data.ufValid c₀ → bs = downgradeRespEnc c₀ →
        downgradeRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      downgradeRespDecodeC_of_enc bs hbl c₀ ((pbDowngradeRespC_ufValid c₀).1 hu) hm he
    cases hc : downgradeRespDecodeC bs with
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
      · simp only [pbDowngradeRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show downgradeRespDecodeC bs = some c
        exact hc
      · have := downgradeRespDecodeC_size hc
        show downgradeRespSize c ≤ 2 * bs.length
        omega
      · exact (pbDowngradeRespC_ufValid c).2 (downgradeRespDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : DowngradeRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold downgradeRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := downgradeRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbDowngradeRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbDowngradeRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbDowngradeRespO_ownC : (pbDowngradeRespO (GF := GF)).ownC = downgradeRespOwnC := rfl
@[simp] theorem pbDowngradeRespO_ownCFresh : (pbDowngradeRespO (GF := GF)).ownCFresh = downgradeRespOwnFresh := rfl
@[simp] theorem pbDowngradeRespO_anyC : (pbDowngradeRespO (GF := GF)).anyC = downgradeRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.DowngradeResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbDowngradeRespC_ownedOk
    (wp_SizeOwned : DowngradeResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : DowngradeResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : DowngradeResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : DowngradeResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : DowngradeResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : DowngradeResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbDowngradeRespC (GF := GF)) pbDowngradeRespO := by
  unfold PbOwnedOk
  simp only [pbDowngradeRespC_ty, pbDowngradeRespC_blank, pbDowngradeRespC_size, pbDowngradeRespC_decC, pbDowngradeRespO_ownC,
    pbDowngradeRespO_ownCFresh, pbDowngradeRespO_anyC, pbEncC_pbDowngradeRespC]
  try dsimp only [pbDowngradeRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : DowngradeRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.DowngradeResponse) : IProp GF) ⊢ downgradeRespAny l
    iintro H; unfold downgradeRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : DowngradeRespC)
    unfold downgradeRespOwnC downgradeRespOwnP downgradeRespAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : DowngradeRespC)
    unfold downgradeRespOwnFresh downgradeRespOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : DowngradeRespC)
    show downgradeRespOwnC (GF := GF) l c ⊢ ⌜(pbDowngradeRespC (GF := GF)).data.ufValid c⌝
    unfold downgradeRespOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := downgradeRespOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbDowngradeRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : DowngradeRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold downgradeRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold downgradeRespOwnFresh
    iexists ph
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : DowngradeRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold downgradeRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold downgradeRespOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : DowngradeRespC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold downgradeRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold downgradeRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, her, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, ERv, us, S⟩
    simp only at hph her hsc
    subst PH ERv S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0 hm hbs)
      $$ [$Hat $Header $Version $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, Version, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbDowngradeRespC]
    iframe Hb' Hcap' Hkp
    unfold downgradeRespOwnFresh downgradeRespOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.DowngradeResponse.mk st ph c.version us (cacheStore (downgradeRespSize c)))
    isplitl [state Header Version HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
    iframe Hh
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : DowngradeRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : DowngradeRespC)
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
    have hrt : ∀ c₀ : DowngradeRespC, models_lab.pbcodec.utf8Valid c₀.version = true →
        (pbDowngradeRespC (GF := GF)).data.ufValid c₀ → bs = downgradeRespEnc c₀ →
        downgradeRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      downgradeRespDecodeC_of_enc bs hbl c₀ ((pbDowngradeRespC_ufValid c₀).1 hu) hm he
    cases hc : downgradeRespDecodeC bs with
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
        · simp only [pbDowngradeRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show downgradeRespDecodeC bs = some c
          exact hc
        · have := downgradeRespDecodeC_size hc
          show downgradeRespSize c ≤ 2 * bs.length
          omega
        · exact (pbDowngradeRespC_ufValid c).2 (downgradeRespDecodeC_valid hc).1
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
/-- **`etcdserverpb.DowngradeResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); a nil error only for a
content that marshals. -/
theorem pbDowngradeRespC_exactOk
    (wp_Size : DowngradeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : DowngradeResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : DowngradeResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbDowngradeRespC (GF := GF)) pbDowngradeRespO
      (fun c => (pbDowngradeRespC (GF := GF)).data.marshals ((pbDowngradeRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbDowngradeRespC_ty, pbDowngradeRespC_roC, pbDowngradeRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : DowngradeRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : DowngradeRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold downgradeRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold downgradeRespOwnC
    iexists sc', ph
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : DowngradeRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold downgradeRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold downgradeRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #HE, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl)
      $$ [$Hat $HH $HE $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbDowngradeRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbDowngradeRespC_marshals c).2 hq
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : DowngradeRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold downgradeRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    iunfold downgradeRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, her, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, ERv, us, S⟩
    simp only at hph her hsc
    subst PH ERv S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0)
      $$ [$Hat $Header $Version $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, Version, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold downgradeRespOwnC downgradeRespOwnP
      iexists _, ph
      iexists (etcdserverpb.DowngradeResponse.mk st ph c.version us _)
      isplitl [state Header Version HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
      iframe Hh
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbDowngradeRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbDowngradeRespC_marshals c).2 hq

end proof

end EtcdGrove
end Perennial

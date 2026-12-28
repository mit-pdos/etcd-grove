/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MoveLeaderResponse`** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for the first nested type. The size-cache witness is `moveLeaderRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `moveLeaderRespDecodeC_enc`, the decoded size bound `moveLeaderRespDecodeC_size`
(`PbMoveLeaderResponseWire.lean`). Closed in `PbMoveLeaderResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelReset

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

theorem moveLeaderRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : MoveLeaderRespC)
    (hu : moveLeaderRespUfValid c₀) (he : bs = moveLeaderRespEnc c₀) : moveLeaderRespDecodeC bs = some c₀ := by
  subst he
  have hl := moveLeaderRespEnc_length c₀
  exact moveLeaderRespDecodeC_enc c₀ hu (by omega)

theorem moveLeaderRespFresh_sub (l : Loc) (c : MoveLeaderRespC) (ph : Loc) :
    (l.[etcdserverpb.MoveLeaderResponse, go!"Header"] ↦□ ph : IProp GF) -∗ moveLeaderRespFresh l c -∗
      moveLeaderRespSubFresh ph c := by
  unfold moveLeaderRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem moveLeaderRespOwnP_valid (l : Loc) (c : MoveLeaderRespC) (sc : w32) (ph : Loc) :
    moveLeaderRespOwnP (GF := GF) l c sc ph ⊢ ⌜moveLeaderRespUfValid c⌝ := by
  unfold moveLeaderRespOwnP
  iintro ⟨%v, -, %Hv, Hh, -⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2, H1⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.MoveLeaderResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbMoveLeaderRespC_codecOk
    (wp_Size : MoveLeaderResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : MoveLeaderResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : MoveLeaderResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : MoveLeaderResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : MoveLeaderResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : MoveLeaderResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbMoveLeaderRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbMoveLeaderRespC_ty, pbMoveLeaderRespC_roC, pbMoveLeaderRespC_blank, pbMoveLeaderRespC_size]
  refine ⟨by go_type_set, by go_type_set, moveLeaderRespFresh,
    ⟨fun l c => moveLeaderRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : MoveLeaderRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then moveLeaderRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : MoveLeaderRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold moveLeaderRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold moveLeaderRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #Hh⟩
    ihave #Hsf := moveLeaderRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl hbs)
      $$ [$Hat $HH $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : MoveLeaderRespC)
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
  · intro l (c : MoveLeaderRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : MoveLeaderRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : moveLeaderRespAny (GF := GF) l $$ [Hl]
    · unfold moveLeaderRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : MoveLeaderRespC, (pbMoveLeaderRespC (GF := GF)).data.ufValid c₀ → bs = moveLeaderRespEnc c₀ →
        moveLeaderRespDecodeC bs = some c₀ := fun c₀ hu he =>
      moveLeaderRespDecodeC_of_enc bs hbl c₀ ((pbMoveLeaderRespC_ufValid c₀).1 hu) he
    cases hc : moveLeaderRespDecodeC bs with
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
      · simp only [pbMoveLeaderRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show moveLeaderRespDecodeC bs = some c
        exact hc
      · have := moveLeaderRespDecodeC_size hc
        show moveLeaderRespSize c ≤ 2 * bs.length
        omega
      · exact (pbMoveLeaderRespC_ufValid c).2 (moveLeaderRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : MoveLeaderRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold moveLeaderRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := moveLeaderRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbMoveLeaderRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbMoveLeaderRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbMoveLeaderRespO_ownC : (pbMoveLeaderRespO (GF := GF)).ownC = moveLeaderRespOwnC := rfl
@[simp] theorem pbMoveLeaderRespO_ownCFresh : (pbMoveLeaderRespO (GF := GF)).ownCFresh = moveLeaderRespOwnFresh := rfl
@[simp] theorem pbMoveLeaderRespO_anyC : (pbMoveLeaderRespO (GF := GF)).anyC = moveLeaderRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.MoveLeaderResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbMoveLeaderRespC_ownedOk
    (wp_SizeOwned : MoveLeaderResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : MoveLeaderResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : MoveLeaderResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : MoveLeaderResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : MoveLeaderResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : MoveLeaderResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbMoveLeaderRespC (GF := GF)) pbMoveLeaderRespO := by
  unfold PbOwnedOk
  simp only [pbMoveLeaderRespC_ty, pbMoveLeaderRespC_blank, pbMoveLeaderRespC_size, pbMoveLeaderRespC_decC, pbMoveLeaderRespO_ownC,
    pbMoveLeaderRespO_ownCFresh, pbMoveLeaderRespO_anyC, pbEncC_pbMoveLeaderRespC]
  try dsimp only [pbMoveLeaderRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : MoveLeaderRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.MoveLeaderResponse) : IProp GF) ⊢ moveLeaderRespAny l
    iintro H; unfold moveLeaderRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : MoveLeaderRespC)
    unfold moveLeaderRespOwnC moveLeaderRespOwnP moveLeaderRespAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : MoveLeaderRespC)
    unfold moveLeaderRespOwnFresh moveLeaderRespOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : MoveLeaderRespC)
    show moveLeaderRespOwnC (GF := GF) l c ⊢ ⌜(pbMoveLeaderRespC (GF := GF)).data.ufValid c⌝
    unfold moveLeaderRespOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := moveLeaderRespOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbMoveLeaderRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : MoveLeaderRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold moveLeaderRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold moveLeaderRespOwnFresh
    iexists ph
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : MoveLeaderRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold moveLeaderRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold moveLeaderRespOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : MoveLeaderRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold moveLeaderRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold moveLeaderRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, us, S⟩
    simp only at hph hsc
    subst PH S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0 hbs)
      $$ [$Hat $Header $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbMoveLeaderRespC]
    iframe Hb' Hcap' Hkp
    unfold moveLeaderRespOwnFresh moveLeaderRespOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.MoveLeaderResponse.mk st ph us (cacheStore (moveLeaderRespSize c)))
    isplitl [state Header HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    iframe Hh
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : MoveLeaderRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : MoveLeaderRespC)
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
    have hrt : ∀ c₀ : MoveLeaderRespC, (pbMoveLeaderRespC (GF := GF)).data.ufValid c₀ → bs = moveLeaderRespEnc c₀ →
        moveLeaderRespDecodeC bs = some c₀ := fun c₀ hu he =>
      moveLeaderRespDecodeC_of_enc bs hbl c₀ ((pbMoveLeaderRespC_ufValid c₀).1 hu) he
    cases hc : moveLeaderRespDecodeC bs with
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
        · simp only [pbMoveLeaderRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show moveLeaderRespDecodeC bs = some c
          exact hc
        · have := moveLeaderRespDecodeC_size hc
          show moveLeaderRespSize c ≤ 2 * bs.length
          omega
        · exact (pbMoveLeaderRespC_ufValid c).2 (moveLeaderRespDecodeC_valid hc)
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

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.MoveLeaderResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbMoveLeaderRespC_exactOk
    (wp_Size : MoveLeaderResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : MoveLeaderResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : MoveLeaderResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbMoveLeaderRespC (GF := GF)) pbMoveLeaderRespO
      (fun c => (pbMoveLeaderRespC (GF := GF)).data.marshals ((pbMoveLeaderRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbMoveLeaderRespC_ty, pbMoveLeaderRespC_roC, pbMoveLeaderRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : MoveLeaderRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : MoveLeaderRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold moveLeaderRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold moveLeaderRespOwnC
    iexists sc', ph
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : MoveLeaderRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold moveLeaderRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold moveLeaderRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl)
      $$ [$Hat $HH $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbMoveLeaderRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : MoveLeaderRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold moveLeaderRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    iunfold moveLeaderRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, us, S⟩
    simp only at hph hsc
    subst PH S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0)
      $$ [$Hat $Header $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold moveLeaderRespOwnC moveLeaderRespOwnP
      iexists _, ph
      iexists (etcdserverpb.MoveLeaderResponse.mk st ph us _)
      isplitl [state Header HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      iframe Hh
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbMoveLeaderRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

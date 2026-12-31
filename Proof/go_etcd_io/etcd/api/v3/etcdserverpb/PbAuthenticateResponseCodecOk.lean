/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthenticateResponse`** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), as `CompactionResponse`'s, with the first proto3 string: a message **marshals**
iff its `Token` is valid UTF-8 (`pbAuthenticateRespC_marshals`), which the append contracts and the round trip
take. The size-cache witness is `authenticateRespFresh` (the level's flag and its sub-message's witness); the
owned message holds a frozen sub-message (s4-design amendment 1); the round trip `authenticateRespDecodeC_enc`,
the decoded size bound `authenticateRespDecodeC_size` (`PbAuthenticateResponseWire.lean`). Closed in `PbAuthenticateResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelReset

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

theorem authenticateRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthenticateRespC)
    (hu : authenticateRespUfValid c₀) (hm : models_lab.pbcodec.utf8Valid c₀.token = true)
    (he : bs = authenticateRespEnc c₀) : authenticateRespDecodeC bs = some c₀ := by
  subst he
  have hl := authenticateRespEnc_length c₀
  exact authenticateRespDecodeC_enc c₀ hu hm (by omega)

theorem authenticateRespFresh_sub (l : Loc) (c : AuthenticateRespC) (ph : Loc) :
    (l.[etcdserverpb.AuthenticateResponse, go!"Header"] ↦□ ph : IProp GF) -∗ authenticateRespFresh l c -∗
      authenticateRespSubFresh ph c := by
  unfold authenticateRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem authenticateRespOwnP_valid (l : Loc) (c : AuthenticateRespC) (sc : w32) (ph : Loc) :
    authenticateRespOwnP (GF := GF) l c sc ph ⊢ ⌜authenticateRespUfValid c⌝ := by
  unfold authenticateRespOwnP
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
/-- **`etcdserverpb.AuthenticateResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthenticateRespC_codecOk
    (wp_Size : AuthenticateResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthenticateResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthenticateResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthenticateResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthenticateResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthenticateResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthenticateRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthenticateRespC_ty, pbAuthenticateRespC_roC, pbAuthenticateRespC_blank, pbAuthenticateRespC_size]
  refine ⟨by go_type_set, by go_type_set, authenticateRespFresh,
    ⟨fun l c => authenticateRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthenticateRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authenticateRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthenticateRespC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authenticateRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authenticateRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #HE, #Hh⟩
    ihave #Hsf := authenticateRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl hm hbs)
      $$ [$Hat $HH $HE $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthenticateRespC)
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
  · intro l (c : AuthenticateRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthenticateRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authenticateRespAny (GF := GF) l $$ [Hl]
    · unfold authenticateRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthenticateRespC, models_lab.pbcodec.utf8Valid c₀.token = true →
        (pbAuthenticateRespC (GF := GF)).data.ufValid c₀ → bs = authenticateRespEnc c₀ →
        authenticateRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authenticateRespDecodeC_of_enc bs hbl c₀ ((pbAuthenticateRespC_ufValid c₀).1 hu) hm he
    cases hc : authenticateRespDecodeC bs with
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
      · simp only [pbAuthenticateRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authenticateRespDecodeC bs = some c
        exact hc
      · have := authenticateRespDecodeC_size hc
        show authenticateRespSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthenticateRespC_ufValid c).2 (authenticateRespDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthenticateRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold authenticateRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := authenticateRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbAuthenticateRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthenticateRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthenticateRespO_ownC : (pbAuthenticateRespO (GF := GF)).ownC = authenticateRespOwnC := rfl
@[simp] theorem pbAuthenticateRespO_ownCFresh : (pbAuthenticateRespO (GF := GF)).ownCFresh = authenticateRespOwnFresh := rfl
@[simp] theorem pbAuthenticateRespO_anyC : (pbAuthenticateRespO (GF := GF)).anyC = authenticateRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthenticateResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthenticateRespC_ownedOk
    (wp_SizeOwned : AuthenticateResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthenticateResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthenticateResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthenticateResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthenticateResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthenticateResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthenticateRespC (GF := GF)) pbAuthenticateRespO := by
  unfold PbOwnedOk
  simp only [pbAuthenticateRespC_ty, pbAuthenticateRespC_blank, pbAuthenticateRespC_size, pbAuthenticateRespC_decC, pbAuthenticateRespO_ownC,
    pbAuthenticateRespO_ownCFresh, pbAuthenticateRespO_anyC, pbEncC_pbAuthenticateRespC]
  try dsimp only [pbAuthenticateRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthenticateRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthenticateResponse) : IProp GF) ⊢ authenticateRespAny l
    iintro H; unfold authenticateRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthenticateRespC)
    unfold authenticateRespOwnC authenticateRespOwnP authenticateRespAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthenticateRespC)
    unfold authenticateRespOwnFresh authenticateRespOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthenticateRespC)
    show authenticateRespOwnC (GF := GF) l c ⊢ ⌜(pbAuthenticateRespC (GF := GF)).data.ufValid c⌝
    unfold authenticateRespOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := authenticateRespOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbAuthenticateRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthenticateRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authenticateRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authenticateRespOwnFresh
    iexists ph
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthenticateRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authenticateRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authenticateRespOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : AuthenticateRespC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authenticateRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold authenticateRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, her, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, ERv, us, S⟩
    simp only at hph her hsc
    subst PH ERv S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0 hm hbs)
      $$ [$Hat $Header $Token $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, Token, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbAuthenticateRespC]
    iframe Hb' Hcap' Hkp
    unfold authenticateRespOwnFresh authenticateRespOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.AuthenticateResponse.mk st ph c.token us (cacheStore (authenticateRespSize c)))
    isplitl [state Header Token HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
    iframe Hh
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthenticateRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthenticateRespC)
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
    have hrt : ∀ c₀ : AuthenticateRespC, models_lab.pbcodec.utf8Valid c₀.token = true →
        (pbAuthenticateRespC (GF := GF)).data.ufValid c₀ → bs = authenticateRespEnc c₀ →
        authenticateRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authenticateRespDecodeC_of_enc bs hbl c₀ ((pbAuthenticateRespC_ufValid c₀).1 hu) hm he
    cases hc : authenticateRespDecodeC bs with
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
        · simp only [pbAuthenticateRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authenticateRespDecodeC bs = some c
          exact hc
        · have := authenticateRespDecodeC_size hc
          show authenticateRespSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthenticateRespC_ufValid c).2 (authenticateRespDecodeC_valid hc).1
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
/-- **`etcdserverpb.AuthenticateResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); a nil error only for a
content that marshals. -/
theorem pbAuthenticateRespC_exactOk
    (wp_Size : AuthenticateResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthenticateResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthenticateResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthenticateRespC (GF := GF)) pbAuthenticateRespO
      (fun c => (pbAuthenticateRespC (GF := GF)).data.marshals ((pbAuthenticateRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthenticateRespC_ty, pbAuthenticateRespC_roC, pbAuthenticateRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthenticateRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthenticateRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authenticateRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold authenticateRespOwnC
    iexists sc', ph
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthenticateRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authenticateRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authenticateRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #HE, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl)
      $$ [$Hat $HH $HE $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbAuthenticateRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbAuthenticateRespC_marshals c).2 hq
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthenticateRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authenticateRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    iunfold authenticateRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, her, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, ERv, us, S⟩
    simp only at hph her hsc
    subst PH ERv S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0)
      $$ [$Hat $Header $Token $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, Token, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold authenticateRespOwnC authenticateRespOwnP
      iexists _, ph
      iexists (etcdserverpb.AuthenticateResponse.mk st ph c.token us _)
      isplitl [state Header Token HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
      iframe Hh
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbAuthenticateRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbAuthenticateRespC_marshals c).2 hq

end proof

end EtcdGrove
end Perennial

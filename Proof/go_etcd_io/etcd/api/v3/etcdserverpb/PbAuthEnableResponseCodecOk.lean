/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthEnableResponse`** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for the first nested type. The size-cache witness is `authEnableRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `authEnableRespDecodeC_enc`, the decoded size bound `authEnableRespDecodeC_size`
(`PbAuthEnableResponseWire.lean`). Closed in `PbAuthEnableResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelReset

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

theorem authEnableRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthEnableRespC)
    (hu : authEnableRespUfValid c₀) (he : bs = authEnableRespEnc c₀) : authEnableRespDecodeC bs = some c₀ := by
  subst he
  have hl := authEnableRespEnc_length c₀
  exact authEnableRespDecodeC_enc c₀ hu (by omega)

theorem authEnableRespFresh_sub (l : Loc) (c : AuthEnableRespC) (ph : Loc) :
    (l.[etcdserverpb.AuthEnableResponse, go!"Header"] ↦□ ph : IProp GF) -∗ authEnableRespFresh l c -∗
      authEnableRespSubFresh ph c := by
  unfold authEnableRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem authEnableRespOwnP_valid (l : Loc) (c : AuthEnableRespC) (sc : w32) (ph : Loc) :
    authEnableRespOwnP (GF := GF) l c sc ph ⊢ ⌜authEnableRespUfValid c⌝ := by
  unfold authEnableRespOwnP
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
/-- **`etcdserverpb.AuthEnableResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthEnableRespC_codecOk
    (wp_Size : AuthEnableResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthEnableResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthEnableResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthEnableResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthEnableResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthEnableResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthEnableRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthEnableRespC_ty, pbAuthEnableRespC_roC, pbAuthEnableRespC_blank, pbAuthEnableRespC_size]
  refine ⟨by go_type_set, by go_type_set, authEnableRespFresh,
    ⟨fun l c => authEnableRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthEnableRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authEnableRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthEnableRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authEnableRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authEnableRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #Hh⟩
    ihave #Hsf := authEnableRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl hbs)
      $$ [$Hat $HH $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthEnableRespC)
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
  · intro l (c : AuthEnableRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthEnableRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authEnableRespAny (GF := GF) l $$ [Hl]
    · unfold authEnableRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthEnableRespC, (pbAuthEnableRespC (GF := GF)).data.ufValid c₀ → bs = authEnableRespEnc c₀ →
        authEnableRespDecodeC bs = some c₀ := fun c₀ hu he =>
      authEnableRespDecodeC_of_enc bs hbl c₀ ((pbAuthEnableRespC_ufValid c₀).1 hu) he
    cases hc : authEnableRespDecodeC bs with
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
      · simp only [pbAuthEnableRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authEnableRespDecodeC bs = some c
        exact hc
      · have := authEnableRespDecodeC_size hc
        show authEnableRespSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthEnableRespC_ufValid c).2 (authEnableRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthEnableRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold authEnableRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := authEnableRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbAuthEnableRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthEnableRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthEnableRespO_ownC : (pbAuthEnableRespO (GF := GF)).ownC = authEnableRespOwnC := rfl
@[simp] theorem pbAuthEnableRespO_ownCFresh : (pbAuthEnableRespO (GF := GF)).ownCFresh = authEnableRespOwnFresh := rfl
@[simp] theorem pbAuthEnableRespO_anyC : (pbAuthEnableRespO (GF := GF)).anyC = authEnableRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthEnableResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthEnableRespC_ownedOk
    (wp_SizeOwned : AuthEnableResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthEnableResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthEnableResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthEnableResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthEnableResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthEnableResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthEnableRespC (GF := GF)) pbAuthEnableRespO := by
  unfold PbOwnedOk
  simp only [pbAuthEnableRespC_ty, pbAuthEnableRespC_blank, pbAuthEnableRespC_size, pbAuthEnableRespC_decC, pbAuthEnableRespO_ownC,
    pbAuthEnableRespO_ownCFresh, pbAuthEnableRespO_anyC, pbEncC_pbAuthEnableRespC]
  try dsimp only [pbAuthEnableRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthEnableRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthEnableResponse) : IProp GF) ⊢ authEnableRespAny l
    iintro H; unfold authEnableRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthEnableRespC)
    unfold authEnableRespOwnC authEnableRespOwnP authEnableRespAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthEnableRespC)
    unfold authEnableRespOwnFresh authEnableRespOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthEnableRespC)
    show authEnableRespOwnC (GF := GF) l c ⊢ ⌜(pbAuthEnableRespC (GF := GF)).data.ufValid c⌝
    unfold authEnableRespOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := authEnableRespOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbAuthEnableRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthEnableRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authEnableRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authEnableRespOwnFresh
    iexists ph
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthEnableRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authEnableRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authEnableRespOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : AuthEnableRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authEnableRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold authEnableRespOwnP at Hown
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
    rw [pbEncC_pbAuthEnableRespC]
    iframe Hb' Hcap' Hkp
    unfold authEnableRespOwnFresh authEnableRespOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.AuthEnableResponse.mk st ph us (cacheStore (authEnableRespSize c)))
    isplitl [state Header HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    iframe Hh
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthEnableRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthEnableRespC)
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
    have hrt : ∀ c₀ : AuthEnableRespC, (pbAuthEnableRespC (GF := GF)).data.ufValid c₀ → bs = authEnableRespEnc c₀ →
        authEnableRespDecodeC bs = some c₀ := fun c₀ hu he =>
      authEnableRespDecodeC_of_enc bs hbl c₀ ((pbAuthEnableRespC_ufValid c₀).1 hu) he
    cases hc : authEnableRespDecodeC bs with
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
        · simp only [pbAuthEnableRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authEnableRespDecodeC bs = some c
          exact hc
        · have := authEnableRespDecodeC_size hc
          show authEnableRespSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthEnableRespC_ufValid c).2 (authEnableRespDecodeC_valid hc)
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
/-- **`etcdserverpb.AuthEnableResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbAuthEnableRespC_exactOk
    (wp_Size : AuthEnableResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthEnableResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthEnableResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthEnableRespC (GF := GF)) pbAuthEnableRespO
      (fun c => (pbAuthEnableRespC (GF := GF)).data.marshals ((pbAuthEnableRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthEnableRespC_ty, pbAuthEnableRespC_roC, pbAuthEnableRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthEnableRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthEnableRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authEnableRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold authEnableRespOwnC
    iexists sc', ph
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthEnableRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authEnableRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authEnableRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl)
      $$ [$Hat $HH $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbAuthEnableRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthEnableRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authEnableRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    iunfold authEnableRespOwnP at Hown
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
    · unfold authEnableRespOwnC authEnableRespOwnP
      iexists _, ph
      iexists (etcdserverpb.AuthEnableResponse.mk st ph us _)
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
    rw [pbEncC_pbAuthEnableRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserChangePasswordResponse`** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for the first nested type. The size-cache witness is `authUserChangePasswordRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `authUserChangePasswordRespDecodeC_enc`, the decoded size bound `authUserChangePasswordRespDecodeC_size`
(`PbAuthUserChangePasswordResponseWire.lean`). Closed in `PbAuthUserChangePasswordResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelReset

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

theorem authUserChangePasswordRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthUserChangePasswordRespC)
    (hu : authUserChangePasswordRespUfValid c₀) (he : bs = authUserChangePasswordRespEnc c₀) : authUserChangePasswordRespDecodeC bs = some c₀ := by
  subst he
  have hl := authUserChangePasswordRespEnc_length c₀
  exact authUserChangePasswordRespDecodeC_enc c₀ hu (by omega)

theorem authUserChangePasswordRespFresh_sub (l : Loc) (c : AuthUserChangePasswordRespC) (ph : Loc) :
    (l.[etcdserverpb.AuthUserChangePasswordResponse, go!"Header"] ↦□ ph : IProp GF) -∗ authUserChangePasswordRespFresh l c -∗
      authUserChangePasswordRespSubFresh ph c := by
  unfold authUserChangePasswordRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem authUserChangePasswordRespOwnP_valid (l : Loc) (c : AuthUserChangePasswordRespC) (sc : w32) (ph : Loc) :
    authUserChangePasswordRespOwnP (GF := GF) l c sc ph ⊢ ⌜authUserChangePasswordRespUfValid c⌝ := by
  unfold authUserChangePasswordRespOwnP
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
/-- **`etcdserverpb.AuthUserChangePasswordResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthUserChangePasswordRespC_codecOk
    (wp_Size : AuthUserChangePasswordResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthUserChangePasswordResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthUserChangePasswordResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthUserChangePasswordResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthUserChangePasswordResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthUserChangePasswordResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthUserChangePasswordRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthUserChangePasswordRespC_ty, pbAuthUserChangePasswordRespC_roC, pbAuthUserChangePasswordRespC_blank, pbAuthUserChangePasswordRespC_size]
  refine ⟨by go_type_set, by go_type_set, authUserChangePasswordRespFresh,
    ⟨fun l c => authUserChangePasswordRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthUserChangePasswordRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authUserChangePasswordRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthUserChangePasswordRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserChangePasswordRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authUserChangePasswordRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #Hh⟩
    ihave #Hsf := authUserChangePasswordRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl hbs)
      $$ [$Hat $HH $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthUserChangePasswordRespC)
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
  · intro l (c : AuthUserChangePasswordRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthUserChangePasswordRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authUserChangePasswordRespAny (GF := GF) l $$ [Hl]
    · unfold authUserChangePasswordRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthUserChangePasswordRespC, (pbAuthUserChangePasswordRespC (GF := GF)).data.ufValid c₀ → bs = authUserChangePasswordRespEnc c₀ →
        authUserChangePasswordRespDecodeC bs = some c₀ := fun c₀ hu he =>
      authUserChangePasswordRespDecodeC_of_enc bs hbl c₀ ((pbAuthUserChangePasswordRespC_ufValid c₀).1 hu) he
    cases hc : authUserChangePasswordRespDecodeC bs with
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
      · simp only [pbAuthUserChangePasswordRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authUserChangePasswordRespDecodeC bs = some c
        exact hc
      · have := authUserChangePasswordRespDecodeC_size hc
        show authUserChangePasswordRespSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthUserChangePasswordRespC_ufValid c).2 (authUserChangePasswordRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthUserChangePasswordRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold authUserChangePasswordRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := authUserChangePasswordRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbAuthUserChangePasswordRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthUserChangePasswordRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthUserChangePasswordRespO_ownC : (pbAuthUserChangePasswordRespO (GF := GF)).ownC = authUserChangePasswordRespOwnC := rfl
@[simp] theorem pbAuthUserChangePasswordRespO_ownCFresh : (pbAuthUserChangePasswordRespO (GF := GF)).ownCFresh = authUserChangePasswordRespOwnFresh := rfl
@[simp] theorem pbAuthUserChangePasswordRespO_anyC : (pbAuthUserChangePasswordRespO (GF := GF)).anyC = authUserChangePasswordRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthUserChangePasswordResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthUserChangePasswordRespC_ownedOk
    (wp_SizeOwned : AuthUserChangePasswordResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthUserChangePasswordResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthUserChangePasswordResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthUserChangePasswordResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthUserChangePasswordResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthUserChangePasswordResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthUserChangePasswordRespC (GF := GF)) pbAuthUserChangePasswordRespO := by
  unfold PbOwnedOk
  simp only [pbAuthUserChangePasswordRespC_ty, pbAuthUserChangePasswordRespC_blank, pbAuthUserChangePasswordRespC_size, pbAuthUserChangePasswordRespC_decC, pbAuthUserChangePasswordRespO_ownC,
    pbAuthUserChangePasswordRespO_ownCFresh, pbAuthUserChangePasswordRespO_anyC, pbEncC_pbAuthUserChangePasswordRespC]
  try dsimp only [pbAuthUserChangePasswordRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthUserChangePasswordRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthUserChangePasswordResponse) : IProp GF) ⊢ authUserChangePasswordRespAny l
    iintro H; unfold authUserChangePasswordRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthUserChangePasswordRespC)
    unfold authUserChangePasswordRespOwnC authUserChangePasswordRespOwnP authUserChangePasswordRespAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthUserChangePasswordRespC)
    unfold authUserChangePasswordRespOwnFresh authUserChangePasswordRespOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthUserChangePasswordRespC)
    show authUserChangePasswordRespOwnC (GF := GF) l c ⊢ ⌜(pbAuthUserChangePasswordRespC (GF := GF)).data.ufValid c⌝
    unfold authUserChangePasswordRespOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := authUserChangePasswordRespOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbAuthUserChangePasswordRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthUserChangePasswordRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserChangePasswordRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authUserChangePasswordRespOwnFresh
    iexists ph
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthUserChangePasswordRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserChangePasswordRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authUserChangePasswordRespOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : AuthUserChangePasswordRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserChangePasswordRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold authUserChangePasswordRespOwnP at Hown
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
    rw [pbEncC_pbAuthUserChangePasswordRespC]
    iframe Hb' Hcap' Hkp
    unfold authUserChangePasswordRespOwnFresh authUserChangePasswordRespOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.AuthUserChangePasswordResponse.mk st ph us (cacheStore (authUserChangePasswordRespSize c)))
    isplitl [state Header HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    iframe Hh
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthUserChangePasswordRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthUserChangePasswordRespC)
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
    have hrt : ∀ c₀ : AuthUserChangePasswordRespC, (pbAuthUserChangePasswordRespC (GF := GF)).data.ufValid c₀ → bs = authUserChangePasswordRespEnc c₀ →
        authUserChangePasswordRespDecodeC bs = some c₀ := fun c₀ hu he =>
      authUserChangePasswordRespDecodeC_of_enc bs hbl c₀ ((pbAuthUserChangePasswordRespC_ufValid c₀).1 hu) he
    cases hc : authUserChangePasswordRespDecodeC bs with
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
        · simp only [pbAuthUserChangePasswordRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authUserChangePasswordRespDecodeC bs = some c
          exact hc
        · have := authUserChangePasswordRespDecodeC_size hc
          show authUserChangePasswordRespSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthUserChangePasswordRespC_ufValid c).2 (authUserChangePasswordRespDecodeC_valid hc)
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
/-- **`etcdserverpb.AuthUserChangePasswordResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbAuthUserChangePasswordRespC_exactOk
    (wp_Size : AuthUserChangePasswordResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthUserChangePasswordResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthUserChangePasswordResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthUserChangePasswordRespC (GF := GF)) pbAuthUserChangePasswordRespO
      (fun c => (pbAuthUserChangePasswordRespC (GF := GF)).data.marshals ((pbAuthUserChangePasswordRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthUserChangePasswordRespC_ty, pbAuthUserChangePasswordRespC_roC, pbAuthUserChangePasswordRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthUserChangePasswordRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthUserChangePasswordRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserChangePasswordRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold authUserChangePasswordRespOwnC
    iexists sc', ph
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthUserChangePasswordRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserChangePasswordRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authUserChangePasswordRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl)
      $$ [$Hat $HH $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbAuthUserChangePasswordRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthUserChangePasswordRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserChangePasswordRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    iunfold authUserChangePasswordRespOwnP at Hown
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
    · unfold authUserChangePasswordRespOwnC authUserChangePasswordRespOwnP
      iexists _, ph
      iexists (etcdserverpb.AuthUserChangePasswordResponse.mk st ph us _)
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
    rw [pbEncC_pbAuthUserChangePasswordRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

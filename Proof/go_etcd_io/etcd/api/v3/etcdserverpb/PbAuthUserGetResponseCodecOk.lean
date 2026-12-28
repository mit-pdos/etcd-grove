/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserGetResponse`** (#37 S4.3 batch H, by the S4.1 recipe, 2026-12-04): as `LeaseTimeToLiveResponse`'s
(`PbLeaseTimeToLiveResponseCodecOk.lean`) without its `int64`s, its repeated field one of Go strings, and as
`AuthenticateResponse`'s string: a message **marshals** iff every role is valid UTF-8
(`pbAuthUserGetRespC_marshals`), which the append contracts and the round trip take. The size-cache witness is
`authUserGetRespFresh` (the level's flag and its `Header`'s witness); the owned message holds a frozen `Header`
(s4-design amendment 1); the round trip
`authUserGetRespDecodeC_enc`, the decoded size bound `authUserGetRespDecodeC_size`
(`PbAuthUserGetResponseWire.lean`). Closed in `PbAuthUserGetResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelReset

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

theorem authUserGetRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthUserGetRespC)
    (hu : authUserGetRespUfValid c₀) (hm : ∀ s ∈ c₀.roles, models_lab.pbcodec.utf8Valid s = true)
    (he : bs = authUserGetRespEnc c₀) : authUserGetRespDecodeC bs = some c₀ := by
  subst he
  have hl := authUserGetRespEnc_length c₀
  exact authUserGetRespDecodeC_enc c₀ hu hm (by omega)

theorem authUserGetRespFresh_sub (l : Loc) (c : AuthUserGetRespC) (ph : Loc) :
    (l.[etcdserverpb.AuthUserGetResponse, go!"Header"] ↦□ ph : IProp GF) -∗ authUserGetRespFresh l c -∗
      authUserGetRespSubFresh ph c := by
  unfold authUserGetRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem authUserGetRespOwnP_valid (l : Loc) (c : AuthUserGetRespC) (sc : w32) (ph : Loc) (ks : GoSlice) :
    authUserGetRespOwnP (GF := GF) l c sc ph ks ⊢ ⌜authUserGetRespUfValid c⌝ := by
  unfold authUserGetRespOwnP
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
/-- **`etcdserverpb.AuthUserGetResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthUserGetRespC_codecOk
    (wp_Size : AuthUserGetResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthUserGetResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthUserGetResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthUserGetResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthUserGetResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthUserGetResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthUserGetRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthUserGetRespC_ty, pbAuthUserGetRespC_roC, pbAuthUserGetRespC_blank, pbAuthUserGetRespC_size]
  refine ⟨by go_type_set, by go_type_set, authUserGetRespFresh,
    ⟨fun l c => authUserGetRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthUserGetRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authUserGetRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthUserGetRespC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserGetRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authUserGetRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ks, #HH, #HK, #HS, #Hh⟩
    ihave #Hsf := authUserGetRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ks us c b bs true Hl hm hbs)
      $$ [$Hat $HH $HK $HS $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthUserGetRespC)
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
  · intro l (c : AuthUserGetRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthUserGetRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authUserGetRespAny (GF := GF) l $$ [Hl]
    · unfold authUserGetRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthUserGetRespC, (∀ s ∈ c₀.roles, models_lab.pbcodec.utf8Valid s = true) →
        (pbAuthUserGetRespC (GF := GF)).data.ufValid c₀ → bs = authUserGetRespEnc c₀ →
        authUserGetRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authUserGetRespDecodeC_of_enc bs hbl c₀ ((pbAuthUserGetRespC_ufValid c₀).1 hu) hm he
    cases hc : authUserGetRespDecodeC bs with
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
      · simp only [pbAuthUserGetRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authUserGetRespDecodeC bs = some c
        exact hc
      · have := authUserGetRespDecodeC_size hc
        show authUserGetRespSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthUserGetRespC_ufValid c).2 (authUserGetRespDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthUserGetRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold authUserGetRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := authUserGetRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbAuthUserGetRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthUserGetRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthUserGetRespO_ownC : (pbAuthUserGetRespO (GF := GF)).ownC = authUserGetRespOwnC := rfl
@[simp] theorem pbAuthUserGetRespO_ownCFresh : (pbAuthUserGetRespO (GF := GF)).ownCFresh = authUserGetRespOwnFresh := rfl
@[simp] theorem pbAuthUserGetRespO_anyC : (pbAuthUserGetRespO (GF := GF)).anyC = authUserGetRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthUserGetResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthUserGetRespC_ownedOk
    (wp_SizeOwned : AuthUserGetResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthUserGetResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthUserGetResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthUserGetResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthUserGetResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthUserGetResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthUserGetRespC (GF := GF)) pbAuthUserGetRespO := by
  unfold PbOwnedOk
  simp only [pbAuthUserGetRespC_ty, pbAuthUserGetRespC_blank, pbAuthUserGetRespC_size, pbAuthUserGetRespC_decC, pbAuthUserGetRespO_ownC,
    pbAuthUserGetRespO_ownCFresh, pbAuthUserGetRespO_anyC, pbEncC_pbAuthUserGetRespC]
  try dsimp only [pbAuthUserGetRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthUserGetRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthUserGetResponse) : IProp GF) ⊢ authUserGetRespAny l
    iintro H; unfold authUserGetRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthUserGetRespC)
    unfold authUserGetRespOwnC authUserGetRespOwnP authUserGetRespAny
    iintro ⟨%sc, %ph, %ks, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthUserGetRespC)
    unfold authUserGetRespOwnFresh authUserGetRespOwnC
    iintro ⟨%ph, %ks, H, -⟩
    iexists _, ph, ks; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthUserGetRespC)
    show authUserGetRespOwnC (GF := GF) l c ⊢ ⌜(pbAuthUserGetRespC (GF := GF)).data.ufValid c⌝
    unfold authUserGetRespOwnC
    iintro ⟨%sc, %ph, %ks, H⟩
    ihave %Hu := authUserGetRespOwnP_valid l c sc ph ks $$ H
    ipureintro; exact (pbAuthUserGetRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthUserGetRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserGetRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ks, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ks false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authUserGetRespOwnFresh
    iexists ph, ks
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthUserGetRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserGetRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ks, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph ks true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authUserGetRespOwnFresh
    iexists ph, ks
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : AuthUserGetRespC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserGetRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ks, Hown, #Hsf⟩
    iunfold authUserGetRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hks, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, KS, us, S⟩
    simp only at hph hks hsc
    subst PH KS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ks us c b bs true Hl0 hm hbs)
      $$ [$Hat $Header $Roles $HS $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, Roles, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbAuthUserGetRespC]
    iframe Hb' Hcap' Hkp
    unfold authUserGetRespOwnFresh authUserGetRespOwnP
    iexists ph, ks
    iframe Hsf
    iexists (etcdserverpb.AuthUserGetResponse.mk st ph ks us (cacheStore (authUserGetRespSize c)))
    isplitl [state Header Roles HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
    iframe Hh
    isplitl [HS]
    · iexists ds; iexact HS
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthUserGetRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthUserGetRespC)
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
    have hrt : ∀ c₀ : AuthUserGetRespC, (∀ s ∈ c₀.roles, models_lab.pbcodec.utf8Valid s = true) →
        (pbAuthUserGetRespC (GF := GF)).data.ufValid c₀ → bs = authUserGetRespEnc c₀ →
        authUserGetRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authUserGetRespDecodeC_of_enc bs hbl c₀ ((pbAuthUserGetRespC_ufValid c₀).1 hu) hm he
    cases hc : authUserGetRespDecodeC bs with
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
        · simp only [pbAuthUserGetRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authUserGetRespDecodeC bs = some c
          exact hc
        · have := authUserGetRespDecodeC_size hc
          show authUserGetRespSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthUserGetRespC_ufValid c).2 (authUserGetRespDecodeC_valid hc).1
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
/-- **`etcdserverpb.AuthUserGetResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); a nil error only for a
content that marshals. -/
theorem pbAuthUserGetRespC_exactOk
    (wp_Size : AuthUserGetResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthUserGetResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthUserGetResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthUserGetRespC (GF := GF)) pbAuthUserGetRespO
      (fun c => (pbAuthUserGetRespC (GF := GF)).data.marshals ((pbAuthUserGetRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthUserGetRespC_ty, pbAuthUserGetRespC_roC, pbAuthUserGetRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthUserGetRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthUserGetRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserGetRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ks, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ks false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold authUserGetRespOwnC
    iexists sc', ph, ks
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthUserGetRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserGetRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authUserGetRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ks, #HH, #HK, #HS, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ks us c b bs true Hl)
      $$ [$Hat $HH $HK $HS $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbAuthUserGetRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbAuthUserGetRespC_marshals c).2 hq
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthUserGetRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserGetRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ks, Hown⟩
    iunfold authUserGetRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hks, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, KS, us, S⟩
    simp only at hph hks hsc
    subst PH KS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ks us c b bs true Hl0)
      $$ [$Hat $Header $Roles $HS $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, Roles, HS, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold authUserGetRespOwnC authUserGetRespOwnP
      iexists _, ph, ks
      iexists (etcdserverpb.AuthUserGetResponse.mk st ph ks us _)
      isplitl [state Header Roles HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
      iframe Hh
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbAuthUserGetRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbAuthUserGetRespC_marshals c).2 hq

end proof

end EtcdGrove
end Perennial

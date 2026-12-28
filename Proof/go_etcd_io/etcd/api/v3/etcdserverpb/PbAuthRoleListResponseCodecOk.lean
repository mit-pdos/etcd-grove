/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleListResponse`** (#37 S4.3 batch H, by the S4.1 recipe, 2026-12-04): as `LeaseTimeToLiveResponse`'s
(`PbLeaseTimeToLiveResponseCodecOk.lean`) without its `int64`s, its repeated field one of Go strings, and as
`AuthenticateResponse`'s string: a message **marshals** iff every role is valid UTF-8
(`pbAuthRoleListRespC_marshals`), which the append contracts and the round trip take. The size-cache witness is
`authRoleListRespFresh` (the level's flag and its `Header`'s witness); the owned message holds a frozen `Header`
(s4-design amendment 1); the round trip
`authRoleListRespDecodeC_enc`, the decoded size bound `authRoleListRespDecodeC_size`
(`PbAuthRoleListResponseWire.lean`). Closed in `PbAuthRoleListResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelReset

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

theorem authRoleListRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthRoleListRespC)
    (hu : authRoleListRespUfValid c₀) (hm : ∀ s ∈ c₀.roles, models_lab.pbcodec.utf8Valid s = true)
    (he : bs = authRoleListRespEnc c₀) : authRoleListRespDecodeC bs = some c₀ := by
  subst he
  have hl := authRoleListRespEnc_length c₀
  exact authRoleListRespDecodeC_enc c₀ hu hm (by omega)

theorem authRoleListRespFresh_sub (l : Loc) (c : AuthRoleListRespC) (ph : Loc) :
    (l.[etcdserverpb.AuthRoleListResponse, go!"Header"] ↦□ ph : IProp GF) -∗ authRoleListRespFresh l c -∗
      authRoleListRespSubFresh ph c := by
  unfold authRoleListRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem authRoleListRespOwnP_valid (l : Loc) (c : AuthRoleListRespC) (sc : w32) (ph : Loc) (ks : GoSlice) :
    authRoleListRespOwnP (GF := GF) l c sc ph ks ⊢ ⌜authRoleListRespUfValid c⌝ := by
  unfold authRoleListRespOwnP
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
/-- **`etcdserverpb.AuthRoleListResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthRoleListRespC_codecOk
    (wp_Size : AuthRoleListResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthRoleListResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleListResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleListResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleListResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthRoleListResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthRoleListRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthRoleListRespC_ty, pbAuthRoleListRespC_roC, pbAuthRoleListRespC_blank, pbAuthRoleListRespC_size]
  refine ⟨by go_type_set, by go_type_set, authRoleListRespFresh,
    ⟨fun l c => authRoleListRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthRoleListRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authRoleListRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthRoleListRespC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleListRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authRoleListRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ks, #HH, #HK, #HS, #Hh⟩
    ihave #Hsf := authRoleListRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ks us c b bs true Hl hm hbs)
      $$ [$Hat $HH $HK $HS $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthRoleListRespC)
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
  · intro l (c : AuthRoleListRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthRoleListRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authRoleListRespAny (GF := GF) l $$ [Hl]
    · unfold authRoleListRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthRoleListRespC, (∀ s ∈ c₀.roles, models_lab.pbcodec.utf8Valid s = true) →
        (pbAuthRoleListRespC (GF := GF)).data.ufValid c₀ → bs = authRoleListRespEnc c₀ →
        authRoleListRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authRoleListRespDecodeC_of_enc bs hbl c₀ ((pbAuthRoleListRespC_ufValid c₀).1 hu) hm he
    cases hc : authRoleListRespDecodeC bs with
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
      · simp only [pbAuthRoleListRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authRoleListRespDecodeC bs = some c
        exact hc
      · have := authRoleListRespDecodeC_size hc
        show authRoleListRespSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthRoleListRespC_ufValid c).2 (authRoleListRespDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthRoleListRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold authRoleListRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := authRoleListRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbAuthRoleListRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthRoleListRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthRoleListRespO_ownC : (pbAuthRoleListRespO (GF := GF)).ownC = authRoleListRespOwnC := rfl
@[simp] theorem pbAuthRoleListRespO_ownCFresh : (pbAuthRoleListRespO (GF := GF)).ownCFresh = authRoleListRespOwnFresh := rfl
@[simp] theorem pbAuthRoleListRespO_anyC : (pbAuthRoleListRespO (GF := GF)).anyC = authRoleListRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthRoleListResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthRoleListRespC_ownedOk
    (wp_SizeOwned : AuthRoleListResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleListResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleListResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleListResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleListResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthRoleListResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthRoleListRespC (GF := GF)) pbAuthRoleListRespO := by
  unfold PbOwnedOk
  simp only [pbAuthRoleListRespC_ty, pbAuthRoleListRespC_blank, pbAuthRoleListRespC_size, pbAuthRoleListRespC_decC, pbAuthRoleListRespO_ownC,
    pbAuthRoleListRespO_ownCFresh, pbAuthRoleListRespO_anyC, pbEncC_pbAuthRoleListRespC]
  try dsimp only [pbAuthRoleListRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthRoleListRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthRoleListResponse) : IProp GF) ⊢ authRoleListRespAny l
    iintro H; unfold authRoleListRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthRoleListRespC)
    unfold authRoleListRespOwnC authRoleListRespOwnP authRoleListRespAny
    iintro ⟨%sc, %ph, %ks, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthRoleListRespC)
    unfold authRoleListRespOwnFresh authRoleListRespOwnC
    iintro ⟨%ph, %ks, H, -⟩
    iexists _, ph, ks; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthRoleListRespC)
    show authRoleListRespOwnC (GF := GF) l c ⊢ ⌜(pbAuthRoleListRespC (GF := GF)).data.ufValid c⌝
    unfold authRoleListRespOwnC
    iintro ⟨%sc, %ph, %ks, H⟩
    ihave %Hu := authRoleListRespOwnP_valid l c sc ph ks $$ H
    ipureintro; exact (pbAuthRoleListRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthRoleListRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleListRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ks, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ks false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authRoleListRespOwnFresh
    iexists ph, ks
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthRoleListRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleListRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ks, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph ks true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authRoleListRespOwnFresh
    iexists ph, ks
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : AuthRoleListRespC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleListRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ks, Hown, #Hsf⟩
    iunfold authRoleListRespOwnP at Hown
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
    rw [pbEncC_pbAuthRoleListRespC]
    iframe Hb' Hcap' Hkp
    unfold authRoleListRespOwnFresh authRoleListRespOwnP
    iexists ph, ks
    iframe Hsf
    iexists (etcdserverpb.AuthRoleListResponse.mk st ph ks us (cacheStore (authRoleListRespSize c)))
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
  · intro l (c : AuthRoleListRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthRoleListRespC)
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
    have hrt : ∀ c₀ : AuthRoleListRespC, (∀ s ∈ c₀.roles, models_lab.pbcodec.utf8Valid s = true) →
        (pbAuthRoleListRespC (GF := GF)).data.ufValid c₀ → bs = authRoleListRespEnc c₀ →
        authRoleListRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authRoleListRespDecodeC_of_enc bs hbl c₀ ((pbAuthRoleListRespC_ufValid c₀).1 hu) hm he
    cases hc : authRoleListRespDecodeC bs with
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
        · simp only [pbAuthRoleListRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authRoleListRespDecodeC bs = some c
          exact hc
        · have := authRoleListRespDecodeC_size hc
          show authRoleListRespSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthRoleListRespC_ufValid c).2 (authRoleListRespDecodeC_valid hc).1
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
/-- **`etcdserverpb.AuthRoleListResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); a nil error only for a
content that marshals. -/
theorem pbAuthRoleListRespC_exactOk
    (wp_Size : AuthRoleListResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthRoleListResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleListResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthRoleListRespC (GF := GF)) pbAuthRoleListRespO
      (fun c => (pbAuthRoleListRespC (GF := GF)).data.marshals ((pbAuthRoleListRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthRoleListRespC_ty, pbAuthRoleListRespC_roC, pbAuthRoleListRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthRoleListRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthRoleListRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleListRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ks, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ks false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold authRoleListRespOwnC
    iexists sc', ph, ks
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthRoleListRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleListRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authRoleListRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ks, #HH, #HK, #HS, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ks us c b bs true Hl)
      $$ [$Hat $HH $HK $HS $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbAuthRoleListRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbAuthRoleListRespC_marshals c).2 hq
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthRoleListRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleListRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ks, Hown⟩
    iunfold authRoleListRespOwnP at Hown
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
    · unfold authRoleListRespOwnC authRoleListRespOwnP
      iexists _, ph, ks
      iexists (etcdserverpb.AuthRoleListResponse.mk st ph ks us _)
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
    rw [pbEncC_pbAuthRoleListRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbAuthRoleListRespC_marshals c).2 hq

end proof

end EtcdGrove
end Perennial

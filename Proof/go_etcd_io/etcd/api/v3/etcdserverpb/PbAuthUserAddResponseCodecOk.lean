/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserAddResponse`** (#37 S4.3 batch B, by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for the first nested type. The size-cache witness is `authUserAddRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `authUserAddRespDecodeC_enc`, the decoded size bound `authUserAddRespDecodeC_size`
(`PbAuthUserAddResponseWire.lean`). Closed in `PbAuthUserAddResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelReset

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

theorem authUserAddRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthUserAddRespC)
    (hu : authUserAddRespUfValid c₀) (he : bs = authUserAddRespEnc c₀) : authUserAddRespDecodeC bs = some c₀ := by
  subst he
  have hl := authUserAddRespEnc_length c₀
  exact authUserAddRespDecodeC_enc c₀ hu (by omega)

theorem authUserAddRespFresh_sub (l : Loc) (c : AuthUserAddRespC) (ph : Loc) :
    (l.[etcdserverpb.AuthUserAddResponse, go!"Header"] ↦□ ph : IProp GF) -∗ authUserAddRespFresh l c -∗
      authUserAddRespSubFresh ph c := by
  unfold authUserAddRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem authUserAddRespOwnP_valid (l : Loc) (c : AuthUserAddRespC) (sc : w32) (ph : Loc) :
    authUserAddRespOwnP (GF := GF) l c sc ph ⊢ ⌜authUserAddRespUfValid c⌝ := by
  unfold authUserAddRespOwnP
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
/-- **`etcdserverpb.AuthUserAddResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthUserAddRespC_codecOk
    (wp_Size : AuthUserAddResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthUserAddResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthUserAddResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthUserAddResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthUserAddResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthUserAddResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthUserAddRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthUserAddRespC_ty, pbAuthUserAddRespC_roC, pbAuthUserAddRespC_blank, pbAuthUserAddRespC_size]
  refine ⟨by go_type_set, by go_type_set, authUserAddRespFresh,
    ⟨fun l c => authUserAddRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthUserAddRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authUserAddRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthUserAddRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authUserAddRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #Hh⟩
    ihave #Hsf := authUserAddRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl hbs)
      $$ [$Hat $HH $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthUserAddRespC)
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
  · intro l (c : AuthUserAddRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthUserAddRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authUserAddRespAny (GF := GF) l $$ [Hl]
    · unfold authUserAddRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthUserAddRespC, (pbAuthUserAddRespC (GF := GF)).data.ufValid c₀ → bs = authUserAddRespEnc c₀ →
        authUserAddRespDecodeC bs = some c₀ := fun c₀ hu he =>
      authUserAddRespDecodeC_of_enc bs hbl c₀ ((pbAuthUserAddRespC_ufValid c₀).1 hu) he
    cases hc : authUserAddRespDecodeC bs with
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
      · simp only [pbAuthUserAddRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authUserAddRespDecodeC bs = some c
        exact hc
      · have := authUserAddRespDecodeC_size hc
        show authUserAddRespSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthUserAddRespC_ufValid c).2 (authUserAddRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthUserAddRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold authUserAddRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := authUserAddRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbAuthUserAddRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthUserAddRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthUserAddRespO_ownC : (pbAuthUserAddRespO (GF := GF)).ownC = authUserAddRespOwnC := rfl
@[simp] theorem pbAuthUserAddRespO_ownCFresh : (pbAuthUserAddRespO (GF := GF)).ownCFresh = authUserAddRespOwnFresh := rfl
@[simp] theorem pbAuthUserAddRespO_anyC : (pbAuthUserAddRespO (GF := GF)).anyC = authUserAddRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthUserAddResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthUserAddRespC_ownedOk
    (wp_SizeOwned : AuthUserAddResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthUserAddResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthUserAddResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthUserAddResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthUserAddResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthUserAddResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthUserAddRespC (GF := GF)) pbAuthUserAddRespO := by
  unfold PbOwnedOk
  simp only [pbAuthUserAddRespC_ty, pbAuthUserAddRespC_blank, pbAuthUserAddRespC_size, pbAuthUserAddRespC_decC, pbAuthUserAddRespO_ownC,
    pbAuthUserAddRespO_ownCFresh, pbAuthUserAddRespO_anyC, pbEncC_pbAuthUserAddRespC]
  try dsimp only [pbAuthUserAddRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthUserAddRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthUserAddResponse) : IProp GF) ⊢ authUserAddRespAny l
    iintro H; unfold authUserAddRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthUserAddRespC)
    unfold authUserAddRespOwnC authUserAddRespOwnP authUserAddRespAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthUserAddRespC)
    unfold authUserAddRespOwnFresh authUserAddRespOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthUserAddRespC)
    show authUserAddRespOwnC (GF := GF) l c ⊢ ⌜(pbAuthUserAddRespC (GF := GF)).data.ufValid c⌝
    unfold authUserAddRespOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := authUserAddRespOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbAuthUserAddRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthUserAddRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authUserAddRespOwnFresh
    iexists ph
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthUserAddRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authUserAddRespOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : AuthUserAddRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold authUserAddRespOwnP at Hown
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
    rw [pbEncC_pbAuthUserAddRespC]
    iframe Hb' Hcap' Hkp
    unfold authUserAddRespOwnFresh authUserAddRespOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.AuthUserAddResponse.mk st ph us (cacheStore (authUserAddRespSize c)))
    isplitl [state Header HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    iframe Hh
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthUserAddRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthUserAddRespC)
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
    have hrt : ∀ c₀ : AuthUserAddRespC, (pbAuthUserAddRespC (GF := GF)).data.ufValid c₀ → bs = authUserAddRespEnc c₀ →
        authUserAddRespDecodeC bs = some c₀ := fun c₀ hu he =>
      authUserAddRespDecodeC_of_enc bs hbl c₀ ((pbAuthUserAddRespC_ufValid c₀).1 hu) he
    cases hc : authUserAddRespDecodeC bs with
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
        · simp only [pbAuthUserAddRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authUserAddRespDecodeC bs = some c
          exact hc
        · have := authUserAddRespDecodeC_size hc
          show authUserAddRespSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthUserAddRespC_ufValid c).2 (authUserAddRespDecodeC_valid hc)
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
/-- **`etcdserverpb.AuthUserAddResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbAuthUserAddRespC_exactOk
    (wp_Size : AuthUserAddResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthUserAddResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthUserAddResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthUserAddRespC (GF := GF)) pbAuthUserAddRespO
      (fun c => (pbAuthUserAddRespC (GF := GF)).data.marshals ((pbAuthUserAddRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthUserAddRespC_ty, pbAuthUserAddRespC_roC, pbAuthUserAddRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthUserAddRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthUserAddRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold authUserAddRespOwnC
    iexists sc', ph
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthUserAddRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authUserAddRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl)
      $$ [$Hat $HH $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbAuthUserAddRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthUserAddRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    iunfold authUserAddRespOwnP at Hown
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
    · unfold authUserAddRespOwnC authUserAddRespOwnP
      iexists _, ph
      iexists (etcdserverpb.AuthUserAddResponse.mk st ph us _)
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
    rw [pbEncC_pbAuthUserAddRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

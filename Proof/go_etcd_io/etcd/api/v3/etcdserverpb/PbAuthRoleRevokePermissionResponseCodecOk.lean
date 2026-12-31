/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleRevokePermissionResponse`** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for the first nested type. The size-cache witness is `authRoleRevokePermissionRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `authRoleRevokePermissionRespDecodeC_enc`, the decoded size bound `authRoleRevokePermissionRespDecodeC_size`
(`PbAuthRoleRevokePermissionResponseWire.lean`). Closed in `PbAuthRoleRevokePermissionResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelReset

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

theorem authRoleRevokePermissionRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthRoleRevokePermissionRespC)
    (hu : authRoleRevokePermissionRespUfValid c₀) (he : bs = authRoleRevokePermissionRespEnc c₀) : authRoleRevokePermissionRespDecodeC bs = some c₀ := by
  subst he
  have hl := authRoleRevokePermissionRespEnc_length c₀
  exact authRoleRevokePermissionRespDecodeC_enc c₀ hu (by omega)

theorem authRoleRevokePermissionRespFresh_sub (l : Loc) (c : AuthRoleRevokePermissionRespC) (ph : Loc) :
    (l.[etcdserverpb.AuthRoleRevokePermissionResponse, go!"Header"] ↦□ ph : IProp GF) -∗ authRoleRevokePermissionRespFresh l c -∗
      authRoleRevokePermissionRespSubFresh ph c := by
  unfold authRoleRevokePermissionRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem authRoleRevokePermissionRespOwnP_valid (l : Loc) (c : AuthRoleRevokePermissionRespC) (sc : w32) (ph : Loc) :
    authRoleRevokePermissionRespOwnP (GF := GF) l c sc ph ⊢ ⌜authRoleRevokePermissionRespUfValid c⌝ := by
  unfold authRoleRevokePermissionRespOwnP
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
/-- **`etcdserverpb.AuthRoleRevokePermissionResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthRoleRevokePermissionRespC_codecOk
    (wp_Size : AuthRoleRevokePermissionResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthRoleRevokePermissionResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleRevokePermissionResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleRevokePermissionResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleRevokePermissionResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthRoleRevokePermissionResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthRoleRevokePermissionRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthRoleRevokePermissionRespC_ty, pbAuthRoleRevokePermissionRespC_roC, pbAuthRoleRevokePermissionRespC_blank, pbAuthRoleRevokePermissionRespC_size]
  refine ⟨by go_type_set, by go_type_set, authRoleRevokePermissionRespFresh,
    ⟨fun l c => authRoleRevokePermissionRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthRoleRevokePermissionRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authRoleRevokePermissionRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthRoleRevokePermissionRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleRevokePermissionRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authRoleRevokePermissionRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #Hh⟩
    ihave #Hsf := authRoleRevokePermissionRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl hbs)
      $$ [$Hat $HH $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthRoleRevokePermissionRespC)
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
  · intro l (c : AuthRoleRevokePermissionRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthRoleRevokePermissionRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authRoleRevokePermissionRespAny (GF := GF) l $$ [Hl]
    · unfold authRoleRevokePermissionRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthRoleRevokePermissionRespC, (pbAuthRoleRevokePermissionRespC (GF := GF)).data.ufValid c₀ → bs = authRoleRevokePermissionRespEnc c₀ →
        authRoleRevokePermissionRespDecodeC bs = some c₀ := fun c₀ hu he =>
      authRoleRevokePermissionRespDecodeC_of_enc bs hbl c₀ ((pbAuthRoleRevokePermissionRespC_ufValid c₀).1 hu) he
    cases hc : authRoleRevokePermissionRespDecodeC bs with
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
      · simp only [pbAuthRoleRevokePermissionRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authRoleRevokePermissionRespDecodeC bs = some c
        exact hc
      · have := authRoleRevokePermissionRespDecodeC_size hc
        show authRoleRevokePermissionRespSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthRoleRevokePermissionRespC_ufValid c).2 (authRoleRevokePermissionRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthRoleRevokePermissionRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold authRoleRevokePermissionRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := authRoleRevokePermissionRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbAuthRoleRevokePermissionRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthRoleRevokePermissionRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthRoleRevokePermissionRespO_ownC : (pbAuthRoleRevokePermissionRespO (GF := GF)).ownC = authRoleRevokePermissionRespOwnC := rfl
@[simp] theorem pbAuthRoleRevokePermissionRespO_ownCFresh : (pbAuthRoleRevokePermissionRespO (GF := GF)).ownCFresh = authRoleRevokePermissionRespOwnFresh := rfl
@[simp] theorem pbAuthRoleRevokePermissionRespO_anyC : (pbAuthRoleRevokePermissionRespO (GF := GF)).anyC = authRoleRevokePermissionRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthRoleRevokePermissionResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthRoleRevokePermissionRespC_ownedOk
    (wp_SizeOwned : AuthRoleRevokePermissionResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleRevokePermissionResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleRevokePermissionResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleRevokePermissionResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleRevokePermissionResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthRoleRevokePermissionResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthRoleRevokePermissionRespC (GF := GF)) pbAuthRoleRevokePermissionRespO := by
  unfold PbOwnedOk
  simp only [pbAuthRoleRevokePermissionRespC_ty, pbAuthRoleRevokePermissionRespC_blank, pbAuthRoleRevokePermissionRespC_size, pbAuthRoleRevokePermissionRespC_decC, pbAuthRoleRevokePermissionRespO_ownC,
    pbAuthRoleRevokePermissionRespO_ownCFresh, pbAuthRoleRevokePermissionRespO_anyC, pbEncC_pbAuthRoleRevokePermissionRespC]
  try dsimp only [pbAuthRoleRevokePermissionRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthRoleRevokePermissionRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionResponse) : IProp GF) ⊢ authRoleRevokePermissionRespAny l
    iintro H; unfold authRoleRevokePermissionRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthRoleRevokePermissionRespC)
    unfold authRoleRevokePermissionRespOwnC authRoleRevokePermissionRespOwnP authRoleRevokePermissionRespAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthRoleRevokePermissionRespC)
    unfold authRoleRevokePermissionRespOwnFresh authRoleRevokePermissionRespOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthRoleRevokePermissionRespC)
    show authRoleRevokePermissionRespOwnC (GF := GF) l c ⊢ ⌜(pbAuthRoleRevokePermissionRespC (GF := GF)).data.ufValid c⌝
    unfold authRoleRevokePermissionRespOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := authRoleRevokePermissionRespOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbAuthRoleRevokePermissionRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthRoleRevokePermissionRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleRevokePermissionRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authRoleRevokePermissionRespOwnFresh
    iexists ph
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthRoleRevokePermissionRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleRevokePermissionRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authRoleRevokePermissionRespOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : AuthRoleRevokePermissionRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleRevokePermissionRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold authRoleRevokePermissionRespOwnP at Hown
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
    rw [pbEncC_pbAuthRoleRevokePermissionRespC]
    iframe Hb' Hcap' Hkp
    unfold authRoleRevokePermissionRespOwnFresh authRoleRevokePermissionRespOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.AuthRoleRevokePermissionResponse.mk st ph us (cacheStore (authRoleRevokePermissionRespSize c)))
    isplitl [state Header HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    iframe Hh
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthRoleRevokePermissionRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthRoleRevokePermissionRespC)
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
    have hrt : ∀ c₀ : AuthRoleRevokePermissionRespC, (pbAuthRoleRevokePermissionRespC (GF := GF)).data.ufValid c₀ → bs = authRoleRevokePermissionRespEnc c₀ →
        authRoleRevokePermissionRespDecodeC bs = some c₀ := fun c₀ hu he =>
      authRoleRevokePermissionRespDecodeC_of_enc bs hbl c₀ ((pbAuthRoleRevokePermissionRespC_ufValid c₀).1 hu) he
    cases hc : authRoleRevokePermissionRespDecodeC bs with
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
        · simp only [pbAuthRoleRevokePermissionRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authRoleRevokePermissionRespDecodeC bs = some c
          exact hc
        · have := authRoleRevokePermissionRespDecodeC_size hc
          show authRoleRevokePermissionRespSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthRoleRevokePermissionRespC_ufValid c).2 (authRoleRevokePermissionRespDecodeC_valid hc)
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
/-- **`etcdserverpb.AuthRoleRevokePermissionResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbAuthRoleRevokePermissionRespC_exactOk
    (wp_Size : AuthRoleRevokePermissionResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthRoleRevokePermissionResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleRevokePermissionResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthRoleRevokePermissionRespC (GF := GF)) pbAuthRoleRevokePermissionRespO
      (fun c => (pbAuthRoleRevokePermissionRespC (GF := GF)).data.marshals ((pbAuthRoleRevokePermissionRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthRoleRevokePermissionRespC_ty, pbAuthRoleRevokePermissionRespC_roC, pbAuthRoleRevokePermissionRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthRoleRevokePermissionRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthRoleRevokePermissionRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleRevokePermissionRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold authRoleRevokePermissionRespOwnC
    iexists sc', ph
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthRoleRevokePermissionRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleRevokePermissionRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authRoleRevokePermissionRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl)
      $$ [$Hat $HH $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbAuthRoleRevokePermissionRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthRoleRevokePermissionRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleRevokePermissionRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    iunfold authRoleRevokePermissionRespOwnP at Hown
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
    · unfold authRoleRevokePermissionRespOwnC authRoleRevokePermissionRespOwnP
      iexists _, ph
      iexists (etcdserverpb.AuthRoleRevokePermissionResponse.mk st ph us _)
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
    rw [pbEncC_pbAuthRoleRevokePermissionRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

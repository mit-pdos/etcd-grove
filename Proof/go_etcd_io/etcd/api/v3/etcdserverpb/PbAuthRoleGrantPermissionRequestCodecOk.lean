/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleGrantPermissionRequest`** (#37 S4.3 batch H, by the S4.1 recipe,
2026-12-04): as `AuthUserAddRequest`'s (`PbAuthUserAddRequestCodecOk.lean`), its sub-message `authpb.Permission`
(frozen in the owned message, s4-design amendment 1) and a string: a message **marshals** iff its string
is valid UTF-8 (`pbAuthRoleGrantPermissionReqC_marshals`, `authRoleGrantPermissionReqStrOk`), which the append contracts and the round
trip take. The size-cache witness is `authRoleGrantPermissionReqFresh` (the level's flag and its sub-message's witness); the
round trip `authRoleGrantPermissionReqDecodeC_enc`, the decoded size bound `authRoleGrantPermissionReqDecodeC_size`
(`PbAuthRoleGrantPermissionRequestWire.lean`). Closed in `PbAuthRoleGrantPermissionRequestCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelReset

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

theorem authRoleGrantPermissionReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthRoleGrantPermissionReqC)
    (hu : authRoleGrantPermissionReqUfValid c₀) (hm : authRoleGrantPermissionReqStrOk c₀)
    (he : bs = authRoleGrantPermissionReqEnc c₀) : authRoleGrantPermissionReqDecodeC bs = some c₀ := by
  subst he
  have hl := authRoleGrantPermissionReqEnc_length c₀
  exact authRoleGrantPermissionReqDecodeC_enc c₀ hu hm (by omega)

theorem authRoleGrantPermissionReqFresh_sub (l : Loc) (c : AuthRoleGrantPermissionReqC) (ph : Loc) :
    (l.[etcdserverpb.AuthRoleGrantPermissionRequest, go!"Perm"] ↦□ ph : IProp GF) -∗ authRoleGrantPermissionReqFresh l c -∗
      authRoleGrantPermissionReqSubFresh ph c := by
  unfold authRoleGrantPermissionReqFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem authRoleGrantPermissionReqOwnP_valid (l : Loc) (c : AuthRoleGrantPermissionReqC) (sc : w32) (ph : Loc) :
    authRoleGrantPermissionReqOwnP (GF := GF) l c sc ph ⊢ ⌜authRoleGrantPermissionReqUfValid c⌝ := by
  unfold authRoleGrantPermissionReqOwnP
  iintro ⟨%v, -, %Hv, Hh, -⟩
  ihave %H1 : ⌜∀ h, c.perm = some h → ufWire permSchema h.uf⌝ $$ [Hh]
  · cases hh : c.perm with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optGrPerm]; unfold permRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2, H1⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.AuthRoleGrantPermissionRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthRoleGrantPermissionReqC_codecOk
    (wp_Size : AuthRoleGrantPermissionRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthRoleGrantPermissionRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleGrantPermissionRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleGrantPermissionRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleGrantPermissionRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthRoleGrantPermissionRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthRoleGrantPermissionReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthRoleGrantPermissionReqC_ty, pbAuthRoleGrantPermissionReqC_roC, pbAuthRoleGrantPermissionReqC_blank, pbAuthRoleGrantPermissionReqC_size]
  refine ⟨by go_type_set, by go_type_set, authRoleGrantPermissionReqFresh,
    ⟨fun l c => authRoleGrantPermissionReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthRoleGrantPermissionReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authRoleGrantPermissionReqFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthRoleGrantPermissionReqC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGrantPermissionReqRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authRoleGrantPermissionReqSubs at Hsubs
    icases Hsubs with ⟨%ph, #HN, #HH, #Hh⟩
    ihave #Hsf := authRoleGrantPermissionReqFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl hm hbs)
      $$ [$Hat $HN $HH $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthRoleGrantPermissionReqC)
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
  · intro l (c : AuthRoleGrantPermissionReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthRoleGrantPermissionReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authRoleGrantPermissionReqAny (GF := GF) l $$ [Hl]
    · unfold authRoleGrantPermissionReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthRoleGrantPermissionReqC, authRoleGrantPermissionReqStrOk c₀ →
        (pbAuthRoleGrantPermissionReqC (GF := GF)).data.ufValid c₀ → bs = authRoleGrantPermissionReqEnc c₀ →
        authRoleGrantPermissionReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authRoleGrantPermissionReqDecodeC_of_enc bs hbl c₀ ((pbAuthRoleGrantPermissionReqC_ufValid c₀).1 hu) hm he
    cases hc : authRoleGrantPermissionReqDecodeC bs with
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
      · simp only [pbAuthRoleGrantPermissionReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authRoleGrantPermissionReqDecodeC bs = some c
        exact hc
      · have := authRoleGrantPermissionReqDecodeC_size hc
        show authRoleGrantPermissionReqSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthRoleGrantPermissionReqC_ufValid c).2 (authRoleGrantPermissionReqDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthRoleGrantPermissionReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold authRoleGrantPermissionReqRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := authRoleGrantPermissionReqRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbAuthRoleGrantPermissionReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthRoleGrantPermissionReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthRoleGrantPermissionReqO_ownC : (pbAuthRoleGrantPermissionReqO (GF := GF)).ownC = authRoleGrantPermissionReqOwnC := rfl
@[simp] theorem pbAuthRoleGrantPermissionReqO_ownCFresh : (pbAuthRoleGrantPermissionReqO (GF := GF)).ownCFresh = authRoleGrantPermissionReqOwnFresh := rfl
@[simp] theorem pbAuthRoleGrantPermissionReqO_anyC : (pbAuthRoleGrantPermissionReqO (GF := GF)).anyC = authRoleGrantPermissionReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthRoleGrantPermissionRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthRoleGrantPermissionReqC_ownedOk
    (wp_SizeOwned : AuthRoleGrantPermissionRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleGrantPermissionRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleGrantPermissionRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleGrantPermissionRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleGrantPermissionRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthRoleGrantPermissionRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthRoleGrantPermissionReqC (GF := GF)) pbAuthRoleGrantPermissionReqO := by
  unfold PbOwnedOk
  simp only [pbAuthRoleGrantPermissionReqC_ty, pbAuthRoleGrantPermissionReqC_blank, pbAuthRoleGrantPermissionReqC_size, pbAuthRoleGrantPermissionReqC_decC, pbAuthRoleGrantPermissionReqO_ownC,
    pbAuthRoleGrantPermissionReqO_ownCFresh, pbAuthRoleGrantPermissionReqO_anyC, pbEncC_pbAuthRoleGrantPermissionReqC]
  try dsimp only [pbAuthRoleGrantPermissionReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthRoleGrantPermissionReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionRequest) : IProp GF) ⊢ authRoleGrantPermissionReqAny l
    iintro H; unfold authRoleGrantPermissionReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthRoleGrantPermissionReqC)
    unfold authRoleGrantPermissionReqOwnC authRoleGrantPermissionReqOwnP authRoleGrantPermissionReqAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthRoleGrantPermissionReqC)
    unfold authRoleGrantPermissionReqOwnFresh authRoleGrantPermissionReqOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthRoleGrantPermissionReqC)
    show authRoleGrantPermissionReqOwnC (GF := GF) l c ⊢ ⌜(pbAuthRoleGrantPermissionReqC (GF := GF)).data.ufValid c⌝
    unfold authRoleGrantPermissionReqOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := authRoleGrantPermissionReqOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbAuthRoleGrantPermissionReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthRoleGrantPermissionReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGrantPermissionReqOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authRoleGrantPermissionReqOwnFresh
    iexists ph
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthRoleGrantPermissionReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGrantPermissionReqOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authRoleGrantPermissionReqOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : AuthRoleGrantPermissionReqC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGrantPermissionReqOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold authRoleGrantPermissionReqOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hnm, hph, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, NMv, PH, us, S⟩
    simp only at hnm hph hsc
    subst NMv PH S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0 hm hbs)
      $$ [$Hat $Name $Perm $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Name, Perm, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbAuthRoleGrantPermissionReqC]
    iframe Hb' Hcap' Hkp
    unfold authRoleGrantPermissionReqOwnFresh authRoleGrantPermissionReqOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.AuthRoleGrantPermissionRequest.mk st c.name ph us
      (cacheStore (authRoleGrantPermissionReqSize c)))
    isplitl [state Name Perm HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
    iframe Hh
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthRoleGrantPermissionReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthRoleGrantPermissionReqC)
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
    have hrt : ∀ c₀ : AuthRoleGrantPermissionReqC, authRoleGrantPermissionReqStrOk c₀ →
        (pbAuthRoleGrantPermissionReqC (GF := GF)).data.ufValid c₀ → bs = authRoleGrantPermissionReqEnc c₀ →
        authRoleGrantPermissionReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authRoleGrantPermissionReqDecodeC_of_enc bs hbl c₀ ((pbAuthRoleGrantPermissionReqC_ufValid c₀).1 hu) hm he
    cases hc : authRoleGrantPermissionReqDecodeC bs with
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
        · simp only [pbAuthRoleGrantPermissionReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authRoleGrantPermissionReqDecodeC bs = some c
          exact hc
        · have := authRoleGrantPermissionReqDecodeC_size hc
          show authRoleGrantPermissionReqSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthRoleGrantPermissionReqC_ufValid c).2 (authRoleGrantPermissionReqDecodeC_valid hc).1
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
/-- **`etcdserverpb.AuthRoleGrantPermissionRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); a nil error only for a
content that marshals. -/
theorem pbAuthRoleGrantPermissionReqC_exactOk
    (wp_Size : AuthRoleGrantPermissionRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthRoleGrantPermissionRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleGrantPermissionRequest.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthRoleGrantPermissionReqC (GF := GF)) pbAuthRoleGrantPermissionReqO
      (fun c => (pbAuthRoleGrantPermissionReqC (GF := GF)).data.marshals ((pbAuthRoleGrantPermissionReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthRoleGrantPermissionReqC_ty, pbAuthRoleGrantPermissionReqC_roC, pbAuthRoleGrantPermissionReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthRoleGrantPermissionReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthRoleGrantPermissionReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGrantPermissionReqOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold authRoleGrantPermissionReqOwnC
    iexists sc', ph
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthRoleGrantPermissionReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGrantPermissionReqRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authRoleGrantPermissionReqSubs at Hsubs
    icases Hsubs with ⟨%ph, #HN, #HH, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl)
      $$ [$Hat $HN $HH $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbAuthRoleGrantPermissionReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbAuthRoleGrantPermissionReqC_marshals c).2 hq
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthRoleGrantPermissionReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGrantPermissionReqOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    iunfold authRoleGrantPermissionReqOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hnm, hph, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, NMv, PH, us, S⟩
    simp only at hnm hph hsc
    subst NMv PH S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0)
      $$ [$Hat $Name $Perm $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Name, Perm, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold authRoleGrantPermissionReqOwnC authRoleGrantPermissionReqOwnP
      iexists _, ph
      iexists (etcdserverpb.AuthRoleGrantPermissionRequest.mk st c.name ph us
        _)
      isplitl [state Name Perm HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
      iframe Hh
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbAuthRoleGrantPermissionReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbAuthRoleGrantPermissionReqC_marshals c).2 hq

end proof

end EtcdGrove
end Perennial

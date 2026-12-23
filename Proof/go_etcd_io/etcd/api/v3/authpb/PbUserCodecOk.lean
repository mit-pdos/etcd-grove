/-
**`PbCodecOk` and `PbOwnedOk` at `authpb.User`** (#91 landing B2, 2026-12-23), as `AuthUserAddRequest`'s
(`PbAuthUserAddRequestCodecOk.lean`): a message **marshals** iff its roles are valid UTF-8 (`authUserStrOk`), which
the append contracts and the round trip take. Its decoded object (`authUserDecC`) is owned whole, and is frozen
into `ownC` (`authUserDecC_freeze`). `pbAuthUserOAt_marshalOk`: marshalling an owned message whose references the
caller fixes (`PbOwnedMarshalOk`), for `proto.MarshalUser`. Closed in `PbUserCodecOkLinked.lean`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.authpb.User__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.authpb.User__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.authpb.User__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.authpb.User__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.authpb.User__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.authpb.User__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.authpb.User__PbModelReset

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

theorem authUserDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthUserC)
    (hu : authUserUfValid c₀) (hm : authUserStrOk c₀)
    (he : bs = authUserEnc c₀) : authUserDecodeC bs = some c₀ := by
  subst he
  have hl := authUserEnc_length c₀
  exact authUserDecodeC_enc c₀ hu hm (by omega)

theorem authUserFresh_sub (l : Loc) (c : AuthUserC) (ph : Loc) :
    (l.[authpb.User, go!"Options"] ↦□ ph : IProp GF) -∗ authUserFresh l c -∗
      authUserSubFresh ph c := by
  unfold authUserFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`authpb.User`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthUserC_codecOk
    (wp_Size : User.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : User.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : User.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : User.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : User.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : User.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthUserC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthUserC_ty, pbAuthUserC_roC, pbAuthUserC_blank, pbAuthUserC_size]
  refine ⟨by go_type_set, by go_type_set, authUserFresh,
    ⟨fun l c => authUserFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthUserC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authUserFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthUserC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave %Hl : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold authUserRoC at Hro; icases Hro with ⟨%H, -⟩; ipureintro; exact H
    icases authUserRoC_open l c $$ Hro with ⟨%r, #HO, Hf, Hd⟩
    ihave #Hsf := authUserFresh_sub l c r.options $$ HO Hfr
    wp_apply (wp_Append l DFrac.discard r c b bs true Hl hm hbs)
      $$ [$Hat $Hf $Hd $Hb $Hcap] as %b' ⟨-, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthUserC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn
    · iintro %h
      iapply Hfr
      ipureintro; first | exact ⟨rfl, h⟩ | exact h
  -- PbModelIsInit()
  · intro l (c : AuthUserC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthUserC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authUserAny (GF := GF) l $$ [Hl]
    · unfold authUserAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthUserC, authUserStrOk c₀ →
        (pbAuthUserC (GF := GF)).data.ufValid c₀ → bs = authUserEnc c₀ →
        authUserDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authUserDecodeC_of_enc bs hbl c₀ ((pbAuthUserC_ufValid c₀).1 hu) hm he
    cases hc : authUserDecodeC bs with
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
      · simp only [pbAuthUserC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authUserDecodeC bs = some c
        exact hc
      · have := authUserDecodeC_size hc
        show authUserSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthUserC_ufValid c).2 (authUserDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthUserC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold authUserRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := authUserRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbAuthUserC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthUserC_ufValid c).2 Hu, fun _ => rfl⟩

set_option synthInstance.maxSize 512 in
/-- `PbModelAppend(b, true)` on a fresh owned message at given references: its struct split into its fields. -/
theorem authUserAppend_ownP (wp_Append : User.PbModelAppend.spec (GF := GF) (hG := hG))
    (l : Loc) (c : AuthUserC) (r : AuthUserRefs) (b : GoSlice) (bs : List w8) (hm : authUserStrOk c)
    (hbs : bs.length + authUserSize c < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserOwnPFresh l c r ∗ b ↦* bs ∗
        ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType authpb.User.ty @!! go!"PbModelAppend")) (Val #b))
        (Val #true))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        authUserOwnPFresh l c r ∗ b' ↦* (bs ++ authUserEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨Hown, Hb, Hcap⟩
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  iunfold authUserOwnPFresh at Hown
  icases Hown with ⟨Hown, #Hsf⟩
  iunfold authUserOwnP at Hown
  icases Hown with ⟨%st, Hl, Hd, %Huf⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  iStructNamed Hl
  ihave Hf : authUserFields (GF := GF) l (DFrac.own 1) r $$ [Name Password Roles Options unknownFields]
  · unfold authUserFields authUserVis; iframe
  wp_apply (wp_Append l (DFrac.own 1) r c b bs true Hl0 hm hbs) $$ [$Hat $Hf $Hd $Hb $Hcap]
    as %b' ⟨Hf, Hd, Hb', Hcap', Hkp⟩
  · simp only [↓reduceIte]; iexact Hsf
  iapply HΦ
  iframe Hb' Hcap' Hkp
  unfold authUserOwnPFresh authUserOwnP authUserFields authUserVis
  icases Hf with ⟨⟨Name, Password, Roles, Options⟩, unknownFields⟩
  iframe Hsf
  iexists st
  iframe Hd
  isplitl
  · iapply typedPointsto_combine _ _ _ Hl0
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ipureintro; exact Huf

@[simp] theorem pbAuthUserO_ownC : (pbAuthUserO (GF := GF)).ownC = authUserOwnC := rfl
@[simp] theorem pbAuthUserO_ownCFresh : (pbAuthUserO (GF := GF)).ownCFresh = authUserOwnFresh := rfl
@[simp] theorem pbAuthUserO_anyC : (pbAuthUserO (GF := GF)).anyC = authUserAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`authpb.User`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthUserC_ownedOk
    (wp_SizeOwned : User.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : User.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : User.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : User.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : User.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : User.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthUserC (GF := GF)) pbAuthUserO := by
  unfold PbOwnedOk
  simp only [pbAuthUserC_ty, pbAuthUserC_blank, pbAuthUserC_size, pbAuthUserC_decC, pbAuthUserO_ownC,
    pbAuthUserO_ownCFresh, pbAuthUserO_anyC, pbEncC_pbAuthUserC]
  try dsimp only [pbAuthUserO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthUserC) E; exact authUserDecC_freeze l c E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val authpb.User) : IProp GF) ⊢ authUserAny l
    iintro H; unfold authUserAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthUserC)
    unfold authUserOwnC authUserOwnP authUserAny
    iintro ⟨%r, %sc, %st, Hl, -⟩
    iexists _; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthUserC)
    unfold authUserOwnFresh authUserOwnPFresh authUserOwnC
    iintro ⟨%r, H, -⟩
    iexists r, _; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthUserC)
    show authUserOwnC (GF := GF) l c ⊢ ⌜(pbAuthUserC (GF := GF)).data.ufValid c⌝
    unfold authUserOwnC
    iintro ⟨%r, %sc, H⟩
    ihave %Hu := authUserOwnP_valid l c r sc $$ H
    ipureintro; exact (pbAuthUserC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthUserC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserOwnC at Hown
    icases Hown with ⟨%r, %sc, Hown⟩
    wp_apply (wp_SizeOwned l c r sc false hsz) $$ [$Hat $Hown] as %n ⟨%Hn, Hown⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn
    unfold authUserOwnFresh
    iexists r; iexact Hown
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthUserC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserOwnFresh at Hown
    icases Hown with ⟨%r, Hown⟩
    iunfold authUserOwnPFresh at Hown
    icases Hown with ⟨Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c r _ true hsz) $$ [$Hat $Hown] as %n ⟨%Hn, Hown⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    iapply HΦ
    isplitr
    · ipureintro; exact Hn
    unfold authUserOwnFresh
    iexists r; iexact Hown
  -- PbModelAppend(b, true) on a fresh owned message
  · intro l (c : AuthUserC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserOwnFresh at Hown
    icases Hown with ⟨%r, Hown⟩
    wp_apply (authUserAppend_ownP wp_Append l c r b bs hm hbs) $$ [$Hat $Hown $Hb $Hcap]
      as %b' ⟨Hown, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbAuthUserC]
    iframe Hb' Hcap' Hkp
    unfold authUserOwnFresh
    iexists r; iexact Hown
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthUserC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthUserC)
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
    have hrt : ∀ c₀ : AuthUserC, authUserStrOk c₀ →
        (pbAuthUserC (GF := GF)).data.ufValid c₀ → bs = authUserEnc c₀ →
        authUserDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authUserDecodeC_of_enc bs hbl c₀ ((pbAuthUserC_ufValid c₀).1 hu) hm he
    cases hc : authUserDecodeC bs with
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
        · simp only [pbAuthUserC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authUserDecodeC bs = some c
          exact hc
        · have := authUserDecodeC_size hc
          show authUserSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthUserC_ufValid c).2 (authUserDecodeC_valid hc).1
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

/-- **An owned `User` whose references the caller fixes marshals** (`PbOwnedMarshalOk`). -/
theorem pbAuthUserOAt_marshalOk
    (wp_SizeOwned : User.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : User.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : User.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : User.PbModelIsNil.spec (GF := GF) (hG := hG)) (r : AuthUserRefs) :
    PbOwnedMarshalOk (pbAuthUserC (GF := GF)) (pbAuthUserOAt r) where
  ufValid l c := by
    show iprop(∃ sc : w32, authUserOwnP (GF := GF) l c r sc) ⊢ _
    iintro ⟨%sc, H⟩
    ihave %Hu := authUserOwnP_valid l c r sc $$ H
    ipureintro; exact (pbAuthUserC_ufValid c).2 Hu
  size l c hsz := by
    simp only [pbAuthUserC_ty, pbAuthUserC_size, pbAuthUserOAt] at hsz ⊢
    wp_start_folded as ⟨%sc, Hown⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_SizeOwned l c r sc false hsz) $$ [$Hat $Hown] as %n ⟨%Hn, Hown⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn
  append l c b bs hm hbs := by
    exact authUserAppend_ownP wp_Append l c r b bs hm hbs
  isInit l c := by
    simp only [pbAuthUserC_ty, pbAuthUserOAt]
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  isNil l c := by
    simp only [pbAuthUserC_ty, pbAuthUserOAt]
    wp_start_folded as Hown
    wp_apply (wp_IsNil l)
    iapply HΦ
    iframe Hown
    ipureintro; intro h; simpa using h

end proof

end EtcdGrove
end Perennial

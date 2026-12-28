/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserAddRequest`** (#37 S4.3 batch F, by the S4.1 recipe,
2026-12-03): as `LeaseGrantResponse`'s (`PbLeaseGrantResponseCodecOk.lean`), its sub-message `authpb.UserAddOptions`
(frozen in the owned message, s4-design amendment 1) and three strings: a message **marshals** iff its strings
are valid UTF-8 (`pbAuthUserAddReqC_marshals`, `authUserAddReqStrOk`), which the append contracts and the round
trip take. The size-cache witness is `authUserAddReqFresh` (the level's flag and its sub-message's witness); the
round trip `authUserAddReqDecodeC_enc`, the decoded size bound `authUserAddReqDecodeC_size`
(`PbAuthUserAddRequestWire.lean`). Closed in `PbAuthUserAddRequestCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelReset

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

theorem authUserAddReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthUserAddReqC)
    (hu : authUserAddReqUfValid c₀) (hm : authUserAddReqStrOk c₀)
    (he : bs = authUserAddReqEnc c₀) : authUserAddReqDecodeC bs = some c₀ := by
  subst he
  have hl := authUserAddReqEnc_length c₀
  exact authUserAddReqDecodeC_enc c₀ hu hm (by omega)

theorem authUserAddReqFresh_sub (l : Loc) (c : AuthUserAddReqC) (ph : Loc) :
    (l.[etcdserverpb.AuthUserAddRequest, go!"Options"] ↦□ ph : IProp GF) -∗ authUserAddReqFresh l c -∗
      authUserAddReqSubFresh ph c := by
  unfold authUserAddReqFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem authUserAddReqOwnP_valid (l : Loc) (c : AuthUserAddReqC) (sc : w32) (ph : Loc) :
    authUserAddReqOwnP (GF := GF) l c sc ph ⊢ ⌜authUserAddReqUfValid c⌝ := by
  unfold authUserAddReqOwnP
  iintro ⟨%v, -, %Hv, Hh, -⟩
  ihave %H1 : ⌜∀ h, c.options = some h → ufWire userAddOptsSchema h.uf⌝ $$ [Hh]
  · cases hh : c.options with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optUao]; unfold userAddOptsRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2.2.2, H1⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.AuthUserAddRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthUserAddReqC_codecOk
    (wp_Size : AuthUserAddRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthUserAddRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthUserAddRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthUserAddRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthUserAddRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthUserAddRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthUserAddReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthUserAddReqC_ty, pbAuthUserAddReqC_roC, pbAuthUserAddReqC_blank, pbAuthUserAddReqC_size]
  refine ⟨by go_type_set, by go_type_set, authUserAddReqFresh,
    ⟨fun l c => authUserAddReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthUserAddReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authUserAddReqFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthUserAddReqC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddReqRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authUserAddReqSubs at Hsubs
    icases Hsubs with ⟨%ph, #HN, #HW, #HH, #HE, #Hh⟩
    ihave #Hsf := authUserAddReqFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl hm hbs)
      $$ [$Hat $HN $HW $HH $HE $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthUserAddReqC)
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
  · intro l (c : AuthUserAddReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthUserAddReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authUserAddReqAny (GF := GF) l $$ [Hl]
    · unfold authUserAddReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthUserAddReqC, authUserAddReqStrOk c₀ →
        (pbAuthUserAddReqC (GF := GF)).data.ufValid c₀ → bs = authUserAddReqEnc c₀ →
        authUserAddReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authUserAddReqDecodeC_of_enc bs hbl c₀ ((pbAuthUserAddReqC_ufValid c₀).1 hu) hm he
    cases hc : authUserAddReqDecodeC bs with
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
      · simp only [pbAuthUserAddReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authUserAddReqDecodeC bs = some c
        exact hc
      · have := authUserAddReqDecodeC_size hc
        show authUserAddReqSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthUserAddReqC_ufValid c).2 (authUserAddReqDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthUserAddReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold authUserAddReqRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := authUserAddReqRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbAuthUserAddReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthUserAddReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthUserAddReqO_ownC : (pbAuthUserAddReqO (GF := GF)).ownC = authUserAddReqOwnC := rfl
@[simp] theorem pbAuthUserAddReqO_ownCFresh : (pbAuthUserAddReqO (GF := GF)).ownCFresh = authUserAddReqOwnFresh := rfl
@[simp] theorem pbAuthUserAddReqO_anyC : (pbAuthUserAddReqO (GF := GF)).anyC = authUserAddReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthUserAddRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthUserAddReqC_ownedOk
    (wp_SizeOwned : AuthUserAddRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthUserAddRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthUserAddRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthUserAddRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthUserAddRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthUserAddRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthUserAddReqC (GF := GF)) pbAuthUserAddReqO := by
  unfold PbOwnedOk
  simp only [pbAuthUserAddReqC_ty, pbAuthUserAddReqC_blank, pbAuthUserAddReqC_size, pbAuthUserAddReqC_decC, pbAuthUserAddReqO_ownC,
    pbAuthUserAddReqO_ownCFresh, pbAuthUserAddReqO_anyC, pbEncC_pbAuthUserAddReqC]
  try dsimp only [pbAuthUserAddReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthUserAddReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthUserAddRequest) : IProp GF) ⊢ authUserAddReqAny l
    iintro H; unfold authUserAddReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthUserAddReqC)
    unfold authUserAddReqOwnC authUserAddReqOwnP authUserAddReqAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthUserAddReqC)
    unfold authUserAddReqOwnFresh authUserAddReqOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthUserAddReqC)
    show authUserAddReqOwnC (GF := GF) l c ⊢ ⌜(pbAuthUserAddReqC (GF := GF)).data.ufValid c⌝
    unfold authUserAddReqOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := authUserAddReqOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbAuthUserAddReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthUserAddReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddReqOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authUserAddReqOwnFresh
    iexists ph
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthUserAddReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddReqOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authUserAddReqOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : AuthUserAddReqC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddReqOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold authUserAddReqOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hnm, hpw, hph, her, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, NMv, PWv, PH, ERv, us, S⟩
    simp only at hnm hpw hph her hsc
    subst NMv PWv PH ERv S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0 hm hbs)
      $$ [$Hat $Name $Password $Options $HashedPassword $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Name, Password, Options, HashedPassword, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbAuthUserAddReqC]
    iframe Hb' Hcap' Hkp
    unfold authUserAddReqOwnFresh authUserAddReqOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.AuthUserAddRequest.mk st c.name c.password ph c.hashedPassword us
      (cacheStore (authUserAddReqSize c)))
    isplitl [state Name Password Options HashedPassword HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
    iframe Hh
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthUserAddReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthUserAddReqC)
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
    have hrt : ∀ c₀ : AuthUserAddReqC, authUserAddReqStrOk c₀ →
        (pbAuthUserAddReqC (GF := GF)).data.ufValid c₀ → bs = authUserAddReqEnc c₀ →
        authUserAddReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authUserAddReqDecodeC_of_enc bs hbl c₀ ((pbAuthUserAddReqC_ufValid c₀).1 hu) hm he
    cases hc : authUserAddReqDecodeC bs with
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
        · simp only [pbAuthUserAddReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authUserAddReqDecodeC bs = some c
          exact hc
        · have := authUserAddReqDecodeC_size hc
          show authUserAddReqSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthUserAddReqC_ufValid c).2 (authUserAddReqDecodeC_valid hc).1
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
/-- **`etcdserverpb.AuthUserAddRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); a nil error only for a
content that marshals. -/
theorem pbAuthUserAddReqC_exactOk
    (wp_Size : AuthUserAddRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthUserAddRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthUserAddRequest.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthUserAddReqC (GF := GF)) pbAuthUserAddReqO
      (fun c => (pbAuthUserAddReqC (GF := GF)).data.marshals ((pbAuthUserAddReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthUserAddReqC_ty, pbAuthUserAddReqC_roC, pbAuthUserAddReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthUserAddReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthUserAddReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddReqOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold authUserAddReqOwnC
    iexists sc', ph
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthUserAddReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddReqRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authUserAddReqSubs at Hsubs
    icases Hsubs with ⟨%ph, #HN, #HW, #HH, #HE, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl)
      $$ [$Hat $HN $HW $HH $HE $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbAuthUserAddReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbAuthUserAddReqC_marshals c).2 hq
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthUserAddReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserAddReqOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    iunfold authUserAddReqOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hnm, hpw, hph, her, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, NMv, PWv, PH, ERv, us, S⟩
    simp only at hnm hpw hph her hsc
    subst NMv PWv PH ERv S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0)
      $$ [$Hat $Name $Password $Options $HashedPassword $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Name, Password, Options, HashedPassword, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold authUserAddReqOwnC authUserAddReqOwnP
      iexists _, ph
      iexists (etcdserverpb.AuthUserAddRequest.mk st c.name c.password ph c.hashedPassword us
        _)
      isplitl [state Name Password Options HashedPassword HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbAuthUserAddReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbAuthUserAddReqC_marshals c).2 hq

end proof

end EtcdGrove
end Perennial

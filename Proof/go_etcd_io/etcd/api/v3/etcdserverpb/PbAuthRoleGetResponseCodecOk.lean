/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleGetResponse`** (#37 S4.3 batch H, 2026-12-04, by the S4.1 recipe: `LeaseLeasesResponse`'s): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for the first nested type. The size-cache witness is `authRoleGetRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `authRoleGetRespDecodeC_enc`, the decoded size bound `authRoleGetRespDecodeC_size`
(`PbAuthRoleGetResponseWire.lean`). Closed in `PbAuthRoleGetResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelReset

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

theorem authRoleGetRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthRoleGetRespC)
    (hu : authRoleGetRespUfValid c₀) (he : bs = authRoleGetRespEnc c₀) : authRoleGetRespDecodeC bs = some c₀ := by
  subst he
  have hl := authRoleGetRespEnc_length c₀
  exact authRoleGetRespDecodeC_enc c₀ hu (by omega)

theorem authRoleGetRespFresh_sub (l : Loc) (c : AuthRoleGetRespC) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    (l.[etcdserverpb.AuthRoleGetResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.AuthRoleGetResponse, go!"Perm"] ↦□ ss -∗ ss ↦*□ ps -∗ authRoleGetRespFresh l c -∗
      authRoleGetRespSubFresh ph ps c := by
  unfold authRoleGetRespFresh
  iintro #HH #HP #HS ⟨-, %ph', %ss', %ps', #HH', #HP', #HS', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem authRoleGetRespOwnP_valid (l : Loc) (c : AuthRoleGetRespC) (sc : w32) (ph : Loc) (ss : GoSlice)
    (ps : List Loc) :
    authRoleGetRespOwnP (GF := GF) l c sc ph ss ps ⊢ ⌜authRoleGetRespUfValid c⌝ := by
  unfold authRoleGetRespOwnP
  iintro ⟨%v, -, %Hv, Hh, -, Hks, -⟩
  ihave %H2 := permsRoC_valid ps c.perm $$ Hks
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2, H1, H2⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.AuthRoleGetResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthRoleGetRespC_codecOk
    (wp_Size : AuthRoleGetResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthRoleGetResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleGetResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleGetResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleGetResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthRoleGetResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthRoleGetRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthRoleGetRespC_ty, pbAuthRoleGetRespC_roC, pbAuthRoleGetRespC_blank, pbAuthRoleGetRespC_size]
  refine ⟨by go_type_set, by go_type_set, authRoleGetRespFresh,
    ⟨fun l c => authRoleGetRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthRoleGetRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then authRoleGetRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : AuthRoleGetRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGetRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authRoleGetRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HP, #HS, #Hh, #Hks⟩
    ihave #Hsf := authRoleGetRespFresh_sub l c ph ss ps $$ HH HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ss ps us c b bs true Hl hbs)
      $$ [$Hat $HH $HP $HS $Hh $Hks $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthRoleGetRespC)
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
  · intro l (c : AuthRoleGetRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthRoleGetRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authRoleGetRespAny (GF := GF) l $$ [Hl]
    · unfold authRoleGetRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthRoleGetRespC, (pbAuthRoleGetRespC (GF := GF)).data.ufValid c₀ → bs = authRoleGetRespEnc c₀ →
        authRoleGetRespDecodeC bs = some c₀ := fun c₀ hu he =>
      authRoleGetRespDecodeC_of_enc bs hbl c₀ ((pbAuthRoleGetRespC_ufValid c₀).1 hu) he
    cases hc : authRoleGetRespDecodeC bs with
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
      · simp only [pbAuthRoleGetRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authRoleGetRespDecodeC bs = some c
        exact hc
      · have := authRoleGetRespDecodeC_size hc
        show authRoleGetRespSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthRoleGetRespC_ufValid c).2 (authRoleGetRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthRoleGetRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold authRoleGetRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := authRoleGetRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbAuthRoleGetRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthRoleGetRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthRoleGetRespO_ownC : (pbAuthRoleGetRespO (GF := GF)).ownC = authRoleGetRespOwnC := rfl
@[simp] theorem pbAuthRoleGetRespO_ownCFresh : (pbAuthRoleGetRespO (GF := GF)).ownCFresh = authRoleGetRespOwnFresh := rfl
@[simp] theorem pbAuthRoleGetRespO_anyC : (pbAuthRoleGetRespO (GF := GF)).anyC = authRoleGetRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthRoleGetResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthRoleGetRespC_ownedOk
    (wp_SizeOwned : AuthRoleGetResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleGetResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleGetResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleGetResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleGetResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthRoleGetResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthRoleGetRespC (GF := GF)) pbAuthRoleGetRespO := by
  unfold PbOwnedOk
  simp only [pbAuthRoleGetRespC_ty, pbAuthRoleGetRespC_blank, pbAuthRoleGetRespC_size, pbAuthRoleGetRespC_decC, pbAuthRoleGetRespO_ownC,
    pbAuthRoleGetRespO_ownCFresh, pbAuthRoleGetRespO_anyC, pbEncC_pbAuthRoleGetRespC]
  try dsimp only [pbAuthRoleGetRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthRoleGetRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthRoleGetResponse) : IProp GF) ⊢ authRoleGetRespAny l
    iintro H; unfold authRoleGetRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthRoleGetRespC)
    unfold authRoleGetRespOwnC authRoleGetRespOwnP authRoleGetRespAny
    iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthRoleGetRespC)
    unfold authRoleGetRespOwnFresh authRoleGetRespOwnC
    iintro ⟨%ph, %ss, %ps, H, -⟩
    iexists _, ph, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthRoleGetRespC)
    show authRoleGetRespOwnC (GF := GF) l c ⊢ ⌜(pbAuthRoleGetRespC (GF := GF)).data.ufValid c⌝
    unfold authRoleGetRespOwnC
    iintro ⟨%sc, %ph, %ss, %ps, H⟩
    ihave %Hu := authRoleGetRespOwnP_valid l c sc ph ss ps $$ H
    ipureintro; exact (pbAuthRoleGetRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthRoleGetRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGetRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authRoleGetRespOwnFresh
    iexists ph, ss, ps
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthRoleGetRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGetRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold authRoleGetRespOwnFresh
    iexists ph, ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : AuthRoleGetRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGetRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    iunfold authRoleGetRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, SS, us, S⟩
    simp only at hph hss hsc
    subst PH SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ss ps us c b bs true Hl0 hbs)
      $$ [$Hat $Header $Perm $HS $Hh $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, Perm, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbAuthRoleGetRespC]
    iframe Hb' Hcap' Hkp
    unfold authRoleGetRespOwnFresh authRoleGetRespOwnP
    iexists ph, ss, ps
    iframe Hsf
    iexists (etcdserverpb.AuthRoleGetResponse.mk st ph ss us (cacheStore (authRoleGetRespSize c)))
    isplitl [state Header Perm HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
    iframe Hh Hks
    isplitl [HS]
    · iexists ds; iexact HS
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthRoleGetRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthRoleGetRespC)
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
    have hrt : ∀ c₀ : AuthRoleGetRespC, (pbAuthRoleGetRespC (GF := GF)).data.ufValid c₀ → bs = authRoleGetRespEnc c₀ →
        authRoleGetRespDecodeC bs = some c₀ := fun c₀ hu he =>
      authRoleGetRespDecodeC_of_enc bs hbl c₀ ((pbAuthRoleGetRespC_ufValid c₀).1 hu) he
    cases hc : authRoleGetRespDecodeC bs with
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
        · simp only [pbAuthRoleGetRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authRoleGetRespDecodeC bs = some c
          exact hc
        · have := authRoleGetRespDecodeC_size hc
          show authRoleGetRespSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthRoleGetRespC_ufValid c).2 (authRoleGetRespDecodeC_valid hc)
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
/-- **`etcdserverpb.AuthRoleGetResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbAuthRoleGetRespC_exactOk
    (wp_Size : AuthRoleGetResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthRoleGetResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleGetResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthRoleGetRespC (GF := GF)) pbAuthRoleGetRespO
      (fun c => (pbAuthRoleGetRespC (GF := GF)).data.marshals ((pbAuthRoleGetRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthRoleGetRespC_ty, pbAuthRoleGetRespC_roC, pbAuthRoleGetRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthRoleGetRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthRoleGetRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGetRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold authRoleGetRespOwnC
    iexists sc', ph, ss, ps
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthRoleGetRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGetRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold authRoleGetRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HP, #HS, #Hh, #Hks⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ss ps us c b bs true Hl)
      $$ [$Hat $HH $HP $HS $Hh $Hks $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbAuthRoleGetRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthRoleGetRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGetRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    iunfold authRoleGetRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, SS, us, S⟩
    simp only at hph hss hsc
    subst PH SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ss ps us c b bs true Hl0)
      $$ [$Hat $Header $Perm $HS $Hh $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, Perm, HS, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold authRoleGetRespOwnC authRoleGetRespOwnP
      iexists _, ph, ss, ps
      iexists (etcdserverpb.AuthRoleGetResponse.mk st ph ss us _)
      isplitl [state Header Perm HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
      iframe Hh Hks
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbAuthRoleGetRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

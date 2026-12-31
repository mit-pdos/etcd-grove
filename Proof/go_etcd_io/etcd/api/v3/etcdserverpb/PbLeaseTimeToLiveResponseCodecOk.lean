/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseTimeToLiveResponse`** (#37 S4.3 batch F, by the S4.1 recipe, 2026-12-03): as `LeaseTimeToLiveResponse`'s
(`PbLeaseTimeToLiveResponseCodecOk.lean`), its repeated field one of frozen `bytes` (`keysFz`) instead of frozen
sub-messages. The size-cache witness is `leaseTTLRespFresh` (the level's flag and its `Header`'s witness);
the owned message holds a frozen `Header` and frozen keys (s4-design amendment 1); the round trip
`leaseTTLRespDecodeC_enc`, the decoded size bound `leaseTTLRespDecodeC_size`
(`PbLeaseTimeToLiveResponseWire.lean`). Closed in `PbLeaseTimeToLiveResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelReset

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

theorem leaseTTLRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : LeaseTTLRespC)
    (hu : leaseTTLRespUfValid c₀) (he : bs = leaseTTLRespEnc c₀) : leaseTTLRespDecodeC bs = some c₀ := by
  subst he
  have hl := leaseTTLRespEnc_length c₀
  exact leaseTTLRespDecodeC_enc c₀ hu (by omega)

theorem leaseTTLRespFresh_sub (l : Loc) (c : LeaseTTLRespC) (ph : Loc) :
    (l.[etcdserverpb.LeaseTimeToLiveResponse, go!"Header"] ↦□ ph : IProp GF) -∗ leaseTTLRespFresh l c -∗
      leaseTTLRespSubFresh ph c := by
  unfold leaseTTLRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem leaseTTLRespOwnP_valid (l : Loc) (c : LeaseTTLRespC) (sc : w32) (ph : Loc) (ks : GoSlice)
    (ss : List GoSlice) :
    leaseTTLRespOwnP (GF := GF) l c sc ph ks ss ⊢ ⌜leaseTTLRespUfValid c⌝ := by
  unfold leaseTTLRespOwnP
  iintro ⟨%v, -, %Hv, Hh, -⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2.2.2.2, H1⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.LeaseTimeToLiveResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbLeaseTTLRespC_codecOk
    (wp_Size : LeaseTimeToLiveResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : LeaseTimeToLiveResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : LeaseTimeToLiveResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : LeaseTimeToLiveResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeaseTimeToLiveResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : LeaseTimeToLiveResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbLeaseTTLRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbLeaseTTLRespC_ty, pbLeaseTTLRespC_roC, pbLeaseTTLRespC_blank, pbLeaseTTLRespC_size]
  refine ⟨by go_type_set, by go_type_set, leaseTTLRespFresh,
    ⟨fun l c => leaseTTLRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : LeaseTTLRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then leaseTTLRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : LeaseTTLRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseTTLRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold leaseTTLRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ks, %ss, #HH, #HI, #HT, #HG, #HK, #HS, #Hk, #Hh⟩
    ihave #Hsf := leaseTTLRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ks ss us c b bs true Hl hbs)
      $$ [$Hat $HH $HI $HT $HG $HK $HS $Hk $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : LeaseTTLRespC)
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
  · intro l (c : LeaseTTLRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : LeaseTTLRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : leaseTTLRespAny (GF := GF) l $$ [Hl]
    · unfold leaseTTLRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : LeaseTTLRespC, (pbLeaseTTLRespC (GF := GF)).data.ufValid c₀ → bs = leaseTTLRespEnc c₀ →
        leaseTTLRespDecodeC bs = some c₀ := fun c₀ hu he =>
      leaseTTLRespDecodeC_of_enc bs hbl c₀ ((pbLeaseTTLRespC_ufValid c₀).1 hu) he
    cases hc : leaseTTLRespDecodeC bs with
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
      · simp only [pbLeaseTTLRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show leaseTTLRespDecodeC bs = some c
        exact hc
      · have := leaseTTLRespDecodeC_size hc
        show leaseTTLRespSize c ≤ 2 * bs.length
        omega
      · exact (pbLeaseTTLRespC_ufValid c).2 (leaseTTLRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : LeaseTTLRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold leaseTTLRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := leaseTTLRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbLeaseTTLRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbLeaseTTLRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbLeaseTTLRespO_ownC : (pbLeaseTTLRespO (GF := GF)).ownC = leaseTTLRespOwnC := rfl
@[simp] theorem pbLeaseTTLRespO_ownCFresh : (pbLeaseTTLRespO (GF := GF)).ownCFresh = leaseTTLRespOwnFresh := rfl
@[simp] theorem pbLeaseTTLRespO_anyC : (pbLeaseTTLRespO (GF := GF)).anyC = leaseTTLRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.LeaseTimeToLiveResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbLeaseTTLRespC_ownedOk
    (wp_SizeOwned : LeaseTimeToLiveResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : LeaseTimeToLiveResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : LeaseTimeToLiveResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : LeaseTimeToLiveResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeaseTimeToLiveResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : LeaseTimeToLiveResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbLeaseTTLRespC (GF := GF)) pbLeaseTTLRespO := by
  unfold PbOwnedOk
  simp only [pbLeaseTTLRespC_ty, pbLeaseTTLRespC_blank, pbLeaseTTLRespC_size, pbLeaseTTLRespC_decC, pbLeaseTTLRespO_ownC,
    pbLeaseTTLRespO_ownCFresh, pbLeaseTTLRespO_anyC, pbEncC_pbLeaseTTLRespC]
  try dsimp only [pbLeaseTTLRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : LeaseTTLRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.LeaseTimeToLiveResponse) : IProp GF) ⊢ leaseTTLRespAny l
    iintro H; unfold leaseTTLRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : LeaseTTLRespC)
    unfold leaseTTLRespOwnC leaseTTLRespOwnP leaseTTLRespAny
    iintro ⟨%sc, %ph, %ks, %ss, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : LeaseTTLRespC)
    unfold leaseTTLRespOwnFresh leaseTTLRespOwnC
    iintro ⟨%ph, %ks, %ss, H, -⟩
    iexists _, ph, ks, ss; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : LeaseTTLRespC)
    show leaseTTLRespOwnC (GF := GF) l c ⊢ ⌜(pbLeaseTTLRespC (GF := GF)).data.ufValid c⌝
    unfold leaseTTLRespOwnC
    iintro ⟨%sc, %ph, %ks, %ss, H⟩
    ihave %Hu := leaseTTLRespOwnP_valid l c sc ph ks ss $$ H
    ipureintro; exact (pbLeaseTTLRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : LeaseTTLRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseTTLRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ks, %ss, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ks ss false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold leaseTTLRespOwnFresh
    iexists ph, ks, ss
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : LeaseTTLRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseTTLRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ks, %ss, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph ks ss true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold leaseTTLRespOwnFresh
    iexists ph, ks, ss
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : LeaseTTLRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseTTLRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ks, %ss, Hown, #Hsf⟩
    iunfold leaseTTLRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hk, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hid, httl, hgt, hks, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, IDv, TTLv, GTv, KS, us, S⟩
    simp only at hph hid httl hgt hks hsc
    subst PH IDv TTLv GTv KS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ks ss us c b bs true Hl0 hbs)
      $$ [$Hat $Header $ID $TTL $GrantedTTL $Keys $HS $Hk $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, ID, TTL, GrantedTTL, Keys, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbLeaseTTLRespC]
    iframe Hb' Hcap' Hkp
    unfold leaseTTLRespOwnFresh leaseTTLRespOwnP
    iexists ph, ks, ss
    iframe Hsf
    iexists (etcdserverpb.LeaseTimeToLiveResponse.mk st ph c.id c.ttl c.grantedTtl ks us
      (cacheStore (leaseTTLRespSize c)))
    isplitl [state Header ID TTL GrantedTTL Keys HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
    iframe Hh Hk
    isplitl [HS]
    · iexists ds; iexact HS
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : LeaseTTLRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : LeaseTTLRespC)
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
    have hrt : ∀ c₀ : LeaseTTLRespC, (pbLeaseTTLRespC (GF := GF)).data.ufValid c₀ → bs = leaseTTLRespEnc c₀ →
        leaseTTLRespDecodeC bs = some c₀ := fun c₀ hu he =>
      leaseTTLRespDecodeC_of_enc bs hbl c₀ ((pbLeaseTTLRespC_ufValid c₀).1 hu) he
    cases hc : leaseTTLRespDecodeC bs with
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
        · simp only [pbLeaseTTLRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show leaseTTLRespDecodeC bs = some c
          exact hc
        · have := leaseTTLRespDecodeC_size hc
          show leaseTTLRespSize c ≤ 2 * bs.length
          omega
        · exact (pbLeaseTTLRespC_ufValid c).2 (leaseTTLRespDecodeC_valid hc)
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
/-- **`etcdserverpb.LeaseTimeToLiveResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbLeaseTTLRespC_exactOk
    (wp_Size : LeaseTimeToLiveResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : LeaseTimeToLiveResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : LeaseTimeToLiveResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbLeaseTTLRespC (GF := GF)) pbLeaseTTLRespO
      (fun c => (pbLeaseTTLRespC (GF := GF)).data.marshals ((pbLeaseTTLRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbLeaseTTLRespC_ty, pbLeaseTTLRespC_roC, pbLeaseTTLRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : LeaseTTLRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : LeaseTTLRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseTTLRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ks, %ss, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ks ss false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold leaseTTLRespOwnC
    iexists sc', ph, ks, ss
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : LeaseTTLRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseTTLRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold leaseTTLRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ks, %ss, #HH, #HI, #HT, #HG, #HK, #HS, #Hk, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ks ss us c b bs true Hl)
      $$ [$Hat $HH $HI $HT $HG $HK $HS $Hk $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbLeaseTTLRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : LeaseTTLRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseTTLRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ks, %ss, Hown⟩
    iunfold leaseTTLRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hk, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hid, httl, hgt, hks, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, IDv, TTLv, GTv, KS, us, S⟩
    simp only at hph hid httl hgt hks hsc
    subst PH IDv TTLv GTv KS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ks ss us c b bs true Hl0)
      $$ [$Hat $Header $ID $TTL $GrantedTTL $Keys $HS $Hk $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, ID, TTL, GrantedTTL, Keys, HS, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold leaseTTLRespOwnC leaseTTLRespOwnP
      iexists _, ph, ks, ss
      iexists (etcdserverpb.LeaseTimeToLiveResponse.mk st ph c.id c.ttl c.grantedTtl ks us
        _)
      isplitl [state Header ID TTL GrantedTTL Keys HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hk
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbLeaseTTLRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

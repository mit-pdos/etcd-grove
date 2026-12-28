/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.HashKVResponse`** (#37 S4.3 batch I, by the S4.1 recipe, 2026-12-04): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), as `LeaseKeepAliveResponse`'s with `HashResponse`'s `uint32`. The size-cache witness is `hashKVRespFresh` (the level's flag and its sub-message's witness); the
owned message holds a frozen sub-message (s4-design amendment 1); the round trip `hashKVRespDecodeC_enc`,
the decoded size bound `hashKVRespDecodeC_size` (`PbHashKVResponseWire.lean`). Closed in `PbHashKVResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelReset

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

theorem hashKVRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : HashKVRespC)
    (hu : hashKVRespUfValid c₀)
    (he : bs = hashKVRespEnc c₀) : hashKVRespDecodeC bs = some c₀ := by
  subst he
  have hl := hashKVRespEnc_length c₀
  exact hashKVRespDecodeC_enc c₀ hu (by omega)

theorem hashKVRespFresh_sub (l : Loc) (c : HashKVRespC) (ph : Loc) :
    (l.[etcdserverpb.HashKVResponse, go!"Header"] ↦□ ph : IProp GF) -∗ hashKVRespFresh l c -∗
      hashKVRespSubFresh ph c := by
  unfold hashKVRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem hashKVRespOwnP_valid (l : Loc) (c : HashKVRespC) (sc : w32) (ph : Loc) :
    hashKVRespOwnP (GF := GF) l c sc ph ⊢ ⌜hashKVRespUfValid c⌝ := by
  unfold hashKVRespOwnP
  iintro ⟨%v, -, %Hv, Hh, -⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2.2.2, H1⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.HashKVResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbHashKVRespC_codecOk
    (wp_Size : HashKVResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : HashKVResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : HashKVResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : HashKVResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : HashKVResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : HashKVResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbHashKVRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbHashKVRespC_ty, pbHashKVRespC_roC, pbHashKVRespC_blank, pbHashKVRespC_size]
  refine ⟨by go_type_set, by go_type_set, hashKVRespFresh,
    ⟨fun l c => hashKVRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : HashKVRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then hashKVRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : HashKVRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold hashKVRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold hashKVRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #HZ, #HI, #HT, #Hh⟩
    ihave #Hsf := hashKVRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl hbs)
      $$ [$Hat $HH $HZ $HI $HT $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : HashKVRespC)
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
  · intro l (c : HashKVRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : HashKVRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : hashKVRespAny (GF := GF) l $$ [Hl]
    · unfold hashKVRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : HashKVRespC,
        (pbHashKVRespC (GF := GF)).data.ufValid c₀ → bs = hashKVRespEnc c₀ →
        hashKVRespDecodeC bs = some c₀ := fun c₀ hu he =>
      hashKVRespDecodeC_of_enc bs hbl c₀ ((pbHashKVRespC_ufValid c₀).1 hu) he
    cases hc : hashKVRespDecodeC bs with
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
      · simp only [pbHashKVRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show hashKVRespDecodeC bs = some c
        exact hc
      · have := hashKVRespDecodeC_size hc
        show hashKVRespSize c ≤ 2 * bs.length
        omega
      · exact (pbHashKVRespC_ufValid c).2 (hashKVRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : HashKVRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold hashKVRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := hashKVRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbHashKVRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbHashKVRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbHashKVRespO_ownC : (pbHashKVRespO (GF := GF)).ownC = hashKVRespOwnC := rfl
@[simp] theorem pbHashKVRespO_ownCFresh : (pbHashKVRespO (GF := GF)).ownCFresh = hashKVRespOwnFresh := rfl
@[simp] theorem pbHashKVRespO_anyC : (pbHashKVRespO (GF := GF)).anyC = hashKVRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.HashKVResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbHashKVRespC_ownedOk
    (wp_SizeOwned : HashKVResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : HashKVResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : HashKVResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : HashKVResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : HashKVResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : HashKVResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbHashKVRespC (GF := GF)) pbHashKVRespO := by
  unfold PbOwnedOk
  simp only [pbHashKVRespC_ty, pbHashKVRespC_blank, pbHashKVRespC_size, pbHashKVRespC_decC, pbHashKVRespO_ownC,
    pbHashKVRespO_ownCFresh, pbHashKVRespO_anyC, pbEncC_pbHashKVRespC]
  try dsimp only [pbHashKVRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : HashKVRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.HashKVResponse) : IProp GF) ⊢ hashKVRespAny l
    iintro H; unfold hashKVRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : HashKVRespC)
    unfold hashKVRespOwnC hashKVRespOwnP hashKVRespAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : HashKVRespC)
    unfold hashKVRespOwnFresh hashKVRespOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : HashKVRespC)
    show hashKVRespOwnC (GF := GF) l c ⊢ ⌜(pbHashKVRespC (GF := GF)).data.ufValid c⌝
    unfold hashKVRespOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := hashKVRespOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbHashKVRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : HashKVRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold hashKVRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold hashKVRespOwnFresh
    iexists ph
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : HashKVRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold hashKVRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold hashKVRespOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : HashKVRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold hashKVRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold hashKVRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hz, hcr, hhr, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, Zv, CRv, HRv, us, S⟩
    simp only at hph hz hcr hhr hsc
    subst PH Zv CRv HRv S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0 hbs)
      $$ [$Hat $Header $Hash $CompactRevision $HashRevision $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, Hash, CompactRevision, HashRevision, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbHashKVRespC]
    iframe Hb' Hcap' Hkp
    unfold hashKVRespOwnFresh hashKVRespOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.HashKVResponse.mk st ph c.hash c.compactRevision c.hashRevision us
      (cacheStore (hashKVRespSize c)))
    isplitl [state Header Hash CompactRevision HashRevision HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
    iframe Hh
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : HashKVRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : HashKVRespC)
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
    have hrt : ∀ c₀ : HashKVRespC,
        (pbHashKVRespC (GF := GF)).data.ufValid c₀ → bs = hashKVRespEnc c₀ →
        hashKVRespDecodeC bs = some c₀ := fun c₀ hu he =>
      hashKVRespDecodeC_of_enc bs hbl c₀ ((pbHashKVRespC_ufValid c₀).1 hu) he
    cases hc : hashKVRespDecodeC bs with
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
        · simp only [pbHashKVRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show hashKVRespDecodeC bs = some c
          exact hc
        · have := hashKVRespDecodeC_size hc
          show hashKVRespSize c ≤ 2 * bs.length
          omega
        · exact (pbHashKVRespC_ufValid c).2 (hashKVRespDecodeC_valid hc)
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
/-- **`etcdserverpb.HashKVResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbHashKVRespC_exactOk
    (wp_Size : HashKVResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : HashKVResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : HashKVResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbHashKVRespC (GF := GF)) pbHashKVRespO
      (fun c => (pbHashKVRespC (GF := GF)).data.marshals ((pbHashKVRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbHashKVRespC_ty, pbHashKVRespC_roC, pbHashKVRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : HashKVRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : HashKVRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold hashKVRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold hashKVRespOwnC
    iexists sc', ph
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : HashKVRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold hashKVRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold hashKVRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #HZ, #HI, #HT, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl)
      $$ [$Hat $HH $HZ $HI $HT $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbHashKVRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : HashKVRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold hashKVRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    iunfold hashKVRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hz, hcr, hhr, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, Zv, CRv, HRv, us, S⟩
    simp only at hph hz hcr hhr hsc
    subst PH Zv CRv HRv S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0)
      $$ [$Hat $Header $Hash $CompactRevision $HashRevision $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, Hash, CompactRevision, HashRevision, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold hashKVRespOwnC hashKVRespOwnP
      iexists _, ph
      iexists (etcdserverpb.HashKVResponse.mk st ph c.hash c.compactRevision c.hashRevision us
        _)
      isplitl [state Header Hash CompactRevision HashRevision HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbHashKVRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

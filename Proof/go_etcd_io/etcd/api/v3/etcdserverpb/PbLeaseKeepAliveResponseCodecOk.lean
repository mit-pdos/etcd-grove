/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseKeepAliveResponse`** (#37 S4.3 batch B, by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), as `LeaseGrantResponse`'s without its string. The size-cache witness is `leaseKeepAliveRespFresh` (the level's flag and its sub-message's witness); the
owned message holds a frozen sub-message (s4-design amendment 1); the round trip `leaseKeepAliveRespDecodeC_enc`,
the decoded size bound `leaseKeepAliveRespDecodeC_size` (`PbLeaseKeepAliveResponseWire.lean`). Closed in `PbLeaseKeepAliveResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelReset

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

theorem leaseKeepAliveRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : LeaseKeepAliveRespC)
    (hu : leaseKeepAliveRespUfValid c₀)
    (he : bs = leaseKeepAliveRespEnc c₀) : leaseKeepAliveRespDecodeC bs = some c₀ := by
  subst he
  have hl := leaseKeepAliveRespEnc_length c₀
  exact leaseKeepAliveRespDecodeC_enc c₀ hu (by omega)

theorem leaseKeepAliveRespFresh_sub (l : Loc) (c : LeaseKeepAliveRespC) (ph : Loc) :
    (l.[etcdserverpb.LeaseKeepAliveResponse, go!"Header"] ↦□ ph : IProp GF) -∗ leaseKeepAliveRespFresh l c -∗
      leaseKeepAliveRespSubFresh ph c := by
  unfold leaseKeepAliveRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem leaseKeepAliveRespOwnP_valid (l : Loc) (c : LeaseKeepAliveRespC) (sc : w32) (ph : Loc) :
    leaseKeepAliveRespOwnP (GF := GF) l c sc ph ⊢ ⌜leaseKeepAliveRespUfValid c⌝ := by
  unfold leaseKeepAliveRespOwnP
  iintro ⟨%v, -, %Hv, Hh, -⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2.2, H1⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.LeaseKeepAliveResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbLeaseKeepAliveRespC_codecOk
    (wp_Size : LeaseKeepAliveResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : LeaseKeepAliveResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : LeaseKeepAliveResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : LeaseKeepAliveResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeaseKeepAliveResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : LeaseKeepAliveResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbLeaseKeepAliveRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbLeaseKeepAliveRespC_ty, pbLeaseKeepAliveRespC_roC, pbLeaseKeepAliveRespC_blank, pbLeaseKeepAliveRespC_size]
  refine ⟨by go_type_set, by go_type_set, leaseKeepAliveRespFresh,
    ⟨fun l c => leaseKeepAliveRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : LeaseKeepAliveRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then leaseKeepAliveRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : LeaseKeepAliveRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseKeepAliveRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold leaseKeepAliveRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #HI, #HT, #Hh⟩
    ihave #Hsf := leaseKeepAliveRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl hbs)
      $$ [$Hat $HH $HI $HT $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : LeaseKeepAliveRespC)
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
  · intro l (c : LeaseKeepAliveRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : LeaseKeepAliveRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : leaseKeepAliveRespAny (GF := GF) l $$ [Hl]
    · unfold leaseKeepAliveRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : LeaseKeepAliveRespC,
        (pbLeaseKeepAliveRespC (GF := GF)).data.ufValid c₀ → bs = leaseKeepAliveRespEnc c₀ →
        leaseKeepAliveRespDecodeC bs = some c₀ := fun c₀ hu he =>
      leaseKeepAliveRespDecodeC_of_enc bs hbl c₀ ((pbLeaseKeepAliveRespC_ufValid c₀).1 hu) he
    cases hc : leaseKeepAliveRespDecodeC bs with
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
      · simp only [pbLeaseKeepAliveRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show leaseKeepAliveRespDecodeC bs = some c
        exact hc
      · have := leaseKeepAliveRespDecodeC_size hc
        show leaseKeepAliveRespSize c ≤ 2 * bs.length
        omega
      · exact (pbLeaseKeepAliveRespC_ufValid c).2 (leaseKeepAliveRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : LeaseKeepAliveRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold leaseKeepAliveRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := leaseKeepAliveRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbLeaseKeepAliveRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbLeaseKeepAliveRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbLeaseKeepAliveRespO_ownC : (pbLeaseKeepAliveRespO (GF := GF)).ownC = leaseKeepAliveRespOwnC := rfl
@[simp] theorem pbLeaseKeepAliveRespO_ownCFresh : (pbLeaseKeepAliveRespO (GF := GF)).ownCFresh = leaseKeepAliveRespOwnFresh := rfl
@[simp] theorem pbLeaseKeepAliveRespO_anyC : (pbLeaseKeepAliveRespO (GF := GF)).anyC = leaseKeepAliveRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.LeaseKeepAliveResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbLeaseKeepAliveRespC_ownedOk
    (wp_SizeOwned : LeaseKeepAliveResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : LeaseKeepAliveResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : LeaseKeepAliveResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : LeaseKeepAliveResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeaseKeepAliveResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : LeaseKeepAliveResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbLeaseKeepAliveRespC (GF := GF)) pbLeaseKeepAliveRespO := by
  unfold PbOwnedOk
  simp only [pbLeaseKeepAliveRespC_ty, pbLeaseKeepAliveRespC_blank, pbLeaseKeepAliveRespC_size, pbLeaseKeepAliveRespC_decC, pbLeaseKeepAliveRespO_ownC,
    pbLeaseKeepAliveRespO_ownCFresh, pbLeaseKeepAliveRespO_anyC, pbEncC_pbLeaseKeepAliveRespC]
  try dsimp only [pbLeaseKeepAliveRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : LeaseKeepAliveRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.LeaseKeepAliveResponse) : IProp GF) ⊢ leaseKeepAliveRespAny l
    iintro H; unfold leaseKeepAliveRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : LeaseKeepAliveRespC)
    unfold leaseKeepAliveRespOwnC leaseKeepAliveRespOwnP leaseKeepAliveRespAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : LeaseKeepAliveRespC)
    unfold leaseKeepAliveRespOwnFresh leaseKeepAliveRespOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : LeaseKeepAliveRespC)
    show leaseKeepAliveRespOwnC (GF := GF) l c ⊢ ⌜(pbLeaseKeepAliveRespC (GF := GF)).data.ufValid c⌝
    unfold leaseKeepAliveRespOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := leaseKeepAliveRespOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbLeaseKeepAliveRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : LeaseKeepAliveRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseKeepAliveRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold leaseKeepAliveRespOwnFresh
    iexists ph
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : LeaseKeepAliveRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseKeepAliveRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold leaseKeepAliveRespOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : LeaseKeepAliveRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseKeepAliveRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold leaseKeepAliveRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hid, httl, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, IDv, TTLv, us, S⟩
    simp only at hph hid httl hsc
    subst PH IDv TTLv S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0 hbs)
      $$ [$Hat $Header $ID $TTL $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, ID, TTL, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbLeaseKeepAliveRespC]
    iframe Hb' Hcap' Hkp
    unfold leaseKeepAliveRespOwnFresh leaseKeepAliveRespOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.LeaseKeepAliveResponse.mk st ph c.id c.ttl us (cacheStore (leaseKeepAliveRespSize c)))
    isplitl [state Header ID TTL HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
    iframe Hh
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : LeaseKeepAliveRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : LeaseKeepAliveRespC)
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
    have hrt : ∀ c₀ : LeaseKeepAliveRespC,
        (pbLeaseKeepAliveRespC (GF := GF)).data.ufValid c₀ → bs = leaseKeepAliveRespEnc c₀ →
        leaseKeepAliveRespDecodeC bs = some c₀ := fun c₀ hu he =>
      leaseKeepAliveRespDecodeC_of_enc bs hbl c₀ ((pbLeaseKeepAliveRespC_ufValid c₀).1 hu) he
    cases hc : leaseKeepAliveRespDecodeC bs with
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
        · simp only [pbLeaseKeepAliveRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show leaseKeepAliveRespDecodeC bs = some c
          exact hc
        · have := leaseKeepAliveRespDecodeC_size hc
          show leaseKeepAliveRespSize c ≤ 2 * bs.length
          omega
        · exact (pbLeaseKeepAliveRespC_ufValid c).2 (leaseKeepAliveRespDecodeC_valid hc)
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
/-- **`etcdserverpb.LeaseKeepAliveResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbLeaseKeepAliveRespC_exactOk
    (wp_Size : LeaseKeepAliveResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : LeaseKeepAliveResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : LeaseKeepAliveResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbLeaseKeepAliveRespC (GF := GF)) pbLeaseKeepAliveRespO
      (fun c => (pbLeaseKeepAliveRespC (GF := GF)).data.marshals ((pbLeaseKeepAliveRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbLeaseKeepAliveRespC_ty, pbLeaseKeepAliveRespC_roC, pbLeaseKeepAliveRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : LeaseKeepAliveRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : LeaseKeepAliveRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseKeepAliveRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold leaseKeepAliveRespOwnC
    iexists sc', ph
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : LeaseKeepAliveRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseKeepAliveRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold leaseKeepAliveRespSubs at Hsubs
    icases Hsubs with ⟨%ph, #HH, #HI, #HT, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph us c b bs true Hl)
      $$ [$Hat $HH $HI $HT $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbLeaseKeepAliveRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : LeaseKeepAliveRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseKeepAliveRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    iunfold leaseKeepAliveRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hid, httl, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, IDv, TTLv, us, S⟩
    simp only at hph hid httl hsc
    subst PH IDv TTLv S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph us c b bs true Hl0)
      $$ [$Hat $Header $ID $TTL $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, ID, TTL, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold leaseKeepAliveRespOwnC leaseKeepAliveRespOwnP
      iexists _, ph
      iexists (etcdserverpb.LeaseKeepAliveResponse.mk st ph c.id c.ttl us _)
      isplitl [state Header ID TTL HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbLeaseKeepAliveRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseLeasesResponse`** (#37 S4.3, by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for the first nested type. The size-cache witness is `leaseLeasesRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `leaseLeasesRespDecodeC_enc`, the decoded size bound `leaseLeasesRespDecodeC_size`
(`PbLeaseLeasesResponseWire.lean`). Closed in `PbLeaseLeasesResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelReset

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

theorem leaseLeasesRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : LeaseLeasesRespC)
    (hu : leaseLeasesRespUfValid c₀) (he : bs = leaseLeasesRespEnc c₀) : leaseLeasesRespDecodeC bs = some c₀ := by
  subst he
  have hl := leaseLeasesRespEnc_length c₀
  exact leaseLeasesRespDecodeC_enc c₀ hu (by omega)

theorem leaseLeasesRespFresh_sub (l : Loc) (c : LeaseLeasesRespC) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    (l.[etcdserverpb.LeaseLeasesResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.LeaseLeasesResponse, go!"Leases"] ↦□ ss -∗ ss ↦*□ ps -∗ leaseLeasesRespFresh l c -∗
      leaseLeasesRespSubFresh ph ps c := by
  unfold leaseLeasesRespFresh
  iintro #HH #HP #HS ⟨-, %ph', %ss', %ps', #HH', #HP', #HS', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem leaseLeasesRespOwnP_valid (l : Loc) (c : LeaseLeasesRespC) (sc : w32) (ph : Loc) (ss : GoSlice)
    (ps : List Loc) :
    leaseLeasesRespOwnP (GF := GF) l c sc ph ss ps ⊢ ⌜leaseLeasesRespUfValid c⌝ := by
  unfold leaseLeasesRespOwnP
  iintro ⟨%v, -, %Hv, Hh, -, Hks, -⟩
  ihave %H2 := leaseStatusesRoC_valid ps c.leases $$ Hks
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
/-- **`etcdserverpb.LeaseLeasesResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbLeaseLeasesRespC_codecOk
    (wp_Size : LeaseLeasesResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : LeaseLeasesResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : LeaseLeasesResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : LeaseLeasesResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeaseLeasesResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : LeaseLeasesResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbLeaseLeasesRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbLeaseLeasesRespC_ty, pbLeaseLeasesRespC_roC, pbLeaseLeasesRespC_blank, pbLeaseLeasesRespC_size]
  refine ⟨by go_type_set, by go_type_set, leaseLeasesRespFresh,
    ⟨fun l c => leaseLeasesRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : LeaseLeasesRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then leaseLeasesRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : LeaseLeasesRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseLeasesRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold leaseLeasesRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HP, #HS, #Hh, #Hks⟩
    ihave #Hsf := leaseLeasesRespFresh_sub l c ph ss ps $$ HH HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ss ps us c b bs true Hl hbs)
      $$ [$Hat $HH $HP $HS $Hh $Hks $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : LeaseLeasesRespC)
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
  · intro l (c : LeaseLeasesRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : LeaseLeasesRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : leaseLeasesRespAny (GF := GF) l $$ [Hl]
    · unfold leaseLeasesRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : LeaseLeasesRespC, (pbLeaseLeasesRespC (GF := GF)).data.ufValid c₀ → bs = leaseLeasesRespEnc c₀ →
        leaseLeasesRespDecodeC bs = some c₀ := fun c₀ hu he =>
      leaseLeasesRespDecodeC_of_enc bs hbl c₀ ((pbLeaseLeasesRespC_ufValid c₀).1 hu) he
    cases hc : leaseLeasesRespDecodeC bs with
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
      · simp only [pbLeaseLeasesRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show leaseLeasesRespDecodeC bs = some c
        exact hc
      · have := leaseLeasesRespDecodeC_size hc
        show leaseLeasesRespSize c ≤ 2 * bs.length
        omega
      · exact (pbLeaseLeasesRespC_ufValid c).2 (leaseLeasesRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : LeaseLeasesRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold leaseLeasesRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := leaseLeasesRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbLeaseLeasesRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbLeaseLeasesRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbLeaseLeasesRespO_ownC : (pbLeaseLeasesRespO (GF := GF)).ownC = leaseLeasesRespOwnC := rfl
@[simp] theorem pbLeaseLeasesRespO_ownCFresh : (pbLeaseLeasesRespO (GF := GF)).ownCFresh = leaseLeasesRespOwnFresh := rfl
@[simp] theorem pbLeaseLeasesRespO_anyC : (pbLeaseLeasesRespO (GF := GF)).anyC = leaseLeasesRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.LeaseLeasesResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbLeaseLeasesRespC_ownedOk
    (wp_SizeOwned : LeaseLeasesResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : LeaseLeasesResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : LeaseLeasesResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : LeaseLeasesResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeaseLeasesResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : LeaseLeasesResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbLeaseLeasesRespC (GF := GF)) pbLeaseLeasesRespO := by
  unfold PbOwnedOk
  simp only [pbLeaseLeasesRespC_ty, pbLeaseLeasesRespC_blank, pbLeaseLeasesRespC_size, pbLeaseLeasesRespC_decC, pbLeaseLeasesRespO_ownC,
    pbLeaseLeasesRespO_ownCFresh, pbLeaseLeasesRespO_anyC, pbEncC_pbLeaseLeasesRespC]
  try dsimp only [pbLeaseLeasesRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : LeaseLeasesRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.LeaseLeasesResponse) : IProp GF) ⊢ leaseLeasesRespAny l
    iintro H; unfold leaseLeasesRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : LeaseLeasesRespC)
    unfold leaseLeasesRespOwnC leaseLeasesRespOwnP leaseLeasesRespAny
    iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : LeaseLeasesRespC)
    unfold leaseLeasesRespOwnFresh leaseLeasesRespOwnC
    iintro ⟨%ph, %ss, %ps, H, -⟩
    iexists _, ph, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : LeaseLeasesRespC)
    show leaseLeasesRespOwnC (GF := GF) l c ⊢ ⌜(pbLeaseLeasesRespC (GF := GF)).data.ufValid c⌝
    unfold leaseLeasesRespOwnC
    iintro ⟨%sc, %ph, %ss, %ps, H⟩
    ihave %Hu := leaseLeasesRespOwnP_valid l c sc ph ss ps $$ H
    ipureintro; exact (pbLeaseLeasesRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : LeaseLeasesRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseLeasesRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold leaseLeasesRespOwnFresh
    iexists ph, ss, ps
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : LeaseLeasesRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseLeasesRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold leaseLeasesRespOwnFresh
    iexists ph, ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : LeaseLeasesRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseLeasesRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    iunfold leaseLeasesRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, SS, us, S⟩
    simp only at hph hss hsc
    subst PH SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ss ps us c b bs true Hl0 hbs)
      $$ [$Hat $Header $Leases $HS $Hh $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, Leases, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbLeaseLeasesRespC]
    iframe Hb' Hcap' Hkp
    unfold leaseLeasesRespOwnFresh leaseLeasesRespOwnP
    iexists ph, ss, ps
    iframe Hsf
    iexists (etcdserverpb.LeaseLeasesResponse.mk st ph ss us (cacheStore (leaseLeasesRespSize c)))
    isplitl [state Header Leases HU sizeCache]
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
  · intro l (c : LeaseLeasesRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : LeaseLeasesRespC)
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
    have hrt : ∀ c₀ : LeaseLeasesRespC, (pbLeaseLeasesRespC (GF := GF)).data.ufValid c₀ → bs = leaseLeasesRespEnc c₀ →
        leaseLeasesRespDecodeC bs = some c₀ := fun c₀ hu he =>
      leaseLeasesRespDecodeC_of_enc bs hbl c₀ ((pbLeaseLeasesRespC_ufValid c₀).1 hu) he
    cases hc : leaseLeasesRespDecodeC bs with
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
        · simp only [pbLeaseLeasesRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show leaseLeasesRespDecodeC bs = some c
          exact hc
        · have := leaseLeasesRespDecodeC_size hc
          show leaseLeasesRespSize c ≤ 2 * bs.length
          omega
        · exact (pbLeaseLeasesRespC_ufValid c).2 (leaseLeasesRespDecodeC_valid hc)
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
/-- **`etcdserverpb.LeaseLeasesResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbLeaseLeasesRespC_exactOk
    (wp_Size : LeaseLeasesResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : LeaseLeasesResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : LeaseLeasesResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbLeaseLeasesRespC (GF := GF)) pbLeaseLeasesRespO
      (fun c => (pbLeaseLeasesRespC (GF := GF)).data.marshals ((pbLeaseLeasesRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbLeaseLeasesRespC_ty, pbLeaseLeasesRespC_roC, pbLeaseLeasesRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : LeaseLeasesRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : LeaseLeasesRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseLeasesRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold leaseLeasesRespOwnC
    iexists sc', ph, ss, ps
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : LeaseLeasesRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseLeasesRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold leaseLeasesRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HP, #HS, #Hh, #Hks⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ss ps us c b bs true Hl)
      $$ [$Hat $HH $HP $HS $Hh $Hks $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbLeaseLeasesRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : LeaseLeasesRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseLeasesRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    iunfold leaseLeasesRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, SS, us, S⟩
    simp only at hph hss hsc
    subst PH SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ss ps us c b bs true Hl0)
      $$ [$Hat $Header $Leases $HS $Hh $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, Leases, HS, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold leaseLeasesRespOwnC leaseLeasesRespOwnP
      iexists _, ph, ss, ps
      iexists (etcdserverpb.LeaseLeasesResponse.mk st ph ss us _)
      isplitl [state Header Leases HU sizeCache]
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
    rw [pbEncC_pbLeaseLeasesRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

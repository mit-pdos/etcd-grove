/-
The codec and ownership contracts for `etcdserverpb.SnapshotResponse` use a
frozen optional header. The size cache witness includes the header cache.
For `PbExactOk`, successful append determines the encoded bytes and ensures
that `Version` is valid UTF-8 regardless of the cache. The linked proofs
are in `PbSnapshotResponseCodecOkLinked.lean`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelReset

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

theorem snapshotRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : SnapshotRespC)
    (hu : snapshotRespUfValid c₀) (hm : models_lab.pbcodec.utf8Valid c₀.version = true)
    (he : bs = snapshotRespEnc c₀) : snapshotRespDecodeC bs = some c₀ := by
  subst he
  have hl := snapshotRespEnc_length c₀
  exact snapshotRespDecodeC_enc c₀ hu hm (by omega)

theorem snapshotRespFresh_sub (l : Loc) (c : SnapshotRespC) (ph : Loc) :
    (l.[etcdserverpb.SnapshotResponse, go!"Header"] ↦□ ph : IProp GF) -∗ snapshotRespFresh l c -∗
      snapshotRespSubFresh ph c := by
  unfold snapshotRespFresh
  iintro #HH ⟨-, %ph', #HH', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e1
  iexact Hsf

theorem snapshotRespOwnP_valid (l : Loc) (c : SnapshotRespC) (sc : w32) (ph : Loc) :
    snapshotRespOwnP (GF := GF) l c sc ph ⊢ ⌜snapshotRespUfValid c⌝ := by
  unfold snapshotRespOwnP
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
/-- **`etcdserverpb.SnapshotResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbSnapshotRespC_codecOk
    (wp_Size : SnapshotResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : SnapshotResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : SnapshotResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : SnapshotResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : SnapshotResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : SnapshotResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbSnapshotRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbSnapshotRespC_ty, pbSnapshotRespC_roC, pbSnapshotRespC_blank, pbSnapshotRespC_size]
  refine ⟨by go_type_set, by go_type_set, snapshotRespFresh,
    ⟨fun l c => snapshotRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : SnapshotRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then snapshotRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : SnapshotRespC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold snapshotRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold snapshotRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %bl, #HH, #HI, #HT, #HB, #HE, #Hh⟩
    ihave #Hsf := snapshotRespFresh_sub l c ph $$ HH Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph DFrac.discard bl us c b bs true Hl hm hbs)
      $$ [$Hat $HH $HI $HT $HB $HE $Hh $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : SnapshotRespC)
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
  · intro l (c : SnapshotRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : SnapshotRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : snapshotRespAny (GF := GF) l $$ [Hl]
    · unfold snapshotRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : SnapshotRespC, models_lab.pbcodec.utf8Valid c₀.version = true →
        (pbSnapshotRespC (GF := GF)).data.ufValid c₀ → bs = snapshotRespEnc c₀ →
        snapshotRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      snapshotRespDecodeC_of_enc bs hbl c₀ ((pbSnapshotRespC_ufValid c₀).1 hu) hm he
    cases hc : snapshotRespDecodeC bs with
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
      · simp only [pbSnapshotRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show snapshotRespDecodeC bs = some c
        exact hc
      · have := snapshotRespDecodeC_size hc
        show snapshotRespSize c ≤ 2 * bs.length
        omega
      · exact (pbSnapshotRespC_ufValid c).2 (snapshotRespDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : SnapshotRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold snapshotRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := snapshotRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbSnapshotRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbSnapshotRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbSnapshotRespO_ownC : (pbSnapshotRespO (GF := GF)).ownC = snapshotRespOwnC := rfl
@[simp] theorem pbSnapshotRespO_ownCFresh : (pbSnapshotRespO (GF := GF)).ownCFresh = snapshotRespOwnFresh := rfl
@[simp] theorem pbSnapshotRespO_anyC : (pbSnapshotRespO (GF := GF)).anyC = snapshotRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.SnapshotResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbSnapshotRespC_ownedOk
    (wp_SizeOwned : SnapshotResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : SnapshotResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : SnapshotResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : SnapshotResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : SnapshotResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : SnapshotResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbSnapshotRespC (GF := GF)) pbSnapshotRespO := by
  unfold PbOwnedOk
  simp only [pbSnapshotRespC_ty, pbSnapshotRespC_blank, pbSnapshotRespC_size, pbSnapshotRespC_decC, pbSnapshotRespO_ownC,
    pbSnapshotRespO_ownCFresh, pbSnapshotRespO_anyC, pbEncC_pbSnapshotRespC]
  try dsimp only [pbSnapshotRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : SnapshotRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.SnapshotResponse) : IProp GF) ⊢ snapshotRespAny l
    iintro H; unfold snapshotRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : SnapshotRespC)
    unfold snapshotRespOwnC snapshotRespOwnP snapshotRespAny
    iintro ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : SnapshotRespC)
    unfold snapshotRespOwnFresh snapshotRespOwnC
    iintro ⟨%ph, H, -⟩
    iexists _, ph; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : SnapshotRespC)
    show snapshotRespOwnC (GF := GF) l c ⊢ ⌜(pbSnapshotRespC (GF := GF)).data.ufValid c⌝
    unfold snapshotRespOwnC
    iintro ⟨%sc, %ph, H⟩
    ihave %Hu := snapshotRespOwnP_valid l c sc ph $$ H
    ipureintro; exact (pbSnapshotRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : SnapshotRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold snapshotRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold snapshotRespOwnFresh
    iexists ph
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : SnapshotRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold snapshotRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold snapshotRespOwnFresh
    iexists ph
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : SnapshotRespC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold snapshotRespOwnFresh at Hown
    icases Hown with ⟨%ph, Hown, #Hsf⟩
    iunfold snapshotRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%db, HBs⟩, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hid, her, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, IDv, BL, ERv, us, S⟩
    simp only at hph hid her hsc ⊢
    subst PH IDv ERv S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph db BL us c b bs true Hl0 hm hbs)
      $$ [$Hat $Header $RemainingBytes $Blob $HBs $Version $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, RemainingBytes, Blob, HBs, Version, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbSnapshotRespC]
    iframe Hb' Hcap' Hkp
    unfold snapshotRespOwnFresh snapshotRespOwnP
    iexists ph
    iframe Hsf
    iexists (etcdserverpb.SnapshotResponse.mk st ph c.remainingBytes BL c.version us (cacheStore (snapshotRespSize c)))
    isplitl [state Header RemainingBytes Blob Version HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
    iframe Hh
    isplitl [HBs]
    · iexists db; iexact HBs
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : SnapshotRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : SnapshotRespC)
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
    have hrt : ∀ c₀ : SnapshotRespC, models_lab.pbcodec.utf8Valid c₀.version = true →
        (pbSnapshotRespC (GF := GF)).data.ufValid c₀ → bs = snapshotRespEnc c₀ →
        snapshotRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      snapshotRespDecodeC_of_enc bs hbl c₀ ((pbSnapshotRespC_ufValid c₀).1 hu) hm he
    cases hc : snapshotRespDecodeC bs with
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
        · simp only [pbSnapshotRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show snapshotRespDecodeC bs = some c
          exact hc
        · have := snapshotRespDecodeC_size hc
          show snapshotRespSize c ≤ 2 * bs.length
          omega
        · exact (pbSnapshotRespC_ufValid c).2 (snapshotRespDecodeC_valid hc).1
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
/-- Successful marshaling encodes exactly the held fields at every size,
including the header, and validates the version. -/
theorem pbSnapshotRespC_exactOk
    (wp_Size : SnapshotResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : SnapshotResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : SnapshotResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbSnapshotRespC (GF := GF)) pbSnapshotRespO
      (fun c => (pbSnapshotRespC (GF := GF)).data.marshals ((pbSnapshotRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbSnapshotRespC_ty, pbSnapshotRespC_roC, pbSnapshotRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : SnapshotRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : SnapshotRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold snapshotRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold snapshotRespOwnC
    iexists sc', ph
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : SnapshotRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold snapshotRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold snapshotRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %bl, #HH, #HI, #HT, #HB, #HE, #Hh⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph DFrac.discard bl us c b bs true Hl)
      $$ [$Hat $HH $HI $HT $HB $HE $Hh $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbSnapshotRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbSnapshotRespC_marshals c).2 hq
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : SnapshotRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold snapshotRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, Hown⟩
    iunfold snapshotRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%db, HBs⟩, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hid, her, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, IDv, BL, ERv, us, S⟩
    simp only at hph hid her hsc ⊢
    subst PH IDv ERv S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph db BL us c b bs true Hl0)
      $$ [$Hat $Header $RemainingBytes $Blob $HBs $Version $Hh $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, RemainingBytes, Blob, HBs, Version, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold snapshotRespOwnC snapshotRespOwnP
      iexists _, ph
      iexists (etcdserverpb.SnapshotResponse.mk st ph c.remainingBytes BL c.version us _)
      isplitl [state Header RemainingBytes Blob Version HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh
      isplitl [HBs]
      · iexists db; iexact HBs
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbSnapshotRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbSnapshotRespC_marshals c).2 hq

end proof

end EtcdGrove
end Perennial

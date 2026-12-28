/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DeleteRangeResponse`** (#37 S4.3, by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for the first nested type. The size-cache witness is `delRangeRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `delRangeRespDecodeC_enc`, the decoded size bound `delRangeRespDecodeC_size`
(`PbDeleteRangeResponseWire.lean`). Closed in `PbDeleteRangeResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelReset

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

theorem delRangeRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : DelRangeRespC)
    (hu : delRangeRespUfValid c₀) (he : bs = delRangeRespEnc c₀) : delRangeRespDecodeC bs = some c₀ := by
  subst he
  have hl := delRangeRespEnc_length c₀
  exact delRangeRespDecodeC_enc c₀ hu (by omega)

theorem delRangeRespFresh_sub (l : Loc) (c : DelRangeRespC) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    (l.[etcdserverpb.DeleteRangeResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.DeleteRangeResponse, go!"PrevKvs"] ↦□ ss -∗ ss ↦*□ ps -∗ delRangeRespFresh l c -∗
      delRangeRespSubFresh ph ps c := by
  unfold delRangeRespFresh
  iintro #HH #HP #HS ⟨-, %ph', %ss', %ps', #HH', #HP', #HS', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem delRangeRespOwnP_valid (l : Loc) (c : DelRangeRespC) (sc : w32) (ph : Loc) (ss : GoSlice)
    (ps : List Loc) :
    delRangeRespOwnP (GF := GF) l c sc ph ss ps ⊢ ⌜delRangeRespUfValid c⌝ := by
  unfold delRangeRespOwnP
  iintro ⟨%v, -, %Hv, Hh, -, Hks, -⟩
  ihave %H2 := kvsRoC_valid ps c.prevKvs $$ Hks
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2.2, H1, H2⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.DeleteRangeResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbDelRangeRespC_codecOk
    (wp_Size : DeleteRangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : DeleteRangeResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : DeleteRangeResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : DeleteRangeResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : DeleteRangeResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : DeleteRangeResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbDelRangeRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbDelRangeRespC_ty, pbDelRangeRespC_roC, pbDelRangeRespC_blank, pbDelRangeRespC_size]
  refine ⟨by go_type_set, by go_type_set, delRangeRespFresh,
    ⟨fun l c => delRangeRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : DelRangeRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then delRangeRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : DelRangeRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold delRangeRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold delRangeRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HD, #HP, #HS, #Hh, #Hks⟩
    ihave #Hsf := delRangeRespFresh_sub l c ph ss ps $$ HH HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ss ps us c b bs true Hl hbs)
      $$ [$Hat $HH $HD $HP $HS $Hh $Hks $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : DelRangeRespC)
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
  · intro l (c : DelRangeRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : DelRangeRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : delRangeRespAny (GF := GF) l $$ [Hl]
    · unfold delRangeRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : DelRangeRespC, (pbDelRangeRespC (GF := GF)).data.ufValid c₀ → bs = delRangeRespEnc c₀ →
        delRangeRespDecodeC bs = some c₀ := fun c₀ hu he =>
      delRangeRespDecodeC_of_enc bs hbl c₀ ((pbDelRangeRespC_ufValid c₀).1 hu) he
    cases hc : delRangeRespDecodeC bs with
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
      · simp only [pbDelRangeRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show delRangeRespDecodeC bs = some c
        exact hc
      · have := delRangeRespDecodeC_size hc
        show delRangeRespSize c ≤ 2 * bs.length
        omega
      · exact (pbDelRangeRespC_ufValid c).2 (delRangeRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : DelRangeRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold delRangeRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := delRangeRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbDelRangeRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbDelRangeRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbDelRangeRespO_ownC : (pbDelRangeRespO (GF := GF)).ownC = delRangeRespOwnC := rfl
@[simp] theorem pbDelRangeRespO_ownCFresh : (pbDelRangeRespO (GF := GF)).ownCFresh = delRangeRespOwnFresh := rfl
@[simp] theorem pbDelRangeRespO_anyC : (pbDelRangeRespO (GF := GF)).anyC = delRangeRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.DeleteRangeResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbDelRangeRespC_ownedOk
    (wp_SizeOwned : DeleteRangeResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : DeleteRangeResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : DeleteRangeResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : DeleteRangeResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : DeleteRangeResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : DeleteRangeResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbDelRangeRespC (GF := GF)) pbDelRangeRespO := by
  unfold PbOwnedOk
  simp only [pbDelRangeRespC_ty, pbDelRangeRespC_blank, pbDelRangeRespC_size, pbDelRangeRespC_decC, pbDelRangeRespO_ownC,
    pbDelRangeRespO_ownCFresh, pbDelRangeRespO_anyC, pbEncC_pbDelRangeRespC]
  try dsimp only [pbDelRangeRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : DelRangeRespC) E; exact delRangeRespDecC_own l c E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.DeleteRangeResponse) : IProp GF) ⊢ delRangeRespAny l
    iintro H; unfold delRangeRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : DelRangeRespC)
    unfold delRangeRespOwnC delRangeRespOwnP delRangeRespAny
    iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : DelRangeRespC)
    unfold delRangeRespOwnFresh delRangeRespOwnC
    iintro ⟨%ph, %ss, %ps, H, -⟩
    iexists _, ph, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : DelRangeRespC)
    show delRangeRespOwnC (GF := GF) l c ⊢ ⌜(pbDelRangeRespC (GF := GF)).data.ufValid c⌝
    unfold delRangeRespOwnC
    iintro ⟨%sc, %ph, %ss, %ps, H⟩
    ihave %Hu := delRangeRespOwnP_valid l c sc ph ss ps $$ H
    ipureintro; exact (pbDelRangeRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : DelRangeRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold delRangeRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold delRangeRespOwnFresh
    iexists ph, ss, ps
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : DelRangeRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold delRangeRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold delRangeRespOwnFresh
    iexists ph, ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : DelRangeRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold delRangeRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    iunfold delRangeRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hdl, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, DL, SS, us, S⟩
    simp only at hph hdl hss hsc
    subst PH DL SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ss ps us c b bs true Hl0 hbs)
      $$ [$Hat $Header $Deleted $PrevKvs $HS $Hh $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, Deleted, PrevKvs, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbDelRangeRespC]
    iframe Hb' Hcap' Hkp
    unfold delRangeRespOwnFresh delRangeRespOwnP
    iexists ph, ss, ps
    iframe Hsf
    iexists (etcdserverpb.DeleteRangeResponse.mk st ph c.deleted ss us (cacheStore (delRangeRespSize c)))
    isplitl [state Header Deleted PrevKvs HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
    iframe Hh Hks
    isplitl [HS]
    · iexists ds; iexact HS
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : DelRangeRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : DelRangeRespC)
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
    have hrt : ∀ c₀ : DelRangeRespC, (pbDelRangeRespC (GF := GF)).data.ufValid c₀ → bs = delRangeRespEnc c₀ →
        delRangeRespDecodeC bs = some c₀ := fun c₀ hu he =>
      delRangeRespDecodeC_of_enc bs hbl c₀ ((pbDelRangeRespC_ufValid c₀).1 hu) he
    cases hc : delRangeRespDecodeC bs with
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
        · simp only [pbDelRangeRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show delRangeRespDecodeC bs = some c
          exact hc
        · have := delRangeRespDecodeC_size hc
          show delRangeRespSize c ≤ 2 * bs.length
          omega
        · exact (pbDelRangeRespC_ufValid c).2 (delRangeRespDecodeC_valid hc)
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
/-- **`etcdserverpb.DeleteRangeResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbDelRangeRespC_exactOk
    (wp_Size : DeleteRangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : DeleteRangeResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : DeleteRangeResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbDelRangeRespC (GF := GF)) pbDelRangeRespO
      (fun c => (pbDelRangeRespC (GF := GF)).data.marshals ((pbDelRangeRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbDelRangeRespC_ty, pbDelRangeRespC_roC, pbDelRangeRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : DelRangeRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : DelRangeRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold delRangeRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold delRangeRespOwnC
    iexists sc', ph, ss, ps
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : DelRangeRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold delRangeRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold delRangeRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HD, #HP, #HS, #Hh, #Hks⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ss ps us c b bs true Hl)
      $$ [$Hat $HH $HD $HP $HS $Hh $Hks $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbDelRangeRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : DelRangeRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold delRangeRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    iunfold delRangeRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hdl, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, DL, SS, us, S⟩
    simp only at hph hdl hss hsc
    subst PH DL SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ss ps us c b bs true Hl0)
      $$ [$Hat $Header $Deleted $PrevKvs $HS $Hh $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, Deleted, PrevKvs, HS, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold delRangeRespOwnC delRangeRespOwnP
      iexists _, ph, ss, ps
      iexists (etcdserverpb.DeleteRangeResponse.mk st ph c.deleted ss us _)
      isplitl [state Header Deleted PrevKvs HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hks
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbDelRangeRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

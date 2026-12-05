/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberUpdateResponse`** (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files renamed, by the S4.1 recipe): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for the first nested type. The size-cache witness is `memberUpdRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `memberUpdRespDecodeC_enc`, the decoded size bound `memberUpdRespDecodeC_size`
(`PbMemberUpdateResponseWire.lean`). Closed in `PbMemberUpdateResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelReset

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

theorem memberUpdRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : MemberUpdRespC)
    (hu : memberUpdRespUfValid c₀) (hm : memberUpdRespStrValid c₀)
    (he : bs = memberUpdRespEnc c₀) : memberUpdRespDecodeC bs = some c₀ := by
  subst he
  have hl := memberUpdRespEnc_length c₀
  exact memberUpdRespDecodeC_enc c₀ hu hm (by omega)

theorem memberUpdRespFresh_sub (l : Loc) (c : MemberUpdRespC) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    (l.[etcdserverpb.MemberUpdateResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.MemberUpdateResponse, go!"Members"] ↦□ ss -∗ ss ↦*□ ps -∗ memberUpdRespFresh l c -∗
      memberUpdRespSubFresh ph ps c := by
  unfold memberUpdRespFresh
  iintro #HH #HP #HS ⟨-, %ph', %ss', %ps', #HH', #HP', #HS', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem memberUpdRespOwnP_valid (l : Loc) (c : MemberUpdRespC) (sc : w32) (ph : Loc) (ss : GoSlice)
    (ps : List Loc) :
    memberUpdRespOwnP (GF := GF) l c sc ph ss ps ⊢ ⌜memberUpdRespUfValid c⌝ := by
  unfold memberUpdRespOwnP
  iintro ⟨%v, -, %Hv, Hh, -, Hks, -⟩
  ihave %H2 := membersRoC_valid ps c.members $$ Hks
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
/-- **`etcdserverpb.MemberUpdateResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbMemberUpdRespC_codecOk
    (wp_Size : MemberUpdateResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : MemberUpdateResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : MemberUpdateResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : MemberUpdateResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : MemberUpdateResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : MemberUpdateResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbMemberUpdRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbMemberUpdRespC_ty, pbMemberUpdRespC_roC, pbMemberUpdRespC_blank, pbMemberUpdRespC_size]
  refine ⟨by go_type_set, by go_type_set, memberUpdRespFresh,
    ⟨fun l c => memberUpdRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : MemberUpdRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then memberUpdRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : MemberUpdRespC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberUpdRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold memberUpdRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HP, #HS, #Hh, #Hks⟩
    ihave #Hsf := memberUpdRespFresh_sub l c ph ss ps $$ HH HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ss ps us c b bs true Hl hm hbs)
      $$ [$Hat $HH $HP $HS $Hh $Hks $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : MemberUpdRespC)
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
  · intro l (c : MemberUpdRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : MemberUpdRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : memberUpdRespAny (GF := GF) l $$ [Hl]
    · unfold memberUpdRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : MemberUpdRespC, memberUpdRespStrValid c₀ →
        (pbMemberUpdRespC (GF := GF)).data.ufValid c₀ → bs = memberUpdRespEnc c₀ →
        memberUpdRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      memberUpdRespDecodeC_of_enc bs hbl c₀ ((pbMemberUpdRespC_ufValid c₀).1 hu) hm he
    cases hc : memberUpdRespDecodeC bs with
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
      · simp only [pbMemberUpdRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show memberUpdRespDecodeC bs = some c
        exact hc
      · have := memberUpdRespDecodeC_size hc
        show memberUpdRespSize c ≤ 2 * bs.length
        omega
      · exact (pbMemberUpdRespC_ufValid c).2 (memberUpdRespDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : MemberUpdRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold memberUpdRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := memberUpdRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbMemberUpdRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbMemberUpdRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbMemberUpdRespO_ownC : (pbMemberUpdRespO (GF := GF)).ownC = memberUpdRespOwnC := rfl
@[simp] theorem pbMemberUpdRespO_ownCFresh : (pbMemberUpdRespO (GF := GF)).ownCFresh = memberUpdRespOwnFresh := rfl
@[simp] theorem pbMemberUpdRespO_anyC : (pbMemberUpdRespO (GF := GF)).anyC = memberUpdRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.MemberUpdateResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbMemberUpdRespC_ownedOk
    (wp_SizeOwned : MemberUpdateResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : MemberUpdateResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : MemberUpdateResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : MemberUpdateResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : MemberUpdateResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : MemberUpdateResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbMemberUpdRespC (GF := GF)) pbMemberUpdRespO := by
  unfold PbOwnedOk
  simp only [pbMemberUpdRespC_ty, pbMemberUpdRespC_blank, pbMemberUpdRespC_size, pbMemberUpdRespC_decC, pbMemberUpdRespO_ownC,
    pbMemberUpdRespO_ownCFresh, pbMemberUpdRespO_anyC, pbEncC_pbMemberUpdRespC]
  try dsimp only [pbMemberUpdRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : MemberUpdRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.MemberUpdateResponse) : IProp GF) ⊢ memberUpdRespAny l
    iintro H; unfold memberUpdRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : MemberUpdRespC)
    unfold memberUpdRespOwnC memberUpdRespOwnP memberUpdRespAny
    iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : MemberUpdRespC)
    unfold memberUpdRespOwnFresh memberUpdRespOwnC
    iintro ⟨%ph, %ss, %ps, H, -⟩
    iexists _, ph, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : MemberUpdRespC)
    show memberUpdRespOwnC (GF := GF) l c ⊢ ⌜(pbMemberUpdRespC (GF := GF)).data.ufValid c⌝
    unfold memberUpdRespOwnC
    iintro ⟨%sc, %ph, %ss, %ps, H⟩
    ihave %Hu := memberUpdRespOwnP_valid l c sc ph ss ps $$ H
    ipureintro; exact (pbMemberUpdRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : MemberUpdRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberUpdRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold memberUpdRespOwnFresh
    iexists ph, ss, ps
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : MemberUpdRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberUpdRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold memberUpdRespOwnFresh
    iexists ph, ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : MemberUpdRespC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberUpdRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    iunfold memberUpdRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, SS, us, S⟩
    simp only at hph hss hsc
    subst PH SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ss ps us c b bs true Hl0 hm hbs)
      $$ [$Hat $Header $Members $HS $Hh $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, Members, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbMemberUpdRespC]
    iframe Hb' Hcap' Hkp
    unfold memberUpdRespOwnFresh memberUpdRespOwnP
    iexists ph, ss, ps
    iframe Hsf
    iexists (etcdserverpb.MemberUpdateResponse.mk st ph ss us (cacheStore (memberUpdRespSize c)))
    isplitl [state Header Members HU sizeCache]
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
  · intro l (c : MemberUpdRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : MemberUpdRespC)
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
    have hrt : ∀ c₀ : MemberUpdRespC, memberUpdRespStrValid c₀ →
        (pbMemberUpdRespC (GF := GF)).data.ufValid c₀ → bs = memberUpdRespEnc c₀ →
        memberUpdRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      memberUpdRespDecodeC_of_enc bs hbl c₀ ((pbMemberUpdRespC_ufValid c₀).1 hu) hm he
    cases hc : memberUpdRespDecodeC bs with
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
        · simp only [pbMemberUpdRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show memberUpdRespDecodeC bs = some c
          exact hc
        · have := memberUpdRespDecodeC_size hc
          show memberUpdRespSize c ≤ 2 * bs.length
          omega
        · exact (pbMemberUpdRespC_ufValid c).2 (memberUpdRespDecodeC_valid hc).1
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

end proof

end EtcdGrove
end Perennial

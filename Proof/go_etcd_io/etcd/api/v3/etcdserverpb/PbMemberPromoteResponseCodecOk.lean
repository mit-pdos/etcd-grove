/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberPromoteResponse`** (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files renamed, by the S4.1 recipe): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for the first nested type. The size-cache witness is `memberPromoteRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `memberPromoteRespDecodeC_enc`, the decoded size bound `memberPromoteRespDecodeC_size`
(`PbMemberPromoteResponseWire.lean`). Closed in `PbMemberPromoteResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelReset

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

theorem memberPromoteRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : MemberPromoteRespC)
    (hu : memberPromoteRespUfValid c₀) (hm : memberPromoteRespStrValid c₀)
    (he : bs = memberPromoteRespEnc c₀) : memberPromoteRespDecodeC bs = some c₀ := by
  subst he
  have hl := memberPromoteRespEnc_length c₀
  exact memberPromoteRespDecodeC_enc c₀ hu hm (by omega)

theorem memberPromoteRespFresh_sub (l : Loc) (c : MemberPromoteRespC) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    (l.[etcdserverpb.MemberPromoteResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.MemberPromoteResponse, go!"Members"] ↦□ ss -∗ ss ↦*□ ps -∗ memberPromoteRespFresh l c -∗
      memberPromoteRespSubFresh ph ps c := by
  unfold memberPromoteRespFresh
  iintro #HH #HP #HS ⟨-, %ph', %ss', %ps', #HH', #HP', #HS', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem memberPromoteRespOwnP_valid (l : Loc) (c : MemberPromoteRespC) (sc : w32) (ph : Loc) (ss : GoSlice)
    (ps : List Loc) :
    memberPromoteRespOwnP (GF := GF) l c sc ph ss ps ⊢ ⌜memberPromoteRespUfValid c⌝ := by
  unfold memberPromoteRespOwnP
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
/-- **`etcdserverpb.MemberPromoteResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbMemberPromoteRespC_codecOk
    (wp_Size : MemberPromoteResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : MemberPromoteResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : MemberPromoteResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : MemberPromoteResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : MemberPromoteResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : MemberPromoteResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbMemberPromoteRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbMemberPromoteRespC_ty, pbMemberPromoteRespC_roC, pbMemberPromoteRespC_blank, pbMemberPromoteRespC_size]
  refine ⟨by go_type_set, by go_type_set, memberPromoteRespFresh,
    ⟨fun l c => memberPromoteRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : MemberPromoteRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then memberPromoteRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : MemberPromoteRespC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberPromoteRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold memberPromoteRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HP, #HS, #Hh, #Hks⟩
    ihave #Hsf := memberPromoteRespFresh_sub l c ph ss ps $$ HH HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ss ps us c b bs true Hl hm hbs)
      $$ [$Hat $HH $HP $HS $Hh $Hks $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : MemberPromoteRespC)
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
  · intro l (c : MemberPromoteRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : MemberPromoteRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : memberPromoteRespAny (GF := GF) l $$ [Hl]
    · unfold memberPromoteRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : MemberPromoteRespC, memberPromoteRespStrValid c₀ →
        (pbMemberPromoteRespC (GF := GF)).data.ufValid c₀ → bs = memberPromoteRespEnc c₀ →
        memberPromoteRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      memberPromoteRespDecodeC_of_enc bs hbl c₀ ((pbMemberPromoteRespC_ufValid c₀).1 hu) hm he
    cases hc : memberPromoteRespDecodeC bs with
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
      · simp only [pbMemberPromoteRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show memberPromoteRespDecodeC bs = some c
        exact hc
      · have := memberPromoteRespDecodeC_size hc
        show memberPromoteRespSize c ≤ 2 * bs.length
        omega
      · exact (pbMemberPromoteRespC_ufValid c).2 (memberPromoteRespDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : MemberPromoteRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold memberPromoteRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := memberPromoteRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbMemberPromoteRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbMemberPromoteRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbMemberPromoteRespO_ownC : (pbMemberPromoteRespO (GF := GF)).ownC = memberPromoteRespOwnC := rfl
@[simp] theorem pbMemberPromoteRespO_ownCFresh : (pbMemberPromoteRespO (GF := GF)).ownCFresh = memberPromoteRespOwnFresh := rfl
@[simp] theorem pbMemberPromoteRespO_anyC : (pbMemberPromoteRespO (GF := GF)).anyC = memberPromoteRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.MemberPromoteResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbMemberPromoteRespC_ownedOk
    (wp_SizeOwned : MemberPromoteResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : MemberPromoteResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : MemberPromoteResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : MemberPromoteResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : MemberPromoteResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : MemberPromoteResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbMemberPromoteRespC (GF := GF)) pbMemberPromoteRespO := by
  unfold PbOwnedOk
  simp only [pbMemberPromoteRespC_ty, pbMemberPromoteRespC_blank, pbMemberPromoteRespC_size, pbMemberPromoteRespC_decC, pbMemberPromoteRespO_ownC,
    pbMemberPromoteRespO_ownCFresh, pbMemberPromoteRespO_anyC, pbEncC_pbMemberPromoteRespC]
  try dsimp only [pbMemberPromoteRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : MemberPromoteRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.MemberPromoteResponse) : IProp GF) ⊢ memberPromoteRespAny l
    iintro H; unfold memberPromoteRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : MemberPromoteRespC)
    unfold memberPromoteRespOwnC memberPromoteRespOwnP memberPromoteRespAny
    iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : MemberPromoteRespC)
    unfold memberPromoteRespOwnFresh memberPromoteRespOwnC
    iintro ⟨%ph, %ss, %ps, H, -⟩
    iexists _, ph, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : MemberPromoteRespC)
    show memberPromoteRespOwnC (GF := GF) l c ⊢ ⌜(pbMemberPromoteRespC (GF := GF)).data.ufValid c⌝
    unfold memberPromoteRespOwnC
    iintro ⟨%sc, %ph, %ss, %ps, H⟩
    ihave %Hu := memberPromoteRespOwnP_valid l c sc ph ss ps $$ H
    ipureintro; exact (pbMemberPromoteRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : MemberPromoteRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberPromoteRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold memberPromoteRespOwnFresh
    iexists ph, ss, ps
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : MemberPromoteRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberPromoteRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold memberPromoteRespOwnFresh
    iexists ph, ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : MemberPromoteRespC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberPromoteRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    iunfold memberPromoteRespOwnP at Hown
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
    rw [pbEncC_pbMemberPromoteRespC]
    iframe Hb' Hcap' Hkp
    unfold memberPromoteRespOwnFresh memberPromoteRespOwnP
    iexists ph, ss, ps
    iframe Hsf
    iexists (etcdserverpb.MemberPromoteResponse.mk st ph ss us (cacheStore (memberPromoteRespSize c)))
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
  · intro l (c : MemberPromoteRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : MemberPromoteRespC)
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
    have hrt : ∀ c₀ : MemberPromoteRespC, memberPromoteRespStrValid c₀ →
        (pbMemberPromoteRespC (GF := GF)).data.ufValid c₀ → bs = memberPromoteRespEnc c₀ →
        memberPromoteRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      memberPromoteRespDecodeC_of_enc bs hbl c₀ ((pbMemberPromoteRespC_ufValid c₀).1 hu) hm he
    cases hc : memberPromoteRespDecodeC bs with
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
        · simp only [pbMemberPromoteRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show memberPromoteRespDecodeC bs = some c
          exact hc
        · have := memberPromoteRespDecodeC_size hc
          show memberPromoteRespSize c ≤ 2 * bs.length
          omega
        · exact (pbMemberPromoteRespC_ufValid c).2 (memberPromoteRespDecodeC_valid hc).1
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

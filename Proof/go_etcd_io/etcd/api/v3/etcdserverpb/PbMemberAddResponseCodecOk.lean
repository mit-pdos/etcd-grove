/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberAddResponse`** (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files with a singular `Member` (field 2) handled as its `Header` is (`optMember`, as `PutResponse`'s `optKv`), by the S4.1 recipe): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for the first nested type. The size-cache witness is `memberAddRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `memberAddRespDecodeC_enc`, the decoded size bound `memberAddRespDecodeC_size`
(`PbMemberAddResponseWire.lean`). Closed in `PbMemberAddResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelReset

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

theorem memberAddRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : MemberAddRespC)
    (hu : memberAddRespUfValid c₀) (hm : memberAddRespStrValid c₀)
    (he : bs = memberAddRespEnc c₀) : memberAddRespDecodeC bs = some c₀ := by
  subst he
  have hl := memberAddRespEnc_length c₀
  exact memberAddRespDecodeC_enc c₀ hu hm (by omega)

theorem memberAddRespFresh_sub (l : Loc) (c : MemberAddRespC) (ph pm : Loc) (ss : GoSlice) (ps : List Loc) :
    (l.[etcdserverpb.MemberAddResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.MemberAddResponse, go!"Member"] ↦□ pm -∗
      l.[etcdserverpb.MemberAddResponse, go!"Members"] ↦□ ss -∗ ss ↦*□ ps -∗ memberAddRespFresh l c -∗
      memberAddRespSubFresh ph pm ps c := by
  unfold memberAddRespFresh
  iintro #HH #HM #HP #HS ⟨-, %ph', %pm', %ss', %ps', #HH', #HM', #HP', #HS', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %em := typedPointsto_agree_wand _ _ _ _ _ $$ HM HM'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 em e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem memberAddRespOwnP_valid (l : Loc) (c : MemberAddRespC) (sc : w32) (ph pm : Loc) (ss : GoSlice)
    (ps : List Loc) :
    memberAddRespOwnP (GF := GF) l c sc ph pm ss ps ⊢ ⌜memberAddRespUfValid c⌝ := by
  unfold memberAddRespOwnP
  iintro ⟨%v, -, %Hv, Hh, Hm, -, Hks, -⟩
  ihave %H2 := membersRoC_valid ps c.members $$ Hks
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %Hm' : ⌜∀ m, c.member = some m → ufWire memberSchema m.uf⌝ $$ [Hm]
  · cases hm : c.member with
    | none => ipureintro; intro m e; cases e
    | some m =>
      simp only [optMember]; unfold memberRoC
      icases Hm with ⟨-, -, -, %H⟩
      ipureintro; intro m' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2.2, H1, Hm', H2⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.MemberAddResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbMemberAddRespC_codecOk
    (wp_Size : MemberAddResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : MemberAddResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : MemberAddResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : MemberAddResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : MemberAddResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : MemberAddResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbMemberAddRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbMemberAddRespC_ty, pbMemberAddRespC_roC, pbMemberAddRespC_blank, pbMemberAddRespC_size]
  refine ⟨by go_type_set, by go_type_set, memberAddRespFresh,
    ⟨fun l c => memberAddRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : MemberAddRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then memberAddRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : MemberAddRespC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberAddRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold memberAddRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %pm, %ss, %ps, #HH, #HM, #HP, #HS, #Hh, #Hm, #Hks⟩
    ihave #Hsf := memberAddRespFresh_sub l c ph pm ss ps $$ HH HM HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph pm ss ps us c b bs true Hl hm hbs)
      $$ [$Hat $HH $HM $HP $HS $Hh $Hm $Hks $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : MemberAddRespC)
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
  · intro l (c : MemberAddRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : MemberAddRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : memberAddRespAny (GF := GF) l $$ [Hl]
    · unfold memberAddRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : MemberAddRespC, memberAddRespStrValid c₀ →
        (pbMemberAddRespC (GF := GF)).data.ufValid c₀ → bs = memberAddRespEnc c₀ →
        memberAddRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      memberAddRespDecodeC_of_enc bs hbl c₀ ((pbMemberAddRespC_ufValid c₀).1 hu) hm he
    cases hc : memberAddRespDecodeC bs with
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
      · simp only [pbMemberAddRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show memberAddRespDecodeC bs = some c
        exact hc
      · have := memberAddRespDecodeC_size hc
        show memberAddRespSize c ≤ 2 * bs.length
        omega
      · exact (pbMemberAddRespC_ufValid c).2 (memberAddRespDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : MemberAddRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold memberAddRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := memberAddRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbMemberAddRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbMemberAddRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbMemberAddRespO_ownC : (pbMemberAddRespO (GF := GF)).ownC = memberAddRespOwnC := rfl
@[simp] theorem pbMemberAddRespO_ownCFresh : (pbMemberAddRespO (GF := GF)).ownCFresh = memberAddRespOwnFresh := rfl
@[simp] theorem pbMemberAddRespO_anyC : (pbMemberAddRespO (GF := GF)).anyC = memberAddRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.MemberAddResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbMemberAddRespC_ownedOk
    (wp_SizeOwned : MemberAddResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : MemberAddResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : MemberAddResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : MemberAddResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : MemberAddResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : MemberAddResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbMemberAddRespC (GF := GF)) pbMemberAddRespO := by
  unfold PbOwnedOk
  simp only [pbMemberAddRespC_ty, pbMemberAddRespC_blank, pbMemberAddRespC_size, pbMemberAddRespC_decC, pbMemberAddRespO_ownC,
    pbMemberAddRespO_ownCFresh, pbMemberAddRespO_anyC, pbEncC_pbMemberAddRespC]
  try dsimp only [pbMemberAddRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : MemberAddRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.MemberAddResponse) : IProp GF) ⊢ memberAddRespAny l
    iintro H; unfold memberAddRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : MemberAddRespC)
    unfold memberAddRespOwnC memberAddRespOwnP memberAddRespAny
    iintro ⟨%sc, %ph, %pm, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : MemberAddRespC)
    unfold memberAddRespOwnFresh memberAddRespOwnC
    iintro ⟨%ph, %pm, %ss, %ps, H, -⟩
    iexists _, ph, pm, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : MemberAddRespC)
    show memberAddRespOwnC (GF := GF) l c ⊢ ⌜(pbMemberAddRespC (GF := GF)).data.ufValid c⌝
    unfold memberAddRespOwnC
    iintro ⟨%sc, %ph, %pm, %ss, %ps, H⟩
    ihave %Hu := memberAddRespOwnP_valid l c sc ph pm ss ps $$ H
    ipureintro; exact (pbMemberAddRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : MemberAddRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberAddRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %pm, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph pm ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold memberAddRespOwnFresh
    iexists ph, pm, ss, ps
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : MemberAddRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberAddRespOwnFresh at Hown
    icases Hown with ⟨%ph, %pm, %ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph pm ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold memberAddRespOwnFresh
    iexists ph, pm, ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : MemberAddRespC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberAddRespOwnFresh at Hown
    icases Hown with ⟨%ph, %pm, %ss, %ps, Hown, #Hsf⟩
    iunfold memberAddRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hm, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hpm, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, PM, SS, us, S⟩
    simp only at hph hpm hss hsc
    subst PH PM SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph pm ss ps us c b bs true Hl0 hm hbs)
      $$ [$Hat $Header $Member $Members $HS $Hh $Hm $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, Member, Members, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbMemberAddRespC]
    iframe Hb' Hcap' Hkp
    unfold memberAddRespOwnFresh memberAddRespOwnP
    iexists ph, pm, ss, ps
    iframe Hsf
    iexists (etcdserverpb.MemberAddResponse.mk st ph pm ss us (cacheStore (memberAddRespSize c)))
    isplitl [state Header Member Members HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
    iframe Hh Hm Hks
    isplitl [HS]
    · iexists ds; iexact HS
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : MemberAddRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : MemberAddRespC)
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
    have hrt : ∀ c₀ : MemberAddRespC, memberAddRespStrValid c₀ →
        (pbMemberAddRespC (GF := GF)).data.ufValid c₀ → bs = memberAddRespEnc c₀ →
        memberAddRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      memberAddRespDecodeC_of_enc bs hbl c₀ ((pbMemberAddRespC_ufValid c₀).1 hu) hm he
    cases hc : memberAddRespDecodeC bs with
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
        · simp only [pbMemberAddRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show memberAddRespDecodeC bs = some c
          exact hc
        · have := memberAddRespDecodeC_size hc
          show memberAddRespSize c ≤ 2 * bs.length
          omega
        · exact (pbMemberAddRespC_ufValid c).2 (memberAddRespDecodeC_valid hc).1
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

/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.StatusResponse`** (#37 S4.3 batch I, 2026-12-04, pb37-h-s43r;
`PbMemberAddResponseCodecOk.lean` with its second sub-message a `DowngradeInfo` and its repeated `Member` replaced by
value fields): the size-cache witness is `statusRespFresh` (the level's flag and its sub-messages' witnesses); the
owned message holds frozen sub-messages; the round trip `statusRespDecodeC_enc`, the decoded size bound
`statusRespDecodeC_size` (`PbStatusResponseWire.lean`). Closed in `PbStatusResponseCodecOkLinked.lean`. Nothing is
registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelReset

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

theorem statusRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : StatusRespC)
    (hu : statusRespUfValid c₀) (hm : statusRespStrValid c₀)
    (he : bs = statusRespEnc c₀) : statusRespDecodeC bs = some c₀ := by
  subst he
  have hl := statusRespEnc_length c₀
  exact statusRespDecodeC_enc c₀ hu hm (by omega)

theorem statusRespFresh_sub (l : Loc) (c : StatusRespC) (ph pd : Loc) (ss : GoSlice) :
    statusRespFields (GF := GF) l DFrac.discard ph pd ss c -∗ statusRespFresh l c -∗
      statusRespSubFresh ph pd c := by
  unfold statusRespFresh statusRespFields
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12, #H13⟩ ⟨-, %ph', %pd', #HH', #HD', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H13 HD'
  subst e1 e2
  iexact Hsf

theorem statusRespOwnP_valid (l : Loc) (c : StatusRespC) (sc : w32) (ph pd : Loc) :
    statusRespOwnP (GF := GF) l c sc ph pd ⊢ ⌜statusRespUfValid c⌝ := by
  unfold statusRespOwnP
  iintro ⟨%v, -, %Hv, Hh, Hd, -, -⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %Hd' : ⌜∀ m, c.downgradeInfo = some m → ufWire downgradeInfoSchema m.uf⌝ $$ [Hd]
  · cases hm : c.downgradeInfo with
    | none => ipureintro; intro m e; cases e
    | some m =>
      simp only [optDowngradeInfo]; unfold downgradeInfoRoC
      icases Hd with ⟨-, -, -, %H⟩
      ipureintro; intro m' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2.2, H1, Hd'⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.StatusResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbStatusRespC_codecOk
    (wp_Size : StatusResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : StatusResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : StatusResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : StatusResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : StatusResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : StatusResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbStatusRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbStatusRespC_ty, pbStatusRespC_roC, pbStatusRespC_blank, pbStatusRespC_size]
  refine ⟨by go_type_set, by go_type_set, statusRespFresh,
    ⟨fun l c => statusRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : StatusRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then statusRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : StatusRespC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold statusRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold statusRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %pd, %ss, #HF, #HS, #Hh, #Hd⟩
    ihave #Hsf := statusRespFresh_sub l c ph pd ss $$ HF Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph pd ss us c b bs true Hl hm hbs)
      $$ [$Hat $HF $HS $Hh $Hd $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : StatusRespC)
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
  · intro l (c : StatusRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : StatusRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : statusRespAny (GF := GF) l $$ [Hl]
    · unfold statusRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : StatusRespC, statusRespStrValid c₀ →
        (pbStatusRespC (GF := GF)).data.ufValid c₀ → bs = statusRespEnc c₀ →
        statusRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      statusRespDecodeC_of_enc bs hbl c₀ ((pbStatusRespC_ufValid c₀).1 hu) hm he
    cases hc : statusRespDecodeC bs with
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
      · simp only [pbStatusRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show statusRespDecodeC bs = some c
        exact hc
      · have := statusRespDecodeC_size hc
        show statusRespSize c ≤ 2 * bs.length
        omega
      · exact (pbStatusRespC_ufValid c).2 (statusRespDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : StatusRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold statusRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := statusRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbStatusRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbStatusRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbStatusRespO_ownC : (pbStatusRespO (GF := GF)).ownC = statusRespOwnC := rfl
@[simp] theorem pbStatusRespO_ownCFresh : (pbStatusRespO (GF := GF)).ownCFresh = statusRespOwnFresh := rfl
@[simp] theorem pbStatusRespO_anyC : (pbStatusRespO (GF := GF)).anyC = statusRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.StatusResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbStatusRespC_ownedOk
    (wp_SizeOwned : StatusResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : StatusResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : StatusResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : StatusResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : StatusResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : StatusResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbStatusRespC (GF := GF)) pbStatusRespO := by
  unfold PbOwnedOk
  simp only [pbStatusRespC_ty, pbStatusRespC_blank, pbStatusRespC_size, pbStatusRespC_decC, pbStatusRespO_ownC,
    pbStatusRespO_ownCFresh, pbStatusRespO_anyC, pbEncC_pbStatusRespC]
  try dsimp only [pbStatusRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : StatusRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.StatusResponse) : IProp GF) ⊢ statusRespAny l
    iintro H; unfold statusRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : StatusRespC)
    unfold statusRespOwnC statusRespOwnP statusRespAny
    iintro ⟨%sc, %ph, %pd, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : StatusRespC)
    unfold statusRespOwnFresh statusRespOwnC
    iintro ⟨%ph, %pd, H, -⟩
    iexists _, ph, pd; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : StatusRespC)
    show statusRespOwnC (GF := GF) l c ⊢ ⌜(pbStatusRespC (GF := GF)).data.ufValid c⌝
    unfold statusRespOwnC
    iintro ⟨%sc, %ph, %pd, H⟩
    ihave %Hu := statusRespOwnP_valid l c sc ph pd $$ H
    ipureintro; exact (pbStatusRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : StatusRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold statusRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %pd, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph pd false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold statusRespOwnFresh
    iexists ph, pd
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : StatusRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold statusRespOwnFresh at Hown
    icases Hown with ⟨%ph, %pd, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph pd true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold statusRespOwnFresh
    iexists ph, pd
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : StatusRespC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold statusRespOwnFresh at Hown
    icases Hown with ⟨%ph, %pd, Hown, #Hsf⟩
    iunfold statusRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hd, ⟨%ds, HE⟩, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hpd, hsc, hvals, Huf⟩ := Hv
    rcases sv with ⟨st, S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, us, S⟩
    simp only [statusRespVals] at hph hpd hsc hvals
    obtain ⟨e2, e3, e4, e5, e6, e7, e9, e10, e11, e12⟩ := hvals
    subst S1 S13 S S2 S3 S4 S5 S6 S7 S9 S10 S11 S12
    iStructNamed Hl
    ihave HF : statusRespFields (GF := GF) l (DFrac.own 1) ph pd S8 c $$ [Header Version DbSize Leader RaftIndex RaftTerm RaftAppliedIndex Errors DbSizeInUse IsLearner StorageVersion DbSizeQuota DowngradeInfo]
    · unfold statusRespFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) ds du ph pd S8 us c b bs true Hl0 hm hbs)
      $$ [$Hat $HF $HE $Hh $Hd $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨HF, HE, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iunfold statusRespFields at HF
    icases HF with ⟨Header, Version, DbSize, Leader, RaftIndex, RaftTerm, RaftAppliedIndex, Errors, DbSizeInUse, IsLearner, StorageVersion, DbSizeQuota, DowngradeInfo⟩
    iapply HΦ
    rw [pbEncC_pbStatusRespC]
    iframe Hb' Hcap' Hkp
    unfold statusRespOwnFresh statusRespOwnP
    iexists ph, pd
    iframe Hsf
    iexists (etcdserverpb.StatusResponse.mk st _ _ _ _ _ _ _ _ _ _ _ _ _ us (cacheStore (statusRespSize c)))
    isplitl [state Header Version DbSize Leader RaftIndex RaftTerm RaftAppliedIndex Errors DbSizeInUse IsLearner StorageVersion DbSizeQuota DowngradeInfo HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Huf⟩
    iframe Hh Hd
    isplitl [HE]
    · iexists ds; iexact HE
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : StatusRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : StatusRespC)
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
    have hrt : ∀ c₀ : StatusRespC, statusRespStrValid c₀ →
        (pbStatusRespC (GF := GF)).data.ufValid c₀ → bs = statusRespEnc c₀ →
        statusRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      statusRespDecodeC_of_enc bs hbl c₀ ((pbStatusRespC_ufValid c₀).1 hu) hm he
    cases hc : statusRespDecodeC bs with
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
        · simp only [pbStatusRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show statusRespDecodeC bs = some c
          exact hc
        · have := statusRespDecodeC_size hc
          show statusRespSize c ≤ 2 * bs.length
          omega
        · exact (pbStatusRespC_ufValid c).2 (statusRespDecodeC_valid hc).1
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

set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.StatusResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); a nil error only for a
content that marshals. -/
theorem pbStatusRespC_exactOk
    (wp_Size : StatusResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : StatusResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : StatusResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbStatusRespC (GF := GF)) pbStatusRespO
      (fun c => (pbStatusRespC (GF := GF)).data.marshals ((pbStatusRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbStatusRespC_ty, pbStatusRespC_roC, pbStatusRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : StatusRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : StatusRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold statusRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %pd, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph pd false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold statusRespOwnC
    iexists sc', ph, pd
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : StatusRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold statusRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold statusRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %pd, %ss, #HF, #HS, #Hh, #Hd⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph pd ss us c b bs true Hl)
      $$ [$Hat $HF $HS $Hh $Hd $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbStatusRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbStatusRespC_marshals c).2 hq
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : StatusRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold statusRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %pd, Hown⟩
    iunfold statusRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hd, ⟨%ds, HE⟩, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hpd, hsc, hvals, Huf⟩ := Hv
    rcases sv with ⟨st, S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, us, S⟩
    simp only [statusRespVals] at hph hpd hsc hvals
    obtain ⟨e2, e3, e4, e5, e6, e7, e9, e10, e11, e12⟩ := hvals
    subst S1 S13 S S2 S3 S4 S5 S6 S7 S9 S10 S11 S12
    iStructNamed Hl
    ihave HF : statusRespFields (GF := GF) l (DFrac.own 1) ph pd S8 c $$ [Header Version DbSize Leader RaftIndex RaftTerm RaftAppliedIndex Errors DbSizeInUse IsLearner StorageVersion DbSizeQuota DowngradeInfo]
    · unfold statusRespFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) ds du ph pd S8 us c b bs true Hl0)
      $$ [$Hat $HF $HE $Hh $Hd $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨HF, HE, HU, HUs, Hr⟩
    iunfold statusRespFields at HF
    icases HF with ⟨Header, Version, DbSize, Leader, RaftIndex, RaftTerm, RaftAppliedIndex, Errors, DbSizeInUse, IsLearner, StorageVersion, DbSizeQuota, DowngradeInfo⟩
    iapply HΦ
    isplitr [Hr]
    · unfold statusRespOwnC statusRespOwnP
      iexists _, ph, pd
      iexists (etcdserverpb.StatusResponse.mk st _ _ _ _ _ _ _ _ _ _ _ _ _ us _)
      isplitl [state Header Version DbSize Leader RaftIndex RaftTerm RaftAppliedIndex Errors DbSizeInUse IsLearner StorageVersion DbSizeQuota DowngradeInfo HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Huf⟩
      iframe Hh Hd
      isplitl [HE]
      · iexists ds; iexact HE
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbStatusRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbStatusRespC_marshals c).2 hq

end proof

end EtcdGrove
end Perennial

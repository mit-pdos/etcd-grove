/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.RequestOp`** (#37 S4.3 batch E, 2026-12-03): as `RequestOp`'s
(`PbRequestOpCodecOk.lean`). The size-cache witness is `reqOpFresh` (the level's flag and its member's
witness); the owned message holds a frozen member; the round trip `reqOpDecodeC_enc` within protobuf-go's
recursion limit (the model's `marshals`), the decoded size bound `reqOpDecodeC_size` (`PbTxnRequestWire.lean`).
Closed in `PbTxnRequestCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelReset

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

theorem reqOpDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : ReqOpC)
    (hm : reqOpDepth c₀ ≤ pbRecursionLimit) (hu : reqOpUfOk c₀) (he : bs = reqOpEnc c₀) :
    reqOpDecodeC bs = some c₀ := by
  subst he
  have hl := reqOpEnc_length c₀
  exact reqOpDecodeC_enc c₀ hu (by omega) hm

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.RequestOp`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbReqOpC_codecOk
    (wp_Size : RequestOp.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : RequestOp.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : RequestOp.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : RequestOp.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : RequestOp.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : RequestOp.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbReqOpC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbReqOpC_ty, pbReqOpC_roC, pbReqOpC_blank, pbReqOpC_size]
  refine ⟨by go_type_set, by go_type_set, reqOpFresh,
    ⟨fun l c => reqOpFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : ReqOpC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then reqOpFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : ReqOpC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    rw [reqOpRoC_eq]
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold reqOpSubs at Hsubs
    icases Hsubs with ⟨%iv, #HR, #HO⟩
    ihave ⟨-, #Hmf⟩ := reqOpFresh_member l c iv $$ HR Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard iv us c b bs true Hl hbs)
      $$ [$Hat $HR $HO $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hmf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : ReqOpC)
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
  · intro l (c : ReqOpC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : ReqOpC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : reqOpAny (GF := GF) l $$ [Hl]
    · unfold reqOpAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : ReqOpC, reqOpDepth c₀ ≤ pbRecursionLimit → reqOpUfOk c₀ → bs = reqOpEnc c₀ →
        reqOpDecodeC bs = some c₀ := fun c₀ hm hu he => reqOpDecodeC_of_enc bs hbl c₀ hm hu he
    cases hc : reqOpDecodeC bs with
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
      · simp only [pbReqOpC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show reqOpDecodeC bs = some c
        exact hc
      · have := reqOpDecodeC_size hc
        show reqOpSize c ≤ 2 * bs.length
        omega
      · exact (pbReqOpC_ufValid c).2 (reqOpDecodeC_valid hc)
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : ReqOpC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · rw [reqOpRoC_eq]
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := reqOpRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbReqOpC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbReqOpC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbReqOpO_ownC : (pbReqOpO (GF := GF)).ownC = reqOpOwnC := rfl
@[simp] theorem pbReqOpO_ownCFresh : (pbReqOpO (GF := GF)).ownCFresh = reqOpOwnFresh := rfl
@[simp] theorem pbReqOpO_anyC : (pbReqOpO (GF := GF)).anyC = reqOpAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.RequestOp`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbReqOpC_ownedOk
    (wp_SizeOwned : RequestOp.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : RequestOp.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : RequestOp.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : RequestOp.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : RequestOp.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : RequestOp.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbReqOpC (GF := GF)) pbReqOpO := by
  unfold PbOwnedOk
  simp only [pbReqOpC_ty, pbReqOpC_blank, pbReqOpC_size, pbReqOpC_decC, pbReqOpO_ownC,
    pbReqOpO_ownCFresh, pbReqOpO_anyC, pbEncC_pbReqOpC]
  try dsimp only [pbReqOpO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : ReqOpC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.RequestOp) : IProp GF) ⊢ reqOpAny l
    iintro H; unfold reqOpAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : ReqOpC)
    unfold reqOpOwnC reqOpOwnP reqOpAny
    iintro ⟨%sc, %iv, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : ReqOpC)
    unfold reqOpOwnFresh reqOpOwnC
    iintro ⟨%iv, H, -⟩
    iexists _, iv; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : ReqOpC)
    show reqOpOwnC (GF := GF) l c ⊢ ⌜(pbReqOpC (GF := GF)).data.ufValid c⌝
    unfold reqOpOwnC
    iintro ⟨%sc, %iv, H⟩
    ihave %Hu := reqOpOwnP_valid l c sc iv $$ H
    ipureintro; exact (pbReqOpC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : ReqOpC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold reqOpOwnC at Hown
    icases Hown with ⟨%sc, %iv, Hown⟩
    wp_apply (wp_SizeOwned l c sc iv false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold reqOpOwnFresh
    iexists iv
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : ReqOpC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold reqOpOwnFresh at Hown
    icases Hown with ⟨%iv, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ iv true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold reqOpOwnFresh
    iexists iv
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : ReqOpC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold reqOpOwnFresh at Hown
    icases Hown with ⟨%iv, Hown, #Hsf⟩
    iunfold reqOpOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #HO, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hiv, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, RQ, us, S⟩
    simp only at hiv hsc
    subst RQ S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du iv us c b bs true Hl0 hbs)
      $$ [$Hat $Request $HO $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Request, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbReqOpC]
    iframe Hb' Hcap' Hkp
    unfold reqOpOwnFresh reqOpOwnP
    iexists iv
    iframe Hsf
    iexists (etcdserverpb.RequestOp.mk st iv us (cacheStore (reqOpSize c)))
    isplitl [state Request HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    iframe HO
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : ReqOpC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : ReqOpC)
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
    have hrt : ∀ c₀ : ReqOpC, reqOpDepth c₀ ≤ pbRecursionLimit → reqOpUfOk c₀ → bs = reqOpEnc c₀ →
        reqOpDecodeC bs = some c₀ := fun c₀ hm hu he => reqOpDecodeC_of_enc bs hbl c₀ hm hu he
    cases hc : reqOpDecodeC bs with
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
        · simp only [pbReqOpC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show reqOpDecodeC bs = some c
          exact hc
        · have := reqOpDecodeC_size hc
          show reqOpSize c ≤ 2 * bs.length
          omega
        · exact (pbReqOpC_ufValid c).2 (reqOpDecodeC_valid hc)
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

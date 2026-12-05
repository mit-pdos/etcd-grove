/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.ResponseOp`** (#37 S4.3 batch E, 2026-12-03): as `ResponseOp`'s
(`PbResponseOpCodecOk.lean`). The size-cache witness is `respOpFresh` (the level's flag and its member's
witness); the owned message holds a frozen member; the round trip `respOpDecodeC_enc` within protobuf-go's
recursion limit (the model's `marshals`), the decoded size bound `respOpDecodeC_size` (`PbTxnResponseWire.lean`).
Closed in `PbTxnResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelReset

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

theorem respOpDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : RespOpC)
    (hm : respOpDepth c₀ ≤ pbRecursionLimit) (hu : respOpUfOk c₀) (he : bs = respOpEnc c₀) :
    respOpDecodeC bs = some c₀ := by
  subst he
  have hl := respOpEnc_length c₀
  exact respOpDecodeC_enc c₀ hu (by omega) hm

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.ResponseOp`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbRespOpC_codecOk
    (wp_Size : ResponseOp.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : ResponseOp.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : ResponseOp.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : ResponseOp.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : ResponseOp.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : ResponseOp.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbRespOpC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbRespOpC_ty, pbRespOpC_roC, pbRespOpC_blank, pbRespOpC_size]
  refine ⟨by go_type_set, by go_type_set, respOpFresh,
    ⟨fun l c => respOpFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : RespOpC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then respOpFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : RespOpC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    rw [respOpRoC_eq]
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold respOpSubs at Hsubs
    icases Hsubs with ⟨%iv, #HR, #HO⟩
    ihave ⟨-, #Hmf⟩ := respOpFresh_member l c iv $$ HR Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard iv us c b bs true Hl hbs)
      $$ [$Hat $HR $HO $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hmf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : RespOpC)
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
  · intro l (c : RespOpC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : RespOpC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : respOpAny (GF := GF) l $$ [Hl]
    · unfold respOpAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : RespOpC, respOpDepth c₀ ≤ pbRecursionLimit → respOpUfOk c₀ → bs = respOpEnc c₀ →
        respOpDecodeC bs = some c₀ := fun c₀ hm hu he => respOpDecodeC_of_enc bs hbl c₀ hm hu he
    cases hc : respOpDecodeC bs with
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
      · simp only [pbRespOpC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show respOpDecodeC bs = some c
        exact hc
      · have := respOpDecodeC_size hc
        show respOpSize c ≤ 2 * bs.length
        omega
      · exact (pbRespOpC_ufValid c).2 (respOpDecodeC_valid hc)
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : RespOpC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · rw [respOpRoC_eq]
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := respOpRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbRespOpC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbRespOpC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbRespOpO_ownC : (pbRespOpO (GF := GF)).ownC = respOpOwnC := rfl
@[simp] theorem pbRespOpO_ownCFresh : (pbRespOpO (GF := GF)).ownCFresh = respOpOwnFresh := rfl
@[simp] theorem pbRespOpO_anyC : (pbRespOpO (GF := GF)).anyC = respOpAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.ResponseOp`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbRespOpC_ownedOk
    (wp_SizeOwned : ResponseOp.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : ResponseOp.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : ResponseOp.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : ResponseOp.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : ResponseOp.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : ResponseOp.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbRespOpC (GF := GF)) pbRespOpO := by
  unfold PbOwnedOk
  simp only [pbRespOpC_ty, pbRespOpC_blank, pbRespOpC_size, pbRespOpC_decC, pbRespOpO_ownC,
    pbRespOpO_ownCFresh, pbRespOpO_anyC, pbEncC_pbRespOpC]
  try dsimp only [pbRespOpO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : RespOpC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.ResponseOp) : IProp GF) ⊢ respOpAny l
    iintro H; unfold respOpAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : RespOpC)
    unfold respOpOwnC respOpOwnP respOpAny
    iintro ⟨%sc, %iv, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : RespOpC)
    unfold respOpOwnFresh respOpOwnC
    iintro ⟨%iv, H, -⟩
    iexists _, iv; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : RespOpC)
    show respOpOwnC (GF := GF) l c ⊢ ⌜(pbRespOpC (GF := GF)).data.ufValid c⌝
    unfold respOpOwnC
    iintro ⟨%sc, %iv, H⟩
    ihave %Hu := respOpOwnP_valid l c sc iv $$ H
    ipureintro; exact (pbRespOpC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : RespOpC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold respOpOwnC at Hown
    icases Hown with ⟨%sc, %iv, Hown⟩
    wp_apply (wp_SizeOwned l c sc iv false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold respOpOwnFresh
    iexists iv
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : RespOpC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold respOpOwnFresh at Hown
    icases Hown with ⟨%iv, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ iv true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold respOpOwnFresh
    iexists iv
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : RespOpC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold respOpOwnFresh at Hown
    icases Hown with ⟨%iv, Hown, #Hsf⟩
    iunfold respOpOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #HO, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hiv, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, RQ, us, S⟩
    simp only at hiv hsc
    subst RQ S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du iv us c b bs true Hl0 hbs)
      $$ [$Hat $Response $HO $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Response, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbRespOpC]
    iframe Hb' Hcap' Hkp
    unfold respOpOwnFresh respOpOwnP
    iexists iv
    iframe Hsf
    iexists (etcdserverpb.ResponseOp.mk st iv us (cacheStore (respOpSize c)))
    isplitl [state Response HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    iframe HO
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : RespOpC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : RespOpC)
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
    have hrt : ∀ c₀ : RespOpC, respOpDepth c₀ ≤ pbRecursionLimit → respOpUfOk c₀ → bs = respOpEnc c₀ →
        respOpDecodeC bs = some c₀ := fun c₀ hm hu he => respOpDecodeC_of_enc bs hbl c₀ hm hu he
    cases hc : respOpDecodeC bs with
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
        · simp only [pbRespOpC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show respOpDecodeC bs = some c
          exact hc
        · have := respOpDecodeC_size hc
          show respOpSize c ≤ 2 * bs.length
          omega
        · exact (pbRespOpC_ufValid c).2 (respOpDecodeC_valid hc)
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

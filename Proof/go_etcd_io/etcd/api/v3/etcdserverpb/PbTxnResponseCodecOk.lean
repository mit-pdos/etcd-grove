/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.TxnResponse`** (#37 S4.3 batch E, 2026-12-03): as `TxnResponse`'s
(`PbTxnResponseCodecOk.lean`). The size-cache witness is `txnRespFresh` (the level's flag and its member's
witness); the owned message holds a frozen member; the round trip `txnRespDecodeC_enc` within protobuf-go's
recursion limit (the model's `marshals`), the decoded size bound `txnRespDecodeC_size` (`PbTxnResponseWire.lean`).
Closed in `PbTxnResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactSeqOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelReset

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

theorem txnRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : TxnRespC)
    (hm : txnRespDepth c₀ ≤ pbRecursionLimit) (hu : txnRespUfOk c₀) (he : bs = txnRespEnc c₀) :
    txnRespDecodeC bs = some c₀ := by
  subst he
  have hl := txnRespEnc_length c₀
  exact txnRespDecodeC_enc c₀ hu (by omega) hm

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.TxnResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbTxnRespC_codecOk
    (wp_Size : TxnResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : TxnResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : TxnResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : TxnResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : TxnResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : TxnResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbTxnRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbTxnRespC_ty, pbTxnRespC_roC, pbTxnRespC_blank, pbTxnRespC_size]
  refine ⟨by go_type_set, by go_type_set, txnRespFresh,
    ⟨fun l c => txnRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : TxnRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then txnRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : TxnRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    rw [txnRespRoC_eq]
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold txnRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %s3, %ps3, #F1, #Hh, #F2, #F3, #HS3, #H3s⟩
    ihave ⟨-, #Hsf⟩ := txnRespFresh_elems l c ph s3 ps3 $$ F1 F3 HS3 Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph s3 ps3 us c b bs true Hl hbs)
      $$ [$Hat $F1 $F2 $F3 $HS3 $Hh $H3s $HU $HUs $Hb $Hcap]
      as %b' ⟨-, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : TxnRespC)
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
      ipureintro; first | rfl | trivial
  -- PbModelIsInit()
  · intro l (c : TxnRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : TxnRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : txnRespAny (GF := GF) l $$ [Hl]
    · unfold txnRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : TxnRespC, txnRespDepth c₀ ≤ pbRecursionLimit → txnRespUfOk c₀ → bs = txnRespEnc c₀ →
        txnRespDecodeC bs = some c₀ := fun c₀ hm hu he => txnRespDecodeC_of_enc bs hbl c₀ hm hu he
    cases hc : txnRespDecodeC bs with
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
      · simp only [pbTxnRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show txnRespDecodeC bs = some c
        exact hc
      · have := txnRespDecodeC_size hc
        show txnRespSize c ≤ 2 * bs.length
        omega
      · exact (pbTxnRespC_ufValid c).2 (txnRespDecodeC_valid hc)
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : TxnRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · rw [txnRespRoC_eq]
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := txnRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbTxnRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbTxnRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbTxnRespO_ownC : (pbTxnRespO (GF := GF)).ownC = txnRespOwnC := rfl
@[simp] theorem pbTxnRespO_ownCFresh : (pbTxnRespO (GF := GF)).ownCFresh = txnRespOwnFresh := rfl
@[simp] theorem pbTxnRespO_anyC : (pbTxnRespO (GF := GF)).anyC = txnRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.TxnResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbTxnRespC_ownedOk
    (wp_SizeOwned : TxnResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : TxnResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : TxnResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : TxnResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : TxnResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : TxnResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbTxnRespC (GF := GF)) pbTxnRespO := by
  unfold PbOwnedOk
  simp only [pbTxnRespC_ty, pbTxnRespC_blank, pbTxnRespC_size, pbTxnRespC_decC, pbTxnRespO_ownC,
    pbTxnRespO_ownCFresh, pbTxnRespO_anyC, pbEncC_pbTxnRespC]
  try dsimp only [pbTxnRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : TxnRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.TxnResponse) : IProp GF) ⊢ txnRespAny l
    iintro H; unfold txnRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : TxnRespC)
    unfold txnRespOwnC txnRespOwnP txnRespAny
    iintro ⟨%sc, %ph, %s3, %ps3, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : TxnRespC)
    unfold txnRespOwnFresh txnRespOwnC
    iintro ⟨%ph, %s3, %ps3, H, -⟩
    iexists _, ph, s3, ps3; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : TxnRespC)
    show txnRespOwnC (GF := GF) l c ⊢ ⌜(pbTxnRespC (GF := GF)).data.ufValid c⌝
    unfold txnRespOwnC
    iintro ⟨%sc, %ph, %s3, %ps3, H⟩
    ihave %Hu := txnRespOwnP_valid l c sc ph s3 ps3 $$ H
    ipureintro; exact (pbTxnRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : TxnRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold txnRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %s3, %ps3, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph s3 ps3 false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold txnRespOwnFresh
    iexists ph, s3, ps3
    iframe Hown
    iexact Hsf
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : TxnRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold txnRespOwnFresh at Hown
    icases Hown with ⟨%ph, %s3, %ps3, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph s3 ps3 true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; intro _; first | rfl | trivial)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold txnRespOwnFresh
    iexists ph, s3, ps3
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : TxnRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold txnRespOwnFresh at Hown
    icases Hown with ⟨%ph, %s3, %ps3, Hown, #Hsf⟩
    iunfold txnRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%d3, HS3⟩, #H3s, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨h1, h2, h3, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, SB, SL3, us, S⟩
    simp only at h1 h2 h3 hsc
    subst PH SB SL3 S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) d3 du ph s3 ps3 us c b bs true Hl0 hbs)
      $$ [$Hat $Header $Succeeded $Responses $HS3 $Hh $H3s $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, Succeeded, Responses, HS3, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbTxnRespC]
    iframe Hb' Hcap' Hkp
    unfold txnRespOwnFresh txnRespOwnP
    iexists ph, s3, ps3
    iframe Hsf
    iexists (etcdserverpb.TxnResponse.mk st ph c.succeeded s3 us (cacheStore (txnRespSize c)))
    isplitl [state Header Succeeded Responses HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
    iframe Hh H3s
    isplitl [HS3]
    · iexists d3; iexact HS3
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : TxnRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : TxnRespC)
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
    have hrt : ∀ c₀ : TxnRespC, txnRespDepth c₀ ≤ pbRecursionLimit → txnRespUfOk c₀ → bs = txnRespEnc c₀ →
        txnRespDecodeC bs = some c₀ := fun c₀ hm hu he => txnRespDecodeC_of_enc bs hbl c₀ hm hu he
    cases hc : txnRespDecodeC bs with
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
        · simp only [pbTxnRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show txnRespDecodeC bs = some c
          exact hc
        · have := txnRespDecodeC_size hc
          show txnRespSize c ≤ 2 * bs.length
          omega
        · exact (pbTxnRespC_ufValid c).2 (txnRespDecodeC_valid hc)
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

/-- **An owned `*TxnResponse` holding `t` as `PbModelSize(false)` leaves it**: every level whose size fits an `int` is
fresh. -/
def txnRespOwnSized (l : Loc) (t : TxnRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (s3 : GoSlice) (ps3 : List Loc), txnRespOwnP l t sc ph s3 ps3 ∗
    ⌜txnRespSize t < 2 ^ 63 → sc = cacheStore (txnRespSize t)⌝ ∗ txnRespSubFresh ph ps3 t)

/-- A held `*TxnResponse` as `PbModelSize(false)` leaves it (`PbExactSeqOk`'s state). -/
def txnRespSized : PbHold → Loc → TxnRespC → IProp GF
  | .own, l, t => txnRespOwnSized l t
  | .frozen, l, t => iprop(txnRespRoC l t ∗ txnRespFresh l t)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.TxnResponse`'s generated marshal writes the content's encoding at every size** (`PbExactSeqOk`). It
says nothing of `marshals`: the generated marshal does not check the nesting depth. -/
theorem pbTxnRespC_exactSeqOk
    (wp_Size : TxnResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : TxnResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : TxnResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactSeqOk (pbTxnRespC (GF := GF)) pbTxnRespO (fun _ => True) := by
  refine ⟨txnRespSized, ?_, ?_, ?_, ?_⟩ <;> rintro (_ | _) l (c : TxnRespC) <;>
    simp only [pbHeld, txnRespSized, pbTxnRespC_ty, pbTxnRespC_roC, pbTxnRespO_ownC, pbEncC_pbTxnRespC]
  -- it is the message
  · unfold txnRespOwnSized txnRespOwnC
    iintro ⟨%sc, %ph, %s3, %ps3, H, -⟩
    iexists sc, ph, s3, ps3; iexact H
  · iintro ⟨H, -⟩; iexact H
  -- PbModelSize(false), owned
  · wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold txnRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %s3, %ps3, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph s3 ps3 false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold txnRespOwnSized
    iexists sc', ph, s3, ps3
    iframe Hown Hsf
    ipureintro; exact fun h => (Hn h).2
  -- PbModelSize(false), frozen
  · wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n ⟨-, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    iframe Hro
    iapply Hfr
    ipureintro; first | rfl | trivial
  -- PbModelSize(true), owned
  · wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold txnRespOwnSized at Hown
    icases Hown with ⟨%sc, %ph, %s3, %ps3, Hown, %Hsc, #Hsf⟩
    wp_apply (wp_SizeOwned l c sc ph s3 ps3 true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; exact Hsc)
    iapply HΦ
    unfold txnRespOwnSized
    iexists sc', ph, s3, ps3
    iframe Hown Hsf
    ipureintro; exact fun h => (Hn h).2
  -- PbModelSize(true), frozen
  · wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then txnRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n -
    iapply HΦ
    iframe Hro Hfr
  -- PbModelAppend(b, true), owned
  · intro b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold txnRespOwnSized at Hown
    icases Hown with ⟨%sc, %ph, %s3, %ps3, Hown, -, #Hsf⟩
    iunfold txnRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%d3, HS3⟩, #H3s, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨h1, h2, h3, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, SB, SL3, us, S⟩
    simp only at h1 h2 h3 hsc
    subst PH SB SL3 S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) d3 du ph s3 ps3 us c b bs true Hl0)
      $$ [$Hat $Header $Succeeded $Responses $HS3 $Hh $H3s $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, Succeeded, Responses, HS3, HU, HUs, Hr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hr]
    · unfold txnRespOwnC txnRespOwnP
      iexists sc, ph, s3, ps3
      iexists (etcdserverpb.TxnResponse.mk st ph c.succeeded s3 us sc)
      isplitl [state Header Succeeded Responses HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh H3s
      isplitl [HS3]
      · iexists d3; iexact HS3
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb, Hcap⟩ := Hr $$ %He
    iframe
    try (ipureintro; trivial)
  -- PbModelAppend(b, true), frozen
  · intro b bs
    wp_start_folded as ⟨⟨#Hro, #Hfr⟩, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave #Hro' := Hro
    rw [txnRespRoC_eq]
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold txnRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %s3, %ps3, #F1, #Hh, #F2, #F3, #HS3, #H3s⟩
    ihave ⟨-, #Hsf⟩ := txnRespFresh_elems l c ph s3 ps3 $$ F1 F3 HS3 Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph s3 ps3 us c b bs true Hl)
      $$ [$Hat $F1 $F2 $F3 $HS3 $Hh $H3s $HU $HUs $Hb $Hcap]
      as %b' %err ⟨-, -, -, -, -, -, Hr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe Hro'
    iintro %He
    ihave ⟨Hb, Hcap⟩ := Hr $$ %He
    iframe
    try (ipureintro; trivial)

end proof

end EtcdGrove
end Perennial

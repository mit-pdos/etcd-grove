/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.TxnRequest`** (#37 S4.3 batch E, 2026-12-03): as `TxnRequest`'s
(`PbTxnRequestCodecOk.lean`). The size-cache witness is `txnReqFresh` (the level's flag and its member's
witness); the owned message holds a frozen member; the round trip `txnReqDecodeC_enc` within protobuf-go's
recursion limit (the model's `marshals`), the decoded size bound `txnReqDecodeC_size` (`PbTxnRequestWire.lean`).
Closed in `PbTxnRequestCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactSeqOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelReset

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

theorem txnReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : TxnReqC)
    (hm : txnReqDepth c₀ ≤ pbRecursionLimit) (hu : txnReqUfOk c₀) (he : bs = txnReqEnc c₀) :
    txnReqDecodeC bs = some c₀ := by
  subst he
  have hl := txnReqEnc_length c₀
  exact txnReqDecodeC_enc c₀ hu (by omega) hm

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.TxnRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbTxnReqC_codecOk
    (wp_Size : TxnRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : TxnRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : TxnRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : TxnRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : TxnRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : TxnRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbTxnReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbTxnReqC_ty, pbTxnReqC_roC, pbTxnReqC_blank, pbTxnReqC_size]
  refine ⟨by go_type_set, by go_type_set, txnReqFresh,
    ⟨fun l c => txnReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : TxnReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then txnReqFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : TxnReqC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    rw [txnReqRoC_eq]
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold txnReqSubs at Hsubs
    icases Hsubs with ⟨⟨%s1, %ps1, #F1, #HS1, #H1s⟩, ⟨%s2, %ps2, #F2, #HS2, #H2s⟩, ⟨%s3, %ps3, #F3, #HS3, #H3s⟩⟩
    ihave ⟨-, #Hsf⟩ := txnReqFresh_elems l c s1 s2 s3 ps1 ps2 ps3 $$ F1 HS1 F2 HS2 F3 HS3 Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 s3 ps1 ps2 ps3
        us c b bs true Hl hbs)
      $$ [$Hat $F1 $HS1 $F2 $HS2 $F3 $HS3 $H1s $H2s $H3s $HU $HUs $Hb $Hcap]
      as %b' ⟨-, -, -, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : TxnReqC)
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
  · intro l (c : TxnReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : TxnReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : txnReqAny (GF := GF) l $$ [Hl]
    · unfold txnReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : TxnReqC, txnReqDepth c₀ ≤ pbRecursionLimit → txnReqUfOk c₀ → bs = txnReqEnc c₀ →
        txnReqDecodeC bs = some c₀ := fun c₀ hm hu he => txnReqDecodeC_of_enc bs hbl c₀ hm hu he
    cases hc : txnReqDecodeC bs with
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
      · simp only [pbTxnReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show txnReqDecodeC bs = some c
        exact hc
      · have := txnReqDecodeC_size hc
        show txnReqSize c ≤ 2 * bs.length
        omega
      · exact (pbTxnReqC_ufValid c).2 (txnReqDecodeC_valid hc)
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : TxnReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · rw [txnReqRoC_eq]
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := txnReqRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbTxnReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbTxnReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbTxnReqO_ownC : (pbTxnReqO (GF := GF)).ownC = txnReqOwnC := rfl
@[simp] theorem pbTxnReqO_ownCFresh : (pbTxnReqO (GF := GF)).ownCFresh = txnReqOwnFresh := rfl
@[simp] theorem pbTxnReqO_anyC : (pbTxnReqO (GF := GF)).anyC = txnReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.TxnRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbTxnReqC_ownedOk
    (wp_SizeOwned : TxnRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : TxnRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : TxnRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : TxnRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : TxnRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : TxnRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbTxnReqC (GF := GF)) pbTxnReqO := by
  unfold PbOwnedOk
  simp only [pbTxnReqC_ty, pbTxnReqC_blank, pbTxnReqC_size, pbTxnReqC_decC, pbTxnReqO_ownC,
    pbTxnReqO_ownCFresh, pbTxnReqO_anyC, pbEncC_pbTxnReqC]
  try dsimp only [pbTxnReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : TxnReqC) E; exact pbOwned_dec_of_ent (txnReqDecC_own l c) E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.TxnRequest) : IProp GF) ⊢ txnReqAny l
    iintro H; unfold txnReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : TxnReqC)
    unfold txnReqOwnC txnReqOwnP txnReqAny
    iintro ⟨%sc, %s1, %s2, %s3, %ps1, %ps2, %ps3, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : TxnReqC)
    unfold txnReqOwnFresh txnReqOwnC
    iintro ⟨%s1, %s2, %s3, %ps1, %ps2, %ps3, H, -⟩
    iexists _, s1, s2, s3, ps1, ps2, ps3; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : TxnReqC)
    show txnReqOwnC (GF := GF) l c ⊢ ⌜(pbTxnReqC (GF := GF)).data.ufValid c⌝
    unfold txnReqOwnC
    iintro ⟨%sc, %s1, %s2, %s3, %ps1, %ps2, %ps3, H⟩
    ihave %Hu := txnReqOwnP_valid l c sc s1 s2 s3 ps1 ps2 ps3 $$ H
    ipureintro; exact (pbTxnReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : TxnReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold txnReqOwnC at Hown
    icases Hown with ⟨%sc, %s1, %s2, %s3, %ps1, %ps2, %ps3, Hown⟩
    wp_apply (wp_SizeOwned l c sc s1 s2 s3 ps1 ps2 ps3 false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold txnReqOwnFresh
    iexists s1, s2, s3, ps1, ps2, ps3
    iframe Hown
    iexact Hsf
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : TxnReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold txnReqOwnFresh at Hown
    icases Hown with ⟨%s1, %s2, %s3, %ps1, %ps2, %ps3, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ s1 s2 s3 ps1 ps2 ps3 true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; intro _; first | rfl | trivial)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold txnReqOwnFresh
    iexists s1, s2, s3, ps1, ps2, ps3
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : TxnReqC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold txnReqOwnFresh at Hown
    icases Hown with ⟨%s1, %s2, %s3, %ps1, %ps2, %ps3, Hown, #Hsf⟩
    iunfold txnReqOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, ⟨%d1, HS1⟩, #H1s, ⟨%d2, HS2⟩, #H2s, ⟨%d3, HS3⟩, #H3s, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨h1, h2, h3, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, SL1, SL2, SL3, us, S⟩
    simp only at h1 h2 h3 hsc
    subst SL1 SL2 SL3 S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) d1 d2 d3 du s1 s2 s3 ps1 ps2 ps3 us c b bs true Hl0 hbs)
      $$ [$Hat $Compare $HS1 $Success $HS2 $Failure $HS3 $H1s $H2s $H3s $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Compare, HS1, Success, HS2, Failure, HS3, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbTxnReqC]
    iframe Hb' Hcap' Hkp
    unfold txnReqOwnFresh txnReqOwnP
    iexists s1, s2, s3, ps1, ps2, ps3
    iframe Hsf
    iexists (etcdserverpb.TxnRequest.mk st s1 s2 s3 us (cacheStore (txnReqSize c)))
    isplitl [state Compare Success Failure HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
    iframe H1s H2s H3s
    isplitl [HS1]
    · iexists d1; iexact HS1
    isplitl [HS2]
    · iexists d2; iexact HS2
    isplitl [HS3]
    · iexists d3; iexact HS3
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : TxnReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : TxnReqC)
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
    have hrt : ∀ c₀ : TxnReqC, txnReqDepth c₀ ≤ pbRecursionLimit → txnReqUfOk c₀ → bs = txnReqEnc c₀ →
        txnReqDecodeC bs = some c₀ := fun c₀ hm hu he => txnReqDecodeC_of_enc bs hbl c₀ hm hu he
    cases hc : txnReqDecodeC bs with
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
        · simp only [pbTxnReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show txnReqDecodeC bs = some c
          exact hc
        · have := txnReqDecodeC_size hc
          show txnReqSize c ≤ 2 * bs.length
          omega
        · exact (pbTxnReqC_ufValid c).2 (txnReqDecodeC_valid hc)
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

/-- **An owned `*TxnRequest` holding `t` as `PbModelSize(false)` leaves it**: every level whose size fits an `int` is
fresh. -/
def txnReqOwnSized (l : Loc) (t : TxnReqC) : IProp GF :=
  iprop(∃ (sc : w32) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc), txnReqOwnP l t sc s1 s2 s3 ps1 ps2 ps3 ∗
    ⌜txnReqSize t < 2 ^ 63 → sc = cacheStore (txnReqSize t)⌝ ∗ txnReqSubFresh ps1 ps2 ps3 t)

/-- A held `*TxnRequest` as `PbModelSize(false)` leaves it (`PbExactSeqOk`'s state). -/
def txnReqSized : PbHold → Loc → TxnReqC → IProp GF
  | .own, l, t => txnReqOwnSized l t
  | .frozen, l, t => iprop(txnReqRoC l t ∗ txnReqFresh l t)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.TxnRequest`'s generated marshal writes the content's encoding at every size** (`PbExactSeqOk`). It
says nothing of `marshals`: the generated marshal does not check the nesting depth. -/
theorem pbTxnReqC_exactSeqOk
    (wp_Size : TxnRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : TxnRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : TxnRequest.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactSeqOk (pbTxnReqC (GF := GF)) pbTxnReqO (fun _ => True) := by
  refine ⟨txnReqSized, ?_, ?_, ?_, ?_⟩ <;> rintro (_ | _) l (c : TxnReqC) <;>
    simp only [pbHeld, txnReqSized, pbTxnReqC_ty, pbTxnReqC_roC, pbTxnReqO_ownC, pbEncC_pbTxnReqC]
  -- it is the message
  · unfold txnReqOwnSized txnReqOwnC
    iintro ⟨%sc, %s1, %s2, %s3, %ps1, %ps2, %ps3, H, -⟩
    iexists sc, s1, s2, s3, ps1, ps2, ps3; iexact H
  · iintro ⟨H, -⟩; iexact H
  -- PbModelSize(false), owned
  · wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold txnReqOwnC at Hown
    icases Hown with ⟨%sc, %s1, %s2, %s3, %ps1, %ps2, %ps3, Hown⟩
    wp_apply (wp_SizeOwned l c sc s1 s2 s3 ps1 ps2 ps3 false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold txnReqOwnSized
    iexists sc', s1, s2, s3, ps1, ps2, ps3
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
    iunfold txnReqOwnSized at Hown
    icases Hown with ⟨%sc, %s1, %s2, %s3, %ps1, %ps2, %ps3, Hown, %Hsc, #Hsf⟩
    wp_apply (wp_SizeOwned l c sc s1 s2 s3 ps1 ps2 ps3 true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; exact Hsc)
    iapply HΦ
    unfold txnReqOwnSized
    iexists sc', s1, s2, s3, ps1, ps2, ps3
    iframe Hown Hsf
    ipureintro; exact fun h => (Hn h).2
  -- PbModelSize(true), frozen
  · wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then txnReqFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n -
    iapply HΦ
    iframe Hro Hfr
  -- PbModelAppend(b, true), owned
  · intro b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold txnReqOwnSized at Hown
    icases Hown with ⟨%sc, %s1, %s2, %s3, %ps1, %ps2, %ps3, Hown, -, #Hsf⟩
    iunfold txnReqOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, ⟨%d1, HS1⟩, #H1s, ⟨%d2, HS2⟩, #H2s, ⟨%d3, HS3⟩, #H3s, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨h1, h2, h3, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, SL1, SL2, SL3, us, S⟩
    simp only at h1 h2 h3 hsc
    subst SL1 SL2 SL3 S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) d1 d2 d3 du s1 s2 s3 ps1 ps2 ps3 us c b bs true Hl0)
      $$ [$Hat $Compare $HS1 $Success $HS2 $Failure $HS3 $H1s $H2s $H3s $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Compare, HS1, Success, HS2, Failure, HS3, HU, HUs, Hr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hr]
    · unfold txnReqOwnC txnReqOwnP
      iexists sc, s1, s2, s3, ps1, ps2, ps3
      iexists (etcdserverpb.TxnRequest.mk st s1 s2 s3 us sc)
      isplitl [state Compare Success Failure HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe H1s H2s H3s
      isplitl [HS1]
      · iexists d1; iexact HS1
      isplitl [HS2]
      · iexists d2; iexact HS2
      isplitl [HS3]
      · iexists d3; iexact HS3
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb, Hcap⟩ := Hr $$ %He
    iframe
  -- PbModelAppend(b, true), frozen
  · intro b bs
    wp_start_folded as ⟨⟨#Hro, #Hfr⟩, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave #Hro' := Hro
    rw [txnReqRoC_eq]
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold txnReqSubs at Hsubs
    icases Hsubs with ⟨⟨%s1, %ps1, #F1, #HS1, #H1s⟩, ⟨%s2, %ps2, #F2, #HS2, #H2s⟩, ⟨%s3, %ps3, #F3, #HS3, #H3s⟩⟩
    ihave ⟨-, #Hsf⟩ := txnReqFresh_elems l c s1 s2 s3 ps1 ps2 ps3 $$ F1 HS1 F2 HS2 F3 HS3 Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 s3 ps1 ps2 ps3
        us c b bs true Hl)
      $$ [$Hat $F1 $HS1 $F2 $HS2 $F3 $HS3 $H1s $H2s $H3s $HU $HUs $Hb $Hcap]
      as %b' %err ⟨-, -, -, -, -, -, -, -, Hr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe Hro'
    iintro %He
    ihave ⟨Hb, Hcap⟩ := Hr $$ %He
    iframe

end proof

end EtcdGrove
end Perennial

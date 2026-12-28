/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.DecideResponse`** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions`' files renamed with `ClientBatch` elements, by the S4.1 recipe, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for a nested type. The size-cache witness is `qpDecRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `qpDecRespDecodeC_enc`, the decoded size bound `qpDecRespDecodeC_size`
(`PbDecideResponseWire.lean`). Closed in `PbDecideResponseCodecOkLinked.lean`. Not registered (`pbModelOf`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Proof.google_golang_org.protobuf.proto.PbExactSeqOk
public import QuePaxa.Spec.raxos.replica.src.DecideResponse__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.DecideResponse__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.DecideResponse__PbModelIsInit
public import QuePaxa.Spec.raxos.replica.src.DecideResponse__PbModelIsNil
public import QuePaxa.Spec.raxos.replica.src.DecideResponse__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.DecideResponse__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.DecideResponse__PbModelReset

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem qpDecRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : QpDecRespC)
    (hu : qpDecRespUfValid c₀) (hm : (∀ k ∈ c₀.batches, models_lab.pbcodec.utf8Valid k.id = true ∧
        ∀ s ∈ k.msgs, models_lab.pbcodec.utf8Valid s.name = true))
    (he : bs = qpDecRespEnc c₀) : qpDecRespDecodeC bs = some c₀ := by
  subst he
  have hl := qpDecRespEnc_length c₀
  exact qpDecRespDecodeC_enc c₀ hu hm (by omega)

theorem qpDecRespFresh_sub (l : Loc) (c : QpDecRespC) (ss : GoSlice) (ps : List Loc) :
    (l.[raxos.replica.src.DecideResponse, go!"ClientBatches"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗ qpDecRespFresh l c -∗
      qpDecRespSubFresh ps c := by
  unfold qpDecRespFresh
  iintro #HP #HS ⟨-, %ss', %ps', #HP', #HS', #Hsf⟩
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem qpDecRespOwnP_valid (l : Loc) (c : QpDecRespC) (sc : w32) (ss : GoSlice)
    (ps : List Loc) :
    qpDecRespOwnP (GF := GF) l c sc ss ps ⊢ ⌜qpDecRespUfValid c⌝ := by
  unfold qpDecRespOwnP
  iintro ⟨%v, -, %Hv, -, Hks, -⟩
  ihave %H2 := qpDrBatchesRoC_valid ps c.batches $$ Hks
  ipureintro; exact ⟨Hv.2.2, H2⟩

variable [package_sem : raxos.replica.src.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raxos.replica.src.DecideResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbQpDecRespC_codecOk
    (wp_Size : QpxDecideResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : QpxDecideResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecideResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxDecideResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxDecideResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : QpxDecideResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbQpDecRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbQpDecRespC_ty, pbQpDecRespC_roC, pbQpDecRespC_blank, pbQpDecRespC_size]
  refine ⟨by go_type_set, by go_type_set, qpDecRespFresh,
    ⟨fun l c => qpDecRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpDecRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then qpDecRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : QpDecRespC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpDecRespSubs at Hsubs
    icases Hsubs with ⟨%ss, %ps, #HP, #HS, #Hks⟩
    ihave #Hsf := qpDecRespFresh_sub l c ss ps $$ HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ss ps us c b bs true Hl hm hbs)
      $$ [$Hat $HP $HS $Hks $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpDecRespC)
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
  · intro l (c : QpDecRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : QpDecRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : qpDecRespAny (GF := GF) l $$ [Hl]
    · unfold qpDecRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpDecRespC, (∀ k ∈ c₀.batches, models_lab.pbcodec.utf8Valid k.id = true ∧
        ∀ s ∈ k.msgs, models_lab.pbcodec.utf8Valid s.name = true) →
        (pbQpDecRespC (GF := GF)).data.ufValid c₀ → bs = qpDecRespEnc c₀ →
        qpDecRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpDecRespDecodeC_of_enc bs hbl c₀ ((pbQpDecRespC_ufValid c₀).1 hu) hm he
    cases hc : qpDecRespDecodeC bs with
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
      · simp only [pbQpDecRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show qpDecRespDecodeC bs = some c
        exact hc
      · have := qpDecRespDecodeC_size hc
        show qpDecRespSize c ≤ 2 * bs.length
        omega
      · exact (pbQpDecRespC_ufValid c).2 (qpDecRespDecodeC_valid hc)
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : QpDecRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold qpDecRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := qpDecRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbQpDecRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbQpDecRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbQpDecRespO_ownC : (pbQpDecRespO (GF := GF)).ownC = qpDecRespOwnC := rfl
@[simp] theorem pbQpDecRespO_ownCFresh : (pbQpDecRespO (GF := GF)).ownCFresh = qpDecRespOwnFresh := rfl
@[simp] theorem pbQpDecRespO_anyC : (pbQpDecRespO (GF := GF)).anyC = qpDecRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.DecideResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbQpDecRespC_ownedOk
    (wp_SizeOwned : QpxDecideResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxDecideResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecideResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxDecideResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxDecideResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : QpxDecideResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbQpDecRespC (GF := GF)) pbQpDecRespO := by
  unfold PbOwnedOk
  simp only [pbQpDecRespC_ty, pbQpDecRespC_blank, pbQpDecRespC_size, pbQpDecRespC_decC, pbQpDecRespO_ownC,
    pbQpDecRespO_ownCFresh, pbQpDecRespO_anyC, pbEncC_pbQpDecRespC]
  try dsimp only [pbQpDecRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : QpDecRespC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val raxos.replica.src.DecideResponse) : IProp GF) ⊢ qpDecRespAny l
    iintro H; unfold qpDecRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : QpDecRespC)
    unfold qpDecRespOwnC qpDecRespOwnP qpDecRespAny
    iintro ⟨%sc, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : QpDecRespC)
    unfold qpDecRespOwnFresh qpDecRespOwnC
    iintro ⟨%ss, %ps, H, -⟩
    iexists _, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : QpDecRespC)
    show qpDecRespOwnC (GF := GF) l c ⊢ ⌜(pbQpDecRespC (GF := GF)).data.ufValid c⌝
    unfold qpDecRespOwnC
    iintro ⟨%sc, %ss, %ps, H⟩
    ihave %Hu := qpDecRespOwnP_valid l c sc ss ps $$ H
    ipureintro; exact (pbQpDecRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : QpDecRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecRespOwnC at Hown
    icases Hown with ⟨%sc, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpDecRespOwnFresh
    iexists ss, ps
    iframe Hown
    iexact Hsf
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : QpDecRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecRespOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; intro _; first | rfl | trivial)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpDecRespOwnFresh
    iexists ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : QpDecRespC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecRespOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    iunfold qpDecRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, S, us, SS⟩
    simp only at hss hsc
    subst SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ss ps us c b bs true Hl0 hm hbs)
      $$ [$Hat $ClientBatches $HS $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨ClientBatches, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbQpDecRespC]
    iframe Hb' Hcap' Hkp
    unfold qpDecRespOwnFresh qpDecRespOwnP
    iexists ss, ps
    iframe Hsf
    iexists (raxos.replica.src.DecideResponse.mk st (cacheStore (qpDecRespSize c)) us ss)
    isplitl [state ClientBatches HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    iframe Hks
    isplitl [HS]
    · iexists ds; iexact HS
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : QpDecRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : QpDecRespC)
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
    have hrt : ∀ c₀ : QpDecRespC, (∀ k ∈ c₀.batches, models_lab.pbcodec.utf8Valid k.id = true ∧
        ∀ s ∈ k.msgs, models_lab.pbcodec.utf8Valid s.name = true) →
        (pbQpDecRespC (GF := GF)).data.ufValid c₀ → bs = qpDecRespEnc c₀ →
        qpDecRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpDecRespDecodeC_of_enc bs hbl c₀ ((pbQpDecRespC_ufValid c₀).1 hu) hm he
    cases hc : qpDecRespDecodeC bs with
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
        · simp only [pbQpDecRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qpDecRespDecodeC bs = some c
          exact hc
        · have := qpDecRespDecodeC_size hc
          show qpDecRespSize c ≤ 2 * bs.length
          omega
        · exact (pbQpDecRespC_ufValid c).2 (qpDecRespDecodeC_valid hc)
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

/-- An owned `*DecideResponse` as its uncached `PbModelSize` leaves it, at every size: the cache `cacheStore` of the size
when it fits an `int`, its sub-messages' witnesses guarded (`qpDecRespSubFresh`). -/
def qpDecRespOwnSized (l : Loc) (c : QpDecRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ss : GoSlice) (ps : List Loc), qpDecRespOwnP l c sc ss ps ∗
    ⌜qpDecRespSize c < 2 ^ 63 → sc = cacheStore (qpDecRespSize c)⌝ ∗ qpDecRespSubFresh ps c)

/-- A held `*DecideResponse` as `PbModelSize(false)` leaves it (`PbExactSeqOk`'s state). -/
def qpDecRespSized : PbHold → Loc → QpDecRespC → IProp GF
  | .own, l, c => qpDecRespOwnSized l c
  | .frozen, l, c => iprop(qpDecRespRoC l c ∗ qpDecRespFresh l c)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.DecideResponse`'s generated marshal writes the content's encoding at every size**
(`PbExactSeqOk`). -/
theorem pbQpDecRespC_exactSeqOk
    (wp_Size : QpxDecideResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : QpxDecideResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxDecideResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactSeqOk (pbQpDecRespC (GF := GF)) pbQpDecRespO (fun _ => True) := by
  refine ⟨qpDecRespSized, ?_, ?_, ?_, ?_⟩ <;> rintro (_ | _) l (c : QpDecRespC) <;>
    simp only [pbHeld, qpDecRespSized, pbQpDecRespC_ty, pbQpDecRespC_roC, pbQpDecRespO_ownC,
      pbEncC_pbQpDecRespC]
  -- it is the message
  · unfold qpDecRespOwnSized qpDecRespOwnC
    iintro ⟨%sc, %ss, %ps, H, -⟩
    iexists sc, ss, ps; iexact H
  · iintro ⟨H, -⟩; iexact H
  -- PbModelSize(false), owned
  · wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecRespOwnC at Hown
    icases Hown with ⟨%sc, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold qpDecRespOwnSized
    iexists sc', ss, ps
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
    iunfold qpDecRespOwnSized at Hown
    icases Hown with ⟨%sc, %ss, %ps, Hown, %Hsc, #Hsf⟩
    wp_apply (wp_SizeOwned l c sc ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; exact Hsc)
    iapply HΦ
    unfold qpDecRespOwnSized
    iexists sc', ss, ps
    iframe Hown Hsf
    ipureintro; exact fun h => (Hn h).2
  -- PbModelSize(true), frozen
  · wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then qpDecRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n -
    iapply HΦ
    iframe Hro Hfr
  -- PbModelAppend(b, true), owned
  · intro b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecRespOwnSized at Hown
    icases Hown with ⟨%sc, %ss, %ps, Hown, -, #Hsf⟩
    iunfold qpDecRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, S, us, SS⟩
    simp only at hss hsc
    subst SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ss ps us c b bs true Hl0)
      $$ [$Hat $ClientBatches $HS $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨ClientBatches, HS, HU, HUs, Hr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hr]
    · unfold qpDecRespOwnC qpDecRespOwnP
      iexists sc, ss, ps
      iexists (raxos.replica.src.DecideResponse.mk st sc us ss)
      isplitl [state ClientBatches HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      iframe Hks
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb, Hcap, -⟩ := Hr $$ %He
    iframe
    try (ipureintro; trivial)
  -- PbModelAppend(b, true), frozen
  · intro b bs
    wp_start_folded as ⟨⟨#Hro, #Hfr⟩, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave #Hro' := Hro
    iunfold qpDecRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpDecRespSubs at Hsubs
    icases Hsubs with ⟨%ss, %ps, #HP, #HS, #Hks⟩
    ihave #Hsf := qpDecRespFresh_sub l c ss ps $$ HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ss ps us c b bs true Hl)
      $$ [$Hat $HP $HS $Hks $HU $HUs $Hb $Hcap]
      as %b' %err ⟨-, -, -, -, Hr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe Hro'
    iintro %He
    ihave ⟨Hb, Hcap, -⟩ := Hr $$ %He
    iframe
    try (ipureintro; trivial)

end proof

end EtcdGrove
end Perennial

/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.ProposerMessage`** (#37 S4 QuePaxa, pb37-h-qpx5, 2026-12-04): as
`RecorderResponse`'s (`PbRecorderResponseCodecOk.lean`), with three `int64`s, one `Proposal` and the `DecidedSlot`
elements (as `Decisions`'); a content marshals iff its `Proposal` marshals and its elements' strings are UTF-8
(`qpPmMarshals`). The size-cache witness is `qpPmFresh` (the level's flag, its `Proposal`'s and its elements'
witnesses); the owned message holds a frozen `Proposal` and frozen elements (s4-design amendment 1); the round trip
`qpPmDecodeC_enc`, the decoded size bound `qpPmDecodeC_size` (`PbProposerMessageWire.lean`). Closed in
`PbProposerMessageCodecOkLinked.lean`. Not registered (`pbModelOf`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Proof.google_golang_org.protobuf.proto.PbExactSeqOk
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage__PbModelIsInit
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage__PbModelIsNil
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage__PbModelReset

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

theorem qpPmDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : QpPmC)
    (hu : qpPmUfValid c₀) (hm : qpPmMarshals c₀) (he : bs = qpPmEnc c₀) : qpPmDecodeC bs = some c₀ := by
  subst he
  have hl := qpPmEnc_length c₀
  exact qpPmDecodeC_enc c₀ hu hm (by omega)

theorem qpPmFresh_sub (l : Loc) (c : QpPmC) (pk : Loc) (ss : GoSlice) (ps : List Loc) :
    (l.[raxos.replica.src.ProposerMessage, go!"P"] ↦□ pk : IProp GF) -∗
      l.[raxos.replica.src.ProposerMessage, go!"DecidedSlots"] ↦□ ss -∗ ss ↦*□ ps -∗ qpPmFresh l c -∗
      qpPmSubFresh pk ps c := by
  unfold qpPmFresh
  iintro #HK #HP #HS ⟨-, %pk', %ss', %ps', #HK', #HP', #HS', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HK HK'
  subst e1
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem qpPmOwnP_valid (l : Loc) (c : QpPmC) (sc : w32) (pk : Loc) (ss : GoSlice) (ps : List Loc) :
    qpPmOwnP (GF := GF) l c sc pk ss ps ⊢ ⌜qpPmUfValid c⌝ := by
  unfold qpPmOwnP
  iintro ⟨%v, -, %Hv, Hh, -, Hks, -⟩
  ihave %H1 : ⌜∀ h, c.p = some h → qpPmPropUfValid h⌝ $$ [Hh]
  · cases hh : c.p with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optQpPmProp]
      ihave %H := qpPmPropRoC_valid _ h $$ Hh
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 := qpPmSlotsRoC_valid ps c.slots $$ Hks
  ipureintro; exact ⟨Hv.2.2.2.2.2.2, H1, H2⟩

variable [package_sem : raxos.replica.src.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raxos.replica.src.ProposerMessage`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbQpPmC_codecOk
    (wp_Size : QpxProposerMessage.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : QpxProposerMessage.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxProposerMessage.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxProposerMessage.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxProposerMessage.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : QpxProposerMessage.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbQpPmC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbQpPmC_ty, pbQpPmC_roC, pbQpPmC_blank, pbQpPmC_size]
  refine ⟨by go_type_set, by go_type_set, qpPmFresh,
    ⟨fun l c => qpPmFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpPmC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then qpPmFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : QpPmC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpPmSubs at Hsubs
    icases Hsubs with ⟨%pk, %ss, %ps, #HT, #HI, #HH, #HS0, #HP, #HS, #Hh, #Hk⟩
    ihave #Hsf := qpPmFresh_sub l c pk ss ps $$ HH HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard pk ss ps us c b bs true Hl hm hbs)
      $$ [$Hat $HT $HI $HH $HS0 $HP $HS $Hh $Hk $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpPmC)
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
  · intro l (c : QpPmC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : QpPmC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : qpPmAny (GF := GF) l $$ [Hl]
    · unfold qpPmAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpPmC, qpPmMarshals c₀ → (pbQpPmC (GF := GF)).data.ufValid c₀ → bs = qpPmEnc c₀ →
        qpPmDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpPmDecodeC_of_enc bs hbl c₀ ((pbQpPmC_ufValid c₀).1 hu) hm he
    cases hc : qpPmDecodeC bs with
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
      · simp only [pbQpPmC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show qpPmDecodeC bs = some c
        exact hc
      · have := qpPmDecodeC_size hc
        show qpPmSize c ≤ 2 * bs.length
        omega
      · exact (pbQpPmC_ufValid c).2 (qpPmDecodeC_valid hc)
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : QpPmC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold qpPmRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := qpPmRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbQpPmC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbQpPmC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbQpPmO_ownC : (pbQpPmO (GF := GF)).ownC = qpPmOwnC := rfl
@[simp] theorem pbQpPmO_ownCFresh : (pbQpPmO (GF := GF)).ownCFresh = qpPmOwnFresh := rfl
@[simp] theorem pbQpPmO_anyC : (pbQpPmO (GF := GF)).anyC = qpPmAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.ProposerMessage`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbQpPmC_ownedOk
    (wp_SizeOwned : QpxProposerMessage.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxProposerMessage.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxProposerMessage.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxProposerMessage.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxProposerMessage.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : QpxProposerMessage.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbQpPmC (GF := GF)) pbQpPmO := by
  unfold PbOwnedOk
  simp only [pbQpPmC_ty, pbQpPmC_blank, pbQpPmC_size, pbQpPmC_decC, pbQpPmO_ownC,
    pbQpPmO_ownCFresh, pbQpPmO_anyC, pbEncC_pbQpPmC]
  try dsimp only [pbQpPmO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : QpPmC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val raxos.replica.src.ProposerMessage) : IProp GF) ⊢ qpPmAny l
    iintro H; unfold qpPmAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : QpPmC)
    unfold qpPmOwnC qpPmOwnP qpPmAny
    iintro ⟨%sc, %pk, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : QpPmC)
    unfold qpPmOwnFresh qpPmOwnC
    iintro ⟨%pk, %ss, %ps, H, -⟩
    iexists _, pk, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : QpPmC)
    show qpPmOwnC (GF := GF) l c ⊢ ⌜(pbQpPmC (GF := GF)).data.ufValid c⌝
    unfold qpPmOwnC
    iintro ⟨%sc, %pk, %ss, %ps, H⟩
    ihave %Hu := qpPmOwnP_valid l c sc pk ss ps $$ H
    ipureintro; exact (pbQpPmC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : QpPmC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmOwnC at Hown
    icases Hown with ⟨%sc, %pk, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc pk ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpPmOwnFresh
    iexists pk, ss, ps
    iframe Hown
    iexact Hsf
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : QpPmC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmOwnFresh at Hown
    icases Hown with ⟨%pk, %ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ pk ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; intro _; first | rfl | trivial)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpPmOwnFresh
    iexists pk, ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : QpPmC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmOwnFresh at Hown
    icases Hown with ⟨%pk, %ss, %ps, Hown, #Hsf⟩
    iunfold qpPmOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX2, hpk, hX3, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, SC, us, X1, X2, PK, X3, SS⟩
    simp only at hX1 hX2 hpk hX3 hss hsc
    subst X1 X2 PK X3 SS SC
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du pk ss ps us c b bs true Hl0 hm hbs)
      $$ [$Hat $Sender $Index $P $S $DecidedSlots $HS $Hh $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Sender, Index, P, S, DecidedSlots, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbQpPmC]
    iframe Hb' Hcap' Hkp
    unfold qpPmOwnFresh qpPmOwnP
    iexists pk, ss, ps
    iframe Hsf
    iexists (raxos.replica.src.ProposerMessage.mk st (cacheStore (qpPmSize c)) us c.sender c.index pk c.s ss)
    isplitl [state Sender Index P S DecidedSlots HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
    iframe Hh Hks
    isplitl [HS]
    · iexists ds; iexact HS
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : QpPmC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : QpPmC)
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
    have hrt : ∀ c₀ : QpPmC, qpPmMarshals c₀ → (pbQpPmC (GF := GF)).data.ufValid c₀ → bs = qpPmEnc c₀ →
        qpPmDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpPmDecodeC_of_enc bs hbl c₀ ((pbQpPmC_ufValid c₀).1 hu) hm he
    cases hc : qpPmDecodeC bs with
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
        · simp only [pbQpPmC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qpPmDecodeC bs = some c
          exact hc
        · have := qpPmDecodeC_size hc
          show qpPmSize c ≤ 2 * bs.length
          omega
        · exact (pbQpPmC_ufValid c).2 (qpPmDecodeC_valid hc)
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

/-- An owned `*ProposerMessage` as its uncached `PbModelSize` leaves it, at every size: the cache `cacheStore` of the size
when it fits an `int`, its sub-messages' witnesses guarded (`qpPmSubFresh`). -/
def qpPmOwnSized (l : Loc) (c : QpPmC) : IProp GF :=
  iprop(∃ (sc : w32) (pk : Loc) (ss : GoSlice) (ps : List Loc), qpPmOwnP l c sc pk ss ps ∗
    ⌜qpPmSize c < 2 ^ 63 → sc = cacheStore (qpPmSize c)⌝ ∗ qpPmSubFresh pk ps c)

/-- A held `*ProposerMessage` as `PbModelSize(false)` leaves it (`PbExactSeqOk`'s state). -/
def qpPmSized : PbHold → Loc → QpPmC → IProp GF
  | .own, l, c => qpPmOwnSized l c
  | .frozen, l, c => iprop(qpPmRoC l c ∗ qpPmFresh l c)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.ProposerMessage`'s generated marshal writes the content's encoding at every size**
(`PbExactSeqOk`). -/
theorem pbQpPmC_exactSeqOk
    (wp_Size : QpxProposerMessage.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : QpxProposerMessage.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxProposerMessage.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactSeqOk (pbQpPmC (GF := GF)) pbQpPmO (fun _ => True) := by
  refine ⟨qpPmSized, ?_, ?_, ?_, ?_⟩ <;> rintro (_ | _) l (c : QpPmC) <;>
    simp only [pbHeld, qpPmSized, pbQpPmC_ty, pbQpPmC_roC, pbQpPmO_ownC,
      pbEncC_pbQpPmC]
  -- it is the message
  · unfold qpPmOwnSized qpPmOwnC
    iintro ⟨%sc, %pk, %ss, %ps, H, -⟩
    iexists sc, pk, ss, ps; iexact H
  · iintro ⟨H, -⟩; iexact H
  -- PbModelSize(false), owned
  · wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmOwnC at Hown
    icases Hown with ⟨%sc, %pk, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc pk ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold qpPmOwnSized
    iexists sc', pk, ss, ps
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
    iunfold qpPmOwnSized at Hown
    icases Hown with ⟨%sc, %pk, %ss, %ps, Hown, %Hsc, #Hsf⟩
    wp_apply (wp_SizeOwned l c sc pk ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; exact Hsc)
    iapply HΦ
    unfold qpPmOwnSized
    iexists sc', pk, ss, ps
    iframe Hown Hsf
    ipureintro; exact fun h => (Hn h).2
  -- PbModelSize(true), frozen
  · wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then qpPmFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n -
    iapply HΦ
    iframe Hro Hfr
  -- PbModelAppend(b, true), owned
  · intro b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpPmOwnSized at Hown
    icases Hown with ⟨%sc, %pk, %ss, %ps, Hown, -, #Hsf⟩
    iunfold qpPmOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX2, hpk, hX3, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, SC, us, X1, X2, PK, X3, SS⟩
    simp only at hX1 hX2 hpk hX3 hss hsc
    subst X1 X2 PK X3 SS SC
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du pk ss ps us c b bs true Hl0)
      $$ [$Hat $Sender $Index $P $S $DecidedSlots $HS $Hh $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Sender, Index, P, S, DecidedSlots, HS, HU, HUs, Hr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hr]
    · unfold qpPmOwnC qpPmOwnP
      iexists sc, pk, ss, ps
      iexists (raxos.replica.src.ProposerMessage.mk st sc us c.sender c.index pk c.s ss)
      isplitl [state Sender Index P S DecidedSlots HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hks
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
    iunfold qpPmRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpPmSubs at Hsubs
    icases Hsubs with ⟨%pk, %ss, %ps, #HT, #HI, #HH, #HS0, #HP, #HS, #Hh, #Hks⟩
    ihave #Hsf := qpPmFresh_sub l c pk ss ps $$ HH HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard pk ss ps us c b bs true Hl)
      $$ [$Hat $HT $HI $HH $HS0 $HP $HS $Hh $Hks $HU $HUs $Hb $Hcap]
      as %b' %err ⟨-, -, -, -, -, -, -, -, Hr⟩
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

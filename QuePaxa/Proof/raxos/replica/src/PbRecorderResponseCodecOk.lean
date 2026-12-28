/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.RecorderResponse`** (#37 S4 QuePaxa, pb37-h-qpx3, 2026-12-04): as `mvccpb.Event`'s
(`mvccpb/PbEventCodecOk.lean`), with `S` and the flag among the level's fields; a content marshals iff its
`Proposal`s' elements are UTF-8 (`qpRrMarshals`). The size-cache witness is `qpRrFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `qpRrDecodeC_enc`, the decoded size bound `qpRrDecodeC_size`
(`PbRecorderResponseWire.lean`). Closed in `PbQpRrCodecOkLinked.lean`. Not registered (`pbModelOf`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelIsInit
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelIsNil
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelReset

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

theorem qpRrDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : QpRrC)
    (hu : qpRrUfValid c₀) (hm : qpRrMarshals c₀) (he : bs = qpRrEnc c₀) : qpRrDecodeC bs = some c₀ := by
  subst he
  have hl := qpRrEnc_length c₀
  exact qpRrDecodeC_enc c₀ hu hm (by omega)

theorem qpRrFresh_sub (l : Loc) (c : QpRrC) (pk pp : Loc) :
    (l.[raxos.replica.src.RecorderResponse, go!"F"] ↦□ pk : IProp GF) -∗
      l.[raxos.replica.src.RecorderResponse, go!"M"] ↦□ pp -∗ qpRrFresh l c -∗
      qpRrSubFresh pk pp c := by
  unfold qpRrFresh
  iintro #HH #HP ⟨-, %pk', %pp', #HH', #HP', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  iexact Hsf

theorem qpRrOwnP_valid (l : Loc) (c : QpRrC) (sc : w32) (pk pp : Loc) :
    qpRrOwnP (GF := GF) l c sc pk pp ⊢ ⌜qpRrUfValid c⌝ := by
  unfold qpRrOwnP
  iintro ⟨%v, -, %Hv, Hh, Hk, -⟩
  ihave %H1 : ⌜∀ h, c.f = some h → ufWire qpRrPropSchema h.uf⌝ $$ [Hh]
  · cases hh : c.f with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optQpRrProp]; unfold qpRrPropRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 : ⌜∀ k, c.m = some k → ufWire qpRrPropSchema k.uf⌝ $$ [Hk]
  · cases hk : c.m with
    | none => ipureintro; intro k e; cases e
    | some k =>
      simp only [optQpRrProp]; unfold qpRrPropRoC
      icases Hk with ⟨-, -, -, %H⟩
      ipureintro; intro k' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2.2.2, H1, H2⟩

variable [package_sem : raxos.replica.src.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raxos.replica.src.RecorderResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbQpRrC_codecOk
    (wp_Size : QpxRecorderResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : QpxRecorderResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxRecorderResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxRecorderResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxRecorderResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : QpxRecorderResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbQpRrC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbQpRrC_ty, pbQpRrC_roC, pbQpRrC_blank, pbQpRrC_size]
  refine ⟨by go_type_set, by go_type_set, qpRrFresh,
    ⟨fun l c => qpRrFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpRrC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then qpRrFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : QpRrC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpRrRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpRrSubs at Hsubs
    icases Hsubs with ⟨%pk, %pp, #HT, #HH, #HP, #HB, #Hh, #Hk⟩
    ihave #Hsf := qpRrFresh_sub l c pk pp $$ HH HP Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard pk pp us c b bs true Hl hm hbs)
      $$ [$Hat $HT $HH $HP $HB $Hh $Hk $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpRrC)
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
  · intro l (c : QpRrC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : QpRrC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : qpRrAny (GF := GF) l $$ [Hl]
    · unfold qpRrAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpRrC, qpRrMarshals c₀ → (pbQpRrC (GF := GF)).data.ufValid c₀ → bs = qpRrEnc c₀ →
        qpRrDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpRrDecodeC_of_enc bs hbl c₀ ((pbQpRrC_ufValid c₀).1 hu) hm he
    cases hc : qpRrDecodeC bs with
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
      · simp only [pbQpRrC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show qpRrDecodeC bs = some c
        exact hc
      · have := qpRrDecodeC_size hc
        show qpRrSize c ≤ 2 * bs.length
        omega
      · exact (pbQpRrC_ufValid c).2 (qpRrDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : QpRrC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold qpRrRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := qpRrRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbQpRrC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbQpRrC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbQpRrO_ownC : (pbQpRrO (GF := GF)).ownC = qpRrOwnC := rfl
@[simp] theorem pbQpRrO_ownCFresh : (pbQpRrO (GF := GF)).ownCFresh = qpRrOwnFresh := rfl
@[simp] theorem pbQpRrO_anyC : (pbQpRrO (GF := GF)).anyC = qpRrAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.RecorderResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbQpRrC_ownedOk
    (wp_SizeOwned : QpxRecorderResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxRecorderResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxRecorderResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxRecorderResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxRecorderResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : QpxRecorderResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbQpRrC (GF := GF)) pbQpRrO := by
  unfold PbOwnedOk
  simp only [pbQpRrC_ty, pbQpRrC_blank, pbQpRrC_size, pbQpRrC_decC, pbQpRrO_ownC,
    pbQpRrO_ownCFresh, pbQpRrO_anyC, pbEncC_pbQpRrC]
  try dsimp only [pbQpRrO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : QpRrC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val raxos.replica.src.RecorderResponse) : IProp GF) ⊢ qpRrAny l
    iintro H; unfold qpRrAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : QpRrC)
    unfold qpRrOwnC qpRrOwnP qpRrAny
    iintro ⟨%sc, %pk, %pp, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : QpRrC)
    unfold qpRrOwnFresh qpRrOwnC
    iintro ⟨%pk, %pp, H, -⟩
    iexists _, pk, pp; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : QpRrC)
    show qpRrOwnC (GF := GF) l c ⊢ ⌜(pbQpRrC (GF := GF)).data.ufValid c⌝
    unfold qpRrOwnC
    iintro ⟨%sc, %pk, %pp, H⟩
    ihave %Hu := qpRrOwnP_valid l c sc pk pp $$ H
    ipureintro; exact (pbQpRrC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : QpRrC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpRrOwnC at Hown
    icases Hown with ⟨%sc, %pk, %pp, Hown⟩
    wp_apply (wp_SizeOwned l c sc pk pp false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpRrOwnFresh
    iexists pk, pp
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : QpRrC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpRrOwnFresh at Hown
    icases Hown with ⟨%pk, %pp, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ pk pp true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold qpRrOwnFresh
    iexists pk, pp
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : QpRrC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpRrOwnFresh at Hown
    icases Hown with ⟨%pk, %pp, Hown, #Hsf⟩
    iunfold qpRrOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hk, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hty, hph, hpk, hnf, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, SC, us, TY, PH, PK, NF⟩
    simp only at hty hph hpk hnf hsc
    subst TY PH PK NF SC
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du pk pp us c b bs true Hl0 hm hbs)
      $$ [$Hat $S $F $M $ClientBatchesNotFound $Hh $Hk $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨S, F, M, ClientBatchesNotFound, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbQpRrC]
    iframe Hb' Hcap' Hkp
    unfold qpRrOwnFresh qpRrOwnP
    iexists pk, pp
    iframe Hsf
    iexists (raxos.replica.src.RecorderResponse.mk st (cacheStore (qpRrSize c)) us c.s pk pp c.nf)
    isplitl [state S F M ClientBatchesNotFound HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
    iframe Hh Hk
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : QpRrC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : QpRrC)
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
    have hrt : ∀ c₀ : QpRrC, qpRrMarshals c₀ → (pbQpRrC (GF := GF)).data.ufValid c₀ → bs = qpRrEnc c₀ →
        qpRrDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpRrDecodeC_of_enc bs hbl c₀ ((pbQpRrC_ufValid c₀).1 hu) hm he
    cases hc : qpRrDecodeC bs with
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
        · simp only [pbQpRrC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qpRrDecodeC bs = some c
          exact hc
        · have := qpRrDecodeC_size hc
          show qpRrSize c ≤ 2 * bs.length
          omega
        · exact (pbQpRrC_ufValid c).2 (qpRrDecodeC_valid hc).1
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

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.RecorderResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), and only a content that marshals. -/
theorem pbQpRrC_exactOk
    (wp_Size : QpxRecorderResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : QpxRecorderResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxRecorderResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbQpRrC (GF := GF)) pbQpRrO
      (fun c => (pbQpRrC (GF := GF)).data.marshals ((pbQpRrC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbQpRrC_ty, pbQpRrC_roC, pbQpRrO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : QpRrC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : QpRrC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpRrOwnC at Hown
    icases Hown with ⟨%sc, %pk, %pp, Hown⟩
    wp_apply (wp_SizeOwned l c sc pk pp false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold qpRrOwnC
    iexists sc', pk, pp
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : QpRrC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpRrRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold qpRrSubs at Hsubs
    icases Hsubs with ⟨%pk, %pp, #HT, #HH, #HP, #HB, #Hh, #Hk⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard pk pp us c b bs true Hl)
      $$ [$Hat $HT $HH $HP $HB $Hh $Hk $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbQpRrC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbQpRrC_marshals c).2 hq
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : QpRrC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpRrOwnC at Hown
    icases Hown with ⟨%sc, %pk, %pp, Hown⟩
    iunfold qpRrOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hk, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hty, hph, hpk, hnf, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, SC, us, TY, PH, PK, NF⟩
    simp only at hty hph hpk hnf hsc
    subst TY PH PK NF SC
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du pk pp us c b bs true Hl0)
      $$ [$Hat $S $F $M $ClientBatchesNotFound $Hh $Hk $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨S, F, M, ClientBatchesNotFound, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold qpRrOwnC qpRrOwnP
      iexists _, pk, pp
      iexists (raxos.replica.src.RecorderResponse.mk st _ us c.s pk pp c.nf)
      isplitl [state S F M ClientBatchesNotFound HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hk
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbQpRrC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbQpRrC_marshals c).2 hq

end proof

end EtcdGrove
end Perennial

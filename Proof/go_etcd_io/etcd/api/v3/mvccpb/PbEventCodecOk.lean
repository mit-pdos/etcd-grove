/-
**`PbCodecOk` and `PbOwnedOk` at `mvccpb.Event`** (#37 S4.3 batch G, 2026-12-04): as `PutResponse`'s
(`etcdserverpb/PbPutResponseCodecOk.lean`), with the enum `Type` among the level's fields. The size-cache witness is `eventFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `eventDecodeC_enc`, the decoded size bound `eventDecodeC_size`
(`PbEventWire.lean`). Closed in `PbEventCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelReset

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

theorem eventDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : EventC)
    (hu : eventUfValid c₀) (he : bs = eventEnc c₀) : eventDecodeC bs = some c₀ := by
  subst he
  have hl := eventEnc_length c₀
  exact eventDecodeC_enc c₀ hu (by omega)

theorem eventFresh_sub (l : Loc) (c : EventC) (pk pp : Loc) :
    (l.[mvccpb.Event, go!"Kv"] ↦□ pk : IProp GF) -∗
      l.[mvccpb.Event, go!"PrevKv"] ↦□ pp -∗ eventFresh l c -∗
      eventSubFresh pk pp c := by
  unfold eventFresh
  iintro #HH #HP ⟨-, %pk', %pp', #HH', #HP', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  iexact Hsf

theorem eventOwnP_valid (l : Loc) (c : EventC) (sc : w32) (pk pp : Loc) :
    eventOwnP (GF := GF) l c sc pk pp ⊢ ⌜eventUfValid c⌝ := by
  unfold eventOwnP
  iintro ⟨%v, -, %Hv, Hh, Hk, -⟩
  ihave %H1 : ⌜∀ h, c.kv = some h → ufWire kvSchema h.uf⌝ $$ [Hh]
  · cases hh : c.kv with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optKv]; unfold kvRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 : ⌜∀ k, c.prevKv = some k → ufWire kvSchema k.uf⌝ $$ [Hk]
  · cases hk : c.prevKv with
    | none => ipureintro; intro k e; cases e
    | some k =>
      simp only [optKv]; unfold kvRoC
      icases Hk with ⟨-, -, -, %H⟩
      ipureintro; intro k' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2.2, H1, H2⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`mvccpb.Event`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbEventC_codecOk
    (wp_Size : mvccpb.Event.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : mvccpb.Event.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : mvccpb.Event.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : mvccpb.Event.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : mvccpb.Event.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : mvccpb.Event.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbEventC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbEventC_ty, pbEventC_roC, pbEventC_blank, pbEventC_size]
  refine ⟨by go_type_set, by go_type_set, eventFresh,
    ⟨fun l c => eventFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : EventC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then eventFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : EventC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold eventRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold eventSubs at Hsubs
    icases Hsubs with ⟨%pk, %pp, #HT, #HH, #HP, #Hh, #Hk⟩
    ihave #Hsf := eventFresh_sub l c pk pp $$ HH HP Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard pk pp us c b bs true Hl hbs)
      $$ [$Hat $HT $HH $HP $Hh $Hk $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : EventC)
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
  · intro l (c : EventC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : EventC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : eventAny (GF := GF) l $$ [Hl]
    · unfold eventAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : EventC, (pbEventC (GF := GF)).data.ufValid c₀ → bs = eventEnc c₀ →
        eventDecodeC bs = some c₀ := fun c₀ hu he =>
      eventDecodeC_of_enc bs hbl c₀ ((pbEventC_ufValid c₀).1 hu) he
    cases hc : eventDecodeC bs with
    | none =>
      simp only
      icases Hr with ⟨⟨%e, %Herr, -⟩, -⟩
      isplitr
      · ipureintro
        rintro ⟨c₀, -, hu, he⟩
        rw [hrt c₀ hu he] at hc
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
      · simp only [pbEventC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show eventDecodeC bs = some c
        exact hc
      · have := eventDecodeC_size hc
        show eventSize c ≤ 2 * bs.length
        omega
      · exact (pbEventC_ufValid c).2 (eventDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : EventC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold eventRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := eventRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbEventC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbEventC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbEventO_ownC : (pbEventO (GF := GF)).ownC = eventOwnC := rfl
@[simp] theorem pbEventO_ownCFresh : (pbEventO (GF := GF)).ownCFresh = eventOwnFresh := rfl
@[simp] theorem pbEventO_anyC : (pbEventO (GF := GF)).anyC = eventAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`mvccpb.Event`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbEventC_ownedOk
    (wp_SizeOwned : mvccpb.Event.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : mvccpb.Event.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : mvccpb.Event.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : mvccpb.Event.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : mvccpb.Event.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : mvccpb.Event.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbEventC (GF := GF)) pbEventO := by
  unfold PbOwnedOk
  simp only [pbEventC_ty, pbEventC_blank, pbEventC_size, pbEventC_decC, pbEventO_ownC,
    pbEventO_ownCFresh, pbEventO_anyC, pbEncC_pbEventC]
  try dsimp only [pbEventO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : EventC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val mvccpb.Event) : IProp GF) ⊢ eventAny l
    iintro H; unfold eventAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : EventC)
    unfold eventOwnC eventOwnP eventAny
    iintro ⟨%sc, %pk, %pp, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : EventC)
    unfold eventOwnFresh eventOwnC
    iintro ⟨%pk, %pp, H, -⟩
    iexists _, pk, pp; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : EventC)
    show eventOwnC (GF := GF) l c ⊢ ⌜(pbEventC (GF := GF)).data.ufValid c⌝
    unfold eventOwnC
    iintro ⟨%sc, %pk, %pp, H⟩
    ihave %Hu := eventOwnP_valid l c sc pk pp $$ H
    ipureintro; exact (pbEventC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : EventC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold eventOwnC at Hown
    icases Hown with ⟨%sc, %pk, %pp, Hown⟩
    wp_apply (wp_SizeOwned l c sc pk pp false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold eventOwnFresh
    iexists pk, pp
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : EventC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold eventOwnFresh at Hown
    icases Hown with ⟨%pk, %pp, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ pk pp true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold eventOwnFresh
    iexists pk, pp
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : EventC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold eventOwnFresh at Hown
    icases Hown with ⟨%pk, %pp, Hown, #Hsf⟩
    iunfold eventOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hk, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hty, hph, hpk, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, TY, PH, PK, us, S⟩
    simp only at hty hph hpk hsc
    subst TY PH PK S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du pk pp us c b bs true Hl0 hbs)
      $$ [$Hat $Type' $Kv $PrevKv $Hh $Hk $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Type', Kv, PrevKv, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbEventC]
    iframe Hb' Hcap' Hkp
    unfold eventOwnFresh eventOwnP
    iexists pk, pp
    iframe Hsf
    iexists (mvccpb.Event.mk st c.type pk pp us (cacheStore (eventSize c)))
    isplitl [state Type' Kv PrevKv HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
    iframe Hh Hk
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : EventC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : EventC)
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
    have hrt : ∀ c₀ : EventC, (pbEventC (GF := GF)).data.ufValid c₀ → bs = eventEnc c₀ →
        eventDecodeC bs = some c₀ := fun c₀ hu he =>
      eventDecodeC_of_enc bs hbl c₀ ((pbEventC_ufValid c₀).1 hu) he
    cases hc : eventDecodeC bs with
    | none =>
      simp only
      icases Hr with ⟨⟨%e, %Herr, -⟩, Hany⟩
      isplitr
      · ipureintro
        rintro ⟨c₀, -, hu, he⟩
        rw [hrt c₀ hu he] at hc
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
        · simp only [pbEventC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show eventDecodeC bs = some c
          exact hc
        · have := eventDecodeC_size hc
          show eventSize c ≤ 2 * bs.length
          omega
        · exact (pbEventC_ufValid c).2 (eventDecodeC_valid hc)
        · intro c₀ _ hu he
          rw [hrt c₀ hu he] at hc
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

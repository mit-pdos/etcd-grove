/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.PutResponse`** (#37 S4.1, 2026-12-03): as `PutRequest`'s
(`PbPutRequestCodecOk.lean`), for the first nested type. The size-cache witness is `putRespFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `putRespDecodeC_enc`, the decoded size bound `putRespDecodeC_size`
(`PbPutResponseWire.lean`). Closed in `PbPutResponseCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelReset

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

theorem putRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : PutRespC)
    (hu : putRespUfValid c₀) (he : bs = putRespEnc c₀) : putRespDecodeC bs = some c₀ := by
  subst he
  have hl := putRespEnc_length c₀
  exact putRespDecodeC_enc c₀ hu (by omega)

theorem putRespFresh_sub (l : Loc) (c : PutRespC) (ph pk : Loc) :
    (l.[etcdserverpb.PutResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.PutResponse, go!"PrevKv"] ↦□ pk -∗ putRespFresh l c -∗
      putRespSubFresh ph pk c := by
  unfold putRespFresh
  iintro #HH #HP ⟨-, %ph', %pk', #HH', #HP', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  iexact Hsf

theorem putRespOwnP_valid (l : Loc) (c : PutRespC) (sc : w32) (ph pk : Loc) :
    putRespOwnP (GF := GF) l c sc ph pk ⊢ ⌜putRespUfValid c⌝ := by
  unfold putRespOwnP
  iintro ⟨%v, -, %Hv, Hh, Hk, -⟩
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 : ⌜∀ k, c.prevKv = some k → ufWire kvSchema k.uf⌝ $$ [Hk]
  · cases hk : c.prevKv with
    | none => ipureintro; intro k e; cases e
    | some k =>
      simp only [optKv]; unfold kvRoC
      icases Hk with ⟨-, -, -, %H⟩
      ipureintro; intro k' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2, H1, H2⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.PutResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbPutRespC_codecOk
    (wp_Size : PutResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : PutResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : PutResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : PutResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : PutResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : PutResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbPutRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbPutRespC_ty, pbPutRespC_roC, pbPutRespC_blank, pbPutRespC_size]
  refine ⟨by go_type_set, by go_type_set, putRespFresh,
    ⟨fun l c => putRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : PutRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then putRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : PutRespC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold putRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold putRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %pk, #HH, #HP, #Hh, #Hk⟩
    ihave #Hsf := putRespFresh_sub l c ph pk $$ HH HP Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph pk us c b bs true Hl hbs)
      $$ [$Hat $HH $HP $Hh $Hk $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : PutRespC)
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
  · intro l (c : PutRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : PutRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : putRespAny (GF := GF) l $$ [Hl]
    · unfold putRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : PutRespC, (pbPutRespC (GF := GF)).data.ufValid c₀ → bs = putRespEnc c₀ →
        putRespDecodeC bs = some c₀ := fun c₀ hu he =>
      putRespDecodeC_of_enc bs hbl c₀ ((pbPutRespC_ufValid c₀).1 hu) he
    cases hc : putRespDecodeC bs with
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
      · simp only [pbPutRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show putRespDecodeC bs = some c
        exact hc
      · have := putRespDecodeC_size hc
        show putRespSize c ≤ 2 * bs.length
        omega
      · exact (pbPutRespC_ufValid c).2 (putRespDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : PutRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold putRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := putRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbPutRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbPutRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbPutRespO_ownC : (pbPutRespO (GF := GF)).ownC = putRespOwnC := rfl
@[simp] theorem pbPutRespO_ownCFresh : (pbPutRespO (GF := GF)).ownCFresh = putRespOwnFresh := rfl
@[simp] theorem pbPutRespO_anyC : (pbPutRespO (GF := GF)).anyC = putRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.PutResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbPutRespC_ownedOk
    (wp_SizeOwned : PutResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : PutResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : PutResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : PutResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : PutResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : PutResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbPutRespC (GF := GF)) pbPutRespO := by
  unfold PbOwnedOk
  simp only [pbPutRespC_ty, pbPutRespC_blank, pbPutRespC_size, pbPutRespC_decC, pbPutRespO_ownC,
    pbPutRespO_ownCFresh, pbPutRespO_anyC, pbEncC_pbPutRespC]
  try dsimp only [pbPutRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : PutRespC) E; exact putRespDecC_own l c E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.PutResponse) : IProp GF) ⊢ putRespAny l
    iintro H; unfold putRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : PutRespC)
    unfold putRespOwnC putRespOwnP putRespAny
    iintro ⟨%sc, %ph, %pk, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : PutRespC)
    unfold putRespOwnFresh putRespOwnC
    iintro ⟨%ph, %pk, H, -⟩
    iexists _, ph, pk; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : PutRespC)
    show putRespOwnC (GF := GF) l c ⊢ ⌜(pbPutRespC (GF := GF)).data.ufValid c⌝
    unfold putRespOwnC
    iintro ⟨%sc, %ph, %pk, H⟩
    ihave %Hu := putRespOwnP_valid l c sc ph pk $$ H
    ipureintro; exact (pbPutRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : PutRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold putRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %pk, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph pk false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold putRespOwnFresh
    iexists ph, pk
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : PutRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold putRespOwnFresh at Hown
    icases Hown with ⟨%ph, %pk, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph pk true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold putRespOwnFresh
    iexists ph, pk
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : PutRespC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold putRespOwnFresh at Hown
    icases Hown with ⟨%ph, %pk, Hown, #Hsf⟩
    iunfold putRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hk, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hpk, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, PK, us, S⟩
    simp only at hph hpk hsc
    subst PH PK S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph pk us c b bs true Hl0 hbs)
      $$ [$Hat $Header $PrevKv $Hh $Hk $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, PrevKv, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbPutRespC]
    iframe Hb' Hcap' Hkp
    unfold putRespOwnFresh putRespOwnP
    iexists ph, pk
    iframe Hsf
    iexists (etcdserverpb.PutResponse.mk st ph pk us (cacheStore (putRespSize c)))
    isplitl [state Header PrevKv HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
    iframe Hh Hk
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : PutRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : PutRespC)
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
    have hrt : ∀ c₀ : PutRespC, (pbPutRespC (GF := GF)).data.ufValid c₀ → bs = putRespEnc c₀ →
        putRespDecodeC bs = some c₀ := fun c₀ hu he =>
      putRespDecodeC_of_enc bs hbl c₀ ((pbPutRespC_ufValid c₀).1 hu) he
    cases hc : putRespDecodeC bs with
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
        · simp only [pbPutRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show putRespDecodeC bs = some c
          exact hc
        · have := putRespDecodeC_size hc
          show putRespSize c ≤ 2 * bs.length
          omega
        · exact (pbPutRespC_ufValid c).2 (putRespDecodeC_valid hc)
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

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.PutResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
every content marshals. -/
theorem pbPutRespC_exactOk
    (wp_Size : PutResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : PutResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : PutResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbPutRespC (GF := GF)) pbPutRespO
      (fun c => (pbPutRespC (GF := GF)).data.marshals ((pbPutRespC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbPutRespC_ty, pbPutRespC_roC, pbPutRespO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : PutRespC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : PutRespC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold putRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %pk, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph pk false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold putRespOwnC
    iexists sc', ph, pk
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : PutRespC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold putRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold putRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %pk, #HH, #HP, #Hh, #Hk⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard ph pk us c b bs true Hl)
      $$ [$Hat $HH $HP $Hh $Hk $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbPutRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : PutRespC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold putRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %pk, Hown⟩
    iunfold putRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hk, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hpk, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, PK, us, S⟩
    simp only at hph hpk hsc
    subst PH PK S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du ph pk us c b bs true Hl0)
      $$ [$Hat $Header $PrevKv $Hh $Hk $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, PrevKv, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold putRespOwnC putRespOwnP
      iexists sc, ph, pk
      iexists (etcdserverpb.PutResponse.mk st ph pk us sc)
      isplitl [state Header PrevKv HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
      iframe Hh Hk
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbPutRespC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

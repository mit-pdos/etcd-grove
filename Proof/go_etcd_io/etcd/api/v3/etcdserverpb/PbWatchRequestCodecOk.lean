/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.WatchRequest`** (#37 S4.3 batch G, 2026-12-04): as `WatchRequest`'s
(`PbWatchRequestCodecOk.lean`). The size-cache witness is `watchReqFresh` (the level's flag and its member's
witness); the owned message holds a frozen member; the round trip `watchReqDecodeC_enc` (no premise on the
nesting: a `WatchRequest`'s is two), the decoded size bound `watchReqDecodeC_size` (`PbWatchRequestWire.lean`).
Closed in `PbWatchRequestCodecOkLinked.lean`. Not registered (`pbModelOf`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest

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

theorem watchReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : WatchReqC)
    (hm : True) (hu : watchReqUfOk c₀) (he : bs = watchReqEnc c₀) :
    watchReqDecodeC bs = some c₀ := by
  subst he
  have hl := watchReqEnc_length c₀
  exact watchReqDecodeC_enc c₀ hu (by omega)

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.WatchRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbWatchReqC_codecOk
    (wp_Size : WatchRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : WatchRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : WatchRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : WatchRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : WatchRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : WatchRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbWatchReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbWatchReqC_ty, pbWatchReqC_roC, pbWatchReqC_blank, pbWatchReqC_size]
  refine ⟨by go_type_set, by go_type_set, watchReqFresh,
    ⟨fun l c => watchReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : WatchReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then watchReqFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : WatchReqC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    rw [watchReqRoC_eq]
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold watchReqSubs at Hsubs
    icases Hsubs with ⟨%iv, #HR, #HO⟩
    ihave ⟨-, #Hmf⟩ := watchReqFresh_member l c iv $$ HR Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard iv us c b bs true Hl hbs)
      $$ [$Hat $HR $HO $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hmf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : WatchReqC)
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
  · intro l (c : WatchReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : WatchReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : watchReqAny (GF := GF) l $$ [Hl]
    · unfold watchReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : WatchReqC, True → watchReqUfOk c₀ → bs = watchReqEnc c₀ →
        watchReqDecodeC bs = some c₀ := fun c₀ hm hu he => watchReqDecodeC_of_enc bs hbl c₀ hm hu he
    cases hc : watchReqDecodeC bs with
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
      · simp only [pbWatchReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show watchReqDecodeC bs = some c
        exact hc
      · have := watchReqDecodeC_size hc
        show watchReqSize c ≤ 2 * bs.length
        omega
      · exact (pbWatchReqC_ufValid c).2 (watchReqDecodeC_valid hc)
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : WatchReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · rw [watchReqRoC_eq]
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := watchReqRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbWatchReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbWatchReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbWatchReqO_ownC : (pbWatchReqO (GF := GF)).ownC = watchReqOwnC := rfl
@[simp] theorem pbWatchReqO_ownCFresh : (pbWatchReqO (GF := GF)).ownCFresh = watchReqOwnFresh := rfl
@[simp] theorem pbWatchReqO_anyC : (pbWatchReqO (GF := GF)).anyC = watchReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.WatchRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbWatchReqC_ownedOk
    (wp_SizeOwned : WatchRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : WatchRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : WatchRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : WatchRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : WatchRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : WatchRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbWatchReqC (GF := GF)) pbWatchReqO := by
  unfold PbOwnedOk
  simp only [pbWatchReqC_ty, pbWatchReqC_blank, pbWatchReqC_size, pbWatchReqC_decC, pbWatchReqO_ownC,
    pbWatchReqO_ownCFresh, pbWatchReqO_anyC, pbEncC_pbWatchReqC]
  try dsimp only [pbWatchReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : WatchReqC) E; exact watchReqDecC_own l c E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.WatchRequest) : IProp GF) ⊢ watchReqAny l
    iintro H; unfold watchReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : WatchReqC)
    unfold watchReqOwnC watchReqOwnP watchReqAny
    iintro ⟨%sc, %iv, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : WatchReqC)
    unfold watchReqOwnFresh watchReqOwnC
    iintro ⟨%iv, H, -⟩
    iexists _, iv; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : WatchReqC)
    show watchReqOwnC (GF := GF) l c ⊢ ⌜(pbWatchReqC (GF := GF)).data.ufValid c⌝
    unfold watchReqOwnC
    iintro ⟨%sc, %iv, H⟩
    ihave %Hu := watchReqOwnP_valid l c sc iv $$ H
    ipureintro; exact (pbWatchReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : WatchReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchReqOwnC at Hown
    icases Hown with ⟨%sc, %iv, Hown⟩
    wp_apply (wp_SizeOwned l c sc iv false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold watchReqOwnFresh
    iexists iv
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : WatchReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchReqOwnFresh at Hown
    icases Hown with ⟨%iv, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ iv true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold watchReqOwnFresh
    iexists iv
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : WatchReqC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchReqOwnFresh at Hown
    icases Hown with ⟨%iv, Hown, #Hsf⟩
    iunfold watchReqOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #HO, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hiv, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, RQ, us, S⟩
    simp only at hiv hsc
    subst RQ S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du iv us c b bs true Hl0 hbs)
      $$ [$Hat $RequestUnion $HO $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨RequestUnion, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbWatchReqC]
    iframe Hb' Hcap' Hkp
    unfold watchReqOwnFresh watchReqOwnP
    iexists iv
    iframe Hsf
    iexists (etcdserverpb.WatchRequest.mk st iv us (cacheStore (watchReqSize c)))
    isplitl [state RequestUnion HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    iframe HO
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : WatchReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : WatchReqC)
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
    have hrt : ∀ c₀ : WatchReqC, True → watchReqUfOk c₀ → bs = watchReqEnc c₀ →
        watchReqDecodeC bs = some c₀ := fun c₀ hm hu he => watchReqDecodeC_of_enc bs hbl c₀ hm hu he
    cases hc : watchReqDecodeC bs with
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
        · simp only [pbWatchReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show watchReqDecodeC bs = some c
          exact hc
        · have := watchReqDecodeC_size hc
          show watchReqSize c ≤ 2 * bs.length
          omega
        · exact (pbWatchReqC_ufValid c).2 (watchReqDecodeC_valid hc)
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
/-- **`etcdserverpb.WatchRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbWatchReqC_exactOk
    (wp_Size : WatchRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : WatchRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : WatchRequest.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbWatchReqC (GF := GF)) pbWatchReqO
      (fun c => (pbWatchReqC (GF := GF)).data.marshals ((pbWatchReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbWatchReqC_ty, pbWatchReqC_roC, pbWatchReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : WatchReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : WatchReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchReqOwnC at Hown
    icases Hown with ⟨%sc, %iv, Hown⟩
    wp_apply (wp_SizeOwned l c sc iv false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold watchReqOwnC
    iexists sc', iv
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : WatchReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    rw [watchReqRoC_eq]
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold watchReqSubs at Hsubs
    icases Hsubs with ⟨%iv, #HR, #HO⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard iv us c b bs true Hl)
      $$ [$Hat $HR $HO $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbWatchReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : WatchReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchReqOwnC at Hown
    icases Hown with ⟨%sc, %iv, Hown⟩
    iunfold watchReqOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #HO, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hiv, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, RQ, us, S⟩
    simp only at hiv hsc
    subst RQ S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) du iv us c b bs true Hl0)
      $$ [$Hat $RequestUnion $HO $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨RequestUnion, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · unfold watchReqOwnC watchReqOwnP
      iexists _, iv
      iexists (etcdserverpb.WatchRequest.mk st iv us _)
      isplitl [state RequestUnion HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      iframe HO
      iexists du; iexact HUs
    iintro %He
    ihave ⟨Hb', Hcap'⟩ := Hr $$ %He
    rw [pbEncC_pbWatchReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

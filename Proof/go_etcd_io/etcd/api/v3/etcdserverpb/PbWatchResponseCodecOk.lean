/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.WatchResponse`** (#37 S4.3 batch G, by the S4.1 recipe, 2026-12-04): as
`RangeResponse`'s (`PbRangeResponseCodecOk.lean`: a header and a repeated message field, here of nested `Event`s), with
`AuthenticateResponse`'s string: a message **marshals** iff its `CancelReason` is valid UTF-8 (`pbWatchRespC_marshals`),
which the append contracts and the round trip take. The size-cache witness is `watchRespFresh` (the level's flag and
its sub-messages' witnesses, each event's its own and its sub-messages'); the owned message holds frozen sub-messages
(s4-design amendment 1); the round trip `watchRespDecodeC_enc`, the decoded size bound `watchRespDecodeC_size` (at most
twice the input, as `Event`'s) (`PbWatchResponseWire.lean`). Closed in `PbWatchResponseCodecOkLinked.lean`. Not
registered (`pbModelOf`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Proof.google_golang_org.protobuf.proto.PbExactSeqOk
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelReset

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

theorem watchRespDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : WatchRespC)
    (hu : watchRespUfValid c₀) (hm : models_lab.pbcodec.utf8Valid c₀.cancelReason = true)
    (he : bs = watchRespEnc c₀) : watchRespDecodeC bs = some c₀ := by
  subst he
  have hl := watchRespEnc_length c₀
  exact watchRespDecodeC_enc c₀ hu hm (by omega)

theorem watchRespFresh_sub (l : Loc) (c : WatchRespC) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    (l.[etcdserverpb.WatchResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.WatchResponse, go!"Events"] ↦□ ss -∗ ss ↦*□ ps -∗ watchRespFresh l c -∗
      watchRespSubFresh ph ps c := by
  unfold watchRespFresh
  iintro #HH #HP #HS ⟨-, %ph', %ss', %ps', #HH', #HP', #HS', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem watchRespOwnP_valid (l : Loc) (c : WatchRespC) (sc : w32) (ph : Loc) (ss : GoSlice)
    (ps : List Loc) :
    watchRespOwnP (GF := GF) l c sc ph ss ps ⊢ ⌜watchRespUfValid c⌝ := by
  unfold watchRespOwnP
  iintro ⟨%v, -, %Hv, Hh, -, Hks, -⟩
  ihave %H2 := eventsRoC_valid ps c.events $$ Hks
  ihave %H1 : ⌜∀ h, c.header = some h → ufWire respHeaderSchema h.uf⌝ $$ [Hh]
  · cases hh : c.header with
    | none => ipureintro; intro h e; cases e
    | some h =>
      simp only [optHdr]; unfold hdrRoC
      icases Hh with ⟨-, -, -, %H⟩
      ipureintro; intro h' e; simp only [Option.some.injEq] at e; subst e; exact H
  ipureintro; exact ⟨Hv.2.2.2.2.2.2.2.2.2, H1, H2⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.WatchResponse`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbWatchRespC_codecOk
    (wp_Size : WatchResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : WatchResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : WatchResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : WatchResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : WatchResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : WatchResponse.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbWatchRespC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbWatchRespC_ty, pbWatchRespC_roC, pbWatchRespC_blank, pbWatchRespC_size]
  refine ⟨by go_type_set, by go_type_set, watchRespFresh,
    ⟨fun l c => watchRespFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : WatchRespC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then watchRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : WatchRespC) b bs hm hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold watchRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HW, #HCr, #HCa, #HR, #HN, #HF, #HP, #HS, #Hh, #Hks⟩
    ihave #Hsf := watchRespFresh_sub l c ph ss ps $$ HH HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ss ps us c b bs true Hl hm hbs)
      $$ [$Hat $HH $HW $HCr $HCa $HR $HN $HF $HP $HS $Hh $Hks $HU $HUs $Hb $Hcap]
      as %b' ⟨-, -, -, -, -, -, -, -, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : WatchRespC)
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
      ipureintro; first | rfl | exact fun _ => trivial | trivial
  -- PbModelIsInit()
  · intro l (c : WatchRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : WatchRespC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : watchRespAny (GF := GF) l $$ [Hl]
    · unfold watchRespAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : WatchRespC, models_lab.pbcodec.utf8Valid c₀.cancelReason = true →
        (pbWatchRespC (GF := GF)).data.ufValid c₀ → bs = watchRespEnc c₀ →
        watchRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      watchRespDecodeC_of_enc bs hbl c₀ ((pbWatchRespC_ufValid c₀).1 hu) hm he
    cases hc : watchRespDecodeC bs with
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
      · simp only [pbWatchRespC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show watchRespDecodeC bs = some c
        exact hc
      · have := watchRespDecodeC_size hc
        show watchRespSize c ≤ 2 * bs.length
        omega
      · exact (pbWatchRespC_ufValid c).2 (watchRespDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : WatchRespC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold watchRespRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := watchRespRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbWatchRespC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbWatchRespC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbWatchRespO_ownC : (pbWatchRespO (GF := GF)).ownC = watchRespOwnC := rfl
@[simp] theorem pbWatchRespO_ownCFresh : (pbWatchRespO (GF := GF)).ownCFresh = watchRespOwnFresh := rfl
@[simp] theorem pbWatchRespO_anyC : (pbWatchRespO (GF := GF)).anyC = watchRespAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.WatchResponse`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbWatchRespC_ownedOk
    (wp_SizeOwned : WatchResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : WatchResponse.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : WatchResponse.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : WatchResponse.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : WatchResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : WatchResponse.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbWatchRespC (GF := GF)) pbWatchRespO := by
  unfold PbOwnedOk
  simp only [pbWatchRespC_ty, pbWatchRespC_blank, pbWatchRespC_size, pbWatchRespC_decC, pbWatchRespO_ownC,
    pbWatchRespO_ownCFresh, pbWatchRespO_anyC, pbEncC_pbWatchRespC]
  try dsimp only [pbWatchRespO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : WatchRespC) E; exact watchRespDecC_own l c E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.WatchResponse) : IProp GF) ⊢ watchRespAny l
    iintro H; unfold watchRespAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : WatchRespC)
    unfold watchRespOwnC watchRespOwnP watchRespAny
    iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : WatchRespC)
    unfold watchRespOwnFresh watchRespOwnC
    iintro ⟨%ph, %ss, %ps, H, -⟩
    iexists _, ph, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : WatchRespC)
    show watchRespOwnC (GF := GF) l c ⊢ ⌜(pbWatchRespC (GF := GF)).data.ufValid c⌝
    unfold watchRespOwnC
    iintro ⟨%sc, %ph, %ss, %ps, H⟩
    ihave %Hu := watchRespOwnP_valid l c sc ph ss ps $$ H
    ipureintro; exact (pbWatchRespC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : WatchRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold watchRespOwnFresh
    iexists ph, ss, ps
    iframe Hown
    iexact Hsf
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : WatchRespC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ph ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; intro _; first | rfl | trivial)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold watchRespOwnFresh
    iexists ph, ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : WatchRespC) b bs hm hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchRespOwnFresh at Hown
    icases Hown with ⟨%ph, %ss, %ps, Hown, #Hsf⟩
    iunfold watchRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hwi, hcr, hca, hcrv, hcn, hfr, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, WI, CR, CA, CRV, CN, FR, SS, us, S⟩
    simp only at hph hwi hcr hca hcrv hcn hfr hss hsc
    subst PH WI CR CA CRV CN FR SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ss ps us c b bs true Hl0 hm hbs)
      $$ [$Hat $Header $WatchId $Created $Canceled $CompactRevision $CancelReason $Fragment $Events $HS $Hh $Hks
        $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Header, WatchId, Created, Canceled, CompactRevision, CancelReason, Fragment, Events, HS, HU, HUs,
        Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbWatchRespC]
    iframe Hb' Hcap' Hkp
    unfold watchRespOwnFresh watchRespOwnP
    iexists ph, ss, ps
    iframe Hsf
    iexists (etcdserverpb.WatchResponse.mk st ph c.watchId c.created c.canceled c.compactRevision c.cancelReason
      c.fragment ss us (cacheStore (watchRespSize c)))
    isplitl [state Header WatchId Created Canceled CompactRevision CancelReason Fragment Events HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
    iframe Hh Hks
    isplitl [HS]
    · iexists ds; iexact HS
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : WatchRespC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : WatchRespC)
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
    have hrt : ∀ c₀ : WatchRespC, models_lab.pbcodec.utf8Valid c₀.cancelReason = true →
        (pbWatchRespC (GF := GF)).data.ufValid c₀ → bs = watchRespEnc c₀ →
        watchRespDecodeC bs = some c₀ := fun c₀ hm hu he =>
      watchRespDecodeC_of_enc bs hbl c₀ ((pbWatchRespC_ufValid c₀).1 hu) hm he
    cases hc : watchRespDecodeC bs with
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
        · simp only [pbWatchRespC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show watchRespDecodeC bs = some c
          exact hc
        · have := watchRespDecodeC_size hc
          show watchRespSize c ≤ 2 * bs.length
          omega
        · exact (pbWatchRespC_ufValid c).2 (watchRespDecodeC_valid hc).1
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

/-- An owned `*WatchResponse` as its uncached `PbModelSize` leaves it, at every size: the cache `cacheStore` of the size
when it fits an `int`, its sub-messages' witnesses guarded (`watchRespSubFresh`). -/
def watchRespOwnSized (l : Loc) (c : WatchRespC) : IProp GF :=
  iprop(∃ (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc), watchRespOwnP l c sc ph ss ps ∗
    ⌜watchRespSize c < 2 ^ 63 → sc = cacheStore (watchRespSize c)⌝ ∗ watchRespSubFresh ph ps c)

/-- A held `*WatchResponse` as `PbModelSize(false)` leaves it (`PbExactSeqOk`'s state). -/
def watchRespSized : PbHold → Loc → WatchRespC → IProp GF
  | .own, l, c => watchRespOwnSized l c
  | .frozen, l, c => iprop(watchRespRoC l c ∗ watchRespFresh l c)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.WatchResponse`'s generated marshal writes the content's encoding at every size**
(`PbExactSeqOk`). -/
theorem pbWatchRespC_exactSeqOk
    (wp_Size : WatchResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : WatchResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : WatchResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactSeqOk (pbWatchRespC (GF := GF)) pbWatchRespO (fun _ => True) := by
  refine ⟨watchRespSized, ?_, ?_, ?_, ?_⟩ <;> rintro (_ | _) l (c : WatchRespC) <;>
    simp only [pbHeld, watchRespSized, pbWatchRespC_ty, pbWatchRespC_roC, pbWatchRespO_ownC,
      pbEncC_pbWatchRespC]
  -- it is the message
  · unfold watchRespOwnSized watchRespOwnC
    iintro ⟨%sc, %ph, %ss, %ps, H, -⟩
    iexists sc, ph, ss, ps; iexact H
  · iintro ⟨H, -⟩; iexact H
  -- PbModelSize(false), owned
  · wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchRespOwnC at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ph ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    unfold watchRespOwnSized
    iexists sc', ph, ss, ps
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
    iunfold watchRespOwnSized at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown, %Hsc, #Hsf⟩
    wp_apply (wp_SizeOwned l c sc ph ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; exact Hsc)
    iapply HΦ
    unfold watchRespOwnSized
    iexists sc', ph, ss, ps
    iframe Hown Hsf
    ipureintro; exact fun h => (Hn h).2
  -- PbModelSize(true), frozen
  · wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then watchRespFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n -
    iapply HΦ
    iframe Hro Hfr
  -- PbModelAppend(b, true), owned
  · intro b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchRespOwnSized at Hown
    icases Hown with ⟨%sc, %ph, %ss, %ps, Hown, -, #Hsf⟩
    iunfold watchRespOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hph, hwi, hcr, hca, hcrv, hcn, hfr, hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, PH, WI, CR, CA, CRV, CN, FR, SS, us, S⟩
    simp only at hph hwi hcr hca hcrv hcn hfr hss hsc
    subst PH WI CR CA CRV CN FR SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ph ss ps us c b bs true Hl0)
      $$ [$Hat $Header $WatchId $Created $Canceled $CompactRevision $CancelReason $Fragment $Events $HS $Hh $Hks
        $unknownFields $HUs $Hb $Hcap]
      as %b' %err ⟨Header, WatchId, Created, Canceled, CompactRevision, CancelReason, Fragment, Events, HS, HU, HUs, Hr⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    isplitr [Hr]
    · unfold watchRespOwnC watchRespOwnP
      iexists sc, ph, ss, ps
      iexists (etcdserverpb.WatchResponse.mk st ph c.watchId c.created c.canceled c.compactRevision c.cancelReason
        c.fragment ss us sc)
      isplitl [state Header WatchId Created Canceled CompactRevision CancelReason Fragment Events HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hks
      isplitl [HS]
      · iexists ds; iexact HS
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
    iunfold watchRespRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold watchRespSubs at Hsubs
    icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HW, #HCr, #HCa, #HR, #HN, #HF, #HP, #HS, #Hh, #Hks⟩
    ihave #Hsf := watchRespFresh_sub l c ph ss ps $$ HH HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ph ss ps us c b bs true Hl)
      $$ [$Hat $HH $HW $HCr $HCa $HR $HN $HF $HP $HS $Hh $Hks $HU $HUs $Hb $Hcap]
      as %b' %err ⟨-, -, -, -, -, -, -, -, -, -, -, Hr⟩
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

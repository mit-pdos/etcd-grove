/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.WatchCreateRequest`** (#37 S4.3 batch G, 2026-12-04, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbWatchCreateReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbWatchCreateReqO`, each from the methods' proved specs
(`WatchCreateRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`watchCreateReqFresh` (`pbMsg`'s flag set to the size); the round trip `watchCreateReqDecodeC_enc`, the decoded size
bound `watchCreateReqDecodeC_size` (`PbWatchCreateRequestWire.lean`). Closed over the methods' proofs in
`PbWatchCreateRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbWatchCreateReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelReset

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- The round trip at the bytes `Unmarshal` reads: an encoding with valid unknown fields, of bytes below
`2^63`, decodes back to its content. -/
theorem watchCreateReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : WatchCreateReqC)
    (hu : ufWire watchCreateReqSchema c₀.uf) (he : bs = watchCreateReqEnc c₀) : watchCreateReqDecodeC bs = some c₀ := by
  subst he
  have hl := watchCreateReqEnc_length c₀
  exact watchCreateReqDecodeC_enc c₀ hu (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.WatchCreateRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbWatchCreateReqC_codecOk
    (wp_Size : WatchCreateRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : WatchCreateRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : WatchCreateRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : WatchCreateRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : WatchCreateRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : WatchCreateRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbWatchCreateReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbWatchCreateReqC_ty, pbWatchCreateReqC_roC, pbWatchCreateReqC_blank, pbWatchCreateReqC_size]
  refine ⟨by go_type_set, by go_type_set, watchCreateReqFresh,
    ⟨fun l c => watchCreateReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : WatchCreateReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : WatchCreateReqC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold watchCreateReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold watchCreateReqCells at Hc
    icases Hc with ⟨%s1, %s2, %s3, #Hf, #HB1, #HB2, #HB3⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 s3 us c b bs
      true Hl) $$ [$Hf $HB1 $HB2 $HB3 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : WatchCreateReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn (Or.inl rfl)
    · iintro %h
      iapply Hfr
      ipureintro; first | exact ⟨rfl, h⟩ | exact h
  -- PbModelIsInit()
  · intro l (c : WatchCreateReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : WatchCreateReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : watchCreateReqAny (GF := GF) l $$ [Hl]
    · unfold watchCreateReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : WatchCreateReqC, (pbWatchCreateReqC (GF := GF)).data.ufValid c₀ → bs = watchCreateReqEnc c₀ →
        watchCreateReqDecodeC bs = some c₀ := fun c₀ hu he =>
      watchCreateReqDecodeC_of_enc bs hbl c₀ ((pbWatchCreateReqC_ufValid c₀).1 hu) he
    cases hc : watchCreateReqDecodeC bs with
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
      · simp only [pbWatchCreateReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show watchCreateReqDecodeC bs = some c
        exact hc
      · have := watchCreateReqDecodeC_size hc
        show watchCreateReqSize c ≤ 2 * bs.length
        omega
      · exact (pbWatchCreateReqC_ufValid c).2 (watchCreateReqDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : WatchCreateReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire watchCreateReqSchema c.uf⌝ $$ [Hro]
    · iunfold watchCreateReqRoC at Hro
      icases Hro with ⟨%Hl, -, -, %Hu⟩
      ipureintro; exact ⟨Hl, Hu⟩
    obtain ⟨Hnn, Hu⟩ := Hnn
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbWatchCreateReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbWatchCreateReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbWatchCreateReqO_ownC : (pbWatchCreateReqO (GF := GF)).ownC = watchCreateReqOwnC := rfl
@[simp] theorem pbWatchCreateReqO_ownCFresh (l : Loc) (c : WatchCreateReqC) :
    (pbWatchCreateReqO (GF := GF)).ownCFresh l c = watchCreateReqOwnAt l c (cacheStore (watchCreateReqSize c)) := rfl
@[simp] theorem pbWatchCreateReqO_anyC : (pbWatchCreateReqO (GF := GF)).anyC = watchCreateReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.WatchCreateRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbWatchCreateReqC_ownedOk
    (wp_SizeOwned : WatchCreateRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : WatchCreateRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : WatchCreateRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : WatchCreateRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : WatchCreateRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : WatchCreateRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbWatchCreateReqC (GF := GF)) pbWatchCreateReqO := by
  unfold PbOwnedOk
  simp only [pbWatchCreateReqC_ty, pbWatchCreateReqC_blank, pbWatchCreateReqC_size, pbWatchCreateReqC_decC, pbWatchCreateReqO_ownC,
    pbWatchCreateReqO_ownCFresh, pbWatchCreateReqO_anyC, pbEncC_pbWatchCreateReqC]
  dsimp only [pbWatchCreateReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : WatchCreateReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.WatchCreateRequest) : IProp GF) ⊢ watchCreateReqAny l
    iintro H; unfold watchCreateReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : WatchCreateReqC); exact watchCreateReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : WatchCreateReqC); exact watchCreateReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : WatchCreateReqC)
    show watchCreateReqOwnC (GF := GF) l c ⊢ ⌜(pbWatchCreateReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := watchCreateReqOwnC_uf l c $$ H
    ipureintro; exact (pbWatchCreateReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : WatchCreateReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold watchCreateReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : WatchCreateReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_SizeOwned l c _ true (fun _ => rfl)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : WatchCreateReqC) b bs _ _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold watchCreateReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold watchCreateReqOwnV at Hv
    icases Hv with ⟨⟨%d1, HB1⟩, ⟨%d2, HB2⟩, ⟨%d3, HB3⟩, ⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX3, hX4, hX5, hX6, hX7, Huf⟩ := Hvals
    rcases sv with ⟨st, s1, s2, X3, X4, s3, X5, X6, X7, us, S⟩
    simp only at hX3 hX4 hX5 hX6 hX7 Hsc
    subst hX3 hX4 hX5 hX6 hX7 Hsc
    iStructNamed Hl
    ihave Hf : watchCreateReqFields (GF := GF) l (DFrac.own 1) s1 s2 s3 c
        $$ [Key RangeEnd StartRevision ProgressNotify Filters PrevKv WatchId Fragment]
    · unfold watchCreateReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d1 d2 d3 du s1 s2 s3 us c b bs true Hl0)
      $$ [$Hf $HB1 $HB2 $HB3 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HB1, HB2, HB3, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbWatchCreateReqC]
    iframe Hb' Hcap' Hkp
    iunfold watchCreateReqFields at Hf
    icases Hf with ⟨Key, RangeEnd, StartRevision, ProgressNotify, Filters, PrevKv, WatchId, Fragment⟩
    unfold watchCreateReqOwnAt watchCreateReqOwnV
    iexists (etcdserverpb.WatchCreateRequest.mk st s1 s2 c.startRevision c.progressNotify s3 c.prevKv c.watchId c.fragment us
      (cacheStore (watchCreateReqSize c)))
    isplitl [state Key RangeEnd StartRevision ProgressNotify Filters PrevKv WatchId Fragment HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HB1]
      · iexists d1; iexact HB1
      isplitl [HB2]
      · iexists d2; iexact HB2
      isplitl [HB3]
      · iexists d3; iexact HB3
      isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : WatchCreateReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : WatchCreateReqC)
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
    have hrt : ∀ c₀ : WatchCreateReqC, (pbWatchCreateReqC (GF := GF)).data.ufValid c₀ → bs = watchCreateReqEnc c₀ →
        watchCreateReqDecodeC bs = some c₀ := fun c₀ hu he =>
      watchCreateReqDecodeC_of_enc bs hbl c₀ ((pbWatchCreateReqC_ufValid c₀).1 hu) he
    cases hc : watchCreateReqDecodeC bs with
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
        · simp only [pbWatchCreateReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show watchCreateReqDecodeC bs = some c
          exact hc
        · have := watchCreateReqDecodeC_size hc
          show watchCreateReqSize c ≤ 2 * bs.length
          omega
        · exact (pbWatchCreateReqC_ufValid c).2 (watchCreateReqDecodeC_uf hc)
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

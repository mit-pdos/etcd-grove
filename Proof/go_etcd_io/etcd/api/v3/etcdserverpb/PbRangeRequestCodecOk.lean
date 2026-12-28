/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.RangeRequest`** (#37 S4.3, 2026-12-03, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbRangeReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbRangeReqO`, each from the methods' proved specs
(`RangeRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`rangeReqFresh` (`pbMsg`'s flag set to the size); the round trip `rangeReqDecodeC_enc`, the decoded size
bound `rangeReqDecodeC_size` (`PbRangeRequestWire.lean`). Closed over the methods' proofs in
`PbRangeRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbRangeReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelReset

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
theorem rangeReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : RangeReqC)
    (hu : ufWire rangeReqSchema c₀.uf) (he : bs = rangeReqEnc c₀) : rangeReqDecodeC bs = some c₀ := by
  subst he
  have hl := rangeReqEnc_length c₀
  have h1 := rangeReqSize_key_le c₀
  have h2 := rangeReqSize_rangeEnd_le c₀
  exact rangeReqDecodeC_enc c₀ hu (by omega) (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.RangeRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbRangeReqC_codecOk
    (wp_Size : RangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : RangeRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : RangeRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : RangeRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : RangeRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : RangeRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbRangeReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbRangeReqC_ty, pbRangeReqC_roC, pbRangeReqC_blank, pbRangeReqC_size]
  refine ⟨by go_type_set, by go_type_set, rangeReqFresh,
    ⟨fun l c => rangeReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : RangeReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : RangeReqC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold rangeReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold rangeReqCells at Hc
    icases Hc with ⟨%s1, %s2, #Hf, #HB1, #HB2⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 us c b bs true Hl)
      $$ [$Hf $HB1 $HB2 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : RangeReqC)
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
  · intro l (c : RangeReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : RangeReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : rangeReqAny (GF := GF) l $$ [Hl]
    · unfold rangeReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : RangeReqC, (pbRangeReqC (GF := GF)).data.ufValid c₀ → bs = rangeReqEnc c₀ →
        rangeReqDecodeC bs = some c₀ := fun c₀ hu he =>
      rangeReqDecodeC_of_enc bs hbl c₀ ((pbRangeReqC_ufValid c₀).1 hu) he
    cases hc : rangeReqDecodeC bs with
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
      · simp only [pbRangeReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show rangeReqDecodeC bs = some c
        exact hc
      · have := rangeReqDecodeC_size hc
        show rangeReqSize c ≤ 2 * bs.length
        omega
      · exact (pbRangeReqC_ufValid c).2 (rangeReqDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : RangeReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire rangeReqSchema c.uf⌝ $$ [Hro]
    · iunfold rangeReqRoC at Hro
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
    · simp only [pbRangeReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbRangeReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbRangeReqO_ownC : (pbRangeReqO (GF := GF)).ownC = rangeReqOwnC := rfl
@[simp] theorem pbRangeReqO_ownCFresh (l : Loc) (c : RangeReqC) :
    (pbRangeReqO (GF := GF)).ownCFresh l c = rangeReqOwnAt l c (cacheStore (rangeReqSize c)) := rfl
@[simp] theorem pbRangeReqO_anyC : (pbRangeReqO (GF := GF)).anyC = rangeReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.RangeRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbRangeReqC_ownedOk
    (wp_SizeOwned : RangeRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : RangeRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : RangeRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : RangeRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : RangeRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : RangeRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbRangeReqC (GF := GF)) pbRangeReqO := by
  unfold PbOwnedOk
  simp only [pbRangeReqC_ty, pbRangeReqC_blank, pbRangeReqC_size, pbRangeReqC_decC, pbRangeReqO_ownC,
    pbRangeReqO_ownCFresh, pbRangeReqO_anyC, pbEncC_pbRangeReqC]
  dsimp only [pbRangeReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : RangeReqC) E; exact pbOwned_dec_of_ent (rangeReqDecC_own l c) E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.RangeRequest) : IProp GF) ⊢ rangeReqAny l
    iintro H; unfold rangeReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : RangeReqC); exact rangeReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : RangeReqC); exact rangeReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : RangeReqC)
    show rangeReqOwnC (GF := GF) l c ⊢ ⌜(pbRangeReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := rangeReqOwnC_uf l c $$ H
    ipureintro; exact (pbRangeReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : RangeReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold rangeReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : RangeReqC) hsz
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
  · intro l (c : RangeReqC) b bs _ _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold rangeReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold rangeReqOwnV at Hv
    icases Hv with ⟨⟨%d1, HB1⟩, ⟨%d2, HB2⟩, ⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX3, hX4, hX5, hX6, hX7, hX8, hX9, hX10, hX11, hX12, hX13, Huf⟩ := Hvals
    rcases sv with ⟨st, s1, s2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, us, S⟩
    simp only at hX3 hX4 hX5 hX6 hX7 hX8 hX9 hX10 hX11 hX12 hX13 Hsc
    subst hX3 hX4 hX5 hX6 hX7 hX8 hX9 hX10 hX11 hX12 hX13 Hsc
    iStructNamed Hl
    ihave Hf : rangeReqFields (GF := GF) l (DFrac.own 1) s1 s2 c $$ [Key RangeEnd Limit Revision SortOrder SortTarget Serializable KeysOnly CountOnly MinModRevision MaxModRevision MinCreateRevision MaxCreateRevision]
    · unfold rangeReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d1 d2 du s1 s2 us c b bs true Hl0)
      $$ [$Hf $HB1 $HB2 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HB1, HB2, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbRangeReqC]
    iframe Hb' Hcap' Hkp
    iunfold rangeReqFields at Hf
    icases Hf with ⟨Key, RangeEnd, Limit, Revision, SortOrder, SortTarget, Serializable, KeysOnly, CountOnly, MinModRevision, MaxModRevision, MinCreateRevision, MaxCreateRevision⟩
    unfold rangeReqOwnAt rangeReqOwnV
    iexists (etcdserverpb.RangeRequest.mk st s1 s2 c.limit c.revision c.sortOrder c.sortTarget c.serializable c.keysOnly c.countOnly c.minModRevision c.maxModRevision c.minCreateRevision c.maxCreateRevision us
      (cacheStore (rangeReqSize c)))
    isplitl [state Key RangeEnd Limit Revision SortOrder SortTarget Serializable KeysOnly CountOnly MinModRevision MaxModRevision MinCreateRevision MaxCreateRevision HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HB1]
      · iexists d1; iexact HB1
      isplitl [HB2]
      · iexists d2; iexact HB2
      isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : RangeReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : RangeReqC)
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
    have hrt : ∀ c₀ : RangeReqC, (pbRangeReqC (GF := GF)).data.ufValid c₀ → bs = rangeReqEnc c₀ →
        rangeReqDecodeC bs = some c₀ := fun c₀ hu he =>
      rangeReqDecodeC_of_enc bs hbl c₀ ((pbRangeReqC_ufValid c₀).1 hu) he
    cases hc : rangeReqDecodeC bs with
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
        · simp only [pbRangeReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show rangeReqDecodeC bs = some c
          exact hc
        · have := rangeReqDecodeC_size hc
          show rangeReqSize c ≤ 2 * bs.length
          omega
        · exact (pbRangeReqC_ufValid c).2 (rangeReqDecodeC_uf hc)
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
/-- **`etcdserverpb.RangeRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
every content marshals. -/
theorem pbRangeReqC_exactOk
    (wp_Size : RangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : RangeRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : RangeRequest.PbModelAppend.spec (GF := GF) (hG := hG)) :
    PbExactOk (pbRangeReqC (GF := GF)) pbRangeReqO
      (fun c => (pbRangeReqC (GF := GF)).data.marshals ((pbRangeReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbRangeReqC_ty, pbRangeReqC_roC, pbRangeReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : RangeReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : RangeReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold rangeReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold rangeReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : RangeReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold rangeReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold rangeReqCells at Hc
    icases Hc with ⟨%s1, %s2, #Hf, #HB1, #HB2⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 us c b bs true Hl)
      $$ [$Hf $HB1 $HB2 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', -⟩
    iapply HΦ
    iintro -
    rw [pbEncC_pbRangeReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : RangeReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold rangeReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold rangeReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold rangeReqOwnV at Hv
    icases Hv with ⟨⟨%d1, HB1⟩, ⟨%d2, HB2⟩, ⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX3, hX4, hX5, hX6, hX7, hX8, hX9, hX10, hX11, hX12, hX13, Huf⟩ := Hvals
    rcases sv with ⟨st, s1, s2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, us, S⟩
    simp only at hX3 hX4 hX5 hX6 hX7 hX8 hX9 hX10 hX11 hX12 hX13 Hsc
    subst hX3 hX4 hX5 hX6 hX7 hX8 hX9 hX10 hX11 hX12 hX13 Hsc
    iStructNamed Hl
    ihave Hf : rangeReqFields (GF := GF) l (DFrac.own 1) s1 s2 c $$ [Key RangeEnd Limit Revision SortOrder SortTarget Serializable KeysOnly CountOnly MinModRevision MaxModRevision MinCreateRevision MaxCreateRevision]
    · unfold rangeReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d1 d2 du s1 s2 us c b bs true Hl0)
      $$ [$Hf $HB1 $HB2 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HB1, HB2, HU, HUs, Hb', Hcap', -⟩
    iapply HΦ
    isplitr [Hb' Hcap']
    · iunfold rangeReqFields at Hf
      icases Hf with ⟨Key, RangeEnd, Limit, Revision, SortOrder, SortTarget, Serializable, KeysOnly, CountOnly, MinModRevision, MaxModRevision, MinCreateRevision, MaxCreateRevision⟩
      unfold rangeReqOwnC rangeReqOwnAt rangeReqOwnV
      iexists _
      iexists (etcdserverpb.RangeRequest.mk st s1 s2 c.limit c.revision c.sortOrder c.sortTarget c.serializable c.keysOnly c.countOnly c.minModRevision c.maxModRevision c.minCreateRevision c.maxCreateRevision us
        _)
      isplitl [state Key RangeEnd Limit Revision SortOrder SortTarget Serializable KeysOnly CountOnly MinModRevision MaxModRevision MinCreateRevision MaxCreateRevision HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB1]
        · iexists d1; iexact HB1
        isplitl [HB2]
        · iexists d2; iexact HB2
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
      ipureintro; rfl
    iintro -
    rw [pbEncC_pbRangeReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

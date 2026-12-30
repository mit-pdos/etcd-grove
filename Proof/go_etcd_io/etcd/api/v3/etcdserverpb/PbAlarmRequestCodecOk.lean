/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AlarmRequest`** (#37 S4.3 batch I, 2026-12-04, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbAlarmReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbAlarmReqO`, each from the methods' proved specs
(`AlarmRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`alarmReqFresh` (`pbMsg`'s flag set to the size); the round trip `alarmReqDecodeC_enc`, the decoded size
bound `alarmReqDecodeC_size` (`PbAlarmRequestWire.lean`). Closed over the methods' proofs in
`PbAlarmRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbAlarmReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelReset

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
theorem alarmReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AlarmReqC)
    (hu : ufWire alarmReqSchema c₀.uf) (he : bs = alarmReqEnc c₀) : alarmReqDecodeC bs = some c₀ := by
  subst he
  have hl := alarmReqEnc_length c₀
  exact alarmReqDecodeC_enc c₀ hu

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.AlarmRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAlarmReqC_codecOk
    (wp_Size : AlarmRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AlarmRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AlarmRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AlarmRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AlarmRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AlarmRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAlarmReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAlarmReqC_ty, pbAlarmReqC_roC, pbAlarmReqC_blank, pbAlarmReqC_size]
  refine ⟨by go_type_set, by go_type_set, alarmReqFresh,
    ⟨fun l c => alarmReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AlarmReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : AlarmReqC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold alarmReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold alarmReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AlarmReqC)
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
  · intro l (c : AlarmReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AlarmReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : alarmReqAny (GF := GF) l $$ [Hl]
    · unfold alarmReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AlarmReqC, (pbAlarmReqC (GF := GF)).data.ufValid c₀ → bs = alarmReqEnc c₀ →
        alarmReqDecodeC bs = some c₀ := fun c₀ hu he =>
      alarmReqDecodeC_of_enc bs hbl c₀ ((pbAlarmReqC_ufValid c₀).1 hu) he
    cases hc : alarmReqDecodeC bs with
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
      · simp only [pbAlarmReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show alarmReqDecodeC bs = some c
        exact hc
      · have := alarmReqDecodeC_size hc
        show alarmReqSize c ≤ 2 * bs.length
        omega
      · exact (pbAlarmReqC_ufValid c).2 (alarmReqDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AlarmReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire alarmReqSchema c.uf⌝ $$ [Hro]
    · iunfold alarmReqRoC at Hro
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
    · simp only [pbAlarmReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAlarmReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAlarmReqO_ownC : (pbAlarmReqO (GF := GF)).ownC = alarmReqOwnC := rfl
@[simp] theorem pbAlarmReqO_ownCFresh (l : Loc) (c : AlarmReqC) :
    (pbAlarmReqO (GF := GF)).ownCFresh l c = alarmReqOwnAt l c (cacheStore (alarmReqSize c)) := rfl
@[simp] theorem pbAlarmReqO_anyC : (pbAlarmReqO (GF := GF)).anyC = alarmReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AlarmRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAlarmReqC_ownedOk
    (wp_SizeOwned : AlarmRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AlarmRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AlarmRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AlarmRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AlarmRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AlarmRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAlarmReqC (GF := GF)) pbAlarmReqO := by
  unfold PbOwnedOk
  simp only [pbAlarmReqC_ty, pbAlarmReqC_blank, pbAlarmReqC_size, pbAlarmReqC_decC, pbAlarmReqO_ownC,
    pbAlarmReqO_ownCFresh, pbAlarmReqO_anyC, pbEncC_pbAlarmReqC]
  dsimp only [pbAlarmReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AlarmReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AlarmRequest) : IProp GF) ⊢ alarmReqAny l
    iintro H; unfold alarmReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AlarmReqC); exact alarmReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : AlarmReqC); exact alarmReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AlarmReqC)
    show alarmReqOwnC (GF := GF) l c ⊢ ⌜(pbAlarmReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := alarmReqOwnC_uf l c $$ H
    ipureintro; exact (pbAlarmReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AlarmReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold alarmReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AlarmReqC) hsz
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
  · intro l (c : AlarmReqC) b bs _ _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold alarmReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold alarmReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX2, hX3, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, X2, X3, us, S⟩
    simp only at hX1 hX2 hX3 Hsc
    subst hX1 hX2 hX3 Hsc
    iStructNamed Hl
    ihave Hf : alarmReqFields (GF := GF) l (DFrac.own 1) c $$ [Action MemberID Alarm]
    · unfold alarmReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbAlarmReqC]
    iframe Hb' Hcap' Hkp
    iunfold alarmReqFields at Hf
    icases Hf with ⟨Action, MemberID, Alarm⟩
    unfold alarmReqOwnAt alarmReqOwnV
    iexists (etcdserverpb.AlarmRequest.mk st c.action c.memberID c.alarm us
      (cacheStore (alarmReqSize c)))
    isplitl [state Action MemberID Alarm HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AlarmReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AlarmReqC)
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
    have hrt : ∀ c₀ : AlarmReqC, (pbAlarmReqC (GF := GF)).data.ufValid c₀ → bs = alarmReqEnc c₀ →
        alarmReqDecodeC bs = some c₀ := fun c₀ hu he =>
      alarmReqDecodeC_of_enc bs hbl c₀ ((pbAlarmReqC_ufValid c₀).1 hu) he
    cases hc : alarmReqDecodeC bs with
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
        · simp only [pbAlarmReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show alarmReqDecodeC bs = some c
          exact hc
        · have := alarmReqDecodeC_size hc
          show alarmReqSize c ≤ 2 * bs.length
          omega
        · exact (pbAlarmReqC_ufValid c).2 (alarmReqDecodeC_uf hc)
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
/-- **`etcdserverpb.AlarmRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
every content marshals. -/
theorem pbAlarmReqC_exactOk
    (wp_Size : AlarmRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AlarmRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AlarmRequest.PbModelAppend.spec (GF := GF) (hG := hG)) :
    PbExactOk (pbAlarmReqC (GF := GF)) pbAlarmReqO
      (fun c => (pbAlarmReqC (GF := GF)).data.marshals ((pbAlarmReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAlarmReqC_ty, pbAlarmReqC_roC, pbAlarmReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AlarmReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AlarmReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold alarmReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold alarmReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AlarmReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold alarmReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold alarmReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', -⟩
    iapply HΦ
    iintro -
    rw [pbEncC_pbAlarmReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AlarmReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold alarmReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold alarmReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold alarmReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX2, hX3, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, X2, X3, us, S⟩
    simp only at hX1 hX2 hX3 Hsc
    subst hX1 hX2 hX3 Hsc
    iStructNamed Hl
    ihave Hf : alarmReqFields (GF := GF) l (DFrac.own 1) c $$ [Action MemberID Alarm]
    · unfold alarmReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', -⟩
    iapply HΦ
    isplitr [Hb' Hcap']
    · iunfold alarmReqFields at Hf
      icases Hf with ⟨Action, MemberID, Alarm⟩
      unfold alarmReqOwnC alarmReqOwnAt alarmReqOwnV
      iexists _
      iexists (etcdserverpb.AlarmRequest.mk st c.action c.memberID c.alarm us
        _)
      isplitl [state Action MemberID Alarm HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
      ipureintro; rfl
    iintro -
    rw [pbEncC_pbAlarmReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

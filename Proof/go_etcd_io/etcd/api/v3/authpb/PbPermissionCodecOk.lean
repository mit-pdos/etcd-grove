/-
**`PbCodecOk` and `PbOwnedOk` at `authpb.Permission`** (#37 S4.3 batch H, 2026-12-04, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbPermC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbPermO`, each from the methods' proved specs
(`Permission__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`permFresh` (`pbMsg`'s flag set to the size); the round trip `permDecodeC_enc`, the decoded size
bound `permDecodeC_size` (`PbPermissionWire.lean`). Closed over the methods' proofs in
`PbPermissionCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbPermC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelReset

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
theorem permDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : PermC)
    (hu : ufWire permSchema c₀.uf) (he : bs = permEnc c₀) : permDecodeC bs = some c₀ := by
  subst he
  have hl := permEnc_length c₀
  have h2 := permSize_key_le c₀
  have h3 := permSize_rangeEnd_le c₀
  exact permDecodeC_enc c₀ hu (by omega) (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`authpb.Permission`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbPermC_codecOk
    (wp_Size : Permission.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : Permission.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : Permission.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : Permission.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : Permission.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : Permission.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbPermC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbPermC_ty, pbPermC_roC, pbPermC_blank, pbPermC_size]
  refine ⟨by go_type_set, by go_type_set, permFresh,
    ⟨fun l c => permFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : PermC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : PermC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold permRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold permCells at Hc
    icases Hc with ⟨%s2, %s3, #Hf, #HB2, #HB3⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard s2 s3 us c b bs true Hl)
      $$ [$Hf $HB2 $HB3 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : PermC)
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
  · intro l (c : PermC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : PermC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : permAny (GF := GF) l $$ [Hl]
    · unfold permAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : PermC, (pbPermC (GF := GF)).data.ufValid c₀ → bs = permEnc c₀ →
        permDecodeC bs = some c₀ := fun c₀ hu he =>
      permDecodeC_of_enc bs hbl c₀ ((pbPermC_ufValid c₀).1 hu) he
    cases hc : permDecodeC bs with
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
      · simp only [pbPermC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show permDecodeC bs = some c
        exact hc
      · have := permDecodeC_size hc
        show permSize c ≤ 2 * bs.length
        omega
      · exact (pbPermC_ufValid c).2 (permDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : PermC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire permSchema c.uf⌝ $$ [Hro]
    · iunfold permRoC at Hro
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
    · simp only [pbPermC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbPermC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbPermO_ownC : (pbPermO (GF := GF)).ownC = permOwnC := rfl
@[simp] theorem pbPermO_ownCFresh (l : Loc) (c : PermC) :
    (pbPermO (GF := GF)).ownCFresh l c = permOwnAt l c (cacheStore (permSize c)) := rfl
@[simp] theorem pbPermO_anyC : (pbPermO (GF := GF)).anyC = permAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`authpb.Permission`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbPermC_ownedOk
    (wp_SizeOwned : Permission.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : Permission.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : Permission.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : Permission.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : Permission.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : Permission.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbPermC (GF := GF)) pbPermO := by
  unfold PbOwnedOk
  simp only [pbPermC_ty, pbPermC_blank, pbPermC_size, pbPermC_decC, pbPermO_ownC,
    pbPermO_ownCFresh, pbPermO_anyC, pbEncC_pbPermC]
  dsimp only [pbPermO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : PermC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val authpb.Permission) : IProp GF) ⊢ permAny l
    iintro H; unfold permAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : PermC); exact permOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : PermC); exact permOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : PermC)
    show permOwnC (GF := GF) l c ⊢ ⌜(pbPermC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := permOwnC_uf l c $$ H
    ipureintro; exact (pbPermC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : PermC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold permOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : PermC) hsz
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
  · intro l (c : PermC) b bs _ _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold permOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold permOwnV at Hv
    icases Hv with ⟨⟨%d2, HB2⟩, ⟨%d3, HB3⟩, ⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, s2, s3, us, S⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : permFields (GF := GF) l (DFrac.own 1) s2 s3 c $$ [PermType Key RangeEnd]
    · unfold permFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d2 d3 du s2 s3 us c b bs true Hl0)
      $$ [$Hf $HB2 $HB3 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HB2, HB3, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbPermC]
    iframe Hb' Hcap' Hkp
    iunfold permFields at Hf
    icases Hf with ⟨PermType, Key, RangeEnd⟩
    unfold permOwnAt permOwnV
    iexists (authpb.Permission.mk st c.permType s2 s3 us
      (cacheStore (permSize c)))
    isplitl [state PermType Key RangeEnd HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HB2]
      · iexists d2; iexact HB2
      isplitl [HB3]
      · iexists d3; iexact HB3
      isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : PermC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : PermC)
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
    have hrt : ∀ c₀ : PermC, (pbPermC (GF := GF)).data.ufValid c₀ → bs = permEnc c₀ →
        permDecodeC bs = some c₀ := fun c₀ hu he =>
      permDecodeC_of_enc bs hbl c₀ ((pbPermC_ufValid c₀).1 hu) he
    cases hc : permDecodeC bs with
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
        · simp only [pbPermC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show permDecodeC bs = some c
          exact hc
        · have := permDecodeC_size hc
          show permSize c ≤ 2 * bs.length
          omega
        · exact (pbPermC_ufValid c).2 (permDecodeC_uf hc)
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

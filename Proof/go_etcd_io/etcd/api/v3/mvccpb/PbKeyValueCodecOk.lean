/-
**`PbCodecOk` and `PbOwnedOk` at `mvccpb.KeyValue`** (2026-12-28; as `authpb.Permission`'s,
`authpb/PbPermissionCodecOk.lean`): the contract of a message type's generated methods (`PbCodecOk.lean`) at `pbKvC`,
and the owned predicates' laws and contracts (`PbOwned.lean`) at `pbKvO` and, for the marshal, at `pbKvOAt q` (the
caller's own slices), each from the methods' proved specs (`KeyValue__PbModel*.lean`). Closed over the methods'
proofs in `PbKeyValueCodecOkLinked.lean`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelReset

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
theorem kvDecodeInto_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : KvC)
    (hu : ufWire kvSchema c₀.uf) (he : bs = kvEnc c₀) : kvDecodeInto kvEmpty bs = some c₀ := by
  subst he
  have hl := kvEnc_length c₀
  have h2 := kvSize_key_le c₀
  have h3 := kvSize_value_le c₀
  exact kvDecodeInto_enc c₀ hu (by omega) (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`mvccpb.KeyValue`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbKvC_codecOk
    (wp_Size : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : mvccpb.KeyValue.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : mvccpb.KeyValue.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : mvccpb.KeyValue.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : mvccpb.KeyValue.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbKvC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbKvC_ty, pbKvC_roC, pbKvC_blank, pbKvC_size]
  refine ⟨by go_type_set, by go_type_set, kvFresh,
    ⟨fun l c => kvFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : KvC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : KvC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold kvRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold kvCells at Hc
    icases Hc with ⟨%ks, %vs, #Hf, #HB2, #HB3⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard ks vs us c b bs true Hl)
      $$ [$Hf $HB2 $HB3 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : KvC)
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
  · intro l (c : KvC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : KvC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : kvAny (GF := GF) l $$ [Hl]
    · unfold kvAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : KvC, (pbKvC (GF := GF)).data.ufValid c₀ → bs = kvEnc c₀ →
        kvDecodeInto kvEmpty bs = some c₀ := fun c₀ hu he =>
      kvDecodeInto_of_enc bs hbl c₀ ((pbKvC_ufValid c₀).1 hu) he
    cases hc : kvDecodeInto kvEmpty bs with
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
      · simp only [pbKvC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show kvDecodeInto kvEmpty bs = some c
        exact hc
      · have := kvDecodeInto_size bs.length bs kvEmpty c (Nat.le_refl _) hc
        have h0 : kvSize kvEmpty = 0 := rfl
        show kvSize c ≤ 2 * bs.length
        omega
      · exact (pbKvC_ufValid c).2 (kvDecodeInto_uf ufWire.nil hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : KvC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire kvSchema c.uf⌝ $$ [Hro]
    · iunfold kvRoC at Hro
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
    · simp only [pbKvC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbKvC_ufValid c).2 Hu, fun _ => rfl⟩

/-- **An owned `KeyValue` at fixed slices meets the marshal's part of `PbOwned`'s contracts.** -/
theorem pbKvC_ownedMarshalOkAt
    (wp_SizeOwned : mvccpb.KeyValue.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : mvccpb.KeyValue.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : mvccpb.KeyValue.PbModelIsNil.spec (GF := GF) (hG := hG)) (q : KvOwnSl) :
    PbOwnedMarshalOk (pbKvC (GF := GF)) (pbKvOAt q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l (c : KvC)
    show iprop(∃ sc, kvOwnAt (GF := GF) l q c sc) ⊢ ⌜(pbKvC (GF := GF)).data.ufValid c⌝
    iintro ⟨%sc, H⟩
    ihave %Hu := kvOwnAt_uf l q c sc $$ H
    ipureintro; exact (pbKvC_ufValid c).2 Hu
  -- PbModelSize(false)
  · intro l (c : KvC) hsz
    simp only [pbKvC_ty, pbKvC_size] at hsz ⊢
    dsimp only [pbKvOAt]
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l q c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelAppend(b, true): the struct split into its fields
  · intro l (c : KvC) b bs _ _
    simp only [pbKvC_ty, pbEncC_pbKvC]
    dsimp only [pbKvOAt]
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    rcases q with ⟨st, ks, vs, us, dk, dv, du⟩
    iunfold kvOwnAt at Hown
    icases Hown with ⟨Hl, HB1, HB5, HUs, %Huf⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    simp only
    iStructNamed Hl
    ihave Hf : kvFields (GF := GF) l (DFrac.own 1) ks vs c $$
      [Key CreateRevision ModRevision Version Value Lease]
    · unfold kvFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) dk dv du ks vs us c b bs true Hl0)
      $$ [$Hf $HB1 $HB5 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HB1, HB5, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    iframe Hb' Hcap' Hkp
    iunfold kvFields at Hf
    icases Hf with ⟨Key, CreateRevision, ModRevision, Version, Value, Lease⟩
    unfold kvOwnAt
    simp only
    isplitl [state Key CreateRevision ModRevision Version Value Lease HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iframe HB1 HB5 HUs
    ipureintro; exact Huf
  -- PbModelIsInit()
  · intro l (c : KvC)
    simp only [pbKvC_ty]
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : KvC)
    simp only [pbKvC_ty]
    wp_start_folded as Hown
    wp_apply (wp_IsNil l)
    iapply HΦ
    iframe Hown
    ipureintro; intro h; simpa using h

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`mvccpb.KeyValue`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbKvC_ownedOk
    (wp_SizeOwned : mvccpb.KeyValue.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : mvccpb.KeyValue.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : mvccpb.KeyValue.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : mvccpb.KeyValue.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : mvccpb.KeyValue.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbKvC (GF := GF)) pbKvO := by
  have hM := fun q => pbKvC_ownedMarshalOkAt wp_SizeOwned wp_Append wp_IsInit wp_IsNil q
  unfold PbOwnedOk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : KvC) E; exact pbOwned_dec_of_ent (kvDecC_own l c) E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val mvccpb.KeyValue) : IProp GF) ⊢ kvAny l
    iintro H; unfold kvAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : KvC)
    show iprop(∃ q sc, kvOwnAt (GF := GF) l q c sc) ⊢ kvAny l
    iintro ⟨%q, %sc, H⟩; iapply kvOwnAt_any l q c sc; iexact H
  -- ownCFresh ⊢ ownC
  · intro l (c : KvC)
    show iprop(∃ q, kvOwnAt (GF := GF) l q c (cacheStore (kvSize c))) ⊢ ∃ q sc, kvOwnAt l q c sc
    iintro ⟨%q, H⟩; iexists q, _; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : KvC)
    show iprop(∃ q sc, kvOwnAt (GF := GF) l q c sc) ⊢ ⌜(pbKvC (GF := GF)).data.ufValid c⌝
    iintro ⟨%q, %sc, H⟩
    ihave %Hu := kvOwnAt_uf l q c sc $$ H
    ipureintro; exact (pbKvC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : KvC) hsz
    dsimp only [pbKvO]
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    icases Hown with ⟨%q, Hown⟩
    have hs := (hM q).size l c hsz
    dsimp only [pbKvOAt] at hs
    wp_apply hs $$ [$Hat Hown] as %n ⟨%Hn, Hown⟩
    · iexact Hown
    iapply HΦ
    isplitr
    · ipureintro; exact Hn
    iexists q; iexact Hown
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : KvC) hsz
    dsimp only [pbKvO]
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    icases Hown with ⟨%q, Hown⟩
    simp only [pbKvC_ty, pbKvC_size] at hsz ⊢
    wp_apply (wp_SizeOwned l q c _ true (fun _ => rfl)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    iexists q; iexact Hown
  -- PbModelAppend(b, true) on a fresh owned message
  · intro l (c : KvC) b bs hm hb
    dsimp only [pbKvO]
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    icases Hown with ⟨%q, Hown⟩
    have hs := (hM q).append l c b bs hm hb
    dsimp only [pbKvOAt] at hs
    wp_apply hs $$ [Hown $Hb $Hcap] as %b' ⟨Hown, Hb', Hcap', Hkp⟩
    · iexact Hown
    iapply HΦ
    iframe Hb' Hcap' Hkp
    iexists q; iexact Hown
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : KvC)
    simp only [pbKvC_ty]
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : KvC)
    simp only [pbKvC_ty]
    wp_start_folded as Hown
    wp_apply (wp_IsNil l)
    iapply HΦ
    iframe Hown
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b) into an owned message in any state
  · intro b bs dq l
    simp only [pbKvC_ty]
    dsimp only [pbKvO]
    wp_start_folded as ⟨Hany, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : KvC, (pbKvC (GF := GF)).data.ufValid c₀ → bs = kvEnc c₀ →
        kvDecodeInto kvEmpty bs = some c₀ := fun c₀ hu he =>
      kvDecodeInto_of_enc bs hbl c₀ ((pbKvC_ufValid c₀).1 hu) he
    cases hc : kvDecodeInto kvEmpty bs with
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
        · simp only [pbKvC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show kvDecodeInto kvEmpty bs = some c
          exact hc
        · have := kvDecodeInto_size bs.length bs kvEmpty c (Nat.le_refl _) hc
          have h0 : kvSize kvEmpty = 0 := rfl
          show kvSize c ≤ 2 * bs.length
          omega
        · exact (pbKvC_ufValid c).2 (kvDecodeInto_uf ufWire.nil hc)
        · intro c₀ _ hu he
          rw [hrt c₀ hu he] at hc
          cases hc; rfl
      · iintro %h; exact absurd Herr h
  -- PbModelReset() of an owned message in any state
  · intro l
    simp only [pbKvC_ty, pbKvC_blank]
    dsimp only [pbKvO]
    wp_start_folded as Hany
    wp_apply (wp_Reset l) $$ [$Hany]
    iapply HΦ
    try iframe

end proof

end EtcdGrove
end Perennial

/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseGrantRequest`** (#37 S4.3, 2026-12-03, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbLeaseGrantReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbLeaseGrantReqO`, each from the methods' proved specs
(`LeaseGrantRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`leaseGrantReqFresh` (`pbMsg`'s flag set to the size); the round trip `leaseGrantReqDecodeC_enc`, the decoded size
bound `leaseGrantReqDecodeC_size` (`PbLeaseGrantRequestWire.lean`). Closed over the methods' proofs in
`PbLeaseGrantRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbLeaseGrantReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelReset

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
theorem leaseGrantReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : LeaseGrantReqC)
    (hu : ufWire leaseGrantReqSchema c₀.uf) (he : bs = leaseGrantReqEnc c₀) : leaseGrantReqDecodeC bs = some c₀ := by
  subst he
  have hl := leaseGrantReqEnc_length c₀
  exact leaseGrantReqDecodeC_enc c₀ hu

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.LeaseGrantRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbLeaseGrantReqC_codecOk
    (wp_Size : LeaseGrantRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : LeaseGrantRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : LeaseGrantRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : LeaseGrantRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeaseGrantRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : LeaseGrantRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbLeaseGrantReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbLeaseGrantReqC_ty, pbLeaseGrantReqC_roC, pbLeaseGrantReqC_blank, pbLeaseGrantReqC_size]
  refine ⟨by go_type_set, by go_type_set, leaseGrantReqFresh,
    ⟨fun l c => leaseGrantReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : LeaseGrantReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : LeaseGrantReqC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold leaseGrantReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold leaseGrantReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : LeaseGrantReqC)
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
  · intro l (c : LeaseGrantReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : LeaseGrantReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : leaseGrantReqAny (GF := GF) l $$ [Hl]
    · unfold leaseGrantReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : LeaseGrantReqC, (pbLeaseGrantReqC (GF := GF)).data.ufValid c₀ → bs = leaseGrantReqEnc c₀ →
        leaseGrantReqDecodeC bs = some c₀ := fun c₀ hu he =>
      leaseGrantReqDecodeC_of_enc bs hbl c₀ ((pbLeaseGrantReqC_ufValid c₀).1 hu) he
    cases hc : leaseGrantReqDecodeC bs with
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
      · simp only [pbLeaseGrantReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show leaseGrantReqDecodeC bs = some c
        exact hc
      · have := leaseGrantReqDecodeC_size hc
        show leaseGrantReqSize c ≤ 2 * bs.length
        omega
      · exact (pbLeaseGrantReqC_ufValid c).2 (leaseGrantReqDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : LeaseGrantReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire leaseGrantReqSchema c.uf⌝ $$ [Hro]
    · iunfold leaseGrantReqRoC at Hro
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
    · simp only [pbLeaseGrantReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbLeaseGrantReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbLeaseGrantReqO_ownC : (pbLeaseGrantReqO (GF := GF)).ownC = leaseGrantReqOwnC := rfl
@[simp] theorem pbLeaseGrantReqO_ownCFresh (l : Loc) (c : LeaseGrantReqC) :
    (pbLeaseGrantReqO (GF := GF)).ownCFresh l c = leaseGrantReqOwnAt l c (cacheStore (leaseGrantReqSize c)) := rfl
@[simp] theorem pbLeaseGrantReqO_anyC : (pbLeaseGrantReqO (GF := GF)).anyC = leaseGrantReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.LeaseGrantRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbLeaseGrantReqC_ownedOk
    (wp_SizeOwned : LeaseGrantRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : LeaseGrantRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : LeaseGrantRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : LeaseGrantRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeaseGrantRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : LeaseGrantRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbLeaseGrantReqC (GF := GF)) pbLeaseGrantReqO := by
  unfold PbOwnedOk
  simp only [pbLeaseGrantReqC_ty, pbLeaseGrantReqC_blank, pbLeaseGrantReqC_size, pbLeaseGrantReqC_decC, pbLeaseGrantReqO_ownC,
    pbLeaseGrantReqO_ownCFresh, pbLeaseGrantReqO_anyC, pbEncC_pbLeaseGrantReqC]
  dsimp only [pbLeaseGrantReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : LeaseGrantReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.LeaseGrantRequest) : IProp GF) ⊢ leaseGrantReqAny l
    iintro H; unfold leaseGrantReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : LeaseGrantReqC); exact leaseGrantReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : LeaseGrantReqC); exact leaseGrantReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : LeaseGrantReqC)
    show leaseGrantReqOwnC (GF := GF) l c ⊢ ⌜(pbLeaseGrantReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := leaseGrantReqOwnC_uf l c $$ H
    ipureintro; exact (pbLeaseGrantReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : LeaseGrantReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseGrantReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : LeaseGrantReqC) hsz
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
  · intro l (c : LeaseGrantReqC) b bs _ _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold leaseGrantReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold leaseGrantReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX2, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, X2, us, S⟩
    simp only at hX1 hX2 Hsc
    subst hX1 hX2 Hsc
    iStructNamed Hl
    ihave Hf : leaseGrantReqFields (GF := GF) l (DFrac.own 1) c $$ [TTL ID]
    · unfold leaseGrantReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbLeaseGrantReqC]
    iframe Hb' Hcap' Hkp
    iunfold leaseGrantReqFields at Hf
    icases Hf with ⟨TTL, ID⟩
    unfold leaseGrantReqOwnAt leaseGrantReqOwnV
    iexists (etcdserverpb.LeaseGrantRequest.mk st c.ttl c.id us
      (cacheStore (leaseGrantReqSize c)))
    isplitl [state TTL ID HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : LeaseGrantReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : LeaseGrantReqC)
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
    have hrt : ∀ c₀ : LeaseGrantReqC, (pbLeaseGrantReqC (GF := GF)).data.ufValid c₀ → bs = leaseGrantReqEnc c₀ →
        leaseGrantReqDecodeC bs = some c₀ := fun c₀ hu he =>
      leaseGrantReqDecodeC_of_enc bs hbl c₀ ((pbLeaseGrantReqC_ufValid c₀).1 hu) he
    cases hc : leaseGrantReqDecodeC bs with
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
        · simp only [pbLeaseGrantReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show leaseGrantReqDecodeC bs = some c
          exact hc
        · have := leaseGrantReqDecodeC_size hc
          show leaseGrantReqSize c ≤ 2 * bs.length
          omega
        · exact (pbLeaseGrantReqC_ufValid c).2 (leaseGrantReqDecodeC_uf hc)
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
/-- **`etcdserverpb.LeaseGrantRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
every content marshals. -/
theorem pbLeaseGrantReqC_exactOk
    (wp_Size : LeaseGrantRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : LeaseGrantRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : LeaseGrantRequest.PbModelAppend.spec (GF := GF) (hG := hG)) :
    PbExactOk (pbLeaseGrantReqC (GF := GF)) pbLeaseGrantReqO
      (fun c => (pbLeaseGrantReqC (GF := GF)).data.marshals ((pbLeaseGrantReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbLeaseGrantReqC_ty, pbLeaseGrantReqC_roC, pbLeaseGrantReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : LeaseGrantReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : LeaseGrantReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseGrantReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold leaseGrantReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : LeaseGrantReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold leaseGrantReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold leaseGrantReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', -⟩
    iapply HΦ
    iintro -
    rw [pbEncC_pbLeaseGrantReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : LeaseGrantReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold leaseGrantReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold leaseGrantReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold leaseGrantReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX2, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, X2, us, S⟩
    simp only at hX1 hX2 Hsc
    subst hX1 hX2 Hsc
    iStructNamed Hl
    ihave Hf : leaseGrantReqFields (GF := GF) l (DFrac.own 1) c $$ [TTL ID]
    · unfold leaseGrantReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', -⟩
    iapply HΦ
    isplitr [Hb' Hcap']
    · iunfold leaseGrantReqFields at Hf
      icases Hf with ⟨TTL, ID⟩
      unfold leaseGrantReqOwnC leaseGrantReqOwnAt leaseGrantReqOwnV
      iexists _
      iexists (etcdserverpb.LeaseGrantRequest.mk st c.ttl c.id us
        _)
      isplitl [state TTL ID HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, Huf⟩
      ipureintro; rfl
    iintro -
    rw [pbEncC_pbLeaseGrantReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

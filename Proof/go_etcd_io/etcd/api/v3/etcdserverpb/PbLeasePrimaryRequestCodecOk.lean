/-
(Lease timing S5, 2026-12-06, #90: written from `MemberRemoveRequest`'s file by renaming: the fork's new `LeasePrimaryRequest` has the same Go code, one `uint64` field numbered 1.)
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeasePrimaryRequest`** (#37 S4.3 batch H, 2026-12-04, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbLeasePrimaryReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbLeasePrimaryReqO`, each from the methods' proved specs
(`LeasePrimaryRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`leasePrimaryReqFresh` (`pbMsg`'s flag set to the size); the round trip `leasePrimaryReqDecodeC_enc`, the decoded size
bound `leasePrimaryReqDecodeC_size` (`PbLeasePrimaryRequestWire.lean`). Closed over the methods' proofs in
`PbLeasePrimaryRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbLeasePrimaryReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelReset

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
theorem leasePrimaryReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : LeasePrimaryReqC)
    (hu : ufWire leasePrimaryReqSchema c₀.uf) (he : bs = leasePrimaryReqEnc c₀) : leasePrimaryReqDecodeC bs = some c₀ := by
  subst he
  have hl := leasePrimaryReqEnc_length c₀
  exact leasePrimaryReqDecodeC_enc c₀ hu

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.LeasePrimaryRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbLeasePrimaryReqC_codecOk
    (wp_Size : LeasePrimaryRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : LeasePrimaryRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : LeasePrimaryRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : LeasePrimaryRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeasePrimaryRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : LeasePrimaryRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbLeasePrimaryReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbLeasePrimaryReqC_ty, pbLeasePrimaryReqC_roC, pbLeasePrimaryReqC_blank, pbLeasePrimaryReqC_size]
  refine ⟨by go_type_set, by go_type_set, leasePrimaryReqFresh,
    ⟨fun l c => leasePrimaryReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : LeasePrimaryReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : LeasePrimaryReqC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold leasePrimaryReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold leasePrimaryReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : LeasePrimaryReqC)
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
  · intro l (c : LeasePrimaryReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : LeasePrimaryReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : leasePrimaryReqAny (GF := GF) l $$ [Hl]
    · unfold leasePrimaryReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : LeasePrimaryReqC, (pbLeasePrimaryReqC (GF := GF)).data.ufValid c₀ → bs = leasePrimaryReqEnc c₀ →
        leasePrimaryReqDecodeC bs = some c₀ := fun c₀ hu he =>
      leasePrimaryReqDecodeC_of_enc bs hbl c₀ ((pbLeasePrimaryReqC_ufValid c₀).1 hu) he
    cases hc : leasePrimaryReqDecodeC bs with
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
      · simp only [pbLeasePrimaryReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show leasePrimaryReqDecodeC bs = some c
        exact hc
      · have := leasePrimaryReqDecodeC_size hc
        show leasePrimaryReqSize c ≤ 2 * bs.length
        omega
      · exact (pbLeasePrimaryReqC_ufValid c).2 (leasePrimaryReqDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : LeasePrimaryReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire leasePrimaryReqSchema c.uf⌝ $$ [Hro]
    · iunfold leasePrimaryReqRoC at Hro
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
    · simp only [pbLeasePrimaryReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbLeasePrimaryReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbLeasePrimaryReqO_ownC : (pbLeasePrimaryReqO (GF := GF)).ownC = leasePrimaryReqOwnC := rfl
@[simp] theorem pbLeasePrimaryReqO_ownCFresh (l : Loc) (c : LeasePrimaryReqC) :
    (pbLeasePrimaryReqO (GF := GF)).ownCFresh l c = leasePrimaryReqOwnAt l c (cacheStore (leasePrimaryReqSize c)) := rfl
@[simp] theorem pbLeasePrimaryReqO_anyC : (pbLeasePrimaryReqO (GF := GF)).anyC = leasePrimaryReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.LeasePrimaryRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbLeasePrimaryReqC_ownedOk
    (wp_SizeOwned : LeasePrimaryRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : LeasePrimaryRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : LeasePrimaryRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : LeasePrimaryRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeasePrimaryRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : LeasePrimaryRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbLeasePrimaryReqC (GF := GF)) pbLeasePrimaryReqO := by
  unfold PbOwnedOk
  simp only [pbLeasePrimaryReqC_ty, pbLeasePrimaryReqC_blank, pbLeasePrimaryReqC_size, pbLeasePrimaryReqC_decC, pbLeasePrimaryReqO_ownC,
    pbLeasePrimaryReqO_ownCFresh, pbLeasePrimaryReqO_anyC, pbEncC_pbLeasePrimaryReqC]
  dsimp only [pbLeasePrimaryReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : LeasePrimaryReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.LeasePrimaryRequest) : IProp GF) ⊢ leasePrimaryReqAny l
    iintro H; unfold leasePrimaryReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : LeasePrimaryReqC); exact leasePrimaryReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : LeasePrimaryReqC); exact leasePrimaryReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : LeasePrimaryReqC)
    show leasePrimaryReqOwnC (GF := GF) l c ⊢ ⌜(pbLeasePrimaryReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := leasePrimaryReqOwnC_uf l c $$ H
    ipureintro; exact (pbLeasePrimaryReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : LeasePrimaryReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leasePrimaryReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : LeasePrimaryReqC) hsz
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
  · intro l (c : LeasePrimaryReqC) b bs _ _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold leasePrimaryReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold leasePrimaryReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, us, S⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : leasePrimaryReqFields (GF := GF) l (DFrac.own 1) c $$ [MemberId]
    · unfold leasePrimaryReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbLeasePrimaryReqC]
    iframe Hb' Hcap' Hkp
    iunfold leasePrimaryReqFields at Hf
    icases Hf with ID
    unfold leasePrimaryReqOwnAt leasePrimaryReqOwnV
    iexists (etcdserverpb.LeasePrimaryRequest.mk st c.id us
      (cacheStore (leasePrimaryReqSize c)))
    isplitl [state ID HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : LeasePrimaryReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : LeasePrimaryReqC)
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
    have hrt : ∀ c₀ : LeasePrimaryReqC, (pbLeasePrimaryReqC (GF := GF)).data.ufValid c₀ → bs = leasePrimaryReqEnc c₀ →
        leasePrimaryReqDecodeC bs = some c₀ := fun c₀ hu he =>
      leasePrimaryReqDecodeC_of_enc bs hbl c₀ ((pbLeasePrimaryReqC_ufValid c₀).1 hu) he
    cases hc : leasePrimaryReqDecodeC bs with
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
        · simp only [pbLeasePrimaryReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show leasePrimaryReqDecodeC bs = some c
          exact hc
        · have := leasePrimaryReqDecodeC_size hc
          show leasePrimaryReqSize c ≤ 2 * bs.length
          omega
        · exact (pbLeasePrimaryReqC_ufValid c).2 (leasePrimaryReqDecodeC_uf hc)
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

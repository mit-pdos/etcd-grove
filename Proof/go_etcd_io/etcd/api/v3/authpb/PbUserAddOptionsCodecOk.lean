/-
**`PbCodecOk` and `PbOwnedOk` at `authpb.UserAddOptions`** (#37 S4.3 batch F, 2026-12-03, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbUserAddOptsC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbUserAddOptsO`, each from the methods' proved specs
(`UserAddOptions__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`userAddOptsFresh` (`pbMsg`'s flag set to the size); the round trip `userAddOptsDecodeC_enc`, the decoded size
bound `userAddOptsDecodeC_size` (`PbUserAddOptionsWire.lean`). Closed over the methods' proofs in
`PbUserAddOptionsCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbUserAddOptsC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelReset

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
theorem userAddOptsDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : UserAddOptsC)
    (hu : ufWire userAddOptsSchema c₀.uf) (he : bs = userAddOptsEnc c₀) : userAddOptsDecodeC bs = some c₀ := by
  subst he
  have hl := userAddOptsEnc_length c₀
  exact userAddOptsDecodeC_enc c₀ hu

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`authpb.UserAddOptions`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbUserAddOptsC_codecOk
    (wp_Size : UserAddOptions.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : UserAddOptions.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : UserAddOptions.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : UserAddOptions.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : UserAddOptions.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : UserAddOptions.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbUserAddOptsC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbUserAddOptsC_ty, pbUserAddOptsC_roC, pbUserAddOptsC_blank, pbUserAddOptsC_size]
  refine ⟨by go_type_set, by go_type_set, userAddOptsFresh,
    ⟨fun l c => userAddOptsFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : UserAddOptsC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : UserAddOptsC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold userAddOptsRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold userAddOptsCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : UserAddOptsC)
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
  · intro l (c : UserAddOptsC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : UserAddOptsC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : userAddOptsAny (GF := GF) l $$ [Hl]
    · unfold userAddOptsAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : UserAddOptsC, (pbUserAddOptsC (GF := GF)).data.ufValid c₀ → bs = userAddOptsEnc c₀ →
        userAddOptsDecodeC bs = some c₀ := fun c₀ hu he =>
      userAddOptsDecodeC_of_enc bs hbl c₀ ((pbUserAddOptsC_ufValid c₀).1 hu) he
    cases hc : userAddOptsDecodeC bs with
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
      · simp only [pbUserAddOptsC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show userAddOptsDecodeC bs = some c
        exact hc
      · have := userAddOptsDecodeC_size hc
        show userAddOptsSize c ≤ 2 * bs.length
        omega
      · exact (pbUserAddOptsC_ufValid c).2 (userAddOptsDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : UserAddOptsC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire userAddOptsSchema c.uf⌝ $$ [Hro]
    · iunfold userAddOptsRoC at Hro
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
    · simp only [pbUserAddOptsC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbUserAddOptsC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbUserAddOptsO_ownC : (pbUserAddOptsO (GF := GF)).ownC = userAddOptsOwnC := rfl
@[simp] theorem pbUserAddOptsO_ownCFresh (l : Loc) (c : UserAddOptsC) :
    (pbUserAddOptsO (GF := GF)).ownCFresh l c = userAddOptsOwnAt l c (cacheStore (userAddOptsSize c)) := rfl
@[simp] theorem pbUserAddOptsO_anyC : (pbUserAddOptsO (GF := GF)).anyC = userAddOptsAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`authpb.UserAddOptions`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbUserAddOptsC_ownedOk
    (wp_SizeOwned : UserAddOptions.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : UserAddOptions.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : UserAddOptions.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : UserAddOptions.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : UserAddOptions.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : UserAddOptions.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbUserAddOptsC (GF := GF)) pbUserAddOptsO := by
  unfold PbOwnedOk
  simp only [pbUserAddOptsC_ty, pbUserAddOptsC_blank, pbUserAddOptsC_size, pbUserAddOptsC_decC, pbUserAddOptsO_ownC,
    pbUserAddOptsO_ownCFresh, pbUserAddOptsO_anyC, pbEncC_pbUserAddOptsC]
  dsimp only [pbUserAddOptsO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : UserAddOptsC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val authpb.UserAddOptions) : IProp GF) ⊢ userAddOptsAny l
    iintro H; unfold userAddOptsAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : UserAddOptsC); exact userAddOptsOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : UserAddOptsC); exact userAddOptsOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : UserAddOptsC)
    show userAddOptsOwnC (GF := GF) l c ⊢ ⌜(pbUserAddOptsC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := userAddOptsOwnC_uf l c $$ H
    ipureintro; exact (pbUserAddOptsC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : UserAddOptsC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold userAddOptsOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : UserAddOptsC) hsz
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
  · intro l (c : UserAddOptsC) b bs _ _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold userAddOptsOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold userAddOptsOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, us, S⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : userAddOptsFields (GF := GF) l (DFrac.own 1) c $$ [NoPassword]
    · unfold userAddOptsFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbUserAddOptsC]
    iframe Hb' Hcap' Hkp
    iunfold userAddOptsFields at Hf
    icases Hf with NoPassword
    unfold userAddOptsOwnAt userAddOptsOwnV
    iexists (authpb.UserAddOptions.mk st c.noPassword us
      (cacheStore (userAddOptsSize c)))
    isplitl [state NoPassword HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : UserAddOptsC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : UserAddOptsC)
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
    have hrt : ∀ c₀ : UserAddOptsC, (pbUserAddOptsC (GF := GF)).data.ufValid c₀ → bs = userAddOptsEnc c₀ →
        userAddOptsDecodeC bs = some c₀ := fun c₀ hu he =>
      userAddOptsDecodeC_of_enc bs hbl c₀ ((pbUserAddOptsC_ufValid c₀).1 hu) he
    cases hc : userAddOptsDecodeC bs with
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
        · simp only [pbUserAddOptsC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show userAddOptsDecodeC bs = some c
          exact hc
        · have := userAddOptsDecodeC_size hc
          show userAddOptsSize c ≤ 2 * bs.length
          omega
        · exact (pbUserAddOptsC_ufValid c).2 (userAddOptsDecodeC_uf hc)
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

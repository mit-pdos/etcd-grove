/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserChangePasswordRequest`** (#37 S4.3, 2026-12-03, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbAuthUserChangePasswordReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbAuthUserChangePasswordReqO`, each from the methods' proved specs
(`AuthUserChangePasswordRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`authUserChangePasswordReqFresh` (`pbMsg`'s flag set to the size); the round trip `authUserChangePasswordReqDecodeC_enc`, the decoded size
bound `authUserChangePasswordReqDecodeC_size` (`PbAuthUserChangePasswordRequestWire.lean`). Closed over the methods' proofs in
`PbAuthUserChangePasswordRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbAuthUserChangePasswordReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelReset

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
theorem authUserChangePasswordReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthUserChangePasswordReqC)
    (hu : ufWire authUserChangePasswordReqSchema c₀.uf) (hm : authUserChangePasswordReqStrOk c₀)
    (he : bs = authUserChangePasswordReqEnc c₀) : authUserChangePasswordReqDecodeC bs = some c₀ := by
  subst he
  have hl := authUserChangePasswordReqEnc_length c₀
  exact authUserChangePasswordReqDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.AuthUserChangePasswordRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthUserChangePasswordReqC_codecOk
    (wp_Size : AuthUserChangePasswordRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthUserChangePasswordRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthUserChangePasswordRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthUserChangePasswordRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthUserChangePasswordRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthUserChangePasswordRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthUserChangePasswordReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthUserChangePasswordReqC_ty, pbAuthUserChangePasswordReqC_roC, pbAuthUserChangePasswordReqC_blank, pbAuthUserChangePasswordReqC_size]
  refine ⟨by go_type_set, by go_type_set, authUserChangePasswordReqFresh,
    ⟨fun l c => authUserChangePasswordReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthUserChangePasswordReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : AuthUserChangePasswordReqC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold authUserChangePasswordReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authUserChangePasswordReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl hm)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthUserChangePasswordReqC)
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
  · intro l (c : AuthUserChangePasswordReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthUserChangePasswordReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authUserChangePasswordReqAny (GF := GF) l $$ [Hl]
    · unfold authUserChangePasswordReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthUserChangePasswordReqC, authUserChangePasswordReqStrOk c₀ →
        (pbAuthUserChangePasswordReqC (GF := GF)).data.ufValid c₀ → bs = authUserChangePasswordReqEnc c₀ →
        authUserChangePasswordReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authUserChangePasswordReqDecodeC_of_enc bs hbl c₀ ((pbAuthUserChangePasswordReqC_ufValid c₀).1 hu) hm he
    cases hc : authUserChangePasswordReqDecodeC bs with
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
      · simp only [pbAuthUserChangePasswordReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authUserChangePasswordReqDecodeC bs = some c
        exact hc
      · have := authUserChangePasswordReqDecodeC_size hc
        show authUserChangePasswordReqSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthUserChangePasswordReqC_ufValid c).2 (authUserChangePasswordReqDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthUserChangePasswordReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire authUserChangePasswordReqSchema c.uf⌝ $$ [Hro]
    · iunfold authUserChangePasswordReqRoC at Hro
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
    · simp only [pbAuthUserChangePasswordReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthUserChangePasswordReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthUserChangePasswordReqO_ownC : (pbAuthUserChangePasswordReqO (GF := GF)).ownC = authUserChangePasswordReqOwnC := rfl
@[simp] theorem pbAuthUserChangePasswordReqO_ownCFresh (l : Loc) (c : AuthUserChangePasswordReqC) :
    (pbAuthUserChangePasswordReqO (GF := GF)).ownCFresh l c = authUserChangePasswordReqOwnAt l c (cacheStore (authUserChangePasswordReqSize c)) := rfl
@[simp] theorem pbAuthUserChangePasswordReqO_anyC : (pbAuthUserChangePasswordReqO (GF := GF)).anyC = authUserChangePasswordReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthUserChangePasswordRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthUserChangePasswordReqC_ownedOk
    (wp_SizeOwned : AuthUserChangePasswordRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthUserChangePasswordRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthUserChangePasswordRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthUserChangePasswordRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthUserChangePasswordRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthUserChangePasswordRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthUserChangePasswordReqC (GF := GF)) pbAuthUserChangePasswordReqO := by
  unfold PbOwnedOk
  simp only [pbAuthUserChangePasswordReqC_ty, pbAuthUserChangePasswordReqC_blank, pbAuthUserChangePasswordReqC_size, pbAuthUserChangePasswordReqC_decC, pbAuthUserChangePasswordReqO_ownC,
    pbAuthUserChangePasswordReqO_ownCFresh, pbAuthUserChangePasswordReqO_anyC, pbEncC_pbAuthUserChangePasswordReqC]
  dsimp only [pbAuthUserChangePasswordReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthUserChangePasswordReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthUserChangePasswordRequest) : IProp GF) ⊢ authUserChangePasswordReqAny l
    iintro H; unfold authUserChangePasswordReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthUserChangePasswordReqC); exact authUserChangePasswordReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthUserChangePasswordReqC); exact authUserChangePasswordReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthUserChangePasswordReqC)
    show authUserChangePasswordReqOwnC (GF := GF) l c ⊢ ⌜(pbAuthUserChangePasswordReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := authUserChangePasswordReqOwnC_uf l c $$ H
    ipureintro; exact (pbAuthUserChangePasswordReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthUserChangePasswordReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserChangePasswordReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthUserChangePasswordReqC) hsz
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
  · intro l (c : AuthUserChangePasswordReqC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authUserChangePasswordReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authUserChangePasswordReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX2, hX3, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, X2, X3, us, S⟩
    simp only at hX1 hX2 hX3 Hsc
    subst hX1 hX2 hX3 Hsc
    iStructNamed Hl
    ihave Hf : authUserChangePasswordReqFields (GF := GF) l (DFrac.own 1) c $$ [Name Password HashedPassword]
    · unfold authUserChangePasswordReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0 hm)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbAuthUserChangePasswordReqC]
    iframe Hb' Hcap' Hkp
    iunfold authUserChangePasswordReqFields at Hf
    icases Hf with ⟨Name, Password, HashedPassword⟩
    unfold authUserChangePasswordReqOwnAt authUserChangePasswordReqOwnV
    iexists (etcdserverpb.AuthUserChangePasswordRequest.mk st c.name c.password c.hashedPassword us
      (cacheStore (authUserChangePasswordReqSize c)))
    isplitl [state Name Password HashedPassword HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthUserChangePasswordReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthUserChangePasswordReqC)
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
    have hrt : ∀ c₀ : AuthUserChangePasswordReqC, authUserChangePasswordReqStrOk c₀ →
        (pbAuthUserChangePasswordReqC (GF := GF)).data.ufValid c₀ → bs = authUserChangePasswordReqEnc c₀ →
        authUserChangePasswordReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authUserChangePasswordReqDecodeC_of_enc bs hbl c₀ ((pbAuthUserChangePasswordReqC_ufValid c₀).1 hu) hm he
    cases hc : authUserChangePasswordReqDecodeC bs with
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
        · simp only [pbAuthUserChangePasswordReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authUserChangePasswordReqDecodeC bs = some c
          exact hc
        · have := authUserChangePasswordReqDecodeC_size hc
          show authUserChangePasswordReqSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthUserChangePasswordReqC_ufValid c).2 (authUserChangePasswordReqDecodeC_valid hc).1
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
/-- **`etcdserverpb.AuthUserChangePasswordRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
a nil error only for a content that marshals. -/
theorem pbAuthUserChangePasswordReqC_exactOk
    (wp_Size : AuthUserChangePasswordRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthUserChangePasswordRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthUserChangePasswordRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_AppendFail : AuthUserChangePasswordRequest.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthUserChangePasswordReqC (GF := GF)) pbAuthUserChangePasswordReqO
      (fun c => (pbAuthUserChangePasswordReqC (GF := GF)).data.marshals ((pbAuthUserChangePasswordReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthUserChangePasswordReqC_ty, pbAuthUserChangePasswordReqC_roC, pbAuthUserChangePasswordReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthUserChangePasswordReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthUserChangePasswordReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authUserChangePasswordReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold authUserChangePasswordReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthUserChangePasswordReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold authUserChangePasswordReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authUserChangePasswordReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    by_cases hm : authUserChangePasswordReqStrOk c
    · wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl hm)
        $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', -⟩
      iapply HΦ
      iintro -
      rw [pbEncC_pbAuthUserChangePasswordReqC]
      isplitl [Hb']
      · iexact Hb'
      isplitl [Hcap']
      · iexact Hcap'
      ipureintro; exact (pbAuthUserChangePasswordReqC_marshals c).2 hm
    · wp_apply (wp_AppendFail l DFrac.discard DFrac.discard us c b bs true Hl)
        $$ [$Hf $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, %Herr⟩
      iapply HΦ
      iintro %He
      exact absurd (Herr He) hm
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthUserChangePasswordReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authUserChangePasswordReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold authUserChangePasswordReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authUserChangePasswordReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX2, hX3, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, X2, X3, us, S⟩
    simp only at hX1 hX2 hX3 Hsc
    subst hX1 hX2 hX3 Hsc
    iStructNamed Hl
    ihave Hf : authUserChangePasswordReqFields (GF := GF) l (DFrac.own 1) c $$ [Name Password HashedPassword]
    · unfold authUserChangePasswordReqFields; iframe
    by_cases hm : authUserChangePasswordReqStrOk c
    · wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0 hm)
        $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', -⟩
      iapply HΦ
      isplitr [Hb' Hcap']
      · iunfold authUserChangePasswordReqFields at Hf
        icases Hf with ⟨Name, Password, HashedPassword⟩
        unfold authUserChangePasswordReqOwnC authUserChangePasswordReqOwnAt authUserChangePasswordReqOwnV
        iexists _
        iexists (etcdserverpb.AuthUserChangePasswordRequest.mk st c.name c.password c.hashedPassword us
          _)
        isplitl [state Name Password HashedPassword HU sizeCache]
        · iapply typedPointsto_combine _ _ _ Hl0
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitl
        · isplitl [HUs]
          · iexists du; iexact HUs
          ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
        ipureintro; rfl
      iintro -
      rw [pbEncC_pbAuthUserChangePasswordReqC]
      isplitl [Hb']
      · iexact Hb'
      isplitl [Hcap']
      · iexact Hcap'
      ipureintro; exact (pbAuthUserChangePasswordReqC_marshals c).2 hm
    · wp_apply (wp_AppendFail l (DFrac.own 1) du us c b bs true Hl0)
        $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' %err ⟨Hf, HU, HUs, -, -, %Herr⟩
      iapply HΦ
      isplitl
      · iunfold authUserChangePasswordReqFields at Hf
        icases Hf with ⟨Name, Password, HashedPassword⟩
        unfold authUserChangePasswordReqOwnC authUserChangePasswordReqOwnAt authUserChangePasswordReqOwnV
        iexists _
        iexists (etcdserverpb.AuthUserChangePasswordRequest.mk st c.name c.password c.hashedPassword us
          _)
        isplitl [state Name Password HashedPassword HU sizeCache]
        · iapply typedPointsto_combine _ _ _ Hl0
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitl
        · isplitl [HUs]
          · iexists du; iexact HUs
          ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
        ipureintro; rfl
      iintro %He
      exact absurd (Herr He) hm

end proof

end EtcdGrove
end Perennial

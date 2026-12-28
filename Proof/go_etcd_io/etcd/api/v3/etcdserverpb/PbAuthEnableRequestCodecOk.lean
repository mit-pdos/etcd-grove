/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthEnableRequest`** (#37 S4.3, 2026-12-03, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbAuthEnableReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbAuthEnableReqO`, each from the methods' proved specs
(`AuthEnableRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`authEnableReqFresh` (`pbMsg`'s flag set to the size); the round trip `authEnableReqDecodeC_enc`, the decoded size
bound `authEnableReqDecodeC_size` (`PbAuthEnableRequestWire.lean`). Closed over the methods' proofs in
`PbAuthEnableRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbAuthEnableReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelReset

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
theorem authEnableReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthEnableReqC)
    (hu : ufWire authEnableReqSchema c₀.uf) (he : bs = authEnableReqEnc c₀) : authEnableReqDecodeC bs = some c₀ := by
  subst he
  have hl := authEnableReqEnc_length c₀
  exact authEnableReqDecodeC_enc c₀ hu

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.AuthEnableRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthEnableReqC_codecOk
    (wp_Size : AuthEnableRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthEnableRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthEnableRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthEnableRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthEnableRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthEnableRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthEnableReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthEnableReqC_ty, pbAuthEnableReqC_roC, pbAuthEnableReqC_blank, pbAuthEnableReqC_size]
  refine ⟨by go_type_set, by go_type_set, authEnableReqFresh,
    ⟨fun l c => authEnableReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthEnableReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : AuthEnableReqC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold authEnableReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authEnableReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthEnableReqC)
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
  · intro l (c : AuthEnableReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthEnableReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authEnableReqAny (GF := GF) l $$ [Hl]
    · unfold authEnableReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthEnableReqC, (pbAuthEnableReqC (GF := GF)).data.ufValid c₀ → bs = authEnableReqEnc c₀ →
        authEnableReqDecodeC bs = some c₀ := fun c₀ hu he =>
      authEnableReqDecodeC_of_enc bs hbl c₀ ((pbAuthEnableReqC_ufValid c₀).1 hu) he
    cases hc : authEnableReqDecodeC bs with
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
      · simp only [pbAuthEnableReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authEnableReqDecodeC bs = some c
        exact hc
      · have := authEnableReqDecodeC_size hc
        show authEnableReqSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthEnableReqC_ufValid c).2 (authEnableReqDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthEnableReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire authEnableReqSchema c.uf⌝ $$ [Hro]
    · iunfold authEnableReqRoC at Hro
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
    · simp only [pbAuthEnableReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthEnableReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthEnableReqO_ownC : (pbAuthEnableReqO (GF := GF)).ownC = authEnableReqOwnC := rfl
@[simp] theorem pbAuthEnableReqO_ownCFresh (l : Loc) (c : AuthEnableReqC) :
    (pbAuthEnableReqO (GF := GF)).ownCFresh l c = authEnableReqOwnAt l c (cacheStore (authEnableReqSize c)) := rfl
@[simp] theorem pbAuthEnableReqO_anyC : (pbAuthEnableReqO (GF := GF)).anyC = authEnableReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthEnableRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthEnableReqC_ownedOk
    (wp_SizeOwned : AuthEnableRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthEnableRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthEnableRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthEnableRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthEnableRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthEnableRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthEnableReqC (GF := GF)) pbAuthEnableReqO := by
  unfold PbOwnedOk
  simp only [pbAuthEnableReqC_ty, pbAuthEnableReqC_blank, pbAuthEnableReqC_size, pbAuthEnableReqC_decC, pbAuthEnableReqO_ownC,
    pbAuthEnableReqO_ownCFresh, pbAuthEnableReqO_anyC, pbEncC_pbAuthEnableReqC]
  dsimp only [pbAuthEnableReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthEnableReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthEnableRequest) : IProp GF) ⊢ authEnableReqAny l
    iintro H; unfold authEnableReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthEnableReqC); exact authEnableReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthEnableReqC); exact authEnableReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthEnableReqC)
    show authEnableReqOwnC (GF := GF) l c ⊢ ⌜(pbAuthEnableReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := authEnableReqOwnC_uf l c $$ H
    ipureintro; exact (pbAuthEnableReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthEnableReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authEnableReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthEnableReqC) hsz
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
  · intro l (c : AuthEnableReqC) b bs _ _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authEnableReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authEnableReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    have Huf := Hvals
    rcases sv with ⟨st, us, S⟩
    simp only at Hsc
    subst Hsc
    iStructNamed Hl
    ihave Hf : authEnableReqFields (GF := GF) l (DFrac.own 1) c $$ []
    · unfold authEnableReqFields; ipureintro; trivial
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbAuthEnableReqC]
    iframe Hb' Hcap' Hkp
    iclear Hf
    unfold authEnableReqOwnAt authEnableReqOwnV
    iexists (etcdserverpb.AuthEnableRequest.mk st us
      (cacheStore (authEnableReqSize c)))
    isplitl [state HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact Huf
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthEnableReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthEnableReqC)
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
    have hrt : ∀ c₀ : AuthEnableReqC, (pbAuthEnableReqC (GF := GF)).data.ufValid c₀ → bs = authEnableReqEnc c₀ →
        authEnableReqDecodeC bs = some c₀ := fun c₀ hu he =>
      authEnableReqDecodeC_of_enc bs hbl c₀ ((pbAuthEnableReqC_ufValid c₀).1 hu) he
    cases hc : authEnableReqDecodeC bs with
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
        · simp only [pbAuthEnableReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authEnableReqDecodeC bs = some c
          exact hc
        · have := authEnableReqDecodeC_size hc
          show authEnableReqSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthEnableReqC_ufValid c).2 (authEnableReqDecodeC_uf hc)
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
/-- **`etcdserverpb.AuthEnableRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
every content marshals. -/
theorem pbAuthEnableReqC_exactOk
    (wp_Size : AuthEnableRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthEnableRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthEnableRequest.PbModelAppend.spec (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthEnableReqC (GF := GF)) pbAuthEnableReqO
      (fun c => (pbAuthEnableReqC (GF := GF)).data.marshals ((pbAuthEnableReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthEnableReqC_ty, pbAuthEnableReqC_roC, pbAuthEnableReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthEnableReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthEnableReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authEnableReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold authEnableReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthEnableReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold authEnableReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authEnableReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', -⟩
    iapply HΦ
    iintro -
    rw [pbEncC_pbAuthEnableReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthEnableReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authEnableReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold authEnableReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authEnableReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    have Huf := Hvals
    rcases sv with ⟨st, us, S⟩
    simp only at Hsc
    subst Hsc
    iStructNamed Hl
    ihave Hf : authEnableReqFields (GF := GF) l (DFrac.own 1) c $$ []
    · unfold authEnableReqFields; ipureintro; trivial
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', -⟩
    iapply HΦ
    isplitr [Hb' Hcap']
    · iclear Hf
      unfold authEnableReqOwnC authEnableReqOwnAt authEnableReqOwnV
      iexists _
      iexists (etcdserverpb.AuthEnableRequest.mk st us
        _)
      isplitl [state HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact Huf
      ipureintro; rfl
    iintro -
    rw [pbEncC_pbAuthEnableReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

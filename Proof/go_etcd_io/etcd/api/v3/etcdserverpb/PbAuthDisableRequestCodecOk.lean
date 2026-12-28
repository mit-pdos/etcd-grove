/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthDisableRequest`** (#37 S4.3, 2026-12-03, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbAuthDisableReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbAuthDisableReqO`, each from the methods' proved specs
(`AuthDisableRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`authDisableReqFresh` (`pbMsg`'s flag set to the size); the round trip `authDisableReqDecodeC_enc`, the decoded size
bound `authDisableReqDecodeC_size` (`PbAuthDisableRequestWire.lean`). Closed over the methods' proofs in
`PbAuthDisableRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbAuthDisableReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelReset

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
theorem authDisableReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthDisableReqC)
    (hu : ufWire authDisableReqSchema c₀.uf) (he : bs = authDisableReqEnc c₀) : authDisableReqDecodeC bs = some c₀ := by
  subst he
  have hl := authDisableReqEnc_length c₀
  exact authDisableReqDecodeC_enc c₀ hu

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.AuthDisableRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthDisableReqC_codecOk
    (wp_Size : AuthDisableRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthDisableRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthDisableRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthDisableRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthDisableRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthDisableRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthDisableReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthDisableReqC_ty, pbAuthDisableReqC_roC, pbAuthDisableReqC_blank, pbAuthDisableReqC_size]
  refine ⟨by go_type_set, by go_type_set, authDisableReqFresh,
    ⟨fun l c => authDisableReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthDisableReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : AuthDisableReqC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold authDisableReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authDisableReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthDisableReqC)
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
  · intro l (c : AuthDisableReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthDisableReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authDisableReqAny (GF := GF) l $$ [Hl]
    · unfold authDisableReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthDisableReqC, (pbAuthDisableReqC (GF := GF)).data.ufValid c₀ → bs = authDisableReqEnc c₀ →
        authDisableReqDecodeC bs = some c₀ := fun c₀ hu he =>
      authDisableReqDecodeC_of_enc bs hbl c₀ ((pbAuthDisableReqC_ufValid c₀).1 hu) he
    cases hc : authDisableReqDecodeC bs with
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
      · simp only [pbAuthDisableReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authDisableReqDecodeC bs = some c
        exact hc
      · have := authDisableReqDecodeC_size hc
        show authDisableReqSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthDisableReqC_ufValid c).2 (authDisableReqDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthDisableReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire authDisableReqSchema c.uf⌝ $$ [Hro]
    · iunfold authDisableReqRoC at Hro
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
    · simp only [pbAuthDisableReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthDisableReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthDisableReqO_ownC : (pbAuthDisableReqO (GF := GF)).ownC = authDisableReqOwnC := rfl
@[simp] theorem pbAuthDisableReqO_ownCFresh (l : Loc) (c : AuthDisableReqC) :
    (pbAuthDisableReqO (GF := GF)).ownCFresh l c = authDisableReqOwnAt l c (cacheStore (authDisableReqSize c)) := rfl
@[simp] theorem pbAuthDisableReqO_anyC : (pbAuthDisableReqO (GF := GF)).anyC = authDisableReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthDisableRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthDisableReqC_ownedOk
    (wp_SizeOwned : AuthDisableRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthDisableRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthDisableRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthDisableRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthDisableRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthDisableRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthDisableReqC (GF := GF)) pbAuthDisableReqO := by
  unfold PbOwnedOk
  simp only [pbAuthDisableReqC_ty, pbAuthDisableReqC_blank, pbAuthDisableReqC_size, pbAuthDisableReqC_decC, pbAuthDisableReqO_ownC,
    pbAuthDisableReqO_ownCFresh, pbAuthDisableReqO_anyC, pbEncC_pbAuthDisableReqC]
  dsimp only [pbAuthDisableReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthDisableReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthDisableRequest) : IProp GF) ⊢ authDisableReqAny l
    iintro H; unfold authDisableReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthDisableReqC); exact authDisableReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthDisableReqC); exact authDisableReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthDisableReqC)
    show authDisableReqOwnC (GF := GF) l c ⊢ ⌜(pbAuthDisableReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := authDisableReqOwnC_uf l c $$ H
    ipureintro; exact (pbAuthDisableReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthDisableReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authDisableReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthDisableReqC) hsz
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
  · intro l (c : AuthDisableReqC) b bs _ _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authDisableReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authDisableReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    have Huf := Hvals
    rcases sv with ⟨st, us, S⟩
    simp only at Hsc
    subst Hsc
    iStructNamed Hl
    ihave Hf : authDisableReqFields (GF := GF) l (DFrac.own 1) c $$ []
    · unfold authDisableReqFields; ipureintro; trivial
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbAuthDisableReqC]
    iframe Hb' Hcap' Hkp
    iclear Hf
    unfold authDisableReqOwnAt authDisableReqOwnV
    iexists (etcdserverpb.AuthDisableRequest.mk st us
      (cacheStore (authDisableReqSize c)))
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
  · intro l (c : AuthDisableReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthDisableReqC)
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
    have hrt : ∀ c₀ : AuthDisableReqC, (pbAuthDisableReqC (GF := GF)).data.ufValid c₀ → bs = authDisableReqEnc c₀ →
        authDisableReqDecodeC bs = some c₀ := fun c₀ hu he =>
      authDisableReqDecodeC_of_enc bs hbl c₀ ((pbAuthDisableReqC_ufValid c₀).1 hu) he
    cases hc : authDisableReqDecodeC bs with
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
        · simp only [pbAuthDisableReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authDisableReqDecodeC bs = some c
          exact hc
        · have := authDisableReqDecodeC_size hc
          show authDisableReqSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthDisableReqC_ufValid c).2 (authDisableReqDecodeC_uf hc)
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
/-- **`etcdserverpb.AuthDisableRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
every content marshals. -/
theorem pbAuthDisableReqC_exactOk
    (wp_Size : AuthDisableRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthDisableRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthDisableRequest.PbModelAppend.spec (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthDisableReqC (GF := GF)) pbAuthDisableReqO
      (fun c => (pbAuthDisableReqC (GF := GF)).data.marshals ((pbAuthDisableReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthDisableReqC_ty, pbAuthDisableReqC_roC, pbAuthDisableReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthDisableReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthDisableReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authDisableReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold authDisableReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthDisableReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold authDisableReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authDisableReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', -⟩
    iapply HΦ
    iintro -
    rw [pbEncC_pbAuthDisableReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthDisableReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authDisableReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold authDisableReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authDisableReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    have Huf := Hvals
    rcases sv with ⟨st, us, S⟩
    simp only at Hsc
    subst Hsc
    iStructNamed Hl
    ihave Hf : authDisableReqFields (GF := GF) l (DFrac.own 1) c $$ []
    · unfold authDisableReqFields; ipureintro; trivial
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', -⟩
    iapply HΦ
    isplitr [Hb' Hcap']
    · iclear Hf
      unfold authDisableReqOwnC authDisableReqOwnAt authDisableReqOwnV
      iexists _
      iexists (etcdserverpb.AuthDisableRequest.mk st us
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
    rw [pbEncC_pbAuthDisableReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleAddRequest`** (#37 S4.3, 2026-12-03, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbAuthRoleAddReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbAuthRoleAddReqO`, each from the methods' proved specs
(`AuthRoleAddRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`authRoleAddReqFresh` (`pbMsg`'s flag set to the size); the round trip `authRoleAddReqDecodeC_enc`, the decoded size
bound `authRoleAddReqDecodeC_size` (`PbAuthRoleAddRequestWire.lean`). Closed over the methods' proofs in
`PbAuthRoleAddRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbAuthRoleAddReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelReset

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
theorem authRoleAddReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthRoleAddReqC)
    (hu : ufWire authRoleAddReqSchema c₀.uf) (hm : models_lab.pbcodec.utf8Valid c₀.name = true)
    (he : bs = authRoleAddReqEnc c₀) : authRoleAddReqDecodeC bs = some c₀ := by
  subst he
  have hl := authRoleAddReqEnc_length c₀
  exact authRoleAddReqDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.AuthRoleAddRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthRoleAddReqC_codecOk
    (wp_Size : AuthRoleAddRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthRoleAddRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleAddRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleAddRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleAddRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthRoleAddRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthRoleAddReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthRoleAddReqC_ty, pbAuthRoleAddReqC_roC, pbAuthRoleAddReqC_blank, pbAuthRoleAddReqC_size]
  refine ⟨by go_type_set, by go_type_set, authRoleAddReqFresh,
    ⟨fun l c => authRoleAddReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthRoleAddReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : AuthRoleAddReqC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold authRoleAddReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authRoleAddReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl hm)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthRoleAddReqC)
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
  · intro l (c : AuthRoleAddReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthRoleAddReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authRoleAddReqAny (GF := GF) l $$ [Hl]
    · unfold authRoleAddReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthRoleAddReqC, models_lab.pbcodec.utf8Valid c₀.name = true →
        (pbAuthRoleAddReqC (GF := GF)).data.ufValid c₀ → bs = authRoleAddReqEnc c₀ →
        authRoleAddReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authRoleAddReqDecodeC_of_enc bs hbl c₀ ((pbAuthRoleAddReqC_ufValid c₀).1 hu) hm he
    cases hc : authRoleAddReqDecodeC bs with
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
      · simp only [pbAuthRoleAddReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authRoleAddReqDecodeC bs = some c
        exact hc
      · have := authRoleAddReqDecodeC_size hc
        show authRoleAddReqSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthRoleAddReqC_ufValid c).2 (authRoleAddReqDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthRoleAddReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire authRoleAddReqSchema c.uf⌝ $$ [Hro]
    · iunfold authRoleAddReqRoC at Hro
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
    · simp only [pbAuthRoleAddReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthRoleAddReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthRoleAddReqO_ownC : (pbAuthRoleAddReqO (GF := GF)).ownC = authRoleAddReqOwnC := rfl
@[simp] theorem pbAuthRoleAddReqO_ownCFresh (l : Loc) (c : AuthRoleAddReqC) :
    (pbAuthRoleAddReqO (GF := GF)).ownCFresh l c = authRoleAddReqOwnAt l c (cacheStore (authRoleAddReqSize c)) := rfl
@[simp] theorem pbAuthRoleAddReqO_anyC : (pbAuthRoleAddReqO (GF := GF)).anyC = authRoleAddReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthRoleAddRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthRoleAddReqC_ownedOk
    (wp_SizeOwned : AuthRoleAddRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleAddRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleAddRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleAddRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleAddRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthRoleAddRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthRoleAddReqC (GF := GF)) pbAuthRoleAddReqO := by
  unfold PbOwnedOk
  simp only [pbAuthRoleAddReqC_ty, pbAuthRoleAddReqC_blank, pbAuthRoleAddReqC_size, pbAuthRoleAddReqC_decC, pbAuthRoleAddReqO_ownC,
    pbAuthRoleAddReqO_ownCFresh, pbAuthRoleAddReqO_anyC, pbEncC_pbAuthRoleAddReqC]
  dsimp only [pbAuthRoleAddReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthRoleAddReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthRoleAddRequest) : IProp GF) ⊢ authRoleAddReqAny l
    iintro H; unfold authRoleAddReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthRoleAddReqC); exact authRoleAddReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthRoleAddReqC); exact authRoleAddReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthRoleAddReqC)
    show authRoleAddReqOwnC (GF := GF) l c ⊢ ⌜(pbAuthRoleAddReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := authRoleAddReqOwnC_uf l c $$ H
    ipureintro; exact (pbAuthRoleAddReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthRoleAddReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleAddReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthRoleAddReqC) hsz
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
  · intro l (c : AuthRoleAddReqC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authRoleAddReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authRoleAddReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, us, S⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : authRoleAddReqFields (GF := GF) l (DFrac.own 1) c $$ [Name]
    · unfold authRoleAddReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0 hm)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbAuthRoleAddReqC]
    iframe Hb' Hcap' Hkp
    iunfold authRoleAddReqFields at Hf
    icases Hf with Name
    unfold authRoleAddReqOwnAt authRoleAddReqOwnV
    iexists (etcdserverpb.AuthRoleAddRequest.mk st c.name us
      (cacheStore (authRoleAddReqSize c)))
    isplitl [state Name HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthRoleAddReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthRoleAddReqC)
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
    have hrt : ∀ c₀ : AuthRoleAddReqC, models_lab.pbcodec.utf8Valid c₀.name = true →
        (pbAuthRoleAddReqC (GF := GF)).data.ufValid c₀ → bs = authRoleAddReqEnc c₀ →
        authRoleAddReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authRoleAddReqDecodeC_of_enc bs hbl c₀ ((pbAuthRoleAddReqC_ufValid c₀).1 hu) hm he
    cases hc : authRoleAddReqDecodeC bs with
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
        · simp only [pbAuthRoleAddReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authRoleAddReqDecodeC bs = some c
          exact hc
        · have := authRoleAddReqDecodeC_size hc
          show authRoleAddReqSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthRoleAddReqC_ufValid c).2 (authRoleAddReqDecodeC_valid hc).1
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
/-- **`etcdserverpb.AuthRoleAddRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
a nil error only for a content that marshals. -/
theorem pbAuthRoleAddReqC_exactOk
    (wp_Size : AuthRoleAddRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthRoleAddRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleAddRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_AppendFail : AuthRoleAddRequest.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthRoleAddReqC (GF := GF)) pbAuthRoleAddReqO
      (fun c => (pbAuthRoleAddReqC (GF := GF)).data.marshals ((pbAuthRoleAddReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthRoleAddReqC_ty, pbAuthRoleAddReqC_roC, pbAuthRoleAddReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthRoleAddReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthRoleAddReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleAddReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold authRoleAddReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthRoleAddReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold authRoleAddReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authRoleAddReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    by_cases hm : models_lab.pbcodec.utf8Valid c.name = true
    · wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl hm)
        $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', -⟩
      iapply HΦ
      iintro -
      rw [pbEncC_pbAuthRoleAddReqC]
      isplitl [Hb']
      · iexact Hb'
      isplitl [Hcap']
      · iexact Hcap'
      ipureintro; exact (pbAuthRoleAddReqC_marshals c).2 hm
    · wp_apply (wp_AppendFail l DFrac.discard DFrac.discard us c b bs true Hl)
        $$ [$Hf $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, %Herr⟩
      iapply HΦ
      iintro %He
      exact absurd (Herr He) hm
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthRoleAddReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authRoleAddReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold authRoleAddReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authRoleAddReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, us, S⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : authRoleAddReqFields (GF := GF) l (DFrac.own 1) c $$ [Name]
    · unfold authRoleAddReqFields; iframe
    by_cases hm : models_lab.pbcodec.utf8Valid c.name = true
    · wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0 hm)
        $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', -⟩
      iapply HΦ
      isplitr [Hb' Hcap']
      · iunfold authRoleAddReqFields at Hf
        icases Hf with Name
        unfold authRoleAddReqOwnC authRoleAddReqOwnAt authRoleAddReqOwnV
        iexists _
        iexists (etcdserverpb.AuthRoleAddRequest.mk st c.name us
          _)
        isplitl [state Name HU sizeCache]
        · iapply typedPointsto_combine _ _ _ Hl0
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitl
        · isplitl [HUs]
          · iexists du; iexact HUs
          ipureintro; exact ⟨rfl, Huf⟩
        ipureintro; rfl
      iintro -
      rw [pbEncC_pbAuthRoleAddReqC]
      isplitl [Hb']
      · iexact Hb'
      isplitl [Hcap']
      · iexact Hcap'
      ipureintro; exact (pbAuthRoleAddReqC_marshals c).2 hm
    · wp_apply (wp_AppendFail l (DFrac.own 1) du us c b bs true Hl0)
        $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' %err ⟨Hf, HU, HUs, -, -, %Herr⟩
      iapply HΦ
      isplitl
      · iunfold authRoleAddReqFields at Hf
        icases Hf with Name
        unfold authRoleAddReqOwnC authRoleAddReqOwnAt authRoleAddReqOwnV
        iexists _
        iexists (etcdserverpb.AuthRoleAddRequest.mk st c.name us
          _)
        isplitl [state Name HU sizeCache]
        · iapply typedPointsto_combine _ _ _ Hl0
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitl
        · isplitl [HUs]
          · iexists du; iexact HUs
          ipureintro; exact ⟨rfl, Huf⟩
        ipureintro; rfl
      iintro %He
      exact absurd (Herr He) hm

end proof

end EtcdGrove
end Perennial

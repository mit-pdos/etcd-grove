/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleGetRequest`** (#37 S4.3, 2026-12-03, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbAuthRoleGetReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbAuthRoleGetReqO`, each from the methods' proved specs
(`AuthRoleGetRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`authRoleGetReqFresh` (`pbMsg`'s flag set to the size); the round trip `authRoleGetReqDecodeC_enc`, the decoded size
bound `authRoleGetReqDecodeC_size` (`PbAuthRoleGetRequestWire.lean`). Closed over the methods' proofs in
`PbAuthRoleGetRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbAuthRoleGetReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelReset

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
theorem authRoleGetReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthRoleGetReqC)
    (hu : ufWire authRoleGetReqSchema c₀.uf) (hm : models_lab.pbcodec.utf8Valid c₀.role = true)
    (he : bs = authRoleGetReqEnc c₀) : authRoleGetReqDecodeC bs = some c₀ := by
  subst he
  have hl := authRoleGetReqEnc_length c₀
  exact authRoleGetReqDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.AuthRoleGetRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthRoleGetReqC_codecOk
    (wp_Size : AuthRoleGetRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthRoleGetRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleGetRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleGetRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleGetRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthRoleGetRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthRoleGetReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthRoleGetReqC_ty, pbAuthRoleGetReqC_roC, pbAuthRoleGetReqC_blank, pbAuthRoleGetReqC_size]
  refine ⟨by go_type_set, by go_type_set, authRoleGetReqFresh,
    ⟨fun l c => authRoleGetReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthRoleGetReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : AuthRoleGetReqC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold authRoleGetReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authRoleGetReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl hm)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthRoleGetReqC)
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
  · intro l (c : AuthRoleGetReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthRoleGetReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authRoleGetReqAny (GF := GF) l $$ [Hl]
    · unfold authRoleGetReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthRoleGetReqC, models_lab.pbcodec.utf8Valid c₀.role = true →
        (pbAuthRoleGetReqC (GF := GF)).data.ufValid c₀ → bs = authRoleGetReqEnc c₀ →
        authRoleGetReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authRoleGetReqDecodeC_of_enc bs hbl c₀ ((pbAuthRoleGetReqC_ufValid c₀).1 hu) hm he
    cases hc : authRoleGetReqDecodeC bs with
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
      · simp only [pbAuthRoleGetReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authRoleGetReqDecodeC bs = some c
        exact hc
      · have := authRoleGetReqDecodeC_size hc
        show authRoleGetReqSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthRoleGetReqC_ufValid c).2 (authRoleGetReqDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthRoleGetReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire authRoleGetReqSchema c.uf⌝ $$ [Hro]
    · iunfold authRoleGetReqRoC at Hro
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
    · simp only [pbAuthRoleGetReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthRoleGetReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthRoleGetReqO_ownC : (pbAuthRoleGetReqO (GF := GF)).ownC = authRoleGetReqOwnC := rfl
@[simp] theorem pbAuthRoleGetReqO_ownCFresh (l : Loc) (c : AuthRoleGetReqC) :
    (pbAuthRoleGetReqO (GF := GF)).ownCFresh l c = authRoleGetReqOwnAt l c (cacheStore (authRoleGetReqSize c)) := rfl
@[simp] theorem pbAuthRoleGetReqO_anyC : (pbAuthRoleGetReqO (GF := GF)).anyC = authRoleGetReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthRoleGetRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthRoleGetReqC_ownedOk
    (wp_SizeOwned : AuthRoleGetRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleGetRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleGetRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleGetRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleGetRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthRoleGetRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthRoleGetReqC (GF := GF)) pbAuthRoleGetReqO := by
  unfold PbOwnedOk
  simp only [pbAuthRoleGetReqC_ty, pbAuthRoleGetReqC_blank, pbAuthRoleGetReqC_size, pbAuthRoleGetReqC_decC, pbAuthRoleGetReqO_ownC,
    pbAuthRoleGetReqO_ownCFresh, pbAuthRoleGetReqO_anyC, pbEncC_pbAuthRoleGetReqC]
  dsimp only [pbAuthRoleGetReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthRoleGetReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthRoleGetRequest) : IProp GF) ⊢ authRoleGetReqAny l
    iintro H; unfold authRoleGetReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthRoleGetReqC); exact authRoleGetReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthRoleGetReqC); exact authRoleGetReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthRoleGetReqC)
    show authRoleGetReqOwnC (GF := GF) l c ⊢ ⌜(pbAuthRoleGetReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := authRoleGetReqOwnC_uf l c $$ H
    ipureintro; exact (pbAuthRoleGetReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthRoleGetReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGetReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthRoleGetReqC) hsz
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
  · intro l (c : AuthRoleGetReqC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authRoleGetReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authRoleGetReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, us, S⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : authRoleGetReqFields (GF := GF) l (DFrac.own 1) c $$ [Role]
    · unfold authRoleGetReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0 hm)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbAuthRoleGetReqC]
    iframe Hb' Hcap' Hkp
    iunfold authRoleGetReqFields at Hf
    icases Hf with Role
    unfold authRoleGetReqOwnAt authRoleGetReqOwnV
    iexists (etcdserverpb.AuthRoleGetRequest.mk st c.role us
      (cacheStore (authRoleGetReqSize c)))
    isplitl [state Role HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AuthRoleGetReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthRoleGetReqC)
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
    have hrt : ∀ c₀ : AuthRoleGetReqC, models_lab.pbcodec.utf8Valid c₀.role = true →
        (pbAuthRoleGetReqC (GF := GF)).data.ufValid c₀ → bs = authRoleGetReqEnc c₀ →
        authRoleGetReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authRoleGetReqDecodeC_of_enc bs hbl c₀ ((pbAuthRoleGetReqC_ufValid c₀).1 hu) hm he
    cases hc : authRoleGetReqDecodeC bs with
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
        · simp only [pbAuthRoleGetReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authRoleGetReqDecodeC bs = some c
          exact hc
        · have := authRoleGetReqDecodeC_size hc
          show authRoleGetReqSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthRoleGetReqC_ufValid c).2 (authRoleGetReqDecodeC_valid hc).1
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
/-- **`etcdserverpb.AuthRoleGetRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
a nil error only for a content that marshals. -/
theorem pbAuthRoleGetReqC_exactOk
    (wp_Size : AuthRoleGetRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthRoleGetRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleGetRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_AppendFail : AuthRoleGetRequest.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthRoleGetReqC (GF := GF)) pbAuthRoleGetReqO
      (fun c => (pbAuthRoleGetReqC (GF := GF)).data.marshals ((pbAuthRoleGetReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthRoleGetReqC_ty, pbAuthRoleGetReqC_roC, pbAuthRoleGetReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthRoleGetReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthRoleGetReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleGetReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold authRoleGetReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthRoleGetReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold authRoleGetReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authRoleGetReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    by_cases hm : models_lab.pbcodec.utf8Valid c.role = true
    · wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl hm)
        $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', -⟩
      iapply HΦ
      iintro -
      rw [pbEncC_pbAuthRoleGetReqC]
      isplitl [Hb']
      · iexact Hb'
      isplitl [Hcap']
      · iexact Hcap'
      ipureintro; exact (pbAuthRoleGetReqC_marshals c).2 hm
    · wp_apply (wp_AppendFail l DFrac.discard DFrac.discard us c b bs true Hl)
        $$ [$Hf $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, %Herr⟩
      iapply HΦ
      iintro %He
      exact absurd (Herr He) hm
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthRoleGetReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authRoleGetReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold authRoleGetReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authRoleGetReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, us, S⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : authRoleGetReqFields (GF := GF) l (DFrac.own 1) c $$ [Role]
    · unfold authRoleGetReqFields; iframe
    by_cases hm : models_lab.pbcodec.utf8Valid c.role = true
    · wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0 hm)
        $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', -⟩
      iapply HΦ
      isplitr [Hb' Hcap']
      · iunfold authRoleGetReqFields at Hf
        icases Hf with Role
        unfold authRoleGetReqOwnC authRoleGetReqOwnAt authRoleGetReqOwnV
        iexists _
        iexists (etcdserverpb.AuthRoleGetRequest.mk st c.role us
          _)
        isplitl [state Role HU sizeCache]
        · iapply typedPointsto_combine _ _ _ Hl0
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitl
        · isplitl [HUs]
          · iexists du; iexact HUs
          ipureintro; exact ⟨rfl, Huf⟩
        ipureintro; rfl
      iintro -
      rw [pbEncC_pbAuthRoleGetReqC]
      isplitl [Hb']
      · iexact Hb'
      isplitl [Hcap']
      · iexact Hcap'
      ipureintro; exact (pbAuthRoleGetReqC_marshals c).2 hm
    · wp_apply (wp_AppendFail l (DFrac.own 1) du us c b bs true Hl0)
        $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' %err ⟨Hf, HU, HUs, -, -, %Herr⟩
      iapply HΦ
      isplitl
      · iunfold authRoleGetReqFields at Hf
        icases Hf with Role
        unfold authRoleGetReqOwnC authRoleGetReqOwnAt authRoleGetReqOwnV
        iexists _
        iexists (etcdserverpb.AuthRoleGetRequest.mk st c.role us
          _)
        isplitl [state Role HU sizeCache]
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

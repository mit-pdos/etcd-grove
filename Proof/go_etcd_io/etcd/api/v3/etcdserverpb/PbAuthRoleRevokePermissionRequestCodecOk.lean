/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleRevokePermissionRequest`** (#37 S4.3 batch H, 2026-12-04, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbAuthRoleRevokePermissionReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbAuthRoleRevokePermissionReqO`, each from the methods' proved specs
(`Permission__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`authRoleRevokePermissionReqFresh` (`pbMsg`'s flag set to the size); the round trip `authRoleRevokePermissionReqDecodeC_enc`, the decoded size
bound `authRoleRevokePermissionReqDecodeC_size` (`PbAuthRoleRevokePermissionRequestWire.lean`). Closed over the methods' proofs in
`PbAuthRoleRevokePermissionRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbAuthRoleRevokePermissionReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelReset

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
theorem authRoleRevokePermissionReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AuthRoleRevokePermissionReqC)
    (hu : ufWire authRoleRevokePermissionReqSchema c₀.uf) (hm : authRoleRevokePermissionReqStrOk c₀)
    (he : bs = authRoleRevokePermissionReqEnc c₀) : authRoleRevokePermissionReqDecodeC bs = some c₀ := by
  subst he
  have hl := authRoleRevokePermissionReqEnc_length c₀
  exact authRoleRevokePermissionReqDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.AuthRoleRevokePermissionRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAuthRoleRevokePermissionReqC_codecOk
    (wp_Size : AuthRoleRevokePermissionRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : AuthRoleRevokePermissionRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleRevokePermissionRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleRevokePermissionRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleRevokePermissionRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : AuthRoleRevokePermissionRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAuthRoleRevokePermissionReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAuthRoleRevokePermissionReqC_ty, pbAuthRoleRevokePermissionReqC_roC, pbAuthRoleRevokePermissionReqC_blank, pbAuthRoleRevokePermissionReqC_size]
  refine ⟨by go_type_set, by go_type_set, authRoleRevokePermissionReqFresh,
    ⟨fun l c => authRoleRevokePermissionReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AuthRoleRevokePermissionReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : AuthRoleRevokePermissionReqC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold authRoleRevokePermissionReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authRoleRevokePermissionReqCells at Hc
    icases Hc with ⟨%s2, %s3, #Hf, #HB2, #HB3⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard s2 s3 us c b bs true Hl hm)
      $$ [$Hf $HB2 $HB3 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AuthRoleRevokePermissionReqC)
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
  · intro l (c : AuthRoleRevokePermissionReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AuthRoleRevokePermissionReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : authRoleRevokePermissionReqAny (GF := GF) l $$ [Hl]
    · unfold authRoleRevokePermissionReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AuthRoleRevokePermissionReqC, authRoleRevokePermissionReqStrOk c₀ →
        (pbAuthRoleRevokePermissionReqC (GF := GF)).data.ufValid c₀ → bs = authRoleRevokePermissionReqEnc c₀ →
        authRoleRevokePermissionReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authRoleRevokePermissionReqDecodeC_of_enc bs hbl c₀ ((pbAuthRoleRevokePermissionReqC_ufValid c₀).1 hu) hm he
    cases hc : authRoleRevokePermissionReqDecodeC bs with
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
      · simp only [pbAuthRoleRevokePermissionReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show authRoleRevokePermissionReqDecodeC bs = some c
        exact hc
      · have := authRoleRevokePermissionReqDecodeC_size hc
        show authRoleRevokePermissionReqSize c ≤ 2 * bs.length
        omega
      · exact (pbAuthRoleRevokePermissionReqC_ufValid c).2 (authRoleRevokePermissionReqDecodeC_uf hc)
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AuthRoleRevokePermissionReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire authRoleRevokePermissionReqSchema c.uf⌝ $$ [Hro]
    · iunfold authRoleRevokePermissionReqRoC at Hro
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
    · simp only [pbAuthRoleRevokePermissionReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAuthRoleRevokePermissionReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAuthRoleRevokePermissionReqO_ownC : (pbAuthRoleRevokePermissionReqO (GF := GF)).ownC = authRoleRevokePermissionReqOwnC := rfl
@[simp] theorem pbAuthRoleRevokePermissionReqO_ownCFresh (l : Loc) (c : AuthRoleRevokePermissionReqC) :
    (pbAuthRoleRevokePermissionReqO (GF := GF)).ownCFresh l c = authRoleRevokePermissionReqOwnAt l c (cacheStore (authRoleRevokePermissionReqSize c)) := rfl
@[simp] theorem pbAuthRoleRevokePermissionReqO_anyC : (pbAuthRoleRevokePermissionReqO (GF := GF)).anyC = authRoleRevokePermissionReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.AuthRoleRevokePermissionRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAuthRoleRevokePermissionReqC_ownedOk
    (wp_SizeOwned : AuthRoleRevokePermissionRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleRevokePermissionRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : AuthRoleRevokePermissionRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : AuthRoleRevokePermissionRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : AuthRoleRevokePermissionRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : AuthRoleRevokePermissionRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAuthRoleRevokePermissionReqC (GF := GF)) pbAuthRoleRevokePermissionReqO := by
  unfold PbOwnedOk
  simp only [pbAuthRoleRevokePermissionReqC_ty, pbAuthRoleRevokePermissionReqC_blank, pbAuthRoleRevokePermissionReqC_size, pbAuthRoleRevokePermissionReqC_decC, pbAuthRoleRevokePermissionReqO_ownC,
    pbAuthRoleRevokePermissionReqO_ownCFresh, pbAuthRoleRevokePermissionReqO_anyC, pbEncC_pbAuthRoleRevokePermissionReqC]
  dsimp only [pbAuthRoleRevokePermissionReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AuthRoleRevokePermissionReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.AuthRoleRevokePermissionRequest) : IProp GF) ⊢ authRoleRevokePermissionReqAny l
    iintro H; unfold authRoleRevokePermissionReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AuthRoleRevokePermissionReqC); exact authRoleRevokePermissionReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : AuthRoleRevokePermissionReqC); exact authRoleRevokePermissionReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AuthRoleRevokePermissionReqC)
    show authRoleRevokePermissionReqOwnC (GF := GF) l c ⊢ ⌜(pbAuthRoleRevokePermissionReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := authRoleRevokePermissionReqOwnC_uf l c $$ H
    ipureintro; exact (pbAuthRoleRevokePermissionReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AuthRoleRevokePermissionReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleRevokePermissionReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AuthRoleRevokePermissionReqC) hsz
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
  · intro l (c : AuthRoleRevokePermissionReqC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authRoleRevokePermissionReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authRoleRevokePermissionReqOwnV at Hv
    icases Hv with ⟨⟨%d2, HB2⟩, ⟨%d3, HB3⟩, ⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, s2, s3, us, S⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : authRoleRevokePermissionReqFields (GF := GF) l (DFrac.own 1) s2 s3 c $$ [Role Key RangeEnd]
    · unfold authRoleRevokePermissionReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d2 d3 du s2 s3 us c b bs true Hl0 hm)
      $$ [$Hf $HB2 $HB3 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HB2, HB3, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbAuthRoleRevokePermissionReqC]
    iframe Hb' Hcap' Hkp
    iunfold authRoleRevokePermissionReqFields at Hf
    icases Hf with ⟨Role, Key, RangeEnd⟩
    unfold authRoleRevokePermissionReqOwnAt authRoleRevokePermissionReqOwnV
    iexists (etcdserverpb.AuthRoleRevokePermissionRequest.mk st c.role s2 s3 us
      (cacheStore (authRoleRevokePermissionReqSize c)))
    isplitl [state Role Key RangeEnd HU sizeCache]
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
  · intro l (c : AuthRoleRevokePermissionReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AuthRoleRevokePermissionReqC)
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
    have hrt : ∀ c₀ : AuthRoleRevokePermissionReqC, authRoleRevokePermissionReqStrOk c₀ →
        (pbAuthRoleRevokePermissionReqC (GF := GF)).data.ufValid c₀ → bs = authRoleRevokePermissionReqEnc c₀ →
        authRoleRevokePermissionReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      authRoleRevokePermissionReqDecodeC_of_enc bs hbl c₀ ((pbAuthRoleRevokePermissionReqC_ufValid c₀).1 hu) hm he
    cases hc : authRoleRevokePermissionReqDecodeC bs with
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
        · simp only [pbAuthRoleRevokePermissionReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show authRoleRevokePermissionReqDecodeC bs = some c
          exact hc
        · have := authRoleRevokePermissionReqDecodeC_size hc
          show authRoleRevokePermissionReqSize c ≤ 2 * bs.length
          omega
        · exact (pbAuthRoleRevokePermissionReqC_ufValid c).2 (authRoleRevokePermissionReqDecodeC_uf hc)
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
/-- **`etcdserverpb.AuthRoleRevokePermissionRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
a nil error only for a content that marshals. -/
theorem pbAuthRoleRevokePermissionReqC_exactOk
    (wp_Size : AuthRoleRevokePermissionRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : AuthRoleRevokePermissionRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : AuthRoleRevokePermissionRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_AppendFail : AuthRoleRevokePermissionRequest.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    PbExactOk (pbAuthRoleRevokePermissionReqC (GF := GF)) pbAuthRoleRevokePermissionReqO
      (fun c => (pbAuthRoleRevokePermissionReqC (GF := GF)).data.marshals ((pbAuthRoleRevokePermissionReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbAuthRoleRevokePermissionReqC_ty, pbAuthRoleRevokePermissionReqC_roC, pbAuthRoleRevokePermissionReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : AuthRoleRevokePermissionReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : AuthRoleRevokePermissionReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold authRoleRevokePermissionReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold authRoleRevokePermissionReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : AuthRoleRevokePermissionReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold authRoleRevokePermissionReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold authRoleRevokePermissionReqCells at Hc
    icases Hc with ⟨%s2, %s3, #Hf, #HB2, #HB3⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    by_cases hm : authRoleRevokePermissionReqStrOk c
    · wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard s2 s3 us c b bs true Hl hm)
        $$ [$Hf $HB2 $HB3 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', -⟩
      iapply HΦ
      iintro -
      rw [pbEncC_pbAuthRoleRevokePermissionReqC]
      isplitl [Hb']
      · iexact Hb'
      isplitl [Hcap']
      · iexact Hcap'
      ipureintro; exact (pbAuthRoleRevokePermissionReqC_marshals c).2 hm
    · wp_apply (wp_AppendFail l DFrac.discard DFrac.discard DFrac.discard DFrac.discard s2 s3 us c b bs true Hl)
        $$ [$Hf $HB2 $HB3 $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, -, %Herr⟩
      iapply HΦ
      iintro %He
      exact absurd (Herr He) hm
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : AuthRoleRevokePermissionReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold authRoleRevokePermissionReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold authRoleRevokePermissionReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold authRoleRevokePermissionReqOwnV at Hv
    icases Hv with ⟨⟨%d2, HB2⟩, ⟨%d3, HB3⟩, ⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, s2, s3, us, S⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : authRoleRevokePermissionReqFields (GF := GF) l (DFrac.own 1) s2 s3 c $$ [Role Key RangeEnd]
    · unfold authRoleRevokePermissionReqFields; iframe
    by_cases hm : authRoleRevokePermissionReqStrOk c
    · wp_apply (wp_Append l (DFrac.own 1) d2 d3 du s2 s3 us c b bs true Hl0 hm)
        $$ [$Hf $HB2 $HB3 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HB2, HB3, HU, HUs, Hb', Hcap', -⟩
      iapply HΦ
      isplitr [Hb' Hcap']
      · iunfold authRoleRevokePermissionReqFields at Hf
        icases Hf with ⟨Role, Key, RangeEnd⟩
        unfold authRoleRevokePermissionReqOwnC authRoleRevokePermissionReqOwnAt authRoleRevokePermissionReqOwnV
        iexists _
        iexists (etcdserverpb.AuthRoleRevokePermissionRequest.mk st c.role s2 s3 us
          _)
        isplitl [state Role Key RangeEnd HU sizeCache]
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
      iintro -
      rw [pbEncC_pbAuthRoleRevokePermissionReqC]
      isplitl [Hb']
      · iexact Hb'
      isplitl [Hcap']
      · iexact Hcap'
      ipureintro; exact (pbAuthRoleRevokePermissionReqC_marshals c).2 hm
    · wp_apply (wp_AppendFail l (DFrac.own 1) d2 d3 du s2 s3 us c b bs true Hl0)
        $$ [$Hf $HB2 $HB3 $unknownFields $HUs $Hb $Hcap] as %b' %err ⟨Hf, HB2, HB3, HU, HUs, -, -, %Herr⟩
      iapply HΦ
      isplitl
      · iunfold authRoleRevokePermissionReqFields at Hf
        icases Hf with ⟨Role, Key, RangeEnd⟩
        unfold authRoleRevokePermissionReqOwnC authRoleRevokePermissionReqOwnAt authRoleRevokePermissionReqOwnV
        iexists _
        iexists (etcdserverpb.AuthRoleRevokePermissionRequest.mk st c.role s2 s3 us
          _)
        isplitl [state Role Key RangeEnd HU sizeCache]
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
      iintro %He
      exact absurd (Herr He) hm

end proof

end EtcdGrove
end Perennial

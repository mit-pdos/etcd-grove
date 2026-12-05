/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DowngradeVersionTestRequest`** (#37 IRR step 1, 2026-12-04, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbDowngradeVersionTestReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbDowngradeVersionTestReqO`, each from the methods' proved specs
(`DowngradeVersionTestRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`downgradeVersionTestReqFresh` (`pbMsg`'s flag set to the size); the round trip `downgradeVersionTestReqDecodeC_enc`, the decoded size
bound `downgradeVersionTestReqDecodeC_size` (`PbDowngradeVersionTestRequestWire.lean`). Closed over the methods' proofs in
`PbDowngradeVersionTestRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbDowngradeVersionTestReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelReset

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
theorem downgradeVersionTestReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : DowngradeVersionTestReqC)
    (hu : ufWire downgradeVersionTestReqSchema c₀.uf) (hm : models_lab.pbcodec.utf8Valid c₀.ver = true)
    (he : bs = downgradeVersionTestReqEnc c₀) : downgradeVersionTestReqDecodeC bs = some c₀ := by
  subst he
  have hl := downgradeVersionTestReqEnc_length c₀
  exact downgradeVersionTestReqDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.DowngradeVersionTestRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbDowngradeVersionTestReqC_codecOk
    (wp_Size : DowngradeVersionTestRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : DowngradeVersionTestRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : DowngradeVersionTestRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : DowngradeVersionTestRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : DowngradeVersionTestRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : DowngradeVersionTestRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbDowngradeVersionTestReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbDowngradeVersionTestReqC_ty, pbDowngradeVersionTestReqC_roC, pbDowngradeVersionTestReqC_blank, pbDowngradeVersionTestReqC_size]
  refine ⟨by go_type_set, by go_type_set, downgradeVersionTestReqFresh,
    ⟨fun l c => downgradeVersionTestReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : DowngradeVersionTestReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : DowngradeVersionTestReqC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold downgradeVersionTestReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold downgradeVersionTestReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl hm)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : DowngradeVersionTestReqC)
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
  · intro l (c : DowngradeVersionTestReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : DowngradeVersionTestReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : downgradeVersionTestReqAny (GF := GF) l $$ [Hl]
    · unfold downgradeVersionTestReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : DowngradeVersionTestReqC, models_lab.pbcodec.utf8Valid c₀.ver = true →
        (pbDowngradeVersionTestReqC (GF := GF)).data.ufValid c₀ → bs = downgradeVersionTestReqEnc c₀ →
        downgradeVersionTestReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      downgradeVersionTestReqDecodeC_of_enc bs hbl c₀ ((pbDowngradeVersionTestReqC_ufValid c₀).1 hu) hm he
    cases hc : downgradeVersionTestReqDecodeC bs with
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
      · simp only [pbDowngradeVersionTestReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show downgradeVersionTestReqDecodeC bs = some c
        exact hc
      · have := downgradeVersionTestReqDecodeC_size hc
        show downgradeVersionTestReqSize c ≤ 2 * bs.length
        omega
      · exact (pbDowngradeVersionTestReqC_ufValid c).2 (downgradeVersionTestReqDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : DowngradeVersionTestReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire downgradeVersionTestReqSchema c.uf⌝ $$ [Hro]
    · iunfold downgradeVersionTestReqRoC at Hro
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
    · simp only [pbDowngradeVersionTestReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbDowngradeVersionTestReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbDowngradeVersionTestReqO_ownC : (pbDowngradeVersionTestReqO (GF := GF)).ownC = downgradeVersionTestReqOwnC := rfl
@[simp] theorem pbDowngradeVersionTestReqO_ownCFresh (l : Loc) (c : DowngradeVersionTestReqC) :
    (pbDowngradeVersionTestReqO (GF := GF)).ownCFresh l c = downgradeVersionTestReqOwnAt l c (cacheStore (downgradeVersionTestReqSize c)) := rfl
@[simp] theorem pbDowngradeVersionTestReqO_anyC : (pbDowngradeVersionTestReqO (GF := GF)).anyC = downgradeVersionTestReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.DowngradeVersionTestRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbDowngradeVersionTestReqC_ownedOk
    (wp_SizeOwned : DowngradeVersionTestRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : DowngradeVersionTestRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : DowngradeVersionTestRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : DowngradeVersionTestRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : DowngradeVersionTestRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : DowngradeVersionTestRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbDowngradeVersionTestReqC (GF := GF)) pbDowngradeVersionTestReqO := by
  unfold PbOwnedOk
  simp only [pbDowngradeVersionTestReqC_ty, pbDowngradeVersionTestReqC_blank, pbDowngradeVersionTestReqC_size, pbDowngradeVersionTestReqC_decC, pbDowngradeVersionTestReqO_ownC,
    pbDowngradeVersionTestReqO_ownCFresh, pbDowngradeVersionTestReqO_anyC, pbEncC_pbDowngradeVersionTestReqC]
  dsimp only [pbDowngradeVersionTestReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : DowngradeVersionTestReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.DowngradeVersionTestRequest) : IProp GF) ⊢ downgradeVersionTestReqAny l
    iintro H; unfold downgradeVersionTestReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : DowngradeVersionTestReqC); exact downgradeVersionTestReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : DowngradeVersionTestReqC); exact downgradeVersionTestReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : DowngradeVersionTestReqC)
    show downgradeVersionTestReqOwnC (GF := GF) l c ⊢ ⌜(pbDowngradeVersionTestReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := downgradeVersionTestReqOwnC_uf l c $$ H
    ipureintro; exact (pbDowngradeVersionTestReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : DowngradeVersionTestReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold downgradeVersionTestReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : DowngradeVersionTestReqC) hsz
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
  · intro l (c : DowngradeVersionTestReqC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold downgradeVersionTestReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold downgradeVersionTestReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, us, S⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : downgradeVersionTestReqFields (GF := GF) l (DFrac.own 1) c $$ [Ver]
    · unfold downgradeVersionTestReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0 hm)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbDowngradeVersionTestReqC]
    iframe Hb' Hcap' Hkp
    iunfold downgradeVersionTestReqFields at Hf
    icases Hf with Ver
    unfold downgradeVersionTestReqOwnAt downgradeVersionTestReqOwnV
    iexists (etcdserverpb.DowngradeVersionTestRequest.mk st c.ver us
      (cacheStore (downgradeVersionTestReqSize c)))
    isplitl [state Ver HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : DowngradeVersionTestReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : DowngradeVersionTestReqC)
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
    have hrt : ∀ c₀ : DowngradeVersionTestReqC, models_lab.pbcodec.utf8Valid c₀.ver = true →
        (pbDowngradeVersionTestReqC (GF := GF)).data.ufValid c₀ → bs = downgradeVersionTestReqEnc c₀ →
        downgradeVersionTestReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      downgradeVersionTestReqDecodeC_of_enc bs hbl c₀ ((pbDowngradeVersionTestReqC_ufValid c₀).1 hu) hm he
    cases hc : downgradeVersionTestReqDecodeC bs with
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
        · simp only [pbDowngradeVersionTestReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show downgradeVersionTestReqDecodeC bs = some c
          exact hc
        · have := downgradeVersionTestReqDecodeC_size hc
          show downgradeVersionTestReqSize c ≤ 2 * bs.length
          omega
        · exact (pbDowngradeVersionTestReqC_ufValid c).2 (downgradeVersionTestReqDecodeC_valid hc).1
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

end proof

end EtcdGrove
end Perennial

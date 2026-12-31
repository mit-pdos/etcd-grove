/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DowngradeRequest`** (#37 S4.3 batch I, 2026-12-04; `AuthenticateRequest`'s, its first string an enum): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbDowngradeReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbDowngradeReqO`, each from the methods' proved specs
(`DowngradeRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`downgradeReqFresh` (`pbMsg`'s flag set to the size); the round trip `downgradeReqDecodeC_enc`, the decoded size
bound `downgradeReqDecodeC_size` (`PbDowngradeRequestWire.lean`). Closed over the methods' proofs in
`PbDowngradeRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbDowngradeReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelReset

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
theorem downgradeReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : DowngradeReqC)
    (hu : ufWire downgradeReqSchema c₀.uf) (hm : downgradeReqStrOk c₀)
    (he : bs = downgradeReqEnc c₀) : downgradeReqDecodeC bs = some c₀ := by
  subst he
  have hl := downgradeReqEnc_length c₀
  exact downgradeReqDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.DowngradeRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbDowngradeReqC_codecOk
    (wp_Size : DowngradeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : DowngradeRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : DowngradeRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : DowngradeRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : DowngradeRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : DowngradeRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbDowngradeReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbDowngradeReqC_ty, pbDowngradeReqC_roC, pbDowngradeReqC_blank, pbDowngradeReqC_size]
  refine ⟨by go_type_set, by go_type_set, downgradeReqFresh,
    ⟨fun l c => downgradeReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : DowngradeReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : DowngradeReqC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold downgradeReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold downgradeReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl hm)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : DowngradeReqC)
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
  · intro l (c : DowngradeReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : DowngradeReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : downgradeReqAny (GF := GF) l $$ [Hl]
    · unfold downgradeReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : DowngradeReqC, downgradeReqStrOk c₀ →
        (pbDowngradeReqC (GF := GF)).data.ufValid c₀ → bs = downgradeReqEnc c₀ →
        downgradeReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      downgradeReqDecodeC_of_enc bs hbl c₀ ((pbDowngradeReqC_ufValid c₀).1 hu) hm he
    cases hc : downgradeReqDecodeC bs with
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
      · simp only [pbDowngradeReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show downgradeReqDecodeC bs = some c
        exact hc
      · have := downgradeReqDecodeC_size hc
        show downgradeReqSize c ≤ 2 * bs.length
        omega
      · exact (pbDowngradeReqC_ufValid c).2 (downgradeReqDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : DowngradeReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire downgradeReqSchema c.uf⌝ $$ [Hro]
    · iunfold downgradeReqRoC at Hro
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
    · simp only [pbDowngradeReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbDowngradeReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbDowngradeReqO_ownC : (pbDowngradeReqO (GF := GF)).ownC = downgradeReqOwnC := rfl
@[simp] theorem pbDowngradeReqO_ownCFresh (l : Loc) (c : DowngradeReqC) :
    (pbDowngradeReqO (GF := GF)).ownCFresh l c = downgradeReqOwnAt l c (cacheStore (downgradeReqSize c)) := rfl
@[simp] theorem pbDowngradeReqO_anyC : (pbDowngradeReqO (GF := GF)).anyC = downgradeReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.DowngradeRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbDowngradeReqC_ownedOk
    (wp_SizeOwned : DowngradeRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : DowngradeRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : DowngradeRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : DowngradeRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : DowngradeRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : DowngradeRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbDowngradeReqC (GF := GF)) pbDowngradeReqO := by
  unfold PbOwnedOk
  simp only [pbDowngradeReqC_ty, pbDowngradeReqC_blank, pbDowngradeReqC_size, pbDowngradeReqC_decC, pbDowngradeReqO_ownC,
    pbDowngradeReqO_ownCFresh, pbDowngradeReqO_anyC, pbEncC_pbDowngradeReqC]
  dsimp only [pbDowngradeReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : DowngradeReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.DowngradeRequest) : IProp GF) ⊢ downgradeReqAny l
    iintro H; unfold downgradeReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : DowngradeReqC); exact downgradeReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : DowngradeReqC); exact downgradeReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : DowngradeReqC)
    show downgradeReqOwnC (GF := GF) l c ⊢ ⌜(pbDowngradeReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := downgradeReqOwnC_uf l c $$ H
    ipureintro; exact (pbDowngradeReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : DowngradeReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold downgradeReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : DowngradeReqC) hsz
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
  · intro l (c : DowngradeReqC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold downgradeReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold downgradeReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX2, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, X2, us, S⟩
    simp only at hX1 hX2 Hsc
    subst hX1 hX2 Hsc
    iStructNamed Hl
    ihave Hf : downgradeReqFields (GF := GF) l (DFrac.own 1) c $$ [Action Version]
    · unfold downgradeReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0 hm)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbDowngradeReqC]
    iframe Hb' Hcap' Hkp
    iunfold downgradeReqFields at Hf
    icases Hf with ⟨Action, Version⟩
    unfold downgradeReqOwnAt downgradeReqOwnV
    iexists (etcdserverpb.DowngradeRequest.mk st c.action c.version us
      (cacheStore (downgradeReqSize c)))
    isplitl [state Action Version HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : DowngradeReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : DowngradeReqC)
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
    have hrt : ∀ c₀ : DowngradeReqC, downgradeReqStrOk c₀ →
        (pbDowngradeReqC (GF := GF)).data.ufValid c₀ → bs = downgradeReqEnc c₀ →
        downgradeReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      downgradeReqDecodeC_of_enc bs hbl c₀ ((pbDowngradeReqC_ufValid c₀).1 hu) hm he
    cases hc : downgradeReqDecodeC bs with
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
        · simp only [pbDowngradeReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show downgradeReqDecodeC bs = some c
          exact hc
        · have := downgradeReqDecodeC_size hc
          show downgradeReqSize c ≤ 2 * bs.length
          omega
        · exact (pbDowngradeReqC_ufValid c).2 (downgradeReqDecodeC_valid hc).1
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
/-- **`etcdserverpb.DowngradeRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
a nil error only for a content that marshals. -/
theorem pbDowngradeReqC_exactOk
    (wp_Size : DowngradeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : DowngradeRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : DowngradeRequest.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    PbExactOk (pbDowngradeReqC (GF := GF)) pbDowngradeReqO
      (fun c => (pbDowngradeReqC (GF := GF)).data.marshals ((pbDowngradeReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbDowngradeReqC_ty, pbDowngradeReqC_roC, pbDowngradeReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : DowngradeReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : DowngradeReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold downgradeReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold downgradeReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : DowngradeReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold downgradeReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold downgradeReqCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, Hr⟩
    iapply HΦ
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbDowngradeReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbDowngradeReqC_marshals c).2 hq
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : DowngradeReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold downgradeReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold downgradeReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold downgradeReqOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, hX2, Huf⟩ := Hvals
    rcases sv with ⟨st, X1, X2, us, S⟩
    simp only at hX1 hX2 Hsc
    subst hX1 hX2 Hsc
    iStructNamed Hl
    ihave Hf : downgradeReqFields (GF := GF) l (DFrac.own 1) c $$ [Action Version]
    · unfold downgradeReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' %err ⟨Hf, HU, HUs, Hr⟩
    iapply HΦ
    isplitr [Hr]
    · iunfold downgradeReqFields at Hf
      icases Hf with ⟨Action, Version⟩
      unfold downgradeReqOwnC downgradeReqOwnAt downgradeReqOwnV
      iexists _
      iexists (etcdserverpb.DowngradeRequest.mk st c.action c.version us _)
      isplitl [state Action Version HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, Huf⟩
      ipureintro; rfl
    iintro %He
    ihave ⟨Hb', Hcap', %hq⟩ := Hr $$ %He
    rw [pbEncC_pbDowngradeReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact (pbDowngradeReqC_marshals c).2 hq

end proof

end EtcdGrove
end Perennial

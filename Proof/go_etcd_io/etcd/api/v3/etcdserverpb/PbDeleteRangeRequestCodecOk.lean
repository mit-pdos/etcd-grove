/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DeleteRangeRequest`** (#37 S4.3, 2026-12-03, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbDelRangeReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbDelRangeReqO`, each from the methods' proved specs
(`DeleteRangeRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`delRangeReqFresh` (`pbMsg`'s flag set to the size); the round trip `delRangeReqDecodeC_enc`, the decoded size
bound `delRangeReqDecodeC_size` (`PbDeleteRangeRequestWire.lean`). Closed over the methods' proofs in
`PbDeleteRangeRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbDelRangeReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelReset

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
theorem delRangeReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : DelRangeReqC)
    (hu : ufWire delRangeReqSchema c₀.uf) (he : bs = delRangeReqEnc c₀) : delRangeReqDecodeC bs = some c₀ := by
  subst he
  have hl := delRangeReqEnc_length c₀
  have h1 := delRangeReqSize_key_le c₀
  have h2 := delRangeReqSize_rangeEnd_le c₀
  exact delRangeReqDecodeC_enc c₀ hu (by omega) (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.DeleteRangeRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbDelRangeReqC_codecOk
    (wp_Size : DeleteRangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : DeleteRangeRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : DeleteRangeRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : DeleteRangeRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : DeleteRangeRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : DeleteRangeRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbDelRangeReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbDelRangeReqC_ty, pbDelRangeReqC_roC, pbDelRangeReqC_blank, pbDelRangeReqC_size]
  refine ⟨by go_type_set, by go_type_set, delRangeReqFresh,
    ⟨fun l c => delRangeReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : DelRangeReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : DelRangeReqC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold delRangeReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold delRangeReqCells at Hc
    icases Hc with ⟨%s1, %s2, #Hf, #HB1, #HB2⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 us c b bs true Hl)
      $$ [$Hf $HB1 $HB2 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : DelRangeReqC)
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
  · intro l (c : DelRangeReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : DelRangeReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : delRangeReqAny (GF := GF) l $$ [Hl]
    · unfold delRangeReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : DelRangeReqC, (pbDelRangeReqC (GF := GF)).data.ufValid c₀ → bs = delRangeReqEnc c₀ →
        delRangeReqDecodeC bs = some c₀ := fun c₀ hu he =>
      delRangeReqDecodeC_of_enc bs hbl c₀ ((pbDelRangeReqC_ufValid c₀).1 hu) he
    cases hc : delRangeReqDecodeC bs with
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
      · simp only [pbDelRangeReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show delRangeReqDecodeC bs = some c
        exact hc
      · have := delRangeReqDecodeC_size hc
        show delRangeReqSize c ≤ 2 * bs.length
        omega
      · exact (pbDelRangeReqC_ufValid c).2 (delRangeReqDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : DelRangeReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire delRangeReqSchema c.uf⌝ $$ [Hro]
    · iunfold delRangeReqRoC at Hro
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
    · simp only [pbDelRangeReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbDelRangeReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbDelRangeReqO_ownC : (pbDelRangeReqO (GF := GF)).ownC = delRangeReqOwnC := rfl
@[simp] theorem pbDelRangeReqO_ownCFresh (l : Loc) (c : DelRangeReqC) :
    (pbDelRangeReqO (GF := GF)).ownCFresh l c = delRangeReqOwnAt l c (cacheStore (delRangeReqSize c)) := rfl
@[simp] theorem pbDelRangeReqO_anyC : (pbDelRangeReqO (GF := GF)).anyC = delRangeReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.DeleteRangeRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbDelRangeReqC_ownedOk
    (wp_SizeOwned : DeleteRangeRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : DeleteRangeRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : DeleteRangeRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : DeleteRangeRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : DeleteRangeRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : DeleteRangeRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbDelRangeReqC (GF := GF)) pbDelRangeReqO := by
  unfold PbOwnedOk
  simp only [pbDelRangeReqC_ty, pbDelRangeReqC_blank, pbDelRangeReqC_size, pbDelRangeReqC_decC, pbDelRangeReqO_ownC,
    pbDelRangeReqO_ownCFresh, pbDelRangeReqO_anyC, pbEncC_pbDelRangeReqC]
  dsimp only [pbDelRangeReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : DelRangeReqC) E; exact pbOwned_dec_of_ent (delRangeReqDecC_own l c) E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.DeleteRangeRequest) : IProp GF) ⊢ delRangeReqAny l
    iintro H; unfold delRangeReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : DelRangeReqC); exact delRangeReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : DelRangeReqC); exact delRangeReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : DelRangeReqC)
    show delRangeReqOwnC (GF := GF) l c ⊢ ⌜(pbDelRangeReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := delRangeReqOwnC_uf l c $$ H
    ipureintro; exact (pbDelRangeReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : DelRangeReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold delRangeReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : DelRangeReqC) hsz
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
  · intro l (c : DelRangeReqC) b bs _ _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold delRangeReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold delRangeReqOwnV at Hv
    icases Hv with ⟨⟨%d1, HB1⟩, ⟨%d2, HB2⟩, ⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX3, Huf⟩ := Hvals
    rcases sv with ⟨st, s1, s2, X3, us, S⟩
    simp only at hX3 Hsc
    subst hX3 Hsc
    iStructNamed Hl
    ihave Hf : delRangeReqFields (GF := GF) l (DFrac.own 1) s1 s2 c $$ [Key RangeEnd PrevKv]
    · unfold delRangeReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d1 d2 du s1 s2 us c b bs true Hl0)
      $$ [$Hf $HB1 $HB2 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HB1, HB2, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbDelRangeReqC]
    iframe Hb' Hcap' Hkp
    iunfold delRangeReqFields at Hf
    icases Hf with ⟨Key, RangeEnd, PrevKv⟩
    unfold delRangeReqOwnAt delRangeReqOwnV
    iexists (etcdserverpb.DeleteRangeRequest.mk st s1 s2 c.prevKv us
      (cacheStore (delRangeReqSize c)))
    isplitl [state Key RangeEnd PrevKv HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HB1]
      · iexists d1; iexact HB1
      isplitl [HB2]
      · iexists d2; iexact HB2
      isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : DelRangeReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : DelRangeReqC)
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
    have hrt : ∀ c₀ : DelRangeReqC, (pbDelRangeReqC (GF := GF)).data.ufValid c₀ → bs = delRangeReqEnc c₀ →
        delRangeReqDecodeC bs = some c₀ := fun c₀ hu he =>
      delRangeReqDecodeC_of_enc bs hbl c₀ ((pbDelRangeReqC_ufValid c₀).1 hu) he
    cases hc : delRangeReqDecodeC bs with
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
        · simp only [pbDelRangeReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show delRangeReqDecodeC bs = some c
          exact hc
        · have := delRangeReqDecodeC_size hc
          show delRangeReqSize c ≤ 2 * bs.length
          omega
        · exact (pbDelRangeReqC_ufValid c).2 (delRangeReqDecodeC_uf hc)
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
/-- **`etcdserverpb.DeleteRangeRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
every content marshals. -/
theorem pbDelRangeReqC_exactOk
    (wp_Size : DeleteRangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : DeleteRangeRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : DeleteRangeRequest.PbModelAppend.spec (GF := GF) (hG := hG)) :
    PbExactOk (pbDelRangeReqC (GF := GF)) pbDelRangeReqO
      (fun c => (pbDelRangeReqC (GF := GF)).data.marshals ((pbDelRangeReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbDelRangeReqC_ty, pbDelRangeReqC_roC, pbDelRangeReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : DelRangeReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : DelRangeReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold delRangeReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold delRangeReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : DelRangeReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold delRangeReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold delRangeReqCells at Hc
    icases Hc with ⟨%s1, %s2, #Hf, #HB1, #HB2⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 us c b bs true Hl)
      $$ [$Hf $HB1 $HB2 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', -⟩
    iapply HΦ
    iintro -
    rw [pbEncC_pbDelRangeReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : DelRangeReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold delRangeReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold delRangeReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold delRangeReqOwnV at Hv
    icases Hv with ⟨⟨%d1, HB1⟩, ⟨%d2, HB2⟩, ⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX3, Huf⟩ := Hvals
    rcases sv with ⟨st, s1, s2, X3, us, S⟩
    simp only at hX3 Hsc
    subst hX3 Hsc
    iStructNamed Hl
    ihave Hf : delRangeReqFields (GF := GF) l (DFrac.own 1) s1 s2 c $$ [Key RangeEnd PrevKv]
    · unfold delRangeReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d1 d2 du s1 s2 us c b bs true Hl0)
      $$ [$Hf $HB1 $HB2 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HB1, HB2, HU, HUs, Hb', Hcap', -⟩
    iapply HΦ
    isplitr [Hb' Hcap']
    · iunfold delRangeReqFields at Hf
      icases Hf with ⟨Key, RangeEnd, PrevKv⟩
      unfold delRangeReqOwnC delRangeReqOwnAt delRangeReqOwnV
      iexists _
      iexists (etcdserverpb.DeleteRangeRequest.mk st s1 s2 c.prevKv us
        _)
      isplitl [state Key RangeEnd PrevKv HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB1]
        · iexists d1; iexact HB1
        isplitl [HB2]
        · iexists d2; iexact HB2
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, Huf⟩
      ipureintro; rfl
    iintro -
    rw [pbEncC_pbDelRangeReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.PutRequest`** (#37 S4.1, 2026-12-03): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbPutReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbPutReqO`, each from the methods' proved specs
(`PutRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`putReqFresh` (`pbMsg`'s flag set to the size); the round trip `putReqDecodeC_enc`, the decoded size
bound `putReqDecodeC_size` (`PbPutRequestWire.lean`). Closed over the methods' proofs in
`PbPutRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbPutReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelReset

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
theorem putReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : PutReqC)
    (hu : ufWire putReqSchema c₀.uf) (he : bs = putReqEnc c₀) : putReqDecodeC bs = some c₀ := by
  subst he
  have hl := putReqEnc_length c₀
  have hk := putReqSize_key_le c₀
  have hv := putReqSize_value_le c₀
  exact putReqDecodeC_enc c₀ hu (by omega) (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.PutRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbPutReqC_codecOk
    (wp_Size : PutRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : PutRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : PutRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : PutRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : PutRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : PutRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbPutReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbPutReqC_ty, pbPutReqC_roC, pbPutReqC_blank, pbPutReqC_size]
  refine ⟨by go_type_set, by go_type_set, putReqFresh,
    ⟨fun l c => putReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : PutReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : PutReqC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold putReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold putReqCells at Hc
    icases Hc with ⟨%ks, %vs, #Hf, #Hks, #Hvs⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard ks vs us c b bs true Hl)
      $$ [$Hf $Hks $Hvs $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : PutReqC)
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
  · intro l (c : PutReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : PutReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : putReqAny (GF := GF) l $$ [Hl]
    · unfold putReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : PutReqC, (pbPutReqC (GF := GF)).data.ufValid c₀ → bs = putReqEnc c₀ →
        putReqDecodeC bs = some c₀ := fun c₀ hu he =>
      putReqDecodeC_of_enc bs hbl c₀ ((pbPutReqC_ufValid c₀).1 hu) he
    cases hc : putReqDecodeC bs with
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
      · simp only [pbPutReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show putReqDecode bs = some c.model
        unfold putReqDecode; rw [hc]; rfl
      · have := putReqDecodeC_size hc
        show putReqSize c ≤ 2 * bs.length
        omega
      · exact (pbPutReqC_ufValid c).2 (putReqDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : PutReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire putReqSchema c.uf⌝ $$ [Hro]
    · iunfold putReqRoC at Hro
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
    · simp only [pbPutReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbPutReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbPutReqO_ownC : (pbPutReqO (GF := GF)).ownC = putReqOwnC := rfl
@[simp] theorem pbPutReqO_ownCFresh (l : Loc) (c : PutReqC) :
    (pbPutReqO (GF := GF)).ownCFresh l c = putReqOwnAt l c (cacheStore (putReqSize c)) := rfl
@[simp] theorem pbPutReqO_anyC : (pbPutReqO (GF := GF)).anyC = putReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.PutRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbPutReqC_ownedOk
    (wp_SizeOwned : PutRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : PutRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : PutRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : PutRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : PutRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : PutRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbPutReqC (GF := GF)) pbPutReqO := by
  unfold PbOwnedOk
  simp only [pbPutReqC_ty, pbPutReqC_blank, pbPutReqC_size, pbPutReqC_decC, pbPutReqO_ownC,
    pbPutReqO_ownCFresh, pbPutReqO_anyC, pbEncC_pbPutReqC]
  dsimp only [pbPutReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : PutReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.PutRequest) : IProp GF) ⊢ putReqAny l
    iintro H; unfold putReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : PutReqC); exact putReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : PutReqC); exact putReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : PutReqC)
    show putReqOwnC (GF := GF) l c ⊢ ⌜(pbPutReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := putReqOwnC_uf l c $$ H
    ipureintro; exact (pbPutReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : PutReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold putReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : PutReqC) hsz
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
  · intro l (c : PutReqC) b bs _ _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold putReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold putReqOwnV at Hv
    icases Hv with ⟨⟨%dk, Hk⟩, ⟨%dv, Hvv⟩, ⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hL, hP, hI, hJ, Huf⟩ := Hvals
    rcases sv with ⟨st, ks, vs, L, P, I, J, us, S⟩
    simp only at hL hP hI hJ Hsc
    subst hL hP hI hJ Hsc
    iStructNamed Hl
    ihave Hf : putReqFields (GF := GF) l (DFrac.own 1) ks vs c $$ [Key Value Lease PrevKv IgnoreValue IgnoreLease]
    · unfold putReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) dk dv du ks vs us c b bs true Hl0)
      $$ [$Hf $Hk $Hvv $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, Hk, Hvv, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbPutReqC]
    iframe Hb' Hcap' Hkp
    iunfold putReqFields at Hf
    icases Hf with ⟨Key, Value, Lease, PrevKv, IgnoreValue, IgnoreLease⟩
    unfold putReqOwnAt putReqOwnV
    iexists (etcdserverpb.PutRequest.mk st ks vs c.lease c.prevKv c.ignoreValue c.ignoreLease us
      (cacheStore (putReqSize c)))
    isplitl [state Key Value Lease PrevKv IgnoreValue IgnoreLease HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [Hk]
      · iexists dk; iexact Hk
      isplitl [Hvv]
      · iexists dv; iexact Hvv
      isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : PutReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : PutReqC)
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
    have hrt : ∀ c₀ : PutReqC, (pbPutReqC (GF := GF)).data.ufValid c₀ → bs = putReqEnc c₀ →
        putReqDecodeC bs = some c₀ := fun c₀ hu he =>
      putReqDecodeC_of_enc bs hbl c₀ ((pbPutReqC_ufValid c₀).1 hu) he
    cases hc : putReqDecodeC bs with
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
        · simp only [pbPutReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show putReqDecode bs = some c.model
          unfold putReqDecode; rw [hc]; rfl
        · have := putReqDecodeC_size hc
          show putReqSize c ≤ 2 * bs.length
          omega
        · exact (pbPutReqC_ufValid c).2 (putReqDecodeC_uf hc)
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
/-- **`etcdserverpb.PutRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
every content marshals. -/
theorem pbPutReqC_exactOk
    (wp_Size : PutRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : PutRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : PutRequest.PbModelAppend.spec (GF := GF) (hG := hG)) :
    PbExactOk (pbPutReqC (GF := GF)) pbPutReqO
      (fun c => (pbPutReqC (GF := GF)).data.marshals ((pbPutReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbPutReqC_ty, pbPutReqC_roC, pbPutReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : PutReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : PutReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold putReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold putReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : PutReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold putReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold putReqCells at Hc
    icases Hc with ⟨%ks, %vs, #Hf, #Hks, #Hvs⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard ks vs us c b bs true Hl)
      $$ [$Hf $Hks $Hvs $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', -⟩
    iapply HΦ
    iintro -
    rw [pbEncC_pbPutReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : PutReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold putReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold putReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold putReqOwnV at Hv
    icases Hv with ⟨⟨%dk, Hk⟩, ⟨%dv, Hvv⟩, ⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hL, hP, hI, hJ, Huf⟩ := Hvals
    rcases sv with ⟨st, ks, vs, L, P, I, J, us, S⟩
    simp only at hL hP hI hJ Hsc
    subst hL hP hI hJ Hsc
    iStructNamed Hl
    ihave Hf : putReqFields (GF := GF) l (DFrac.own 1) ks vs c $$ [Key Value Lease PrevKv IgnoreValue IgnoreLease]
    · unfold putReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) dk dv du ks vs us c b bs true Hl0)
      $$ [$Hf $Hk $Hvv $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, Hk, Hvv, HU, HUs, Hb', Hcap', -⟩
    iapply HΦ
    isplitr [Hb' Hcap']
    · iunfold putReqFields at Hf
      icases Hf with ⟨Key, Value, Lease, PrevKv, IgnoreValue, IgnoreLease⟩
      unfold putReqOwnC putReqOwnAt putReqOwnV
      iexists _
      iexists (etcdserverpb.PutRequest.mk st ks vs c.lease c.prevKv c.ignoreValue c.ignoreLease us _)
      isplitl [state Key Value Lease PrevKv IgnoreValue IgnoreLease HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [Hk]
        · iexists dk; iexact Hk
        isplitl [Hvv]
        · iexists dv; iexact Hvv
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      ipureintro; rfl
    iintro -
    rw [pbEncC_pbPutReqC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

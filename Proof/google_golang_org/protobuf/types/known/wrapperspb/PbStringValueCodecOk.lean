/-
**`PbCodecOk` and `PbOwnedOk` at `wrapperspb.StringValue`** (#37 S4.3, 2026-12-04, pb37-h-s43p: QuePaxa's `DecideResponse.ClientBatch.SingleMessage` files renamed, themselves `etcdserverpb.AuthRoleAddRequest`'s, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbStrValC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbStrValO`, each from the methods' proved specs
(`StringValue__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`strValFresh` (`pbMsg`'s flag set to the size); the round trip `strValDecodeC_enc`, the decoded size
bound `strValDecodeC_size` (`PbStringValueWire.lean`). Closed over the methods' proofs in
`PbStringValueCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbStrValC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelSize
public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelAppend
public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelIsInit
public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelIsNil
public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelUnmarshal
public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelClone
public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelReset

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb WrappersPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.protobuf.types.known.wrapperspb.Assumptions]
-- (unlike etcd's message packages, `wrapperspb` imports neither grpc nor `proto`: `PbCodecOk`'s
-- `typeSetContains` clauses need `proto`'s interface types' assumptions directly)
variable [proto_sem : google_golang_org.protobuf.proto.Assumptions]

/-- The round trip at the bytes `Unmarshal` reads: an encoding with valid unknown fields, of bytes below
`2^63`, decodes back to its content. -/
theorem strValDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : StrValC)
    (hu : ufWire strValSchema c₀.uf) (hm : models_lab.pbcodec.utf8Valid c₀.value = true)
    (he : bs = strValEnc c₀) : strValDecodeC bs = some c₀ := by
  subst he
  have hl := strValEnc_length c₀
  exact strValDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`wrapperspb.StringValue`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbStrValC_codecOk
    (wp_Size : StringValue.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : StringValue.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : StringValue.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : StringValue.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : StringValue.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : StringValue.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbStrValC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbStrValC_ty, pbStrValC_roC, pbStrValC_blank, pbStrValC_size]
  refine ⟨by go_type_set, by go_type_set, strValFresh,
    ⟨fun l c => strValFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : StrValC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : StrValC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold strValRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold strValCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl hm)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : StrValC)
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
  · intro l (c : StrValC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : StrValC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : strValAny (GF := GF) l $$ [Hl]
    · unfold strValAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : StrValC, models_lab.pbcodec.utf8Valid c₀.value = true →
        (pbStrValC (GF := GF)).data.ufValid c₀ → bs = strValEnc c₀ →
        strValDecodeC bs = some c₀ := fun c₀ hm hu he =>
      strValDecodeC_of_enc bs hbl c₀ ((pbStrValC_ufValid c₀).1 hu) hm he
    cases hc : strValDecodeC bs with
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
      · simp only [pbStrValC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show strValDecodeC bs = some c
        exact hc
      · have := strValDecodeC_size hc
        show strValSize c ≤ 2 * bs.length
        omega
      · exact (pbStrValC_ufValid c).2 (strValDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : StrValC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire strValSchema c.uf⌝ $$ [Hro]
    · iunfold strValRoC at Hro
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
    · simp only [pbStrValC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbStrValC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbStrValO_ownC : (pbStrValO (GF := GF)).ownC = strValOwnC := rfl
@[simp] theorem pbStrValO_ownCFresh (l : Loc) (c : StrValC) :
    (pbStrValO (GF := GF)).ownCFresh l c = strValOwnAt l c (cacheStore (strValSize c)) := rfl
@[simp] theorem pbStrValO_anyC : (pbStrValO (GF := GF)).anyC = strValAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`wrapperspb.StringValue`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbStrValC_ownedOk
    (wp_SizeOwned : StringValue.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : StringValue.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : StringValue.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : StringValue.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : StringValue.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : StringValue.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbStrValC (GF := GF)) pbStrValO := by
  unfold PbOwnedOk
  simp only [pbStrValC_ty, pbStrValC_blank, pbStrValC_size, pbStrValC_decC, pbStrValO_ownC,
    pbStrValO_ownCFresh, pbStrValO_anyC, pbEncC_pbStrValC]
  dsimp only [pbStrValO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : StrValC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val wrapperspb.StringValue) : IProp GF) ⊢ strValAny l
    iintro H; unfold strValAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : StrValC); exact strValOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : StrValC); exact strValOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : StrValC)
    show strValOwnC (GF := GF) l c ⊢ ⌜(pbStrValC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := strValOwnC_uf l c $$ H
    ipureintro; exact (pbStrValC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : StrValC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold strValOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : StrValC) hsz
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
  · intro l (c : StrValC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold strValOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold strValOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, S, us, X1⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : strValFields (GF := GF) l (DFrac.own 1) c $$ [Value]
    · unfold strValFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0 hm)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbStrValC]
    iframe Hb' Hcap' Hkp
    iunfold strValFields at Hf
    icases Hf with Value
    unfold strValOwnAt strValOwnV
    iexists (wrapperspb.StringValue.mk st c.value us (cacheStore (strValSize c)))
    isplitl [state Value HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : StrValC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : StrValC)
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
    have hrt : ∀ c₀ : StrValC, models_lab.pbcodec.utf8Valid c₀.value = true →
        (pbStrValC (GF := GF)).data.ufValid c₀ → bs = strValEnc c₀ →
        strValDecodeC bs = some c₀ := fun c₀ hm hu he =>
      strValDecodeC_of_enc bs hbl c₀ ((pbStrValC_ufValid c₀).1 hu) hm he
    cases hc : strValDecodeC bs with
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
        · simp only [pbStrValC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show strValDecodeC bs = some c
          exact hc
        · have := strValDecodeC_size hc
          show strValSize c ≤ 2 * bs.length
          omega
        · exact (pbStrValC_ufValid c).2 (strValDecodeC_valid hc).1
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
/-- **`wrapperspb.StringValue`'s generated marshal writes the content's encoding at every size** (`PbExactOk`);
a nil error only for a content that marshals. -/
theorem pbStrValC_exactOk
    (wp_Size : StringValue.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : StringValue.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : StringValue.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_AppendFail : StringValue.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    PbExactOk (pbStrValC (GF := GF)) pbStrValO
      (fun c => (pbStrValC (GF := GF)).data.marshals ((pbStrValC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbStrValC_ty, pbStrValC_roC, pbStrValO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : StrValC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : StrValC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold strValOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold strValOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : StrValC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold strValRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold strValCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    by_cases hm : models_lab.pbcodec.utf8Valid c.value = true
    · wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl hm)
        $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', -⟩
      iapply HΦ
      iintro -
      rw [pbEncC_pbStrValC]
      isplitl [Hb']
      · iexact Hb'
      isplitl [Hcap']
      · iexact Hcap'
      ipureintro; exact (pbStrValC_marshals c).2 hm
    · wp_apply (wp_AppendFail l DFrac.discard DFrac.discard us c b bs true Hl)
        $$ [$Hf $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, %Herr⟩
      iapply HΦ
      iintro %He
      exact absurd (Herr He) hm
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : StrValC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold strValOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold strValOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold strValOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, S, us, X1⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : strValFields (GF := GF) l (DFrac.own 1) c $$ [Value]
    · unfold strValFields; iframe
    by_cases hm : models_lab.pbcodec.utf8Valid c.value = true
    · wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0 hm)
        $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', -⟩
      iapply HΦ
      isplitr [Hb' Hcap']
      · iunfold strValFields at Hf
        icases Hf with Value
        unfold strValOwnC strValOwnAt strValOwnV
        iexists _
        iexists (wrapperspb.StringValue.mk st c.value us
          _)
        isplitl [state Value HU sizeCache]
        · iapply typedPointsto_combine _ _ _ Hl0
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitl
        · isplitl [HUs]
          · iexists du; iexact HUs
          ipureintro; exact ⟨rfl, Huf⟩
        ipureintro; rfl
      iintro -
      rw [pbEncC_pbStrValC]
      isplitl [Hb']
      · iexact Hb'
      isplitl [Hcap']
      · iexact Hcap'
      ipureintro; exact (pbStrValC_marshals c).2 hm
    · wp_apply (wp_AppendFail l (DFrac.own 1) du us c b bs true Hl0)
        $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' %err ⟨Hf, HU, HUs, -, -, %Herr⟩
      iapply HΦ
      isplitl
      · iunfold strValFields at Hf
        icases Hf with Value
        unfold strValOwnC strValOwnAt strValOwnV
        iexists _
        iexists (wrapperspb.StringValue.mk st c.value us
          _)
        isplitl [state Value HU sizeCache]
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

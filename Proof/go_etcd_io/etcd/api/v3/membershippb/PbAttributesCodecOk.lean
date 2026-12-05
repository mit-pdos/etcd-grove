/-
**`PbCodecOk` and `PbOwnedOk` at `membershippb.Attributes`** (#37 IRR step 1, 2026-12-04, `etcdserverpb.Member`'s files without `ID`, `ClientURLs` and `IsLearner`): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbAttrsC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbAttrsO`, each from the methods' proved specs
(`Attributes__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`attrsFresh` (`pbMsg`'s flag set to the size); the round trip `attrsDecodeC_enc`, the decoded size
bound `attrsDecodeC_size` (`PbAttributesWire.lean`). Closed over the methods' proofs in
`PbAttributesCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbAttrsC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelReset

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
theorem attrsDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : AttrsC)
    (hu : ufWire attrsSchema c₀.uf) (hm : attrsStrValid c₀)
    (he : bs = attrsEnc c₀) : attrsDecodeC bs = some c₀ := by
  subst he
  have hl := attrsEnc_length c₀
  exact attrsDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`membershippb.Attributes`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbAttrsC_codecOk
    (wp_Size : Attributes.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : Attributes.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : Attributes.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : Attributes.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : Attributes.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : Attributes.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbAttrsC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbAttrsC_ty, pbAttrsC_roC, pbAttrsC_blank, pbAttrsC_size]
  refine ⟨by go_type_set, by go_type_set, attrsFresh,
    ⟨fun l c => attrsFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : AttrsC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : AttrsC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold attrsRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold attrsCells at Hc
    icases Hc with ⟨%s1, #Hf, #HS1⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard s1 us c b bs true Hl hm)
      $$ [$Hf $HS1 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : AttrsC)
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
  · intro l (c : AttrsC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : AttrsC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : attrsAny (GF := GF) l $$ [Hl]
    · unfold attrsAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : AttrsC, attrsStrValid c₀ →
        (pbAttrsC (GF := GF)).data.ufValid c₀ → bs = attrsEnc c₀ →
        attrsDecodeC bs = some c₀ := fun c₀ hm hu he =>
      attrsDecodeC_of_enc bs hbl c₀ ((pbAttrsC_ufValid c₀).1 hu) hm he
    cases hc : attrsDecodeC bs with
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
      · simp only [pbAttrsC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show attrsDecodeC bs = some c
        exact hc
      · have := attrsDecodeC_size hc
        show attrsSize c ≤ 2 * bs.length
        omega
      · exact (pbAttrsC_ufValid c).2 (attrsDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : AttrsC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire attrsSchema c.uf⌝ $$ [Hro]
    · iunfold attrsRoC at Hro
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
    · simp only [pbAttrsC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbAttrsC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbAttrsO_ownC : (pbAttrsO (GF := GF)).ownC = attrsOwnC := rfl
@[simp] theorem pbAttrsO_ownCFresh (l : Loc) (c : AttrsC) :
    (pbAttrsO (GF := GF)).ownCFresh l c = attrsOwnAt l c (cacheStore (attrsSize c)) := rfl
@[simp] theorem pbAttrsO_anyC : (pbAttrsO (GF := GF)).anyC = attrsAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`membershippb.Attributes`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbAttrsC_ownedOk
    (wp_SizeOwned : Attributes.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : Attributes.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : Attributes.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : Attributes.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : Attributes.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : Attributes.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbAttrsC (GF := GF)) pbAttrsO := by
  unfold PbOwnedOk
  simp only [pbAttrsC_ty, pbAttrsC_blank, pbAttrsC_size, pbAttrsC_decC, pbAttrsO_ownC,
    pbAttrsO_ownCFresh, pbAttrsO_anyC, pbEncC_pbAttrsC]
  dsimp only [pbAttrsO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : AttrsC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val membershippb.Attributes) : IProp GF) ⊢ attrsAny l
    iintro H; unfold attrsAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : AttrsC); exact attrsOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : AttrsC); exact attrsOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : AttrsC)
    show attrsOwnC (GF := GF) l c ⊢ ⌜(pbAttrsC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := attrsOwnC_uf l c $$ H
    ipureintro; exact (pbAttrsC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : AttrsC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold attrsOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : AttrsC) hsz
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
  · intro l (c : AttrsC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold attrsOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold attrsOwnV at Hv
    icases Hv with ⟨⟨%d1, HS1⟩, ⟨%du, HUs⟩, %Hvals⟩
    obtain ⟨hX2, Huf⟩ := Hvals
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases sv with ⟨st, NM, IDS, us, S⟩
    simp only at Hsc hX2
    subst Hsc hX2
    iStructNamed Hl
    ihave Hf : attrsFields (GF := GF) l (DFrac.own 1) IDS c $$ [Name ClientUrls]
    · unfold attrsFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d1 du IDS us c b bs true Hl0 hm)
      $$ [$Hf $HS1 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HS1, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbAttrsC]
    iframe Hb' Hcap' Hkp
    iunfold attrsFields at Hf
    icases Hf with ⟨Name, ClientUrls⟩
    unfold attrsOwnAt attrsOwnV
    iexists (membershippb.Attributes.mk st c.name IDS us (cacheStore (attrsSize c)))
    isplitl [state Name ClientUrls HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HS1]
      · iexists d1; iexact HS1
      isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : AttrsC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : AttrsC)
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
    have hrt : ∀ c₀ : AttrsC, attrsStrValid c₀ →
        (pbAttrsC (GF := GF)).data.ufValid c₀ → bs = attrsEnc c₀ →
        attrsDecodeC bs = some c₀ := fun c₀ hm hu he =>
      attrsDecodeC_of_enc bs hbl c₀ ((pbAttrsC_ufValid c₀).1 hu) hm he
    cases hc : attrsDecodeC bs with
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
        · simp only [pbAttrsC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show attrsDecodeC bs = some c
          exact hc
        · have := attrsDecodeC_size hc
          show attrsSize c ≤ 2 * bs.length
          omega
        · exact (pbAttrsC_ufValid c).2 (attrsDecodeC_valid hc).1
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

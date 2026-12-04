/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.Member`** (#37 S4.3 batch H, 2026-12-04, `MemberUpdateRequest`'s files with `Name`, `ClientURLs` and `IsLearner` added, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbMemberC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbMemberO`, each from the methods' proved specs
(`Member__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`memberFresh` (`pbMsg`'s flag set to the size); the round trip `memberDecodeC_enc`, the decoded size
bound `memberDecodeC_size` (`PbMemberWire.lean`). Closed over the methods' proofs in
`PbMemberCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbMemberC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelReset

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
theorem memberDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : MemberC)
    (hu : ufWire memberSchema c₀.uf) (hm : memberStrValid c₀)
    (he : bs = memberEnc c₀) : memberDecodeC bs = some c₀ := by
  subst he
  have hl := memberEnc_length c₀
  exact memberDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.Member`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbMemberC_codecOk
    (wp_Size : Member.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : Member.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : Member.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : Member.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : Member.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : Member.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbMemberC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbMemberC_ty, pbMemberC_roC, pbMemberC_blank, pbMemberC_size]
  refine ⟨by go_type_set, by go_type_set, memberFresh,
    ⟨fun l c => memberFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : MemberC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : MemberC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold memberRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold memberCells at Hc
    icases Hc with ⟨%s1, %s2, #Hf, #HS1, #HS2⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard DFrac.discard s1 s2 us c b bs true Hl hm)
      $$ [$Hf $HS1 $HS2 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : MemberC)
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
  · intro l (c : MemberC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : MemberC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : memberAny (GF := GF) l $$ [Hl]
    · unfold memberAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : MemberC, memberStrValid c₀ →
        (pbMemberC (GF := GF)).data.ufValid c₀ → bs = memberEnc c₀ →
        memberDecodeC bs = some c₀ := fun c₀ hm hu he =>
      memberDecodeC_of_enc bs hbl c₀ ((pbMemberC_ufValid c₀).1 hu) hm he
    cases hc : memberDecodeC bs with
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
      · simp only [pbMemberC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show memberDecodeC bs = some c
        exact hc
      · have := memberDecodeC_size hc
        show memberSize c ≤ 2 * bs.length
        omega
      · exact (pbMemberC_ufValid c).2 (memberDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : MemberC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire memberSchema c.uf⌝ $$ [Hro]
    · iunfold memberRoC at Hro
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
    · simp only [pbMemberC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbMemberC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbMemberO_ownC : (pbMemberO (GF := GF)).ownC = memberOwnC := rfl
@[simp] theorem pbMemberO_ownCFresh (l : Loc) (c : MemberC) :
    (pbMemberO (GF := GF)).ownCFresh l c = memberOwnAt l c (cacheStore (memberSize c)) := rfl
@[simp] theorem pbMemberO_anyC : (pbMemberO (GF := GF)).anyC = memberAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.Member`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbMemberC_ownedOk
    (wp_SizeOwned : Member.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : Member.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : Member.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : Member.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : Member.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : Member.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbMemberC (GF := GF)) pbMemberO := by
  unfold PbOwnedOk
  simp only [pbMemberC_ty, pbMemberC_blank, pbMemberC_size, pbMemberC_decC, pbMemberO_ownC,
    pbMemberO_ownCFresh, pbMemberO_anyC, pbEncC_pbMemberC]
  dsimp only [pbMemberO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : MemberC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.Member) : IProp GF) ⊢ memberAny l
    iintro H; unfold memberAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : MemberC); exact memberOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : MemberC); exact memberOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : MemberC)
    show memberOwnC (GF := GF) l c ⊢ ⌜(pbMemberC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := memberOwnC_uf l c $$ H
    ipureintro; exact (pbMemberC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : MemberC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold memberOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : MemberC) hsz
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
  · intro l (c : MemberC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold memberOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold memberOwnV at Hv
    icases Hv with ⟨⟨%d1, HS1⟩, ⟨%d2, HS2⟩, ⟨%du, HUs⟩, %Hvals⟩
    obtain ⟨hX1, hX2, hX5, Huf⟩ := Hvals
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases sv with ⟨st, X1, NM, IDS, CDS, X5, us, S⟩
    simp only at Hsc hX1 hX2 hX5
    subst Hsc hX1 hX2 hX5
    iStructNamed Hl
    ihave Hf : memberFields (GF := GF) l (DFrac.own 1) IDS CDS c $$ [ID Name PeerURLs ClientURLs IsLearner]
    · unfold memberFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d1 d2 du IDS CDS us c b bs true Hl0 hm)
      $$ [$Hf $HS1 $HS2 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HS1, HS2, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbMemberC]
    iframe Hb' Hcap' Hkp
    iunfold memberFields at Hf
    icases Hf with ⟨ID, Name, PeerURLs, ClientURLs, IsLearner⟩
    unfold memberOwnAt memberOwnV
    iexists (etcdserverpb.Member.mk st c.id c.name IDS CDS c.isLearner us (cacheStore (memberSize c)))
    isplitl [state ID Name PeerURLs ClientURLs IsLearner HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HS1]
      · iexists d1; iexact HS1
      isplitl [HS2]
      · iexists d2; iexact HS2
      isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : MemberC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : MemberC)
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
    have hrt : ∀ c₀ : MemberC, memberStrValid c₀ →
        (pbMemberC (GF := GF)).data.ufValid c₀ → bs = memberEnc c₀ →
        memberDecodeC bs = some c₀ := fun c₀ hm hu he =>
      memberDecodeC_of_enc bs hbl c₀ ((pbMemberC_ufValid c₀).1 hu) hm he
    cases hc : memberDecodeC bs with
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
        · simp only [pbMemberC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show memberDecodeC bs = some c
          exact hc
        · have := memberDecodeC_size hc
          show memberSize c ≤ 2 * bs.length
          omega
        · exact (pbMemberC_ufValid c).2 (memberDecodeC_valid hc).1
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

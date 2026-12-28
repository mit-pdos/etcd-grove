/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.Empty`** (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesRequest's files renamed, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbQpEmptyC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbQpEmptyO`, each from the methods' proved specs
(`Empty__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`qpEmptyFresh` (`pbMsg`'s flag set to the size); the round trip `qpEmptyDecodeC_enc`, the decoded size
bound `qpEmptyDecodeC_size` (`PbEmptyWire.lean`). Closed over the methods' proofs in
`PbEmptyCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbQpEmptyC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.Spec.raxos.replica.src.Empty__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.Empty__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.Empty__PbModelIsInit
public import QuePaxa.Spec.raxos.replica.src.Empty__PbModelIsNil
public import QuePaxa.Spec.raxos.replica.src.Empty__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.Empty__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.Empty__PbModelReset

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]

/-- The round trip at the bytes `Unmarshal` reads: an encoding with valid unknown fields, of bytes below
`2^63`, decodes back to its content. -/
theorem qpEmptyDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : QpEmptyC)
    (hu : ufWire qpEmptySchema c₀.uf) (he : bs = qpEmptyEnc c₀) : qpEmptyDecodeC bs = some c₀ := by
  subst he
  have hl := qpEmptyEnc_length c₀
  exact qpEmptyDecodeC_enc c₀ hu

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raxos.replica.src.Empty`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbQpEmptyC_codecOk
    (wp_Size : QpxEmpty.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : QpxEmpty.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxEmpty.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxEmpty.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxEmpty.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : QpxEmpty.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbQpEmptyC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbQpEmptyC_ty, pbQpEmptyC_roC, pbQpEmptyC_blank, pbQpEmptyC_size]
  refine ⟨by go_type_set, by go_type_set, qpEmptyFresh,
    ⟨fun l c => qpEmptyFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpEmptyC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : QpEmptyC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold qpEmptyRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold qpEmptyCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpEmptyC)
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
  · intro l (c : QpEmptyC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : QpEmptyC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : qpEmptyAny (GF := GF) l $$ [Hl]
    · unfold qpEmptyAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpEmptyC, (pbQpEmptyC (GF := GF)).data.ufValid c₀ → bs = qpEmptyEnc c₀ →
        qpEmptyDecodeC bs = some c₀ := fun c₀ hu he =>
      qpEmptyDecodeC_of_enc bs hbl c₀ ((pbQpEmptyC_ufValid c₀).1 hu) he
    cases hc : qpEmptyDecodeC bs with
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
      · simp only [pbQpEmptyC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show qpEmptyDecodeC bs = some c
        exact hc
      · have := qpEmptyDecodeC_size hc
        show qpEmptySize c ≤ 2 * bs.length
        omega
      · exact (pbQpEmptyC_ufValid c).2 (qpEmptyDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : QpEmptyC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire qpEmptySchema c.uf⌝ $$ [Hro]
    · iunfold qpEmptyRoC at Hro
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
    · simp only [pbQpEmptyC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbQpEmptyC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbQpEmptyO_ownC : (pbQpEmptyO (GF := GF)).ownC = qpEmptyOwnC := rfl
@[simp] theorem pbQpEmptyO_ownCFresh (l : Loc) (c : QpEmptyC) :
    (pbQpEmptyO (GF := GF)).ownCFresh l c = qpEmptyOwnAt l c (cacheStore (qpEmptySize c)) := rfl
@[simp] theorem pbQpEmptyO_anyC : (pbQpEmptyO (GF := GF)).anyC = qpEmptyAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.Empty`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbQpEmptyC_ownedOk
    (wp_SizeOwned : QpxEmpty.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxEmpty.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxEmpty.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxEmpty.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxEmpty.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : QpxEmpty.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbQpEmptyC (GF := GF)) pbQpEmptyO := by
  unfold PbOwnedOk
  simp only [pbQpEmptyC_ty, pbQpEmptyC_blank, pbQpEmptyC_size, pbQpEmptyC_decC, pbQpEmptyO_ownC,
    pbQpEmptyO_ownCFresh, pbQpEmptyO_anyC, pbEncC_pbQpEmptyC]
  dsimp only [pbQpEmptyO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : QpEmptyC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val raxos.replica.src.Empty) : IProp GF) ⊢ qpEmptyAny l
    iintro H; unfold qpEmptyAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : QpEmptyC); exact qpEmptyOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : QpEmptyC); exact qpEmptyOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : QpEmptyC)
    show qpEmptyOwnC (GF := GF) l c ⊢ ⌜(pbQpEmptyC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := qpEmptyOwnC_uf l c $$ H
    ipureintro; exact (pbQpEmptyC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : QpEmptyC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpEmptyOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : QpEmptyC) hsz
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
  · intro l (c : QpEmptyC) b bs _ _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold qpEmptyOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold qpEmptyOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    have Huf := Hvals
    rcases sv with ⟨st, S, us⟩
    simp only at Hsc
    subst Hsc
    iStructNamed Hl
    ihave Hf : qpEmptyFields (GF := GF) l (DFrac.own 1) c $$ []
    · unfold qpEmptyFields; ipureintro; trivial
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbQpEmptyC]
    iframe Hb' Hcap' Hkp
    iclear Hf
    unfold qpEmptyOwnAt qpEmptyOwnV
    iexists (raxos.replica.src.Empty.mk st (cacheStore (qpEmptySize c)) us)
    isplitl [state HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact Huf
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : QpEmptyC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : QpEmptyC)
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
    have hrt : ∀ c₀ : QpEmptyC, (pbQpEmptyC (GF := GF)).data.ufValid c₀ → bs = qpEmptyEnc c₀ →
        qpEmptyDecodeC bs = some c₀ := fun c₀ hu he =>
      qpEmptyDecodeC_of_enc bs hbl c₀ ((pbQpEmptyC_ufValid c₀).1 hu) he
    cases hc : qpEmptyDecodeC bs with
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
        · simp only [pbQpEmptyC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qpEmptyDecodeC bs = some c
          exact hc
        · have := qpEmptyDecodeC_size hc
          show qpEmptySize c ≤ 2 * bs.length
          omega
        · exact (pbQpEmptyC_ufValid c).2 (qpEmptyDecodeC_uf hc)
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
/-- **`raxos.replica.src.Empty`'s generated marshal writes the content's encoding at every size** (`PbExactOk`); every content marshals. -/
theorem pbQpEmptyC_exactOk
    (wp_Size : QpxEmpty.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : QpxEmpty.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxEmpty.PbModelAppend.spec (GF := GF) (hG := hG)) :
    PbExactOk (pbQpEmptyC (GF := GF)) pbQpEmptyO
      (fun c => (pbQpEmptyC (GF := GF)).data.marshals ((pbQpEmptyC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbQpEmptyC_ty, pbQpEmptyC_roC, pbQpEmptyO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : QpEmptyC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : QpEmptyC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpEmptyOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold qpEmptyOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : QpEmptyC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold qpEmptyRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold qpEmptyCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', -⟩
    iapply HΦ
    iintro -
    rw [pbEncC_pbQpEmptyC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : QpEmptyC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold qpEmptyOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold qpEmptyOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold qpEmptyOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Huf⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases sv with ⟨st, S, us⟩
    simp only at Hsc
    subst Hsc
    iStructNamed Hl
    ihave Hf : qpEmptyFields (GF := GF) l (DFrac.own 1) c $$ []
    · unfold qpEmptyFields; ipureintro; trivial
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨-, HU, HUs, Hb', Hcap', -⟩
    iapply HΦ
    isplitr [Hb' Hcap']
    · unfold qpEmptyOwnC qpEmptyOwnAt qpEmptyOwnV
      iexists _
      iexists (raxos.replica.src.Empty.mk st _ us)
      isplitl [state HU sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact Huf
      ipureintro; rfl
    iintro -
    rw [pbEncC_pbQpEmptyC]
    isplitl [Hb']
    · iexact Hb'
    isplitl [Hcap']
    · iexact Hcap'
    ipureintro; exact trivial

end proof

end EtcdGrove
end Perennial

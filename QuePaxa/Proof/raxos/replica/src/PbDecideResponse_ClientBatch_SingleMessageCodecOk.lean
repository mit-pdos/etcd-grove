/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.DecideResponse_ClientBatch_SingleMessage`** (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbQpDrSingleC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbQpDrSingleO`, each from the methods' proved specs
(`DecideResponse_ClientBatch_SingleMessage__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`qpDrSingleFresh` (`pbMsg`'s flag set to the size); the round trip `qpDrSingleDecodeC_enc`, the decoded size
bound `qpDrSingleDecodeC_size` (`PbDecideResponse_ClientBatch_SingleMessageWire.lean`). Closed over the methods' proofs in
`PbDecideResponse_ClientBatch_SingleMessageCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbQpDrSingleC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch_SingleMessage__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch_SingleMessage__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch_SingleMessage__PbModelIsInit
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch_SingleMessage__PbModelIsNil
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch_SingleMessage__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch_SingleMessage__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch_SingleMessage__PbModelReset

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
theorem qpDrSingleDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : QpDrSingleC)
    (hu : ufWire qpDrSingleSchema c₀.uf) (hm : models_lab.pbcodec.utf8Valid c₀.name = true)
    (he : bs = qpDrSingleEnc c₀) : qpDrSingleDecodeC bs = some c₀ := by
  subst he
  have hl := qpDrSingleEnc_length c₀
  exact qpDrSingleDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raxos.replica.src.DecideResponse_ClientBatch_SingleMessage`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbQpDrSingleC_codecOk
    (wp_Size : QpxDecideResponse_ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : QpxDecideResponse_ClientBatch_SingleMessage.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecideResponse_ClientBatch_SingleMessage.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxDecideResponse_ClientBatch_SingleMessage.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxDecideResponse_ClientBatch_SingleMessage.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : QpxDecideResponse_ClientBatch_SingleMessage.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbQpDrSingleC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbQpDrSingleC_ty, pbQpDrSingleC_roC, pbQpDrSingleC_blank, pbQpDrSingleC_size]
  refine ⟨by go_type_set, by go_type_set, qpDrSingleFresh,
    ⟨fun l c => qpDrSingleFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpDrSingleC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : QpDrSingleC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold qpDrSingleRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold qpDrSingleCells at Hc
    icases Hc with #Hf
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard us c b bs true Hl hm)
      $$ [$Hf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpDrSingleC)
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
  · intro l (c : QpDrSingleC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : QpDrSingleC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : qpDrSingleAny (GF := GF) l $$ [Hl]
    · unfold qpDrSingleAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpDrSingleC, models_lab.pbcodec.utf8Valid c₀.name = true →
        (pbQpDrSingleC (GF := GF)).data.ufValid c₀ → bs = qpDrSingleEnc c₀ →
        qpDrSingleDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpDrSingleDecodeC_of_enc bs hbl c₀ ((pbQpDrSingleC_ufValid c₀).1 hu) hm he
    cases hc : qpDrSingleDecodeC bs with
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
      · simp only [pbQpDrSingleC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show qpDrSingleDecodeC bs = some c
        exact hc
      · have := qpDrSingleDecodeC_size hc
        show qpDrSingleSize c ≤ 2 * bs.length
        omega
      · exact (pbQpDrSingleC_ufValid c).2 (qpDrSingleDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : QpDrSingleC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire qpDrSingleSchema c.uf⌝ $$ [Hro]
    · iunfold qpDrSingleRoC at Hro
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
    · simp only [pbQpDrSingleC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbQpDrSingleC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbQpDrSingleO_ownC : (pbQpDrSingleO (GF := GF)).ownC = qpDrSingleOwnC := rfl
@[simp] theorem pbQpDrSingleO_ownCFresh (l : Loc) (c : QpDrSingleC) :
    (pbQpDrSingleO (GF := GF)).ownCFresh l c = qpDrSingleOwnAt l c (cacheStore (qpDrSingleSize c)) := rfl
@[simp] theorem pbQpDrSingleO_anyC : (pbQpDrSingleO (GF := GF)).anyC = qpDrSingleAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.DecideResponse_ClientBatch_SingleMessage`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbQpDrSingleC_ownedOk
    (wp_SizeOwned : QpxDecideResponse_ClientBatch_SingleMessage.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxDecideResponse_ClientBatch_SingleMessage.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecideResponse_ClientBatch_SingleMessage.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxDecideResponse_ClientBatch_SingleMessage.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxDecideResponse_ClientBatch_SingleMessage.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : QpxDecideResponse_ClientBatch_SingleMessage.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbQpDrSingleC (GF := GF)) pbQpDrSingleO := by
  unfold PbOwnedOk
  simp only [pbQpDrSingleC_ty, pbQpDrSingleC_blank, pbQpDrSingleC_size, pbQpDrSingleC_decC, pbQpDrSingleO_ownC,
    pbQpDrSingleO_ownCFresh, pbQpDrSingleO_anyC, pbEncC_pbQpDrSingleC]
  dsimp only [pbQpDrSingleO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : QpDrSingleC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val raxos.replica.src.DecideResponse_ClientBatch_SingleMessage) : IProp GF) ⊢ qpDrSingleAny l
    iintro H; unfold qpDrSingleAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : QpDrSingleC); exact qpDrSingleOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : QpDrSingleC); exact qpDrSingleOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : QpDrSingleC)
    show qpDrSingleOwnC (GF := GF) l c ⊢ ⌜(pbQpDrSingleC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := qpDrSingleOwnC_uf l c $$ H
    ipureintro; exact (pbQpDrSingleC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : QpDrSingleC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDrSingleOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : QpDrSingleC) hsz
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
  · intro l (c : QpDrSingleC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold qpDrSingleOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold qpDrSingleOwnV at Hv
    icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hX1, Huf⟩ := Hvals
    rcases sv with ⟨st, S, us, X1⟩
    simp only at hX1 Hsc
    subst hX1 Hsc
    iStructNamed Hl
    ihave Hf : qpDrSingleFields (GF := GF) l (DFrac.own 1) c $$ [Message]
    · unfold qpDrSingleFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) du us c b bs true Hl0 hm)
      $$ [$Hf $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbQpDrSingleC]
    iframe Hb' Hcap' Hkp
    iunfold qpDrSingleFields at Hf
    icases Hf with Message
    unfold qpDrSingleOwnAt qpDrSingleOwnV
    iexists (raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.mk st (cacheStore (qpDrSingleSize c)) us c.name)
    isplitl [state Message HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : QpDrSingleC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : QpDrSingleC)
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
    have hrt : ∀ c₀ : QpDrSingleC, models_lab.pbcodec.utf8Valid c₀.name = true →
        (pbQpDrSingleC (GF := GF)).data.ufValid c₀ → bs = qpDrSingleEnc c₀ →
        qpDrSingleDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpDrSingleDecodeC_of_enc bs hbl c₀ ((pbQpDrSingleC_ufValid c₀).1 hu) hm he
    cases hc : qpDrSingleDecodeC bs with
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
        · simp only [pbQpDrSingleC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qpDrSingleDecodeC bs = some c
          exact hc
        · have := qpDrSingleDecodeC_size hc
          show qpDrSingleSize c ≤ 2 * bs.length
          omega
        · exact (pbQpDrSingleC_ufValid c).2 (qpDrSingleDecodeC_valid hc).1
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

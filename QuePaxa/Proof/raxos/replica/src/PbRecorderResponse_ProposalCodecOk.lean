/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.RecorderResponse_Proposal`** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions_DecidedSlot`'s files with three `int64`s before the strings, by the S4.1 recipe): the contract of a
registered type's generated methods (`PbCodecOk.lean`) at `pbQpRrPropC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbQpRrPropO`, each from the methods' proved specs
(`RecorderResponse_Proposal__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`qpRrPropFresh` (`pbMsg`'s flag set to the size); the round trip `qpRrPropDecodeC_enc`, the decoded size
bound `qpRrPropDecodeC_size` (`PbRecorderResponse_ProposalWire.lean`). Closed over the methods' proofs in
`PbRecorderResponse_ProposalCodecOkLinked.lean`. `pbQpRrPropC` is not registered (`pbModelOf`): these theorems are what
its registration would rest on, so that it adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelIsInit
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelIsNil
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelReset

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
theorem qpRrPropDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : QpRrPropC)
    (hu : ufWire qpRrPropSchema c₀.uf) (hm : (∀ s ∈ c₀.ids, models_lab.pbcodec.utf8Valid s = true))
    (he : bs = qpRrPropEnc c₀) : qpRrPropDecodeC bs = some c₀ := by
  subst he
  have hl := qpRrPropEnc_length c₀
  exact qpRrPropDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raxos.replica.src.RecorderResponse_Proposal`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbQpRrPropC_codecOk
    (wp_Size : QpxRecorderResponse_Proposal.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : QpxRecorderResponse_Proposal.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxRecorderResponse_Proposal.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxRecorderResponse_Proposal.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxRecorderResponse_Proposal.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : QpxRecorderResponse_Proposal.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbQpRrPropC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbQpRrPropC_ty, pbQpRrPropC_roC, pbQpRrPropC_blank, pbQpRrPropC_size]
  refine ⟨by go_type_set, by go_type_set, qpRrPropFresh,
    ⟨fun l c => qpRrPropFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpRrPropC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : QpRrPropC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold qpRrPropRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold qpRrPropCells at Hc
    icases Hc with ⟨%s1, #Hf, #HS1⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard s1 us c b bs true Hl hm)
      $$ [$Hf $HS1 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpRrPropC)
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
  · intro l (c : QpRrPropC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : QpRrPropC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : qpRrPropAny (GF := GF) l $$ [Hl]
    · unfold qpRrPropAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpRrPropC, (∀ s ∈ c₀.ids, models_lab.pbcodec.utf8Valid s = true) →
        (pbQpRrPropC (GF := GF)).data.ufValid c₀ → bs = qpRrPropEnc c₀ →
        qpRrPropDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpRrPropDecodeC_of_enc bs hbl c₀ ((pbQpRrPropC_ufValid c₀).1 hu) hm he
    cases hc : qpRrPropDecodeC bs with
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
      · simp only [pbQpRrPropC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show qpRrPropDecodeC bs = some c
        exact hc
      · have := qpRrPropDecodeC_size hc
        show qpRrPropSize c ≤ 2 * bs.length
        omega
      · exact (pbQpRrPropC_ufValid c).2 (qpRrPropDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : QpRrPropC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire qpRrPropSchema c.uf⌝ $$ [Hro]
    · iunfold qpRrPropRoC at Hro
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
    · simp only [pbQpRrPropC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbQpRrPropC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbQpRrPropO_ownC : (pbQpRrPropO (GF := GF)).ownC = qpRrPropOwnC := rfl
@[simp] theorem pbQpRrPropO_ownCFresh (l : Loc) (c : QpRrPropC) :
    (pbQpRrPropO (GF := GF)).ownCFresh l c = qpRrPropOwnAt l c (cacheStore (qpRrPropSize c)) := rfl
@[simp] theorem pbQpRrPropO_anyC : (pbQpRrPropO (GF := GF)).anyC = qpRrPropAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.RecorderResponse_Proposal`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbQpRrPropC_ownedOk
    (wp_SizeOwned : QpxRecorderResponse_Proposal.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxRecorderResponse_Proposal.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxRecorderResponse_Proposal.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxRecorderResponse_Proposal.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxRecorderResponse_Proposal.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : QpxRecorderResponse_Proposal.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbQpRrPropC (GF := GF)) pbQpRrPropO := by
  unfold PbOwnedOk
  simp only [pbQpRrPropC_ty, pbQpRrPropC_blank, pbQpRrPropC_size, pbQpRrPropC_decC, pbQpRrPropO_ownC,
    pbQpRrPropO_ownCFresh, pbQpRrPropO_anyC, pbEncC_pbQpRrPropC]
  dsimp only [pbQpRrPropO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : QpRrPropC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val raxos.replica.src.RecorderResponse_Proposal) : IProp GF) ⊢ qpRrPropAny l
    iintro H; unfold qpRrPropAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : QpRrPropC); exact qpRrPropOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : QpRrPropC); exact qpRrPropOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : QpRrPropC)
    show qpRrPropOwnC (GF := GF) l c ⊢ ⌜(pbQpRrPropC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := qpRrPropOwnC_uf l c $$ H
    ipureintro; exact (pbQpRrPropC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : QpRrPropC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpRrPropOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : QpRrPropC) hsz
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
  · intro l (c : QpRrPropC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold qpRrPropOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold qpRrPropOwnV at Hv
    icases Hv with ⟨⟨%d1, HS1⟩, ⟨%du, HUs⟩, %Hvals⟩
    obtain ⟨hX1, hX2, hX3, Huf⟩ := Hvals
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases sv with ⟨st, S, us, X1, X2, X3, IDS⟩
    simp only at Hsc hX1 hX2 hX3
    subst Hsc hX1 hX2 hX3
    iStructNamed Hl
    ihave Hf : qpRrPropFields (GF := GF) l (DFrac.own 1) IDS c $$ [Priority ProposerId ThreadId Ids]
    · unfold qpRrPropFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d1 du IDS us c b bs true Hl0 hm)
      $$ [$Hf $HS1 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HS1, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbQpRrPropC]
    iframe Hb' Hcap' Hkp
    iunfold qpRrPropFields at Hf
    icases Hf with ⟨Priority, ProposerId, ThreadId, Ids⟩
    unfold qpRrPropOwnAt qpRrPropOwnV
    iexists (raxos.replica.src.RecorderResponse_Proposal.mk st (cacheStore (qpRrPropSize c)) us c.priority c.proposerId c.threadId IDS)
    isplitl [state Priority ProposerId ThreadId Ids HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HS1]
      · iexists d1; iexact HS1
      isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : QpRrPropC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : QpRrPropC)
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
    have hrt : ∀ c₀ : QpRrPropC, (∀ s ∈ c₀.ids, models_lab.pbcodec.utf8Valid s = true) →
        (pbQpRrPropC (GF := GF)).data.ufValid c₀ → bs = qpRrPropEnc c₀ →
        qpRrPropDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpRrPropDecodeC_of_enc bs hbl c₀ ((pbQpRrPropC_ufValid c₀).1 hu) hm he
    cases hc : qpRrPropDecodeC bs with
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
        · simp only [pbQpRrPropC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qpRrPropDecodeC bs = some c
          exact hc
        · have := qpRrPropDecodeC_size hc
          show qpRrPropSize c ≤ 2 * bs.length
          omega
        · exact (pbQpRrPropC_ufValid c).2 (qpRrPropDecodeC_valid hc).1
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

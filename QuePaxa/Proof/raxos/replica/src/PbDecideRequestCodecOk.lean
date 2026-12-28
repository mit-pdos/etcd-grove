/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.DecideRequest`** (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe): the contract of a
message type's generated methods (`PbCodecOk.lean`) at `pbQpDecReqC`, and the owned predicates' laws and
contracts (`PbOwned.lean`, #37 S4.0) at `pbQpDecReqO`, each from the methods' proved specs
(`DecideRequest__PbModel*.lean`), as `raftpb.Entry`'s (`PbEntryCodecOk.lean`). The size-cache witness is
`qpDecReqFresh` (`pbMsg`'s flag set to the size); the round trip `qpDecReqDecodeC_enc`, the decoded size
bound `qpDecReqDecodeC_size` (`PbDecideRequestWire.lean`). Closed over the methods' proofs in
`PbDecideRequestCodecOkLinked.lean`. The generic `proto` specs take `PbCodecOk` of `pbQpDecReqC` as a premise (there is
no registry since #37 S5), so the type adds no trust.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import QuePaxa.Spec.raxos.replica.src.DecideRequest__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.DecideRequest__PbModelAppend
public import QuePaxa.Spec.raxos.replica.src.DecideRequest__PbModelIsInit
public import QuePaxa.Spec.raxos.replica.src.DecideRequest__PbModelIsNil
public import QuePaxa.Spec.raxos.replica.src.DecideRequest__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.DecideRequest__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.DecideRequest__PbModelReset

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
theorem qpDecReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : QpDecReqC)
    (hu : ufWire qpDecReqSchema c₀.uf) (hm : (∀ s ∈ c₀.ids, models_lab.pbcodec.utf8Valid s = true))
    (he : bs = qpDecReqEnc c₀) : qpDecReqDecodeC bs = some c₀ := by
  subst he
  have hl := qpDecReqEnc_length c₀
  exact qpDecReqDecodeC_enc c₀ hu hm (by omega)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raxos.replica.src.DecideRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbQpDecReqC_codecOk
    (wp_Size : QpxDecideRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : QpxDecideRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecideRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxDecideRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxDecideRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : QpxDecideRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbQpDecReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbQpDecReqC_ty, pbQpDecReqC_roC, pbQpDecReqC_blank, pbQpDecReqC_size]
  refine ⟨by go_type_set, by go_type_set, qpDecReqFresh,
    ⟨fun l c => qpDecReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : QpDecReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true): the fields of the frozen message, at `□`
  · intro l (c : QpDecReqC) b bs hm _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    iunfold qpDecReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold qpDecReqCells at Hc
    icases Hc with ⟨%s1, #Hf, #HS1⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard s1 us c b bs true Hl hm)
      $$ [$Hf $HS1 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : QpDecReqC)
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
  · intro l (c : QpDecReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : QpDecReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : qpDecReqAny (GF := GF) l $$ [Hl]
    · unfold qpDecReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : QpDecReqC, (∀ s ∈ c₀.ids, models_lab.pbcodec.utf8Valid s = true) →
        (pbQpDecReqC (GF := GF)).data.ufValid c₀ → bs = qpDecReqEnc c₀ →
        qpDecReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpDecReqDecodeC_of_enc bs hbl c₀ ((pbQpDecReqC_ufValid c₀).1 hu) hm he
    cases hc : qpDecReqDecodeC bs with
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
      · simp only [pbQpDecReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show qpDecReqDecodeC bs = some c
        exact hc
      · have := qpDecReqDecodeC_size hc
        show qpDecReqSize c ≤ 2 * bs.length
        omega
      · exact (pbQpDecReqC_ufValid c).2 (qpDecReqDecodeC_valid hc).1
      · intro c₀ hm hu he
        rw [hrt c₀ hm hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : QpDecReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire qpDecReqSchema c.uf⌝ $$ [Hro]
    · iunfold qpDecReqRoC at Hro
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
    · simp only [pbQpDecReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbQpDecReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbQpDecReqO_ownC : (pbQpDecReqO (GF := GF)).ownC = qpDecReqOwnC := rfl
@[simp] theorem pbQpDecReqO_ownCFresh (l : Loc) (c : QpDecReqC) :
    (pbQpDecReqO (GF := GF)).ownCFresh l c = qpDecReqOwnAt l c (cacheStore (qpDecReqSize c)) := rfl
@[simp] theorem pbQpDecReqO_anyC : (pbQpDecReqO (GF := GF)).anyC = qpDecReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`raxos.replica.src.DecideRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbQpDecReqC_ownedOk
    (wp_SizeOwned : QpxDecideRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxDecideRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : QpxDecideRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : QpxDecideRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : QpxDecideRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : QpxDecideRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbQpDecReqC (GF := GF)) pbQpDecReqO := by
  unfold PbOwnedOk
  simp only [pbQpDecReqC_ty, pbQpDecReqC_blank, pbQpDecReqC_size, pbQpDecReqC_decC, pbQpDecReqO_ownC,
    pbQpDecReqO_ownCFresh, pbQpDecReqO_anyC, pbEncC_pbQpDecReqC]
  dsimp only [pbQpDecReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : QpDecReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val raxos.replica.src.DecideRequest) : IProp GF) ⊢ qpDecReqAny l
    iintro H; unfold qpDecReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : QpDecReqC); exact qpDecReqOwnC_any l c
  -- ownCFresh ⊢ ownC
  · intro l (c : QpDecReqC); exact qpDecReqOwnAt_ownC l c _
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : QpDecReqC)
    show qpDecReqOwnC (GF := GF) l c ⊢ ⌜(pbQpDecReqC (GF := GF)).data.ufValid c⌝
    iintro H
    ihave %Hu := qpDecReqOwnC_uf l c $$ H
    ipureintro; exact (pbQpDecReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : QpDecReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn⟩
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    iframe Hown
    ipureintro; exact Hn'
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : QpDecReqC) hsz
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
  · intro l (c : QpDecReqC) b bs hm _
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold qpDecReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold qpDecReqOwnV at Hv
    icases Hv with ⟨⟨%d1, HS1⟩, ⟨%du, HUs⟩, %Huf⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases sv with ⟨st, S, us, IDS⟩
    simp only at Hsc
    subst Hsc
    iStructNamed Hl
    ihave Hf : qpDecReqFields (GF := GF) l (DFrac.own 1) IDS c $$ [Ids]
    · unfold qpDecReqFields; iframe
    wp_apply (wp_Append l (DFrac.own 1) d1 du IDS us c b bs true Hl0 hm)
      $$ [$Hf $HS1 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HS1, HU, HUs, Hb', Hcap', Hkp⟩
    iapply HΦ
    rw [pbEncC_pbQpDecReqC]
    iframe Hb' Hcap' Hkp
    iunfold qpDecReqFields at Hf
    icases Hf with Ids
    unfold qpDecReqOwnAt qpDecReqOwnV
    iexists (raxos.replica.src.DecideRequest.mk st (cacheStore (qpDecReqSize c)) us IDS)
    isplitl [state Ids HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · isplitl [HS1]
      · iexists d1; iexact HS1
      isplitl [HUs]
      · iexists du; iexact HUs
      ipureintro; exact Huf
    ipureintro; rfl
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : QpDecReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : QpDecReqC)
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
    have hrt : ∀ c₀ : QpDecReqC, (∀ s ∈ c₀.ids, models_lab.pbcodec.utf8Valid s = true) →
        (pbQpDecReqC (GF := GF)).data.ufValid c₀ → bs = qpDecReqEnc c₀ →
        qpDecReqDecodeC bs = some c₀ := fun c₀ hm hu he =>
      qpDecReqDecodeC_of_enc bs hbl c₀ ((pbQpDecReqC_ufValid c₀).1 hu) hm he
    cases hc : qpDecReqDecodeC bs with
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
        · simp only [pbQpDecReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show qpDecReqDecodeC bs = some c
          exact hc
        · have := qpDecReqDecodeC_size hc
          show qpDecReqSize c ≤ 2 * bs.length
          omega
        · exact (pbQpDecReqC_ufValid c).2 (qpDecReqDecodeC_valid hc).1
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
/-- **`raxos.replica.src.DecideRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), and only a content that marshals. -/
theorem pbQpDecReqC_exactOk
    (wp_Size : QpxDecideRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeOwned : QpxDecideRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : QpxDecideRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_AppendFail : QpxDecideRequest.PbModelAppend.specFail (GF := GF) (hG := hG)) :
    PbExactOk (pbQpDecReqC (GF := GF)) pbQpDecReqO
      (fun c => (pbQpDecReqC (GF := GF)).data.marshals ((pbQpDecReqC (GF := GF)).data.modelOf c)) := by
  refine pbExactOk_intro ?_ ?_ ?_ ?_ <;>
    simp only [pbQpDecReqC_ty, pbQpDecReqC_roC, pbQpDecReqO_ownC]
  -- PbModelSize(false), frozen
  · intro l (c : QpDecReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n -
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    itrivial
  -- PbModelSize(false), owned
  · intro l (c : QpDecReqC)
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold qpDecReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    wp_apply (wp_SizeOwned l c sc false (fun h => by cases h)) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
    iapply HΦ
    unfold qpDecReqOwnC
    iexists sc'
    iexact Hown
  -- PbModelAppend(b, true), frozen
  · intro l (c : QpDecReqC) b bs
    wp_start_folded as ⟨#Hro, Hb, Hcap⟩
    iunfold qpDecReqRoC at Hro
    icases Hro with ⟨%Hl, #Hc, #Hpb, -⟩
    iunfold qpDecReqCells at Hc
    icases Hc with ⟨%s1, #Hf, #HS1⟩
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    by_cases hm : ∀ s ∈ c.ids, models_lab.pbcodec.utf8Valid s = true
    · wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard s1 us c b bs true Hl hm)
        $$ [$Hf $HS1 $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', -⟩
      iapply HΦ
      iintro -
      rw [pbEncC_pbQpDecReqC]
      isplitl [Hb']
      · iexact Hb'
      isplitl [Hcap']
      · iexact Hcap'
      ipureintro; exact (pbQpDecReqC_marshals c).2 hm
    · wp_apply (wp_AppendFail l DFrac.discard DFrac.discard DFrac.discard s1 us c b bs true Hl)
        $$ [$Hf $HS1 $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, %Herr⟩
      iapply HΦ
      iintro %He
      exact absurd (Herr He) hm
  -- PbModelAppend(b, true), owned: its struct split into its fields
  · intro l (c : QpDecReqC) b bs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    iunfold qpDecReqOwnC at Hown
    icases Hown with ⟨%sc, Hown⟩
    iunfold qpDecReqOwnAt at Hown
    icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
    iunfold qpDecReqOwnV at Hv
    icases Hv with ⟨⟨%d1, HS1⟩, ⟨%du, HUs⟩, %Huf⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases sv with ⟨st, S, us, IDS⟩
    simp only at Hsc
    subst Hsc
    iStructNamed Hl
    ihave Hf : qpDecReqFields (GF := GF) l (DFrac.own 1) IDS c $$ [Ids]
    · unfold qpDecReqFields; iframe
    by_cases hm : ∀ s ∈ c.ids, models_lab.pbcodec.utf8Valid s = true
    · wp_apply (wp_Append l (DFrac.own 1) d1 du IDS us c b bs true Hl0 hm)
        $$ [$Hf $HS1 $unknownFields $HUs $Hb $Hcap] as %b' ⟨Hf, HS1, HU, HUs, Hb', Hcap', -⟩
      iapply HΦ
      isplitr [Hb' Hcap']
      · iunfold qpDecReqFields at Hf
        icases Hf with Ids
        unfold qpDecReqOwnC qpDecReqOwnAt qpDecReqOwnV
        iexists _
        iexists (raxos.replica.src.DecideRequest.mk st _ us IDS)
        isplitl [state Ids HU sizeCache]
        · iapply typedPointsto_combine _ _ _ Hl0
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitl
        · isplitl [HS1]
          · iexists d1; iexact HS1
          isplitl [HUs]
          · iexists du; iexact HUs
          ipureintro; exact Huf
        ipureintro; rfl
      iintro -
      rw [pbEncC_pbQpDecReqC]
      isplitl [Hb']
      · iexact Hb'
      isplitl [Hcap']
      · iexact Hcap'
      ipureintro; exact (pbQpDecReqC_marshals c).2 hm
    · wp_apply (wp_AppendFail l (DFrac.own 1) d1 du IDS us c b bs true Hl0)
        $$ [$Hf $HS1 $unknownFields $HUs $Hb $Hcap] as %b' %err ⟨Hf, HS1, HU, HUs, -, -, %Herr⟩
      iapply HΦ
      isplitl
      · iunfold qpDecReqFields at Hf
        icases Hf with Ids
        unfold qpDecReqOwnC qpDecReqOwnAt qpDecReqOwnV
        iexists _
        iexists (raxos.replica.src.DecideRequest.mk st _ us IDS)
        isplitl [state Ids HU sizeCache]
        · iapply typedPointsto_combine _ _ _ Hl0
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitl
        · isplitl [HS1]
          · iexists d1; iexact HS1
          isplitl [HUs]
          · iexists du; iexact HUs
          ipureintro; exact Huf
        ipureintro; rfl
      iintro %He
      exact absurd (Herr He) hm

end proof

end EtcdGrove
end Perennial

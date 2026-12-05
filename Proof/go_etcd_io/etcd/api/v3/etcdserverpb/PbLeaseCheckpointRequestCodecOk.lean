/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseCheckpointRequest`** (#37 IRR step 1, 2026-12-04, by the S4.1 recipe: `LeaseLeasesResponse`'s without its
`Header`): as `PutRequest`'s (`PbPutRequestCodecOk.lean`). The size-cache witness is `leaseCheckpointReqFresh` (the
level's flag and its sub-messages' witnesses); the owned message holds frozen sub-messages (s4-design
amendment 1); the round trip `leaseCheckpointReqDecodeC_enc`, the decoded size bound `leaseCheckpointReqDecodeC_size`
(`PbLeaseCheckpointRequestWire.lean`). Closed in `PbLeaseCheckpointRequestCodecOkLinked.lean`. Nothing is registered (there is no registry since #37 S5).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelIsNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelReset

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

theorem leaseCheckpointReqDecodeC_of_enc (bs : List w8) (hbl : bs.length < 2 ^ 63) (c₀ : LeaseCheckpointReqC)
    (hu : leaseCheckpointReqUfValid c₀) (he : bs = leaseCheckpointReqEnc c₀) : leaseCheckpointReqDecodeC bs = some c₀ := by
  subst he
  have hl := leaseCheckpointReqEnc_length c₀
  exact leaseCheckpointReqDecodeC_enc c₀ hu (by omega)

theorem leaseCheckpointReqFresh_sub (l : Loc) (c : LeaseCheckpointReqC) (ss : GoSlice) (ps : List Loc) :
    (l.[etcdserverpb.LeaseCheckpointRequest, go!"Checkpoints"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗
      leaseCheckpointReqFresh l c -∗ leaseCheckpointReqSubFresh ps c := by
  unfold leaseCheckpointReqFresh
  iintro #HP #HS ⟨-, %ss', %ps', #HP', #HS', #Hsf⟩
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem leaseCheckpointReqOwnP_valid (l : Loc) (c : LeaseCheckpointReqC) (sc : w32) (ss : GoSlice)
    (ps : List Loc) :
    leaseCheckpointReqOwnP (GF := GF) l c sc ss ps ⊢ ⌜leaseCheckpointReqUfValid c⌝ := by
  unfold leaseCheckpointReqOwnP
  iintro ⟨%v, -, %Hv, -, Hks, -⟩
  ihave %H2 := leaseCheckpointsRoC_valid ps c.checkpoints $$ Hks
  ipureintro; exact ⟨Hv.2.2, H2⟩

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`etcdserverpb.LeaseCheckpointRequest`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbLeaseCheckpointReqC_codecOk
    (wp_Size : LeaseCheckpointRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : LeaseCheckpointRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : LeaseCheckpointRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : LeaseCheckpointRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeaseCheckpointRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : LeaseCheckpointRequest.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbLeaseCheckpointReqC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbLeaseCheckpointReqC_ty, pbLeaseCheckpointReqC_roC, pbLeaseCheckpointReqC_blank, pbLeaseCheckpointReqC_size]
  refine ⟨by go_type_set, by go_type_set, leaseCheckpointReqFresh,
    ⟨fun l c => leaseCheckpointReqFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : LeaseCheckpointReqC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hfr' : (if true = true then leaseCheckpointReqFresh (GF := GF) l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro $Hfr'] as %n ⟨%Hn, -⟩
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true): the frozen message's fields at `□`, its sub-messages' witnesses
  · intro l (c : LeaseCheckpointReqC) b bs _ hbs
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseCheckpointReqRoC at Hro
    icases Hro with ⟨%Hl, #Hsubs, #Hpb, -⟩
    iunfold leaseCheckpointReqSubs at Hsubs
    icases Hsubs with ⟨%ss, %ps, #HP, #HS, #Hks⟩
    ihave #Hsf := leaseCheckpointReqFresh_sub l c ss ps $$ HP HS Hfr
    iunfold pbMsg at Hpb
    icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    wp_apply (wp_Append l DFrac.discard DFrac.discard DFrac.discard ss ps us c b bs true Hl hbs)
      $$ [$Hat $HP $HS $Hks $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : LeaseCheckpointReqC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => by cases h)) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn
    · iintro %h
      iapply Hfr
      ipureintro; first | exact ⟨rfl, h⟩ | exact h
  -- PbModelIsInit()
  · intro l (c : LeaseCheckpointReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : LeaseCheckpointReqC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : leaseCheckpointReqAny (GF := GF) l $$ [Hl]
    · unfold leaseCheckpointReqAny; iexists _; iexact Hl
    wp_apply (wp_Unmarshal l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : LeaseCheckpointReqC, (pbLeaseCheckpointReqC (GF := GF)).data.ufValid c₀ → bs = leaseCheckpointReqEnc c₀ →
        leaseCheckpointReqDecodeC bs = some c₀ := fun c₀ hu he =>
      leaseCheckpointReqDecodeC_of_enc bs hbl c₀ ((pbLeaseCheckpointReqC_ufValid c₀).1 hu) he
    cases hc : leaseCheckpointReqDecodeC bs with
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
      · simp only [pbLeaseCheckpointReqC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show leaseCheckpointReqDecodeC bs = some c
        exact hc
      · have := leaseCheckpointReqDecodeC_size hc
        show leaseCheckpointReqSize c ≤ 2 * bs.length
        omega
      · exact (pbLeaseCheckpointReqC_ufValid c).2 (leaseCheckpointReqDecodeC_valid hc)
      · intro c₀ _ hu he
        rw [hrt c₀ hu he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : LeaseCheckpointReqC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · iunfold leaseCheckpointReqRoC at Hro
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := leaseCheckpointReqRoC_valid l c $$ Hro
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbLeaseCheckpointReqC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbLeaseCheckpointReqC_ufValid c).2 Hu, fun _ => rfl⟩

@[simp] theorem pbLeaseCheckpointReqO_ownC : (pbLeaseCheckpointReqO (GF := GF)).ownC = leaseCheckpointReqOwnC := rfl
@[simp] theorem pbLeaseCheckpointReqO_ownCFresh : (pbLeaseCheckpointReqO (GF := GF)).ownCFresh = leaseCheckpointReqOwnFresh := rfl
@[simp] theorem pbLeaseCheckpointReqO_anyC : (pbLeaseCheckpointReqO (GF := GF)).anyC = leaseCheckpointReqAny := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **`etcdserverpb.LeaseCheckpointRequest`'s owned predicates meet `PbOwnedOk`** (see the file header). -/
theorem pbLeaseCheckpointReqC_ownedOk
    (wp_SizeOwned : LeaseCheckpointRequest.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : LeaseCheckpointRequest.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : LeaseCheckpointRequest.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : LeaseCheckpointRequest.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeaseCheckpointRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Reset : LeaseCheckpointRequest.PbModelReset.spec (GF := GF) (hG := hG)) :
    PbOwnedOk (pbLeaseCheckpointReqC (GF := GF)) pbLeaseCheckpointReqO := by
  unfold PbOwnedOk
  simp only [pbLeaseCheckpointReqC_ty, pbLeaseCheckpointReqC_blank, pbLeaseCheckpointReqC_size, pbLeaseCheckpointReqC_decC, pbLeaseCheckpointReqO_ownC,
    pbLeaseCheckpointReqO_ownCFresh, pbLeaseCheckpointReqO_anyC, pbEncC_pbLeaseCheckpointReqC]
  try dsimp only [pbLeaseCheckpointReqO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- decC ⊢ |={E}=> ownC
  · intro l (c : LeaseCheckpointReqC) E; exact pbOwned_dec_of_ent .rfl E
  -- blank ⊢ anyC
  · intro l
    show (l ↦ (zero_val etcdserverpb.LeaseCheckpointRequest) : IProp GF) ⊢ leaseCheckpointReqAny l
    iintro H; unfold leaseCheckpointReqAny; iexists _; iexact H
  -- ownC ⊢ anyC
  · intro l (c : LeaseCheckpointReqC)
    unfold leaseCheckpointReqOwnC leaseCheckpointReqOwnP leaseCheckpointReqAny
    iintro ⟨%sc, %ss, %ps, %v, Hl, -⟩
    iexists v; iexact Hl
  -- ownCFresh ⊢ ownC
  · intro l (c : LeaseCheckpointReqC)
    unfold leaseCheckpointReqOwnFresh leaseCheckpointReqOwnC
    iintro ⟨%ss, %ps, H, -⟩
    iexists _, ss, ps; iexact H
  -- ownC ⊢ ⌜ufValid⌝
  · intro l (c : LeaseCheckpointReqC)
    show leaseCheckpointReqOwnC (GF := GF) l c ⊢ ⌜(pbLeaseCheckpointReqC (GF := GF)).data.ufValid c⌝
    unfold leaseCheckpointReqOwnC
    iintro ⟨%sc, %ss, %ps, H⟩
    ihave %Hu := leaseCheckpointReqOwnP_valid l c sc ss ps $$ H
    ipureintro; exact (pbLeaseCheckpointReqC_ufValid c).2 Hu
  -- PbModelSize(false) on an owned message
  · intro l (c : LeaseCheckpointReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseCheckpointReqOwnC at Hown
    icases Hown with ⟨%sc, %ss, %ps, Hown⟩
    wp_apply (wp_SizeOwned l c sc ss ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, Hsf⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold leaseCheckpointReqOwnFresh
    iexists ss, ps
    iframe Hown
    iapply Hsf; ipureintro; exact hsz
  -- PbModelSize(true) on a fresh owned message
  · intro l (c : LeaseCheckpointReqC) hsz
    wp_start_folded as Hown
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseCheckpointReqOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    wp_apply (wp_SizeOwned l c _ ss ps true) $$ [$Hat $Hown] as %n ⟨%sc', Hown, %Hn, -⟩
    · simp only [↓reduceIte]; iframe Hsf; try (ipureintro; rfl)
    obtain ⟨Hn', Hsc⟩ := Hn hsz
    subst Hsc
    iapply HΦ
    isplitr
    · ipureintro; exact Hn'
    unfold leaseCheckpointReqOwnFresh
    iexists ss, ps
    iframe Hown Hsf
  -- PbModelAppend(b, true) on a fresh owned message: its struct split into its fields
  · intro l (c : LeaseCheckpointReqC) b bs _ hbs
    wp_start_folded as ⟨Hown, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold leaseCheckpointReqOwnFresh at Hown
    icases Hown with ⟨%ss, %ps, Hown, #Hsf⟩
    iunfold leaseCheckpointReqOwnP at Hown
    icases Hown with ⟨%sv, Hl, %Hv, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    obtain ⟨hss, hsc, Huf⟩ := Hv
    rcases sv with ⟨st, SS, us, S⟩
    simp only at hss hsc
    subst SS S
    iStructNamed Hl
    wp_apply (wp_Append l (DFrac.own 1) ds du ss ps us c b bs true Hl0 hbs)
      $$ [$Hat $Checkpoints $HS $Hks $unknownFields $HUs $Hb $Hcap]
      as %b' ⟨Checkpoints, HS, HU, HUs, Hb', Hcap', Hkp⟩
    · simp only [↓reduceIte]; iexact Hsf
    iapply HΦ
    rw [pbEncC_pbLeaseCheckpointReqC]
    iframe Hb' Hcap' Hkp
    unfold leaseCheckpointReqOwnFresh leaseCheckpointReqOwnP
    iexists ss, ps
    iframe Hsf
    iexists (etcdserverpb.LeaseCheckpointRequest.mk st ss us (cacheStore (leaseCheckpointReqSize c)))
    isplitl [state Checkpoints HU sizeCache]
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Huf⟩
    iframe Hks
    isplitl [HS]
    · iexists ds; iexact HS
    iexists du; iexact HUs
  -- PbModelIsInit() on a fresh owned message
  · intro l (c : LeaseCheckpointReqC)
    wp_start_folded as Hown
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe Hown
    ipureintro; intro _; rfl
  -- PbModelIsNil() on a fresh owned message
  · intro l (c : LeaseCheckpointReqC)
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
    have hrt : ∀ c₀ : LeaseCheckpointReqC, (pbLeaseCheckpointReqC (GF := GF)).data.ufValid c₀ → bs = leaseCheckpointReqEnc c₀ →
        leaseCheckpointReqDecodeC bs = some c₀ := fun c₀ hu he =>
      leaseCheckpointReqDecodeC_of_enc bs hbl c₀ ((pbLeaseCheckpointReqC_ufValid c₀).1 hu) he
    cases hc : leaseCheckpointReqDecodeC bs with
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
        · simp only [pbLeaseCheckpointReqC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show leaseCheckpointReqDecodeC bs = some c
          exact hc
        · have := leaseCheckpointReqDecodeC_size hc
          show leaseCheckpointReqSize c ≤ 2 * bs.length
          omega
        · exact (pbLeaseCheckpointReqC_ufValid c).2 (leaseCheckpointReqDecodeC_valid hc)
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

end proof

end EtcdGrove
end Perennial

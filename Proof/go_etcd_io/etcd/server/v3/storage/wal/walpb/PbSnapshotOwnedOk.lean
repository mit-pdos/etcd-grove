/-
**`PbOwnedOk` at `walpb.Snapshot`** (2026-12-12, pbfrac; ledger 2026-12-12, "`wal.WAL.SaveSnapshot.spec` ...
route O"): the laws of `pbSnapO` (`PbSnapshotOwn.lean`) and the contracts of the snapshot's generated methods on
it, from the methods' owned specs (`specOwned` of `PbModelSize`, `PbModelAppend`, `PbModelUnmarshal`, and
`PbModelReset`; `PbModelIsInit`, `PbModelIsNil` read nothing). Proved, never asserted: no axiom. Closed over the
linked proofs in `PbSnapshotCodecOkLinked.lean` (`pbSnapC_ownedOk_linked`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotCodecOk
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelReset

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

set_option goose.wp.extras true

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`walpb.Snapshot`'s generated methods meet `PbOwnedOk` at `pbSnapO`** (see the file header). -/
theorem pbSnapC_ownedOk
    (wp_Size : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.specOwned (GF := GF) (hG := hG))
    (wp_Append : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.specOwned
      (GF := GF) (hG := hG))
    (wp_IsInit : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsInit.spec
      (GF := GF) (hG := hG))
    (wp_IsNil : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsNil.spec
      (GF := GF) (hG := hG))
    (wp_Unmarshal : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelUnmarshal.specOwned
      (GF := GF) (hG := hG))
    (wp_Reset : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelReset.spec
      (GF := GF) (hG := hG)) :
    PbOwnedOk (pbSnapC (GF := GF)) pbSnapO := by
  unfold PbOwnedOk
  simp only [pbSnapC_ty, pbSnapC_blank, pbSnapC_size, pbSnapO_ownC, pbSnapO_ownCFresh, pbSnapO_anyC]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the decoded snapshot is owned
  · intro l (c : WalSnapC) E
    simp only [pbSnapC_decC]
    exact pbOwned_dec_of_ent (snapOwnC_ownAny l c) E
  -- a blank snapshot is in some state
  · intro l
    iintro H
    iunfold snapStructAny
    iexists _
    iexact H
  -- an owned snapshot is in some state
  · intro l (c : WalSnapC)
    iintro H
    iunfold snapOwnAny at H
    icases H with ⟨%sc, %csc, H⟩
    iapply snapOwnP_any
    iexact H
  -- fresh is owned
  · intro l (c : WalSnapC)
    iintro H
    iunfold snapOwnFresh at H
    icases H with ⟨%sc, %csc, H, -⟩
    iunfold snapOwnAny
    iexists sc, csc
    iexact H
  -- the unknown fields are valid
  · intro l (c : WalSnapC)
    iintro H
    iunfold snapOwnAny at H
    icases H with ⟨%sc, %csc, H⟩
    ihave %Hu := snapOwnP_levels _ _ _ _ $$ H
    ipureintro
    exact (pbSnapC_ufValid (GF := GF) c).2 Hu
  -- PbModelSize(false): the size, and both caches fresh
  · intro l (c : WalSnapC) hsz
    wp_start_folded as H
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold snapOwnAny at H
    icases H with ⟨%sc, %csc, H⟩
    wp_apply (wp_Size l c sc csc false) $$ [$Hat $H] as %n ⟨%sc', %csc', H, %Hn⟩
    · ipureintro; intro h; cases h
    iapply HΦ
    obtain ⟨hn, hf⟩ := Hn hsz
    isplitr
    · ipureintro; exact hn
    iunfold snapOwnFresh
    iexists sc', csc'
    iframe H
    ipureintro; exact hf
  -- PbModelSize(true), fresh: the size
  · intro l (c : WalSnapC) hsz
    wp_start_folded as H
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold snapOwnFresh at H
    icases H with ⟨%sc, %csc, H, %Hf⟩
    wp_apply (wp_Size l c sc csc true) $$ [$Hat $H] as %n ⟨%sc', %csc', H, %Hn⟩
    · ipureintro; intro _; exact Hf
    iapply HΦ
    obtain ⟨hn, hf⟩ := Hn hsz
    isplitr
    · ipureintro; exact hn
    iunfold snapOwnFresh
    iexists sc', csc'
    iframe H
    ipureintro; exact hf
  -- PbModelAppend(b, true), fresh: the encoding
  · intro l (c : WalSnapC) b bs _ hlen
    wp_start_folded as ⟨H, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold snapOwnFresh at H
    icases H with ⟨%sc, %csc, H, %Hf⟩
    wp_apply (wp_Append l c sc csc b bs true (by omega)) $$ [$Hat $H $Hb $Hcap] as %b' ⟨⟨%csc', H, %Hc⟩, Hb', Hcap', Hk⟩
    · ipureintro; intro _; exact Hf
    iapply HΦ
    simp only [pbEncC_pbSnapC]
    iframe Hb' Hcap' Hk
    iunfold snapOwnFresh
    iexists sc, csc'
    iframe H
    ipureintro
    rw [Hc rfl]; exact Hf
  -- PbModelIsInit()
  · intro l (c : WalSnapC)
    wp_start_folded as H
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe H
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : WalSnapC)
    wp_start_folded as H
    wp_apply (wp_IsNil l)
    iapply HΦ
    iframe H
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b), into a snapshot in any state
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    iunfold snapStructAny at Hl
    icases Hl with ⟨%v, Hl⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    wp_apply (wp_Unmarshal l v b dq bs) $$ [$Hl $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt : ∀ c₀ : WalSnapC, (∀ p ∈ c₀.levels, ufWire p.1 p.2) → bs = snapEnc c₀ →
        wsnapDecodeC bs = some c₀ := by
      intro c₀ hu he
      subst he
      refine wsnapDecodeC_snapEnc c₀ hu ?_
      intro w hw
      have h1 := walSnapSize_cs_le c₀ w hw
      rw [← csEnc_length] at h1
      have h2 : walSnapSize c₀ = (snapEnc c₀).length := rfl
      omega
    cases hc : wsnapDecodeC bs with
    | none =>
      simp only
      icases Hr with ⟨Hany, %e, %Herr, -⟩
      isplitr
      · ipureintro
        rintro ⟨c₀, -, hu, he⟩
        rw [hrt c₀ ((pbSnapC_ufValid (GF := GF) c₀).1 hu) he] at hc
        cases hc
      isplitr
      · iintro %h
        exfalso
        rw [Herr] at h
        simp [interface.mkOk] at h
      · iintro %_
        iexact Hany
    | some c =>
      simp only
      icases Hr with ⟨%Herr, Hm⟩
      isplitr
      · ipureintro; intro _; exact Herr
      isplitl
      · iintro %_
        iexists c
        isplitl [Hm]
        · simp only [pbSnapC_decC]; iexact Hm
        ipureintro
        refine ⟨?_, ?_, ?_, ?_⟩
        · show snapDecode bs = some c.model
          simp only [snapDecode, hc, Option.map_some]
        · exact wsnapDecodeC_size hc
        · exact (pbSnapC_ufValid (GF := GF) c).2 (wsnapDecodeC_levels hc)
        · intro c₀ _ hu he
          rw [hrt c₀ ((pbSnapC_ufValid (GF := GF) c₀).1 hu) he] at hc
          cases hc; rfl
      · iintro %h; exact absurd Herr h
  -- PbModelReset()
  · intro l
    wp_start_folded as H
    wp_apply (wp_Reset l) $$ [$H] as H
    iapply HΦ
    iexact H

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`walpb.Snapshot`'s generated methods meet `PbOwnedMarshalOk` at `pbSnapOAt pc`** (2026-12-12, pinsnap; ledger
2026-12-12 G8): the conf state pointer pinned, from the pinned owned specs (`specOwnedAt` of `PbModelSize`,
`PbModelAppend`). Not `PbOwnedOk`: a decoded snapshot's conf state pointer is arbitrary. -/
theorem pbSnapC_ownedMarshalOkAt (pc : Loc)
    (wp_Size : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.specOwnedAt (GF := GF)
      (hG := hG))
    (wp_Append : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.specOwnedAt
      (GF := GF) (hG := hG))
    (wp_IsInit : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsInit.spec
      (GF := GF) (hG := hG))
    (wp_IsNil : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsNil.spec
      (GF := GF) (hG := hG)) :
    PbOwnedMarshalOk (pbSnapC (GF := GF)) (pbSnapOAt pc) := by
  constructor
  -- the unknown fields are valid
  · intro l (c : WalSnapC)
    simp only [pbSnapOAt_ownC]
    iintro H
    iunfold snapOwnAnyAt at H
    icases H with ⟨%sc, %csc, H⟩
    ihave H := snapOwnPin_own _ _ _ _ _ $$ H
    ihave %Hu := snapOwnP_levels _ _ _ _ $$ H
    ipureintro
    exact (pbSnapC_ufValid (GF := GF) c).2 Hu
  -- PbModelSize(false): the size, and both caches fresh
  · intro l (c : WalSnapC) hsz
    simp only [pbSnapC_ty, pbSnapC_size, pbSnapOAt_ownC, pbSnapOAt_ownCFresh]
    wp_start_folded as H
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold snapOwnAnyAt at H
    icases H with ⟨%sc, %csc, H⟩
    wp_apply (wp_Size l c sc csc pc false) $$ [$Hat $H] as %n ⟨%sc', %csc', H, %Hn⟩
    · ipureintro; intro h; cases h
    iapply HΦ
    obtain ⟨hn, hf⟩ := Hn hsz
    isplitr
    · ipureintro; exact hn
    iunfold snapOwnFreshAt
    iexists sc', csc'
    iframe H
    ipureintro; exact hf
  -- PbModelAppend(b, true), fresh: the encoding
  · intro l (c : WalSnapC) b bs _ hlen
    simp only [pbSnapC_ty, pbSnapC_size, pbSnapOAt_ownCFresh] at hlen ⊢
    wp_start_folded as ⟨H, Hb, Hcap⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    iunfold snapOwnFreshAt at H
    icases H with ⟨%sc, %csc, H, %Hf⟩
    wp_apply (wp_Append l c sc csc pc b bs true (by omega)) $$ [$Hat $H $Hb $Hcap] as %b' ⟨⟨%csc', H, %Hc⟩, Hb', Hcap', Hk⟩
    · ipureintro; intro _; exact Hf
    iapply HΦ
    simp only [pbEncC_pbSnapC]
    iframe Hb' Hcap' Hk
    iunfold snapOwnFreshAt
    iexists sc, csc'
    iframe H
    ipureintro
    rw [Hc rfl]; exact Hf
  -- PbModelIsInit()
  · intro l (c : WalSnapC)
    simp only [pbSnapC_ty, pbSnapOAt_ownCFresh]
    wp_start_folded as H
    wp_apply (wp_IsInit l)
    iapply HΦ
    iframe H
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : WalSnapC)
    simp only [pbSnapC_ty, pbSnapOAt_ownCFresh]
    wp_start_folded as H
    wp_apply (wp_IsNil l)
    iapply HΦ
    iframe H
    ipureintro; intro h; simpa using h

end proof

end EtcdGrove
end Perennial

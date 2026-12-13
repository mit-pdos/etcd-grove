/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/pbutil/MustMarshalMessageWalSnap.lean`, over the part's
`proto.MarshalPb.spec` at `pbSnapC` (its `PbCodecOk`, `pbSnapC_codecOk` over the six `PbModel*` methods' specs), as the main tree's
`pbutil.MustMarshalMessage.wp_proof`; the non-nil result from the encoding's non-emptiness
(`snapEnc_ne_of_index`: `Index` is set). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessageWalSnap
public import Spec.google_golang_org.protobuf.proto.MarshalPb
public import Spec.google_golang_org.protobuf.proto.MarshalPbOwnedM
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotOwnedOk
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotCodecOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.pbutil.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

theorem go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.wp_proofWalSnap (Mr : WalMarshal)
    (wp_Marshal : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (wp_SSize : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SAppend : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SIsInit : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_SIsNil : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_SUnmarshal : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_SClone : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelClone.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.specWalSnap (GF := GF) Mr := by
  intro sp sm al cs hsz
  wp_start as #Hs
  iunfold walSnapAt at Hs
  icases Hs with ⟨%c, #Hro, %Hc⟩
  obtain ⟨-, hi, -, -, he⟩ := Hc
  have hs : walSnapSize c < 2 ^ 48 := by unfold walSnapSize; rw [he]; exact hsz
  have hne : snapEnc c ≠ [] := snapEnc_ne_of_index c (by simp [hi])
  wp_auto
  have wpM := wp_Marshal pbSnapC (pbSnapC_codecOk wp_SSize wp_SAppend wp_SIsInit wp_SIsNil wp_SUnmarshal wp_SClone) sp c trivial hs
  simp only [pbSnapC_ty, pbSnapC_roC, pbEncC_pbSnapC, he] at wpM
  wp_apply wpM $$ [] as %d ⟨Hd, Hcap, -⟩
  · iframe #
  (try wp_auto)
  ihave %Hlen := ownSlice_len _ _ _ $$ Hd
  iapply HΦ
  iframe
  ipureintro
  rintro rfl
  apply hne
  rw [he]
  apply List.eq_nil_of_length_eq_zero
  rw [Hlen.1]; simp [slice.nil]

/-- **`specWalSnapOwnedAt`** (2026-12-12, pinsnap; ledger 2026-12-12 G8): `proto.MarshalPbOwnedM` at
`pbSnapC`/`pbSnapOAt pc` (`pbSnapC_ownedMarshalOkAt`), the conf state pointer pinned. -/
theorem go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.wp_proofWalSnapOwnedAt (Mr : WalMarshal)
    (wp_Marshal : proto.MarshalPbOwnedM.spec (GF := GF) (hG := hG))
    (wp_SSize : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SAppend : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SIsInit : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_SIsNil : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_SUnmarshal : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_SClone : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelClone.spec (GF := GF) (hG := hG))
    (wp_SSizeO : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.specOwnedAt (GF := GF) (hG := hG))
    (wp_SAppendO : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.specOwnedAt
      (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.specWalSnapOwnedAt (GF := GF) Mr := by
  intro pc sp sm al cs hsz
  wp_start as Hs
  iunfold walSnapOwnAtP at Hs
  icases Hs with ⟨%c, Hown, %Hc⟩
  have Hc0 := Hc
  obtain ⟨-, hi, -, -, he⟩ := Hc
  have hs : walSnapSize c < 2 ^ 48 := by unfold walSnapSize; rw [he]; exact hsz
  have hne : snapEnc c ≠ [] := snapEnc_ne_of_index c (by simp [hi])
  wp_auto
  have wpM := wp_Marshal pbSnapC (pbSnapC_codecOk wp_SSize wp_SAppend wp_SIsInit wp_SIsNil wp_SUnmarshal wp_SClone)
    (pbSnapOAt pc) (pbSnapC_ownedMarshalOkAt pc wp_SSizeO wp_SAppendO wp_SIsInit wp_SIsNil) sp c trivial hs
  simp only [pbSnapC_ty, pbEncC_pbSnapC, pbSnapOAt_ownC, pbSnapOAt_ownCFresh, he] at wpM
  wp_apply wpM $$ [$Hown] as %d ⟨Hown, Hd, Hcap, -⟩
  (try wp_auto)
  ihave %Hlen := ownSlice_len _ _ _ $$ Hd
  iapply HΦ
  iframe Hd Hcap
  isplitr
  · ipureintro
    rintro rfl
    apply hne
    rw [he]
    apply List.eq_nil_of_length_eq_zero
    rw [Hlen.1]; simp [slice.nil]
  iunfold walSnapOwnAtP
  iexists c
  isplitl
  · iunfold snapOwnFreshAt at Hown
    icases Hown with ⟨%sc, %csc, Hown, -⟩
    iunfold snapOwnAnyAt
    iexists sc, csc
    iexact Hown
  ipureintro; exact Hc0

/-- **`specWalSnapOwned`** (2026-12-12, pbfrac): `specWalSnapOwnedAt` at the snapshot's conf state pointer
(`walSnapOwnAt_pin`; until 2026-12-12, pinsnap, its own proof over `proto.MarshalPbOwned`). -/
theorem go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.wp_proofWalSnapOwned (Mr : WalMarshal)
    (wp_Marshal : proto.MarshalPbOwnedM.spec (GF := GF) (hG := hG))
    (wp_SSize : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SAppend : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SIsInit : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_SIsNil : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_SUnmarshal : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_SClone : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelClone.spec (GF := GF) (hG := hG))
    (wp_SSizeO : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.specOwnedAt (GF := GF) (hG := hG))
    (wp_SAppendO : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.specOwnedAt
      (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.specWalSnapOwned (GF := GF) Mr := by
  intro sp sm al cs hsz
  wp_start_folded as Hs
  ihave ⟨%pc, Hs⟩ := (walSnapOwnAt_pin Mr sp sm al cs).1 $$ Hs
  wp_apply (go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.wp_proofWalSnapOwnedAt Mr wp_Marshal wp_SSize
    wp_SAppend wp_SIsInit wp_SIsNil wp_SUnmarshal wp_SClone wp_SSizeO wp_SAppendO pc sp sm al cs hsz)
    $$ [$Hs] as %d ⟨%Hdn, Hd, Hcap, Hs⟩
  iapply HΦ
  iframe Hd Hcap
  isplitr
  · ipureintro; exact Hdn
  iapply (walSnapOwnAt_pin Mr sp sm al cs).2
  iexists pc
  iexact Hs

end proof

end EtcdGrove
end Perennial

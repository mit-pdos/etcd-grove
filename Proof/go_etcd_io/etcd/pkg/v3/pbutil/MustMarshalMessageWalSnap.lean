/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/pbutil/MustMarshalMessageWalSnap.lean`, over the part's
`proto.MarshalPb.spec` at `pbSnapC` (its `PbCodecOk`, `pbSnapC_codecOk` over the six `PbModel*` methods' specs), as the main tree's
`pbutil.MustMarshalMessage.wp_proof`; the non-nil result from the encoding's non-emptiness
(`snapEnc_ne_of_index`: `Index` is set). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessageWalSnap
public import Spec.google_golang_org.protobuf.proto.MarshalPb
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

end proof

end EtcdGrove
end Perennial

/-
The proof of `Spec/google_golang_org/protobuf/proto/SizeWatchRespOwned.lean` (2026-12-21): `Size(m)` is the
message's `PbModelSize(false)` (as `proto.SizePbOwned.wp_proof`), here `WatchResponse`'s owned contract with the
struct named (`WatchResponse.PbModelSize.specOwnedV`). No axiom.
-/
module

public import Spec.google_golang_org.protobuf.proto.SizeWatchRespOwned
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelSize
public import Proof.google_golang_org.protobuf.proto.PbOwnedWp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
theorem proto.SizeWatchRespOwned.wp_proof
    (wp_SizeOwnedV : WatchResponse.PbModelSize.specOwnedV (GF := GF) (hG := hG)) :
    proto.SizeWatchRespOwned.spec (GF := GF) (hG := hG) := by
  intro l v c ps
  have hty : go.typeSetContains (go.GoType.PointerType (EtcdPb.pbWatchRespC (GF := GF)).data.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by
    simp only [EtcdPb.pbWatchRespC_ty]; go_type_set
  wp_start as Hown
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  have hm := wp_modelOf_pb (EtcdPb.pbWatchRespC (GF := GF)) hty l
  simp only [EtcdPb.pbWatchRespC_ty] at hm
  wp_apply hm
  wp_apply (wp_SizeOwnedV l v c ps false) $$ [$Hat $Hown] as %n ⟨%sc', Hown, -⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  iapply HΦ
  iexists sc'
  iexact Hown

end proof

end EtcdGrove
end Perennial

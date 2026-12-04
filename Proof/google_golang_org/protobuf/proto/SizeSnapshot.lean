/-
The proof of `Spec/google_golang_org/protobuf/proto/SizeSnapshot.lean`, over the protobuf model's code
(#37 crash line, 2026-12-04; until then a proposed hypothesis of `recoverSnapshot`'s proof): `Size(m)` is
`MarshalOptions{}.Size(m)`, which dispatches through `modelOf` (`proto.modelOfTyped`) to the snapshot's
`PbModelSize(false)`: at its content (`ownSnapCC`, at any fraction) it is sized, and given back
(`raftpb.Snapshot.PbModelSize.spec`, uncached, without the freshness witness). The size caches it stores
are each level's hidden field, inside its `pbMsg` invariant in `ownSnapCC`, so no ownership of them is
needed. As `proto.SizeMessage`'s proof. Linked in `ProtoWalSnapLinked.lean`.
-/
module

public import Spec.google_golang_org.protobuf.proto.SizeSnapshot
public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__PbModelSize

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

theorem proto.SizeSnapshot.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_Size : raftpb.Snapshot.PbModelSize.spec (GF := GF) (hG := hG)) :
    proto.SizeSnapshot.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType raftpb.Snapshot.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  intro p dq s
  wp_start as Hc
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelOf _ _ hT)
  wp_apply (wp_Size p dq s false false (fun h => by cases h)) $$ [$Hat $Hc] as %n ⟨Hc, -, -⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  try wp_auto
  iapply HΦ
  iexact Hc

end proof

end EtcdGrove
end Perennial

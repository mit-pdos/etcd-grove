/-
The proof of `Spec/google_golang_org/protobuf/proto/modelOfLease.lean`: the assertion succeeds.
-/
module

public import Spec.google_golang_org.protobuf.proto.modelOfLease

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

set_option goose.wp.extras true

theorem proto.modelOfLease.wp_proof : proto.modelOfLease.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as #Hinit
  have h1 : go.typeSetContains (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  wp_auto
  simp only [h1, ↓reduceIte]
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

/-
The proof of `Spec/google_golang_org/protobuf/proto/modelOfRecord.lean`: `*walpb.Record`'s method set
has the nine methods of `pbModelMessage` (`go_type_set`), so the comma-ok assertion succeeds.
-/
module

public import Spec.google_golang_org.protobuf.proto.modelOfRecord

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
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

set_option goose.wp.extras true

theorem proto.modelOfRecord.wp_proof : proto.modelOfRecord.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as #Hinit
  have h1 : go.typeSetContains (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  wp_auto
  simp only [h1, ↓reduceIte]
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

/-
**`proto.MarshalIRR.coreSpecFits`, closed** (#91, landing B, 2026-12-23): `proto.MarshalIRR.coreFits` (`MarshalIRRCodec.lean`)
over the model's `Marshal` and the generated codec's proofs. It rests on no axiom of this repository (`#print axioms`). A
linking module.
-/
module

public import Proof.google_golang_org.protobuf.proto.MarshalIRRCodec
public import Proof.google_golang_org.protobuf.proto.MarshalPb
public import Proof.google_golang_org.protobuf.proto.MarshalPbErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequestMarshalErrLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [_root_.Perennial.google_golang_org.protobuf.proto.Assumptions]
variable [_root_.Perennial.context.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-- See the file header. -/
theorem proto.MarshalIRR.coreFits_linked : proto.MarshalIRR.coreSpecFits (GF := GF) (hG := hG) :=
  proto.MarshalIRR.coreFits proto.MarshalPb.wp_proof proto.MarshalPbErr.wp_proof pbIrrC_codecOk_linked
    pbIrrC_marshalErrOk_linked

end linked

#print axioms proto.MarshalIRR.coreFits_linked

end EtcdGrove
end Perennial

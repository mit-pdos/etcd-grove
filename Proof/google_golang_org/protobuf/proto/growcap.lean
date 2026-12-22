/-
The proof of `Spec/google_golang_org/protobuf/proto/growcap.lean`, `proto.growcap.wp_proofCore`
(`PbCodecOkWp.lean`, since #37 S3c-generic): each branch gives at least `wantcap`
(the doubling only when `wantcap ≤ 2*oldcap`; the loop exits at `newcap ≥ wantcap` or `newcap ≤ 0`,
the latter replaced by `wantcap`).
-/
module

public import Spec.google_golang_org.protobuf.proto.growcap
public import Proof.google_golang_org.protobuf.proto.PbCodecOkWp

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


theorem proto.growcap.wp_proof : proto.growcap.spec (GF := GF) (hG := hG) :=
  proto.growcap.wp_proofCore

end proof

end EtcdGrove
end Perennial

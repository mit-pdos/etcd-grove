/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalPbOwned.lean` (2026-12-12, pbfrac): `proto.MarshalPb`'s
proof (`MarshalPb.lean`) with the owned marshal (`wp_modelMarshal_owned`, `PbOwnedWp.lean`) and `PbOwnedOk`'s
`PbModelIsNil` on the fresh owned message. Since 2026-12-12 (pinsnap) the proof is `wp_marshalPbOwnedM`
(`PbOwnedWp.lean`, over `PbOwnedMarshalOk`) at `PbOwnedOk.marshalOk`, shared with `proto.MarshalPbOwnedM`.
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalPbOwned
public import Proof.google_golang_org.protobuf.proto.PbOwnedWp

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

set_option goose.wp.extras true

theorem proto.MarshalPbOwned.wp_proof : proto.MarshalPbOwned.spec (GF := GF) (hG := hG) :=
  fun I hI O hO => wp_marshalPbOwnedM I hI O hO.marshalOk

end proof

end EtcdGrove
end Perennial

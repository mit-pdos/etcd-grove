/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalPbOwnedM.lean` (2026-12-12, pinsnap): `wp_marshalPbOwnedM`
(`PbOwnedWp.lean`), the proof `proto.MarshalPbOwned` uses too.
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalPbOwnedM
public import Proof.google_golang_org.protobuf.proto.PbOwnedWp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]

theorem proto.MarshalPbOwnedM.wp_proof : proto.MarshalPbOwnedM.spec (GF := GF) (hG := hG) :=
  wp_marshalPbOwnedM

end proof

end EtcdGrove
end Perennial

/-
protobuf's `timestamppb` (types only, the type of prometheus `counter`'s `createdTs`; #94 N1, 2026-12-15): its package fact, `True` (its
translated variables are its descriptor's, which no translated code reads).
-/
module

public import GeneratedProof.google_golang_org.protobuf.types.known.timestamppb
public import Proof.google_golang_org.protobuf.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace google_golang_org.protobuf.types.known.timestamppb

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.google_golang_org.protobuf.types.known.timestamppb :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.protobuf.types.known.timestamppb :=
  build_get_is_pkg_init_wf

end init

end google_golang_org.protobuf.types.known.timestamppb
end Perennial

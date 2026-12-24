/-
`google.golang.org/protobuf/types/known/fieldmaskpb` (names only but its initializer, `Code/google_golang_org/protobuf/types/known/fieldmaskpb.toml`): its package fact, `True`.
-/
module

public import GeneratedProof.google_golang_org.protobuf.types.known.fieldmaskpb
public import Proof.google_golang_org.protobuf.PkgInit
public import Perennial.Proof.sort.Base
public import Perennial.Proof.strings.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace google_golang_org.protobuf.types.known.fieldmaskpb

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.google_golang_org.protobuf.types.known.fieldmaskpb :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.protobuf.types.known.fieldmaskpb :=
  build_get_is_pkg_init_wf

end init

end google_golang_org.protobuf.types.known.fieldmaskpb
end Perennial

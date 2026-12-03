/-
protobuf-go's `protoadapt` (translated from its model, `models/protobuf-go/protoadapt/convert.go`: `MessageV1Of`,
`MessageV2Of`; #37, 2026-12-03) and `runtime/protoiface` (types only: `MessageV1`): their package facts, `True`
(neither has a translated variable).
-/
module

public import GeneratedProof.google_golang_org.protobuf.protoadapt
public import Proof.google_golang_org.protobuf.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace google_golang_org.protobuf.protoadapt

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance protoiface_isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.google_golang_org.protobuf.runtime.protoiface :=
  define_is_pkg_init iprop(True)
instance protoiface_get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.protobuf.runtime.protoiface :=
  build_get_is_pkg_init_wf

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.google_golang_org.protobuf.protoadapt :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.protobuf.protoadapt :=
  build_get_is_pkg_init_wf

end init

end google_golang_org.protobuf.protoadapt
end Perennial

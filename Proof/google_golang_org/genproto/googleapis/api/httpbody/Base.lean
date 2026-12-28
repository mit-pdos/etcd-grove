/-
`google.golang.org/genproto/googleapis/api/httpbody` (names only but its initializer, `Code/google_golang_org/genproto/googleapis/api/httpbody.toml`): its package fact, `True`.
-/
module

public import GeneratedProof.google_golang_org.genproto.googleapis.api.httpbody
public import Proof.google_golang_org.protobuf.PkgInit
public import Proof.google_golang_org.protobuf.types.known.anypb.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace google_golang_org.genproto.googleapis.api.httpbody

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.google_golang_org.genproto.googleapis.api.httpbody :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.google_golang_org.genproto.googleapis.api.httpbody :=
  build_get_is_pkg_init_wf

end init

end google_golang_org.genproto.googleapis.api.httpbody
end Perennial

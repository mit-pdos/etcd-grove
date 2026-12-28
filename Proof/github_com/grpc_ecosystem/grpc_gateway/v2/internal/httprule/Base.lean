/-
`github.com/grpc-ecosystem/grpc-gateway/v2/internal/httprule` (names only but its initializer, `Code/github_com/grpc_ecosystem/grpc_gateway/v2/internal/httprule.toml`): its package fact, `True`.
-/
module

public import GeneratedProof.github_com.grpc_ecosystem.grpc_gateway.v2.internal.httprule
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.utilities.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.strings.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.grpc_ecosystem.grpc_gateway.v2.internal.httprule

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.grpc_ecosystem.grpc_gateway.v2.internal.httprule :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.grpc_ecosystem.grpc_gateway.v2.internal.httprule :=
  build_get_is_pkg_init_wf

end init

end github_com.grpc_ecosystem.grpc_gateway.v2.internal.httprule
end Perennial

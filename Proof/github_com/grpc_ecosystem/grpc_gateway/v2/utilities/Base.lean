/-
`github.com/grpc-ecosystem/grpc-gateway/v2/utilities` (names only but its initializer, `Code/github_com/grpc_ecosystem/grpc_gateway/v2/utilities.toml`): its package fact, `True`.
-/
module

public import GeneratedProof.github_com.grpc_ecosystem.grpc_gateway.v2.utilities
public import Perennial.Proof.bytes.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.sort.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.grpc_ecosystem.grpc_gateway.v2.utilities

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.grpc_ecosystem.grpc_gateway.v2.utilities :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.grpc_ecosystem.grpc_gateway.v2.utilities :=
  build_get_is_pkg_init_wf

end init

end github_com.grpc_ecosystem.grpc_gateway.v2.utilities
end Perennial

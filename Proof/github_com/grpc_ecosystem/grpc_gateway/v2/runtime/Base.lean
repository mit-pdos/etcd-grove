/-
`github.com/grpc-ecosystem/grpc-gateway/v2/runtime` (names only but its initializer, `Code/github_com/grpc_ecosystem/grpc_gateway/v2/runtime.toml`): its package fact, `True`.
-/
module

public import GeneratedProof.github_com.grpc_ecosystem.grpc_gateway.v2.runtime
public import Perennial.Proof.fmt.Base
public import Proof.net.http.Base
public import Proof.net.textproto.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.sort.Base
public import Perennial.Proof.reflect.Base
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.utilities.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.grpc_ecosystem.grpc_gateway.v2.runtime

open Iris Iris.BI

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.grpc_ecosystem.grpc_gateway.v2.runtime :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.grpc_ecosystem.grpc_gateway.v2.runtime :=
  build_get_is_pkg_init_wf

end init

end github_com.grpc_ecosystem.grpc_gateway.v2.runtime
end Perennial

/- The package-initialization instance of `github_com.grpc_ecosystem.go_grpc_middleware.v2.interceptors` (fact `True`; real start-up, 2026-12-24,
notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). Lean-first. -/
module
public import GeneratedProof.github_com.grpc_ecosystem.go_grpc_middleware.v2.interceptors
public import Perennial.Proof.context.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.time.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace github_com.grpc_ecosystem.go_grpc_middleware.v2.interceptors
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.grpc_ecosystem.go_grpc_middleware.v2.interceptors :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.grpc_ecosystem.go_grpc_middleware.v2.interceptors :=
  build_get_is_pkg_init_wf

end github_com.grpc_ecosystem.go_grpc_middleware.v2.interceptors
end Perennial

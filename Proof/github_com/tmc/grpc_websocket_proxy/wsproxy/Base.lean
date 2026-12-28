/- The package-initialization instance of `github_com.tmc.grpc_websocket_proxy.wsproxy` (fact `True`; real start-up, 2026-12-24,
notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). Lean-first. -/
module
public import GeneratedProof.github_com.tmc.grpc_websocket_proxy.wsproxy
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.time.Base
public import Proof.bufio.PkgInit
public import Proof.github_com.gorilla.websocket.Base
public import Proof.github_com.sirupsen.logrus.Base
public import Proof.golang_org.x.net.context.Base
public import Proof.net.http.Base

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace github_com.tmc.grpc_websocket_proxy.wsproxy
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.tmc.grpc_websocket_proxy.wsproxy :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.tmc.grpc_websocket_proxy.wsproxy :=
  build_get_is_pkg_init_wf

end github_com.tmc.grpc_websocket_proxy.wsproxy
end Perennial

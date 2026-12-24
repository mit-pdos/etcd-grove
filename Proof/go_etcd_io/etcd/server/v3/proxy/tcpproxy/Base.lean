/- The package-initialization instance of `go.etcd.io/etcd/server/v3/proxy/tcpproxy` (fact `True`: no package variable; no `init`;
real start-up, 2026-12-24, notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). -/
module
public import GeneratedProof.go_etcd_io.etcd.server.v3.proxy.tcpproxy
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.math.rand.Base
public import Net.Proof.net.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace go_etcd_io.etcd.server.v3.proxy.tcpproxy
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.tcpproxy :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.tcpproxy :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.proxy.tcpproxy
end Perennial

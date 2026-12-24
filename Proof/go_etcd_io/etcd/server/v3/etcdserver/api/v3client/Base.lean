/- The package-initialization instance of `go_etcd_io.etcd.server.v3.etcdserver.api.v3client` (fact `True`; real start-up, 2026-12-24,
notes/real-startup-plan.md). Its initializer's proof is `Init.lean` (`etc/gen-init.py`). Lean-first. -/
module
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.v3client
public import Perennial.Proof.context.Base
public import Perennial.Proof.time.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Base
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter.Base

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace go_etcd_io.etcd.server.v3.etcdserver.api.v3client
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3client :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3client :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.etcdserver.api.v3client
end Perennial

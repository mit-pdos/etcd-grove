/- The read proxy workload has no globals or package-specific initializers. -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Base
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.Base
public import Net.Proof.net.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy :=
  build_get_is_pkg_init_wf

end init

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy
end Perennial

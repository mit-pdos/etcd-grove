/- The membership workload initializes its imports and has no globals of its own. -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange :=
  build_get_is_pkg_init_wf

end init

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange
end Perennial

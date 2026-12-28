/- The handler release checks have no globals. -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck :=
  build_get_is_pkg_init_wf

end init

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck
end Perennial
